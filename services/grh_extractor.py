#!/usr/bin/env python3
"""
services/grh_extractor.py
=========================
Extracts the module-level dependency DAG from tamnd/riemann-lean (Alpoege & Claude RH/GRH Lean 4 proof).
Traverses all internal modules reachable from Main (or a specified target module), resolves exact
import dependencies, extracts the primary theorem/lemma/def signature of each module, marks pure
import-only barrel modules, and indexes all `def`/`abbrev` : Prop definitions for 1-level unfolding.
"""

import os
import re
import sys
import json
import time
import argparse
from collections import deque, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple


INTERNAL_ROOTS = {
    "Statements",
    "Main",
    "Supplements",
    "Development",
    "Formalism",
    "GroundTheory",
    "ReciprocityTheory",
    "CompanionTheory",
    "PositivityTheory",
    "Lemmata",
    "BuildAid",
}

IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)")
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive)\s+"
    r"(?:_root_\.)?([A-Za-z0-9_.']+)"
)
PROP_DEF_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe)\s+)*"
    r"(?:def|abbrev)\s+(?:_root_\.)?([A-Za-z0-9_.']+)[^:\n]*:\s*Prop\s*:="
)
TOPLEVEL_STOP_RE = re.compile(
    r"(?m)^(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|example|"
    r"namespace|section|end|open|variable|universe|attribute|set_option|noncomputable|"
    r"private|protected)\b"
)
NAMESPACE_RE = re.compile(r"(?m)^[ \t]*namespace\s+([A-Za-z0-9_.]+)")


def slice_declaration_signature(content: str, start_idx: int) -> str:
    """
    Extracts a Lean 4 declaration signature starting at start_idx up to its
    top-level proof/body delimiter (':=' or 'where' at bracket depth 0),
    skipping ':=' inside binders like (K := ...) or let/letI bindings inside types.
    """
    n = len(content)
    paren_depth = 0
    brace_depth = 0
    bracket_depth = 0
    in_string = False
    escape = False
    seen_colon = False
    pending_let = False

    limit = min(n, start_idx + 12000)
    i = start_idx

    while i < limit:
        c = content[i]

        if escape:
            escape = False
            i += 1
            continue
        if in_string:
            if c == "\\":
                escape = True
            elif c == '"':
                in_string = False
            i += 1
            continue

        if c == '"':
            in_string = True
            i += 1
            continue

        if c == '-' and i + 1 < limit and content[i + 1] == '-':
            nl = content.find('\n', i)
            i = nl + 1 if nl != -1 else limit
            continue

        if c == '(':
            paren_depth += 1
        elif c == ')':
            paren_depth = max(0, paren_depth - 1)
        elif c == '{':
            brace_depth += 1
        elif c == '}':
            brace_depth = max(0, brace_depth - 1)
        elif c == '[':
            bracket_depth += 1
        elif c == ']':
            bracket_depth = max(0, bracket_depth - 1)
        elif paren_depth == 0 and brace_depth == 0 and bracket_depth == 0:
            if not seen_colon and c == ':' and (i + 1 >= limit or content[i + 1] != '='):
                seen_colon = True
            elif seen_colon:
                if (content[i:i+4] == "letI" or content[i:i+3] == "let") and (
                    i == 0 or not (content[i-1].isalnum() or content[i-1] == '_')
                ):
                    kw_len = 4 if content[i:i+4] == "letI" else 3
                    if i + kw_len >= limit or not (content[i+kw_len].isalnum() or content[i+kw_len] == '_'):
                        pending_let = True

                if c == ':' and i + 1 < limit and content[i + 1] == '=':
                    if pending_let:
                        pending_let = False
                        i += 2
                        continue
                    return content[start_idx:i].strip()

                if content[i:i+5] == "where" and (i == 0 or content[i-1].isspace()) and (
                    i + 5 >= limit or content[i+5].isspace()
                ):
                    return content[start_idx:i].strip()

        i += 1

    chunk = content[start_idx:limit]
    if ":= by" in chunk:
        return chunk.split(":= by")[0].strip()
    return chunk[:2000].strip()


def extract_prop_defs_from_file(content: str, mod_name: str, prop_defs_by_mod: Dict[str, Dict[str, str]]):
    """Extracts all `def`/`abbrev` : Prop := <body> declarations from a Lean 4 file."""
    ns_match = NAMESPACE_RE.search(content)
    cur_ns = ns_match.group(1) if ns_match else ""

    for m in PROP_DEF_RE.finditer(content):
        raw_name = m.group(1)
        body_start = m.end()
        # Find end of definition body: next top-level declaration/command or blank line followed by non-indented text
        next_decl = TOPLEVEL_STOP_RE.search(content, body_start)
        end_pos = next_decl.start() if next_decl else len(content)
        body = content[body_start:min(end_pos, body_start + 1800)].strip()
        if not body:
            continue
        full_decl = content[m.start():min(end_pos, body_start + 1800)].strip()
        if len(full_decl) > 1800:
            full_decl = full_decl[:1800] + "\n  ..."

        mod_map = prop_defs_by_mod.setdefault(mod_name, {})
        short_name = raw_name.split(".")[-1]
        mod_map[raw_name] = full_decl
        mod_map[short_name] = full_decl
        if cur_ns and "." not in raw_name:
            mod_map[f"{cur_ns}.{raw_name}"] = full_decl


def extract_primary_declaration(content: str, mod_name: str, preferred_decl: Optional[str] = None) -> Tuple[str, str, str, bool]:
    """
    Finds the primary declaration in a Lean 4 source file.
    Returns (decl_kind, full_decl_name, signature_text, is_barrel).
    """
    matches = list(DECL_RE.finditer(content))
    if not matches:
        return "barrel", mod_name.split(".")[-1], f"theorem {mod_name.split('.')[-1]} : Prop", True

    chosen = None
    if preferred_decl:
        for m in matches:
            if m.group(2) == preferred_decl or m.group(2).endswith("." + preferred_decl):
                chosen = m
                break

    if chosen is None:
        thm_matches = [m for m in matches if m.group(1) in ("theorem", "lemma")]
        chosen = thm_matches[-1] if thm_matches else matches[-1]

    kind = chosen.group(1)
    decl_name = chosen.group(2)
    sig = slice_declaration_signature(content, chosen.start()).replace("_root_.", "")
    return kind, decl_name, sig, False


def extract_grh_dag(
    repo_path: str,
    target_module: str = "Main",
    preferred_target_decl: Optional[str] = "LFunction_eq_zero_re",
    max_nodes: Optional[int] = None,
) -> Tuple[dict, dict]:
    repo = Path(repo_path).expanduser()
    src_root = repo / "lean" / "src"
    if not src_root.exists():
        if (repo / "Main.lean").exists():
            src_root = repo
        else:
            raise FileNotFoundError(f"Cannot find lean/src in {repo_path}")

    print(f"[GRHExtractor v2] Starting BFS from module '{target_module}' in {src_root}...", flush=True)
    t0 = time.time()

    visited = set()
    queue = deque([target_module])
    nodes: List[dict] = []
    mathlib_modules = set()
    missing_internal = 0
    barrel_count = 0
    prop_defs_by_mod: Dict[str, Dict[str, str]] = {}

    while queue:
        if max_nodes and len(visited) >= max_nodes:
            print(f"[GRHExtractor v2] Reached max_nodes limit ({max_nodes}).", flush=True)
            break

        mod = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)

        rel_parts = mod.split(".")
        lean_file = src_root.joinpath(*rel_parts).with_suffix(".lean")

        if not lean_file.is_file():
            missing_internal += 1
            nodes.append({
                "id": mod,
                "name": rel_parts[-1],
                "kind": "axiom",
                "is_barrel": False,
                "statement_lean": f"-- Unresolved internal module {mod}",
                "statement_sexpr": None,
                "tactics_count": 0,
                "dependencies": [],
                "is_mathlib": True,
                "classification": "EXTERNAL_MATHLIB",
            })
            continue

        with open(lean_file, "r", encoding="utf-8", errors="ignore") as f:
            content = f.read()

        lines = content.splitlines()
        internal_deps = []
        ext_deps = []

        for line in lines:
            s = line.strip()
            if not s:
                continue
            m_imp = IMPORT_RE.match(s)
            if m_imp:
                dep = m_imp.group(1)
                root_ns = dep.split(".")[0]
                if root_ns in INTERNAL_ROOTS:
                    internal_deps.append(dep)
                    if dep not in visited:
                        queue.append(dep)
                else:
                    ext_deps.append(dep)
                    mathlib_modules.add(dep)
            elif not s.startswith("--") and not s.startswith("/-"):
                break

        extract_prop_defs_from_file(content, mod, prop_defs_by_mod)
        pref = preferred_target_decl if mod == target_module else None
        decl_kind, decl_name, stmt, is_barrel = extract_primary_declaration(content, mod, preferred_decl=pref)
        if is_barrel:
            barrel_count += 1

        node = {
            "id": mod,
            "name": decl_name.replace(".", "_") if mod == target_module else rel_parts[-1],
            "decl_name": decl_name,
            "kind": "theorem" if mod == target_module else decl_kind,
            "is_barrel": is_barrel,
            "statement_lean": stmt,
            "statement_sexpr": None,
            "tactics_count": len(lines),
            "dependencies": internal_deps + [f"MathlibExt.{e}" for e in ext_deps],
            "is_mathlib": False,
            "classification": "TARGET_THEOREM" if mod == target_module else ("BARREL" if is_barrel else ("PIVOT_LEMMA" if internal_deps else "ROUTINE_PLUMBING")),
        }
        nodes.append(node)

        if len(visited) % 10000 == 0:
            print(f"  ... visited {len(visited)} modules (queue: {len(queue)}, prop_def modules: {len(prop_defs_by_mod)}, elapsed: {time.time()-t0:.1f}s)", flush=True)

    for ext in sorted(mathlib_modules):
        nodes.append({
            "id": f"MathlibExt.{ext}",
            "name": ext.split(".")[-1],
            "kind": "axiom",
            "is_barrel": False,
            "statement_lean": f"-- External import {ext}",
            "statement_sexpr": None,
            "tactics_count": 0,
            "dependencies": [],
            "is_mathlib": True,
            "classification": "EXTERNAL_MATHLIB",
        })

    # Build fast global index by name -> list of (mod, full_decl) for fallback lookup
    by_name: Dict[str, List[Tuple[str, str]]] = defaultdict(list)
    for mod_k, defs_map in prop_defs_by_mod.items():
        for dname, dbody in defs_map.items():
            if len(by_name[dname]) < 5:
                by_name[dname].append((mod_k, dbody))

    dag = {
        "version": "2.2-module-dag",
        "target_theorem": target_module,
        "metadata": {
            "authors": ["Levent Alpoege", "Claude (Anthropic)"],
            "description": "Riemann Hypothesis & Generalized Riemann Hypothesis Lean 4 formalization (tamnd/riemann-lean, 2026-11-20)",
            "target_declaration": preferred_target_decl,
            "cone_nodes_count": len(nodes),
            "internal_modules_count": len(visited) - missing_internal,
            "barrel_modules_count": barrel_count,
            "missing_internal_modules_count": missing_internal,
            "external_imports_count": len(mathlib_modules),
            "prop_def_modules_count": len(prop_defs_by_mod),
            "extraction_time_seconds": round(time.time() - t0, 2),
        },
        "nodes": nodes,
    }
    prop_index = {"by_mod": prop_defs_by_mod, "by_name": dict(by_name)}

    print(
        f"[GRHExtractor v2] Done in {time.time()-t0:.2f}s! "
        f"Internal: {len(visited) - missing_internal}, Barrels: {barrel_count}, Missing: {missing_internal}, PropDef modules: {len(prop_defs_by_mod)}",
        flush=True,
    )
    return dag, prop_index


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Extract module-level DAG + Prop definitions from tamnd/riemann-lean")
    parser.add_argument("--repo", default="~/riemann-lean", help="Path to cloned riemann-lean repo")
    parser.add_argument("--target", default="Main", help="Root Lean module")
    parser.add_argument("--target-decl", default="LFunction_eq_zero_re", help="Preferred theorem declaration inside root module")
    parser.add_argument("--max-nodes", type=int, default=None, help="Optional cap for quick tests")
    parser.add_argument("--output", default="riemann_grh_cone.json", help="Output DAG JSON path")
    parser.add_argument("--prop-defs-output", default="riemann_prop_defs.json", help="Output Prop definitions index JSON path")
    args = parser.parse_args()

    dag, prop_index = extract_grh_dag(
        args.repo,
        target_module=args.target,
        preferred_target_decl=args.target_decl,
        max_nodes=args.max_nodes,
    )

    out_path = Path(args.output).expanduser()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(dag, f, ensure_ascii=False)
    print(f"[GRHExtractor v2] Saved DAG to {out_path} ({os.path.getsize(out_path) / (1024*1024):.2f} MB)", flush=True)

    prop_path = Path(args.prop_defs_output).expanduser()
    with open(prop_path, "w", encoding="utf-8") as f:
        json.dump(prop_index, f, ensure_ascii=False)
    print(f"[GRHExtractor v2] Saved Prop defs to {prop_path} ({os.path.getsize(prop_path) / (1024*1024):.2f} MB)", flush=True)
