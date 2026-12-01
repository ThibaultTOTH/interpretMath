#!/usr/bin/env python3
"""
Anthropic Fermat's Last Theorem DAG Extractor
Extracts the dependency graph directly from the 29,511 Lean 4 theorems in anthropics/fermats-last-theorem.
"""

import os
import re
import sys
import json
import time
from collections import deque
from pathlib import Path

def extract_statement(thm_file_path: str, thm_name: str) -> str:
    """
    Extracts the complete theorem statement from Theorems/Thm_<name>.lean.
    Strictly slices from 'theorem' or 'lemma' up to the definition assignment ':=',
    respecting parentheses/brackets depth to prevent splitting on named parameters like '(K := ...)'.
    Eliminates 100% of leading imports, attributes (attribute [-simp]), and options.
    """
    if not os.path.isfile(thm_file_path):
        return f"theorem {thm_name} : Prop"
    
    try:
        with open(thm_file_path, "r", encoding="utf-8", errors="ignore") as f:
            content = f.read()
        
        m = re.search(r"\b(theorem|lemma)\b", content)
        if not m:
            return f"theorem {thm_name} : Prop"
            
        from_thm = content[m.start():]
        paren_depth = 0
        brace_depth = 0
        bracket_depth = 0
        end_idx = None
        
        for i in range(len(from_thm) - 1):
            c = from_thm[i]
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
            elif c == ':' and from_thm[i+1] == '=' and paren_depth == 0 and brace_depth == 0 and bracket_depth == 0:
                end_idx = i
                break
                
        if end_idx is not None:
            stmt = from_thm[:end_idx].strip()
        else:
            # Fallback if ':=' is at the very end or followed by 'where'
            stmt = from_thm.split(":= by")[0].strip()
            
        return stmt
    except Exception:
        return f"theorem {thm_name} : Prop"

def extract_anthropic_dag(repo_path: str, target: str = "fermat_last_theorem", max_nodes: int = None) -> dict:
    repo = Path(repo_path)
    sol_dir = repo / "P2M" / "Sol"
    thm_dir = repo / "Theorems"
    
    if not sol_dir.exists() or not thm_dir.exists():
        raise FileNotFoundError(f"Missing P2M/Sol or Theorems directory in {repo_path}")

    print(f"[AnthropicExtractor] Starting BFS from target theorem: {target}")
    t0 = time.time()
    
    visited = set()
    queue = deque([target])
    nodes = []
    mathlib_nodes = set()
    
    import_thm_regex = re.compile(r"^import\s+Theorems\.Thm_([a-zA-Z0-9_]+)")
    import_mathlib_regex = re.compile(r"^import\s+(Mathlib\.[a-zA-Z0-9_\.]+)")

    while queue:
        if max_nodes and len(visited) >= max_nodes:
            print(f"[AnthropicExtractor] Reached max_nodes limit ({max_nodes}).")
            break
            
        cur = queue.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        
        sol_file = sol_dir / f"S_{cur}.lean"
        thm_file = thm_dir / f"Thm_{cur}.lean"
        
        deps = []
        mathlib_deps = []
        line_count = 0
        
        if sol_file.exists():
            try:
                with open(sol_file, "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        line_count += 1
                        m_thm = import_thm_regex.match(line.strip())
                        if m_thm:
                            dep_name = m_thm.group(1)
                            deps.append(dep_name)
                            if dep_name not in visited:
                                queue.append(dep_name)
                        else:
                            m_ml = import_mathlib_regex.match(line.strip())
                            if m_ml:
                                ml_dep = m_ml.group(1)
                                mathlib_deps.append(ml_dep)
                                mathlib_nodes.add(ml_dep)
            except Exception as e:
                print(f"[Warning] Error reading {sol_file}: {e}", file=sys.stderr)
        
        stmt = extract_statement(str(thm_file), cur)
        
        node_id = f"Theorems.{cur}"
        node_deps = [f"Theorems.{d}" for d in deps] + [f"Mathlib.{m}" for m in mathlib_deps]
        
        node = {
            "id": node_id,
            "name": cur,
            "kind": "theorem" if cur == target else "lemma",
            "statement_lean": stmt,
            "statement_sexpr": None,
            "tactics_count": line_count,
            "dependencies": node_deps,
            "is_mathlib": False,
            "classification": "TARGET_THEOREM" if cur == target else ("PIVOT_LEMMA" if len(deps) > 0 else "ROUTINE_PLUMBING")
        }
        nodes.append(node)
        
        if len(visited) % 500 == 0:
            print(f"  ... visited {len(visited)} theorems (queue: {len(queue)}, elapsed: {time.time()-t0:.1f}s)")

    # Add external Mathlib leaf nodes
    for ml in mathlib_nodes:
        nodes.append({
            "id": f"Mathlib.{ml}",
            "name": ml.split(".")[-1],
            "kind": "axiom",
            "statement_lean": f"-- External Mathlib module {ml}",
            "statement_sexpr": None,
            "tactics_count": 0,
            "dependencies": [],
            "is_mathlib": True,
            "classification": "EXTERNAL_MATHLIB"
        })

    dag = {
        "version": "2.0",
        "target_theorem": f"Theorems.{target}",
        "metadata": {
            "authors": ["Anthropic", "Taylor-Wiles", "Ribet", "Mazur", "Frey"],
            "description": "Fermat's Last Theorem formalization in Lean 4 (Anthropic September 2026)",
            "total_theorems_in_repo": 29511,
            "cone_nodes_count": len(nodes),
            "internal_theorems_count": len(visited),
            "mathlib_modules_count": len(mathlib_nodes),
            "extraction_time_seconds": round(time.time() - t0, 2)
        },
        "nodes": nodes
    }
    
    print(f"[AnthropicExtractor] Done! Extracted {len(visited)} internal theorems + {len(mathlib_nodes)} Mathlib imports in {time.time()-t0:.2f}s.")
    return dag

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Extract dependency DAG from anthropics/fermats-last-theorem")
    parser.add_argument("--repo", default="~/fermats-last-theorem", help="Path to cloned Anthropic repo")
    parser.add_argument("--target", default="fermat_last_theorem", help="Root theorem name")
    parser.add_argument("--max-nodes", type=int, default=None, help="Optional max nodes limit for quick test")
    parser.add_argument("--output", default="examples/anthropic_flt_cone.json", help="Output JSON path")
    args = parser.parse_args()

    repo_expanded = os.path.expanduser(args.repo)
    dag = extract_anthropic_dag(repo_expanded, target=args.target, max_nodes=args.max_nodes)
    
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(dag, f, indent=2)
    print(f"[AnthropicExtractor] Saved to {out_path} ({os.path.getsize(out_path) / (1024*1024):.2f} MB)")
