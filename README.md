# interpretMath

A **zero-data-leakage** neuro-symbolic pipeline to **decompile, partition, compress, and audit** massive Lean 4 formal proofs (from tens of thousands to tens of millions of lines) into a **structured mathematical monograph** and an **interactive Proof Atlas**.

📘 **Mathematical Exposition of the GRH Proof (Journal / Referee Edition — English & French):**
- 🇬🇧 **English:** [**`MATHEMATICAL_EXPOSITION_GRH.md`**](MATHEMATICAL_EXPOSITION_GRH.md) | [**`paper/mathematical_exposition_grh_en.pdf`**](paper/mathematical_exposition_grh_en.pdf) ([`.tex` source](paper/mathematical_exposition_grh_en.tex))
- 🇫🇷 **Français :** [**`ANALYSE_MATHEMATIQUE_GRH.md`**](ANALYSE_MATHEMATIQUE_GRH.md) | [**`paper/analyse_mathematique_preuve_grh.pdf`**](paper/analyse_mathematique_preuve_grh.pdf) ([`.tex` source](paper/analyse_mathematique_preuve_grh.tex))

📄 **Methodological Paper on `interpretMath` v8.6 (French):** [**`ARTICLE.md`**](ARTICLE.md)

---

## Key Benchmarks (v8.6)

| Lean 4 Corpus | Internal DAG Size | Louvain Modularity $Q(K^*)$ | Extracted Gateways | Generated Monograph |
| :--- | ---: | ---: | ---: | :--- |
| **Generalized Riemann Hypothesis (`riemann-lean`)** | **174,764 modules** (17.37M LoC) | **$0.79154$** ($K^* = 10$) | **30** (1 Apex + 18 Shapley $D+F$ + 11 Pillars) | [`blind_monograph_grh_v86.pdf`](examples/blind_monograph_grh_v86.pdf) (19 pp.) |
| **Fermat's Last Theorem (`fermats-last-theorem`)** | **29,489 theorems** | **$0.73272$** ($K^* = 10$) | **19** | [`blind_monograph_anthropic_flt.pdf`](examples/blind_monograph_anthropic_flt.pdf) (67 pp.) |

---

## Pipeline Architecture (v8.6)

```text
          [ Lean 4 Corpus (.lean / .olean) ]
                          │
                          ▼
   [ 1. Cone Extractors (services/grh_extractor.py, lean-extractor/) ]
     - Exact transitive closure from the target theorem
     - Filtering of pure-import "barrel" modules
     - Indexing of `def / abbrev : Prop` predicates
                          │
                          ▼
   [ 2. Deterministic Topological Engine (services/blind_engine.py & crates/proof-compressor) ]
     - Unitary wrapper contraction (dom(A) - dom(B) = 1)
     - Unsupervised partitioning via pure Louvain modularity Q(K*)
     - Intra-community pillars: Lengauer-Tarjan dominator tree + Kneedle
     - Global assembly gearbox: Exact Shapley cone flow (D + F)
     - Full anonymization (lem_00001..lem_N) + 1-level terminal unfolding
                          │
                          ▼
   [ 3. Blinded Local Informalization (Ollama - e.g. deepseek-r1:14b) ]
     - Zero identifiers leaked to the LLM (no author or theorem names)
     - Mathematical translation derived strictly from Lean 4 type signatures
                          │
            ┌─────────────┴─────────────┐
            ▼                           ▼
 [ 4. LaTeX / PDF Monograph ]    [ 5. Web Proof Atlas ]
   services/blind_latex_generator   viewer/index.html
```

---

## Repository Structure

- [`MATHEMATICAL_EXPOSITION_GRH.md`](MATHEMATICAL_EXPOSITION_GRH.md) & [`paper/mathematical_exposition_grh_en.pdf`](paper/mathematical_exposition_grh_en.pdf) — Self-contained mathematical exposition, Rosetta Stone, and 3-point referee verification protocol for the 17.37M-LoC `riemann-lean` GRH proof (also available in French in [`ANALYSE_MATHEMATIQUE_GRH.md`](ANALYSE_MATHEMATIQUE_GRH.md)).
- [`ARTICLE.md`](ARTICLE.md) — Detailed technical write-up of the v8.6 pipeline, the "diamond trap" resolution via Shapley cone flow $D+F$, and the static audit of all 175,187 Lean 4 source files.
- [`services/`](services/)
  - [`blind_engine.py`](services/blind_engine.py) — Universal blind neuro-symbolic decompiler (Louvain $Q(K^*)$, Lengauer-Tarjan, Shapley cone flow $D+F$, Kneedle elbow detection, anonymization, and Ollama annotation cache).
  - [`blind_latex_generator.py`](services/blind_latex_generator.py) — Typographically safe, compact LaTeX monograph generator (AST/Unicode escaping, Lean identifier hyphenation, `pdflatex` compilation).
  - [`grh_extractor.py`](services/grh_extractor.py) — High-performance extractor for massive Lean 4 repositories (175k+ files) with `Prop` definition indexing.
  - [`anthropic_flt_extractor.py`](services/anthropic_flt_extractor.py) — Cone extractor for the Fermat's Last Theorem Lean 4 corpus.
- [`crates/proof-compressor/`](crates/proof-compressor/) — Deterministic Rust engine for DAG compression, E-graph simplification (`egg`), anti-unification, and Lean kernel fuzzing.
- [`lean-extractor/`](lean-extractor/) — Lean 4 metaprogramming exporter.
- [`viewer/`](viewer/) — Interactive web visualizer for exploring proof DAGs.
- [`examples/`](examples/) — Compiled PDF/LaTeX monographs (`blind_monograph_grh_v86.pdf`, `blind_monograph_anthropic_flt.pdf`), hierarchical JSON graphs, and sample DAGs.

---

## Quick Start

### Prerequisites
- **Python 3.10+** (or [`uv`](https://github.com/astral-sh/uv))
- **Ollama** (local at `http://localhost:11434` or remote via the `OLLAMA_URL` environment variable), e.g. with `deepseek-r1:14b`
- **LaTeX distribution** (`pdflatex` via TeX Live or MiKTeX) to compile PDFs
- **Rust / Cargo** (optional, for `crates/proof-compressor`)

### 1. Extract the dependency cone of a Lean 4 repository
```bash
uv run python services/grh_extractor.py \
  --repo-dir /path/to/riemann-lean \
  --output examples/riemann_grh_cone.json \
  --prop-defs-output examples/riemann_prop_defs.json
```

### 2. Run blind neuro-symbolic decompilation
To run only the topological analysis (Louvain + dominators + Shapley $D+F$ flow) without calling an LLM, add `--dry-run`:
```bash
uv run python services/blind_engine.py \
  --input examples/riemann_grh_cone.json \
  --prop-defs examples/riemann_prop_defs.json \
  --output examples/blind_hierarchical_grh_v86.json \
  --tex-output examples/blind_monograph_grh_v86.tex \
  --cache-prefix grh_v8_6 \
  --ollama-url http://localhost:11434 \
  --model deepseek-r1:14b
```

### 3. Compile the PDF monograph
```bash
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
```

### 4. Run the Rust compressor and test suite
```bash
cargo test --manifest-path crates/proof-compressor/Cargo.toml
```

---

## Citation

If you use `interpretMath` or the mathematical expositions in your research, please cite [`CITATION.cff`](CITATION.cff) (DOI: [`10.5281/zenodo.24714161`](https://doi.org/10.5281/zenodo.24714161)).
