# interpretMath

Pipeline neuro-symbolique **sans fuite sémantique (*zero data leakage*)** pour **décompiler, partitionner, compresser et auditer** des preuves formelles géantes en Lean 4 (dizaines de milliers à dizaines de millions de lignes) sous la forme d'une **monographie mathématique structurée** et d'un **Atlas de Preuve interactif**.

📘 **Exposé mathématique de la preuve de GRH (format revue de mathématiques) :**
- [**`ANALYSE_MATHEMATIQUE_GRH.md`**](ANALYSE_MATHEMATIQUE_GRH.md) — Analyse mathématique complète (critère de Landau sur fenêtres $[Y, Y^{3/2}]$, sommes de Chebyshev pondérées en $(3o+1)^{-1}$, fenêtre automorphe `VWin` au seuil $401$, couplage d'Arakelov–Moriwaki / Siegel–Weil / Fourier / Bhatt–Scholze et dictionnaire formel)
- [**`paper/analyse_mathematique_preuve_grh.pdf`**](paper/analyse_mathematique_preuve_grh.pdf) — Version PDF typographiée LaTeX/TikZ prête pour relecture mathématique ([source `.tex`](paper/analyse_mathematique_preuve_grh.tex))

📄 **Documentation méthodologique du moteur `interpretMath` v8.6 :** [**`ARTICLE.md`**](ARTICLE.md)

---

## Résultats Phares (v8.6)

| Corpus Lean 4 | Taille du DAG interne | Modularité Louvain $Q(K^*)$ | Carrefours extraits | Monographie générée |
| :--- | ---: | ---: | ---: | :--- |
| **Hypothèse de Riemann Généralisée (`riemann-lean`)** | **174 764 modules** (17,37M lignes) | **$0{,}79154$** ($K^* = 10$) | **30** (1 Apex + 18 Shapley $D+F$ + 11 Piliers) | [`blind_monograph_grh_v86.pdf`](examples/blind_monograph_grh_v86.pdf) (19 p.) |
| **Dernier Théorème de Fermat (`fermats-last-theorem`)** | **29 489 théorèmes** | **$0{,}73272$** ($K^* = 10$) | **19** | [`blind_monograph_anthropic_flt.pdf`](examples/blind_monograph_anthropic_flt.pdf) (67 p.) |

---

## Architecture du Pipeline (v8.6)

```text
          [ Corpus Lean 4 (.lean / .olean) ]
                          │
                          ▼
   [ 1. Extracteurs de cône (services/grh_extractor.py, lean-extractor/) ]
     - Fermeture transitive exacte depuis le théorème cible
     - Filtrage des modules "barrels" (imports purs)
     - Indexation des prédicats `def / abbrev : Prop`
                          │
                          ▼
   [ 2. Moteur Topologique Déterministe (services/blind_engine.py & crates/proof-compressor) ]
     - Contraction des wrappers unitaires (dom(A) - dom(B) = 1)
     - Partitionnement non supervisé par modularité de Louvain pure Q(K*)
     - Piliers intra-communautés : Arbre des dominateurs (Lengauer-Tarjan) + Kneedle
     - Boîte d'assemblage globale : Flux fractionnaire de cône de Shapley (D + F)
     - Anonymisation intégrale (lem_00001..lem_N) + dépliage terminal d'ordre 1
                          │
                          ▼
   [ 3. Informalisation Locale à l'Aveugle (Ollama - ex. deepseek-r1:14b) ]
     - Zéro identifiant divulgué au LLM (aucun nom d'auteur ni de théorème)
     - Traduction mathématique fondée exclusivement sur les types Lean 4
                          │
            ┌─────────────┴─────────────┐
            ▼                           ▼
 [ 4. Monographie LaTeX / PDF ]   [ 5. Proof Atlas Web ]
   services/blind_latex_generator   viewer/index.html
```

---

## Structure du Dépôt

- [`ARTICLE.md`](ARTICLE.md) — Analyse détaillée du pipeline v8.6, résolution du « piège du diamant » par le flux de Shapley $D+F$, reconstruction en 4 étages de la preuve de GRH et audit formel des 175 187 fichiers Lean 4.
- [`services/`](services/)
  - [`blind_engine.py`](services/blind_engine.py) — Décompilateur neuro-symbolique universel à l'aveugle (Louvain $Q(K^*)$, Lengauer-Tarjan, flux de Shapley $D+F$, coude de Kneedle, anonymisation et cache d'annotations Ollama).
  - [`blind_latex_generator.py`](services/blind_latex_generator.py) — Générateur de monographies LaTeX compactes et typographiquement sûres (échappement AST/Unicode, césure des identifiants Lean, compilation `pdflatex`).
  - [`grh_extractor.py`](services/grh_extractor.py) — Extracteur haute performance pour dépôts Lean 4 massifs (175k+ fichiers) avec indexation des définitions `Prop`.
  - [`anthropic_flt_extractor.py`](services/anthropic_flt_extractor.py) — Extracteur de cône pour le corpus Lean 4 du Dernier Théorème de Fermat.
- [`crates/proof-compressor/`](crates/proof-compressor/) — Moteur Rust déterministe de compression de DAG, simplification par E-graphs (`egg`), anti-unification et fuzzing de noyau Lean.
- [`lean-extractor/`](lean-extractor/) — Extracteur par méta-programmation Lean 4.
- [`viewer/`](viewer/) — Visualiseur interactif Web pour explorer un DAG de preuves.
- [`examples/`](examples/) — Monographies PDF/LaTeX compilées (`blind_monograph_grh_v86.pdf`, `blind_monograph_anthropic_flt.pdf`), graphes hiérarchiques JSON et exemples de test.

---

## Guide d'Exécution Rapide

### Prérequis
- **Python 3.10+** (ou [`uv`](https://github.com/astral-sh/uv))
- **Ollama** (local sur `http://localhost:11434` ou distant via la variable d'environnement `OLLAMA_URL`), avec par exemple `deepseek-r1:14b`
- **Distribution LaTeX** (`pdflatex` via TeX Live ou MiKTeX) pour compiler les PDF
- **Rust / Cargo** (optionnel, pour `crates/proof-compressor`)

### 1. Extraire le cône de dépendances d'un dépôt Lean 4
```bash
uv run python services/grh_extractor.py \
  --repo-dir /chemin/vers/riemann-lean \
  --output examples/riemann_grh_cone.json \
  --prop-defs-output examples/riemann_prop_defs.json
```

### 2. Lancer la décompilation neuro-symbolique à l'aveugle
Pour tester uniquement l'analyse topologique (Louvain + dominateurs + flux de Shapley $D+F$) sans appel LLM, ajoutez `--dry-run` :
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

### 3. Compiler la monographie PDF
```bash
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
```

### 4. Exécuter le compresseur Rust et sa suite de tests
```bash
cargo test --manifest-path crates/proof-compressor/Cargo.toml
```
