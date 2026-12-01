# Décompilation neuro-symbolique à l'aveugle et audit formel d'une preuve Lean 4 de 17,4 millions de lignes de l'Hypothèse de Riemann Généralisée (GRH)

**Auteur :** Thibault Toth (`interpretMath` v8.6)  
**Artefacts générés :**
- Monographie GRH / RH (19 pages, v8.6) : [`examples/blind_monograph_grh_v86.pdf`](examples/blind_monograph_grh_v86.pdf) ([source LaTeX](examples/blind_monograph_grh_v86.tex))
- Monographie Dernier Théorème de Fermat — corpus Anthropic (67 pages) : [`examples/blind_monograph_anthropic_flt.pdf`](examples/blind_monograph_anthropic_flt.pdf) ([source LaTeX](examples/blind_monograph_anthropic_flt.tex))

---

## Résumé exécutif

Lorsqu'une preuve formelle certifiée en Lean 4 atteint **175 187 fichiers et 17,37 millions de lignes de code** — comme la formalisation de l'Hypothèse de Riemann (RH) et de l'Hypothèse de Riemann Généralisée (GRH) publiée en novembre 2026 (`riemann-lean`, Levent Alpöge & Claude) — la vérification par le noyau logique et la compréhension mathématique humaine divergent radicalement. Un noyau Lean garantit la correction locale de chaque inférence, mais aucun relecteur humain ne peut parcourir linéairement 174 764 modules internes pour identifier **comment** la preuve fonctionne, ni vérifier d'un coup d'œil si le théorème final ou la méta-programmation dissimulent un biais d'énoncé.

Cet article présente **`interpretMath` (v8.6)**, un décompilateur neuro-symbolique fonctionnant **strictement à l'aveugle** (*zero data leakage*, zéro heuristique spécifique au domaine) qui transforme un graphe orienté acyclique (DAG) de centaines de milliers de théorèmes Lean 4 en une monographie mathématique lisible de moins de 20 pages, ainsi que les conclusions de notre **audit formel du code source** de `riemann-lean`.

| Corpus Lean 4 analysé | Modules internes atteignables | Profondeur max | Communautés Louvain ($K^*$) | Modularité pure $Q(K^*)$ | Carrefours extraits | Monographie compilée |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Dernier Théorème de Fermat** (`fermats-last-theorem`) | 29 489 | 38 | 10 | $0{,}73272$ | 19 | [67 pages PDF](examples/blind_monograph_anthropic_flt.pdf) |
| **Hypothèse de Riemann Généralisée** (`riemann-lean`) | 174 764 | 43 | 10 | $0{,}79154$ | 30 (1 Apex + 18 Assemblage + 11 Piliers) | [19 pages PDF](examples/blind_monograph_grh_v86.pdf) |

Deux résultats principaux se dégagent de cette étude :

1. **Méthodologie (résolution du « piège du diamant ») :** Les algorithmes classiques de détection de goulots d'étranglement par arbre des dominateurs (Lengauer-Tarjan) capturent les moteurs verticaux isolés mais deviennent aveugles aux carrefours d'assemblage dès que plusieurs branches partagent un socle commun en amont (leurs volumes dominés s'effondrent à $1$ ou $3$ malgré des cônes de $146\,000$ à $170\,000$ lemmes). Nous introduisons le **flux fractionnaire de cône de Shapley ($D + F$)**, une mesure d'articulation bidirectionnelle sans hyperparamètre qui fait immédiatement émerger les **18 théorèmes exacts de la « boîte de vitesses » centrale** reliant les 10 communautés mathématiques de la preuve.
2. **Audit mathématique et formel de `riemann-lean` :** L'architecture reconstruite révèle une preuve arithmético-automorphe en **4 étages** (représentations de Galois par formule de Lefschetz holomorphe et relèvement thêta $\to$ ouverture d'une fenêtre automorphe au seuil $C_t = 401$ $\to$ couplage d'Arakelov/Moriwaki, d'analyse harmonique de Fourier, d'intégrales de Siegel-Weil et de bornes cristallines $p$-adiques $C \ge 40$ $\to$ élimination des zéros pour $\operatorname{Re}(s) > 1/2$ et symétrie fonctionnelle). L'audit intégral des 175 187 fichiers confirme **zéro `axiom`, zéro `sorry`, zéro `native_decide`, zéro contournement du compilateur**, l'utilisation directe des définitions officielles de `Mathlib` (`RiemannHypothesis` et `DirichletCharacter.LFunction`), et le fait que les structures internes nommées `OpenLiteratureStatements` et `OpenImageCondition` sont démontrées et instanciées inconditionnellement à l'intérieur du dépôt.

---

## 1. Le défi de la décompilation formelle sans fuite sémantique

Résumer automatiquement une preuve formelle massive soulève deux écueils opposés :

- **L'explosion combinatoire du graphe :** Dans `riemann-lean`, le théorème racine `Main.LFunction_eq_zero_re` dépend transitivement de **174 764 modules internes** (plus 348 imports externes `Mathlib`). Sélectionner les nœuds par simple degré entrant met en avant des lemmes utilitaires élémentaires importés partout (`Basic`, `Defs`), tandis qu'un parcours en largeur depuis la racine s'enlise dans des couches administratives de réexportation.
- **L'hallucination par mémorisation (*Data Leakage*) :** Si l'on soumet à un LLM un identifiant tel que `RiemannHypothesisOfEveryCharacter` ou `GaloisRepresentationsOfThetaLift`, le modèle récite la littérature mathématique connue au lieu de traduire fidèlement ce qui est réellement écrit dans le terme de type Lean 4. Cela rend l'outil inutilisable pour auditer une preuve nouvelle ou détecter un énoncé tronqué (*statement hacking*).

Le pipeline `interpretMath` résout ces deux problèmes en séparant strictement **l'analyse topologique exacte du DAG** (qui sélectionne ~30 nœuds cardinaux sur 174 764 sans aucune liste de mots-clés) et **l'informalisation locale à l'aveugle** par un petit modèle de raisonnement local (`deepseek-r1:14b` via Ollama sur une simple RTX 5070 12 Go).

---

## 2. Architecture du moteur `interpretMath` v8.6

### 2.1 Extraction rapide, filtrage des *barrels* et contraction unitaire

Sur `riemann-lean` (un théorème ou une définition principale par fichier `.lean`), l'extracteur [`services/grh_extractor.py`](services/grh_extractor.py) analyse en **37,6 secondes** les 175 187 fichiers, résout la fermeture transitive exacte du cône de `Main` (**174 764 modules internes**), et indexe les **10 734 modules** définissant des prédicats `def` / `abbrev : Prop := ...`.

Deux nettoyages purement structurels éliminent le bruit administratif généré par la découpe mécanique du code :
- **Élagage des *barrels* :** Les 209 fichiers composés uniquement d'`import` sans aucune déclaration logique sont marqués `is_barrel = True` et exclus des candidats pivots.
- **Contraction des *wrappers* unitaires :** Lorsqu'un nœud $A$ domine strictement un unique enfant $B$ avec $\text{dom}(A) - \text{dom}(B) = 1$ (schéma typique `*Wrapper` $\to$ `*Proof` ou `*Statement` $\to$ `*Impl`), la paire est contractée sur le théorème porteur de la substance mathématique. Sur `riemann-lean`, cette règle élague **7 810 doublons administratifs** sans perdre aucune ramification logique.

### 2.2 Anonymisation intégrale et dépliage terminal d'ordre 1

Avant tout appel au LLM :
1. Chaque module interne est renommé de manière déterministe `lem_00001` à `lem_174764` (trié par cône décroissant).
2. Tous les noms de théorèmes, d'auteurs ou de conjectures présents dans les identifiants (`Riemann`, `Dirichlet`, `Fermat`, `Wiles`, `Langlands`, `Shimura`, `Galois`, `Lefschetz`, `Moriwaki`, etc.) sont anonymisés par expression régulière en jetons neutres (`obj_...`), tout en préservant les constructeurs mathématiques standards de `Mathlib` (`Complex`, `Real`, `Nat`, `Matrix`, `MeasureTheory`).
3. **Dépliage ciblé de la conclusion terminale (`extract_terminal_conclusion`) :** Dans les preuves modulaires géantes, de nombreux carrefours concluent sur un prédicat-enveloppe opaque (p. ex. `UpperTheory.EveryCharacter` ou `ElementDenominator.Conclusion2 D C`). Un dépliage naïf de toutes les définitions présentes dans la signature noie le modèle sous les hypothèses techniques en amont (comme `LocalEulerCharK`). `interpretMath` v8.6 découpe la signature au niveau de parenthésage $0$ après la **dernière flèche `→`** et ne déplie d'un niveau que les prédicats `Prop` figurant dans cette conclusion terminale.

> **Preuve directe de l'absence de fuite sémantique :** Sur le carrefour `lem_00010` (`TopMainZj`), dont la conclusion dépliée s'écrit `∀ ψ : PChar, VWinAt ψ 401`, le LLM local — privé du nom de déclaration `automorphic_window_of_inputs` — a traduit `VWinAt` par *« point de victoire 401 »* (*Win* = victoire) au lieu de *« fenêtre automorphe au seuil 401 »* (*Win* = *Window*). Ce marqueur atteste que le modèle n'a accès qu'aux types formels anonymisés.

### 2.3 Découverte non supervisée des domaines mathématiques par modularité de Louvain

Le graphe de dépendances non orienté est partitionné par maximisation pure de la modularité de Newman-Girvan $Q(K)$ (sans pondération heuristique ni nombre de chapitres imposé). Sur les deux corpus testés — Fermat (29 489 nœuds) et GRH (174 764 nœuds) — l'optimum global converge organiquement vers **$K^* = 10$ communautés** avec une modularité exceptionnellement élevée sur GRH (**$Q = 0{,}79154$**), confirmant une architecture fortement modulaire. Chaque communauté est étiquetée automatiquement par le score TF-IDF de ses constructeurs de types `PascalCase` extraits de l'AST.

---

## 3. Le « piège du diamant » et le flux de cône de Shapley ($D + F$)

### 3.1 Pourquoi l'arbre des dominateurs échoue sur les carrefours d'assemblage

Dans une première version du moteur (v8.4), la sélection des théorèmes pivots reposait sur l'arbre des dominateurs de Lengauer-Tarjan combiné à la détection de courbure maximale de Kneedle. Un nœud $u$ domine $w$ si *tout* chemin depuis la racine `Main` vers $w$ passe obligatoirement par $u$.

Sur une preuve en arbre, le volume dominé $\text{dom}(u)$ coïncide avec la taille du cône de prémisses $\text{cone}(u)$. Mais dans un DAG mathématique réel, les grands théorèmes d'assemblage forment des **diamants** : deux branches parallèles issues du sommet réutilisent toutes deux la même théorie fondamentale en aval (algèbre linéaire adélique, représentations de Galois, mesures de Haar). Dès qu'un second chemin contourne $u$ pour atteindre ses prémisses, ces prémisses cessent d'être *exclusivement* dominées par $u$ et remontent jusqu'au dominateur commun supérieur :

| Théorème carrefour | Profondeur | Cône réel $\text{cone}(v)$ | Chapitres couverts | Volume dominé $\text{dom}(v)$ | Diagnostic Lengauer-Tarjan |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `MainConclusion` (`lem_00015`) | 4 | **174 751** (99,99 %) | 10 / 10 | 4 469 | Sous-évalué ($\times 39$) |
| `CorGKOf` (`lem_00005`) | 2 | **170 284** (97,44 %) | 10 / 10 | **1** | Totalement invisible |
| `EveryCharacterOfLiteratureOfVWin` (`lem_00041`) | 5 | **150 885** (86,34 %) | 9 / 10 | 4 467 | Sous-évalué ($\times 34$) |
| `TemperedProductOfSquareIntegrable` (`lem_00028`) | 4 | **146 269** (83,70 %) | 9 / 10 | **3** | Totalement invisible |
| `EveryCharacterE` (`lem_00255`) | 5 | **100 448** (57,48 %) | 8 / 10 | 404 | Élagué sous le coude |
| `NonemptyHypsOfPublishedUE` (`lem_01452`) | 6 | **68 154** (39,00 %) | 7 / 10 | **1** | Totalement invisible |

Résultat : l'arbre des dominateurs isolait parfaitement les **piliers internes** propres à chaque chapitre, mais effaçait toute la « boîte de vitesses » centrale qui couple ces chapitres pour démontrer `UpperTheory.EveryCharacter`.

### 3.2 Formulation mathématique du score d'articulation bidirectionnelle $D + F$

Pour traverser les diamants sans gonfler artificiellement ni les « tuyaux » séquentiels (passe-plats à un seul parent) ni les micro-lemmes utilitaires en feuille de graphe, nous propageons depuis la racine ($\text{flow}(\text{Main}) = 1$) un **flux fractionnaire pondéré par la valeur de Shapley des cônes**.

Lorsqu'un théorème $v$ s'appuie sur des prémisses directes $u_1, \dots, u_k$, les cônes $\text{anc}(u_i)$ se chevauchent massivement. Attribuer à $u_i$ un poids proportionnel à $|\text{anc}(u_i)|$ compterait plusieurs fois le socle partagé. En revanche, si un ancêtre $x \in \text{anc}(v)$ est accessible via $m_v(x) = |\{i \in \{1,\dots,k\} : x \in \text{anc}(u_i)\}|$ prémisses directes de $v$, la valeur de Shapley exacte du jeu coopératif d'union de cônes partage équitablement le crédit $1/m_v(x)$ entre ces $m_v(x)$ branches :

$$w(v \to u_i) = \sum_{x \in \text{anc}(u_i)} \frac{1}{m_v(x)}, \qquad \sum_{i=1}^{k} w(v \to u_i) = \left|\bigcup_{i=1}^{k} \text{anc}(u_i)\right| = \text{cone}(v) - 1$$

Le flux descendant envoyé de $v$ vers $u_i$ s'écrit alors :

$$f(v \to u_i) = \text{flow}(v) \cdot \frac{w(v \to u_i)}{\sum_{j=1}^{k} w(v \to u_j)}, \qquad \text{flow}(u) = \sum_{v \in \text{cons}(u)} f(v \to u) \in [0, 1]$$

Nous combinons ensuite deux quantités duales, homogènes à $\text{flux} \times \text{fraction du graphe} \in [0, 1]$ et sans aucun coefficient arbitraire :

1. **Synthèse amont ($S_{\text{synth}}$ — fusion de branches distinctes sous $v$) :**
   $$S_{\text{synth}}(v) = \text{flow}(v) \times \frac{\text{cone}(v) - \max_{u \in \text{prém}(v)} \text{cone}(u)}{N}$$
2. **Reconvergence aval ($S_{\text{diam}}$ — diamant partagé par plusieurs consommateurs au-dessus de $v$) :**
   $$S_{\text{diam}}(v) = \left(\text{flow}(v) - \max_{w \in \text{cons}(v)} f(w \to v)\right) \times \frac{\text{cone}(v)}{N}$$

$$\text{Score}_{D+F}(v) = S_{\text{synth}}(v) + S_{\text{diam}}(v)$$

Un passe-plat séquentiel ($\text{cone}(v) = \text{cone}(u)+1$, un seul consommateur) obtient $\text{Score}_{D+F}(v) \approx 1/N \approx 0$ malgré un flux élevé ; un lemme utilitaire de base (`Basic`, $\text{cone} = 1$) obtient $\text{Score}_{D+F} \le 1/N$ malgré des milliers de consommateurs ; seuls les **vrais carrefours de fusion et de reconvergence macroscopiques** émergent. L'application du coude de Kneedle convexe décroissant sur les théorèmes purs (`theorem`/`lemma` vérifiant $\text{Score}_{D+F} > 1/N$, seuil détecté à $0{,}00206$) extrait exactement **18 théorèmes d'assemblage**.

### 3.3 Les 18 théorèmes de la boîte d'assemblage centrale extraits par $D + F$

| Rang | ID Anonyme | Module Lean 4 | Prof. | Cône $\text{cone}(v)$ | Dominé $\text{dom}(v)$ | Flux $\text{flow}(v)$ | $\text{Score}_{D+F}$ |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 1 | `lem_00010` | `...DenseThresholdCases.TopMainZj` | 3 | 157 199 | 8 044 | 0,4946 | **0,15411** |
| 2 | `lem_00028` | `...TemperedProductOfSquareIntegrable` | 4 | 146 269 | 3 | 0,3690 | **0,09396** |
| 3 | `lem_00015` | `...CharacterBoxes.MainConclusion` | 4 | 174 751 | 4 469 | 0,4561 | **0,04580** |
| 4 | `lem_00255` | `...FockModels.EveryCharacterE` | 5 | 100 448 | 404 | 0,1273 | **0,04034** |
| 5 | `lem_00005` | `...SmallClassNumbers.CorGKOf` | 2 | 170 284 | 1 | 0,4872 | **0,03648** |
| 6 | `lem_00041` | `...EveryCharacterOfLiteratureOfVWin` | 5 | 150 885 | 4 467 | 0,1410 | **0,03135** |
| 7 | `lem_00037` | `...GaloisRepresentationsOfThetaLift` | 4 | 60 637 | 12 266 | 0,1342 | **0,01168** |
| 8 | `lem_00011` | `...BaseChangeIdentities.DefiniteNHolds` | 3 | 34 759 | 14 | 0,0726 | **0,00821** |
| 9 | `lem_00032` | `...AutomorphyLifting.WeakOfAtt` | 4 | 23 990 | 1 | 0,0577 | **0,00565** |
| 10 | `lem_05210` | `...AutomorphicMembership.ThetaChr` | 7 | 13 799 | 1 | 0,0917 | **0,00564** |
| 11 | `lem_05216` | `...CmHostRootComplexEqPmSqrt` | 7 | 6 888 | 1 | 0,1330 | **0,00426** |
| 12 | `lem_01791` | `...GeometricRealizationOfWeightOne` | 6 | 45 068 | 10 424 | 0,0610 | **0,00383** |
| 13 | `lem_01452` | `...NonemptyHypsOfPublishedUE` | 6 | 68 154 | 1 | 0,0302 | **0,00364** |
| 14 | `lem_02133` | `...GlobalTwisting.GoodReductionCondition` | 7 | 20 846 | 1 | 0,0343 | **0,00349** |
| 15 | `lem_00302` | `...IntegralStructures.Development` | 5 | 44 056 | 1 332 | 0,0656 | **0,00284** |
| 16 | `lem_06564` | `...CountsIrreducibilityConstants` | 8 | 9 918 | 1 | 0,0498 | **0,00270** |
| 17 | `lem_02138` | `...Divisors.TupleReadBaseTupleEqFamily` | 7 | 8 693 | 1 | 0,0413 | **0,00231** |
| 18 | `lem_00741` | `...Divisors.HypothesisBundleConversions` | 6 | 23 256 | 1 | 0,0185 | **0,00230** |

---

## 4. Radiographie mathématique de la preuve de GRH en 4 étages

La réunion des 11 piliers communautaires (Lengauer-Tarjan intra-chapitre) et des 18 carrefours d'assemblage ($D + F$) expose intégralement la mécanique déductive qui relie la géométrie arithmétique au théorème final sur les fonctions $L$ de Dirichlet.

```mermaid
flowchart BT
    subgraph S1["Étage 1 : Construction Galoisienne (Ch. 3, 5)"]
        L1791["lem_01791 : GeometricRealizationOfWeightOne<br/>(Formule de Lefschetz holomorphe → GeoOne)"]
        L0302["lem_00302 : Development (Structures entières)"]
        L0037["lem_00037 : GaloisRepresentationsOfThetaLift<br/>(GeoOne + Relèvement Thêta TLiftK)"]
        L0012["lem_00012 : RowSrc (Pilier Ch. 3)<br/>∃ r : G(E,Ω) → GL_n(Q̄_ℓ), poids de Weil & HT"]
        L1791 --> L0302 --> L0037 --> L0012
    end

    subgraph S2["Étage 2 : Fenêtre Automorphe VWin au seuil 401 (Ch. 3, 9)"]
        L0011["lem_00011 : DefiniteNHolds<br/>(Changement de base isobare BaseChangeIsobaricN)"]
        L0032["lem_00032 : WeakOfAtt (Relèvement d'automorphie)"]
        L0028["lem_00028 : TemperedProductOfSquareIntegrable<br/>(Finitude cohomologique LitCoh)"]
        L0010["lem_00010 : TopMainZj<br/>UpperTheory.Top.VWin (∀ ψ, VWinAt ψ 401)"]
        L0012 --> L0010
        L0011 --> L0010
        L0032 --> L0010
        L0028 --> L0010
    end

    subgraph PILLARS["Moteurs Analytiques, Arakeloviens & p-adiques (Ch. 1, 4, 6, 7, 8, 9, 10)"]
        COV["Piliers Arakelov / Moriwaki / Hauteurs<br/>lem_101721, lem_68379, lem_01817, lem_00535 → CovolX (seuil C₀)"]
        FOUR["Piliers Analyse Harmonique & Cône Archimédien<br/>lem_07476 (OffK0Closed), lem_00469 (NeConeA)"]
        PADIC["Piliers Périodes Cristallines & Langlands Local<br/>lem_94874, lem_116027 (C ≥ 40), lem_65889 (Artin/Satake)"]
        THETA["Identités de Siegel-Weil & Groupes Orthogonaux<br/>lem_01452 (SO.HypothesesUE), lem_05210 (ThetaChr)"]
    end

    subgraph S3["Étage 3 : Jonction Centrale — Non-annulation pour Re(s) > 1/2 (Ch. 2, 3)"]
        L0255["lem_00255 : EveryCharacterE<br/>(Modèles de Fock & correspondance Thêta)"]
        L0041["lem_00041 : EveryCharacterOfLiteratureOfVWin<br/>⇒ UpperTheory.EveryCharacter : L(χ, s) ≠ 0 sur Re(s) > 1/2"]
        L0010 --> L0041
        COV --> L0255
        FOUR --> L0255
        PADIC --> L0041
        THETA --> L0255
        L0255 --> L0041
    end

    subgraph S4["Étage 4 : Entonnoir Terminal & Branche Petits Nombres de Classes"]
        L0044["lem_00044 : RiemannHypothesisOfEveryCharacter"]
        L0015["lem_00015 : MainConclusion<br/>(Décharge OpenLiteratureStatements)"]
        L0005["lem_00005 : CorGKOf<br/>(Petits nombres de classes : ClassNumberThree)"]
        L0001["lem_00001 : Main.LFunction_eq_zero_re<br/>0 < Re(s) < 1 ∧ L(χ, s) = 0 ⇒ Re(s) = 1/2"]
        L0041 --> L0044 --> L0015 --> L0001
        L0010 --> L0005
        L0011 --> L0005
        L0012 --> L0005
        L0005 --> L0001
    end
```

### Étage 1 — Construction des représentations de Galois (`GeoOne` $\to$ `RowSrc`)
Avant d'aborder les fonctions $L$, la preuve construit en interne son propre moteur galoisien :
- `lem_01791` (`GeometricRealizationOfWeightOne`, $\text{cone} = 45\,068$) applique une formule de Lefschetz holomorphe (`HolomorphicLefschetzFormula`) sur les variétés de drapeaux géométriques pour produire une réalisation en poids $1$ (`GeoOne`).
- `lem_00302` (`Development`) et `lem_00037` (`GaloisRepresentationsOfThetaLift`, $\text{cone} = 60\,637$) combinent `GeoOne` avec le relèvement thêta (`TLiftK`) pour aboutir au pilier du Chapitre 3, `lem_00012` (`RowSrc` / `galoisLocalGlobalStrong_recParameter`) : à toute représentation automorphe cuspidale algébrique régulière polarisée $\pi$ est associée une représentation galoisienne $r : G(E, \Omega) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ compatible local-global, munie de son poids de Weil entier `wt` et de ses poids de Hodge-Tate `HT`.

### Étage 2 — Ouverture de la fenêtre automorphe (`VWin` au seuil $C_t = 401$)
Le premier carrefour global révélé par $D + F$ est `lem_00010` (`TopMainZj`, $\text{Score}_{D+F} = 0{,}15411$, $\text{cone} = 157\,199$). Sa signature Lean :
```lean
theorem UpperTheory.One.Join.automorphic_window_of_inputs
  (O : UpperTheory.LiteratureTheorems.OpenImageCondition)
  (bc : PositivityTheory.Rg.BcN.BaseChangeIsobaricN)
  (gal : UpperTheory.V.Z.Win.RowT) : UpperTheory.Top.VWin
```
établit le prédicat `UpperTheory.Top.VWin`, défini dans `ExistsPageN.lean` par `∀ ψ : PChar, VWinAt ψ 401` (où `Ct = 401` est la constante explicite de fenêtre automorphe). Pour ce faire, `TopMainZj` fusionne le changement de base isobare (`lem_00011` : `DefiniteNHolds`), le relèvement d'automorphie (`lem_00032` : `WeakOfAtt`), la finitude cohomologique des produits tempérés de carré intégrable (`lem_00028` : `TemperedProductOfSquareIntegrable`, $\text{cone} = 146\,269$) et la comparaison de périodes cristallines (`SerreTate`, `PeriodComparisonHolds`).

### Étage 3 — La jonction centrale et l'exclusion des zéros hors ligne critique (`EveryCharacter`)
C'est dans `lem_00255` (`EveryCharacterE`, $\text{cone} = 100\,448$) puis `lem_00041` (`EveryCharacterOfLiteratureOfVWin`, $\text{cone} = 150\,885$) que la fenêtre automorphe `VWin` est couplée aux quatre grands piliers analytiques et géométriques pour interdire tout zéro dans le demi-plan $\operatorname{Re}(s) > 1/2$ :
1. **Géométrie d'Arakelov, positivité de Moriwaki et seuil de covolume (`CovolX`) :** Les chapitres 1, 7, 8 et 10 (`lem_101721` `GoodTowerVolumeTheorem`, `lem_68379` `HeightBoundOfDeepGood`, `lem_01817` `TopCovolSlim2Use` et `lem_00535` `CovolumeOfSlimAndHyp`) contrôlent la croissance des volumes dans les tours arithmétiques et établissent l'existence d'un seuil critique de covolume $C_0$ au-delà duquel la propriété de positivité $L_3$ est garantie.
2. **Analyse harmonique et cône archimédien non nul (`NeConeA`, `OffK0Closed`) :** Les chapitres 4 et 6 (`lem_07476` sur la décroissance de Fourier hors diagonale `FourierDecayAlt` et `lem_00469` `NonexceptionalConeArchimedean`) assurent que l'intégrale contre la mesure de Haar sur le cône non exceptionnel ne s'annule pas.
3. **Correspondance de Siegel-Weil et groupes orthogonaux (`SO.HypothesesUE`) :** `lem_01452` (`NonemptyHypsOfPublishedUE`), `lem_05210` (`ThetaChr`) et `lem_00741` (`HypothesisBundleConversions`) alignent les intégrales thêta globales et le couplage local (`ThetaIntegralsAgree`, `LocalMatching`).
4. **Bornes de périodes cristallines $p$-adiques et réciprocité locale :** Le chapitre 9 (`lem_94874` et `lem_116027` `CrystallinePeriodBoundAllConstantGeForty`) borne les dénominateurs de périodes via la caractéristique d'Euler locale pour toute constante $C \ge 40$, tandis que `lem_65889` fournit la compatibilité de Satake / Artin globale.

La conjonction de ces contraintes dans `EveryCharacterOfLiteratureOfVWin` produit `UpperTheory.EveryCharacter` : pour tout caractère de Dirichlet $\chi$ modulo $N \ge 1$ et tout $s \in \mathbb{C}$ tel que $\operatorname{Re}(s) > 1/2$ (hors le pôle trivial $\chi = 1, s = 1$), on a $L(\chi, s) \neq 0$.

### Étage 4 — L'entonnoir terminal et la branche parallèle `CorGKOf`
- `lem_00044` (`RiemannHypothesisOfEveryCharacter`) et `lem_00015` (`MainConclusion`, $\text{cone} = 174\,751$) déchargent les structures d'interface internes et déduisent à la fois `RiemannHypothesis` (pour $\zeta(s)$) et la non-annulation supérieure générale.
- Par l'équation fonctionnelle reliant $s$ et $1 - s$ dans la bande critique $0 < \operatorname{Re}(s) < 1$, l'absence de zéros sur $\operatorname{Re}(s) > 1/2$ entraîne l'absence symétrique de zéros sur $\operatorname{Re}(s) < 1/2$, d'où le théorème racine `lem_00001` (`Main.LFunction_eq_zero_re`) : $\operatorname{Re}(s) = 1/2$.
- En parallèle, `lem_00005` (`CorGKOf`, profondeur 2, $\text{cone} = 170\,284$) réutilise `TopMainZj`, `DefiniteNHolds` et `RowSrc` pour traiter les corps de petits nombres de classes (`ClassNumberThree`), rejoignant la racine au sommet du graphe.

### Synthèse des 10 communautés émergentes ($Q = 0{,}79154$)

| Chapitre | Thème AST émergent (TF-IDF) | Taille (modules) | Piliers internes retenus | Rôle mathématique identifié |
| ---: | :--- | ---: | :--- | :--- |
| **1** | `GrpObj & DegPre & IsCommMonObj` | 43 006 | `lem_101721` (`GoodTowerVolumeTheorem`) | Schémas en groupes abéliens, degrés et volumes dans les tours arithmétiques |
| **2** | `WeilTensorModels & Pl0 & IsThetaFunO` | 31 744 | `lem_00044` (`RiemannHypothesisOfEveryCharacter`) | Modèles tensoriels de Weil, séries thêta orthogonales et boîtes de caractères |
| **3** | `ConvolutionTheory & JSW & Ad3` | 26 342 | `lem_00012` (`RowSrc`) | Convolutions de Rankin-Selberg / Jacquet-Shalika, adèles et représentations de Galois |
| **4** | `FourierDecayAlt & LocNG & LFlag` | 15 539 | `lem_07476` (`OffK0Closed`) | Décroissance de Fourier hors noyau $K_0$ et mesures sur variétés de drapeaux |
| **5** | `TaylorLogMetric & Word & GL3Theta` | 13 824 | `lem_65889` (`...GlobalArtinReci`) | Métriques logarithmiques, correspondance $\mathrm{GL}_3$-Thêta et paramètres de Satake |
| **6** | `Spc & WeilTensorModels & Plane` | 11 263 | `lem_00469` (`NonexceptionalConeArchimedean`) | Non-annulation archimédienne sur le cône non exceptionnel (`NeConeA`) |
| **7** | `Moduli & Coeff & WeightFamilies` | 9 695 | `lem_68379` (`HeightBoundOfDeepGood`) | Espaces de modules, familles de poids et bornes de hauteur arithmétique |
| **8** | `MRing & LocPot & IsSmoothHerm` | 9 270 | `lem_01817` (`TopCovolSlim2Use`) | Métriques hermitiennes lisses, potentiels locaux et positivité de Moriwaki (Hilbert-Samuel) |
| **9** | `BdR & FinExt & LetA` | 7 227 | `lem_94874`, `lem_116027` ($C \ge 40$) | Anneau des périodes $B_{\mathrm{dR}}$ de Fontaine, inertie et bornes de périodes cristallines |
| **10** | `CxPts & Modules & IsArithVar` | 6 854 | `lem_00535` (`CovolumeOfSlimAndHyp`) | Variétés arithmétiques, points complexes et seuil critique de covolume $C_0$ ($L_3$) |

---

## 5. Audit formel du code source de `riemann-lean`

En Lean 4, la présence d'un vaste graphe de preuves ne suffit pas à garantir qu'un théorème résout réellement une conjecture ouverte : une formalisation invalide se trahit nécessairement dans **l'un des trois seuls points de vulnérabilité possibles** autour du noyau logique. Nous avons audité systématiquement chacun d'eux sur l'intégralité des 175 187 fichiers `.lean`.

### 5.1 Point de contrôle n°1 : Absence de *Statement Hacking* (`Main.lean` et `Statements.lean`)

Le premier piège classique consiste à redéfinir localement `riemannZeta` ou `LFunction`, à glisser une hypothèse contradictoire implicite, ou à restreindre un quantificateur. L'inspection ligne par ligne de `Main.lean`, `Statements.lean`, `lakefile.toml` et `lake-manifest.json` montre que :
- Le projet dépend directement du dépôt officiel `leanprover-community/mathlib4` (révision `0df444a360eaa60ab8c11dca51a86af692955474`, toolchain `leanprover/lean4:v4.33.1`).
- `Main.lean` expose deux théorèmes sans aucune hypothèse additionnelle :
  1. `RiemannHypothesis` — directement le prédicat officiel `Mathlib` sur `riemannZeta`.
  2. `Main.LFunction_eq_zero_re : Statements.DirichletLZerosOnLine`, où `Statements.lean` définit :
     ```lean
     def DirichletLZerosOnLine : Prop :=
       ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
         0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
     ```
     utilisant `DirichletCharacter` et `DirichletCharacter.LFunction` issus de `Mathlib.NumberTheory.LSeries.Dirichlet`. Aucun alias ni redéfinition locale des séries $L$ n'intervient dans l'énoncé final.

### 5.2 Point de contrôle n°2 : Portes dérobées du compilateur et méta-programmation

En Lean 4, il est possible de contourner le noyau logique sans jamais écrire les mots `axiom` ou `sorry` (par exemple via `native_decide` couplé à `@[implemented_by]` ou `@[csimp]`, ou par injection méta-programmée d'axiomes via `Lean.addDecl`). Un scan exhaustif des **175 187 fichiers `.lean`** donne les compteurs exacts suivants :

| Mot-clé / Mécanisme de contournement | Occurrences sur 175 187 fichiers | Statut |
| :--- | ---: | :--- |
| `axiom` / `sorry` / `admit` / `sorryAx` / `axiomVal` | **0** | Aucun axiome utilisateur ni preuve incomplète |
| `native_decide` / `ofReduceBool` / `trustCompiler` | **0** | Aucune délégation d'évaluation au compilateur C/LLVM |
| `@[implemented_by]` / `@[csimp]` / `@[extern]` / `unsafe` | **0** | Aucune substitution d'implémentation à l'exécution |
| `addDecl` (méta-programmation noyau) | **2** (dans un seul fichier) | Audité : clonage pur vérifié par le noyau (voir ci-dessous) |

Les deux seules occurrences de `addDecl` se trouvent dans `Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptCopy.lean` (lignes 78 et 82). L'inspection complète de ce fichier montre qu'il duplique programmatiquement des déclarations existantes de l'environnement uniquement dans les branches `.defnDecl` et `.thmDecl` (jamais `.axiomDecl` ni `.opaqueDecl`), en passant systématiquement le terme complet à `Lean.addDecl`, qui soumet chaque définition et chaque preuve à la vérification intégrale du noyau Lean.

### 5.3 Point de contrôle n°3 : Que cachent `OpenLiteratureStatements` et `OpenImageCondition` ?

Lors de la lecture de la monographie v8.6, deux noms de types apparus dans les signatures de l'Étage 2 et de l'Étage 4 attirent immédiatement l'attention d'un auditeur : `UpperTheory.LiteratureTheorems.OpenLiteratureStatements` et `OpenImageCondition`. S'agit-il de conjectures ouvertes admises comme hypothèses ?

La remontée de leurs définitions et de leurs sites d'appel dissipe toute ambiguïté :
- Ce ne sont pas des axiomes globaux, mais des `structure ... : Prop` internes servant d'interfaces modulaires entre les sous-arbres de `Development/AutomorphicArithmetic`.
- Dans `MainConclusion.lean` (`lem_00015`) et `CorGKOf.lean` (`lem_00005`), ces structures sont **construites et démontrées inconditionnellement** à partir des théorèmes internes `RowSrc` (`galoisLocalGlobalStrong_recParameter`) et `recTExists` (Étage 1), ce qui explique pourquoi elles disparaissent complètement des hypothèses de `Main.LFunction_eq_zero_re`.

### 5.4 Périmètre exact de l'audit et vérification noyau finale

> **Portée méthodologique :** Le dépôt source public `riemann-lean` ne distribuant pas le cache binaire `.lake/build` (`.olean`), notre audit constitue une **vérification statique exhaustive du code source, de l'énoncé `Mathlib` et de la fermeture transitive des 174 764 modules**. La certification formelle ultime au sens de de Bruijn requiert l'exécution complète de `lake build` sous Lean `v4.33.1` suivie de `#print axioms Main.LFunction_eq_zero_re` pour vérifier directement dans l'environnement compilé que seuls les trois axiomes standards des mathématiques classiques de Lean (`propext`, `Classical.choice`, `Quot.sound`) sont utilisés.

---

## 6. Reproduire l'analyse avec `interpretMath`

### Extraction d'un corpus Lean 4 massif (exemple `riemann-lean`)
```bash
uv run python services/grh_extractor.py \
  --repo-dir /chemin/vers/riemann-lean \
  --output examples/riemann_grh_cone.json \
  --prop-defs-output examples/riemann_prop_defs.json
```

### Décompilation neuro-symbolique à l'aveugle (Louvain $Q(K^*)$ + Shapley $D + F$ + LLM local)
```bash
export OLLAMA_URL="http://localhost:11434"

uv run python services/blind_engine.py \
  --input examples/riemann_grh_cone.json \
  --prop-defs examples/riemann_prop_defs.json \
  --output examples/blind_hierarchical_grh_v86.json \
  --tex-output examples/blind_monograph_grh_v86.tex \
  --cache-prefix grh_v8_6 \
  --model deepseek-r1:14b
```

### Compilation PDF de la monographie
```bash
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
pdflatex -interaction=nonstopmode -output-directory=examples examples/blind_monograph_grh_v86.tex
```
