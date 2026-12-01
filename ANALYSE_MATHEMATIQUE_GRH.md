# Architecture mathématique et mécanisme de démonstration de l'Hypothèse de Riemann Généralisée d'après la formalisation `riemann-lean`

**Exposé mathématique, dictionnaire de correspondance formelle et protocole de relecture pour revue de mathématiques**

- **Version PDF typographiée (format revue, LaTeX/TikZ) :** [`paper/analyse_mathematique_preuve_grh.pdf`](paper/analyse_mathematique_preuve_grh.pdf) ([source `.tex`](paper/analyse_mathematique_preuve_grh.tex))
- **English Edition:** [`MATHEMATICAL_EXPOSITION_GRH.md`](MATHEMATICAL_EXPOSITION_GRH.md) | [`paper/mathematical_exposition_grh_en.pdf`](paper/mathematical_exposition_grh_en.pdf)
- **Classification MSC 2020 :** `11M26` (principale) ; `11M06`, `11F27`, `11F80`, `14G40`, `14F30`, `68V15`.

---

## Résumé

La formalisation en Lean 4 de l'Hypothèse de Riemann Généralisée (`riemann-lean`, L. Alpöge et Claude, novembre 2026) totalise **175 187 fichiers** et **17,37 millions de lignes de code formel** (**174 764 modules internes** dans le cône de dépendance du théorème principal). Si un assistant de preuve garantit la validité locale de chaque inférence logique, une telle volumétrie fait obstacle à l'évaluation mathématique traditionnelle par les pairs : les concepts classiques y sont fragmentés sous des milliers d'interfaces internes opaques. En exploitant la décomposition par modularité de Louvain ($K^* = 10$, $Q = 0{,}79154$) et le flux fractionnaire de cône de Shapley ($D+F$) produits par le décompilateur [`interpretMath`](ARTICLE.md), nous isolons les **30 théorèmes d'articulation** qui gouvernent l'intégralité du graphe déductif et traduisons la preuve dans le langage standard de la théorie analytique des nombres et de la géométrie arithmétique.

Nous explicitons en particulier le point exact où s'opère l'exclusion des zéros hors de la droite critique : la preuve repose sur un **critère d'oscillation de type Landau** appliqué à une combinaison linéaire pondérée $\mathrm{Gm}_\Lambda(y)$ de sommes de Chebyshev–von Mangoldt lissées au sens de Cesàro sur le sous-groupe cyclique $\Lambda = \langle \psi \rangle$ d'un caractère de Dirichlet primitif $\psi$ d'ordre $o$, avec poids $(3o+1)^{-1}$. Il suffit, pour interdire tout zéro de $L(s,\psi)$ dans $\operatorname{Re}(s) > 1/2$, d'établir la majoration unilatérale

$$\mathrm{Gm}_\Lambda(y) \le y^{\frac{1}{2}+\varepsilon}$$

sur une suite de **fenêtres multiplicatives** $[Y, Y^{3/2}]$ ($Y \to \infty$). Cette majoration est obtenue en réalisant $\psi$ par réciprocité d'Artin globale sur une famille de variétés arithmétiques « hôtes », construite via une fenêtre automorphe au seuil $C_t = 401$ et contrôlée simultanément par quatre moteurs : la positivité de covolume d'Arakelov–Moriwaki, la correspondance thêta de Siegel–Weil et la non-annulation sur un cône archimédien, la décroissance de Fourier hors diagonale en rang $3$, et des bornes de périodes cristallines $p$-adiques entières au sens de Bhatt–Scholze et Fontaine ($C \ge 40$).

---

## 1. Introduction et énoncés principaux

### 1.1 Le problème de l'intelligibilité mathématique des preuves formelles massives

En mathématiques, une démonstration remplit deux fonctions distinctes : *certifier* la vérité d'un énoncé et *expliquer* la raison structurelle pour laquelle il est vrai. À l'échelle de `riemann-lean` (17,37 millions de lignes), le critère de de Bruijn assure la correction locale dès lors que le noyau Lean 4 valide les termes de preuve et que les définitions de l'énoncé final sont conformes, mais un comité de rédaction a besoin :
1. d'une traduction explicite des objets internes dans la terminologie mathématique standard ;
2. de l'architecture globale reliant les différentes théories mobilisées ;
3. de l'identification précise de l'inégalité qui interdit l'existence d'un zéro hors de $\operatorname{Re}(s) = 1/2$.

**Note méthodologique et transparence sur l'assistance IA :** L'extraction du graphe de dépendances, le partitionnement de Louvain, le calcul des dominateurs de Lengauer–Tarjan et le score d'articulation de Shapley $D+F$ sont produits de manière purement algorithmique et déterministe par [`interpretMath`](ARTICLE.md). La rédaction mathématique du présent exposé a été assistée par grand modèle de langage à partir de ces 30 théorèmes d'articulation ; chaque énoncé, formule analytique et attribution à la littérature a été vérifié directement contre les définitions correspondantes dans les fichiers sources Lean 4 de `riemann-lean`.

### 1.2 Énoncés des théorèmes principaux

Tous les énoncés finaux de `Main.lean` et `Statements.lean` portent directement sur les définitions officielles de `Mathlib` (`riemannZeta`, `DirichletCharacter`, `DirichletCharacter.LFunction`).

> **Théorème 1.1 (Non-annulation sur $\operatorname{Re}(s) > 1/2$, `Main.LFunction_ne_zero_of_half_lt_re`).**  
> *Soient $N \ge 1$ un entier naturel, $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ un caractère de Dirichlet modulo $N$ (primitif ou non) et $s \in \mathbb{C}$. Si $\operatorname{Re}(s) > \frac{1}{2}$ et si $(\chi, s) \neq (\mathbf{1}_N, 1)$, alors $L(s, \chi) \neq 0$.*

> **Théorème 1.2 (Hypothèse de Riemann Généralisée pour les caractères de Dirichlet, `Main.LFunction_eq_zero_re`).**  
> *Soient $N \ge 1$ un entier naturel, $\chi$ un caractère de Dirichlet modulo $N$ et $s \in \mathbb{C}$ tel que $0 < \operatorname{Re}(s) < 1$. Si $L(s, \chi) = 0$, alors $\operatorname{Re}(s) = \frac{1}{2}$.*

> **Corollaire 1.3 (Hypothèse de Riemann classique, `Main.riemannHypothesis`).**  
> *Pour tout $s \in \mathbb{C}$ tel que $\zeta(s) = 0$, si $s \notin \{-2, -4, -6, \dots\}$ et $s \neq 1$, alors $\operatorname{Re}(s) = \frac{1}{2}$.*

L'analyse du graphe révèle en outre un théorème arithmétique compagnon, importé en parallèle dans `Supplements.Kernels.MainTheoremsAll` (démontré à partir du même moteur galoisien et automorphe mais logiquement indépendant de la preuve de GRH) :

> **Théorème 1.4 (Borne polynomiale sur la cohomologie de Selmer cyclotomique, `SmallClassNumbers.CorGKOf`).**  
> *Il existe des constantes entières absolues $C, A \in \mathbb{N}$ telles que, pour tout entier pair $e \ge 2$, toute famille d'anneaux de coefficients $\mathcal{O}_\ell$ finiment engendrés sur $\mathbb{Z}_\ell$ de longueur de ramification $e_\ell := \mathrm{length}_{\mathcal{O}_\ell}(\mathcal{O}_\ell / \ell\mathcal{O}_\ell)$ (`eO`) et tout ensemble fini $L_s$ de nombres premiers $\ell \ge 5$ tels que $(\ell - 1) \nmid 2e$, le sous-module de Selmer cyclotomique localement trivialisé $\mathrm{Sha}_U(\chi_\ell^{-e}) \subset H^1(\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}), (\mathcal{O}_\ell \otimes_{\mathbb{Z}_\ell} \mathbb{Q}_\ell/\mathbb{Z}_\ell)(\chi_\ell^{-e}))$ (classes non ramifiées partout et localement nulles sur les groupes de décomposition aux places divisant $2\ell$) est de longueur finie sur $\mathcal{O}_\ell$ et vérifie*
>
> $$\sum_{\ell \in L_s} \frac{\log \ell}{e_\ell}\, \mathrm{length}_{\mathcal{O}_\ell}\!\big(\mathrm{Sha}_U(\chi_\ell^{-e})\big) \;\le\; C\,(e + 1)^A.$$

---

## 2. Réduction analytique : sommes de Chebyshev lissées, fenêtres multiplicatives et critère de Landau

### 2.1 Sommes de von Mangoldt lissées au sens de Cesàro et paquet cyclique $\mathrm{Gm}_\Lambda$

Notons $\Lambda(n)$ la fonction de von Mangoldt et $\gamma$ la constante d'Euler–Mascheroni. Dans `Formalism.HC.An` (`Analytic.lean`), la preuve considère les sommes lissées au sens de Cesàro dont les termes polaires en $s = 1$ ont été exactement soustraits :

$$G(y) \;:=\; \sum_{1 \le n \le \lfloor y \rfloor} \Lambda(n)\,\max\!\left(\frac{y}{n} - 1,\, 0\right) \;-\; y\big(\log y - 1 - \gamma\big),$$

$$g_\chi(y) \;:=\; \begin{cases} G(y) & \text{si } \chi = \mathbf{1}_N, \\[0.5em] \displaystyle\sum_{1 \le n \le \lfloor y \rfloor} \Lambda(n)\,\chi(n)\,\max\!\left(\frac{y}{n} - 1,\, 0\right) \;+\; y\,\frac{L'(1, \chi)}{L(1, \chi)} & \text{si } \chi \neq \mathbf{1}_N. \end{cases}$$

**Justification analytique (inversion de Mellin) :** Le noyau $\max(u^{-1}-1, 0)$ a pour transformée de Mellin $\frac{1}{s(s-1)}$ ($\operatorname{Re}(s) > 1$). Par la formule de Perron lissée, le pôle double de $-\frac{\zeta'(s)}{\zeta(s)}\frac{y^s}{s(s-1)}$ en $s = 1$ a exactement pour résidu $y(\log y - 1 - \gamma)$, tandis que pour $\chi \neq \mathbf{1}_N$ primitif ($L(1,\chi) \neq 0$), le pôle simple du facteur $(s-1)^{-1}$ en $s=1$ a pour résidu $-y\,\frac{L'(1,\chi)}{L(1,\chi)}$. La soustraction de ces résidus isole donc la somme absolument convergente sur les zéros non triviaux $\rho$ :

$$g_\chi(y) \;=\; -\sum_{\rho} \frac{y^\rho}{\rho(\rho - 1)} + O(\log y).$$

Soit $\mathcal{P}$ (`PChar`) l'ensemble des caractères de Dirichlet primitifs $\psi$ (de conducteur $f_\psi \ge 1$). Au sous-groupe cyclique engendré par $\psi$ d'ordre $o = |\langle \psi \rangle|$, ramené aux caractères primitifs induisant ses puissances $\Lambda_\psi = \{\mathrm{prim}(\psi^k) : k \in \mathbb{Z}\}$ et $\Lambda_\psi^\circ = \Lambda_\psi \setminus \{\mathbf{1}_1\}$, le module `ExplicitFormulaErrorOfHostConditions.lean` associe la fonction réelle :

$$\mathrm{Gm}_\Lambda(y) \;:=\; G(y) \;+\; \frac{1}{3o + 1}\sum_{\eta \in \Lambda_\psi^\circ} \operatorname{Re}\big(g_\eta(y)\big).$$

Le coefficient $(3o + 1)^{-1}$ garantit la **stricte positivité des coefficients de Dirichlet** de la série génératrice associée : comme $|\Lambda_\psi^\circ| \le o - 1$, le poids total affecté à $\Lambda(n)$ vaut

$$w_\Lambda(n) \;=\; 1 + \frac{1}{3o + 1}\sum_{\eta \in \Lambda_\psi^\circ} \operatorname{Re}\big(\eta(n)\big) \;\ge\; 1 - \frac{o - 1}{3o + 1} \;=\; \frac{2o + 2}{3o + 1} \;>\; \frac{2}{3} \;>\; 0,$$

tout en couplant $\zeta(s)$ à l'ensemble autoadjoint ($\eta \leftrightarrow \eta^{-1}$) des puissances non triviales de $\psi$.

### 2.2 Critère d'oscillation de Landau sur fenêtres multiplicatives $[Y, Y^{1+\delta}]$

Le théorème analytique charnière (`Deduction.zeroFree_of_rpow_window` / `UpperTheory.Comparison₂.formB`) montre qu'une majoration **unilatérale** sur des intervalles multiplicatifs arbitrairement grands suffit à exclure les zéros :

> **Proposition 2.1 (Absence de zéros à partir de fenêtres multiplicatives).**  
> *Soient $\psi \in \mathcal{P}$, $\Lambda = \Lambda_\psi$, $\theta \in (0, 1)$, $\delta > 0$ et $C > 0$. Supposons que pour tout seuil $Y_0 \in \mathbb{R}$, il existe une échelle $Y \ge Y_0$ telle que*
>
> $$\forall y \in [Y,\, Y^{1+\delta}], \qquad \mathrm{Gm}_\Lambda(y) \;\le\; C\, y^\theta.$$
>
> *Alors, pour tout $\eta \in \Lambda_\psi$ (en particulier pour $\eta = \psi$) et tout $s \in \mathbb{C}$ vérifiant $\operatorname{Re}(s) > \theta$ ($s \neq 1$ si $\eta = \mathbf{1}_1$), on a $L(s, \eta) \neq 0$.*

**Mécanisme de la preuve :** Si l'abscisse maximale des zéros du paquet $\beta_{\max} = \sup\{\operatorname{Re}(\rho) : \exists \eta \in \Lambda_\psi, L(\rho,\eta)=0\}$ excédait strictement $\theta$, un zéro réel $\beta_0 \in (\theta, 1)$ contribuerait positivement en $-\frac{y^{\beta_0}}{\beta_0(\beta_0-1)} > 0$ (car $\beta_0(\beta_0-1) < 0$), tandis que des zéros complexes conjugués proches de $\beta_{\max}$ engendreraient une somme trigonométrique presque périodique en $u = \log y$. Sur toute fenêtre logarithmique $[\log Y, (1+\delta)\log Y]$ de longueur $\delta \log Y \to +\infty$, l'oscillation de type Landau–Turán combinée à la convergence quadratique $|\rho(\rho-1)|^{-1}$ impose l'existence d'un point $y_* \in [Y, Y^{1+\delta}]$ où $\mathrm{Gm}_\Lambda(y_*) \gg y_*^{\beta_{\max} - \eta_0}$, contredisant $\mathrm{Gm}_\Lambda(y_*) \le C y_*^\theta$ pour $Y$ assez grand. Dans `EveryCharacter.lean`, l'exposant de fenêtre est fixé à **$\lambda = 1 + \delta = \frac{3}{2}$** ($\delta = \frac{1}{2}$) et $\theta = \frac{1}{2} + \varepsilon \to \frac{1}{2}^+$.

### 2.3 Passage élémentaire aux caractères imprimitifs et à la bande critique $0 < \operatorname{Re}(s) < 1$

Une fois acquise la non-annulation `ZeroFreeAll` pour tous les caractères primitifs sur $\operatorname{Re}(s) > 1/2$, la déduction complète des Théorèmes 1.1 et 1.2 tient en trois étapes élémentaires (`Imprimitive.lean`, `CritLine.lean`, `ClaimStrip.lean`) :

1. **Caractères imprimitifs sur $\operatorname{Re}(s) > 1/2$ :** Pour tout caractère $\chi \bmod N$ de caractère primitif $\chi_{\mathrm{prim}} \bmod f_\chi$ ($f_\chi \mid N$) et tout $(\chi, s) \neq (\mathbf{1}_N, 1)$,
   $$L(s, \chi) \;=\; L(s, \chi_{\mathrm{prim}})\prod_{p \mid N,\; p \nmid f_\chi} \big(1 - \chi_{\mathrm{prim}}(p)\,p^{-s}\big).$$
   Or pour tout nombre premier $p \ge 2$ et tout $\operatorname{Re}(s) > 0$, on a $|\chi_{\mathrm{prim}}(p) p^{-s}| \le p^{-\operatorname{Re}(s)} < 1$, donc $1 - \chi_{\mathrm{prim}}(p)p^{-s} \neq 0$. Pour $\operatorname{Re}(s) > 1/2$, `ZeroFreeAll` donne $L(s, \chi_{\mathrm{prim}}) \neq 0$, d'où $L(s, \chi) \neq 0$ (`UpperTheory.EveryCharacter`, Théorème 1.1).
2. **Symétrie fonctionnelle pour $\chi$ primitif dans $0 < \operatorname{Re}(s) < 1$ :** Si $\chi$ est primitif et $L(s, \chi) = 0$ avec $0 < \operatorname{Re}(s) < 1$, l'hypothèse $\operatorname{Re}(s) > 1/2$ est déjà exclue. Si $0 < \operatorname{Re}(s) < 1/2$, le facteur gamma $\gamma_\infty(s,\chi) = \Gamma_{\mathbb{R}}(s + \mathfrak{a}_\chi)$ ($\mathfrak{a}_\chi \in \{0, 1\}$) ne s'annulant jamais sur $\operatorname{Re}(s) > 0$, la fonction complétée $\Lambda(s, \chi)$ s'annule. L'équation fonctionnelle entraîne alors $\Lambda(1-s, \chi^{-1}) = 0$, donc $L(1-s, \chi^{-1}) = 0$ avec $\operatorname{Re}(1-s) > 1/2$ et $1-s \neq 1$, ce qui contredit le Théorème 1.1 appliqué à $\chi^{-1}$. Ainsi $\operatorname{Re}(s) = 1/2$.
3. **Caractères arbitraires dans toute la bande $0 < \operatorname{Re}(s) < 1$ :** Si $\chi \bmod N$ est quelconque et $L(s, \chi) = 0$ avec $0 < \operatorname{Re}(s) < 1$, l'inégalité $|1 - \chi_{\mathrm{prim}}(p)p^{-s}| \ge 1 - p^{-\operatorname{Re}(s)} > 0$ reste vraie **sur tout le demi-plan $\operatorname{Re}(s) > 0$** (`Claim.factor_ne_zero`). On en déduit nécessairement $L(s, \chi_{\mathrm{prim}}) = 0$ (`Claim.prim_zero`), puis $\operatorname{Re}(s) = 1/2$ par l'étape 2 (Théorème 1.2). Le cas $N = 1, \chi = \mathbf{1}_1$ donne le Corollaire 1.3.

---

## 3. Plongement d'Artin–Frobenius et ouverture de la fenêtre automorphe

### 3.1 Données hôtes et poids d'équidistribution $\frac{4}{3o+1}$ et $\frac{3}{3o+1}$

Pour majorer $\mathrm{Gm}_{\Lambda_\psi}(y)$ sur $[Y, Y^{3/2}]$, les modules `Formalism.HC.Frame`, `HostRaw` et `WindowInequalityOfArtinInputs` construisent un corps de nombres hôte $E$ muni d'une application de réciprocité d'Artin $\mathrm{art}_H$ réalisant $\psi$ (`HostRaw.IsPrimOf`) et d'une configuration finie de cibles $T_H \subset A$ vérifiant la condition de répartition (`Frame.Shares`) :

$$\lambda_\varphi(\gamma) \;=\; \frac{4\,\mathbf{1}_{A_0}(\gamma) + 3\,\mathbf{1}_{A \setminus A_0}(\gamma)}{3o + 1}.$$

La différence $4 - 3 = 1$ rapportée au dénominateur $3o + 1$ reproduit exactement, par inversion de Fourier finie sur le groupe cyclique $\langle \psi \rangle$ d'ordre $o$, la pondération $1$ contre $(3o+1)^{-1}$ de $\mathrm{Gm}_\Lambda(y)$, permettant de dominer la somme sur les nombres premiers par des traces d'opérateurs géométriques et automorphes sur une famille de variétés arithmétiques `FamP eps` (`CoreAtH` $\Rightarrow$ `ChebyshevInequalityOnWindows`).

### 3.2 Étage 1 : Construction galoisienne interne (`GeoOne` $\to$ `RowSrc`, 60 637 modules)

Sans postuler d'axiome externe de fonctorialité de Langlands, le Chapitre 3 démontre :
- **`GeometricRealizationOfWeightOne` (`lem_01791`) :** par une formule des traces de Lefschetz holomorphe sur les tours cristallines et d'étale-Witt de variétés de drapeaux (`HolomorphicLefschetzFormula`), construction des réalisations géométriques cohérentes en poids $1$ (`GeoOne`).
- **`GaloisRepresentationsOfThetaLift` (`lem_00037`) et `RowSrc` (`lem_00012`) :** couplage de `GeoOne` avec le relèvement thêta (`TLiftK`) pour attacher à toute paire automorphe cuspidale algébrique régulière polarisée $(\pi, \chi)$ sur un corps CM $E$ une représentation galoisienne $r_{\pi,\iota} : \mathrm{Gal}(\Omega/E) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ compatible local-global (`UpperTheory.GalStar.Row0b recT`), accompagnée des paramètres de Langlands locaux (`RecTExists`).

### 3.3 Étage 2 : La fenêtre automorphe `VWin` au seuil $C_t = 401$ (`TopMainZj`, 157 199 modules)

Le carrefour majeur `TopMainZj` (`lem_00010`, $\mathrm{Score}_{D+F} = 0{,}15411$) réunit quatre blocs internes :
1. **Représentations $p$-adiques de $\mathrm{GL}_n(F_w)$ (`LitLocAlt`) :** théorie de Bernstein–Zelevinsky, Moy–Prasad, multisegments de Langlands, théorème réciproque local et caractères réguliers de Green.
2. **Théorie automorphe globale (`LiteratureAutomorphyHypothesis`) :** changement de base isobare (`DefiniteNHolds`, `lem_00011`), relèvement d'automorphie résiduel (`WeakOfAtt`, `lem_00032`), rigidité de Jacquet–Shalika, pureté de Clozel et théorème de Berger.
3. **Cohomologie galoisienne (`LitCoh`, `lem_00028` `TemperedProductOfSquareIntegrable`) :** finitude et caractéristique d'Euler–Poincaré sur les corps cyclotomiques $p$-adiques et exhaustion des séries discrètes réelles.
4. **Multiplication complexe et périodes (`LiteratureCMHypothesis`) :** déformations de Grothendieck, Serre–Tate, cristal dual, périodes de Gauss–Manin et congruences de Siegel–Klingen–Deligne–Ribet.

Leur conjonction établit la propriété globale `UpperTheory.Top.VWin` ($\forall \psi \in \mathcal{P},\; \mathrm{VWinAt}(\psi, 401)$, où $C_t = 401$ est le seuil explicite des arguments de densité), qui fournit via `supplyChi` les familles hôtes `HostExW (3/2) (GChi ψ).req` sur des fenêtres $[Y, Y^{3/2}]$ arbitrairement hautes.

---

## 4. Les quatre piliers de la borne globale (`TopG` et `EveryCharacterE`)

Pour extraire dans chaque famille hôte un « design lisse » globalement connecté (`TopG`, démontré via `ShapeWin.lean`, `DesWin.lean` et `EveryCharacterE.lean`) vérifiant effectivement la borne de racine carrée $\mathrm{Gm}_\Lambda(y) \le y^{1/2+\varepsilon}$, le théorème `EveryCharacterE.hypsE₂` (`lem_00255`) fusionne quatre théories profondes :

1. **Pilier A — Géométrie d'Arakelov, amplitude de Moriwaki et seuil de covolume (`CovolX`, Communautés 1, 7, 8, 10 — 68 825 modules) :** Après avoir formalisé la résolution fonctorielle des singularités et la principalisation en caractéristique zéro (`BlowupSequence`), Poincaré–Lelong et le théorème de Hilbert–Samuel arithmétique, les pivots `TopCovolSlim2Use` (`lem_01817`), `GoodTowerVolumeTheorem` (`lem_101721`), `HeightBoundOfDeepGood` (`lem_68379`) et `CovolumeOfSlimAndHyp` (`lem_00535`) utilisent l'amplitude de Moriwaki des fibrés hermitiens lisses pour prouver l'existence d'un seuil $C_0 \ge 0$ au-delà duquel la positivité de covolume $L_3$ est garantie sur les réseaux liés (`linked_bundles_l3_of_open`).
2. **Pilier B — Correspondance de Siegel–Weil, dualité de Howe et cône archimédien non nul (Communautés 2, 5, 6 — 56 831 modules) :** L'accord des intégrales thêta globales (`ThetaIntegralsAgree`), le couplage local de Howe et de Mínguez (`LocalMatching`) et la non-annulation archimédienne sur le cône non exceptionnel (`NeConeA`, `lem_00469`) assurent que les formes linéaires de Hecke séparent les états (`FunctionalsSeparate`) et que les classes construites sont rationnelles (`RowRat`) et non dégénérées.
3. **Pilier C — Analyse harmonique et décroissance de Fourier hors $K_0$ (Communauté 4 — 15 539 modules) :** S'appuyant sur la multiplicité un dans le branchement unitaire et un trou spectral, `OffK0Closed.offDiag` (`lem_07476`) borne les coefficients de Fourier hors diagonale en rang $3$ sur les variétés de drapeaux (`selection_closed_of_wu_decay`), neutralisant les termes spectraux parasites.
4. **Pilier D — Théorie de Hodge $p$-adique entière et ramification sauvage (Communauté 9 — 7 227 modules) :** Via les réseaux cristallins entiers de Bhatt–Scholze, les anneaux $B_{\mathrm{cris}} \subset B_{\mathrm{dR}}$ de Fontaine, la dualité locale de Tate et la caractéristique d'Euler locale (`LocalEulerCharK`), `CrystallinePeriodBoundAllConstantGeForty` (`lem_116027`) et `Conclusion41OfHyp` (`lem_94874`) bornent uniformément les dénominateurs de périodes cristallines pour toute constante $C \ge 40$, tandis que `ClosedOfAll.lean` maîtrise la ramification sauvage aux places $p = 2$ et $p = 3$ (`BoundAtTwoAndThreeForFamily`).

Dans `EveryCharacter.plugWin`, l'évaluation de `TopG` en $\lambda = 3/2$ contre `supplyChi` entraîne alors $\mathrm{Gm}_{\Lambda_\psi}(y) \le y^{1/2+\varepsilon}$ sur $[Y, Y^{3/2}]$, d'où `ZeroFreeAll` par la Proposition 2.1, puis GRH et RH par la Proposition 2.3.

---

## 5. Dictionnaire formel et protocole de relecture pour comité de rédaction

| Identifiant Lean 4 | Objet mathématique classique | Rôle exact |
| :--- | :--- | :--- |
| `Statements.DirichletLZerosOnLine` | Énoncé complet de GRH (Théorème 1.2) | $0 < \operatorname{Re}(s) < 1 \wedge L(s,\chi)=0 \Rightarrow \operatorname{Re}(s)=1/2$ (`Mathlib`) |
| `UpperTheory.EveryCharacter` | Non-annulation sur $\operatorname{Re}(s) > 1/2$ (Théorème 1.1) | $(\chi \neq 1 \vee s \neq 1) \wedge \operatorname{Re}(s) > 1/2 \Rightarrow L(s,\chi) \neq 0$ |
| `Formalism.HC.An.G` / `An.gChi` | Sommes de von Mangoldt lissées $G(y), g_\chi(y)$ | Sommes de Cesàro diminuées des résidus polaires en $s=1$ |
| `Formalism.HC.Level.Gm` | Fonction de paquet cyclique $\mathrm{Gm}_\Lambda(y)$ | $G(y) + (3o+1)^{-1}\sum_{\eta \in \langle\psi\rangle\setminus\{1\}} \operatorname{Re} g_\eta(y)$ |
| `Deduction.zeroFree_of_rpow_window` | Critère de Landau sur fenêtres $[Y, Y^{1+\delta}]$ | Borne unilatérale sur $[Y_k, Y_k^{3/2}]$ $\Rightarrow$ absence de zéros |
| `Frame.lam` / `Frame.Shares` | Poids d'équidistribution de Frobenius | Poids $\frac{4}{3o+1}$ et $\frac{3}{3o+1}$ engendrant les poids de $\mathrm{Gm}_\Lambda$ |
| `UpperTheory.GalStar.Row0b recT` | Représentations galoisiennes $r_{\pi,\iota}$ | Construites par formule de Lefschetz en poids $1$ et relèvement thêta (`RowSrc`) |
| `UpperTheory.Top.VWin` | Fenêtre automorphe au seuil $C_t = 401$ | $\forall \psi \in \mathcal{P}, \mathrm{VWinAt}(\psi, 401)$ (`TopMainZj`), alimente `supplyChi` |
| `UpperTheory.Top.TopG` | Connexion globale des designs lisses | Sélectionne dans `FamP eps` une famille vérifiant `ChainTied` |
| `GlobalTheory.CovTop.CovolX` | Positivité de covolume d'Arakelov–Moriwaki | Seuil $C_0$ garantissant la propriété $L_3$ (`lem_01817`, `lem_00535`) |
| `NeConeA` | Non-annulation sur le cône archimédien | Intégrale orbitale de Weil–Fock non nulle (`lem_00469`) |
| `OffK0Closed.offDiag` | Décroissance de Fourier hors $K_0$ | Contrôle spectral hors diagonale en rang $3$ (`lem_07476`) |
| `ElementDenominator.Conclusion2` | Bornes de périodes cristallines ($C \ge 40$) | Réseaux entiers de Bhatt–Scholze et anneaux de Fontaine (`lem_116027`) |
| `SmallClassNumbers.Bound` / `ShaU` | Borne sur $\mathrm{Sha}_U(\chi_\ell^{-e})$ sur $\mathbb{Q}(\sqrt{-3})$ | Théorème 1.4 (`CorGKOf`), branche parallèle indépendante de GRH |

### Protocole d'audit en trois points pour une revue mathématique

1. **Conformité sémantique des définitions cibles :** Vérification humaine directe des 34 lignes de `Main.lean` et `Statements.lean` sur la révision officielle de `Mathlib` (`0df444a3...`).
2. **Absence de contournement statique du noyau :** Scan intégral confirmé des 175 187 fichiers `.lean` attestant `0` occurrence de `axiom`, `sorry`, `admit`, `native_decide`, `@[implemented_by]`, `@[csimp]`, `@[extern]` ou `unsafe`, et démonstration interne complète des structures d'interface `OpenLiteratureStatements` et `OpenImageCondition`.
3. **Certification finale par rejeu du noyau :** Exécution reproductible de `lake build Main` sous Lean `v4.33.1` accompagnée d'un vérificateur externe minimal (`lean4checker`) et du contrôle `#print axioms Main.LFunction_eq_zero_re` vérifiant que seuls `{propext, Classical.choice, Quot.sound}` apparaissent.
