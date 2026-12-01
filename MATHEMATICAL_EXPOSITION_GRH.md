# Mathematical Architecture and Proof Mechanism of the Generalized Riemann Hypothesis in `riemann-lean`

**Mathematical Exposition, Formal Rosetta Stone, and Referee Verification Protocol**

- **Typeset Journal PDF (English, LaTeX/TikZ):** [`paper/mathematical_exposition_grh_en.pdf`](paper/mathematical_exposition_grh_en.pdf) ([`.tex` source](paper/mathematical_exposition_grh_en.tex))
- **French Edition (Version française) :** [`ANALYSE_MATHEMATIQUE_GRH.md`](ANALYSE_MATHEMATIQUE_GRH.md) | [`paper/analyse_mathematique_preuve_grh.pdf`](paper/analyse_mathematique_preuve_grh.pdf)
- **2020 Mathematics Subject Classification:** Primary `11M26`; Secondary `11M06`, `11F27`, `11F80`, `14G40`, `14F30`, `68V15`.

---

## Abstract

The Lean 4 formalization of the Generalized Riemann Hypothesis (`riemann-lean`, L. Alpöge and Claude, November 2026) spans **175,187 source files** and **17.37 million lines of formal code** (**174,764 internal modules** in the dependency cone of the root theorem). While Lean's kernel guarantees the local soundness of each logical step, this scale creates a severe barrier to traditional mathematical peer review: classical concepts are fragmented across thousands of opaque internal interfaces. Leveraging the unsupervised Louvain modularity decomposition ($K^* = 10$, $Q = 0.79154$) and exact Shapley cone flow ($D+F$) produced by [`interpretMath`](ARTICLE.md), we isolate the **30 structural articulation theorems** that govern the entire deductive DAG and translate the proof into the standard language of analytic number theory and arithmetic geometry.

In particular, we expose the exact mechanism by which zeros off the critical line are ruled out. For a primitive Dirichlet character $\psi$ of multiplicative order $o$, the proof forms a positive-weight linear combination

$$\mathrm{Gm}_\Lambda(y) = G(y) + \frac{1}{3o + 1}\sum_{\eta \in \langle\psi\rangle\setminus\{1\}} \operatorname{Re} g_\eta(y)$$

of Cesàro-smoothed von Mangoldt prime-power sums over the cyclic subgroup $\Lambda = \langle \psi \rangle$, with polar residues at $s=1$ explicitly subtracted. A **windowed Landau oscillation theorem** at exponent $\lambda = 3/2$ shows that to rule out all zeros of $L(s,\psi)$ in $\operatorname{Re}(s) > 1/2$, it suffices to prove the *one-sided* upper bound

$$\mathrm{Gm}_\Lambda(y) \le y^{\frac{1}{2}+\varepsilon}$$

along a sequence of multiplicative intervals $[Y, Y^{3/2}]$ ($Y \to \infty$). This bound is achieved by realizing $\psi$ via global Artin reciprocity on families of "host" arithmetic varieties supplied by an automorphic window at threshold $C_t = 401$, whose Frobenius traces are simultaneously controlled by four deep engines: Moriwaki–Arakelov covolume positivity, Siegel–Weil theta correspondence and archimedean cone non-vanishing, rank-$3$ off-$K_0$ Fourier decay, and integral $p$-adic crystalline period bounds via Bhatt–Scholze prismatic $F$-crystals and Fontaine rings ($C \ge 40$).

---

## 1. Introduction and Main Statements

### 1.1 Mathematical intelligibility and transparency note

At the scale of `riemann-lean` (17.37 million lines), the de Bruijn criterion reduces local logical trust to Lean's kernel together with human inspection of the target definitions, yet mathematical peer review additionally requires: (1) an explicit translation of internal types into standard mathematical terminology, (2) the global deductive architecture, and (3) the exact analytic/geometric obstruction ruling out zeros off $\operatorname{Re}(s) = 1/2$.

**Methodological note and transparency on AI assistance:** Dependency extraction, Louvain clustering, Lengauer–Tarjan dominator trees, and Shapley $D+F$ articulation scores were computed deterministically by the open-source [`interpretMath`](ARTICLE.md) pipeline. The mathematical prose and exposition of the present article were drafted with Large Language Model assistance starting from those 30 extracted articulation theorems; every theorem statement, analytic formula, and literature attribution below was cross-checked directly against the corresponding Lean 4 source files in `riemann-lean`.

### 1.2 Main Theorems

All root theorems in `Main.lean` and `Statements.lean` are stated directly over official `Mathlib` definitions (`riemannZeta`, `DirichletCharacter`, `DirichletCharacter.LFunction`).

> **Theorem 1.1 (Non-vanishing in $\operatorname{Re}(s) > 1/2$, `Main.LFunction_ne_zero_of_half_lt_re`).**  
> *Let $N \ge 1$ be a natural number, $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ a Dirichlet character modulo $N$ (primitive or imprimitive), and $s \in \mathbb{C}$. If $\operatorname{Re}(s) > \frac{1}{2}$ and $(\chi, s) \neq (\mathbf{1}_N, 1)$, then $L(s, \chi) \neq 0$.*

> **Theorem 1.2 (Generalized Riemann Hypothesis, `Main.LFunction_eq_zero_re`).**  
> *Let $N \ge 1$ be a natural number, $\chi$ a Dirichlet character modulo $N$, and $s \in \mathbb{C}$ with $0 < \operatorname{Re}(s) < 1$. If $L(s, \chi) = 0$, then $\operatorname{Re}(s) = \frac{1}{2}$.*

> **Corollary 1.3 (Classical Riemann Hypothesis, `Main.riemannHypothesis`).**  
> *For every $s \in \mathbb{C}$ with $\zeta(s) = 0$, if $s \notin \{-2, -4, -6, \dots\}$ and $s \neq 1$, then $\operatorname{Re}(s) = \frac{1}{2}$.*

Inspection of `Supplements.Kernels.MainTheoremsAll` also reveals a parallel unconditional arithmetic theorem proved from the same Galois and automorphic foundations (logically independent of GRH):

> **Theorem 1.4 (Polynomial bound on cyclotomic Selmer cohomology, `SmallClassNumbers.CorGKOf`).**  
> *There exist absolute constants $C, A \in \mathbb{N}$ such that for every even integer $e \ge 2$, every family of coefficient rings $\mathcal{O}_\ell$ finitely generated over $\mathbb{Z}_\ell$ with ramification length $e_\ell := \mathrm{length}_{\mathcal{O}_\ell}(\mathcal{O}_\ell / \ell\mathcal{O}_\ell)$ (`eO`), and every finite set $L_s$ of primes $\ell \ge 5$ with $(\ell - 1) \nmid 2e$, the locally trivialized cyclotomic Selmer submodule $\mathrm{Sha}_U(\chi_\ell^{-e}) \subset H^1(\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}), (\mathcal{O}_\ell \otimes_{\mathbb{Z}_\ell} \mathbb{Q}_\ell/\mathbb{Z}_\ell)(\chi_\ell^{-e}))$ (classes unramified everywhere and locally trivial on decomposition subgroups at places dividing $2\ell$) has finite $\mathcal{O}_\ell$-length and satisfies*
>
> $$\sum_{\ell \in L_s} \frac{\log \ell}{e_\ell}\, \mathrm{length}_{\mathcal{O}_\ell}\!\big(\mathrm{Sha}_U(\chi_\ell^{-e})\big) \;\le\; C\,(e + 1)^A.$$

---

## 2. Analytic Reduction: Smoothed Chebyshev Sums, Multiplicative Windows, and Landau's Criterion

### 2.1 Cesàro-smoothed von Mangoldt sums and the cyclic packet $\mathrm{Gm}_\Lambda$

Let $\Lambda(n)$ be the von Mangoldt function and $\gamma$ the Euler–Mascheroni constant. In `Formalism.HC.An` (`Analytic.lean`), the formalization defines the Cesàro-smoothed sums with exact polar residues at $s = 1$ subtracted:

$$G(y) \;:=\; \sum_{1 \le n \le \lfloor y \rfloor} \Lambda(n)\,\max\!\left(\frac{y}{n} - 1,\, 0\right) \;-\; y\big(\log y - 1 - \gamma\big),$$

$$g_\chi(y) \;:=\; \begin{cases} G(y) & \text{if } \chi = \mathbf{1}_N, \\[0.5em] \displaystyle\sum_{1 \le n \le \lfloor y \rfloor} \Lambda(n)\,\chi(n)\,\max\!\left(\frac{y}{n} - 1,\, 0\right) \;+\; y\,\frac{L'(1, \chi)}{L(1, \chi)} & \text{if } \chi \neq \mathbf{1}_N. \end{cases}$$

By Mellin inversion against $\int_0^1 (u^{-1}-1)u^s \frac{du}{u} = \frac{1}{s(s-1)}$, subtracting $y(\log y - 1 - \gamma)$ (for $\zeta$) and $-y \frac{L'(1,\chi)}{L(1,\chi)}$ (for primitive $\chi \neq \mathbf{1}_N$, where $L(1,\chi) \neq 0$) isolates the absolutely convergent sum over non-trivial zeros $g_\chi(y) = -\sum_\rho \frac{y^\rho}{\rho(\rho-1)} + O(\log y)$.

For a primitive character $\psi \in \mathcal{P}$ (`PChar`) of multiplicative order $o = |\langle \psi \rangle|$, let $\Lambda_\psi = \{\mathrm{prim}(\psi^k) : k \in \mathbb{Z}\}$ and $\Lambda_\psi^\circ = \Lambda_\psi \setminus \{\mathbf{1}_1\}$. In `ExplicitFormulaErrorOfHostConditions.lean`, the packet master function is defined by:

$$\mathrm{Gm}_\Lambda(y) \;:=\; G(y) \;+\; \frac{1}{3o + 1}\sum_{\eta \in \Lambda_\psi^\circ} \operatorname{Re}\big(g_\eta(y)\big).$$

Because $|\Lambda_\psi^\circ| \le o - 1$, the Dirichlet weight multiplying $\Lambda(n)$ satisfies

$$w_\Lambda(n) \;=\; 1 + \frac{1}{3o + 1}\sum_{\eta \in \Lambda_\psi^\circ} \operatorname{Re}\big(\eta(n)\big) \;\ge\; 1 - \frac{o - 1}{3o + 1} \;=\; \frac{2o + 2}{3o + 1} \;>\; \frac{2}{3} \;>\; 0,$$

ensuring strict positivity of coefficients while coupling $\zeta(s)$ symmetrically ($\eta \leftrightarrow \eta^{-1}$) to all non-trivial powers of $\psi$.

### 2.2 Windowed Landau oscillation theorem on $[Y, Y^{1+\delta}]$

> **Proposition 2.1 (`Deduction.zeroFree_of_rpow_window` / `formB`).**  
> *Let $\psi \in \mathcal{P}$, $\Lambda = \Lambda_\psi$, $\theta \in (0, 1)$, $\delta > 0$, and $C > 0$. Suppose that for every $Y_0 \in \mathbb{R}$, there exists $Y \ge Y_0$ such that*
>
> $$\forall y \in [Y,\, Y^{1+\delta}], \qquad \mathrm{Gm}_\Lambda(y) \;\le\; C\, y^\theta.$$
>
> *Then for every $\eta \in \Lambda_\psi$ (in particular $\eta = \psi$) and every $s \in \mathbb{C}$ with $\operatorname{Re}(s) > \theta$ ($s \neq 1$ if $\eta = \mathbf{1}_1$), $L(s, \eta) \neq 0$.*

**Mechanism:** If $\beta_{\max} = \sup\{\operatorname{Re}(\rho) : \exists \eta \in \Lambda_\psi, L(\rho,\eta)=0\} > \theta$, any real zero $\beta_0 \in (\theta, 1)$ gives $-\frac{y^{\beta_0}}{\beta_0(\beta_0-1)} > 0$, whereas complex conjugate zeros near $\beta_{\max}$ generate an almost-periodic trigonometric sum in $u = \log y$. Over any logarithmic window $[\log Y, (1+\delta)\log Y]$ of length $\delta \log Y \to \infty$, a Fejér/Turán–Landau oscillation argument (combined with quadratic decay $|\rho(\rho-1)|^{-1}$) produces $y_* \in [Y, Y^{1+\delta}]$ with $\mathrm{Gm}_\Lambda(y_*) \gg y_*^{\beta_{\max}-\eta_0}$, contradicting $\mathrm{Gm}_\Lambda(y_*) \le C y_*^\theta$. In `EveryCharacter.lean`, the proof sets $\lambda = 1 + \delta = \frac{3}{2}$ and $\theta = \frac{1}{2} + \varepsilon \to \frac{1}{2}^+$, yielding `ZeroFreeAll`.

### 2.3 Elementary deduction of full GRH across $0 < \operatorname{Re}(s) < 1$

1. **Imprimitive characters on $\operatorname{Re}(s) > 1/2$ (`Imprimitive.lean`):** Since $|1 - \chi_{\mathrm{prim}}(p)p^{-s}| \ge 1 - p^{-\operatorname{Re}(s)} > 0$ for all primes $p \ge 2$ and $\operatorname{Re}(s) > 0$, the Euler product relation $L(s,\chi) = L(s,\chi_{\mathrm{prim}})\prod_{p \mid N, p \nmid f_\chi} (1 - \chi_{\mathrm{prim}}(p)p^{-s})$ transfers `ZeroFreeAll` immediately to `UpperTheory.EveryCharacter` (Theorem 1.1).
2. **Primitive reflection (`CritLine.lean`):** If $\chi$ is primitive and $L(s,\chi) = 0$ with $0 < \operatorname{Re}(s) < 1/2$, non-vanishing of $\gamma_\infty(s,\chi) = \Gamma_{\mathbb{R}}(s + \mathfrak{a}_\chi)$ on $\operatorname{Re}(s) > 0$ implies $\Lambda(s,\chi) = 0$, hence $\Lambda(1-s,\chi^{-1}) = 0$ and $L(1-s,\chi^{-1}) = 0$ at $\operatorname{Re}(1-s) > 1/2$, contradicting Theorem 1.1.
3. **Arbitrary characters in $0 < \operatorname{Re}(s) < 1$ (`ClaimStrip.lean`):** Because $|1 - \chi_{\mathrm{prim}}(p)p^{-s}| > 0$ holds throughout $\operatorname{Re}(s) > 0$, any zero of $L(s,\chi)$ in $0 < \operatorname{Re}(s) < 1$ is a zero of $L(s,\chi_{\mathrm{prim}})$, forcing $\operatorname{Re}(s) = 1/2$ (Theorem 1.2 and Corollary 1.3).

---

## 3. Artin–Frobenius Embedding and the Automorphic Window (`VWin` at $401$)

- **Host frames and Frobenius coset weights (`Frame.Shares`):** To majorize $\mathrm{Gm}_{\Lambda_\psi}(y)$ on $[Y, Y^{3/2}]$, `HostRaw` embeds $\psi$ via an Artin map $\mathrm{art}_H$ with target coset distribution
  $$\lambda_\varphi(\gamma) = \frac{4\,\mathbf{1}_{A_0}(\gamma) + 3\,\mathbf{1}_{A \setminus A_0}(\gamma)}{3o + 1}, \qquad \left|\frac{|\{t \in T_H : t - \gamma \in A_0\}|}{|T_H|} - \lambda_\varphi(\gamma)\right| \le \delta,$$
  whose difference $4 - 3 = 1$ over $3o + 1$ matches the exact Fourier weights of $\mathrm{Gm}_\Lambda(y)$ (`WindowInequalityOfArtinInputs`).
- **Stage 1 — Internal Galois construction (`GeoOne` $\to$ `RowSrc`, 60,637 modules):** Proves a weight-$1$ holomorphic Lefschetz trace formula (`GeometricRealizationOfWeightOne`, `lem_01791`) and combines it with theta lifting (`GaloisRepresentationsOfThetaLift`, `lem_00037`) to construct local-global compatible Galois representations $r_{\pi,\iota} : \mathrm{Gal}(\Omega/E) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ for polarized regular algebraic cuspidal representations (`RowSrc`, `lem_00012`), plus local Langlands parameters (`RecTExists`).
- **Stage 2 — Automorphic Window `VWin` (`TopMainZj`, 157,199 modules):** Combines Bernstein–Zelevinsky/Moy–Prasad local $\mathrm{GL}_n$ theory, isobaric base change (`DefiniteNHolds`, `lem_00011`), Clozel's purity lemma (`ClozelPurity.lean`), Berger's $p$-adic monodromy theorem (`DeRhamPotSemistable.lean`: `IsDR → IsPst`), Galois cohomology finiteness (`TemperedProductOfSquareIntegrable`, `lem_00028`), and Serre–Tate / Gauss–Manin CM period comparisons to prove $\forall \psi \in \mathcal{P}, \mathrm{VWinAt}(\psi, 401)$, which supplies `HostExW (3/2) (GChi ψ).req` via `supplyChi`.

---

## 4. The Four Pillars of the Global Connectedness Bound (`TopG` & `EveryCharacterE`)

In `EveryCharacterE.hypsE₂` (`lem_00255`) and `EveryCharacterOfLiteratureOfVWin` (`lem_00041`), the smooth-design selection principle `TopG` (`ShapeWin.lean`) is established by uniting four deep pillars:

1. **Pillar A — Arakelov Geometry & Moriwaki Covolume Positivity (`CovolX`, 68,825 modules):** Formalizes characteristic-zero resolution of singularities (`BlowupSequence`), Poincaré–Lelong, arithmetic Hilbert–Samuel, and Moriwaki's volume/self-intersection inequalities (`MoriwakiBigStatement`, `lem_01817`, `lem_00535`) to prove the covolume positivity threshold $C_0$ (`linked_bundles_l3_of_open`).
2. **Pillar B — Siegel–Weil Correspondence, Type-II Howe Duality & Archimedean Cone (56,831 modules):** Combines convergent unitary Siegel–Weil identities, Mínguez's explicit Howe correspondence on $\mathrm{GL}_n(k) \times \mathrm{GL}_m(k)$ (`MinguezThetaGL`), and archimedean Weil–Fock orbital non-vanishing on the non-exceptional cone (`NeConeA`, `lem_00469`).
3. **Pillar C — Harmonic Analysis & Off-$K_0$ Fourier Decay (15,539 modules):** Uses unitary branching multiplicity one and spectral gap bounds (`OffK0Closed.offDiag`, `lem_07476`) to prove rank-$3$ off-diagonal Fourier decay on flag varieties (`selection_closed_of_wu_decay`).
4. **Pillar D — Bhatt–Scholze Prismatic $F$-Crystals & Wild Ramification Bounds (7,227 modules):** Formalizes the equivalence between $\mathbb{Z}_\ell$-crystalline Galois lattices and prismatic $F$-crystals (`BhattScholzeIntegral.lean`), Fontaine's $B_{\mathrm{cris}} \subset B_{\mathrm{dR}}$, and local Tate Euler characteristics to prove uniform period denominator bounds for $C \ge 40$ (`lem_116027`, `lem_94874`) and control wild primes $p \in \{2, 3\}$ (`ClosedOfAll.lean`).

Evaluating `TopG` at $\lambda = 3/2$ against `supplyChi` in `EveryCharacter.plugWin` yields $\mathrm{Gm}_{\Lambda_\psi}(y) \le y^{1/2+\varepsilon}$ on $[Y, Y^{3/2}]$, completing the proof of `ZeroFreeAll` and GRH. Meanwhile, `CorGKOf` (`lem_00005`, Theorem 1.4) uses $\mathrm{U}(3)$ descent over $\mathbb{Q}(\sqrt{-3})$ ($h = 1$) and K. Kato's (2004) Selmer finiteness theorem (`KatoO`) in a parallel branch independent of GRH.

---

## 5. Rosetta Stone & Three-Point Referee Protocol

| Lean 4 Identifier | Classical Mathematical Object | Exact Role |
| :--- | :--- | :--- |
| `Statements.DirichletLZerosOnLine` | Full GRH (Theorem 1.2) | $0 < \operatorname{Re}(s) < 1 \wedge L(s,\chi)=0 \Rightarrow \operatorname{Re}(s)=1/2$ (`Mathlib`) |
| `UpperTheory.EveryCharacter` | Right half-plane non-vanishing (Theorem 1.1) | $\operatorname{Re}(s) > 1/2 \wedge (\chi \neq 1 \vee s \neq 1) \Rightarrow L(s,\chi) \neq 0$ |
| `Formalism.HC.An.G` / `An.gChi` | Smoothed von Mangoldt sums $G(y), g_\chi(y)$ | Cesàro sums minus exact polar residues at $s=1$ |
| `Formalism.HC.Level.Gm` | Master cyclic packet $\mathrm{Gm}_\Lambda(y)$ | $G(y) + (3o+1)^{-1}\sum_{\eta \in \langle\psi\rangle\setminus\{1\}} \operatorname{Re} g_\eta(y)$ |
| `Deduction.zeroFree_of_rpow_window` | Windowed Landau criterion | $\mathrm{Gm}_\Lambda(y) \le C y^\theta$ on $[Y_k, Y_k^{3/2}] \Rightarrow$ zero-freeness |
| `Frame.lam` / `Frame.Shares` | Frobenius coset weights | Weights $\frac{4}{3o+1}$ on $A_0$, $\frac{3}{3o+1}$ on $A \setminus A_0$ (error $\le \delta$) |
| `UpperTheory.GalStar.Row0b recT` | Galois representations $r_{\pi,\iota}$ | Weight-$1$ Lefschetz + theta lift (`RowSrc`, `lem_00012`) |
| `UpperTheory.Top.VWin` | Automorphic window at $C_t = 401$ | $\forall \psi \in \mathcal{P}, \mathrm{VWinAt}(\psi, 401)$ (`TopMainZj`, `lem_00010`) |
| `GlobalTheory.CovTop.CovolX` | Moriwaki–Arakelov covolume threshold $C_0$ | Ensures $L_3$ positivity on linked bundles (`lem_01817`, `lem_00535`) |
| `MinguezThetaGL` / `NeConeA` | Type-II Howe & archimedean cone | Theta matching on $\mathrm{GL}_n \times \mathrm{GL}_m$ & Weil–Fock non-vanishing |
| `OffK0Closed.offDiag` | Off-$K_0$ Fourier decay | Rank-$3$ off-diagonal spectral bound (`lem_07476`) |
| `BhattScholzeIntegral` / `Conclusion2` | Prismatic $F$-crystals & period bounds | $\mathbb{Z}_\ell$-crystalline lattices & bounds for $C \ge 40$ (`lem_116027`) |
| `SmallClassNumbers.Bound` / `ShaU` | Cyclotomic Selmer bound over $\mathbb{Q}$ | Theorem 1.4 (`CorGKOf`), parallel branch via $\mathrm{U}(3)/\mathbb{Q}(\sqrt{-3})$ & `KatoO` |

### Referee Verification Checklist
1. **Target Definition Integrity:** Human inspection of the 34 lines of `Main.lean` and `Statements.lean` against official `Mathlib` (`0df444a3...`, Lean `v4.33.1`).
2. **Static Absence of Kernel Bypasses:** Verified across all 175,187 `.lean` files: `0` occurrences of `axiom`, `sorry`, `admit`, `native_decide`, `@[implemented_by]`, `@[csimp]`, `@[extern]`, `unsafe`; internal unconditional proof of `OpenLiteratureStatements` and `OpenImageCondition`.
3. **Clean-Room Kernel Replay:** Reproducible execution of `lake build Main` + `lean4checker` + `#print axioms Main.LFunction_eq_zero_re` confirming exclusively `{propext, Classical.choice, Quot.sound}`.
