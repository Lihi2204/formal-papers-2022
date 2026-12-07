# Screen Almost Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds (`arXiv:2210.04509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Screen Almost Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds*
- **Author(s)**: Sema Kazan, Cumali Yıldırım
- **Copyright**: Copyright © 2022 Sema Kazan, Cumali Yıldırım (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04509 (`arXiv:2210.04509v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2210.04509v1`, Sema Kazan and Cumali Yıldırım, *Screen Almost Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds*) during formalization, together with their amended formulations and compiling Lean 4 counterexamples.

---

### 1. Sign of the $\partial x_{10}$ Component of $W_2$ in Example 1 (`main.tex:541`)

- **Printed statement (`main.tex:519, 541, 547`)**: With $F_7 = -\sin l\,\partial x_9 + \cos l\,\partial x_{10}$ and $\overline{J}\partial x_9 = \partial x_{10}$, $\overline{J}\partial x_{10} = -\partial x_9$, the screen transversal basis vector $W_2$ is written as
  $$W_2 = -\cos l\,\partial x_9 + \sin l\,\partial x_{10}$$
  while asserting $\overline{J} F_7 = W_2$.
- **Note**: Applying $\overline{J}$ directly gives
  $$\overline{J} F_7 = -\sin l\,\overline{J}\partial x_9 + \cos l\,\overline{J}\partial x_{10} = -\cos l\,\partial x_9 - \sin l\,\partial x_{10},$$
  so the second coefficient has a minus sign ($-\sin l$ rather than $+\sin l$).
- **Repair & Lean witness**: `ex1W2 l` in [`Ex1Algebra.lean`](Papers/arxiv_2210_04509/Ex1Algebra.lean) uses the true formula $-\cos l\,\partial x_9 - \sin l\,\partial x_{10}$, and `erratum_example1_W2_sign` in [`Example.lean`](Papers/arxiv_2210_04509/Example.lean) proves $\overline{J} F_7 \neq -\cos l\,\partial x_9 + \sin l\,\partial x_{10}$ at $l = \pi / 2$.

---

### 2. Trivial Screen vs. Strict Isotropic Class in Theorem 1(ii) (`main.tex:627-628`)

- **Printed statement (`main.tex:627-628`, with Section 2 definitions at `main.tex:299-303`)**: *"If $\widetilde{N}$ is an isotropic lightlike submanifold, then $\widetilde{N}$ is also a totally lightlike submanifold."* Here `main.tex:299-300` defines *isotropic* by $s = p < q$ ($S(T\widetilde{N}) = \{0\}$ with $S(T\widetilde{N}^\perp) \neq \{0\}$) and *totally lightlike* by $s = p = q$ ($S(T\widetilde{N}) = \{0\} = S(T\widetilde{N}^\perp)$).
- **Note**: By Definition 1 (`main.tex:415-429`, `mu_subset_transvJ_Dplus` and `sup_screenTransversal_eq`), setting $S(T\widetilde{N}) = \{0\}$ forces $D^* = D_0 = D_1 = \{0\}$, hence $\mu = \{0\}$ and $S(T\widetilde{N}^\perp) = \overline{J}(D^*) \oplus_\perp \mu = \{0\}$. Consequently, no nonempty SASI-lightlike submanifold satisfies strict `PseudoRiemannian.IsIsotropic L` (which requires `Nontrivial (L.screenTransversal x)`), whereas the screen-trivial hypothesis $S(T\widetilde{N}) = \{0\}$ unconditionally implies `PseudoRiemannian.IsTotallyLightlike L` ($S(T\widetilde{N}) = \{0\} = S(T\widetilde{N}^\perp)$).
- **Repair & Lean witness**: `SASISubmanifold.isTotallyLightlike_of_screen_eq_bot` and `SASISubmanifold.isInvariant_of_screen_eq_bot_or_coisotropic_or_totallyLightlike` in [`Defs.lean`](Papers/arxiv_2210_04509/Defs.lean) formalize the sharp screen-trivial statements, `SASISubmanifold.not_isIsotropic` proves the impossibility under strict `PseudoRiemannian.IsIsotropic` when `Nonempty N`, and `exTotallyLightlike_joint_witness` in [`ErrataExamples.lean`](Papers/arxiv_2210_04509/ErrataExamples.lean) exhibits a nonempty totally lightlike SASI-lightlike submanifold of $\mathbb{R}^4_2$.

---

### 3. Sign of the $\nabla^s$ Terms in Theorem 5(i) (`main.tex:744-755`)

- **Printed statement (`main.tex:750`)**: The first integrability condition for $D''$ is stated as
  $$(h(Z, TU) - h(U, TZ) + \nabla^s_U wZ - \nabla^s_Z wU) \in \Gamma(\mu) \quad \text{and} \quad D^l(U, wZ) = D^l(Z, wU).$$
- **Note**: In the proof (`main.tex:761-765`), the $S(T\widetilde{N}^\perp)$-component of $\overline{\nabla}_Z \overline{J}U - \overline{\nabla}_U \overline{J}Z = \overline{J}[Z, U]$ is
  $$h^s(Z, TU) - h^s(U, TZ) + \nabla^s_Z wU - \nabla^s_U wZ$$
  (matching the index order of $D^l(Z, wU) - D^l(U, wZ)$). Reversing the sign of the $\nabla^s$ difference shifts the expression by $2(\nabla^s_U wZ - \nabla^s_Z wU)$, which need not lie in $\mu$ when $D^* \neq \{0\}$.
- **Repair & Lean witness**: `isInvolutive_Dplus_iff` in [`MetricAndIntegrability.lean`](Papers/arxiv_2210_04509/MetricAndIntegrability.lean) proves the exact equivalence with $(h^s(Z, TU) - h^s(U, TZ) + \nabla^s_Z wU - \nabla^s_U wZ) \in \Gamma(\mu)$, and `erratum_theorem5_sign` in [`CurvedCounterexamples.lean`](Papers/arxiv_2210_04509/CurvedCounterexamples.lean) constructs an explicit curved proper `SASISubmanifold` with involutive $D''$ where the repaired condition holds while the printed $\nabla^s_U wZ - \nabla^s_Z wU$ expression leaves $\mu$.

---

### 4. Necessity Clause in Theorem 7 (labeled C, `main.tex:819-830`)

- **Printed statement (`main.tex:824-830`)**: Parallelism of $D^*$ is stated to be equivalent to: *(i) $A_{wV} W$ has no components on $\Gamma(D)$, $\Gamma(D'')$, and $\Gamma(\mathrm{Rad}(T\widetilde{N}))$, and (ii) for $Z \in \Gamma(D'')$, $\nabla^s_X wV$ has no components on $\Gamma(\mu)$.*
- **Note**: From Equation `(n')` (`main.tex:855`),
  $$\rho(\nabla_W V, Z) = \overline{\rho}(-A_{wV} W + \nabla^s_W wV, \overline{J}Z) = -\rho(A_{wV} W, TZ) + \overline{\rho}(\nabla^s_W wV, wZ)$$
  for all $Z \in \Gamma(D'')$. Because $T(D'') = D''$ and $w(D'') = \mu$ are coupled under $\overline{J}Z = TZ + wZ$, vanishing of $\rho(\nabla_W V, Z)$ for all $Z \in \Gamma(D'')$ requires only the coupled relation
  $$\rho(A_{wV} W, TZ) = \overline{\rho}(\nabla^s_W wV, wZ) \quad \forall Z \in \Gamma(D''),$$
  not separate vanishing of the $D''$-component of $A_{wV} W$ and the $\mu$-component of $\nabla^s_W wV$ (and in (ii) the differentiation direction is $W$, matching Equations `(m)`–`(n')`).
- **Repair & Lean witness**: `isParallel_Dstar_iff` in [`Parallel.lean`](Papers/arxiv_2210_04509/Parallel.lean) establishes the exact necessary and sufficient condition $\rho(A_{wV} W, TZ) = \overline{\rho}(\nabla^s_W wV, wZ)$ for all $Z \in \Gamma(D'')$ (with `isParallel_Dstar_of_no_Dplus_and_no_mu` recording the sufficient clause), and `erratum_theoremC_necessity` in [`CurvedCounterexamples.lean`](Papers/arxiv_2210_04509/CurvedCounterexamples.lean) constructs a curved `SASISubmanifold` where $D^*$ is parallel at $0$ while $A_{w F_7} F_7$ has a nonzero $D''$-component and $\nabla^s_{F_7}(w F_7)$ has a nonzero $\mu$-component.

---

### 5. Necessity Clause in Theorem 8 (labeled D, `main.tex:864-874`)

- **Printed statement (`main.tex:872-874`)**: Condition (ii) for parallelism of $D''$ is stated as $h^s(Z, TU) = -\nabla^s_Z wU$ for $U, Z \in \Gamma(D'')$.
- **Note**: Equation `(o)` (`main.tex:903`) gives
  $$\rho(\nabla_Z U, V) = \overline{\rho}(h^s(Z, TU) + \nabla^s_Z wU, \overline{J}V) \quad \forall V \in \Gamma(D^*).$$
  Since $\overline{J}(D^*) \subset S(T\widetilde{N}^\perp)$ has orthogonal complement $\mu$ inside $S(T\widetilde{N}^\perp)$, $\rho(\nabla_Z U, V) = 0$ for all $V \in \Gamma(D^*)$ is equivalent to
  $$h^s(Z, TU) + \nabla^s_Z wU \in \Gamma(\mu),$$
  not $h^s(Z, TU) + \nabla^s_Z wU = 0$, whenever $\mu \neq \{0\}$.
- **Repair & Lean witness**: `isParallel_Dplus_iff` in [`Parallel.lean`](Papers/arxiv_2210_04509/Parallel.lean) proves the exact equivalence with $(h^s(Z, TU) + \nabla^s_Z wU) \in \Gamma(\mu)$ (and `isParallel_Dplus_of_hS_eq_neg_connScreen` records the sufficient condition $h^s(Z, TU) = -\nabla^s_Z wU$), while `erratum_theoremD_necessity` in [`CurvedCounterexamples.lean`](Papers/arxiv_2210_04509/CurvedCounterexamples.lean) verifies on the authors' nonlinear Example 1 immersion `example1Map 0 0` ($t > 0$) that $D''$ is parallel everywhere yet $h^s(F_3, T F_3) + \nabla^s_{F_3}(w F_3) = \frac{1}{2} W_3 \neq 0$.

---

### 6. Operator Domains, Vacuous `wE = 0` on $\overline{J}D^*$, and Omitted $h^l(X, TZ)$ / $h^s(X, TZ)$ Terms in Theorems 10 and 11 (labeled F and G, `main.tex:982-1039`)

- **Printed statements (`main.tex:987-993, 1026-1039`)**:
  1. For $E \in \Gamma(S(T\widetilde{N}^\perp))$, Theorems 10 (labeled F) and 11 (labeled G) apply the tangential decomposition operators $T$ and $w$ as $TE$ and $wE$, and write $\overline{\rho}(\nabla_X TZ - A_{wZ} X, TE)$ in Theorem 11(ii) (labeled G).
  2. In Theorem 10(ii) (labeled F, `main.tex:989-990`), for $E \in \Gamma(\overline{J} D^*)$ the printed condition is $\overline{\rho}(\nabla^s_X wV, wE) = 0$.
  3. Theorem 11 (labeled G, `main.tex:1026-1039`, citing *"Getting $Z$ instead of $V$ in the previous theorem and its proof"*) asserts mixed geodesicity with respect to $D''$ if and only if $\overline{\rho}(D^l(X, wZ), \xi) = 0$ and $\overline{\rho}(A_{wZ} X - \nabla_X TZ, TE) = \overline{\rho}(\nabla^s_X wZ, wE)$, omitting $h^l(X, TZ)$ and $h^s(X, TZ)$.
- **Note**:
  1. By Equations `(a)`–`(c)` (`main.tex:578-605`), $T$ and $w$ act on $T\widetilde{N}$, whereas on $E \in \Gamma(S(T\widetilde{N}^\perp))$ the tangential and screen-transversal parts of $\overline{J}E$ are $BE \in \Gamma(D'') \oplus \Gamma(D^*) \subset \Gamma(T\widetilde{N})$ and $C_s E \in \Gamma(\mu) \subset \Gamma(S(T\widetilde{N}^\perp))$, paired against tangential vectors via the induced metric $\rho$.
  2. For $E = \overline{J}(d\iota W) \in \Gamma(\overline{J} D^*)$ ($W \in \Gamma(D^*)$), $\overline{J}E = -d\iota W \in d\iota(D^*)$, so $BE = -W \neq 0$ while $C_s E = 0$ identically. Hence the printed clause $\overline{\rho}(\nabla^s_X wV, C_s E) = 0$ reduces to $0 = 0$ and fails to constrain the $\overline{J}D^*$-component of $h^s(X, V)$; the true condition on $\overline{J}D^*$ is $\rho(A_{wV} X, W) = 0$ (equivalently $\rho(A_{wV} X, BE) = 0$).
  3. Unlike $V \in \Gamma(D^*)$ (where $TV = 0$), a section $Z \in \Gamma(D'')$ satisfies $TZ \neq 0$, so $h^l(X, TZ)$ and $h^s(X, TZ)$ do not vanish in general and appear alongside $D^l(X, wZ)$ and $\nabla^s_X wZ$:
     - (i) $\overline{\rho}(h^l(X, TZ) + D^l(X, wZ), d\iota\xi) = 0$,
     - (ii) $\rho(\nabla_X TZ - A_{wZ} X, W) = 0$ for $W \in \Gamma(D^*)$ and $\rho(A_{wZ} X - \nabla_X TZ, BE) = \overline{\rho}(h^s(X, TZ) + \nabla^s_X wZ, C_s E)$ for $E \in \Gamma(\mu)$.
- **Repair & Lean witnesses**: `isMixedGeodesicWithDstar_iff` and `isMixedGeodesicWithDplus_iff` in [`Geodesic.lean`](Papers/arxiv_2210_04509/Geodesic.lean) formalize the exact characterizations; `erratum_theoremFG_domain` in [`ErrataExamples.lean`](Papers/arxiv_2210_04509/ErrataExamples.lean) witnesses the operator domain/metric mismatch on `ex1SASI`; and `erratum_theoremF_vacuous` and `erratum_theoremG_missing_h` in [`CurvedCounterexamplesFG.lean`](Papers/arxiv_2210_04509/CurvedCounterexamplesFG.lean) construct curved SASI submanifolds witnessing the vacuous $C_s E = 0$ clause in Theorem 10(ii) (with $h^s(F_5, F_7) \neq 0$ despite all printed conditions holding) and the missing $h^s(X, TZ)$ term in Theorem 11(ii) (with $h(F_5, F_3) = 0$ and $h^s(F_5, T F_3) \neq 0$).

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Sema Kazan and Cumali Yıldırım, *Screen Almost Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds* (`arXiv:2210.04509v1`, `main.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Foundational definitions and Gauss–Weingarten decomposition equations for lightlike submanifolds of indefinite Kaehler manifolds live in the paper-independent geometry leaf [`PaperLib/Geometry/PseudoRiemannian/LightlikeSubmanifold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/PseudoRiemannian/LightlikeSubmanifold.lean) (`namespace PseudoRiemannian`) built on `TauCeti` nondegenerate pseudo-Riemannian metrics (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), smooth almost complex structures (`TauCeti.SmoothAlmostComplexStructure`), covariant derivatives (`CovariantDerivative`), and involutive distributions (`TauCeti.IsInvolutiveDistribution`).

## Module Map

- [`Papers/arxiv_2210_04509.lean`](Papers/arxiv_2210_04509/) — Root export module importing all submodules below.
- [`Papers/arxiv_2210_04509/Defs.lean`](Papers/arxiv_2210_04509/Defs.lean) — Definition 1 (`SASISubmanifold`), Equations `(a)`–`(c)`, Proposition 1 (`isSSILightlike_iff_Dplus_invariant`), and Theorem 1 (`isInvariant_of_screen_eq_bot_or_coisotropic_or_totallyLightlike`, `isInvariant_of_nonproper_class`, `isTotallyLightlike_of_screen_eq_bot`, `not_isIsotropic`).
- [`Papers/arxiv_2210_04509/MetricAndIntegrability.lean`](Papers/arxiv_2210_04509/MetricAndIntegrability.lean) — Gauss–Weingarten decomposition identities `(d)`–`(f)`, Theorem 2 (labeled A) (`isMetricConnection_iff_tanJ_radShape_eq`, `isMetricConnection_iff_radShape_sub_radTransvConn_mem_rad`), and Theorems 3–5 (`isInvolutive_Dprime_iff`, `isInvolutive_Dstar_iff`, `isInvolutive_Dplus_iff`, `isInvolutive_Dplus_of_secondFF_mem_mu`).
- [`Papers/arxiv_2210_04509/Parallel.lean`](Papers/arxiv_2210_04509/Parallel.lean) — Metric identities `(k)`–`(l)` and Theorems 6–8 (labeled B, C, D) (`isParallel_Dprime_iff`, `isParallel_Dstar_iff`, `isParallel_Dstar_of_no_Dplus_and_no_mu`, `isParallel_Dplus_iff`, `isParallel_Dplus_of_hS_eq_neg_connScreen`).
- [`Papers/arxiv_2210_04509/Geodesic.lean`](Papers/arxiv_2210_04509/Geodesic.lean) — Definition 2 (`IsDGeodesic`, `IsDprimeGeodesic`, `IsMixedGeodesicWithDstar`, `IsMixedGeodesicWithDplus`) and Theorems 9–11 (labeled E, F, G) (`isTotallyGeodesic_Dprime_iff`, `isMixedGeodesicWithDstar_iff`, `isMixedGeodesicWithDplus_iff`).
- [`Papers/arxiv_2210_04509/Ex1Algebra.lean`](Papers/arxiv_2210_04509/Ex1Algebra.lean) — Indefinite linear algebra and frame identities for $\mathbb{R}^{12}_2$ and Example 1.
- [`Papers/arxiv_2210_04509/ExampleAmbient.lean`](Papers/arxiv_2210_04509/ExampleAmbient.lean) — Smooth indefinite Kaehler ambient structure on $\mathbb{R}^{12}_2$.
- [`Papers/arxiv_2210_04509/ExampleModel.lean`](Papers/arxiv_2210_04509/ExampleModel.lean) — Lightlike submanifold model for Example 1 (`ex1Lightlike`).
- [`Papers/arxiv_2210_04509/Example.lean`](Papers/arxiv_2210_04509/Example.lean) — Example 1 `SASISubmanifold` instantiation (`ex1SASI`), properness (`ex1SASI_isProper`), and `erratum_example1_W2_sign`.
- [`Papers/arxiv_2210_04509/ErrataExamples.lean`](Papers/arxiv_2210_04509/ErrataExamples.lean) — Differential verification of `example1Map`, joint satisfiability witness `ex1_joint_hypotheses`, totally lightlike non-vacuity witness `exTotallyLightlike_joint_witness`, and `erratum_theoremFG_domain`.
- [`Papers/arxiv_2210_04509/CurvedFrame.lean`](Papers/arxiv_2210_04509/CurvedFrame.lean) — Shared orthogonal-frame SASI submanifold builder in $\mathbb{R}^{12}_2$ (`OrthogonalSASIData`, `mkOrthogonalLightlike`, `mkOrthogonalSASI`, `flatAmbientDeriv`).
- [`Papers/arxiv_2210_04509/CurvedCounterexamplesBase.lean`](Papers/arxiv_2210_04509/CurvedCounterexamplesBase.lean) — Shared coordinate, `v12_8`, smoothness, and differential helpers for the curved counterexamples.
- [`Papers/arxiv_2210_04509/CurvedCounterexamples.lean`](Papers/arxiv_2210_04509/CurvedCounterexamples.lean) — Curved SASI-lightlike submanifold counterexamples witnessing Notes 3–5 (`erratum_theorem5_sign`, `erratum_theoremC_necessity`, `erratum_theoremD_necessity`).
- [`Papers/arxiv_2210_04509/CurvedCounterexamplesFG.lean`](Papers/arxiv_2210_04509/CurvedCounterexamplesFG.lean) — Curved SASI-lightlike submanifold counterexamples witnessing Note 6 (`erratum_theoremF_vacuous`, `erratum_theoremG_missing_h`).

## Correspondence with `arXiv:2210.04509v1` (`main.tex`)

| Source Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2210_04509`) | Module |
| --- | --- | --- |
| Definition 1 (`main.tex:407-429`) | `SASISubmanifold`, `IsSSILightlike`, `SASISubmanifold.IsProper`, `Dprime`, `Dplus`, `mu` | `Defs.lean` |
| Equations `(a)`–`(c)` (`main.tex:566-605`) | `tanJ`, `transvJ`, `tanTransvJ`, `transvTransvJ` | `Defs.lean` |
| Proposition 1 (`main.tex:448-476`) | `isSSILightlike_iff_Dplus_invariant` | `Defs.lean` |
| Theorem 1 (`main.tex:620-652`) | `isInvariant_of_screen_eq_bot_or_coisotropic_or_totallyLightlike`, `isInvariant_of_nonproper_class`, `isTotallyLightlike_of_screen_eq_bot`, `not_isIsotropic` | `Defs.lean` |
| Equations `(d)`–`(f)` (`main.tex:606-617`) | `deriv_J_eq_J_deriv`, `kaehler_gauss_weingarten_decomp`, `covDeriv_tanJ_eq`, `mixedTransvDL_transvJ_eq`, `hS_tanJ_add_connScreen_transvJ_eq` | `MetricAndIntegrability.lean` |
| Theorem 2 (labeled A, `main.tex:654-696`) | `isMetricConnection_iff_tanJ_radShape_eq`, `isMetricConnection_iff_radShape_sub_radTransvConn_mem_rad` | `MetricAndIntegrability.lean` |
| Theorem 3 (`main.tex:698-726`) | `isInvolutive_Dprime_iff` | `MetricAndIntegrability.lean` |
| Theorem 4 (`main.tex:728-742`) | `isInvolutive_Dstar_iff` | `MetricAndIntegrability.lean` |
| Theorem 5 (`main.tex:744-770`) | `isInvolutive_Dplus_iff`, `isInvolutive_Dplus_of_secondFF_mem_mu` | `MetricAndIntegrability.lean` |
| Equations `(k)`–`(l)` (`main.tex:800-811`) | `inducedMetric_Dprime_Dstar_eq`, `inducedMetric_Dprime_Dplus_eq` | `Parallel.lean` |
| Theorem 6 (labeled B, `main.tex:775-817`) | `isParallel_Dprime_iff` | `Parallel.lean` |
| Theorem 7 (labeled C, `main.tex:819-862`) | `isParallel_Dstar_iff`, `isParallel_Dstar_of_no_Dplus_and_no_mu` | `Parallel.lean` |
| Theorem 8 (labeled D, `main.tex:864-907`) | `isParallel_Dplus_iff`, `isParallel_Dplus_of_hS_eq_neg_connScreen` | `Parallel.lean` |
| Definition 2 (`main.tex:909-930`) | `IsDGeodesic`, `IsDprimeGeodesic`, `IsMixedGeodesicWithDstar`, `IsMixedGeodesicWithDplus` | `Geodesic.lean` |
| Theorem 9 (labeled E, `main.tex:932-980`) | `isTotallyGeodesic_Dprime_iff` | `Geodesic.lean` |
| Theorem 10 (labeled F, `main.tex:982-1019`) | `isMixedGeodesicWithDstar_iff` | `Geodesic.lean` |
| Theorem 11 (labeled G, `main.tex:1021-1039`) | `isMixedGeodesicWithDplus_iff` | `Geodesic.lean` |
| Example 1 (`main.tex:485-564`) | `indefR12Metric`, `indefR12J`, `indefR12IsKaehler`, `example1Map`, `ex1_J_relations`, `ex1_metric_relations`, `ex1SASI`, `ex1SASI_isProper`, `mfderiv_example1Map_apply` | `Example.lean`, `ErrataExamples.lean` |
