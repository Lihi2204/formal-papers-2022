# On the Existence of Para-Kenmotsu Manifolds (`arXiv:2209.01102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Gherici Beldjilali, *On the existence of para-Kenmotsu manifolds* (`arXiv:2209.01102v1`).

## Source & Attribution

- **Title**: *On the existence of para-Kenmotsu manifolds*
- **Author(s)**: Gherici Beldjilali
- **Copyright**: Copyright © 2022 Gherici Beldjilali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01102 (`arXiv:2209.01102v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Sinha and Sai Prasad (1995) defined a **para-Kenmotsu** (or `P`-Kenmotsu) manifold as an $n$-dimensional almost para-contact Riemannian manifold $(M, \varphi, \xi, \eta, g)$ satisfying
$$\mathrm{d}\eta = 0, \qquad \nabla_X \xi = \varphi^2 X = X - \eta(X)\xi,$$
together with the second covariant derivative condition
$$(\nabla_X \nabla_Y \eta) Z = \bigl(-g(X, Z) + \eta(X)\eta(Z)\bigr)\eta(Y) + \bigl(-g(X, Y) + \eta(X)\eta(Y)\bigr)\eta(Z)$$
for all vector fields $X, Y, Z$ on $M$, where $\nabla$ is the Levi-Civita connection of $g$.

Beldjilali proves that this system is inconsistent for every Riemannian manifold of dimension $n \ge 2$ ($\mathrm{rank}\,\varphi = n - 1 \ge 1$) via three independent structural arguments:

1. **Failure of $C^\infty(M)$-linearity in $Y$**: While the right-hand side $T(X, Y) Z$ is $C^\infty(M)$-linear in $Y$, the left-hand side satisfies $(\nabla_X \nabla_{f Y} \eta) Z = X(f)(\nabla_Y \eta) Z + f (\nabla_X \nabla_Y \eta) Z$, forcing $X(f)(\nabla_Y \eta) Z = 0$ for all smooth functions $f$ and vector fields $X, Y, Z$.
2. **Failure of $(Y, Z)$-symmetry**: While $T(X, Y) Z = T(X, Z) Y$, the left-hand side satisfies $(\nabla_X \nabla_Y \eta) Z - (\nabla_X \nabla_Z \eta) Y = (\nabla_Z \eta)(\nabla_X Y) - (\nabla_Y \eta)(\nabla_X Z)$ whenever $\mathrm{d}\eta = 0$, which fails whenever $\ker \eta \ne \{0\}$.
3. **Evaluation at $Y = \xi$**: Closure $\mathrm{d}\eta = 0$ implies $\nabla_\xi \xi = 0$, so $(\nabla_X \nabla_\xi \eta) Z = 0$, whereas $T(X, \xi) Z = -g(X, Z) + \eta(X)\eta(Z)$. Equating both sides yields $g(X, Z) = \eta(X)\eta(Z)$ identically, contradicting positive-definiteness of $g$ on $\ker \eta$ whenever $\dim M \ge 2$.

## Module & Declaration Map

| Source (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2209_01102`) | Role |
| :--- | :--- | :--- |
| Section 2, `(2.1)`–`(2.5)` | `TauCeti.Manifold.AlmostParacontactMetricStructure`, `rank_φ_add_one` | Almost para-contact Riemannian structure & `rank φ = n - 1` |
| Section 2, `(2.6)`–`(2.7)` | `secondCovDerivEta`, `paraKenmotsuRhs`, `IsParaKenmotsu`, `IsParaKenmotsu.covDeriv_ξ_eq_φ_φ` | Defining para-Kenmotsu axioms |
| Section 3, First problem | `secondCovDerivEta_smul_mid`, `IsParaKenmotsu.mvfderiv_mul_covDerivEta_eq_zero`, `not_isParaKenmotsu_first_problem` | Failure of $C^\infty(M)$-linearity in $Y$ |
| Section 3, Second problem | `secondCovDerivEta_sub_swap_of_twoDEta_eq_zero`, `IsParaKenmotsu.covDerivEta_covDeriv_symm`, `not_isParaKenmotsu_second_problem` | Failure of $(Y, Z)$-symmetry under $\mathrm{d}\eta = 0$ |
| Section 3, Third problem `(3.1)`–`(3.3)` | `covDeriv_ξ_self_eq_zero_of_twoDEta_eq_zero`, `secondCovDerivEta_ξ_mid`, `IsParaKenmotsu.inner_eq_η_mul_η` | $\nabla_\xi \xi = 0$ and $g(u, v) = \eta(u)\eta(v)$ |
| Section 3, Main conclusion | `not_isParaKenmotsu_of_exists_ker_η_ne_zero`, `isEmpty_isParaKenmotsu`, `not_isParaKenmotsu_flatAlmostParacontactR3` | Non-existence for all Riemannian manifolds with `2 ≤ finrank ℝ E` & `ℝ³` witness |
| Boundary case (`dim M = 1`) | `stdParaKenmotsuR1`, `isParaKenmotsu_stdParaKenmotsuR1`, `not_forall_not_isParaKenmotsu_R1` | Trivial `1`-dimensional model satisfying `(2.1)`–`(2.7)` |

## Formalization Notes

- **Implicit Dimension, Nonemptiness, and Hausdorff Hypotheses in the Main Non-Existence Statement** (`main.tex`, Abstract `L72` and Section 3 `L127`, `L196–199`, `arXiv:2209.01102v1`):
  The source note states without an explicit dimension restriction (and under standard implicit differential-geometric manifold conventions) that para-Kenmotsu manifolds satisfying `(2.6)`–`(2.7)` do not exist (`"condition (2.7) ... is never satisfied"` / `"never fulfills"`). In Section 3 (`Third problem`, `L188–196`), equating `(3.2)` and `(3.3)` yields
  $$-g(X, Z) + \eta(X)\eta(Z) = 0$$
  for all vector fields $X, Z$. For $n = \dim M \ge 2$ (equivalently $\mathrm{rank}\,\varphi = n - 1 \ge 1$), $\ker \eta$ has dimension $n - 1 \ge 1$ and contains nonzero tangent vectors $v$ with $g(v, v) > 0 = \eta(v)^2$, yielding a contradiction (and similarly validating the first and second obstructions). Three standing or boundary hypotheses are required in Lean 4:
  - **`2 ≤ Module.finrank ℝ E` ($\dim M \ge 2$)**: When $n = 1$, $\ker \eta = \{0\}$, $\varphi = 0$ ($\mathrm{rank}\,\varphi = 0$), $\nabla \eta = 0$, and $g(X, Z) = \eta(X)\eta(Z)$ holds identically. `Papers.arxiv_2209_01102.stdParaKenmotsuR1`, `Papers.arxiv_2209_01102.isParaKenmotsu_stdParaKenmotsuR1`, and `Papers.arxiv_2209_01102.not_forall_not_isParaKenmotsu_R1` construct the canonical $1$-dimensional smooth Riemannian almost para-contact structure on $\mathbb{R}$ ($\varphi = 0$, $\xi = 1$, $\eta(v) = v$) and prove that it satisfies all axioms `(2.1)`–`(2.7)`.
  - **`[Nonempty M]`**: On the empty manifold $M = \emptyset$, all universally quantified tangent-vector and smooth-section conditions in `Papers.arxiv_2209_01102.IsParaKenmotsu` hold vacuously, so non-existence applies to nonempty manifolds.
  - **`[T2Space M]`**: Standard Hausdorff-manifold standing assumption in differential geometry, used to extend pointwise tangent vectors in $\ker \eta$ (and arbitrary tangent vectors) to global smooth vector fields on $M$ in the three obstruction arguments (`Papers.arxiv_2209_01102.not_isParaKenmotsu_first_problem`, `Papers.arxiv_2209_01102.not_isParaKenmotsu_second_problem`, `Papers.arxiv_2209_01102.IsParaKenmotsu.inner_eq_η_mul_η`, `Papers.arxiv_2209_01102.not_isParaKenmotsu_of_exists_ker_η_ne_zero`, and `Papers.arxiv_2209_01102.isEmpty_isParaKenmotsu`).
  - `Papers.arxiv_2209_01102.isEmpty_isParaKenmotsu` formalizes the sharp non-existence theorem under `[T2Space M]`, `[Nonempty M]`, and `2 ≤ Module.finrank ℝ E` (alongside `Papers.arxiv_2209_01102.not_isParaKenmotsu_of_exists_ker_η_ne_zero`, `Papers.arxiv_2209_01102.not_isParaKenmotsu_first_problem`, and `Papers.arxiv_2209_01102.not_isParaKenmotsu_second_problem` under `∃ x v, S.η x v = 0 ∧ v ≠ 0`), and `Papers.arxiv_2209_01102.not_isParaKenmotsu_flatAlmostParacontactR3` witnesses joint-hypothesis non-vacuity on `EuclideanSpace ℝ (Fin 3)` (`dim M = 3`).
