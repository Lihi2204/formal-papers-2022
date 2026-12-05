module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayatri Čaklović,
   "The infinity norm bounds and characteristic polynomial for high order RK matrices",
   arXiv:2203.04086 (v1), https://arxiv.org/abs/2203.04086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2203_04086.CollocationNorm
public import Papers.arxiv_2203_04086.LobattoRemainder

/-!
# Infinity-Norm Bounds for High-Order Runge–Kutta Collocation Matrices

This module formalizes the main `ℓ^∞` operator norm bounds of Section 2 of Gayatri Čaklović,
*The infinity norm bounds and characteristic polynomial for high order RK matrices*
(`arXiv:2203.04086v1`, https://arxiv.org/abs/2203.04086):

1. **Quadrature rules exact of degree `2m - 2` (`m = M + 1`, Section 2.1)**:
   For any `(M + 1)`-stage quadrature rule on `[0, 1]` with pairwise distinct nodes, positive
   weights, and polynomial exactness of degree at least `2M = 2m - 2`, the collocation
   Runge–Kutta matrix `A = collocationMatrix Q.nodes` satisfies
   `t_max ≤ ‖A‖_∞ ≤ √t_max ≤ 1`, where `t_max = max_i t_i` (equal to `t_m` when the nodes are
   sorted increasingly), with specializations to Legendre–Gauss, left Legendre–Gauss–Radau, and
   flipped Legendre–Gauss–Radau collocation matrices.
2. **Gauss–Lobatto quadrature rules (`m = M + 1 ≥ 2`, Section 2.2)**:
   Although the `(M + 1)`-point Gauss–Lobatto rule is exact only up to degree `2M - 1 = 2m - 3`
   and fails exactness at degree `2M`, the Peano/Hermite remainder bound gives `∫_0^1 p(s)^2 ds ≤ 1`
   and hence the same double inequality `t_m ≤ ‖A‖_∞ ≤ √t_m ≤ 1` (in particular `‖A‖_∞ = 1` on
   `[0, 1]` since `t_m = 1`).

## Main declarations

* Exact degree-`2M` bounds (Section 2.1):
  `unitIntervalInner_poly_sq_le_one_of_isExactOfDegree`,
  `abs_integral_poly_le_sqrt_node_of_isExactOfDegree`,
  `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree`,
  `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone`,
  `linfty_opNorm_collocationMatrix_gaussLegendre_bounds`,
  `linfty_opNorm_collocationMatrix_lgr_bounds`,
  `linfty_opNorm_collocationMatrix_flgr_bounds`,
  `linfty_opNorm_collocationMatrix_flgr_eq_one`.
* Gauss–Lobatto bounds (Section 2.2):
  `not_isExactOfDegree_two_mul_gaussLobattoUnitRule`,
  `abs_integral_poly_le_sqrt_node_of_hasLobattoRemainder`,
  `linfty_opNorm_collocationMatrix_bounds_of_hasLobattoRemainder`,
  `linfty_opNorm_collocationMatrix_gaussLobatto_bounds`,
  `linfty_opNorm_collocationMatrix_gaussLobatto_eq_one`.

## Source correspondence

All references are to `main.tex` (`arXiv:2203.04086v1`):

*  (lines 132–141): `unitIntervalInner_poly_sq_le_one_of_isExactOfDegree`.
* Lines 142–151 (Section 2.1 main result `t_m ≤ ‖A‖_∞ ≤ √t_m ≤ 1`):
  `abs_integral_poly_le_sqrt_node_of_isExactOfDegree`,
  `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree`,
  `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone`,
  `linfty_opNorm_collocationMatrix_gaussLegendre_bounds`,
  `linfty_opNorm_collocationMatrix_lgr_bounds`,
  `linfty_opNorm_collocationMatrix_flgr_bounds`,
  `linfty_opNorm_collocationMatrix_flgr_eq_one`.
* Lines 153–189 (Section 2.2 Gauss–Lobatto result `t_m ≤ ‖A‖_∞ ≤ √t_m ≤ 1` for `m ≥ 2`):
  `not_isExactOfDegree_two_mul_gaussLobattoUnitRule`,
  `abs_integral_poly_le_sqrt_node_of_hasLobattoRemainder`,
  `linfty_opNorm_collocationMatrix_bounds_of_hasLobattoRemainder`,
  `linfty_opNorm_collocationMatrix_gaussLobatto_bounds`,
  `linfty_opNorm_collocationMatrix_gaussLobatto_eq_one`.

## Formalization Notes

* In `main.tex` line 148, the displayed inequality
  `t_i ≤ |∫_0^{t_i} p(s) ds| ≤ √t_i` states the lower bound `t_i ≤ |∫_0^{t_i} p(s) ds|` for an
  arbitrary polynomial `p ∈ P_{m-1}` with `max_i |p(t_i)| = 1`. That lower bound holds for the
  constant polynomial `p ≡ 1` (used in line 108 to obtain `t_m ≤ ‖A‖_∞`), whereas for general `p`
  with `max_i |p(t_i)| = 1` only the upper bound `|∫_0^{t_i} p(s) ds| ≤ √t_i` holds
  (`abs_integral_poly_le_sqrt_node_of_isExactOfDegree`), which suffices for `‖A‖_∞ ≤ √t_m ≤ 1`.
-/

public section

namespace Papers.arxiv_2203_04086

open scoped Polynomial Matrix Matrix.Norms.Operator
open Quadrature

/-! ### Private helpers for polynomial degree and node extrema -/

private lemma natDegree_le_of_mem_degreeLT {M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) : p.natDegree ≤ M := by
  rw [Polynomial.mem_degreeLT] at hp
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Polynomial.degree_eq_natDegree hp0] at hp
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)

private lemma sup'_nodes_nonneg_of_isInUnitInterval {M : ℕ} {Q : UnitRule (M + 1)}
    (hin : Q.IsInUnitInterval) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty Q.nodes :=
  le_trans (hin 0).1 (Finset.le_sup' Q.nodes (Finset.mem_univ (0 : Fin (M + 1))))

private lemma sup'_nodes_le_one_of_isInUnitInterval {M : ℕ} {Q : UnitRule (M + 1)}
    (hin : Q.IsInUnitInterval) :
    Finset.univ.sup' Finset.univ_nonempty Q.nodes ≤ 1 :=
  Finset.sup'_le _ _ fun i _ ↦ (hin i).2

private lemma sup'_eq_last_of_monotone {M : ℕ} {t : Fin (M + 1) → ℝ} (hmono : Monotone t) :
    Finset.univ.sup' Finset.univ_nonempty t = t (Fin.last M) :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ hmono (Fin.le_last i))
    (Finset.le_sup' t (Finset.mem_univ (Fin.last M)))

private lemma collocationMatrix_upper_bound_of_unitInner_le_one {M : ℕ} {Q : UnitRule (M + 1)}
    (hinj : Function.Injective Q.nodes) (hin : Q.IsInUnitInterval)
    (hinner : ∀ p ∈ Polynomial.degreeLT ℝ (M + 1),
      (∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) →
      unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) ≤ 1) :
    ‖collocationMatrix Q.nodes‖ ≤
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty Q.nodes) := by
  set tMax : ℝ := Finset.univ.sup' Finset.univ_nonempty Q.nodes
  rw [linfty_opNorm_collocationMatrix_le_iff_degreeLT hinj (Real.sqrt_nonneg tMax)]
  intro p hp hp_norm i
  have hmax : ∀ j : Fin (M + 1), |p.eval (Q.nodes j)| ≤ 1 := fun j ↦ by
    have hj : ‖p.eval (Q.nodes j)‖ ≤ ‖fun k : Fin (M + 1) ↦ p.eval (Q.nodes k)‖ :=
      norm_le_pi_norm (fun k : Fin (M + 1) ↦ p.eval (Q.nodes k)) j
    rw [hp_norm, Real.norm_eq_abs] at hj
    exact hj
  have hcs := sq_abs_integral_poly_le_mul_unitIntervalInner p (hin i)
  have hu := hinner p hp hmax
  have hnode_le : Q.nodes i ≤ tMax := Finset.le_sup' Q.nodes (Finset.mem_univ i)
  have hsq_le : |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2 ≤ tMax := by
    calc
      |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2
          ≤ Q.nodes i * unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) := hcs
      _ ≤ Q.nodes i * 1 := mul_le_mul_of_nonneg_left hu (hin i).1
      _ = Q.nodes i := mul_one _
      _ ≤ tMax := hnode_le
  exact Real.abs_le_sqrt (by simpa [sq_abs] using hsq_le)

/-! ### Section 2.1: Exact Quadrature for Degree `2m - 2` or Higher -/

/-- `L^2([0, 1])` unit-interval inner product bound `\int_0^1 p(s)^2 ds ≤ 1` for any polynomial
`p ∈ Polynomial.degreeLT ℝ (M + 1)` with `|p(t_i)| ≤ 1` at the nodes of a positive unit quadrature
rule exact of degree `2 * M`. -/
theorem unitIntervalInner_poly_sq_le_one_of_isExactOfDegree {M : ℕ} {Q : UnitRule (M + 1)}
    (hpos : Q.IsPositive) (hdeg : Q.IsExactOfDegree (2 * M)) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1))
    (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) :
    unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) ≤ 1 := by
  have hp_deg : p.natDegree ≤ M := natDegree_le_of_mem_degreeLT hp
  have hp2_deg : (p ^ 2).natDegree ≤ 2 * M :=
    Polynomial.natDegree_pow_le.trans (by omega)
  have hexact : Q.eval (fun s ↦ (p ^ 2).eval s) = ∫ s in (0 : ℝ)..1, (p ^ 2).eval s :=
    hdeg (p ^ 2) hp2_deg
  have heval_eq : unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) =
      ∑ i : Fin (M + 1), Q.weights i * p.eval (Q.nodes i) ^ 2 := by
    rw [unitIntervalInner_apply]
    have hfun : (fun s : ℝ ↦ p.eval s * p.eval s) = fun s ↦ (p ^ 2).eval s := by
      ext s; simp [sq]
    rw [hfun, ← hexact, UnitRule.eval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq, smul_eq_mul]
  rw [heval_eq]
  calc
    ∑ i : Fin (M + 1), Q.weights i * p.eval (Q.nodes i) ^ 2
        ≤ ∑ i : Fin (M + 1), Q.weights i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsq : p.eval (Q.nodes i) ^ 2 ≤ 1 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2
          exact mul_le_mul_of_nonneg_left hsq (hpos i).le
    _ = 1 := by
          simp_rw [mul_one]
          exact hdeg.sum_weights

/-- Pointwise integral upper bound `|∫_0^{t_i} p(s) ds| ≤ √t_i` for `p ∈ Polynomial.degreeLT ℝ
(M + 1)` bounded by `1` on the nodes of a positive unit quadrature rule exact of degree `2 * M`. -/
theorem abs_integral_poly_le_sqrt_node_of_isExactOfDegree {M : ℕ} {Q : UnitRule (M + 1)}
    (hin : Q.IsInUnitInterval) (hpos : Q.IsPositive) (hdeg : Q.IsExactOfDegree (2 * M))
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ (M + 1))
    (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) (i : Fin (M + 1)) :
    |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ≤ Real.sqrt (Q.nodes i) := by
  have hcs := sq_abs_integral_poly_le_mul_unitIntervalInner p (hin i)
  have hu := unitIntervalInner_poly_sq_le_one_of_isExactOfDegree hpos hdeg hp hmax
  have hsq : |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2 ≤ Q.nodes i := by
    calc
      |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2
          ≤ Q.nodes i * unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) := hcs
      _ ≤ Q.nodes i * 1 := mul_le_mul_of_nonneg_left hu (hin i).1
      _ = Q.nodes i := mul_one _
  exact Real.abs_le_sqrt (by simpa [sq_abs] using hsq)

/-- **Main infinity-norm bound for quadrature rules exact of degree `2m - 2`**: for an
`(M + 1)`-stage (`m = M + 1`) unit quadrature rule `Q` with pairwise distinct nodes in `[0, 1]`,
positive weights, and exactness degree `2 * M`, letting `t_max = max_i Q.nodes i`,
`t_max ≤ ‖collocationMatrix Q.nodes‖ ≤ √t_max ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree {M : ℕ} {Q : UnitRule (M + 1)}
    (hinj : Function.Injective Q.nodes) (hin : Q.IsInUnitInterval) (hpos : Q.IsPositive)
    (hdeg : Q.IsExactOfDegree (2 * M)) :
    Finset.univ.sup' Finset.univ_nonempty Q.nodes ≤ ‖collocationMatrix Q.nodes‖ ∧
      ‖collocationMatrix Q.nodes‖ ≤
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty Q.nodes) ∧
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty Q.nodes) ≤ 1 := by
  refine ⟨sup'_nodes_le_linfty_opNorm_collocationMatrix hinj, ?_, ?_⟩
  · exact collocationMatrix_upper_bound_of_unitInner_le_one hinj hin
      fun _ hp hmax ↦ unitIntervalInner_poly_sq_le_one_of_isExactOfDegree hpos hdeg hp hmax
  · exact Real.sqrt_le_one.mpr (sup'_nodes_le_one_of_isInUnitInterval hin)

/-- **Ordered-node infinity-norm bound for quadrature rules exact of degree `2m - 2`**: when
`Q.nodes` is monotone (`t_0 ≤ ⋯ ≤ t_M`), `t_M ≤ ‖collocationMatrix Q.nodes‖ ≤ √t_M ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone {M : ℕ}
    {Q : UnitRule (M + 1)} (hmono : Monotone Q.nodes) (hinj : Function.Injective Q.nodes)
    (hin : Q.IsInUnitInterval) (hpos : Q.IsPositive) (hdeg : Q.IsExactOfDegree (2 * M)) :
    Q.nodes (Fin.last M) ≤ ‖collocationMatrix Q.nodes‖ ∧
      ‖collocationMatrix Q.nodes‖ ≤ Real.sqrt (Q.nodes (Fin.last M)) ∧
      Real.sqrt (Q.nodes (Fin.last M)) ≤ 1 := by
  have hb := linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree hinj hin hpos hdeg
  rwa [sup'_eq_last_of_monotone hmono] at hb

/-- **Legendre–Gauss collocation infinity-norm bound**: for every `M : ℕ` (`m = M + 1` stages),
`t_M ≤ ‖collocationMatrix (gaussLegendreUnitNodes M)‖ ≤ √t_M ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_gaussLegendre_bounds (M : ℕ) :
    gaussLegendreUnitNodes M (Fin.last M) ≤
        ‖collocationMatrix (gaussLegendreUnitNodes M)‖ ∧
      ‖collocationMatrix (gaussLegendreUnitNodes M)‖ ≤
        Real.sqrt (gaussLegendreUnitNodes M (Fin.last M)) ∧
      Real.sqrt (gaussLegendreUnitNodes M (Fin.last M)) ≤ 1 := by
  have hb := linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone
    (strictMono_gaussLegendreUnitNodes M).monotone (injective_gaussLegendreUnitNodes M)
    (isInUnitInterval_gaussLegendreUnitRule M) (isPositive_gaussLegendreUnitRule M)
    ((isExactOfDegree_gaussLegendreUnitRule M).mono (by omega))
  simpa [gaussLegendreUnitRule_nodes] using hb

/-- **Left Legendre–Gauss–Radau collocation infinity-norm bound**: for every `M : ℕ`
(`m = M + 1` stages), `t_M ≤ ‖collocationMatrix (lgrUnitNodes M)‖ ≤ √t_M ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_lgr_bounds (M : ℕ) :
    lgrUnitNodes M (Fin.last M) ≤ ‖collocationMatrix (lgrUnitNodes M)‖ ∧
      ‖collocationMatrix (lgrUnitNodes M)‖ ≤ Real.sqrt (lgrUnitNodes M (Fin.last M)) ∧
      Real.sqrt (lgrUnitNodes M (Fin.last M)) ≤ 1 := by
  have hb := linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone
    (by rw [lgrUnitRule_nodes]; exact (strictMono_lgrUnitNodes M).monotone)
    (by rw [lgrUnitRule_nodes]; exact injective_lgrUnitNodes M)
    (isInUnitInterval_lgrUnitRule M) (isPositive_lgrUnitRule M)
    (isExactOfDegree_lgrUnitRule M)
  simpa [lgrUnitRule_nodes] using hb

/-- **Flipped Legendre–Gauss–Radau collocation infinity-norm bound**: for every `M : ℕ`
(`m = M + 1` stages), `t_M ≤ ‖collocationMatrix (flgrUnitNodes M)‖ ≤ √t_M ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_flgr_bounds (M : ℕ) :
    flgrUnitNodes M (Fin.last M) ≤ ‖collocationMatrix (flgrUnitNodes M)‖ ∧
      ‖collocationMatrix (flgrUnitNodes M)‖ ≤ Real.sqrt (flgrUnitNodes M (Fin.last M)) ∧
      Real.sqrt (flgrUnitNodes M (Fin.last M)) ≤ 1 := by
  have hb := linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone
    (by rw [flgrUnitRule_nodes]; exact (strictMono_flgrUnitNodes M).monotone)
    (by rw [flgrUnitRule_nodes]; exact injective_flgrUnitNodes M)
    (isInUnitInterval_flgrUnitRule M) (isPositive_flgrUnitRule M)
    (isExactOfDegree_flgrUnitRule M)
  simpa [flgrUnitRule_nodes] using hb

/-- Exact `ℓ^∞` operator norm `‖collocationMatrix (flgrUnitNodes M)‖ = 1` for flipped
Legendre–Gauss–Radau collocation (where `t_M = 1`). -/
theorem linfty_opNorm_collocationMatrix_flgr_eq_one (M : ℕ) :
    ‖collocationMatrix (flgrUnitNodes M)‖ = 1 := by
  obtain ⟨hlo, hhi, _⟩ := linfty_opNorm_collocationMatrix_flgr_bounds M
  rw [flgrUnitNodes_last M] at hlo hhi
  rw [Real.sqrt_one] at hhi
  exact le_antisymm hhi hlo

/-! ### Section 2.2: Gauss–Lobatto Quadrature Nodes (`m = M + 1 ≥ 2`) -/

/-- For every `1 ≤ M` (`m = M + 1 ≥ 2`), the `(M + 1)`-point Gauss–Lobatto rule is **not** exact
at degree `2 * M = 2 * m - 2`, confirming that Section 2.1's hypothesis does not apply directly. -/
theorem not_isExactOfDegree_two_mul_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    ¬ (gaussLobattoUnitRule M).IsExactOfDegree (2 * M) := by
  intro hexact
  have h1 := hexact ((Polynomial.X : ℝ[X]) ^ (2 * M)) (by simp)
  have h2 := integral_pow_two_mul_eq_gaussLobattoUnitRule hM
  have hc_pos : 0 < gaussLobattoErrorConst M := gaussLobattoErrorConst_pos hM
  have hfac_pos : (0 : ℝ) < ((2 * M).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [UnitRule.eval_apply, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    gaussLobattoUnitRule_nodes] at h1
  linarith [mul_pos hc_pos hfac_pos]

/-- Pointwise integral upper bound `|∫_0^{t_i} p(s) ds| ≤ √t_i` for `p ∈ Polynomial.degreeLT ℝ
(M + 1)` bounded by `1` on the nodes of any positive unit rule with a Lobatto remainder
(`1 ≤ M`). -/
theorem abs_integral_poly_le_sqrt_node_of_hasLobattoRemainder {M : ℕ} (hM : 1 ≤ M)
    {Q : UnitRule (M + 1)} {c : ℝ} (hin : Q.IsInUnitInterval) (hpos : Q.IsPositive)
    (hR : HasLobattoRemainder Q c) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ (M + 1))
    (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) (i : Fin (M + 1)) :
    |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ≤ Real.sqrt (Q.nodes i) := by
  have hcs := sq_abs_integral_poly_le_mul_unitIntervalInner p (hin i)
  have hu : unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) ≤ 1 := by
    rw [unitIntervalInner_apply]
    have hfun : (fun s : ℝ ↦ p.eval s * p.eval s) = fun s ↦ p.eval s ^ 2 := by
      ext s; ring
    rw [hfun]
    exact lobatto_integral_sq_le_one hM hpos hR hp hmax
  have hsq : |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2 ≤ Q.nodes i := by
    calc
      |∫ s in (0 : ℝ)..Q.nodes i, p.eval s| ^ 2
          ≤ Q.nodes i * unitIntervalInner (fun s ↦ p.eval s) (fun s ↦ p.eval s) := hcs
      _ ≤ Q.nodes i * 1 := mul_le_mul_of_nonneg_left hu (hin i).1
      _ = Q.nodes i := mul_one _
  exact Real.abs_le_sqrt (by simpa [sq_abs] using hsq)

/-- **Main infinity-norm bound for Lobatto-remainder quadrature rules (`1 ≤ M`, i.e. `m ≥ 2`)**:
for any `(M + 1)`-stage unit rule `Q` with pairwise distinct nodes in `[0, 1]`, positive weights,
and `HasLobattoRemainder Q c`, `t_max ≤ ‖collocationMatrix Q.nodes‖ ≤ √t_max ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_bounds_of_hasLobattoRemainder {M : ℕ} (hM : 1 ≤ M)
    {Q : UnitRule (M + 1)} {c : ℝ} (hinj : Function.Injective Q.nodes)
    (hin : Q.IsInUnitInterval) (hpos : Q.IsPositive) (hR : HasLobattoRemainder Q c) :
    Finset.univ.sup' Finset.univ_nonempty Q.nodes ≤ ‖collocationMatrix Q.nodes‖ ∧
      ‖collocationMatrix Q.nodes‖ ≤
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty Q.nodes) ∧
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty Q.nodes) ≤ 1 := by
  refine ⟨sup'_nodes_le_linfty_opNorm_collocationMatrix hinj, ?_, ?_⟩
  · refine collocationMatrix_upper_bound_of_unitInner_le_one hinj hin fun p hp hmax ↦ ?_
    rw [unitIntervalInner_apply]
    have hfun : (fun s : ℝ ↦ p.eval s * p.eval s) = fun s ↦ p.eval s ^ 2 := by
      ext s; ring
    rw [hfun]
    exact lobatto_integral_sq_le_one hM hpos hR hp hmax
  · exact Real.sqrt_le_one.mpr (sup'_nodes_le_one_of_isInUnitInterval hin)

/-- **Gauss–Lobatto collocation infinity-norm bound (Section 2.2)**: for every `1 ≤ M`
(`m = M + 1 ≥ 2` stages),
`t_M ≤ ‖collocationMatrix (gaussLobattoUnitNodes M)‖ ≤ √t_M ≤ 1`. -/
theorem linfty_opNorm_collocationMatrix_gaussLobatto_bounds {M : ℕ} (hM : 1 ≤ M) :
    gaussLobattoUnitNodes M (Fin.last M) ≤
        ‖collocationMatrix (gaussLobattoUnitNodes M)‖ ∧
      ‖collocationMatrix (gaussLobattoUnitNodes M)‖ ≤
        Real.sqrt (gaussLobattoUnitNodes M (Fin.last M)) ∧
      Real.sqrt (gaussLobattoUnitNodes M (Fin.last M)) ≤ 1 := by
  have hb := linfty_opNorm_collocationMatrix_bounds_of_hasLobattoRemainder hM
    (by rw [gaussLobattoUnitRule_nodes]; exact injective_gaussLobattoUnitNodes M)
    (isInUnitInterval_gaussLobattoUnitRule M)
    (isPositive_gaussLobattoUnitRule hM) (hasLobattoRemainder_gaussLobattoUnitRule hM)
  simp only [gaussLobattoUnitRule_nodes] at hb
  rwa [sup'_eq_last_of_monotone (strictMono_gaussLobattoUnitNodes hM).monotone] at hb

/-- Exact `ℓ^∞` operator norm `‖collocationMatrix (gaussLobattoUnitNodes M)‖ = 1` for
`(M + 1)`-stage (`1 ≤ M`) Gauss–Lobatto collocation on `[0, 1]`. -/
theorem linfty_opNorm_collocationMatrix_gaussLobatto_eq_one {M : ℕ} (hM : 1 ≤ M) :
    ‖collocationMatrix (gaussLobattoUnitNodes M)‖ = 1 := by
  obtain ⟨hlo, hhi, _⟩ := linfty_opNorm_collocationMatrix_gaussLobatto_bounds hM
  rw [gaussLobattoUnitNodes_last hM] at hlo hhi
  rw [Real.sqrt_one] at hhi
  exact le_antisymm hhi hlo

end Papers.arxiv_2203_04086
