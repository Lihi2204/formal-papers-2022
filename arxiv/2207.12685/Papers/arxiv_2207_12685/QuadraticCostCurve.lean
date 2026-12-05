module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12685.DisaggExtreme

/-!
# Multi-Time-Step Quadratic Generation Cost Curve and Extreme-Point Reformulation

This module formalizes the multi-time-step concave quadratic generation cost curve, its iterated
box-volume integral, and its finite extreme-point reformulation in Section III-B (lines 659–707,
Equations (26)–(31)) of Bai Cui, Ahmed Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market
Participation of Aggregate Flexible Resources"* (`arXiv:2207.12685v1`), proved under standard Lean
axioms:

1. **Quadratic generation cost curve and iterated box volume integral (Equations (26)–(27))**:
   - `quadCostCurve`: $(\mathbf{p}^0)^\top \mathbf{Q} \mathbf{p}^0 + \mathbf{y}^\top \mathbf{p}^0 +
     z$.
   - `quadObj`: the surrogate quadratic box-volume objective $g(\mathbf{Q}, \mathbf{y}, z)$ in
     Equation (27), together with `quadObj_zero_eq_three_mul_linearObj` ($g(0, \mathbf{y}, z) =
     3 f(\mathbf{y}, z)$).
   - `iteratedBoxIntegral_quadCostCurve_eq_sum`, `iteratedBoxIntegral_quadCostCurve_eq`, and
     `iteratedBoxIntegral_quadCostCurve_le_iff`: closed-form evaluation of the $T$-fold iterated
     box integral in Equation (26) for symmetric $\mathbf{Q}$ (and in particular whenever
     $-\mathbf{Q} \succeq 0$).
2. **Robust feasibility over $\mathcal{D}^+$ and $\mathcal{D}$, and extreme-point reformulation
   (Equations (28)–(31))**:
   - `IsRobustQuadFeasibleOrthog` and `IsRobustQuadFeasible`: robust cost-covering feasibility
     over $\mathcal{D}^+$ and $\mathcal{D}$ with concave curvature $-\mathbf{Q} \succeq 0$.
   - `isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible`: exactness of dropping elementwise
     orthogonality $\mathbf{p}^g \perp \mathbf{p}^\ell$ when $c_b < c_s$ (and $c_b \le c_s$).
   - `IsExtremePointQuadFeasible`, `isRobustQuadFeasible_iff_isExtremePointQuadFeasible`, and
     `isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded`: equivalence of the
     semi-infinite constraint over $\mathcal{D}$ (Equation (29)) to the finite constraint system
     over $\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$ (Equations (30)–(31)).

## Main declarations

- `Papers.arxiv_2207_12685.quadCostCurve`, `Papers.arxiv_2207_12685.quadObj`,
  `Papers.arxiv_2207_12685.quadObj_zero_eq_three_mul_linearObj`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_quadCostCurve_eq_sum`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_quadCostCurve_eq`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_quadCostCurve_le_iff`.
- `Papers.arxiv_2207_12685.IsRobustQuadFeasibleOrthog`,
  `Papers.arxiv_2207_12685.IsRobustQuadFeasible`,
  `Papers.arxiv_2207_12685.IsExtremePointQuadFeasible`,
  `Papers.arxiv_2207_12685.isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible`,
  `Papers.arxiv_2207_12685.isRobustQuadFeasible_iff_isExtremePointQuadFeasible`,
  `Papers.arxiv_2207_12685.isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded`.

## Source correspondence

- Section III-B, lines 663–680, Equations (26)–(27): `quadCostCurve`,
  `quadObj`, `iteratedBoxIntegral_quadCostCurve_eq_sum`, `iteratedBoxIntegral_quadCostCurve_eq`,
  `iteratedBoxIntegral_quadCostCurve_le_iff`.
- Section III-B, lines 682–707, Equations (28)–(31): `IsRobustQuadFeasibleOrthog`,
  `IsRobustQuadFeasible`,
  `IsExtremePointQuadFeasible`, `isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible`,
  `isRobustQuadFeasible_iff_isExtremePointQuadFeasible`,
  `isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded`.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators Set

/-! ### 1. Quadratic generation cost curve and iterated box volume integral -/

/-- The quadratic generation cost curve
$q(\mathbf{p}^0) = (\mathbf{p}^0)^\top \mathbf{Q} \mathbf{p}^0 + \mathbf{y}^\top \mathbf{p}^0 +
z$. -/
def quadCostCurve {T_idx : Type*} [Fintype T_idx] (Q : Matrix T_idx T_idx ℝ)
    (y : T_idx → ℝ) (z : ℝ) (p0 : T_idx → ℝ) : ℝ :=
  p0 ⬝ᵥ (Q *ᵥ p0) + p0 ⬝ᵥ y + z

lemma quadCostCurve_def {T_idx : Type*} [Fintype T_idx] (Q : Matrix T_idx T_idx ℝ)
    (y : T_idx → ℝ) (z : ℝ) (p0 : T_idx → ℝ) :
    quadCostCurve Q y z p0 = p0 ⬝ᵥ (Q *ᵥ p0) + p0 ⬝ᵥ y + z := by rfl

@[simp, grind =]
lemma quadCostCurve_apply {T_idx : Type*} [Fintype T_idx] (Q : Matrix T_idx T_idx ℝ)
    (y : T_idx → ℝ) (z : ℝ) (p0 : T_idx → ℝ) :
    quadCostCurve Q y z p0 = p0 ⬝ᵥ (Q *ᵥ p0) + p0 ⬝ᵥ y + z := by rfl

/-- Setting $\mathbf{Q} = 0$ recovers the linear generation cost curve `linearCostCurve y z`. -/
lemma quadCostCurve_zero {T_idx : Type*} [Fintype T_idx] (y : T_idx → ℝ) (z : ℝ)
    (p0 : T_idx → ℝ) :
    quadCostCurve (0 : Matrix T_idx T_idx ℝ) y z p0 = linearCostCurve y z p0 := by
  simp [quadCostCurve, linearCostCurve_apply]

/-- The surrogate quadratic cost curve objective (Equation (27) of `arXiv:2207.12685v1`):
$$g(\mathbf{Q}, \mathbf{y}, z) :=
  3 \sum_{i < j} Q_{ij} (\bar{p}^0_i + \underline{p}^0_i)(\bar{p}^0_j + \underline{p}^0_j) +
  2 \sum_{i} Q_{ii} ((\bar{p}^0_i)^2 + \bar{p}^0_i \underline{p}^0_i + (\underline{p}^0_i)^2) +
  3 \mathbf{y}^\top (\bar{\mathbf{p}}^0 + \underline{\mathbf{p}}^0) + 6z.$$ -/
def quadObj {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx]
    (pLow pHigh : T_idx → ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) : ℝ :=
  3 * (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Q i j * (pHigh i + pLow i) * (pHigh j + pLow j)) +
    2 * (∑ i : T_idx,
        Q i i * ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2)) +
    3 * (y ⬝ᵥ (pHigh + pLow)) + 6 * z

lemma quadObj_def {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx]
    (pLow pHigh : T_idx → ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    quadObj pLow pHigh Q y z =
      3 * (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
            Q i j * (pHigh i + pLow i) * (pHigh j + pLow j)) +
        2 * (∑ i : T_idx,
            Q i i * ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2)) +
        3 * (y ⬝ᵥ (pHigh + pLow)) + 6 * z := by rfl

@[simp, grind =]
lemma quadObj_apply {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx]
    (pLow pHigh : T_idx → ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    quadObj pLow pHigh Q y z =
      3 * (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
            Q i j * (pHigh i + pLow i) * (pHigh j + pLow j)) +
        2 * (∑ i : T_idx,
            Q i i * ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2)) +
        3 * (y ⬝ᵥ (pHigh + pLow)) + 6 * z := by rfl

/-- At $\mathbf{Q} = 0$, the quadratic surrogate objective equals three times the linear
surrogate objective: $g(0, \mathbf{y}, z) = 3 f(\mathbf{y}, z)$. -/
theorem quadObj_zero_eq_three_mul_linearObj {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx]
    (pLow pHigh : T_idx → ℝ) (y : T_idx → ℝ) (z : ℝ) :
    quadObj pLow pHigh (0 : Matrix T_idx T_idx ℝ) y z = 3 * linearObj pLow pHigh y z := by
  simp [quadObj, linearObj_apply]
  ring

private lemma quadForm_eq_diag_add_two_upper {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx]
    {Q : Matrix T_idx T_idx ℝ} (hQ : Q.IsSymm) (p : T_idx → ℝ) :
    p ⬝ᵥ (Q *ᵥ p) =
      (∑ i : T_idx, Q i i * (p i) ^ 2) +
        2 * (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j)) := by
  have hdot : p ⬝ᵥ (Q *ᵥ p) = ∑ i : T_idx, ∑ j : T_idx, Q i j * (p i * p j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit :
      (∑ i : T_idx, ∑ j : T_idx, Q i j * (p i * p j)) =
        (∑ i : T_idx, Q i i * (p i) ^ 2) +
          (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j)) +
          (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), Q i j * (p i * p j)) := by
    have hrow : ∀ i : T_idx,
        (∑ j : T_idx, Q i j * (p i * p j)) =
          Q i i * (p i) ^ 2 +
            (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j)) +
            (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), Q i j * (p i * p j)) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have herase :
          (Finset.univ.erase i) =
            Finset.univ.filter (fun j ↦ i < j) ∪ Finset.univ.filter (fun j ↦ j < i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_gt_or_lt
      have hdisj :
          Disjoint (Finset.univ.filter (fun j : T_idx ↦ i < j))
            (Finset.univ.filter (fun j : T_idx ↦ j < i)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact lt_asymm h1 h2
      rw [herase, Finset.sum_union hdisj]
      ring
    simp_rw [hrow, Finset.sum_add_distrib]
  have hlower :
      (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), Q i j * (p i * p j)) =
        (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x : Σ i : T_idx, T_idx ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      cases x; cases y; cases hxy; rfl
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_sigma] at hy
      simp only [Finset.mem_univ, Finset.mem_filter, true_and] at hy
      refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
      exact hy
    · intro x _
      have hsym : Q x.1 x.2 = Q x.2 x.1 := hQ.apply x.2 x.1
      rw [hsym, mul_comm (p x.1) (p x.2)]
  rw [hdot, hsplit, hlower]
  ring

/-- First equality of the box-volume evaluation for the quadratic cost curve (Equation (26) of
`arXiv:2207.12685v1`): for symmetric $\mathbf{Q}$, the $T$-fold iterated box integral decomposes
into diagonal cubic differences, upper-triangular quadratic differences, linear quadratic
differences, and constant box volume. -/
theorem iteratedBoxIntegral_quadCostCurve_eq_sum {T : ℕ} (pLow pHigh : Fin T → ℝ)
    {Q : Matrix (Fin T) (Fin T) ℝ} (hQ : Q.IsSymm) (y : Fin T → ℝ) (z : ℝ) :
    iteratedBoxIntegral pLow pHigh (quadCostCurve Q y z) =
      (1 / 3 : ℝ) *
        (∑ i : Fin T,
          Q i i * ((pHigh i) ^ 3 - (pLow i) ^ 3) *
            ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) +
      (1 / 2 : ℝ) *
        (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          Q i j * ((pHigh i) ^ 2 - (pLow i) ^ 2) * ((pHigh j) ^ 2 - (pLow j) ^ 2) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (pHigh k - pLow k)) +
      z * ∏ k : Fin T, (pHigh k - pLow k) +
      (1 / 2 : ℝ) *
        (∑ i : Fin T,
          y i * ((pHigh i) ^ 2 - (pLow i) ^ 2) *
            ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) := by
  let fDiag : (Fin T → ℝ) → ℝ := fun p ↦ ∑ i : Fin T, Q i i * (p i) ^ 2
  let fOff : (Fin T → ℝ) → ℝ :=
    fun p ↦ 2 * (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j))
  have hfun :
      quadCostCurve Q y z = fun p : Fin T → ℝ ↦ (fDiag p + fOff p) + linearCostCurve y z p := by
    ext p
    rw [quadCostCurve_apply, linearCostCurve_apply, quadForm_eq_diag_add_two_upper hQ p]
    dsimp [fDiag, fOff]
    ring
  have hcont_diag : Continuous fDiag := by dsimp [fDiag]; fun_prop
  have hcont_off : Continuous fOff := by dsimp [fOff]; fun_prop
  have hcont_lin : Continuous (linearCostCurve y z) := by
    rw [show linearCostCurve y z = fun p ↦ p ⬝ᵥ y + z from funext (linearCostCurve_apply y z)]
    unfold dotProduct; fun_prop
  calc
    iteratedBoxIntegral pLow pHigh (quadCostCurve Q y z)
      = iteratedBoxIntegral pLow pHigh (fun p ↦ (fDiag p + fOff p) + linearCostCurve y z p) := by
          rw [hfun]
    _ = iteratedBoxIntegral pLow pHigh (fun p ↦ fDiag p + fOff p) +
          iteratedBoxIntegral pLow pHigh (linearCostCurve y z) :=
        iteratedBoxIntegral_add pLow pHigh (hcont_diag.add hcont_off) hcont_lin
    _ = (iteratedBoxIntegral pLow pHigh fDiag + iteratedBoxIntegral pLow pHigh fOff) +
          iteratedBoxIntegral pLow pHigh (linearCostCurve y z) := by
        rw [iteratedBoxIntegral_add pLow pHigh hcont_diag hcont_off]
    _ = _ := by
        have hdiag :
            iteratedBoxIntegral pLow pHigh fDiag =
              (1 / 3 : ℝ) *
                (∑ i : Fin T,
                  Q i i * ((pHigh i) ^ 3 - (pLow i) ^ 3) *
                    ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) := by
          dsimp [fDiag]
          rw [iteratedBoxIntegral_finset_sum pLow pHigh Finset.univ (fun i p ↦ Q i i * (p i) ^ 2)
            (fun i _ ↦ by fun_prop), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedBoxIntegral_const_mul, iteratedBoxIntegral_coord_sq]; ring
        have hoff :
            iteratedBoxIntegral pLow pHigh fOff =
              (1 / 2 : ℝ) *
                (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
                  Q i j * ((pHigh i) ^ 2 - (pLow i) ^ 2) * ((pHigh j) ^ 2 - (pLow j) ^ 2) *
                    ∏ k ∈ (Finset.univ.erase i).erase j, (pHigh k - pLow k)) := by
          dsimp [fOff]
          rw [iteratedBoxIntegral_const_mul,
            iteratedBoxIntegral_finset_sum pLow pHigh Finset.univ
              (fun i p ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), Q i j * (p i * p j))
              (fun i _ ↦ by fun_prop),
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedBoxIntegral_finset_sum pLow pHigh _
            (fun j p ↦ Q i j * (p i * p j)) (fun j _ ↦ by fun_prop),
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          rw [iteratedBoxIntegral_const_mul, iteratedBoxIntegral_coord_mul_of_ne pLow pHigh hij]
          ring
        rw [hdiag, hoff, iteratedBoxIntegral_linearCostCurve_eq_sum]
        ring

/-- Second equality of the box-volume evaluation for the quadratic cost curve (Equations (26)–(27)
of `arXiv:2207.12685v1`): for symmetric $\mathbf{Q}$,
$$\int_{\underline{\mathbf{p}}^0}^{\bar{\mathbf{p}}^0}
  ((\mathbf{p}^0)^\top \mathbf{Q} \mathbf{p}^0 + \mathbf{y}^\top \mathbf{p}^0 + z)\,
  \mathrm{d}\mathbf{p}^0 =
  \frac{1}{6} \left(\prod_{k \in \mathcal{T}} (\bar{p}^0_k - \underline{p}^0_k)\right)
  g(\mathbf{Q}, \mathbf{y}, z).$$ -/
theorem iteratedBoxIntegral_quadCostCurve_eq {T : ℕ} (pLow pHigh : Fin T → ℝ)
    {Q : Matrix (Fin T) (Fin T) ℝ} (hQ : Q.IsSymm) (y : Fin T → ℝ) (z : ℝ) :
    iteratedBoxIntegral pLow pHigh (quadCostCurve Q y z) =
      (1 / 6 : ℝ) * boxVolume pLow pHigh * quadObj pLow pHigh Q y z := by
  rw [iteratedBoxIntegral_quadCostCurve_eq_sum pLow pHigh hQ y z, boxVolume_def, quadObj_def]
  have hdiag :
      (∑ i : Fin T,
        Q i i * ((pHigh i) ^ 3 - (pLow i) ^ 3) *
          ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) =
      (∏ k : Fin T, (pHigh k - pLow k)) *
        (∑ i : Fin T, Q i i * ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i)]
    ring
  have hoff :
      (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Q i j * ((pHigh i) ^ 2 - (pLow i) ^ 2) * ((pHigh j) ^ 2 - (pLow j) ^ 2) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (pHigh k - pLow k)) =
      (∏ k : Fin T, (pHigh k - pLow k)) *
        (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          Q i j * (pHigh i + pLow i) * (pHigh j + pLow j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ pHigh k - pLow k) hj_mem]
    ring
  have hlin :
      (∑ i : Fin T,
        y i * ((pHigh i) ^ 2 - (pLow i) ^ 2) *
          ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) =
      (∏ k : Fin T, (pHigh k - pLow k)) * (y ⬝ᵥ (pHigh + pLow)) := by
    simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i)]
    ring
  rw [hdiag, hoff, hlin]
  ring

/-- When $\underline{p}^0_k < \bar{p}^0_k$ for all $k$ and $\mathbf{Q}_1, \mathbf{Q}_2$ are
symmetric, comparing the box-volume integrals of two quadratic cost curves is equivalent to
comparing their surrogate objectives `quadObj`. -/
theorem iteratedBoxIntegral_quadCostCurve_le_iff {T : ℕ} {pLow pHigh : Fin T → ℝ}
    (hbox : ∀ k, pLow k < pHigh k) {Q₁ Q₂ : Matrix (Fin T) (Fin T) ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm)
    (y₁ : Fin T → ℝ) (z₁ : ℝ) (y₂ : Fin T → ℝ) (z₂ : ℝ) :
    iteratedBoxIntegral pLow pHigh (quadCostCurve Q₁ y₁ z₁) ≤
        iteratedBoxIntegral pLow pHigh (quadCostCurve Q₂ y₂ z₂) ↔
      quadObj pLow pHigh Q₁ y₁ z₁ ≤ quadObj pLow pHigh Q₂ y₂ z₂ := by
  rw [iteratedBoxIntegral_quadCostCurve_eq pLow pHigh hQ₁,
    iteratedBoxIntegral_quadCostCurve_eq pLow pHigh hQ₂]
  exact mul_le_mul_iff_right₀ (mul_pos (by norm_num) (boxVolume_pos hbox))

/-! ### 2. Robust quadratic feasibility and extreme-point reformulation (Equations (28)–(31)) -/

/-- Robust feasibility of concave quadratic cost curve parameters `(Q, y, z)` over the orthogonal
disaggregation uncertainty set $\mathcal{D}^+$: $-\mathbf{Q} \succeq 0$ and
$(\mathbf{p}^0)^\top \mathbf{Q} \mathbf{p}^0 + \mathbf{y}^\top \mathbf{p}^0 + z \ge
c_b (\mathbf{p}^g)^\top \mathbf{1} - c_s (\mathbf{p}^\ell)^\top \mathbf{1}$ for all
$(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{D}^+$. -/
def IsRobustQuadFeasibleOrthog {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  (-Q).PosSemidef ∧
    ∀ w ∈ orthogDisaggSet D b W u, customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1

lemma isRobustQuadFeasibleOrthog_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z =
      ((-Q).PosSemidef ∧
        ∀ w ∈ orthogDisaggSet D b W u,
          customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1) := by rfl

@[simp, grind =]
lemma isRobustQuadFeasibleOrthog_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {Q : Matrix T_idx T_idx ℝ} {y : T_idx → ℝ} {z : ℝ} :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z ↔
      (-Q).PosSemidef ∧
        ∀ w ∈ orthogDisaggSet D b W u,
          customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1 := by rfl

/-- Robust feasibility of concave quadratic cost curve parameters `(Q, y, z)` over the polyhedral
disaggregation uncertainty set $\mathcal{D}$ (Equation (28) of `arXiv:2207.12685v1`). -/
def IsRobustQuadFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  (-Q).PosSemidef ∧
    ∀ w ∈ polyDisaggSet D b W u, customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1

lemma isRobustQuadFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasible D b W u cb cs Q y z =
      ((-Q).PosSemidef ∧
        ∀ w ∈ polyDisaggSet D b W u,
          customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1) := by rfl

@[simp, grind =]
lemma isRobustQuadFeasible_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {Q : Matrix T_idx T_idx ℝ} {y : T_idx → ℝ} {z : ℝ} :
    IsRobustQuadFeasible D b W u cb cs Q y z ↔
      (-Q).PosSemidef ∧
        ∀ w ∈ polyDisaggSet D b W u,
          customerPayment cb cs w.2.1 w.2.2 ≤ quadCostCurve Q y z w.1 := by rfl

/-- Because $\mathcal{D}^+ \subseteq \mathcal{D}$, any quadratic cost curve feasible over
$\mathcal{D}$ is also feasible over $\mathcal{D}^+$. -/
theorem IsRobustQuadFeasible.to_orthog {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {Q : Matrix T_idx T_idx ℝ} {y : T_idx → ℝ} {z : ℝ}
    (h : IsRobustQuadFeasible D b W u cb cs Q y z) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z :=
  ⟨h.1, fun w hw ↦ h.2 w (orthogDisaggSet_subset_polyDisaggSet D b W u hw)⟩

/-- Any robustly feasible linear cost curve `(y, z)` embeds into `IsRobustQuadFeasible` with
$\mathbf{Q} = 0$. -/
theorem IsRobustLinearFeasible.to_quad_zero {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ}
    (h : IsRobustLinearFeasible D b W u cb cs y z) :
    IsRobustQuadFeasible D b W u cb cs (0 : Matrix T_idx T_idx ℝ) y z := by
  rw [isRobustLinearFeasible_iff] at h
  refine ⟨by simpa using Matrix.PosSemidef.zero, fun w hw ↦ ?_⟩
  simpa [quadCostCurve_zero] using h w hw

/-- Any robustly feasible orthogonal linear cost curve `(y, z)` embeds into
`IsRobustQuadFeasibleOrthog` with $\mathbf{Q} = 0$. -/
theorem IsRobustLinearFeasibleOrthog.to_quad_zero {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ}
    (h : IsRobustLinearFeasibleOrthog D b W u cb cs y z) :
    IsRobustQuadFeasibleOrthog D b W u cb cs (0 : Matrix T_idx T_idx ℝ) y z := by
  rw [isRobustLinearFeasibleOrthog_iff] at h
  refine ⟨by simpa using Matrix.PosSemidef.zero, fun w hw ↦ ?_⟩
  simpa [quadCostCurve_zero] using h w hw

/-- When $c_b \le c_s$, dropping the orthogonality constraint $\mathbf{p}^g \perp \mathbf{p}^\ell$
is exact in the quadratic cost curve problem as well: `IsRobustQuadFeasibleOrthog` is equivalent
to `IsRobustQuadFeasible`. -/
theorem isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible_of_le
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb ≤ cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z ↔
      IsRobustQuadFeasible D b W u cb cs Q y z := by
  refine ⟨fun ⟨hQ, horth⟩ ↦ ⟨hQ, fun ⟨p0, pG, pL⟩ hw ↦ ?_⟩, IsRobustQuadFeasible.to_orthog⟩
  have hw' := mem_polyDisaggSet_iff.mp hw
  exact le_trans (customerPayment_le_orthogReduce hcbcs hw'.2.2.1 hw'.2.2.2)
    (horth (p0, orthogReduceG pG pL, orthogReduceL pG pL) (mem_orthogDisaggSet_orthogReduce hw))

/-- Under the standing price ordering $c_b < c_s$, robust quadratic feasibility over
$\mathcal{D}^+$ is equivalent to robust quadratic feasibility over $\mathcal{D}$. -/
theorem isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb < cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z ↔
      IsRobustQuadFeasible D b W u cb cs Q y z :=
  isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible_of_le hcbcs.le Q y z

/-- `innerQuadSlack` is the difference between `quadCostCurve` and `customerPayment`. -/
lemma innerQuadSlack_eq_sub {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerQuadSlack cb cs Q y z w =
      quadCostCurve Q y z w.1 - customerPayment cb cs w.2.1 w.2.2 := by
  simp only [innerQuadSlack_apply, quadCostCurve_apply, customerPayment_def]; ring

/-- Two-stage reformulation equivalence (Equation (29) of `arXiv:2207.12685v1`): `(Q, y, z)` is
robustly quadratically feasible over $\mathcal{D}$ if and only if $-\mathbf{Q} \succeq 0$ and
`innerQuadSlack cb cs Q y z w ≥ 0` for all `w ∈ polyDisaggSet D b W u`. -/
theorem isRobustQuadFeasible_iff_forall_innerQuadSlack_nonneg
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasible D b W u cb cs Q y z ↔
      (-Q).PosSemidef ∧ ∀ w ∈ polyDisaggSet D b W u, 0 ≤ innerQuadSlack cb cs Q y z w := by
  rw [IsRobustQuadFeasible]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [innerQuadSlack_eq_sub, sub_nonneg]

/-- Finite extreme-point reformulation feasibility (Equation (31) of `arXiv:2207.12685v1`):
$-\mathbf{Q} \succeq 0$ and `innerQuadSlack cb cs Q y z w ≥ 0` for every extreme point
$w \in \mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$. -/
def IsExtremePointQuadFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  (-Q).PosSemidef ∧
    ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u), 0 ≤ innerQuadSlack cb cs Q y z w

lemma isExtremePointQuadFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsExtremePointQuadFeasible D b W u cb cs Q y z =
      ((-Q).PosSemidef ∧
        ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
          0 ≤ innerQuadSlack cb cs Q y z w) := by rfl

@[simp, grind =]
lemma isExtremePointQuadFeasible_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {Q : Matrix T_idx T_idx ℝ} {y : T_idx → ℝ} {z : ℝ} :
    IsExtremePointQuadFeasible D b W u cb cs Q y z ↔
      (-Q).PosSemidef ∧
        ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
          0 ≤ innerQuadSlack cb cs Q y z w := by rfl

/-- **Finite extreme-point reformulation theorem** (Equations (28)–(31) of `arXiv:2207.12685v1`):
when $c_b \le c_s$ and the net DER polyhedron has trivial recession cone ($\mathbf{W}\mathbf{r} \le
\mathbf{0} \implies \mathbf{r} = \mathbf{0}$), semi-infinite robust quadratic feasibility over
$\mathcal{D}$ is equivalent to the finite system `IsExtremePointQuadFeasible` over
$\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$. -/
theorem isRobustQuadFeasible_iff_isExtremePointQuadFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasible D b W u cb cs Q y z ↔
      IsExtremePointQuadFeasible D b W u cb cs Q y z := by
  rw [isRobustQuadFeasible_iff_forall_innerQuadSlack_nonneg, IsExtremePointQuadFeasible]
  exact ⟨fun ⟨hQ, hall⟩ ↦
    ⟨hQ, (forall_mem_polyDisaggSet_innerQuadSlack_iff_extremePoints hW_bdd hcbcs hQ y z).mp hall⟩,
    fun ⟨hQ, hext⟩ ↦
    ⟨hQ, (forall_mem_polyDisaggSet_innerQuadSlack_iff_extremePoints hW_bdd hcbcs hQ y z).mpr hext⟩⟩

/-- **Metric-boundedness form of the finite extreme-point reformulation** (Section II-B, line 550,
and Section III-B, lines 694–707): when $c_b \le c_s$ and the DER polyhedron
$\{\mathbf{p} \mid \mathbf{W}\mathbf{p} \le \mathbf{u}\}$ is metrically bounded, semi-infinite
robust quadratic feasibility over $\mathcal{D}$ is equivalent to `IsExtremePointQuadFeasible`. -/
theorem isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {cb cs : ℝ} (hcbcs : cb ≤ cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasible D b W u cb cs Q y z ↔
      IsExtremePointQuadFeasible D b W u cb cs Q y z := by
  by_cases hne : (Matrix.matrixPolyhedron W u).Nonempty
  · exact isRobustQuadFeasible_iff_isExtremePointQuadFeasible
      (fun _ hr ↦ eq_zero_of_mulVec_le_zero_of_isBounded hne hbdd hr) hcbcs Q y z
  · have hemp : polyDisaggSet D b W u = ∅ := by
      refine Set.not_nonempty_iff_eq_empty.mp fun hD ↦ hne ?_
      obtain ⟨p, hp⟩ := (polyDisaggSet_nonempty_iff_exists_mulVec_le D b W u).mp hD
      exact ⟨p, hp⟩
    simp [IsRobustQuadFeasible, IsExtremePointQuadFeasible, hemp]

/-- Combined equivalence between original robust quadratic feasibility over $\mathcal{D}^+$ and the
finite extreme-point reformulation over $\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$ under
metric boundedness of the DER polyhedron and $c_b < c_s$. -/
theorem isRobustQuadFeasibleOrthog_iff_isExtremePointQuadFeasible_of_isBounded
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {cb cs : ℝ} (hcbcs : cb < cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z ↔
      IsExtremePointQuadFeasible D b W u cb cs Q y z := by
  rw [isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible hcbcs,
    isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded hbdd hcbcs.le]

/-- Combined equivalence between original robust quadratic feasibility over $\mathcal{D}^+$ and the
finite extreme-point reformulation under $\mathbf{W}\mathbf{r} \le \mathbf{0} \implies \mathbf{r} =
\mathbf{0}$. -/
theorem isRobustQuadFeasibleOrthog_iff_isExtremePointQuadFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb < cs)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustQuadFeasibleOrthog D b W u cb cs Q y z ↔
      IsExtremePointQuadFeasible D b W u cb cs Q y z := by
  rw [isRobustQuadFeasibleOrthog_iff_isRobustQuadFeasible hcbcs,
    isRobustQuadFeasible_iff_isExtremePointQuadFeasible hW_bdd hcbcs.le]

end Papers.arxiv_2207_12685
