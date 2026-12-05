module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran, "New
   Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions",
   arXiv:2205.13389, https://arxiv.org/abs/2205.13389. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Analytic and Univalent Subclasses on the Unit Disc

This module formalizes the geometric function theory subclasses and coefficient criteria from the
preliminaries of Chandrasekran and Prabhakaran (`arXiv:2205.13389`, Section 1) on the open unit
disc `Metric.ball (0 : ℂ) 1` in Lean with standard Lean axioms, building directly on the normalized
analytic class `Complex.IsNormalizedAnalytic` ($\mathcal{A}$), the schlicht class
`Complex.IsSchlicht` ($\mathcal{S}$), the starlike and convex classes `Complex.IsStarlikeUnivalent`
($\mathcal{S}^*$), `Complex.IsConvexAnalytic` ($\mathcal{C}$), `Complex.IsStarlikeOfOrder`
($\mathcal{S}^*(\alpha)$), and `Complex.IsConvexOfOrder` ($\mathcal{C}(\alpha)$).

## Main declarations

- `Papers.arxiv_2205_13389.IsDiskStarlike`,
  `Papers.arxiv_2205_13389.isDiskStarlike_iff_punctured`,
  `Papers.arxiv_2205_13389.IsDiskStarlike.isStarlikeOfOrder`,
  `Papers.arxiv_2205_13389.IsDiskStarlike.isSchlicht`,
  `Papers.arxiv_2205_13389.IsDiskStarlike.deriv_ne_zero`,
  `Papers.arxiv_2205_13389.isDiskStarlike_of_tsum_le`,
  `Papers.arxiv_2205_13389.isDiskStarlike_quadratic_iff`: the disk-starlike class
  $\mathcal{S}^*_\lambda$, its punctured-disc equivalence, order-$(1 - \lambda)$ starlikeness and
  univalence for $\lambda \le 1$, nonvanishing derivative, sufficient Taylor series criterion, and
  sharp quadratic characterization.
- `Papers.arxiv_2205_13389.IsDiskConvex`,
  `Papers.arxiv_2205_13389.isDiskConvex_iff_norm_mul_deriv_deriv_div_lt`,
  `Papers.arxiv_2205_13389.IsDiskConvex.isConvexOfOrder`,
  `Papers.arxiv_2205_13389.IsDiskConvex.isSchlicht`,
  `Papers.arxiv_2205_13389.isDiskConvex_of_tsum_le`: the disk-convex class $\mathcal{C}_\lambda$,
  its second-derivative characterization, Alexander duality with $\mathcal{C}(1 - \lambda)$, and
  sufficient Taylor series criterion.
- `Papers.arxiv_2205_13389.IsUniformlyConvex`,
  `Papers.arxiv_2205_13389.IsUniformlyStarlike`,
  `Papers.arxiv_2205_13389.isUniformlyStarlike_iff_punctured`,
  `Papers.arxiv_2205_13389.IsUniformlyConvex.isConvexAnalytic`,
  `Papers.arxiv_2205_13389.IsUniformlyStarlike.isStarlikeUnivalent`,
  `Papers.arxiv_2205_13389.isUniformlyConvex_of_tsum_le`: Goodman's two-variable uniformly convex
  class $\mathcal{UCV}$ and uniformly starlike class $\mathcal{UST}$, specialization at $\zeta = 0$
  to $\mathcal{C}$ and $\mathcal{S}^*$, and the Subramanian–Murugusundaramoorthy coefficient
  criterion for $\mathcal{UCV}$.
- `Papers.arxiv_2205_13389.IsParabolicStarlike`,
  `Papers.arxiv_2205_13389.isUniformlyConvex_iff_isParabolicStarlike`,
  `Papers.arxiv_2205_13389.isParabolicStarlike_of_tsum_le`,
  `Papers.arxiv_2205_13389.norm_le_one_div_three_of_isParabolicStarlike_quadratic`,
  `Papers.arxiv_2205_13389.isParabolicStarlike_quadratic_iff`: Rønning's parabolic starlike class
  $\mathcal{S}_p$, Alexander duality with $\mathcal{UCV}$, sufficient Taylor series criterion, and
  sharp quadratic bound $\|A\| \le 1 / 3$.
- `Papers.arxiv_2205_13389.IsRotatedBoundedTurning`,
  `Papers.arxiv_2205_13389.isRotatedBoundedTurning_quadratic`,
  `Papers.arxiv_2205_13389.IsRotatedBoundedTurning.isSchlicht_of_nonneg`,
  `Papers.arxiv_2205_13389.exists_isRotatedBoundedTurning_not_isSchlicht_of_neg`,
  `Papers.arxiv_2205_13389.IsRotatedBoundedTurning.norm_taylorCoeffZero_le`: the rotated
  bounded-turning class $\mathcal{R}(\beta)$, Noshiro–Warschawski univalence for $\beta \ge 0$,
  non-univalent witnesses for $\beta < 0$, and MacGregor's coefficient bound
  $|a_n| \le 2(1 - \beta)/n$.

## Source correspondence

In `main.tex` (Section 1, lines 121–188):
- Lines 143–146 (`\eqref{inteq2}`): `IsDiskStarlike`, `isDiskStarlike_of_tsum_le`,
  `isDiskStarlike_of_tsum_shift_le`.
- Lines 149–152 (`\eqref{inteq}`): `IsDiskConvex`, `isDiskConvex_of_tsum_le`,
  `isDiskConvex_of_tsum_shift_le`.
- Lines 155–162 (`\eqref{lem4eq1}`): `IsUniformlyConvex`, `IsUniformlyStarlike`,
  `IsUniformlyConvex.isConvexAnalytic`, `IsUniformlyStarlike.isStarlikeUnivalent`,
  `isUniformlyConvex_of_tsum_le`, `isUniformlyConvex_of_tsum_shift_le`.
- Lines 164–174 (`\eqref{lem2eq1}`): `IsParabolicStarlike`, `isParabolicStarlike_of_tsum_le`,
  `isParabolicStarlike_of_tsum_shift_le`, `norm_le_one_div_three_of_isParabolicStarlike_quadratic`.
- Lines 176–184 (`\eqref{inteq3}`): `IsRotatedBoundedTurning`,
  `IsRotatedBoundedTurning.isSchlicht_of_nonneg`,
  `exists_isRotatedBoundedTurning_not_isSchlicht_of_neg`,
  `IsRotatedBoundedTurning.norm_taylorCoeffZero_le`.

## Formalization Notes

None in Section 1; convergent series hypotheses (`Summable`) are included explicitly where infinite
coefficient sums appear.
-/

@[expose] public section

open Filter Metric Set Topology PaperLib

namespace Papers.arxiv_2205_13389

/-! ### Private Taylor series and derivative helpers on the unit disc -/

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma dslope_congr_on_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma logDerivNormalized_congr_on_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.logDerivNormalized f₁ z = Complex.logDerivNormalized f₂ z := by
  have hd := dslope_congr_on_ball heq
  rw [Complex.logDerivNormalized_def, Complex.logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

private lemma taylorCoeffZero_deriv (g : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv g) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero g (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

private lemma hasSum_deriv_taylorCoeffZero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero g (n + 1) * z ^ n)
      (deriv g z) :=
  (Complex.hasSum_taylorCoeffZero_mul_pow (hg.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_deriv]

private lemma taylorCoeffZero_mul_deriv_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (z * deriv f z) := by
    intro z hz
    have hd : HasSum (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 1) * z ^ (m + 1)) (z * deriv f z) :=
      ((hasSum_deriv_taylorCoeffZero hf hz).mul_left z).congr_fun fun m ↦ by
        rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun k : ℕ ↦ a k * z ^ k) 1).mp (by simpa [a] using hd)
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

private lemma hasSum_dslope_sub_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.dslope_zero, sub_self]
    exact (hasSum_zero (α := ℂ)).congr_fun fun _ ↦ by simp
  · have h2 := (hasSum_nat_add_iff' 2).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Complex.taylorCoeffZero_zero, hf.map_zero, zero_mul, Complex.taylorCoeffZero_one,
      hf.deriv_zero, pow_one, one_mul] at h2
    have hmul := h2.mul_right z⁻¹
    have hrhs : (f z - z) * z⁻¹ = dslope f 0 z - 1 := by
      rw [hf.dslope_eq_div hz0, sub_mul, mul_inv_cancel₀ hz0, div_eq_mul_inv]
    rw [hrhs] at hmul
    exact hmul.congr_fun fun n ↦ by
      rw [pow_succ z (n + 1), mul_assoc, mul_assoc, mul_inv_cancel₀ hz0, mul_one]

private lemma hasSum_deriv_sub_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_taylorCoeffZero hf.differentiableOn hz)
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, pow_zero, mul_one,
    Complex.taylorCoeffZero_one, hf.deriv_zero] at h1
  exact h1.congr_fun fun n ↦ by push_cast; ring

private lemma hasSum_deriv_sub_dslope {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - dslope f 0 z) := by
  have hsub := (hasSum_deriv_sub_one hf hz).sub (hasSum_dslope_sub_one hf hz)
  rw [show (deriv f z - 1) - (dslope f 0 z - 1) = deriv f z - dslope f 0 z by ring] at hsub
  exact hsub.congr_fun fun n ↦ by push_cast; ring

private lemma hasSum_deriv_deriv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ n)
      (deriv (deriv f) z) :=
  (hasSum_deriv_taylorCoeffZero (hf.differentiableOn.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_deriv]; ring

private lemma mul_deriv_props {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.logDerivNormalized (fun w ↦ w * deriv f w) z =
          1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hg_norm : Complex.IsNormalizedAnalytic g :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  exact ⟨hg_norm, hdslope, fun z _ ↦ by
    rw [Complex.logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]⟩

/-! ### Normalized quadratic polynomials -/

/-- Every quadratic polynomial `z ↦ z + c * z ^ 2` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_quadratic (c : ℂ) :
    Complex.IsNormalizedAnalytic (fun z : ℂ ↦ z + c * z ^ 2) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w + c * w ^ 2) (1 + 2 * c * z) z := fun z ↦
    ((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul c)).congr_deriv (by ring)
  exact Complex.isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, by simp,
      by simpa using (hd 0).deriv⟩

private lemma deriv_quadratic (c z : ℂ) :
    deriv (fun w : ℂ ↦ w + c * w ^ 2) z = 1 + 2 * c * z :=
  (((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul c)).congr_deriv (by ring)).deriv

private lemma dslope_quadratic (c z : ℂ) :
    dslope (fun w : ℂ ↦ w + c * w ^ 2) 0 z = 1 + c * z := by
  by_cases hz : z = 0
  · subst hz; rw [dslope_same, deriv_quadratic]; ring
  · rw [dslope_of_ne _ hz, slope_def_field]
    have h0 : (0 : ℂ) + c * 0 ^ 2 = 0 := by ring
    rw [h0, sub_zero, sub_zero]
    field_simp [hz]

private lemma taylorCoeffZero_quadratic_eq (c : ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) n =
      if n = 1 then 1 else if n = 2 then c else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then c else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z + c * z ^ 2) := fun z _ ↦ by
    have hfin : HasSum (fun k : ℕ ↦ a k * z ^ k) (∑ k ∈ Finset.range 3, a k * z ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk3 : 3 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
        simp [a, show k ≠ 1 by omega, show k ≠ 2 by omega]
    have hval : (∑ k ∈ Finset.range 3, a k * z ^ k) = z + c * z ^ 2 := by
      simp [Finset.sum_range_succ, a]
    rwa [hval] at hfin
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- The `0`-th Taylor coefficient of `z ↦ z + c * z ^ 2` at `0` vanishes. -/
theorem taylorCoeffZero_quadratic_zero (c : ℂ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) 0 = 0 := by
  rw [taylorCoeffZero_quadratic_eq]; simp

/-- The first Taylor coefficient of `z ↦ z + c * z ^ 2` at `0` equals `1`. -/
theorem taylorCoeffZero_quadratic_one (c : ℂ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) 1 = 1 := by
  rw [taylorCoeffZero_quadratic_eq]; simp

/-- The second Taylor coefficient of `z ↦ z + c * z ^ 2` at `0` equals `c`. -/
@[simp] theorem taylorCoeffZero_quadratic_two (c : ℂ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) 2 = c := by
  rw [taylorCoeffZero_quadratic_eq]; simp

/-- Higher Taylor coefficients (`n ≥ 3`) of `z ↦ z + c * z ^ 2` at `0` vanish. -/
theorem taylorCoeffZero_quadratic_of_three_le (c : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) n = 0 := by
  rw [taylorCoeffZero_quadratic_eq]; simp [show n ≠ 1 by omega, show n ≠ 2 by omega]

/-! ### 1. The disk-starlike class $\mathcal{S}^*_\lambda$ -/

/-- The disk-starlike class $\mathcal{S}^*_\lambda$ on `Metric.ball (0 : ℂ) 1` for `0 < lam`:
normalized analytic functions $f \in \mathcal{A}$ with nonvanishing difference quotient
`dslope f 0` satisfying $|z f'(z) / f(z) - 1| < \lambda$ throughout the open unit disc. -/
def IsDiskStarlike (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < lam ∧ Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.logDerivNormalized f z - 1‖ < lam

/-- Definitional formula for `IsDiskStarlike`. -/
theorem isDiskStarlike_def {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskStarlike lam f ↔ 0 < lam ∧ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.logDerivNormalized f z - 1‖ < lam := Iff.rfl
/-- Definitional characterization of `IsDiskStarlike`. -/
@[simp, grind =] theorem isDiskStarlike_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskStarlike lam f ↔ 0 < lam ∧ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.logDerivNormalized f z - 1‖ < lam := Iff.rfl
/-- Any witness in `IsDiskStarlike lam` forces `0 < lam`. -/
theorem IsDiskStarlike.pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f) : 0 < lam := hf.1
/-- Every function in `IsDiskStarlike lam` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsDiskStarlike.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f) :
    Complex.IsNormalizedAnalytic f := hf.2.1
/-- Every function in `IsDiskStarlike lam` has nonvanishing `dslope f 0` on `Metric.ball 0 1`. -/
theorem IsDiskStarlike.dslope_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.2.1 z hz
/-- Every function in `IsDiskStarlike lam` satisfies `‖logDerivNormalized f z - 1‖ < lam` on
`Metric.ball 0 1`. -/
theorem IsDiskStarlike.norm_logDerivNormalized_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiskStarlike lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.logDerivNormalized f z - 1‖ < lam := hf.2.2.2 z hz
/-- Monotonicity of `IsDiskStarlike` in the radius parameter `lam`. -/
theorem IsDiskStarlike.mono {lam₁ lam₂ : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam₁ f)
    (hle : lam₁ ≤ lam₂) : IsDiskStarlike lam₂ f :=
  ⟨hf.pos.trans_le hle, hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz,
    fun _ hz ↦ (hf.norm_logDerivNormalized_sub_one_lt hz).trans_le hle⟩
/-- Membership in `IsDiskStarlike lam` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskStarlike.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsDiskStarlike lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsDiskStarlike lam f₂ :=
  ⟨hf.pos, hf.isNormalizedAnalytic.congr heq,
    fun _ hz ↦ dslope_congr_on_ball heq hz ▸ hf.dslope_ne_zero hz,
    fun _ hz ↦ logDerivNormalized_congr_on_ball heq hz ▸
      hf.norm_logDerivNormalized_sub_one_lt hz⟩

/-- Punctured-disc characterization of `IsDiskStarlike`: away from the removable singularity at
`z = 0`, `f z ≠ 0` and `‖z * deriv f z / f z - 1‖ < lam`. -/
theorem isDiskStarlike_iff_punctured {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskStarlike lam f ↔ 0 < lam ∧ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ ‖z * deriv f z / f z - 1‖ < lam := by
  refine ⟨fun hf ↦ ⟨hf.pos, hf.isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩,
    fun ⟨hlam, hfA, hpunc⟩ ↦ ⟨hlam, hfA, ?_, ?_⟩⟩
  · have hfz : f z ≠ 0 := by
      rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)
    refine ⟨hfz, ?_⟩
    rw [← Complex.logDerivNormalized_eq_mul_deriv_div
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      hf.isNormalizedAnalytic.map_zero hz0 hfz]
    exact hf.norm_logDerivNormalized_sub_one_lt hz
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]; exact div_ne_zero (hpunc z hz hz0).1 hz0
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simpa [Complex.logDerivNormalized_zero] using hlam
    · obtain ⟨hfz, hlt⟩ := hpunc z hz hz0
      rwa [Complex.logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz]

/-- Every function in `IsDiskStarlike lam` is starlike of order `1 - lam`. -/
theorem IsDiskStarlike.isStarlikeOfOrder {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f) :
    Complex.IsStarlikeOfOrder (1 - lam) f := by
  refine Complex.isStarlikeOfOrder_iff.mpr
    ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic,
      fun _ hz ↦ hf.dslope_ne_zero hz, fun z hz ↦ ?_⟩
  have hlt := hf.norm_logDerivNormalized_sub_one_lt hz
  have hre := Complex.re_le_norm (1 - Complex.logDerivNormalized f z)
  rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at hre
  linarith

/-- For `lam ≤ 1`, every function in `IsDiskStarlike lam` belongs to `Complex.IsStarlikeUnivalent`
($\mathcal{S}^*_\lambda \subseteq \mathcal{S}^*$). -/
theorem IsDiskStarlike.isStarlikeUnivalent {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f)
    (hlam : lam ≤ 1) : Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent (sub_nonneg.mpr hlam)
    hf.isStarlikeOfOrder

/-- For `lam ≤ 1`, every function in `IsDiskStarlike lam` is univalent (`Complex.IsSchlicht`). -/
theorem IsDiskStarlike.isSchlicht {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f)
    (hlam : lam ≤ 1) : Complex.IsSchlicht f :=
  (hf.isStarlikeUnivalent hlam).isSchlicht

/-- For `lam ≤ 1`, every function in `IsDiskStarlike lam` has nonvanishing derivative throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskStarlike.deriv_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskStarlike lam f)
    (hlam : lam ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := by
  intro hd0
  have hld := hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope hz
    (hf.dslope_ne_zero hz)
  rw [hd0, zero_div] at hld
  have hlt := hf.norm_logDerivNormalized_sub_one_lt hz
  rw [hld, zero_sub, norm_neg, norm_one] at hlt
  linarith

/-- Positive witness: for every `0 < lam`, the identity map belongs to `IsDiskStarlike lam`. -/
theorem isDiskStarlike_id {lam : ℝ} (hlam : 0 < lam) : IsDiskStarlike lam id := by
  have hd_eq : ∀ z : ℂ, dslope (id : ℂ → ℂ) 0 z = 1 := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [Complex.isNormalizedAnalytic_id.dslope_eq_div hz0, id_eq, div_self hz0]
  refine ⟨hlam, Complex.isNormalizedAnalytic_id, fun z _ ↦ (hd_eq z).symm ▸ one_ne_zero,
    fun z hz ↦ ?_⟩
  rw [Complex.isNormalizedAnalytic_id.logDerivNormalized_eq_deriv_div_dslope hz
    ((hd_eq z).symm ▸ one_ne_zero), deriv_id, hd_eq z, div_one, sub_self, norm_zero]
  exact hlam

/-- Positive non-vacuity witness for `IsDiskStarlike lam` when `0 < lam`. -/
theorem exists_isDiskStarlike {lam : ℝ} (hlam : 0 < lam) : ∃ f : ℂ → ℂ, IsDiskStarlike lam f :=
  ⟨id, isDiskStarlike_id hlam⟩

/-- Negative witness: no constant function belongs to `IsDiskStarlike lam`. -/
theorem not_isDiskStarlike_const (lam : ℝ) (c : ℂ) : ¬ IsDiskStarlike lam (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative witness: for `lam ≤ 1`, `z ↦ z + 2 * z ^ 2` does not belong to
`IsDiskStarlike lam`. -/
theorem not_isDiskStarlike_add_two_mul_sq {lam : ℝ} (hlam : lam ≤ 1) :
    ¬ IsDiskStarlike lam (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦ by
  have hz : (-1 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hd0 : deriv (fun z : ℂ ↦ z + 2 * z ^ 2) (-1 / 4 : ℂ) = 0 := by
    rw [deriv_quadratic]; norm_num
  exact hf.deriv_ne_zero hlam hz hd0

/-- Negative non-tautology witness for `IsDiskStarlike lam`. -/
theorem exists_not_isDiskStarlike (lam : ℝ) : ∃ f : ℂ → ℂ, ¬ IsDiskStarlike lam f :=
  ⟨fun _ ↦ 0, not_isDiskStarlike_const lam 0⟩

/-- **Sufficient Taylor coefficient condition for $\mathcal{S}^*_\lambda$.** If `0 < lam`,
`f ∈ Complex.IsNormalizedAnalytic`, and $\sum_{n=2}^\infty (n + \lambda - 1) |a_n| \le \lambda$,
then `IsDiskStarlike lam f`. -/
theorem isDiskStarlike_of_tsum_le {lam : ℝ} {f : ℂ → ℂ} (hlam : 0 < lam)
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiskStarlike lam f := by
  let a : ℕ → ℝ := fun n ↦ ‖Complex.taylorCoeffZero f (n + 2)‖
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ ↦ norm_nonneg _
  have hcoef_pos : ∀ n : ℕ, 0 ≤ (n + 2 : ℝ) + lam - 1 :=
    fun n ↦ by linarith [Nat.cast_nonneg' (α := ℝ) n]
  have hlama_sum : Summable (fun n : ℕ ↦ lam * a n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg hlam.le (ha_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg' (α := ℝ) n]) (ha_nonneg n)) hsum
  have ha_sum : Summable a := (summable_mul_left_iff hlam.ne').mp hlama_sum
  have ha1_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg' (α := ℝ) n]) (ha_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (ha_nonneg n)) hsum
  have hmain : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ ‖Complex.logDerivNormalized f z - 1‖ < lam := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨hf.dslope_zero.symm ▸ one_ne_zero,
        by simpa [Complex.logDerivNormalized_zero] using hlam⟩
    · set r : ℝ := ‖z‖
      have hr0 : 0 < r := norm_pos_iff.mpr hz0
      have hr1 : r < 1 := mem_ball_zero_iff.mp hz
      have hr_pow : ∀ n : ℕ, r ^ (n + 1) ≤ r := fun n ↦ by
        rw [pow_succ']
        exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      have hs1_norm : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            rw [norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_left (hr_pow n) (ha_nonneg n)).trans
              (mul_le_of_le_one_right (ha_nonneg n) hr1.le)) ha_sum
      have hs2_norm : Summable (fun n : ℕ ↦
          ‖((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_add, Nat.cast_one]
            exact (mul_le_mul_of_nonneg_left (hr_pow n)
              (mul_nonneg (by positivity) (ha_nonneg n))).trans
              (mul_le_of_le_one_right (mul_nonneg (by positivity) (ha_nonneg n)) hr1.le)) ha1_sum
      have hS1_le : ‖dslope f 0 z - 1‖ ≤
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ := by
        rw [← (hasSum_dslope_sub_one hf hz).tsum_eq]
        exact norm_tsum_le_tsum_norm hs1_norm
      have hS2_le : ‖deriv f z - dslope f 0 z‖ ≤
          ∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ := by
        rw [← (hasSum_deriv_sub_dslope hf hz).tsum_eq]
        exact norm_tsum_le_tsum_norm hs2_norm
      have hcomb : ‖deriv f z - dslope f 0 z‖ + lam * ‖dslope f 0 z - 1‖ < lam := by
        calc ‖deriv f z - dslope f 0 z‖ + lam * ‖dslope f 0 z - 1‖
            ≤ (∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) +
                lam * ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ :=
              add_le_add hS2_le (mul_le_mul_of_nonneg_left hS1_le hlam.le)
          _ = ∑' n : ℕ, (‖((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ +
                lam * ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) := by
              rw [← tsum_mul_left, ← hs2_norm.tsum_add (hs1_norm.mul_left lam)]
          _ ≤ ∑' n : ℕ, r * (((n + 2 : ℝ) + lam - 1) * a n) := by
              refine Summable.tsum_le_tsum (fun n ↦ ?_)
                (hs2_norm.add (hs1_norm.mul_left lam)) (hsum.mul_left r)
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, norm_pow,
                Nat.cast_add, Nat.cast_one]
              have heq : (((n : ℝ) + 1) * a n * r ^ (n + 1) + lam * (a n * r ^ (n + 1))) =
                  r ^ (n + 1) * (((n + 2 : ℝ) + lam - 1) * a n) := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right (hr_pow n) (mul_nonneg (hcoef_pos n) (ha_nonneg n))
          _ = r * ∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * a n := tsum_mul_left
          _ ≤ r * lam := mul_le_mul_of_nonneg_left hle hr0.le
          _ < 1 * lam := mul_lt_mul_of_pos_right hr1 hlam
          _ = lam := one_mul lam
      have hS1_lt : ‖dslope f 0 z - 1‖ < 1 := by
        refine lt_of_mul_lt_mul_left ?_ hlam.le
        linarith [norm_nonneg (deriv f z - dslope f 0 z)]
      have hd_lb : 1 - ‖dslope f 0 z - 1‖ ≤ ‖dslope f 0 z‖ := by
        have htri := norm_add_le (1 - dslope f 0 z) (dslope f 0 z)
        rw [sub_add_cancel, norm_one, norm_sub_rev] at htri
        linarith
      have hd_pos : 0 < ‖dslope f 0 z‖ := by linarith
      have hd_ne : dslope f 0 z ≠ 0 := norm_pos_iff.mp hd_pos
      refine ⟨hd_ne, ?_⟩
      rw [hf.logDerivNormalized_eq_deriv_div_dslope hz hd_ne, div_sub_one hd_ne, norm_div,
        div_lt_iff₀ hd_pos]
      nlinarith
  exact ⟨hlam, hf, fun z hz ↦ (hmain z hz).1, fun z hz ↦ (hmain z hz).2⟩

/-- Zero-indexed convenience form of `isDiskStarlike_of_tsum_le` with simplified weight
`(n + 1 + lam)`. -/
theorem isDiskStarlike_of_tsum_shift_le {lam : ℝ} {f : ℂ → ℂ} (hlam : 0 < lam)
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiskStarlike lam f := by
  have hfun : (fun n : ℕ ↦ ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero f (n + 2)‖) =
      fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by ext n; ring
  exact isDiskStarlike_of_tsum_le hlam hf (hfun ▸ hsum) (hfun ▸ hle)

/-- Necessary coefficient bound for a quadratic polynomial `z ↦ z + A * z ^ 2` in
`IsDiskStarlike lam`: `(1 + lam) * ‖A‖ ≤ lam`. -/
theorem norm_le_of_isDiskStarlike_quadratic {lam : ℝ} {A : ℂ}
    (hf : IsDiskStarlike lam (fun z : ℂ ↦ z + A * z ^ 2)) : (1 + lam) * ‖A‖ ≤ lam := by
  have hlam := hf.pos
  by_cases hA0 : A = 0
  · subst hA0; simp [hlam.le]
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hA_le_one : ‖A‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hz : -A⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hd0 : dslope (fun z : ℂ ↦ z + A * z ^ 2) 0 (-A⁻¹) = 0 := by
      rw [dslope_quadratic, mul_neg, mul_inv_cancel₀ hA0, add_neg_cancel]
    exact hf.dslope_ne_zero hz hd0
  by_contra hgt; push Not at hgt
  let r : ℝ := (lam + (1 + lam) * ‖A‖) / (2 * (1 + lam) * ‖A‖)
  have hden_pos : 0 < 2 * (1 + lam) * ‖A‖ := by positivity
  have hr_pos : 0 < r := div_pos (by positivity) hden_pos
  have hr_lt_one : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
  let u : ℂ := starRingEnd ℂ A / (‖A‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, div_self hA_pos.ne']
  have hAu : A * u = (‖A‖ : ℂ) := by
    dsimp [u]
    rw [mul_div_assoc', Complex.mul_conj', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hA_pos.ne')]
  let z : ℂ := -(r : ℂ) * u
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      hu_norm, mul_one]
    exact hr_lt_one
  have h1_sub_pos : 0 < 1 - r * ‖A‖ := sub_pos.mpr (by nlinarith)
  have hd_eq : dslope (fun w : ℂ ↦ w + A * w ^ 2) 0 z = ((1 - r * ‖A‖ : ℝ) : ℂ) := by
    rw [dslope_quadratic]; dsimp [z]
    calc 1 + A * (-(r : ℂ) * u) = 1 - (r : ℂ) * (A * u) := by ring
      _ = ((1 - r * ‖A‖ : ℝ) : ℂ) := by rw [hAu]; push_cast; ring
  have hder_eq : deriv (fun w : ℂ ↦ w + A * w ^ 2) z = ((1 - 2 * r * ‖A‖ : ℝ) : ℂ) := by
    rw [deriv_quadratic]; dsimp [z]
    calc 1 + 2 * A * (-(r : ℂ) * u) = 1 - 2 * (r : ℂ) * (A * u) := by ring
      _ = ((1 - 2 * r * ‖A‖ : ℝ) : ℂ) := by rw [hAu]; push_cast; ring
  have hlt := hf.norm_logDerivNormalized_sub_one_lt hz
  rw [hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope hz (hf.dslope_ne_zero hz),
    hder_eq, hd_eq, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hlt
  have hquot : (1 - 2 * r * ‖A‖) / (1 - r * ‖A‖) - 1 = -(r * ‖A‖ / (1 - r * ‖A‖)) := by
    rw [div_sub_one h1_sub_pos.ne', ← neg_div]; congr 1; ring
  rw [hquot, abs_neg, abs_of_pos (div_pos (mul_pos hr_pos hA_pos) h1_sub_pos),
    div_lt_iff₀ h1_sub_pos] at hlt
  have hr_prod : (1 + lam) * (r * ‖A‖) = (lam + (1 + lam) * ‖A‖) / 2 := by
    dsimp [r]
    field_simp [hA_pos.ne', show (1 + lam) ≠ 0 by linarith]
  nlinarith

/-- Sharp characterization of `IsDiskStarlike lam` on quadratic polynomials `z ↦ z + A * z ^ 2`
for `0 < lam`. -/
theorem isDiskStarlike_quadratic_iff {lam : ℝ} (hlam : 0 < lam) {A : ℂ} :
    IsDiskStarlike lam (fun z : ℂ ↦ z + A * z ^ 2) ↔ (1 + lam) * ‖A‖ ≤ lam := by
  refine ⟨norm_le_of_isDiskStarlike_quadratic, fun hle ↦ ?_⟩
  let g : ℕ → ℝ := fun n ↦
    ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero (fun z : ℂ ↦ z + A * z ^ 2) (n + 2)‖
  have hfin : HasSum g (g 0) :=
    (hasSum_ite_eq (0 : ℕ) (g 0)).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [g, taylorCoeffZero_quadratic_of_three_le A (by omega : 3 ≤ n + 2), hn]
  refine isDiskStarlike_of_tsum_le hlam (isNormalizedAnalytic_quadratic A) hfin.summable ?_
  rw [hfin.tsum_eq]
  simp only [g, Nat.cast_zero, zero_add, taylorCoeffZero_quadratic_two]
  linarith

/-! ### 2. The disk-convex class $\mathcal{C}_\lambda$ -/

/-- The disk-convex class $\mathcal{C}_\lambda$ on `Metric.ball (0 : ℂ) 1` for `0 < lam`:
normalized analytic functions $f \in \mathcal{A}$ such that $z \mapsto z f'(z)$ belongs to
$\mathcal{S}^*_\lambda$. -/
def IsDiskConvex (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ IsDiskStarlike lam (fun z ↦ z * deriv f z)

/-- Definitional formula for `IsDiskConvex`. -/
theorem isDiskConvex_def {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskConvex lam f ↔
      Complex.IsNormalizedAnalytic f ∧ IsDiskStarlike lam (fun z ↦ z * deriv f z) := Iff.rfl
/-- Definitional characterization of `IsDiskConvex`. -/
@[simp, grind =] theorem isDiskConvex_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskConvex lam f ↔
      Complex.IsNormalizedAnalytic f ∧ IsDiskStarlike lam (fun z ↦ z * deriv f z) := Iff.rfl
/-- Any witness in `IsDiskConvex lam` forces `0 < lam`. -/
theorem IsDiskConvex.pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f) : 0 < lam := hf.2.pos
/-- Every function in `IsDiskConvex lam` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsDiskConvex.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f) :
    Complex.IsNormalizedAnalytic f := hf.1
/-- For `hf : IsDiskConvex lam f`, `z ↦ z * deriv f z` belongs to `IsDiskStarlike lam`. -/
theorem IsDiskConvex.isDiskStarlike_mul_deriv {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f) :
    IsDiskStarlike lam (fun z ↦ z * deriv f z) := hf.2
/-- Monotonicity of `IsDiskConvex` in the radius parameter `lam`. -/
theorem IsDiskConvex.mono {lam₁ lam₂ : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam₁ f)
    (hle : lam₁ ≤ lam₂) : IsDiskConvex lam₂ f := ⟨hf.1, hf.2.mono hle⟩
/-- Membership in `IsDiskConvex lam` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskConvex.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsDiskConvex lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsDiskConvex lam f₂ := by
  have hd := deriv_eqOn_of_eqOn_ball heq
  exact ⟨hf.1.congr heq, hf.2.congr fun z hz ↦ by dsimp only; rw [hd hz]⟩

/-- Second-derivative characterization of `IsDiskConvex`: `f ∈ IsDiskConvex lam` if and only if
`0 < lam`, `f ∈ Complex.IsNormalizedAnalytic`, `deriv f` is nonvanishing on `Metric.ball 0 1`, and
`‖z * deriv (deriv f) z / deriv f z‖ < lam` on `Metric.ball 0 1`. -/
theorem isDiskConvex_iff_norm_mul_deriv_deriv_div_lt {lam : ℝ} {f : ℂ → ℂ} :
    IsDiskConvex lam f ↔ 0 < lam ∧ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv (deriv f) z / deriv f z‖ < lam := by
  refine ⟨fun ⟨hfA, hg⟩ ↦ ?_, fun ⟨hlam, hfA, hne, hlt⟩ ↦ ?_⟩
  · obtain ⟨_, hdslope, hlog⟩ := mul_deriv_props hfA
    refine ⟨hg.pos, hfA, fun z hz ↦ hdslope z ▸ hg.dslope_ne_zero hz, fun z hz ↦ ?_⟩
    have h := hg.norm_logDerivNormalized_sub_one_lt hz
    rwa [hlog z hz, add_sub_cancel_left] at h
  · obtain ⟨hgA, hdslope, hlog⟩ := mul_deriv_props hfA
    refine ⟨hfA, hlam, hgA, fun z hz ↦ (hdslope z).symm ▸ hne z hz, fun z hz ↦ ?_⟩
    rw [hlog z hz, add_sub_cancel_left]
    exact hlt z hz

/-- Every function in `IsDiskConvex lam` is convex of order `1 - lam`. -/
theorem IsDiskConvex.isConvexOfOrder {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f) :
    Complex.IsConvexOfOrder (1 - lam) f :=
  Complex.isConvexOfOrder_iff_isStarlikeOfOrder.mpr ⟨hf.1, hf.2.isStarlikeOfOrder⟩
/-- For `lam ≤ 1`, every function in `IsDiskConvex lam` belongs to `Complex.IsConvexAnalytic`
($\mathcal{C}_\lambda \subseteq \mathcal{C}$). -/
theorem IsDiskConvex.isConvexAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f)
    (hlam : lam ≤ 1) : Complex.IsConvexAnalytic f := by
  have hc := hf.isConvexOfOrder
  exact Complex.isConvexAnalytic_iff.mpr ⟨hc.isNormalizedAnalytic, fun _ hz ↦ hc.deriv_ne_zero hz,
    fun _ hz ↦ (sub_nonneg.mpr hlam).trans_lt (hc.re_one_add_mul_deriv_div_gt hz)⟩
/-- For `lam ≤ 1`, every function in `IsDiskConvex lam` is univalent (`Complex.IsSchlicht`). -/
theorem IsDiskConvex.isSchlicht {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiskConvex lam f) (hlam : lam ≤ 1) :
    Complex.IsSchlicht f := (hf.isConvexAnalytic hlam).isSchlicht
/-- Positive witness: for every `0 < lam`, the identity map belongs to `IsDiskConvex lam`. -/
theorem isDiskConvex_id {lam : ℝ} (hlam : 0 < lam) : IsDiskConvex lam id :=
  ⟨Complex.isNormalizedAnalytic_id, (isDiskStarlike_id hlam).congr fun _ _ ↦ by simp⟩
/-- Positive non-vacuity witness for `IsDiskConvex lam` when `0 < lam`. -/
theorem exists_isDiskConvex {lam : ℝ} (hlam : 0 < lam) : ∃ f : ℂ → ℂ, IsDiskConvex lam f :=
  ⟨id, isDiskConvex_id hlam⟩
/-- Negative witness: no constant function belongs to `IsDiskConvex lam`. -/
theorem not_isDiskConvex_const (lam : ℝ) (c : ℂ) : ¬ IsDiskConvex lam (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic
/-- Negative witness: for `lam ≤ 1`, `z ↦ z + 2 * z ^ 2` does not belong to `IsDiskConvex lam`. -/
theorem not_isDiskConvex_add_two_mul_sq {lam : ℝ} (hlam : lam ≤ 1) :
    ¬ IsDiskConvex lam (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦
  PaperLib.Complex.not_isCloseToConvexAnalytic_add_two_mul_sq
    (PaperLib.Complex.IsConvexAnalytic.isCloseToConvexAnalytic (hf.isConvexAnalytic hlam))
/-- Negative non-tautology witness for `IsDiskConvex lam`. -/
theorem exists_not_isDiskConvex (lam : ℝ) : ∃ f : ℂ → ℂ, ¬ IsDiskConvex lam f :=
  ⟨fun _ ↦ 0, not_isDiskConvex_const lam 0⟩

/-- **Sufficient Taylor coefficient condition for $\mathcal{C}_\lambda$.** If `0 < lam`,
`f ∈ Complex.IsNormalizedAnalytic`, and $\sum_{n=2}^\infty n (n + \lambda - 1) |a_n| \le \lambda$,
then `IsDiskConvex lam f`. -/
theorem isDiskConvex_of_tsum_le {lam : ℝ} {f : ℂ → ℂ} (hlam : 0 < lam)
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiskConvex lam f := by
  obtain ⟨hgA, _, _⟩ := mul_deriv_props hf
  have hfun : (fun n : ℕ ↦
      ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)‖) =
      fun n : ℕ ↦
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n
    rw [taylorCoeffZero_mul_deriv_succ hf.differentiableOn (n + 1), norm_mul, Complex.norm_natCast]
    push_cast; ring
  exact ⟨hf, isDiskStarlike_of_tsum_le hlam hgA (hfun.symm ▸ hsum) (hfun.symm ▸ hle)⟩

/-- Zero-indexed convenience form of `isDiskConvex_of_tsum_le` with simplified weight
`(n + 2) * (n + 1 + lam)`. -/
theorem isDiskConvex_of_tsum_shift_le {lam : ℝ} {f : ℂ → ℂ} (hlam : 0 < lam)
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      (((n : ℝ) + 2) * ((n : ℝ) + 1 + lam)) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      (((n : ℝ) + 2) * ((n : ℝ) + 1 + lam)) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiskConvex lam f := by
  have hfun : (fun n : ℕ ↦
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖) =
      fun n : ℕ ↦
        (((n : ℝ) + 2) * ((n : ℝ) + 1 + lam)) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n; ring
  exact isDiskConvex_of_tsum_le hlam hf (hfun ▸ hsum) (hfun ▸ hle)

/-! ### 3. Goodman's uniformly convex ($\mathcal{UCV}$), uniformly starlike ($\mathcal{UST}$),
and Rønning's parabolic starlike ($\mathcal{S}_p$) classes -/

/-- Goodman's class $\mathcal{UCV}$ of uniformly convex functions on `Metric.ball (0 : ℂ) 1`:
normalized analytic functions $f \in \mathcal{A}$ with nonvanishing derivative satisfying
$\mathrm{Re}(1 + (z - \zeta) f''(z) / f'(z)) > 0$ for all $z, \zeta \in B(0, 1)$. -/
def IsUniformlyConvex (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re
/-- Definitional formula for `IsUniformlyConvex`. -/
theorem isUniformlyConvex_def {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re := Iff.rfl
/-- Definitional characterization of `IsUniformlyConvex`. -/
@[simp, grind =] theorem isUniformlyConvex_iff {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re := Iff.rfl
/-- Every function in `IsUniformlyConvex` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUniformlyConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    Complex.IsNormalizedAnalytic f := hf.1
/-- Every function in `IsUniformlyConvex` has nonvanishing derivative on `Metric.ball 0 1`. -/
theorem IsUniformlyConvex.deriv_ne_zero {f : ℂ → ℂ} (hf : IsUniformlyConvex f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz
/-- Goodman's two-variable inequality for `IsUniformlyConvex`. -/
theorem IsUniformlyConvex.re_one_add_sub_mul_deriv_div_pos {f : ℂ → ℂ} (hf : IsUniformlyConvex f)
    {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re := hf.2.2 z hz ζ hζ
/-- Membership in `IsUniformlyConvex` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsUniformlyConvex f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUniformlyConvex f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.1.congr heq, fun z hz ↦ hd1 hz ▸ hf.deriv_ne_zero hz,
    fun z hz ζ hζ ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.re_one_add_sub_mul_deriv_div_pos hz hζ⟩
/-- Specializing $\zeta = 0$ shows every uniformly convex function is convex
($\mathcal{UCV} \subseteq \mathcal{C}$). -/
theorem IsUniformlyConvex.isConvexAnalytic {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    Complex.IsConvexAnalytic f :=
  Complex.isConvexAnalytic_iff.mpr ⟨hf.1, hf.2.1, fun z hz ↦ by
    simpa using hf.re_one_add_sub_mul_deriv_div_pos hz (mem_ball_self one_pos)⟩
/-- Every uniformly convex function is univalent (`Complex.IsSchlicht`). -/
theorem IsUniformlyConvex.isSchlicht {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    Complex.IsSchlicht f := hf.isConvexAnalytic.isSchlicht
/-- The identity map belongs to `IsUniformlyConvex`. -/
theorem isUniformlyConvex_id : IsUniformlyConvex id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨Complex.isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    fun _ _ _ _ ↦ by rw [hd, deriv_const]; simp⟩
/-- Positive non-vacuity witness for `IsUniformlyConvex`. -/
theorem exists_isUniformlyConvex : ∃ f : ℂ → ℂ, IsUniformlyConvex f := ⟨id, isUniformlyConvex_id⟩
/-- Negative witness: no constant function belongs to `IsUniformlyConvex`. -/
theorem not_isUniformlyConvex_const (c : ℂ) : ¬ IsUniformlyConvex (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic
/-- Negative witness: `z ↦ z + 2 * z ^ 2` does not belong to `IsUniformlyConvex`. -/
theorem not_isUniformlyConvex_add_two_mul_sq :
    ¬ IsUniformlyConvex (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦
  PaperLib.Complex.not_isCloseToConvexAnalytic_add_two_mul_sq
    (PaperLib.Complex.IsConvexAnalytic.isCloseToConvexAnalytic hf.isConvexAnalytic)
/-- Negative non-tautology witness for `IsUniformlyConvex`. -/
theorem exists_not_isUniformlyConvex : ∃ f : ℂ → ℂ, ¬ IsUniformlyConvex f :=
  ⟨fun _ ↦ 0, not_isUniformlyConvex_const 0⟩

/-- **Subramanian–Murugusundaramoorthy sufficient coefficient condition for $\mathcal{UCV}$.**
If `f ∈ Complex.IsNormalizedAnalytic` satisfies $\sum_{n=2}^\infty n (2n - 1) |a_n| \le 1$, then
`IsUniformlyConvex f`. -/
theorem isUniformlyConvex_of_tsum_le {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    IsUniformlyConvex f := by
  let a : ℕ → ℝ := fun n ↦ ‖Complex.taylorCoeffZero f (n + 2)‖
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ ↦ norm_nonneg _
  have h1_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) * a n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg' (α := ℝ) n]) (ha_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg' (α := ℝ) n]) (ha_nonneg n)) hsum
  have h2_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ) + 1) * a n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (ha_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg' (α := ℝ) n]) (ha_nonneg n)) hsum
  have hmain : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖(z - ζ) * deriv (deriv f) z‖ + ‖deriv f z - 1‖ < 1 := by
    intro z hz ζ hζ
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    let q : ℝ := max ((‖z‖ + ‖ζ‖) / 2) ‖z‖
    have hq_nonneg : 0 ≤ q := (norm_nonneg z).trans (le_max_right _ _)
    have hq_lt_one : q < 1 := max_lt (by linarith) hz1
    have hdiff_le : ‖z - ζ‖ ≤ 2 * q := by
      linarith [norm_sub_le z ζ, le_max_left ((‖z‖ + ‖ζ‖) / 2) ‖z‖]
    have hz_pow_le : ∀ n : ℕ, ‖z‖ ^ n ≤ 1 := fun n ↦ pow_le_one₀ (norm_nonneg z) hz1.le
    have hz_pow_succ_le : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ q := fun n ↦ by
      rw [pow_succ']
      exact (mul_le_of_le_one_right (norm_nonneg z) (hz_pow_le n)).trans (le_max_right _ _)
    have hs1_norm : Summable (fun n : ℕ ↦
        ‖((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_add, Nat.cast_ofNat]
          exact mul_le_of_le_one_right
            (mul_nonneg (by positivity) (ha_nonneg n)) (hz_pow_le (n + 1))) h1_sum
    have hs2_norm : Summable (fun n : ℕ ↦
        ‖((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
            Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          exact mul_le_of_le_one_right
            (mul_nonneg (by positivity) (ha_nonneg n)) (hz_pow_le n)) h2_sum
    have hS1_le : ‖deriv f z - 1‖ ≤ ∑' n : ℕ,
        ‖((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ := by
      rw [← (hasSum_deriv_sub_one hf hz).tsum_eq]
      exact norm_tsum_le_tsum_norm hs1_norm
    have hS2_le : ‖deriv (deriv f) z‖ ≤ ∑' n : ℕ,
        ‖((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ n‖ := by
      rw [← (hasSum_deriv_deriv hf hz).tsum_eq]
      exact norm_tsum_le_tsum_norm hs2_norm
    calc ‖(z - ζ) * deriv (deriv f) z‖ + ‖deriv f z - 1‖
        = ‖z - ζ‖ * ‖deriv (deriv f) z‖ + ‖deriv f z - 1‖ := by rw [norm_mul]
      _ ≤ ‖z - ζ‖ * (∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
              Complex.taylorCoeffZero f (n + 2) * z ^ n‖) +
          ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hS2_le (norm_nonneg _)) hS1_le
      _ = ∑' n : ℕ, (‖z - ζ‖ * ‖((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
              Complex.taylorCoeffZero f (n + 2) * z ^ n‖ +
            ‖((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) := by
          rw [← tsum_mul_left, ← (hs2_norm.mul_left ‖z - ζ‖).tsum_add hs1_norm]
      _ ≤ ∑' n : ℕ, q * (((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * a n) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            ((hs2_norm.mul_left ‖z - ζ‖).add hs1_norm) (hsum.mul_left q)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
            norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_add, Nat.cast_ofNat,
            Nat.cast_add, Nat.cast_one]
          have hterm1 : ‖z - ζ‖ * ((n : ℝ) + 1) * ‖z‖ ^ n ≤ 2 * q * ((n : ℝ) + 1) :=
            (mul_le_mul_of_nonneg_left (hz_pow_le n) (by positivity)).trans
              (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hdiff_le (by positivity))
          have hsum_term : ‖z - ζ‖ * ((n : ℝ) + 1) * ‖z‖ ^ n + ‖z‖ ^ (n + 1) ≤
              q * (2 * (n + 2 : ℝ) - 1) := by linarith [add_le_add hterm1 (hz_pow_succ_le n)]
          have hrew : ‖z - ζ‖ * (((n : ℝ) + 2) * ((n : ℝ) + 1) * a n * ‖z‖ ^ n) +
              ((n : ℝ) + 2) * a n * ‖z‖ ^ (n + 1) =
              (‖z - ζ‖ * ((n : ℝ) + 1) * ‖z‖ ^ n + ‖z‖ ^ (n + 1)) * (((n : ℝ) + 2) * a n) := by
            ring
          have hrhs : q * (((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * a n) =
              (q * (2 * (n + 2 : ℝ) - 1)) * (((n : ℝ) + 2) * a n) := by ring
          rw [hrew, hrhs]
          exact mul_le_mul_of_nonneg_right hsum_term (mul_nonneg (by positivity) (ha_nonneg n))
      _ = q * ∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * a n := tsum_mul_left
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hle hq_nonneg
      _ < 1 := by linarith
  have hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz hd0 ↦ by
    have hlt := hmain z hz z hz
    rw [hd0, zero_sub, norm_neg, norm_one] at hlt
    linarith [norm_nonneg ((z - z) * deriv (deriv f) z)]
  refine ⟨hf, hderiv_ne, fun z hz ζ hζ ↦ ?_⟩
  have hlt := hmain z hz ζ hζ
  have hd_lb : 1 - ‖deriv f z - 1‖ ≤ ‖deriv f z‖ := by
    have htri := norm_add_le (1 - deriv f z) (deriv f z)
    rw [sub_add_cancel, norm_one, norm_sub_rev] at htri
    linarith
  refine Complex.re_pos_of_norm_sub_one_lt_one ?_
  rw [add_sub_cancel_left, norm_div, div_lt_one (norm_pos_iff.mpr (hderiv_ne z hz))]
  linarith

/-- Zero-indexed convenience form of `isUniformlyConvex_of_tsum_le` with simplified weight
`(n + 2) * (2 * n + 3)`. -/
theorem isUniformlyConvex_of_tsum_shift_le {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      (((n : ℝ) + 2) * (2 * (n : ℝ) + 3)) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      (((n : ℝ) + 2) * (2 * (n : ℝ) + 3)) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    IsUniformlyConvex f := by
  have hfun : (fun n : ℕ ↦
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖) =
      fun n : ℕ ↦ (((n : ℝ) + 2) * (2 * (n : ℝ) + 3)) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n; ring
  exact isUniformlyConvex_of_tsum_le hf (hfun ▸ hsum) (hfun ▸ hle)

/-- Goodman's class $\mathcal{UST}$ of uniformly starlike functions on `Metric.ball (0 : ℂ) 1`:
normalized analytic functions $f \in \mathcal{A}$ whose two-point difference quotient `dslope f ζ`
is nonvanishing and satisfies $\mathrm{Re}(f'(z) / \mathrm{dslope}\,f\,\zeta(z)) > 0$ for all
$z, \zeta \in B(0, 1)$. Away from the diagonal $z = \zeta$, this is
$\mathrm{Re}((z - \zeta) f'(z) / (f(z) - f(\zeta))) > 0$. -/
def IsUniformlyStarlike (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, dslope f ζ z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / dslope f ζ z).re

/-- Definitional formula for `IsUniformlyStarlike`. -/
theorem isUniformlyStarlike_def {f : ℂ → ℂ} :
    IsUniformlyStarlike f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, dslope f ζ z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        0 < (deriv f z / dslope f ζ z).re := Iff.rfl

/-- Definitional characterization of `IsUniformlyStarlike`. -/
@[simp, grind =] theorem isUniformlyStarlike_iff {f : ℂ → ℂ} :
    IsUniformlyStarlike f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, dslope f ζ z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        0 < (deriv f z / dslope f ζ z).re := Iff.rfl

/-- Every function in `IsUniformlyStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUniformlyStarlike.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsUniformlyStarlike f) :
    Complex.IsNormalizedAnalytic f := hf.1

/-- Every function in `IsUniformlyStarlike` has nonvanishing derivative on `Metric.ball 0 1`. -/
theorem IsUniformlyStarlike.deriv_ne_zero {f : ℂ → ℂ} (hf : IsUniformlyStarlike f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := by
  simpa [dslope_same] using hf.2.1 z hz z hz

/-- Every function in `IsUniformlyStarlike` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyStarlike.injOn {f : ℂ → ℂ} (hf : IsUniformlyStarlike f) :
    Set.InjOn f (Metric.ball 0 1) := by
  intro z hz ζ hζ heq
  by_contra hne
  have hd := hf.2.1 z hz ζ hζ
  rw [dslope_of_ne _ hne, slope_def_field, heq, sub_self, zero_div] at hd
  exact hd rfl

/-- Every uniformly starlike function is univalent (`Complex.IsSchlicht`). -/
theorem IsUniformlyStarlike.isSchlicht {f : ℂ → ℂ} (hf : IsUniformlyStarlike f) :
    Complex.IsSchlicht f :=
  Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hf.1, hf.injOn⟩

/-- Specializing $\zeta = 0$ shows every uniformly starlike function belongs to
`Complex.IsStarlikeUnivalent` ($\mathcal{UST} \subseteq \mathcal{S}^*$). -/
theorem IsUniformlyStarlike.isStarlikeUnivalent {f : ℂ → ℂ} (hf : IsUniformlyStarlike f) :
    Complex.IsStarlikeUnivalent f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hord : Complex.IsStarlikeOfOrder 0 f :=
    Complex.isStarlikeOfOrder_iff.mpr ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hf.1,
      fun z hz ↦ hf.2.1 z hz 0 h0,
      fun z hz ↦ by
        rw [hf.1.logDerivNormalized_eq_deriv_div_dslope hz (hf.2.1 z hz 0 h0)]
        exact hf.2.2 z hz 0 h0⟩
  exact PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl hord

/-- Membership in `IsUniformlyStarlike` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsUniformlyStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUniformlyStarlike f₂ := by
  have hd := deriv_eqOn_of_eqOn_ball heq
  have hds : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      dslope f₁ ζ z = dslope f₂ ζ z := fun z hz ζ hζ ↦ by
    by_cases hne : z = ζ
    · subst hne; rw [dslope_same, dslope_same, hd hz]
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, heq hz, heq hζ]
  exact ⟨hf.1.congr heq, fun z hz ζ hζ ↦ hds z hz ζ hζ ▸ hf.2.1 z hz ζ hζ,
    fun z hz ζ hζ ↦ by rw [← hd hz, ← hds z hz ζ hζ]; exact hf.2.2 z hz ζ hζ⟩

/-- Off-diagonal punctured equivalence for Goodman's two-variable criterion: `IsUniformlyStarlike f`
holds if and only if `f ∈ Complex.IsNormalizedAnalytic` and for all distinct
`z, ζ ∈ Metric.ball 0 1`, `f z ≠ f ζ` and `0 < ((z - ζ) * deriv f z / (f z - f ζ)).re`. -/
theorem isUniformlyStarlike_iff_punctured {f : ℂ → ℂ} :
    IsUniformlyStarlike f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, z ≠ ζ →
        f z ≠ f ζ ∧ 0 < ((z - ζ) * deriv f z / (f z - f ζ)).re := by
  refine ⟨fun hf ↦ ⟨hf.1, fun z hz ζ hζ hne ↦ ?_⟩, fun ⟨hfA, hpunc⟩ ↦ ?_⟩
  · have hsub_ne : z - ζ ≠ 0 := sub_ne_zero.mpr hne
    have hf_ne : f z ≠ f ζ := fun heq ↦ hne (hf.injOn hz hζ heq)
    refine ⟨hf_ne, ?_⟩
    have hquot : (z - ζ) * deriv f z / (f z - f ζ) = deriv f z / dslope f ζ z := by
      rw [dslope_of_ne _ hne, slope_def_field]
      field_simp [hsub_ne, sub_ne_zero.mpr hf_ne]
    rw [hquot]; exact hf.2.2 z hz ζ hζ
  · have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hstar : Complex.IsStarlikeUnivalent f :=
      Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos.mpr ⟨hfA, fun z hz hz0 ↦ by
        obtain ⟨hne0, hre0⟩ := hpunc z hz 0 h0 hz0
        rw [hfA.map_zero, sub_zero, sub_zero] at hre0
        rw [hfA.map_zero] at hne0
        exact ⟨hne0, hre0⟩⟩
    have hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
      hstar.isStarlikeOfOrder_zero.deriv_ne_zero le_rfl hz
    refine ⟨hfA, fun z hz ζ hζ ↦ ?_, fun z hz ζ hζ ↦ ?_⟩
    · by_cases hne : z = ζ
      · subst hne; rw [dslope_same]; exact hderiv_ne z hz
      · rw [dslope_of_ne _ hne, slope_def_field]
        exact div_ne_zero (sub_ne_zero.mpr (hpunc z hz ζ hζ hne).1) (sub_ne_zero.mpr hne)
    · by_cases hne : z = ζ
      · subst hne; rw [dslope_same, div_self (hderiv_ne z hz), Complex.one_re]; exact zero_lt_one
      · obtain ⟨hf_ne, hre⟩ := hpunc z hz ζ hζ hne
        have hquot : deriv f z / dslope f ζ z = (z - ζ) * deriv f z / (f z - f ζ) := by
          rw [dslope_of_ne _ hne, slope_def_field]
          field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hf_ne]
        rwa [hquot]

/-- The identity map belongs to `IsUniformlyStarlike`. -/
theorem isUniformlyStarlike_id : IsUniformlyStarlike id :=
  isUniformlyStarlike_iff_punctured.mpr ⟨Complex.isNormalizedAnalytic_id,
    fun z _ ζ _ hne ↦ ⟨hne, by rw [deriv_id, mul_one, id_eq, id_eq,
      div_self (sub_ne_zero.mpr hne), Complex.one_re]; exact zero_lt_one⟩⟩

/-- Positive non-vacuity witness for `IsUniformlyStarlike`. -/
theorem exists_isUniformlyStarlike : ∃ f : ℂ → ℂ, IsUniformlyStarlike f :=
  ⟨id, isUniformlyStarlike_id⟩

/-- Negative witness: no constant function belongs to `IsUniformlyStarlike`. -/
theorem not_isUniformlyStarlike_const (c : ℂ) : ¬ IsUniformlyStarlike (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative non-tautology witness for `IsUniformlyStarlike`. -/
theorem exists_not_isUniformlyStarlike : ∃ f : ℂ → ℂ, ¬ IsUniformlyStarlike f :=
  ⟨fun _ ↦ 0, not_isUniformlyStarlike_const 0⟩

/-- Rønning's parabolic starlike class $\mathcal{S}_p$ on `Metric.ball (0 : ℂ) 1`: starlike
univalent functions $F \in \mathcal{S}^*$ admitting a uniformly convex primitive $f \in
\mathcal{UCV}$ such that $F(z) = z f'(z)$ for all $z \in B(0, 1)$. -/
def IsParabolicStarlike (F : ℂ → ℂ) : Prop :=
  Complex.IsStarlikeUnivalent F ∧
    ∃ f : ℂ → ℂ, IsUniformlyConvex f ∧ Set.EqOn F (fun z ↦ z * deriv f z) (Metric.ball 0 1)

/-- Definitional formula for `IsParabolicStarlike`. -/
theorem isParabolicStarlike_def {F : ℂ → ℂ} :
    IsParabolicStarlike F ↔ Complex.IsStarlikeUnivalent F ∧
      ∃ f : ℂ → ℂ, IsUniformlyConvex f ∧
        Set.EqOn F (fun z ↦ z * deriv f z) (Metric.ball 0 1) := Iff.rfl
/-- Definitional characterization of `IsParabolicStarlike`. -/
@[simp, grind =] theorem isParabolicStarlike_iff {F : ℂ → ℂ} :
    IsParabolicStarlike F ↔ Complex.IsStarlikeUnivalent F ∧
      ∃ f : ℂ → ℂ, IsUniformlyConvex f ∧
        Set.EqOn F (fun z ↦ z * deriv f z) (Metric.ball 0 1) := Iff.rfl
/-- Every function in `IsParabolicStarlike` belongs to `Complex.IsStarlikeUnivalent`
($\mathcal{S}_p \subseteq \mathcal{S}^*$). -/
theorem IsParabolicStarlike.isStarlikeUnivalent {F : ℂ → ℂ} (hF : IsParabolicStarlike F) :
    Complex.IsStarlikeUnivalent F := hF.1
/-- Every function in `IsParabolicStarlike` is univalent (`Complex.IsSchlicht`). -/
theorem IsParabolicStarlike.isSchlicht {F : ℂ → ℂ} (hF : IsParabolicStarlike F) :
    Complex.IsSchlicht F := hF.1.isSchlicht
/-- Every function in `IsParabolicStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsParabolicStarlike.isNormalizedAnalytic {F : ℂ → ℂ} (hF : IsParabolicStarlike F) :
    Complex.IsNormalizedAnalytic F := hF.1.isNormalizedAnalytic
/-- Membership in `IsParabolicStarlike` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsParabolicStarlike.congr {F₁ F₂ : ℂ → ℂ} (hF : IsParabolicStarlike F₁)
    (heq : Set.EqOn F₁ F₂ (Metric.ball 0 1)) : IsParabolicStarlike F₂ := by
  obtain ⟨hstar, f, hf, hFf⟩ := hF
  exact ⟨hstar.congr heq, f, hf, heq.symm.trans hFf⟩
/-- For every `f ∈ IsUniformlyConvex`, `z ↦ z * deriv f z` belongs to `IsParabolicStarlike`. -/
theorem IsUniformlyConvex.isParabolicStarlike_mul_deriv {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    IsParabolicStarlike (fun z ↦ z * deriv f z) := by
  have hstar0 : Complex.IsStarlikeOfOrder 0 (fun z ↦ z * deriv f z) :=
    (Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hf.isConvexAnalytic).2
  exact ⟨PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl hstar0,
    f, hf, Set.eqOn_refl _ _⟩
/-- `IsParabolicStarlike F` holds if and only if `F` agrees on `Metric.ball 0 1` with
`z ↦ z * deriv f z` for some `f ∈ IsUniformlyConvex` (starlikeness is automatic by Alexander's
theorem). -/
theorem isParabolicStarlike_iff_exists_isUniformlyConvex {F : ℂ → ℂ} :
    IsParabolicStarlike F ↔
      ∃ f : ℂ → ℂ, IsUniformlyConvex f ∧ Set.EqOn F (fun z ↦ z * deriv f z) (Metric.ball 0 1) :=
  ⟨fun h ↦ h.2, fun ⟨_, hf, heq⟩ ↦ hf.isParabolicStarlike_mul_deriv.congr heq.symm⟩

/-- **Alexander duality between $\mathcal{UCV}$ and $\mathcal{S}_p$.** A function `f` belongs to
`IsUniformlyConvex` if and only if `f ∈ Complex.IsNormalizedAnalytic` and `z ↦ z * deriv f z`
belongs to `IsParabolicStarlike`. -/
theorem isUniformlyConvex_iff_isParabolicStarlike {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔
      Complex.IsNormalizedAnalytic f ∧ IsParabolicStarlike (fun z ↦ z * deriv f z) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, hf.isParabolicStarlike_mul_deriv⟩,
    fun ⟨hfA, _, g, hg, heq⟩ ↦ ?_⟩
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (f - g) z = 0 := fun z hz ↦ by
    have hdf := (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg := (hg.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [(hdf.sub hdg).deriv, sub_eq_zero]
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.deriv_zero, hg.isNormalizedAnalytic.deriv_zero]
    · exact mul_left_cancel₀ hz0 (heq hz)
  have hfg : Set.EqOn g f (Metric.ball 0 1) := fun z hz ↦ by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hdiff := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (hfA.differentiableOn.sub hg.isNormalizedAnalytic.differentiableOn) hderiv_eq hz h0
    simp only [Pi.sub_apply, hfA.map_zero, hg.isNormalizedAnalytic.map_zero, sub_self] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  exact hg.congr hfg

/-- The identity map belongs to `IsParabolicStarlike`. -/
theorem isParabolicStarlike_id : IsParabolicStarlike id :=
  (isUniformlyConvex_id.isParabolicStarlike_mul_deriv).congr fun _ _ ↦ by simp
/-- Positive non-vacuity witness for `IsParabolicStarlike`. -/
theorem exists_isParabolicStarlike : ∃ F : ℂ → ℂ, IsParabolicStarlike F :=
  ⟨id, isParabolicStarlike_id⟩
/-- Negative witness: no constant function belongs to `IsParabolicStarlike`. -/
theorem not_isParabolicStarlike_const (c : ℂ) : ¬ IsParabolicStarlike (fun _ ↦ c) :=
  fun hF ↦ Complex.not_isNormalizedAnalytic_const c hF.isNormalizedAnalytic
/-- Negative witness: `z ↦ z + 2 * z ^ 2` does not belong to `IsParabolicStarlike`. -/
theorem not_isParabolicStarlike_add_two_mul_sq :
    ¬ IsParabolicStarlike (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hF ↦
  PaperLib.Complex.not_isCloseToConvexAnalytic_add_two_mul_sq
    hF.isStarlikeUnivalent.isCloseToConvexAnalytic
/-- Negative non-tautology witness for `IsParabolicStarlike`. -/
theorem exists_not_isParabolicStarlike : ∃ F : ℂ → ℂ, ¬ IsParabolicStarlike F :=
  ⟨fun _ ↦ 0, not_isParabolicStarlike_const 0⟩

/-- **Sufficient Taylor coefficient condition for $\mathcal{S}_p$.** If
`F ∈ Complex.IsNormalizedAnalytic` satisfies $\sum_{n=2}^\infty (2n - 1) |a_n| \le 1$, then
`IsParabolicStarlike F`. -/
theorem isParabolicStarlike_of_tsum_le {F : ℂ → ℂ} (hF : Complex.IsNormalizedAnalytic F)
    (hsum : Summable (fun n : ℕ ↦
      (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero F (n + 2)‖))
    (hle : (∑' n : ℕ,
      (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero F (n + 2)‖) ≤ 1) :
    IsParabolicStarlike F := by
  obtain ⟨G₀, hG₀⟩ := hF.differentiableOn_dslope.isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (dslope F 0 z) z :=
    fun z hz ↦ (hG₀ z hz).sub_const (G₀ 0)
  have hdf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = dslope F 0 z :=
    fun z hz ↦ (hf_d z hz).deriv
  have hfA : Complex.IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt, sub_self _,
        (hdf_eq 0 (mem_ball_self one_pos)).trans hF.dslope_zero⟩
  have heq : Set.EqOn F (fun z ↦ z * deriv f z) (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only; rw [hdf_eq z hz, ← hF.eq_mul_dslope z]
  have hev0 : F =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv f z :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hfun : (fun n : ℕ ↦
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * ‖Complex.taylorCoeffZero f (n + 2)‖) =
      fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero F (n + 2)‖ := by
    ext n
    have htc : Complex.taylorCoeffZero F (n + 2) =
        ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) := by
      rw [Complex.taylorCoeffZero_def F, hev0.iteratedDeriv_eq, ← Complex.taylorCoeffZero_def,
        taylorCoeffZero_mul_deriv_succ hfA.differentiableOn (n + 1)]
    rw [htc, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hfU : IsUniformlyConvex f :=
    isUniformlyConvex_of_tsum_le hfA (hfun.symm ▸ hsum) (hfun.symm ▸ hle)
  exact hfU.isParabolicStarlike_mul_deriv.congr heq.symm

/-- Zero-indexed convenience form of `isParabolicStarlike_of_tsum_le` with simplified weight
`(2 * n + 3)`. -/
theorem isParabolicStarlike_of_tsum_shift_le {F : ℂ → ℂ} (hF : Complex.IsNormalizedAnalytic F)
    (hsum : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 3) * ‖Complex.taylorCoeffZero F (n + 2)‖))
    (hle : (∑' n : ℕ, (2 * (n : ℝ) + 3) * ‖Complex.taylorCoeffZero F (n + 2)‖) ≤ 1) :
    IsParabolicStarlike F := by
  have hfun : (fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero F (n + 2)‖) =
      fun n : ℕ ↦ (2 * (n : ℝ) + 3) * ‖Complex.taylorCoeffZero F (n + 2)‖ := by ext n; ring
  exact isParabolicStarlike_of_tsum_le hF (hfun ▸ hsum) (hfun ▸ hle)

/-- **Necessary coefficient bound for quadratic polynomials in $\mathcal{S}_p$.** If
`z ↦ z + A * z ^ 2` belongs to `IsParabolicStarlike`, then `‖A‖ ≤ 1 / 3`. -/
theorem norm_le_one_div_three_of_isParabolicStarlike_quadratic {A : ℂ}
    (h : IsParabolicStarlike (fun z : ℂ ↦ z + A * z ^ 2)) : ‖A‖ ≤ 1 / 3 := by
  obtain ⟨_, f, hf, heq⟩ := h
  have hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 1 + A * z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [hf.isNormalizedAnalytic.deriv_zero]
    · have hz_eq : z * (1 + A * z) = z * deriv f z := by
        calc z * (1 + A * z) = z + A * z ^ 2 := by ring
          _ = z * deriv f z := heq hz
      exact (mul_left_cancel₀ hz0 hz_eq).symm
  have hddf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv f) z = A := fun z hz ↦ by
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ 1 + A * w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id' z).const_mul A).const_add 1).congr_deriv (by ring) |>.deriv
  by_contra hgt; push Not at hgt
  have hA_pos : 0 < ‖A‖ := by linarith
  have hA0 : A ≠ 0 := norm_pos_iff.mp hA_pos
  have hA_le_one : ‖A‖ ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    have hz0 : -A⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt1
    have hd0 : deriv f (-A⁻¹) = 0 := by
      rw [hdf (-A⁻¹) hz0, mul_neg, mul_inv_cancel₀ hA0, add_neg_cancel]
    exact hf.deriv_ne_zero hz0 hd0
  let r : ℝ := (3 * ‖A‖ + 1) / (6 * ‖A‖)
  have hr_pos : 0 < r := div_pos (by linarith) (by positivity)
  have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let u : ℂ := starRingEnd ℂ A / (‖A‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, div_self hA_pos.ne']
  have hAu : A * u = (‖A‖ : ℂ) := by
    dsimp [u]
    rw [mul_div_assoc', Complex.mul_conj', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hA_pos.ne')]
  let z : ℂ := -(r : ℂ) * u
  let ζ : ℂ := (r : ℂ) * u
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      hu_norm, mul_one]
    exact hr_lt_one
  have hζ : ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      hu_norm, mul_one]
    exact hr_lt_one
  have hrA_eq : r * ‖A‖ = (3 * ‖A‖ + 1) / 6 := by dsimp [r]; field_simp [hA_pos.ne']
  have h1_sub_pos : 0 < 1 - r * ‖A‖ := by linarith
  have hpos := hf.re_one_add_sub_mul_deriv_div_pos hz hζ
  have hval : 1 + (z - ζ) * deriv (deriv f) z / deriv f z =
      (((1 - 3 * (r * ‖A‖)) / (1 - r * ‖A‖) : ℝ) : ℂ) := by
    rw [hdf z hz, hddf z hz]
    have hnum : (z - ζ) * A = ((-2 * (r * ‖A‖) : ℝ) : ℂ) := by
      dsimp [z, ζ]
      calc (-(r : ℂ) * u - (r : ℂ) * u) * A = -2 * (r : ℂ) * (A * u) := by ring
        _ = ((-2 * (r * ‖A‖) : ℝ) : ℂ) := by rw [hAu]; push_cast; ring
    have hden : 1 + A * z = ((1 - r * ‖A‖ : ℝ) : ℂ) := by
      dsimp [z]
      calc 1 + A * (-(r : ℂ) * u) = 1 - (r : ℂ) * (A * u) := by ring
        _ = ((1 - r * ‖A‖ : ℝ) : ℂ) := by rw [hAu]; push_cast; ring
    rw [hnum, hden, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_add]
    congr 1
    field_simp [h1_sub_pos.ne']; ring
  rw [hval, Complex.ofReal_re, div_pos_iff_of_pos_right h1_sub_pos] at hpos
  linarith

/-- Sharp characterization of `IsParabolicStarlike` on quadratic polynomials `z ↦ z + A * z ^ 2`:
`IsParabolicStarlike (fun z ↦ z + A * z ^ 2) ↔ ‖A‖ ≤ 1 / 3`. -/
theorem isParabolicStarlike_quadratic_iff {A : ℂ} :
    IsParabolicStarlike (fun z : ℂ ↦ z + A * z ^ 2) ↔ ‖A‖ ≤ 1 / 3 := by
  refine ⟨norm_le_one_div_three_of_isParabolicStarlike_quadratic, fun hle ↦ ?_⟩
  let g : ℕ → ℝ := fun n ↦
    (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero (fun z : ℂ ↦ z + A * z ^ 2) (n + 2)‖
  have hfin : HasSum g (g 0) :=
    (hasSum_ite_eq (0 : ℕ) (g 0)).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [g, taylorCoeffZero_quadratic_of_three_le A (by omega : 3 ≤ n + 2), hn]
  refine isParabolicStarlike_of_tsum_le (isNormalizedAnalytic_quadratic A) hfin.summable ?_
  rw [hfin.tsum_eq]
  simp only [g, Nat.cast_zero, zero_add, taylorCoeffZero_quadratic_two]
  linarith

/-! ### 4. The rotated bounded-turning class $\mathcal{R}(\beta)$ and MacGregor's bound -/

/-- The rotated bounded-turning class $\mathcal{R}(\beta)$ on `Metric.ball (0 : ℂ) 1` for
$\beta < 1$: normalized analytic functions $f \in \mathcal{A}$ admitting a rotation angle
$\varphi \in \mathbb{R}$ such that $\mathrm{Re}(e^{i\varphi}(f'(z) - \beta)) > 0$ for all
$z \in B(0, 1)$. -/
def IsRotatedBoundedTurning (β : ℝ) (f : ℂ → ℂ) : Prop :=
  β < 1 ∧ Complex.IsNormalizedAnalytic f ∧
    ∃ φ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp ((φ : ℂ) * Complex.I) * (deriv f z - (β : ℂ))).re
/-- Definitional formula for `IsRotatedBoundedTurning`. -/
theorem isRotatedBoundedTurning_def {β : ℝ} {f : ℂ → ℂ} :
    IsRotatedBoundedTurning β f ↔ β < 1 ∧ Complex.IsNormalizedAnalytic f ∧
      ∃ φ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp ((φ : ℂ) * Complex.I) * (deriv f z - (β : ℂ))).re := Iff.rfl
/-- Definitional characterization of `IsRotatedBoundedTurning`. -/
@[simp, grind =] theorem isRotatedBoundedTurning_iff {β : ℝ} {f : ℂ → ℂ} :
    IsRotatedBoundedTurning β f ↔ β < 1 ∧ Complex.IsNormalizedAnalytic f ∧
      ∃ φ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp ((φ : ℂ) * Complex.I) * (deriv f z - (β : ℂ))).re := Iff.rfl
/-- Any witness in `IsRotatedBoundedTurning β` forces `β < 1`. -/
theorem IsRotatedBoundedTurning.lt_one {β : ℝ} {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    β < 1 := hf.1
/-- Every function in `IsRotatedBoundedTurning β` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsRotatedBoundedTurning.isNormalizedAnalytic {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) : Complex.IsNormalizedAnalytic f := hf.2.1
/-- Existence of a rotation angle `φ : ℝ` with positive real part for `IsRotatedBoundedTurning`. -/
theorem IsRotatedBoundedTurning.exists_angle_re_pos {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) :
    ∃ φ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp ((φ : ℂ) * Complex.I) * (deriv f z - (β : ℂ))).re := hf.2.2
/-- Membership in `IsRotatedBoundedTurning β` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsRotatedBoundedTurning.congr {β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsRotatedBoundedTurning β f₂ := by
  obtain ⟨hβ, hfA, φ, hre⟩ := hf
  have hd := deriv_eqOn_of_eqOn_ball heq
  exact ⟨hβ, hfA.congr heq, φ, fun z hz ↦ by rw [← hd hz]; exact hre z hz⟩
/-- Positive witness: for every `β < 1`, the identity map belongs to
`IsRotatedBoundedTurning β`. -/
theorem isRotatedBoundedTurning_id {β : ℝ} (hβ : β < 1) : IsRotatedBoundedTurning β id :=
  ⟨hβ, Complex.isNormalizedAnalytic_id, 0, fun _ _ ↦ by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, deriv_id,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith⟩
/-- Positive non-vacuity witness for `IsRotatedBoundedTurning β` when `β < 1`. -/
theorem exists_isRotatedBoundedTurning {β : ℝ} (hβ : β < 1) :
    ∃ f : ℂ → ℂ, IsRotatedBoundedTurning β f := ⟨id, isRotatedBoundedTurning_id hβ⟩
/-- Negative witness: no constant function belongs to `IsRotatedBoundedTurning β`. -/
theorem not_isRotatedBoundedTurning_const (β : ℝ) (c : ℂ) :
    ¬ IsRotatedBoundedTurning β (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic
/-- Negative non-tautology witness for `IsRotatedBoundedTurning β`. -/
theorem exists_not_isRotatedBoundedTurning (β : ℝ) :
    ∃ f : ℂ → ℂ, ¬ IsRotatedBoundedTurning β f :=
  ⟨fun _ ↦ 0, not_isRotatedBoundedTurning_const β 0⟩

/-- For `β < 1` and `‖c‖ ≤ (1 - β) / 2`, the quadratic polynomial `z ↦ z + c * z ^ 2` belongs to
`IsRotatedBoundedTurning β` (with rotation angle `φ = 0`). -/
theorem isRotatedBoundedTurning_quadratic {β : ℝ} (hβ : β < 1) {c : ℂ}
    (hc : ‖c‖ ≤ (1 - β) / 2) : IsRotatedBoundedTurning β (fun z : ℂ ↦ z + c * z ^ 2) := by
  refine ⟨hβ, isNormalizedAnalytic_quadratic c, 0, fun z hz ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, deriv_quadratic]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : ‖2 * c * z‖ < 1 - β := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hc_pos
    · rw [← hc0, mul_zero, zero_mul]; linarith
    · calc 2 * ‖c‖ * ‖z‖ < 2 * ‖c‖ * 1 := mul_lt_mul_of_pos_left hz1 (by positivity)
        _ ≤ 1 - β := by linarith
  have hre := Complex.re_le_norm (-(2 * c * z))
  rw [norm_neg, Complex.neg_re] at hre
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  linarith

/-- Extremal quadratic witness in `IsRotatedBoundedTurning 0`: `z ↦ z + (1 / 2) * z ^ 2`. -/
theorem isRotatedBoundedTurning_zero_add_half_sq :
    IsRotatedBoundedTurning 0 (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2) :=
  isRotatedBoundedTurning_quadratic zero_lt_one (by norm_num)

/-- Extremal quadratic witness in `IsRotatedBoundedTurning β` for `β < 1`:
`z ↦ z + ((1 - β) / 2) * z ^ 2`. -/
theorem isRotatedBoundedTurning_add_half_one_sub_sq {β : ℝ} (hβ : β < 1) :
    IsRotatedBoundedTurning β (fun z : ℂ ↦ z + (((1 - β) / 2 : ℝ) : ℂ) * z ^ 2) := by
  refine isRotatedBoundedTurning_quadratic hβ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- When `0 ≤ β`, every function in `IsRotatedBoundedTurning β` is univalent
($\mathcal{R}(\beta) \subseteq \mathcal{S}$). -/
theorem IsRotatedBoundedTurning.isSchlicht_of_nonneg {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) (hβ : 0 ≤ β) : Complex.IsSchlicht f := by
  obtain ⟨hβ1, hfA, φ, hre⟩ := hf
  let u : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hu_re_pos : 0 < u.re := by
    have h0 := hre 0 (mem_ball_self one_pos)
    rw [hfA.deriv_zero, show (1 : ℂ) - (β : ℂ) = ((1 - β : ℝ) : ℂ) by push_cast; rfl,
      mul_comm, Complex.re_ofReal_mul] at h0
    exact pos_of_mul_pos_right h0 (sub_pos.mpr hβ1).le
  let g : ℂ → ℂ := fun z ↦ u * f z
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv g z).re := fun z hz ↦ by
    have hdg : deriv g z = u * deriv f z :=
      (((hfA.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul u).deriv
    rw [hdg, show u * deriv f z = u * (deriv f z - (β : ℂ)) + (β : ℂ) * u by ring,
      Complex.add_re, Complex.re_ofReal_mul]
    linarith [hre z hz, mul_nonneg hβ hu_re_pos.le]
  refine Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hfA, ?_⟩
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  have hpos := Complex.re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1)
    hg_re hz₁ hz₂ hne
  have hgeq : g z₂ = g z₁ := by simp [g, hfeq]
  rw [hgeq, sub_self, zero_div, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- When `β < 0`, `IsRotatedBoundedTurning β` contains non-univalent functions
($\mathcal{R}(\beta) \not\subseteq \mathcal{S}$). -/
theorem exists_isRotatedBoundedTurning_not_isSchlicht_of_neg {β : ℝ} (hβ : β < 0) :
    ∃ f : ℂ → ℂ, IsRotatedBoundedTurning β f ∧ ¬ Complex.IsSchlicht f := by
  let A : ℝ := (1 - β) / 2
  have hβ1 : β < 1 := by linarith
  have hA_gt : 1 / 2 < A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  refine ⟨fun z : ℂ ↦ z + (A : ℂ) * z ^ 2, isRotatedBoundedTurning_add_half_one_sub_sq hβ1, ?_⟩
  intro hfS
  let m : ℝ := 1 / (2 * A)
  have hm_pos : 0 < m := div_pos one_pos (by positivity)
  have hm_lt : m < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let δ : ℝ := (1 - m) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let z₁ : ℂ := ((-m + δ : ℝ) : ℂ)
  let z₂ : ℂ := ((-m - δ : ℝ) : ℂ)
  have hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hne : z₁ ≠ z₂ := fun heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [z₁, z₂, Complex.ofReal_re] at hre
    linarith
  have hfeq_real : (-m + δ) + A * (-m + δ) ^ 2 = (-m - δ) + A * (-m - δ) ^ 2 := by
    have hAm : 2 * A * m = 1 := by dsimp [m]; field_simp [hA_pos.ne']
    linear_combination -2 * δ * hAm
  have hfeq : z₁ + (A : ℂ) * z₁ ^ 2 = z₂ + (A : ℂ) * z₂ ^ 2 := by
    dsimp [z₁, z₂]; exact_mod_cast hfeq_real
  exact hne (hfS.injOn hz₁ hz₂ hfeq)

/-- **MacGregor's coefficient bound for $\mathcal{R}(\beta)$.** Every function
`f ∈ IsRotatedBoundedTurning β` satisfies `‖Complex.taylorCoeffZero f n‖ ≤ 2 * (1 - β) / n` for
all `n ≥ 2`. -/
theorem IsRotatedBoundedTurning.norm_taylorCoeffZero_le {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 2 * (1 - β) / (n : ℝ) := by
  obtain ⟨hβ1, hfA, φ, hre⟩ := hf
  let u : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  let P : ℂ → ℂ := fun z ↦ u * (deriv f z - (β : ℂ))
  have hP_car : Complex.IsCaratheodoryOnDisc P :=
    Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨(differentiableOn_const u).mul
        ((hfA.differentiableOn.deriv isOpen_ball).sub (differentiableOn_const (β : ℂ))),
        fun z hz ↦ (hre z hz).le⟩
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then u * (1 - (β : ℂ))
    else u * (((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 1))
  have hP_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * z ^ m) (P z) := by
    intro z hz
    have hd := (hasSum_deriv_taylorCoeffZero hfA.differentiableOn hz).mul_left u
    have hb : HasSum (fun m : ℕ ↦ (if m = 0 then -(u * (β : ℂ)) else 0) * z ^ m)
        (-(u * (β : ℂ))) :=
      (hasSum_ite_eq (0 : ℕ) (-(u * (β : ℂ)))).congr_fun fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · simp [hm]
    have htot := hd.add hb
    have hrhs : u * deriv f z + -(u * (β : ℂ)) = P z := by dsimp [P]; ring
    rw [hrhs] at htot
    exact htot.congr_fun fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [c, Complex.taylorCoeffZero_one, hfA.deriv_zero]; ring
      · simp [c, hm]; ring
  let k : ℕ := n - 1
  have hk1 : 1 ≤ k := by omega
  have hkn : k + 1 = n := by omega
  have htc : iteratedDeriv k P 0 / (k.factorial : ℂ) =
      u * ((n : ℂ) * Complex.taylorCoeffZero f n) := by
    rw [← Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_eq_of_hasSum_on_ball hP_sum k]
    simp only [c, show k ≠ 0 by omega, ↓reduceIte, hkn]
  have hcar_bd := hP_car.norm_iteratedDeriv_zero_div_factorial_le hk1
  rw [htc, norm_mul, norm_mul, show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, one_mul,
    Complex.norm_natCast] at hcar_bd
  have hP0_re : (P 0).re ≤ 1 - β := by
    calc (P 0).re ≤ ‖P 0‖ := Complex.re_le_norm (P 0)
      _ = ‖u * ((1 - β : ℝ) : ℂ)‖ := by
          dsimp [P]; rw [hfA.deriv_zero]; congr 2; push_cast; rfl
      _ = 1 - β := by
          rw [norm_mul, show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hβ1).le]
  have hn_pos : 0 < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos, mul_comm]
  linarith

end Papers.arxiv_2205_13389
