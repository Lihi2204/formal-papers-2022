module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2201_05704.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# Small-Interval Overlap Averages, Trigonometric and Moment Bounds, and Simplified LP

This module formalizes the small-interval discretization of the continuous overlap function on
`[-2, 2]`, trigonometric upper/lower bound arrays and Lipschitz midpoint bounds, interval-average
estimates for Fourier coefficients and first/second moments, and the simplified linear program and
dual weak-duality certificate for even overlap functions (`arXiv:2201.05704v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2201_05704.stepLen`, `Papers.arxiv_2201_05704.posIntervalAvg`,
  `Papers.arxiv_2201_05704.negIntervalAvg`: subinterval step `L = 2 / N` and averages `w_j, v_j`.
* `Papers.arxiv_2201_05704.stepLen_mul_sum_pos_add_negIntervalAvg`,
  `Papers.arxiv_2201_05704.sum_posIntervalAvg_eq_of_even`: unit-mass and even half-mass laws.
* `Papers.arxiv_2201_05704.IsIntervalCosBounds`, `Papers.arxiv_2201_05704.IsIntervalSinBounds`,
  `Papers.arxiv_2201_05704.lipschitzCosLower`, `Papers.arxiv_2201_05704.lipschitzCosUpper`,
  `Papers.arxiv_2201_05704.lipschitzSinLower`, `Papers.arxiv_2201_05704.lipschitzSinUpper`,
  `Papers.arxiv_2201_05704.isIntervalCosBounds_lipschitz`,
  `Papers.arxiv_2201_05704.isIntervalSinBounds_lipschitz`: subinterval trig bound arrays.
* `Papers.arxiv_2201_05704.cosCoeff2_overlapFunction_interval_bounds`,
  `Papers.arxiv_2201_05704.sinCoeff2_overlapFunction_interval_bounds`: bounds on `A_m` and `B_m`.
* `Papers.arxiv_2201_05704.meanOverlap_interval_bounds`,
  `Papers.arxiv_2201_05704.sq_moment_overlapFunction_interval_sandwich`,
  `Papers.arxiv_2201_05704.second_moment_interval_bounds_of_nonneg`,
  `Papers.arxiv_2201_05704.second_moment_interval_bounds_general`: first/second moment bounds and
  counterexamples `not_literal_momboundslem_lower`, `not_literal_momboundslem_lower_unit_box`, and
  `not_literal_momboundslem_upper` when `h_1 < 0`.
* `Papers.arxiv_2201_05704.SimpleLPPoint`, `Papers.arxiv_2201_05704.IsSimpleLPFeasible`,
  `Papers.arxiv_2201_05704.simpleLPOpt`,
  `Papers.arxiv_2201_05704.le_omega_of_isSimpleLPFeasible_dual`: simplified LP carriers, optimum
  `Ω*`, and dual weak-duality bound.

## Source correspondence

* Section 3.2 (`minimum_overlap_7.tex`, lines 233–268, 295–316, ,
  , , , ):
  subinterval averages and Fourier/moment bounds.
* Section 4 & Section 5 (`minimum_overlap_7.tex`, lines 327–345, 393–395,
  –): Lipschitz trig arrays and simplified LP.

## Formalization Notes

* Section 3.2 (`minimum_overlap_7.tex`, lines 297–301, ,
  `arXiv:2201.05704v1`): the literal second-moment bounds implicitly apply `t ↦ t^2` monotonically
  to `h_1 ≤ E(M) ≤ h_2`, which holds for `0 ≤ h_1` (`second_moment_interval_bounds_of_nonneg`, the
  regime used in Section 5) but fails when `h_1 < 0` (`not_literal_momboundslem_lower`,
  `not_literal_momboundslem_lower_unit_box`, `not_literal_momboundslem_upper`);
  `second_moment_interval_bounds_general` gives the general form.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Small-interval averages and mass identities -/

/-- Subinterval step length `L = 2 / N` partitioning `[0, 2]` and `[-2, 0]`. -/
noncomputable def stepLen (N : ℕ) : ℝ := (2 : ℝ) / (N : ℝ)

/-- Unapplied definitional unfolding of `stepLen`. -/
theorem stepLen_def : stepLen = fun N : ℕ ↦ (2 : ℝ) / (N : ℝ) := by rfl

/-- Pointwise evaluation of `stepLen N` as `2 / N`. -/
@[simp]
theorem stepLen_apply (N : ℕ) : stepLen N = (2 : ℝ) / (N : ℝ) := by rfl

/-- Nonnegativity of `stepLen N` for every `N : ℕ`. -/
theorem stepLen_nonneg (N : ℕ) : 0 ≤ stepLen N := by rw [stepLen_apply]; positivity

/-- Strict positivity of `stepLen N` when `0 < N`. -/
theorem stepLen_pos {N : ℕ} (hN : 0 < N) : 0 < stepLen N := by rw [stepLen_apply]; positivity

/-- Scaling identity `N * stepLen N = 2` for `0 < N`. -/
theorem mul_stepLen_eq_two {N : ℕ} (hN : 0 < N) : (N : ℝ) * stepLen N = 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; rw [stepLen_apply]; field_simp

/-- Average value `w_j = (1 / L) ∫_{(j - 1) L}^{j L} M(x) dx` on `[(j - 1) L, j L]`. -/
noncomputable def posIntervalAvg (M : ℝ → ℝ) (N j : ℕ) : ℝ :=
  (1 / stepLen N) * ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), M x

/-- Definitional unfolding of `posIntervalAvg M N` as a function of `j`. -/
theorem posIntervalAvg_def (M : ℝ → ℝ) (N : ℕ) :
    posIntervalAvg M N = fun j : ℕ ↦
      (1 / stepLen N) * ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), M x := by rfl

/-- Pointwise evaluation of `posIntervalAvg M N j`. -/
@[simp]
theorem posIntervalAvg_apply (M : ℝ → ℝ) (N j : ℕ) :
    posIntervalAvg M N j =
      (1 / stepLen N) * ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), M x := by rfl

/-- Average value `v_j = (1 / L) ∫_{-j L}^{-(j - 1) L} M(x) dx` on `[-j L, -(j - 1) L]`. -/
noncomputable def negIntervalAvg (M : ℝ → ℝ) (N j : ℕ) : ℝ :=
  (1 / stepLen N) * ∫ x in (-((j : ℝ) * stepLen N))..(-(((j : ℝ) - 1) * stepLen N)), M x

/-- Definitional unfolding of `negIntervalAvg M N` as a function of `j`. -/
theorem negIntervalAvg_def (M : ℝ → ℝ) (N : ℕ) :
    negIntervalAvg M N = fun j : ℕ ↦ (1 / stepLen N) *
      ∫ x in (-((j : ℝ) * stepLen N))..(-(((j : ℝ) - 1) * stepLen N)), M x := by rfl

/-- Pointwise evaluation of `negIntervalAvg M N j`. -/
@[simp]
theorem negIntervalAvg_apply (M : ℝ → ℝ) (N j : ℕ) :
    negIntervalAvg M N j = (1 / stepLen N) *
      ∫ x in (-((j : ℝ) * stepLen N))..(-(((j : ℝ) - 1) * stepLen N)), M x := by rfl

/-- Scaling identity `L * w_j = ∫_{(j - 1) L}^{j L} M(x) dx`, valid for all `N, j : ℕ`. -/
theorem stepLen_mul_posIntervalAvg (M : ℝ → ℝ) (N j : ℕ) :
    stepLen N * posIntervalAvg M N j =
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), M x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hL : stepLen N ≠ 0 := (stepLen_pos hN).ne'
  rw [posIntervalAvg_apply, ← mul_assoc]; field_simp

/-- Scaling identity `L * v_j = ∫_{-j L}^{-(j - 1) L} M(x) dx`, valid for all `N, j : ℕ`. -/
theorem stepLen_mul_negIntervalAvg (M : ℝ → ℝ) (N j : ℕ) :
    stepLen N * negIntervalAvg M N j =
      ∫ x in (-((j : ℝ) * stepLen N))..(-(((j : ℝ) - 1) * stepLen N)), M x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hL : stepLen N ≠ 0 := (stepLen_pos hN).ne'
  rw [negIntervalAvg_apply, ← mul_assoc]; field_simp

/-- Change-of-variables reflection identity `L * v_j = ∫_{(j - 1) L}^{j L} M(-x) dx`. -/
theorem negIntervalAvg_eq_integral_neg (M : ℝ → ℝ) (N j : ℕ) :
    stepLen N * negIntervalAvg M N j =
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), M (-x) := by
  rw [stepLen_mul_negIntervalAvg, intervalIntegral.integral_comp_neg M]

/-- For an even function `M`, `negIntervalAvg M N j = posIntervalAvg M N j`. -/
theorem negIntervalAvg_eq_posIntervalAvg_of_even {M : ℝ → ℝ} (heven : ∀ x, M (-x) = M x)
    (N j : ℕ) : negIntervalAvg M N j = posIntervalAvg M N j := by
  rw [negIntervalAvg_apply, posIntervalAvg_apply, ← intervalIntegral.integral_comp_neg M]
  simp only [heven]

/-- Nonnegativity `0 ≤ w_j` of the positive subinterval averages of `overlapFunction f`. -/
theorem posIntervalAvg_overlapFunction_nonneg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (N j : ℕ) : 0 ≤ posIntervalAvg (overlapFunction f) N j := by
  rw [posIntervalAvg_apply]
  exact mul_nonneg (by have := stepLen_nonneg N; positivity)
    (intervalIntegral.integral_nonneg (by nlinarith [stepLen_nonneg N])
      fun x _ ↦ overlapFunction_nonneg hf x)

/-- Upper bound `w_j ≤ overlapSupNorm f` on the positive subinterval averages of `M`. -/
theorem posIntervalAvg_overlapFunction_le_overlapSupNorm {f : ℝ → ℝ}
    (hf : IsAdmissibleDensity f) (N j : ℕ) :
    posIntervalAvg (overlapFunction f) N j ≤ overlapSupNorm f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [overlapSupNorm_nonneg hf]
  have hL : 0 < stepLen N := stepLen_pos hN
  have hint := intervalIntegral.integral_mono_on
    (by nlinarith : ((j : ℝ) - 1) * stepLen N ≤ (j : ℝ) * stepLen N)
    (intervalIntegrable_overlapFunction hf _ _) (intervalIntegrable_const (c := overlapSupNorm f))
    fun x _ ↦ overlapFunction_le_overlapSupNorm_univ hf x
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (j : ℝ) * stepLen N - ((j : ℝ) - 1) * stepLen N = stepLen N by ring] at hint
  rwa [posIntervalAvg_apply, one_div, inv_mul_le_iff₀ hL]

/-- Nonnegativity `0 ≤ v_j` of the negative subinterval averages of `overlapFunction f`. -/
theorem negIntervalAvg_overlapFunction_nonneg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (N j : ℕ) : 0 ≤ negIntervalAvg (overlapFunction f) N j := by
  rw [negIntervalAvg_apply]
  exact mul_nonneg (by have := stepLen_nonneg N; positivity)
    (intervalIntegral.integral_nonneg (by nlinarith [stepLen_nonneg N])
      fun x _ ↦ overlapFunction_nonneg hf x)

/-- Upper bound `v_j ≤ overlapSupNorm f` on the negative subinterval averages of `M`. -/
theorem negIntervalAvg_overlapFunction_le_overlapSupNorm {f : ℝ → ℝ}
    (hf : IsAdmissibleDensity f) (N j : ℕ) :
    negIntervalAvg (overlapFunction f) N j ≤ overlapSupNorm f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [overlapSupNorm_nonneg hf]
  have hL : 0 < stepLen N := stepLen_pos hN
  have hint := intervalIntegral.integral_mono_on
    (by nlinarith : -((j : ℝ) * stepLen N) ≤ -(((j : ℝ) - 1) * stepLen N))
    (intervalIntegrable_overlapFunction hf _ _) (intervalIntegrable_const (c := overlapSupNorm f))
    fun x _ ↦ overlapFunction_le_overlapSupNorm_univ hf x
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show -(((j : ℝ) - 1) * stepLen N) - -((j : ℝ) * stepLen N) = stepLen N by ring] at hint
  rwa [negIntervalAvg_apply, one_div, inv_mul_le_iff₀ hL]

private lemma integral_zero_mul_eq_sum_Icc {F : ℝ → ℝ} (hF : Continuous F) (L : ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..((k : ℝ) * L), F x =
      ∑ j ∈ Finset.Icc 1 k, ∫ x in (((j : ℝ) - 1) * L)..((j : ℝ) * L), F x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← ih,
      show (((k + 1 : ℕ) : ℝ) - 1) * L = (k : ℝ) * L by push_cast; ring]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) 0 ((k : ℝ) * L))
      (hF.intervalIntegrable (μ := volume) ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L))).symm

private lemma integral_neg_two_two_eq_sum_Icc {F : ℝ → ℝ} (hF : Continuous F) {N : ℕ}
    (hN : 0 < N) :
    ∫ x in (-2 : ℝ)..2, F x = ∑ j ∈ Finset.Icc 1 N,
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), (F x + F (-x)) := by
  have hFneg : Continuous fun x ↦ F (-x) := hF.comp continuous_neg
  have hFsum : Continuous fun x ↦ F x + F (-x) := hF.add hFneg
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-2) 0) (hF.intervalIntegrable (μ := volume) 0 2)).symm
  have hneg : ∫ x in (-2 : ℝ)..0, F x = ∫ x in (0 : ℝ)..2, F (-x) := by simp
  rw [hsplit, hneg, add_comm,
    ← intervalIntegral.integral_add (hF.intervalIntegrable (μ := volume) 0 2)
      (hFneg.intervalIntegrable (μ := volume) 0 2),
    ← mul_stepLen_eq_two hN, integral_zero_mul_eq_sum_Icc hFsum (stepLen N) N]

private lemma integral_linear_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (N j : ℕ) (c d : ℝ) :
    ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        (c * overlapFunction f x + d * overlapFunction f (-x)) =
      stepLen N * (c * posIntervalAvg (overlapFunction f) N j +
        d * negIntervalAvg (overlapFunction f) N j) := by
  have hM := continuous_overlapFunction hf
  have hMneg : Continuous fun x ↦ overlapFunction f (-x) := hM.comp continuous_neg
  have h1 : IntervalIntegrable (fun x ↦ c * overlapFunction f x) volume
      (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N) := (hM.const_mul c).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ d * overlapFunction f (-x)) volume
      (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N) :=
    (hMneg.const_mul d).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← stepLen_mul_posIntervalAvg,
    ← negIntervalAvg_eq_integral_neg]; ring

private lemma subinterval_integral_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (N j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (c₁ d₁ c₂ d₂ : ℝ)
    (hpt : ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
      c₁ * overlapFunction f x + d₁ * overlapFunction f (-x) ≤ g x ∧
        g x ≤ c₂ * overlapFunction f x + d₂ * overlapFunction f (-x)) :
    stepLen N * (c₁ * posIntervalAvg (overlapFunction f) N j +
        d₁ * negIntervalAvg (overlapFunction f) N j) ≤
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), g x ∧
    ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N), g x ≤
      stepLen N * (c₂ * posIntervalAvg (overlapFunction f) N j +
        d₂ * negIntervalAvg (overlapFunction f) N j) := by
  have hab : ((j : ℝ) - 1) * stepLen N ≤ (j : ℝ) * stepLen N := by nlinarith [stepLen_nonneg N]
  have hM := continuous_overlapFunction hf
  have hMneg : Continuous fun x ↦ overlapFunction f (-x) := hM.comp continuous_neg
  have hL : Continuous fun x ↦ c₁ * overlapFunction f x + d₁ * overlapFunction f (-x) :=
    (hM.const_mul c₁).add (hMneg.const_mul d₁)
  have hU : Continuous fun x ↦ c₂ * overlapFunction f x + d₂ * overlapFunction f (-x) :=
    (hM.const_mul c₂).add (hMneg.const_mul d₂)
  rw [← integral_linear_overlapFunction hf N j c₁ d₁,
    ← integral_linear_overlapFunction hf N j c₂ d₂]
  exact ⟨intervalIntegral.integral_mono_on hab (hL.intervalIntegrable (μ := volume) _ _)
      (hg.intervalIntegrable (μ := volume) _ _) fun x hx ↦ (hpt x hx).1,
    intervalIntegral.integral_mono_on hab (hg.intervalIntegrable (μ := volume) _ _)
      (hU.intervalIntegrable (μ := volume) _ _) fun x hx ↦ (hpt x hx).2⟩

/-- Small-interval total mass identity `L ∑_{j=1}^N (w_j + v_j) = 1` when `0 < N`. -/
theorem stepLen_mul_sum_pos_add_negIntervalAvg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N : ℕ} (hN : 0 < N) :
    stepLen N * ∑ j ∈ Finset.Icc 1 N,
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) = 1 := by
  rw [Finset.mul_sum]
  have hcongr : ∑ j ∈ Finset.Icc 1 N, stepLen N *
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) =
      ∑ j ∈ Finset.Icc 1 N, ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        (overlapFunction f x + overlapFunction f (-x)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simpa [one_mul] using (integral_linear_overlapFunction hf N j 1 1).symm
  rw [hcongr, ← integral_neg_two_two_eq_sum_Icc (continuous_overlapFunction hf) hN,
    integral_overlapFunction_eq_one hf]

/-- Even-overlap half-mass identity `∑_{j=1}^N w_j = N / 4` when `M` is even and `0 < N`. -/
theorem sum_posIntervalAvg_eq_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ Finset.Icc 1 N, posIntervalAvg (overlapFunction f) N j = (N : ℝ) / 4 := by
  have hmass := stepLen_mul_sum_pos_add_negIntervalAvg hf hN
  simp_rw [negIntervalAvg_eq_posIntervalAvg_of_even heven, ← two_mul, ← Finset.mul_sum] at hmass
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [stepLen_apply] at hmass; field_simp at hmass ⊢; linarith

/-! ### Trigonometric upper/lower bound arrays and subinterval Fourier bounds -/

/-- Predicate asserting that `αMinus j m` and `αPlus j m` bound `cos(π m x / 2)` on
`[(j - 1) L, j L]` for all `1 ≤ j ≤ N` and `1 ≤ m ≤ R`. -/
def IsIntervalCosBounds (N R : ℕ) (αMinus αPlus : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
    ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
      αMinus j m ≤ Real.cos (Real.pi * (m : ℝ) * x / 2) ∧
        Real.cos (Real.pi * (m : ℝ) * x / 2) ≤ αPlus j m

/-- Definitional unfolding of `IsIntervalCosBounds`. -/
theorem isIntervalCosBounds_def (N R : ℕ) (αMinus αPlus : ℕ → ℕ → ℝ) :
    IsIntervalCosBounds N R αMinus αPlus ↔
      ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
        ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
          αMinus j m ≤ Real.cos (Real.pi * (m : ℝ) * x / 2) ∧
            Real.cos (Real.pi * (m : ℝ) * x / 2) ≤ αPlus j m := by rfl

/-- Simp characterization of `IsIntervalCosBounds`. -/
@[simp, grind =]
theorem isIntervalCosBounds_iff (N R : ℕ) (αMinus αPlus : ℕ → ℕ → ℝ) :
    IsIntervalCosBounds N R αMinus αPlus ↔
      ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
        ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
          αMinus j m ≤ Real.cos (Real.pi * (m : ℝ) * x / 2) ∧
            Real.cos (Real.pi * (m : ℝ) * x / 2) ≤ αPlus j m := by rfl

/-- Predicate asserting that `βMinus j m` and `βPlus j m` bound `sin(π m x / 2)` on
`[(j - 1) L, j L]` for all `1 ≤ j ≤ N` and `1 ≤ m ≤ R`. -/
def IsIntervalSinBounds (N R : ℕ) (βMinus βPlus : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
    ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
      βMinus j m ≤ Real.sin (Real.pi * (m : ℝ) * x / 2) ∧
        Real.sin (Real.pi * (m : ℝ) * x / 2) ≤ βPlus j m

/-- Definitional unfolding of `IsIntervalSinBounds`. -/
theorem isIntervalSinBounds_def (N R : ℕ) (βMinus βPlus : ℕ → ℕ → ℝ) :
    IsIntervalSinBounds N R βMinus βPlus ↔
      ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
        ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
          βMinus j m ≤ Real.sin (Real.pi * (m : ℝ) * x / 2) ∧
            Real.sin (Real.pi * (m : ℝ) * x / 2) ≤ βPlus j m := by rfl

/-- Simp characterization of `IsIntervalSinBounds`. -/
@[simp, grind =]
theorem isIntervalSinBounds_iff (N R : ℕ) (βMinus βPlus : ℕ → ℕ → ℝ) :
    IsIntervalSinBounds N R βMinus βPlus ↔
      ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 R,
        ∀ x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N),
          βMinus j m ≤ Real.sin (Real.pi * (m : ℝ) * x / 2) ∧
            Real.sin (Real.pi * (m : ℝ) * x / 2) ≤ βPlus j m := by rfl

/-- Explicit Lipschitz midpoint lower bound `α_{j,m}^- = cos(π m L (j - 1/2) / 2) - π m L / 4`. -/
noncomputable def lipschitzCosLower (N j m : ℕ) : ℝ :=
  Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
    Real.pi * (m : ℝ) * stepLen N / 4

/-- Definitional unfolding of `lipschitzCosLower N j`. -/
theorem lipschitzCosLower_def (N j : ℕ) :
    lipschitzCosLower N j = fun m : ℕ ↦
      Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
        Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Pointwise evaluation of `lipschitzCosLower N j m`. -/
@[simp]
theorem lipschitzCosLower_apply (N j m : ℕ) :
    lipschitzCosLower N j m = Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
      Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Explicit Lipschitz midpoint upper bound `α_{j,m}^+ = cos(π m L (j - 1/2) / 2) + π m L / 4`. -/
noncomputable def lipschitzCosUpper (N j m : ℕ) : ℝ :=
  Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
    Real.pi * (m : ℝ) * stepLen N / 4

/-- Definitional unfolding of `lipschitzCosUpper N j`. -/
theorem lipschitzCosUpper_def (N j : ℕ) :
    lipschitzCosUpper N j = fun m : ℕ ↦
      Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
        Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Pointwise evaluation of `lipschitzCosUpper N j m`. -/
@[simp]
theorem lipschitzCosUpper_apply (N j m : ℕ) :
    lipschitzCosUpper N j m = Real.cos (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
      Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Explicit Lipschitz midpoint lower bound `β_{j,m}^- = sin(π m L (j - 1/2) / 2) - π m L / 4`. -/
noncomputable def lipschitzSinLower (N j m : ℕ) : ℝ :=
  Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
    Real.pi * (m : ℝ) * stepLen N / 4

/-- Definitional unfolding of `lipschitzSinLower N j`. -/
theorem lipschitzSinLower_def (N j : ℕ) :
    lipschitzSinLower N j = fun m : ℕ ↦
      Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
        Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Pointwise evaluation of `lipschitzSinLower N j m`. -/
@[simp]
theorem lipschitzSinLower_apply (N j m : ℕ) :
    lipschitzSinLower N j m = Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) -
      Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Explicit Lipschitz midpoint upper bound `β_{j,m}^+ = sin(π m L (j - 1/2) / 2) + π m L / 4`. -/
noncomputable def lipschitzSinUpper (N j m : ℕ) : ℝ :=
  Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
    Real.pi * (m : ℝ) * stepLen N / 4

/-- Definitional unfolding of `lipschitzSinUpper N j`. -/
theorem lipschitzSinUpper_def (N j : ℕ) :
    lipschitzSinUpper N j = fun m : ℕ ↦
      Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
        Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

/-- Pointwise evaluation of `lipschitzSinUpper N j m`. -/
@[simp]
theorem lipschitzSinUpper_apply (N j m : ℕ) :
    lipschitzSinUpper N j m = Real.sin (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2) +
      Real.pi * (m : ℝ) * stepLen N / 4 := by rfl

private lemma abs_arg_sub_midpoint_le (N j m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (((j : ℝ) - 1) * stepLen N) ((j : ℝ) * stepLen N)) :
    |Real.pi * (m : ℝ) * x / 2 - Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2| ≤
      Real.pi * (m : ℝ) * stepLen N / 4 := by
  have hx_mid : |x - ((j : ℝ) - 1 / 2) * stepLen N| ≤ stepLen N / 2 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : 0 ≤ Real.pi * (m : ℝ) / 2 := by positivity
  rw [show Real.pi * (m : ℝ) * x / 2 - Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2 =
      (Real.pi * (m : ℝ) / 2) * (x - ((j : ℝ) - 1 / 2) * stepLen N) by ring,
    abs_mul, abs_of_nonneg hc,
    show Real.pi * (m : ℝ) * stepLen N / 4 = (Real.pi * (m : ℝ) / 2) * (stepLen N / 2) by ring]
  exact mul_le_mul_of_nonneg_left hx_mid hc

/-- The Lipschitz midpoint arrays `lipschitzCosLower N` and `lipschitzCosUpper N` satisfy
`IsIntervalCosBounds N R` for all `N, R : ℕ`. -/
theorem isIntervalCosBounds_lipschitz (N R : ℕ) :
    IsIntervalCosBounds N R (lipschitzCosLower N) (lipschitzCosUpper N) := by
  intro j _ m _ x hx
  have hlip := (Real.abs_cos_sub_cos_le (Real.pi * (m : ℝ) * x / 2)
    (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2)).trans
    (abs_arg_sub_midpoint_le N j m hx)
  rw [abs_le] at hlip; rw [lipschitzCosLower_apply, lipschitzCosUpper_apply]
  exact ⟨by linarith [hlip.1], by linarith [hlip.2]⟩

/-- The Lipschitz midpoint arrays `lipschitzSinLower N` and `lipschitzSinUpper N` satisfy
`IsIntervalSinBounds N R` for all `N, R : ℕ`. -/
theorem isIntervalSinBounds_lipschitz (N R : ℕ) :
    IsIntervalSinBounds N R (lipschitzSinLower N) (lipschitzSinUpper N) := by
  intro j _ m _ x hx
  have hlip := (Real.abs_sin_sub_sin_le (Real.pi * (m : ℝ) * x / 2)
    (Real.pi * (m : ℝ) * stepLen N * ((j : ℝ) - 1 / 2) / 2)).trans
    (abs_arg_sub_midpoint_le N j m hx)
  rw [abs_le] at hlip; rw [lipschitzSinLower_apply, lipschitzSinUpper_apply]
  exact ⟨by linarith [hlip.1], by linarith [hlip.2]⟩

/-- Small-interval sandwich bounds on the cosine Fourier coefficient `A_m` of `overlapFunction f`:
`(L / 2) ∑_{j=1}^N α_{j,m}^- (w_j + v_j) ≤ A_m ≤ (L / 2) ∑_{j=1}^N α_{j,m}^+ (w_j + v_j)`. -/
theorem cosCoeff2_overlapFunction_interval_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N R : ℕ} (hN : 0 < N) {αMinus αPlus : ℕ → ℕ → ℝ}
    (hα : IsIntervalCosBounds N R αMinus αPlus) {m : ℕ} (hm : m ∈ Finset.Icc 1 R) :
    (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
        αMinus j m * (posIntervalAvg (overlapFunction f) N j +
          negIntervalAvg (overlapFunction f) N j) ≤ cosCoeff2 (overlapFunction f) m ∧
    cosCoeff2 (overlapFunction f) m ≤ (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
        αPlus j m * (posIntervalAvg (overlapFunction f) N j +
          negIntervalAvg (overlapFunction f) N j) := by
  have hM := continuous_overlapFunction hf
  have hF : Continuous fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).mul hM
  have hg : Continuous fun x : ℝ ↦
      Real.cos (Real.pi * (m : ℝ) * x / 2) * (overlapFunction f x + overlapFunction f (-x)) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).mul
      (hM.add (hM.comp continuous_neg))
  have hdecomp : cosCoeff2 (overlapFunction f) m = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 N,
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        Real.cos (Real.pi * (m : ℝ) * x / 2) * (overlapFunction f x + overlapFunction f (-x)) := by
    rw [cosCoeff2_apply, integral_neg_two_two_eq_sum_Icc hF hN]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (m : ℝ) * Real.pi * -x / 2 = -(Real.pi * (m : ℝ) * x / 2) by ring, Real.cos_neg,
      show (m : ℝ) * Real.pi * x / 2 = Real.pi * (m : ℝ) * x / 2 by ring]; ring
  have hsub (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :=
    subinterval_integral_bounds hf N j hg (αMinus j m) (αMinus j m) (αPlus j m) (αPlus j m)
      fun x hx ↦ ⟨by nlinarith [(hα j hj m hm x hx).1, overlapFunction_nonneg hf x,
          overlapFunction_nonneg hf (-x)],
        by nlinarith [(hα j hj m hm x hx).2, overlapFunction_nonneg hf x,
          overlapFunction_nonneg hf (-x)]⟩
  rw [hdecomp]; refine ⟨?_, ?_⟩
  · rw [show stepLen N / 2 = (1 / 2 : ℝ) * stepLen N by ring, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
      (by ring : stepLen N * (αMinus j m * (posIntervalAvg (overlapFunction f) N j +
            negIntervalAvg (overlapFunction f) N j)) =
          stepLen N * (αMinus j m * posIntervalAvg (overlapFunction f) N j +
            αMinus j m * negIntervalAvg (overlapFunction f) N j)).trans_le (hsub j hj).1)
      (by norm_num)
  · rw [show stepLen N / 2 = (1 / 2 : ℝ) * stepLen N by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ (hsub j hj).2.trans_eq (by ring)

/-- Even-overlap cosine lower bound `L ∑_{j=1}^N α_{j,m}^- w_j ≤ A_m` for even `M` and `0 < N`. -/
theorem cosCoeff2_overlapFunction_even_lower_bound {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) {N R : ℕ} (hN : 0 < N)
    {αMinus αPlus : ℕ → ℕ → ℝ} (hα : IsIntervalCosBounds N R αMinus αPlus)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 R) :
    stepLen N * ∑ j ∈ Finset.Icc 1 N, αMinus j m * posIntervalAvg (overlapFunction f) N j ≤
      cosCoeff2 (overlapFunction f) m := by
  have hlow := (cosCoeff2_overlapFunction_interval_bounds hf hN hα hm).1
  simp_rw [negIntervalAvg_eq_posIntervalAvg_of_even heven] at hlow
  have heq : (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, αMinus j m *
        (posIntervalAvg (overlapFunction f) N j + posIntervalAvg (overlapFunction f) N j) =
      stepLen N * ∑ j ∈ Finset.Icc 1 N, αMinus j m * posIntervalAvg (overlapFunction f) N j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [heq] at hlow

/-- Small-interval sandwich bounds on the sine Fourier coefficient `B_m` of `overlapFunction f`:
`(L / 2) ∑_{j=1}^N (β_{j,m}^- w_j - β_{j,m}^+ v_j) ≤ B_m` and
`B_m ≤ (L / 2) ∑_{j=1}^N (β_{j,m}^+ w_j - β_{j,m}^- v_j)`. -/
theorem sinCoeff2_overlapFunction_interval_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N R : ℕ} (hN : 0 < N) {βMinus βPlus : ℕ → ℕ → ℝ}
    (hβ : IsIntervalSinBounds N R βMinus βPlus) {m : ℕ} (hm : m ∈ Finset.Icc 1 R) :
    (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, (βMinus j m * posIntervalAvg (overlapFunction f) N j -
        βPlus j m * negIntervalAvg (overlapFunction f) N j) ≤ sinCoeff2 (overlapFunction f) m ∧
    sinCoeff2 (overlapFunction f) m ≤ (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
        (βPlus j m * posIntervalAvg (overlapFunction f) N j -
          βMinus j m * negIntervalAvg (overlapFunction f) N j) := by
  have hM := continuous_overlapFunction hf
  have hF : Continuous fun x : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).mul hM
  have hg : Continuous fun x : ℝ ↦
      Real.sin (Real.pi * (m : ℝ) * x / 2) * (overlapFunction f x - overlapFunction f (-x)) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).mul
      (hM.sub (hM.comp continuous_neg))
  have hdecomp : sinCoeff2 (overlapFunction f) m = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 N,
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        Real.sin (Real.pi * (m : ℝ) * x / 2) * (overlapFunction f x - overlapFunction f (-x)) := by
    rw [sinCoeff2_apply, integral_neg_two_two_eq_sum_Icc hF hN]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (m : ℝ) * Real.pi * -x / 2 = -(Real.pi * (m : ℝ) * x / 2) by ring, Real.sin_neg,
      show (m : ℝ) * Real.pi * x / 2 = Real.pi * (m : ℝ) * x / 2 by ring]; ring
  have hsub (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :=
    subinterval_integral_bounds hf N j hg (βMinus j m) (-βPlus j m) (βPlus j m) (-βMinus j m)
      fun x hx ↦ ⟨by nlinarith [(hβ j hj m hm x hx).1, (hβ j hj m hm x hx).2,
          overlapFunction_nonneg hf x, overlapFunction_nonneg hf (-x)],
        by nlinarith [(hβ j hj m hm x hx).1, (hβ j hj m hm x hx).2,
          overlapFunction_nonneg hf x, overlapFunction_nonneg hf (-x)]⟩
  rw [hdecomp]; refine ⟨?_, ?_⟩
  · rw [show stepLen N / 2 = (1 / 2 : ℝ) * stepLen N by ring, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
      (by ring : stepLen N * (βMinus j m * posIntervalAvg (overlapFunction f) N j -
            βPlus j m * negIntervalAvg (overlapFunction f) N j) =
          stepLen N * (βMinus j m * posIntervalAvg (overlapFunction f) N j +
            -βPlus j m * negIntervalAvg (overlapFunction f) N j)).trans_le (hsub j hj).1)
      (by norm_num)
  · rw [show stepLen N / 2 = (1 / 2 : ℝ) * stepLen N by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ (hsub j hj).2.trans_eq (by ring)

/-! ### First and second moment interval bounds and signed counterexamples -/

/-- Exact small-interval sandwich for the first moment `E(M)` of `overlapFunction f`:
`L^2 ∑_{j=1}^N ((j - 1) w_j - j v_j) ≤ E(M) ≤ L^2 ∑_{j=1}^N (j w_j - (j - 1) v_j)`. -/
theorem meanOverlap_overlapFunction_interval_sandwich {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N : ℕ} (hN : 0 < N) :
    (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
        (((j : ℝ) - 1) * posIntervalAvg (overlapFunction f) N j -
          (j : ℝ) * negIntervalAvg (overlapFunction f) N j) ≤ meanOverlap (overlapFunction f) ∧
    meanOverlap (overlapFunction f) ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
        ((j : ℝ) * posIntervalAvg (overlapFunction f) N j -
          ((j : ℝ) - 1) * negIntervalAvg (overlapFunction f) N j) := by
  have hM := continuous_overlapFunction hf
  have hF : Continuous fun x : ℝ ↦ x * overlapFunction f x := continuous_id.mul hM
  have hg : Continuous fun x : ℝ ↦ x * (overlapFunction f x - overlapFunction f (-x)) :=
    continuous_id.mul (hM.sub (hM.comp continuous_neg))
  have hdecomp : meanOverlap (overlapFunction f) = ∑ j ∈ Finset.Icc 1 N,
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        x * (overlapFunction f x - overlapFunction f (-x)) := by
    rw [meanOverlap_def, integral_neg_two_two_eq_sum_Icc hF hN]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsub (j : ℕ) :=
    subinterval_integral_bounds hf N j hg (((j : ℝ) - 1) * stepLen N) (-((j : ℝ) * stepLen N))
      ((j : ℝ) * stepLen N) (-(((j : ℝ) - 1) * stepLen N)) fun x hx ↦
      ⟨by nlinarith [hx.1, hx.2, overlapFunction_nonneg hf x, overlapFunction_nonneg hf (-x)],
       by nlinarith [hx.1, hx.2, overlapFunction_nonneg hf x, overlapFunction_nonneg hf (-x)]⟩
  rw [hdecomp, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (by ring : (stepLen N) ^ 2 *
      (((j : ℝ) - 1) * posIntervalAvg (overlapFunction f) N j -
        (j : ℝ) * negIntervalAvg (overlapFunction f) N j) =
    stepLen N * ((((j : ℝ) - 1) * stepLen N) * posIntervalAvg (overlapFunction f) N j +
      (-((j : ℝ) * stepLen N)) * negIntervalAvg (overlapFunction f) N j)).trans_le (hsub j).1,
    Finset.sum_le_sum fun j _ ↦ (hsub j).2.trans_eq (by ring)⟩

/-- First-moment small-interval bounds for arbitrary `h_1 ≤ E(M) ≤ h_2`. -/
theorem meanOverlap_interval_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) {N : ℕ} (hN : 0 < N)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) :
    h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
        ((j : ℝ) * posIntervalAvg (overlapFunction f) N j -
          ((j : ℝ) - 1) * negIntervalAvg (overlapFunction f) N j) ∧
    (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
        (((j : ℝ) - 1) * posIntervalAvg (overlapFunction f) N j -
          (j : ℝ) * negIntervalAvg (overlapFunction f) N j) ≤ h₂ := by
  obtain ⟨hlow, hhigh⟩ := meanOverlap_overlapFunction_interval_sandwich hf hN
  exact ⟨hh₁.trans hhigh, hlow.trans hh₂⟩

/-- Exact small-interval sandwich for the second moment `2 / 3 + E(M)^2 / 2` of `overlapFunction f`:
`L^3 ∑_{j=1}^N (j - 1)^2 (w_j + v_j) ≤ 2 / 3 + E(M)^2 / 2 ≤ L^3 ∑_{j=1}^N j^2 (w_j + v_j)`. -/
theorem sq_moment_overlapFunction_interval_sandwich {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N : ℕ} (hN : 0 < N) :
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 *
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) ≤
      2 / 3 + (meanOverlap (overlapFunction f)) ^ 2 / 2 ∧
    2 / 3 + (meanOverlap (overlapFunction f)) ^ 2 / 2 ≤ (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N,
        (j : ℝ) ^ 2 * (posIntervalAvg (overlapFunction f) N j +
          negIntervalAvg (overlapFunction f) N j) := by
  have hM := continuous_overlapFunction hf
  have hF : Continuous fun x : ℝ ↦ x ^ 2 * overlapFunction f x := (continuous_pow 2).mul hM
  have hg : Continuous fun x : ℝ ↦ x ^ 2 * (overlapFunction f x + overlapFunction f (-x)) :=
    (continuous_pow 2).mul (hM.add (hM.comp continuous_neg))
  have hdecomp : 2 / 3 + (meanOverlap (overlapFunction f)) ^ 2 / 2 = ∑ j ∈ Finset.Icc 1 N,
      ∫ x in (((j : ℝ) - 1) * stepLen N)..((j : ℝ) * stepLen N),
        x ^ 2 * (overlapFunction f x + overlapFunction f (-x)) := by
    rw [← integral_sq_mul_overlapFunction hf, integral_neg_two_two_eq_sum_Icc hF hN]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsub (j : ℕ) (hj : j ∈ Finset.Icc 1 N) := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have ha0 : 0 ≤ ((j : ℝ) - 1) * stepLen N := mul_nonneg (by linarith) (stepLen_nonneg N)
    exact subinterval_integral_bounds hf N j hg
      ((((j : ℝ) - 1) * stepLen N) ^ 2) ((((j : ℝ) - 1) * stepLen N) ^ 2)
      (((j : ℝ) * stepLen N) ^ 2) (((j : ℝ) * stepLen N) ^ 2) fun x hx ↦ by
      have hM0 : 0 ≤ overlapFunction f x + overlapFunction f (-x) :=
        add_nonneg (overlapFunction_nonneg hf x) (overlapFunction_nonneg hf (-x))
      have h1 := mul_le_mul_of_nonneg_right
        (by nlinarith [hx.1, ha0] : (((j : ℝ) - 1) * stepLen N) ^ 2 ≤ x ^ 2) hM0
      have h2 := mul_le_mul_of_nonneg_right
        (by nlinarith [hx.1, hx.2, ha0] : x ^ 2 ≤ ((j : ℝ) * stepLen N) ^ 2) hM0
      exact ⟨by linarith, by linarith⟩
  rw [hdecomp, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j hj ↦ (by ring : (stepLen N) ^ 3 * (((j : ℝ) - 1) ^ 2 *
      (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j)) =
    stepLen N * ((((j : ℝ) - 1) * stepLen N) ^ 2 * posIntervalAvg (overlapFunction f) N j +
      (((j : ℝ) - 1) * stepLen N) ^ 2 * negIntervalAvg (overlapFunction f) N j)).trans_le
      (hsub j hj).1,
    Finset.sum_le_sum fun j hj ↦ (hsub j hj).2.trans_eq (by ring)⟩

/-- Even-overlap second-moment inequality `L^3 ∑_{j=1}^N (j - 1)^2 w_j ≤ 1 / 3` for even `M`. -/
theorem sq_moment_posIntervalAvg_le_one_third_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) {N : ℕ} (hN : 0 < N) :
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N,
        ((j : ℝ) - 1) ^ 2 * posIntervalAvg (overlapFunction f) N j ≤ 1 / 3 := by
  have hlow := (sq_moment_overlapFunction_interval_sandwich hf hN).1
  rw [meanOverlap_eq_zero_of_even heven] at hlow
  simp_rw [negIntervalAvg_eq_posIntervalAvg_of_even heven] at hlow
  have heq : (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 *
        (posIntervalAvg (overlapFunction f) N j + posIntervalAvg (overlapFunction f) N j) =
      2 * ((stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N,
        ((j : ℝ) - 1) ^ 2 * posIntervalAvg (overlapFunction f) N j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq] at hlow; linarith

/-- Second-moment small-interval bounds in the nonnegative-mean regime `0 ≤ h_1 ≤ E(M) ≤ h_2`. -/
theorem second_moment_interval_bounds_of_nonneg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N : ℕ} (hN : 0 < N) {h₁ h₂ : ℝ} (hh₁0 : 0 ≤ h₁)
    (hh₁ : h₁ ≤ meanOverlap (overlapFunction f)) (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) :
    2 / 3 + h₁ ^ 2 / 2 ≤ (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N,
        (j : ℝ) ^ 2 * (posIntervalAvg (overlapFunction f) N j +
          negIntervalAvg (overlapFunction f) N j) ∧
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 *
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) ≤
      2 / 3 + h₂ ^ 2 / 2 := by
  obtain ⟨hlow, hhigh⟩ := sq_moment_overlapFunction_interval_sandwich hf hN
  exact ⟨(by nlinarith : 2 / 3 + h₁ ^ 2 / 2 ≤
      2 / 3 + (meanOverlap (overlapFunction f)) ^ 2 / 2).trans hhigh, hlow.trans (by nlinarith)⟩

/-- General signed second-moment small-interval bounds valid for arbitrary `h_1 ≤ E(M) ≤ h_2`. -/
theorem second_moment_interval_bounds_general {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N : ℕ} (hN : 0 < N) {h₁ h₂ : ℝ}
    (hh₁ : h₁ ≤ meanOverlap (overlapFunction f)) (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) :
    2 / 3 + (if h₁ ≤ 0 ∧ 0 ≤ h₂ then 0 else min (h₁ ^ 2) (h₂ ^ 2)) / 2 ≤
      (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) ∧
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 *
        (posIntervalAvg (overlapFunction f) N j + negIntervalAvg (overlapFunction f) N j) ≤
      2 / 3 + max (h₁ ^ 2) (h₂ ^ 2) / 2 := by
  obtain ⟨hlow, hhigh⟩ := sq_moment_overlapFunction_interval_sandwich hf hN
  set E := meanOverlap (overlapFunction f)
  have hmin : (if h₁ ≤ 0 ∧ 0 ≤ h₂ then 0 else min (h₁ ^ 2) (h₂ ^ 2)) ≤ E ^ 2 := by
    split_ifs with hz; · exact sq_nonneg E
    rw [not_and_or, not_le, not_le] at hz
    rcases hz with hh₁_pos | hh₂_neg
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hmax : E ^ 2 ≤ max (h₁ ^ 2) (h₂ ^ 2) := by
    rcases le_or_gt 0 E with hE | hE
    · exact (by nlinarith : E ^ 2 ≤ h₂ ^ 2).trans (le_max_right _ _)
    · exact (by nlinarith : E ^ 2 ≤ h₁ ^ 2).trans (le_max_left _ _)
  exact ⟨(by linarith : 2 / 3 + (if h₁ ≤ 0 ∧ 0 ≤ h₂ then 0 else min (h₁ ^ 2) (h₂ ^ 2)) / 2 ≤
      2 / 3 + E ^ 2 / 2).trans hhigh, hlow.trans (by linarith)⟩

private lemma meanOverlap_constHalfDensity_eq_zero :
    meanOverlap (overlapFunction constHalfDensity) = 0 :=
  meanOverlap_eq_zero_of_even fun x ↦ by
    rw [overlapFunction_constHalfDensity, overlapFunction_constHalfDensity, abs_neg]

/-- Concrete counterexample to the literal lower second-moment inequality when `h_1 < 0`: for
`f = constHalfDensity`, `N = 1`, `h_1 = -4`, and `h_2 = 0`, all literal hypotheses hold while
`2 / 3 + h_1^2 / 2 = 26 / 3 > 4 = L^3 ∑_{j=1}^1 j^2 (w_j + v_j)`. -/
theorem not_literal_momboundslem_lower :
    IsAdmissibleDensity constHalfDensity ∧ (0 : ℕ) < 1 ∧ (-4 : ℝ) ≤ (0 : ℝ) ∧
      (-4 : ℝ) ≤ meanOverlap (overlapFunction constHalfDensity) ∧
      meanOverlap (overlapFunction constHalfDensity) ≤ (0 : ℝ) ∧
      ¬ (2 / 3 + (-4 : ℝ) ^ 2 / 2 ≤ (stepLen 1) ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 1,
          (j : ℝ) ^ 2 * (posIntervalAvg (overlapFunction constHalfDensity) 1 j +
            negIntervalAvg (overlapFunction constHalfDensity) 1 j)) := by
  have hE := meanOverlap_constHalfDensity_eq_zero
  refine ⟨isAdmissibleDensity_constHalfDensity, by decide, by norm_num, by linarith, by linarith,
    ?_⟩
  have hmass := stepLen_mul_sum_pos_add_negIntervalAvg isAdmissibleDensity_constHalfDensity
    (N := 1) (by decide)
  have hL1 : stepLen 1 = 2 := by rw [stepLen_apply]; norm_num
  rw [Finset.Icc_self, Finset.sum_singleton, hL1] at hmass ⊢
  push_cast; linarith

/-- Concrete counterexample to the literal lower second-moment inequality with `[h_1, h_2]` inside
`[-1, 1]`: for `f = constHalfDensity`, `N = 20`, `h_1 = -1`, and `h_2 = 0`, all literal hypotheses
hold while `L^3 ∑_{j=1}^{20} j^2 (w_j + v_j) ≤ 16 / 15 < 7 / 6 = 2 / 3 + h_1^2 / 2`. -/
theorem not_literal_momboundslem_lower_unit_box :
    IsAdmissibleDensity constHalfDensity ∧ (0 : ℕ) < 20 ∧ (-1 : ℝ) ≤ (0 : ℝ) ∧
      (-1 : ℝ) ≤ meanOverlap (overlapFunction constHalfDensity) ∧
      meanOverlap (overlapFunction constHalfDensity) ≤ (0 : ℝ) ∧
      ¬ (2 / 3 + (-1 : ℝ) ^ 2 / 2 ≤ (stepLen 20) ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 20,
          (j : ℝ) ^ 2 * (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
            negIntervalAvg (overlapFunction constHalfDensity) 20 j)) := by
  have hf := isAdmissibleDensity_constHalfDensity
  have hN : (0 : ℕ) < 20 := by decide
  have hE := meanOverlap_constHalfDensity_eq_zero
  refine ⟨hf, hN, by norm_num, by linarith, by linarith, ?_⟩
  have hlow := (sq_moment_overlapFunction_interval_sandwich hf hN).1; rw [hE] at hlow
  have hmass := stepLen_mul_sum_pos_add_negIntervalAvg hf hN
  have hstep : ∑ j ∈ Finset.Icc (1 : ℕ) 20, (j : ℝ) ^ 2 *
        (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
          negIntervalAvg (overlapFunction constHalfDensity) 20 j) ≤
      ∑ j ∈ Finset.Icc (1 : ℕ) 20, (((j : ℝ) - 1) ^ 2 *
        (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
          negIntervalAvg (overlapFunction constHalfDensity) 20 j) +
        40 * (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
          negIntervalAvg (overlapFunction constHalfDensity) 20 j)) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hj20 : (j : ℝ) ≤ 20 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      nlinarith [posIntervalAvg_overlapFunction_nonneg hf 20 j,
        negIntervalAvg_overlapFunction_nonneg hf 20 j]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg (stepLen_nonneg 20) 3)
  have hforty : (stepLen 20) ^ 3 * (40 * ∑ j ∈ Finset.Icc (1 : ℕ) 20,
        (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
          negIntervalAvg (overlapFunction constHalfDensity) 20 j)) =
      (stepLen 20) ^ 2 * 40 * (stepLen 20 * ∑ j ∈ Finset.Icc (1 : ℕ) 20,
        (posIntervalAvg (overlapFunction constHalfDensity) 20 j +
          negIntervalAvg (overlapFunction constHalfDensity) 20 j)) := by ring
  rw [mul_add, hforty, hmass] at hmul
  have hL : stepLen 20 = 1 / 10 := by rw [stepLen_apply]; norm_num
  rw [hL] at hlow hmul ⊢; linarith

/-- Concrete counterexample to the literal upper second-moment inequality when `h_1 ≤ E(M) < 0`:
for `f = reflectDensity leftHalfIndicator`, `N = 4`, `h_1 = -1`, and `h_2 = 0`, all literal
hypotheses hold while `L^3 ∑_{j=1}^4 (j - 1)^2 (w_j + v_j) ≥ 3 / 4 > 2 / 3 = 2 / 3 + h_2^2 / 2`. -/
theorem not_literal_momboundslem_upper :
    IsAdmissibleDensity (reflectDensity leftHalfIndicator) ∧ (0 : ℕ) < 4 ∧ (-1 : ℝ) ≤ (0 : ℝ) ∧
      (-1 : ℝ) ≤ meanOverlap (overlapFunction (reflectDensity leftHalfIndicator)) ∧
      meanOverlap (overlapFunction (reflectDensity leftHalfIndicator)) ≤ (0 : ℝ) ∧
      ¬ ((stepLen 4) ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) - 1) ^ 2 *
          (posIntervalAvg (overlapFunction (reflectDensity leftHalfIndicator)) 4 j +
            negIntervalAvg (overlapFunction (reflectDensity leftHalfIndicator)) 4 j) ≤
        2 / 3 + (0 : ℝ) ^ 2 / 2) := by
  set f := reflectDensity leftHalfIndicator
  have hf : IsAdmissibleDensity f := isAdmissibleDensity_leftHalfIndicator.reflectDensity
  have hE : meanOverlap (overlapFunction f) = -1 := by
    rw [meanOverlap_reflectDensity, meanOverlap_leftHalfIndicator]
  refine ⟨hf, by decide, by norm_num, by linarith, by linarith, ?_⟩
  have hL : stepLen 4 = 1 / 2 := by rw [stepLen_apply]; norm_num
  have hv_int (j : ℕ) : (1 / 2 : ℝ) * negIntervalAvg (overlapFunction f) 4 j =
      ∫ x in (((j : ℝ) - 1) * (1 / 2))..((j : ℝ) * (1 / 2)),
        overlapFunction leftHalfIndicator x := by
    rw [← hL, negIntervalAvg_eq_integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [overlapFunction_reflectDensity, neg_neg]
  have h2sub {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      ∫ x in a..b, overlapFunction leftHalfIndicator x = 2 * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
    have heval : ∫ x in a..b, overlapFunction leftHalfIndicator x = ∫ x in a..b, (2 - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      rw [overlapFunction_leftHalfIndicator, ite_eq_right_iff.mpr fun hle ↦ by linarith [hx.1],
        abs_of_nonneg (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]; ring
    rw [heval, intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
      (continuous_id'.intervalIntegrable (μ := volume) a b), intervalIntegral.integral_const,
      integral_id, smul_eq_mul]; ring
  have hv2 : negIntervalAvg (overlapFunction f) 4 2 = 3 / 4 := by
    have h := hv_int 2
    rw [show (((2 : ℕ) : ℝ) - 1) * (1 / 2) = 1 / 2 by norm_num,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num] at h
    have heval : ∫ x in (1 / 2 : ℝ)..1, overlapFunction leftHalfIndicator x =
        ∫ x in (1 / 2 : ℝ)..1, x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [overlapFunction_leftHalfIndicator, ite_eq_right_iff.mpr fun hle ↦ by linarith [hx.1],
        abs_of_nonpos (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]; ring
    rw [heval, integral_id] at h; linarith
  have hv3 : negIntervalAvg (overlapFunction f) 4 3 = 3 / 4 := by
    have h := hv_int 3
    rw [show (((3 : ℕ) : ℝ) - 1) * (1 / 2) = 1 by norm_num,
      show ((3 : ℕ) : ℝ) * (1 / 2) = 3 / 2 by norm_num,
      h2sub (by norm_num) (by norm_num) (by norm_num)] at h; linarith
  have hv4 : negIntervalAvg (overlapFunction f) 4 4 = 1 / 4 := by
    have h := hv_int 4
    rw [show (((4 : ℕ) : ℝ) - 1) * (1 / 2) = 3 / 2 by norm_num,
      show ((4 : ℕ) : ℝ) * (1 / 2) = 2 by norm_num,
      h2sub (by norm_num) (by norm_num) (by norm_num)] at h; linarith
  have hsum_expand : ∑ j ∈ Finset.Icc (1 : ℕ) 4,
        ((j : ℝ) - 1) ^ 2 * (posIntervalAvg (overlapFunction f) 4 j +
          negIntervalAvg (overlapFunction f) 4 j) =
      (posIntervalAvg (overlapFunction f) 4 2 + negIntervalAvg (overlapFunction f) 4 2) +
        4 * (posIntervalAvg (overlapFunction f) 4 3 + negIntervalAvg (overlapFunction f) 4 3) +
        9 * (posIntervalAvg (overlapFunction f) 4 4 + negIntervalAvg (overlapFunction f) 4 4) := by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    push_cast; ring
  rw [hL, hsum_expand, hv2, hv3, hv4]
  linarith [posIntervalAvg_overlapFunction_nonneg hf 4 2,
    posIntervalAvg_overlapFunction_nonneg hf 4 3, posIntervalAvg_overlapFunction_nonneg hf 4 4]

/-! ### Simplified linear program for even overlap functions and weak duality -/

/-- Variable assignment `(Ω, w)` for the simplified linear program in the even-overlap setting. -/
@[ext]
structure SimpleLPPoint (N : ℕ) where
  /-- Objective upper-bound scalar `Ω`. -/
  omega : ℝ
  /-- Positive subinterval average variables `w_j` (`1 ≤ j ≤ N`). -/
  w : ℕ → ℝ

/-- Feasibility predicate for the simplified linear program with `N` subintervals and `R` even
cosine modes. -/
def IsSimpleLPFeasible (N R : ℕ) (p : SimpleLPPoint N) : Prop :=
  (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega) ∧
    ∑ j ∈ Finset.Icc 1 N, p.w j = (N : ℝ) / 4 ∧
    (∀ m ∈ Finset.Icc 1 R, ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j (2 * m) * p.w j ≤ 0) ∧
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * p.w j ≤ 1 / 3

/-- Definitional unfolding of `IsSimpleLPFeasible`. -/
theorem isSimpleLPFeasible_def (N R : ℕ) (p : SimpleLPPoint N) :
    IsSimpleLPFeasible N R p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega) ∧
        ∑ j ∈ Finset.Icc 1 N, p.w j = (N : ℝ) / 4 ∧
        (∀ m ∈ Finset.Icc 1 R, ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j (2 * m) * p.w j ≤ 0) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * p.w j ≤ 1 / 3 := by rfl

/-- Simp characterization of `IsSimpleLPFeasible`. -/
@[simp, grind =]
theorem isSimpleLPFeasible_iff (N R : ℕ) (p : SimpleLPPoint N) :
    IsSimpleLPFeasible N R p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega) ∧
        ∑ j ∈ Finset.Icc 1 N, p.w j = (N : ℝ) / 4 ∧
        (∀ m ∈ Finset.Icc 1 R, ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j (2 * m) * p.w j ≤ 0) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * p.w j ≤ 1 / 3 := by rfl

/-- Optimal value `Ω*` of the simplified linear program. -/
noncomputable def simpleLPOpt (N R : ℕ) : ℝ :=
  sInf {ω : ℝ | ∃ p : SimpleLPPoint N, IsSimpleLPFeasible N R p ∧ p.omega = ω}

/-- Definitional unfolding of `simpleLPOpt N R`. -/
theorem simpleLPOpt_def (N R : ℕ) :
    simpleLPOpt N R =
      sInf {ω : ℝ | ∃ p : SimpleLPPoint N, IsSimpleLPFeasible N R p ∧ p.omega = ω} := by rfl

/-- Every feasible point `p` of the simplified linear program with `0 < N` satisfies `1 / 4 ≤ Ω`. -/
theorem quarter_le_omega_of_isSimpleLPFeasible {N R : ℕ} (hN : 0 < N) {p : SimpleLPPoint N}
    (hp : IsSimpleLPFeasible N R p) : (1 / 4 : ℝ) ≤ p.omega := by
  have hsum : ∑ j ∈ Finset.Icc 1 N, p.w j ≤ ∑ _ ∈ Finset.Icc 1 N, p.omega :=
    Finset.sum_le_sum fun j hj ↦ (hp.1 j hj).2
  rw [hp.2.1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; nlinarith

/-- For `0 < N`, the set of feasible objective values of the simplified LP is bounded below. -/
theorem bddBelow_simpleLPOpt_set {N : ℕ} (hN : 0 < N) (R : ℕ) :
    BddBelow {ω : ℝ | ∃ p : SimpleLPPoint N, IsSimpleLPFeasible N R p ∧ p.omega = ω} :=
  ⟨1 / 4, by rintro _ ⟨p, hp, rfl⟩; exact quarter_le_omega_of_isSimpleLPFeasible hN hp⟩

/-- For `0 < N`, `simpleLPOpt N R ≤ p.omega` for every feasible point `p`. -/
theorem simpleLPOpt_le_omega_of_isSimpleLPFeasible {N R : ℕ} (hN : 0 < N)
    {p : SimpleLPPoint N} (hp : IsSimpleLPFeasible N R p) : simpleLPOpt N R ≤ p.omega :=
  csInf_le (bddBelow_simpleLPOpt_set hN R) ⟨p, hp, rfl⟩

/-- Weak-duality certificate for the simplified linear program: dual multipliers `μMass : ℝ`,
`μMom ≥ 0`, `μCos m ≥ 0`, and `μUpper j ≥ 0` with `∑_{j=1}^N μUpper j ≤ 1` satisfying the dual
inequalities certify `(N / 4) * μMass - (1 / 3) * μMom ≤ p.omega` for every feasible `p` with
`0 ≤ p.omega`. -/
theorem le_omega_of_isSimpleLPFeasible_dual {N R : ℕ} (μMass μMom : ℝ) (hMom : 0 ≤ μMom)
    (μCos : ℕ → ℝ) (hCos : ∀ m ∈ Finset.Icc 1 R, 0 ≤ μCos m)
    (μUpper : ℕ → ℝ) (hUpper_nonneg : ∀ j ∈ Finset.Icc 1 N, 0 ≤ μUpper j)
    (hUpper_sum : ∑ j ∈ Finset.Icc 1 N, μUpper j ≤ 1)
    (hDual : ∀ j ∈ Finset.Icc 1 N, μMass - μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2 -
      (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) ≤ μUpper j)
    {p : SimpleLPPoint N} (hp : IsSimpleLPFeasible N R p) (hω : 0 ≤ p.omega) :
    ((N : ℝ) / 4) * μMass - (1 / 3) * μMom ≤ p.omega := by
  have hpt : ∑ j ∈ Finset.Icc 1 N, (μMass - μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2 -
        (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m))) * p.w j ≤
      ∑ j ∈ Finset.Icc 1 N, μUpper j * p.omega :=
    Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_right (hDual j hj) (hp.1 j hj).1).trans
      (mul_le_mul_of_nonneg_left (hp.1 j hj).2 (hUpper_nonneg j hj))
  have hrhs : ∑ j ∈ Finset.Icc 1 N, μUpper j * p.omega ≤ p.omega := by
    rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right hUpper_sum hω).trans_eq (one_mul _)
  have hterm1 : ∑ j ∈ Finset.Icc 1 N, μMass * p.w j = ((N : ℝ) / 4) * μMass := by
    rw [← Finset.mul_sum, hp.2.1, mul_comm]
  have hterm2 : ∑ j ∈ Finset.Icc 1 N,
      (μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2) * p.w j ≤ (1 / 3) * μMom := by
    have heq : ∑ j ∈ Finset.Icc 1 N, (μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2) * p.w j =
        μMom * ((stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * p.w j) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; nlinarith [hp.2.2.2]
  have hterm3 : ∑ j ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) * p.w j ≤ 0 := by
    have hswap : ∑ j ∈ Finset.Icc 1 N,
          (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) * p.w j =
        ∑ m ∈ Finset.Icc 1 R,
          μCos m * (∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j (2 * m) * p.w j) := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
    exact Finset.sum_nonpos fun m hm ↦ mul_nonpos_of_nonneg_of_nonpos (hCos m hm) (hp.2.2.1 m hm)
  have hlhs_eq : ∑ j ∈ Finset.Icc 1 N, (μMass - μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2 -
        (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m))) * p.w j =
      (∑ j ∈ Finset.Icc 1 N, μMass * p.w j) -
        (∑ j ∈ Finset.Icc 1 N, (μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2) * p.w j) -
        (∑ j ∈ Finset.Icc 1 N,
          (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) * p.w j) := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- Weak-duality bound for the simplified LP when `0 < N` (`0 ≤ p.omega` automatic). -/
theorem le_omega_of_isSimpleLPFeasible_dual_of_pos {N R : ℕ} (hN : 0 < N)
    (μMass μMom : ℝ) (hMom : 0 ≤ μMom)
    (μCos : ℕ → ℝ) (hCos : ∀ m ∈ Finset.Icc 1 R, 0 ≤ μCos m)
    (μUpper : ℕ → ℝ) (hUpper_nonneg : ∀ j ∈ Finset.Icc 1 N, 0 ≤ μUpper j)
    (hUpper_sum : ∑ j ∈ Finset.Icc 1 N, μUpper j ≤ 1)
    (hDual : ∀ j ∈ Finset.Icc 1 N, μMass - μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2 -
      (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) ≤ μUpper j)
    {p : SimpleLPPoint N} (hp : IsSimpleLPFeasible N R p) :
    ((N : ℝ) / 4) * μMass - (1 / 3) * μMom ≤ p.omega :=
  le_omega_of_isSimpleLPFeasible_dual μMass μMom hMom μCos hCos μUpper hUpper_nonneg hUpper_sum
    hDual hp ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (quarter_le_omega_of_isSimpleLPFeasible hN hp))

/-- Weak-duality lower bound `(N / 4) * μMass - (1 / 3) * μMom ≤ simpleLPOpt N R` when `0 < N` and
at least one feasible point exists. -/
theorem le_simpleLPOpt_of_dual {N R : ℕ} (hN : 0 < N)
    (hne : ∃ p : SimpleLPPoint N, IsSimpleLPFeasible N R p)
    (μMass μMom : ℝ) (hMom : 0 ≤ μMom)
    (μCos : ℕ → ℝ) (hCos : ∀ m ∈ Finset.Icc 1 R, 0 ≤ μCos m)
    (μUpper : ℕ → ℝ) (hUpper_nonneg : ∀ j ∈ Finset.Icc 1 N, 0 ≤ μUpper j)
    (hUpper_sum : ∑ j ∈ Finset.Icc 1 N, μUpper j ≤ 1)
    (hDual : ∀ j ∈ Finset.Icc 1 N, μMass - μMom * (stepLen N) ^ 3 * ((j : ℝ) - 1) ^ 2 -
      (∑ m ∈ Finset.Icc 1 R, μCos m * lipschitzCosLower N j (2 * m)) ≤ μUpper j) :
    ((N : ℝ) / 4) * μMass - (1 / 3) * μMom ≤ simpleLPOpt N R := by
  obtain ⟨p₀, hp₀⟩ := hne; rw [simpleLPOpt_def]
  refine le_csInf ⟨p₀.omega, p₀, hp₀, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_omega_of_isSimpleLPFeasible_dual_of_pos hN μMass μMom hMom μCos hCos μUpper
    hUpper_nonneg hUpper_sum hDual hp

end Papers.arxiv_2201_05704
