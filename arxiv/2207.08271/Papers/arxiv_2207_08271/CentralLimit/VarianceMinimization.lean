module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08271.CentralLimit

import Mathlib.MeasureTheory.Function.Floor

/-!
# Optimal Replica Kernels, Variance Minimization, and Optimal Scaling for the IMC

Formalization of Section 4.6 (`lem:var:min:int:RV`, `eq:optimal:tildeR`, `eq:kappa:opt`) of
Charly Andral, Randal Douc, Hugo Marival, and Christian P. Robert, *The Importance Markov Chain*:
1. Optimal shifted-Bernoulli replica kernel `Papers.«arxiv-2207.08271».imcOptRepKernel` (`R₀^*(x, ·)
  =
   shiftedBernoulliNatMeasure (ϱ x)`), unbiasedness `isUnbiasedRepKernel_imcOptRepKernel`,
   acceptance probability `repAcceptProb_imcOptRepKernel`, and exact shifted remaining-replica
   kernel formulas `remRepKernel_imcOptRepKernel`, `remRepKernel_imcOptRepKernel_of_lt_one`, and
   `remRepKernel_imcOptRepKernel_of_one_le`.
2. Variance minimization `imcRepVarFunctional_imcOptRepKernel_le` and
   `imcAsympVar_imcOptRepKernel_le`, convex upper bound `imcAsympVar_imcOptRepKernel_le_upperBound`,
   optimal scaling factor `Papers.«arxiv-2207.08271».imcOptKappa` with the product-root bound
   `imcAsympVar_imcOptKappa_le`, and `[Nontrivial]` positive and negative witnesses on `Bool`.

## Main declarations

* `Papers.«arxiv-2207.08271».imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».isUnbiasedRepKernel_imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».repAcceptProb_imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel_of_lt_one`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel_of_one_le`.
* `Papers.«arxiv-2207.08271».imcFractRepVar`,
  `Papers.«arxiv-2207.08271».imcRepVarFunctional_imcOptRepKernel_le`,
  `Papers.«arxiv-2207.08271».imcRepVarFunctional_eq_imcFractRepVar_iff`,
  `Papers.«arxiv-2207.08271».imcAsympVar_imcOptRepKernel_le`,
  `Papers.«arxiv-2207.08271».imcVarUpperBound`,
  `Papers.«arxiv-2207.08271».imcAsympVar_imcOptRepKernel_le_upperBound`,
  `Papers.«arxiv-2207.08271».imcOptKappa`,
  `Papers.«arxiv-2207.08271».sqrt_le_imcVarUpperBound_and_eq_iff`,
  `Papers.«arxiv-2207.08271».imcAsympVar_imcOptKappa_le`.
* `Papers.«arxiv-2207.08271».exists_nontrivial_imcClt_bool`,
  `Papers.«arxiv-2207.08271».exists_not_hasImcPoissonHypothesis_bool`.

## Source correspondence

* `arxiv2_main.tex` (Section 4.6):
  * `\label{lem:var:min:int:RV}`: `imcRepVarFunctional_imcOptRepKernel_le`,
    `imcRepVarFunctional_eq_imcFractRepVar_iff`, `imcAsympVar_imcOptRepKernel_le`.
  * `\label{eq:optimal:tildeR}`: `imcOptRepKernel`, `repAcceptProb_imcOptRepKernel`,
    `remRepKernel_imcOptRepKernel`, `remRepKernel_imcOptRepKernel_of_lt_one`,
    `remRepKernel_imcOptRepKernel_of_one_le`.
  * `\label{eq:bound_var_kappa}`, `\label{eq:kappa:opt}`: `imcVarUpperBound`,
    `imcAsympVar_imcOptRepKernel_le_upperBound`, `imcOptKappa`,
    `sqrt_le_imcVarUpperBound_and_eq_iff`, `imcAsympVar_imcOptKappa_le`.

## Formalization notes

* Line 811 writes `R_opt(x, ·) = (1 - {ϱ_κ(x)}) δ_{⌊ϱ_κ(x)⌋} + {ϱ_κ(x)} δ_{(⌊ϱ_κ(x)⌋ - 1)^+}`,
  swapping the two Dirac locations when `ϱ_κ(x) ≥ 1`; repaired in
  `remRepKernel_imcOptRepKernel`, `remRepKernel_imcOptRepKernel_of_lt_one`, and
  `remRepKernel_imcOptRepKernel_of_one_le`.
-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 2. Optimal Shifted-Bernoulli Replica Kernel and Remaining-Replica Fiber -/

section OptRepKernel

variable {X : Type*} [MeasurableSpace X]

/-- Minimum-variance unbiased replica kernel `R_0^* = shiftedBernoulliNatKernel ϱ hϱ_m` for a
measurable importance weight `ϱ : X → ℝ`. -/
noncomputable def imcOptRepKernel (ϱ : X → ℝ) (hϱ_m : Measurable ϱ) : Kernel X ℕ :=
  shiftedBernoulliNatKernel ϱ hϱ_m

theorem imcOptRepKernel_def (ϱ : X → ℝ) (hϱ_m : Measurable ϱ) :
    imcOptRepKernel ϱ hϱ_m = shiftedBernoulliNatKernel ϱ hϱ_m := by rfl

@[simp, grind =]
theorem imcOptRepKernel_apply (ϱ : X → ℝ) (hϱ_m : Measurable ϱ) (x : X) :
    imcOptRepKernel ϱ hϱ_m x = shiftedBernoulliNatMeasure (ϱ x) := by rfl

instance instIsMarkovKernelImcOptRepKernel (ϱ : X → ℝ) (hϱ_m : Measurable ϱ) :
    IsMarkovKernel (imcOptRepKernel ϱ hϱ_m) := by
  rw [imcOptRepKernel_def]; infer_instance

/-- Whenever `0 ≤ ϱ x` for all `x`, `imcOptRepKernel ϱ hϱ_m` is an unbiased replica kernel for
`ϱ`. -/
theorem isUnbiasedRepKernel_imcOptRepKernel {ϱ : X → ℝ} (hϱ_m : Measurable ϱ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) : IsUnbiasedRepKernel (imcOptRepKernel ϱ hϱ_m) ϱ := by
  rw [isUnbiasedRepKernel_iff]
  exact ⟨inferInstance, hϱ_nn, fun x ↦ lintegral_natCast_shiftedBernoulliNatMeasure (hϱ_nn x)⟩

/-- Acceptance probability of `imcOptRepKernel ϱ hϱ_m` for nonnegative `ϱ`:
`repAcceptProb (imcOptRepKernel ϱ hϱ_m) x = min (ϱ x) 1`. -/
theorem repAcceptProb_imcOptRepKernel {ϱ : X → ℝ} (hϱ_m : Measurable ϱ)
    {x : X} (hx : 0 ≤ ϱ x) :
    repAcceptProb (imcOptRepKernel ϱ hϱ_m) x = min (ϱ x) 1 := by
  rw [repAcceptProb_eq_one_sub_zero, imcOptRepKernel_apply,
    shiftedBernoulliNatMeasure_real_singleton]
  rcases lt_or_ge (ϱ x) 1 with hlt | hge
  · have hfl_nat : ⌊ϱ x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
    have hfl_int : ⌊ϱ x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx, hlt⟩
    have hfr : Int.fract (ϱ x) = ϱ x := by rw [Int.fract, hfl_int, Int.cast_zero, sub_zero]
    rw [ite_eq_left hfl_nat.symm, hfr, sub_sub_cancel, min_eq_left hlt.le]
  · have hpos : 1 ≤ ⌊ϱ x⌋₊ := Nat.floor_pos.mpr hge
    rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, min_eq_right hge]

/-- Exact shifted remaining-replica fiber of `imcOptRepKernel ϱ hϱ_m` for `0 < ϱ x`: equals
`Measure.dirac 0` when `ϱ x < 1` and `shiftedBernoulliNatMeasure (ϱ x - 1)` when `1 ≤ ϱ x`. -/
theorem remRepKernel_imcOptRepKernel {ϱ : X → ℝ} (hϱ_m : Measurable ϱ) {x : X}
    (hx : 0 < ϱ x) :
    remRepKernel (imcOptRepKernel ϱ hϱ_m) x =
      if ϱ x < 1 then Measure.dirac 0 else shiftedBernoulliNatMeasure (ϱ x - 1) := by
  have hIci_ne : imcOptRepKernel ϱ hϱ_m x (Set.Ici 1) ≠ 0 := by
    intro h0
    have hae : (fun n : ℕ ↦ (n : ℝ≥0∞)) =ᵐ[shiftedBernoulliNatMeasure (ϱ x)] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun n (hn : (n : ℝ≥0∞) ≠ 0) ↦ ?_) h0
      exact mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr fun hz ↦ hn (by simp [hz]))
    have hlin := lintegral_natCast_shiftedBernoulliNatMeasure hx.le
    rw [lintegral_congr_ae hae, lintegral_const, zero_mul] at hlin
    exact hx.ne' (le_antisymm (ENNReal.ofReal_eq_zero.mp hlin.symm) hx.le)
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [remRepKernel_apply_singleton_of_ne_zero hIci_ne n,
    ← ofReal_repAcceptProb (imcOptRepKernel ϱ hϱ_m) x,
    repAcceptProb_imcOptRepKernel hϱ_m hx.le, imcOptRepKernel_apply]
  split_ifs with hlt
  · have hfl_nat : ⌊ϱ x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
    have hfl_int : ⌊ϱ x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le, hlt⟩
    have hfr : Int.fract (ϱ x) = ϱ x := by rw [Int.fract, hfl_int, Int.cast_zero, sub_zero]
    rw [min_eq_left hlt.le, shiftedBernoulliNatMeasure_singleton, hfl_nat]
    rcases n with _ | n
    · simp [hfr, ENNReal.div_self (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
    · simp
  · have hge : 1 ≤ ϱ x := not_lt.mp hlt
    have hfl_sub : ⌊ϱ x - 1⌋₊ + 1 = ⌊ϱ x⌋₊ := by
      have hsub_nn : 0 ≤ ϱ x - 1 := sub_nonneg.mpr hge
      have h1 : ((⌊ϱ x - 1⌋₊ + 1 : ℕ) : ℤ) = ⌊ϱ x⌋ := by
        rw [Nat.cast_add, Nat.cast_one, Int.natCast_floor_eq_floor hsub_nn, Int.floor_sub_one,
          sub_add_cancel]
      have h2 : (⌊ϱ x⌋₊ : ℤ) = ⌊ϱ x⌋ := Int.natCast_floor_eq_floor hx.le
      exact_mod_cast h1.trans h2.symm
    have hfr_sub : Int.fract (ϱ x - 1) = Int.fract (ϱ x) := by simp
    rw [min_eq_right hge, ENNReal.ofReal_one, div_one, shiftedBernoulliNatMeasure_singleton,
      shiftedBernoulliNatMeasure_singleton, ← hfl_sub, hfr_sub]
    by_cases hn0 : n = ⌊ϱ x - 1⌋₊
    · subst hn0; simp
    · have hn0' : n + 1 ≠ ⌊ϱ x - 1⌋₊ + 1 := by omega
      rw [ite_eq_right hn0', ite_eq_right hn0]
      by_cases hn1 : n = ⌊ϱ x - 1⌋₊ + 1
      · subst hn1; simp
      · have hn1' : n + 1 ≠ ⌊ϱ x - 1⌋₊ + 1 + 1 := by omega
        rw [ite_eq_right hn1', ite_eq_right hn1]

theorem remRepKernel_imcOptRepKernel_of_lt_one {ϱ : X → ℝ} (hϱ_m : Measurable ϱ) {x : X}
    (hx₀ : 0 < ϱ x) (hx₁ : ϱ x < 1) :
    remRepKernel (imcOptRepKernel ϱ hϱ_m) x = Measure.dirac 0 := by
  rw [remRepKernel_imcOptRepKernel hϱ_m hx₀, ite_eq_left hx₁]

theorem remRepKernel_imcOptRepKernel_of_one_le {ϱ : X → ℝ} (hϱ_m : Measurable ϱ) {x : X}
    (hx₁ : 1 ≤ ϱ x) :
    remRepKernel (imcOptRepKernel ϱ hϱ_m) x = shiftedBernoulliNatMeasure (ϱ x - 1) := by
  rw [remRepKernel_imcOptRepKernel hϱ_m (zero_lt_one.trans_le hx₁), ite_eq_right (not_lt.mpr hx₁)]

end OptRepKernel

/-! ### 3. Variance Minimization and Optimal Scaling Factor `κ` -/

section VarianceMinimization

variable {X : Type*} [MeasurableSpace X]

/-- Fractional replica-variance profile `∫ x, h₀(x)^2 * fract(ϱ x) * (1 - fract(ϱ x)) ∂π₀`. -/
noncomputable def imcFractRepVar (π₀ : Measure X) (ϱ h₀ : X → ℝ) : ℝ :=
  ∫ x, h₀ x ^ 2 * (Int.fract (ϱ x) * (1 - Int.fract (ϱ x))) ∂π₀

theorem imcFractRepVar_def (π₀ : Measure X) (ϱ h₀ : X → ℝ) :
    imcFractRepVar π₀ ϱ h₀ =
      ∫ x, h₀ x ^ 2 * (Int.fract (ϱ x) * (1 - Int.fract (ϱ x))) ∂π₀ := by rfl

/-- Evaluation of `imcRepVarFunctional` at `imcOptRepKernel`: equals `imcFractRepVar π₀ ϱ h₀`. -/
@[simp, grind =]
theorem imcRepVarFunctional_imcOptRepKernel (π₀ : Measure X) {ϱ : X → ℝ} (hϱ_m : Measurable ϱ)
    (h₀ : X → ℝ) :
    imcRepVarFunctional π₀ (imcOptRepKernel ϱ hϱ_m) h₀ = imcFractRepVar π₀ ϱ h₀ := by
  rw [imcRepVarFunctional_def, imcFractRepVar_def]
  congr 1; ext x; rw [imcOptRepKernel_apply, variance_natCast_shiftedBernoulliNatMeasure]

/-- Global `1 / 4` upper bound on `imcFractRepVar`: for integrable `h₀^2`,
`imcFractRepVar π₀ ϱ h₀ ≤ (1 / 4) * ∫ x, h₀ x ^ 2 ∂π₀`. -/
theorem imcFractRepVar_le_one_fourth_mul (π₀ : Measure X) (ϱ : X → ℝ) {h₀ : X → ℝ}
    (hh₀_sq : Integrable (fun x ↦ h₀ x ^ 2) π₀) :
    imcFractRepVar π₀ ϱ h₀ ≤ (1 / 4) * ∫ x, h₀ x ^ 2 ∂π₀ := by
  rw [imcFractRepVar_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _)
    (fract_mul_one_sub_fract_nonneg (ϱ x))) (hh₀_sq.const_mul (1 / 4)) (ae_of_all _ fun x ↦ ?_)
  have := mul_le_mul_of_nonneg_left (fract_mul_one_sub_fract_le_one_fourth (ϱ x)) (sq_nonneg (h₀ x))
  linarith

/-- Helper: under `IsUnbiasedRepKernel R₀ ϱ`, every fiber `R₀ x` has Bochner mean `ϱ x`. -/
private lemma integral_natCast_of_unbiased {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) (x : X) :
    ∫ n : ℕ, (n : ℝ) ∂(R₀ x) = ϱ x := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    Measurable.of_discrete.aestronglyMeasurable]
  have hcast : (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) = fun n : ℕ ↦ (n : ℝ≥0∞) := by
    ext n; exact ENNReal.ofReal_natCast n
  rw [hcast, hunb.lintegral_eq x, ENNReal.toReal_ofReal (hunb.nonneg x)]

/-- **Variance minimization over unbiased replica kernels**: for any unbiased replica kernel `R₀`
for `ϱ` satisfying `Integrable (fun x ↦ h₀ x ^ 2 * Var[n; R₀ x]) π₀` and the non-degenerate fiber
`L²` guard `∀ᵐ x ∂π₀, h₀ x ≠ 0 → MemLp (fun n ↦ (n : ℝ)) 2 (R₀ x)`,
`imcRepVarFunctional π₀ (imcOptRepKernel ϱ hϱ_m) h₀ ≤ imcRepVarFunctional π₀ R₀ h₀`. -/
theorem imcRepVarFunctional_imcOptRepKernel_le {π₀ : Measure X} {ϱ : X → ℝ}
    (hϱ_m : Measurable ϱ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) {h₀ : X → ℝ}
    (hh₀ : Measurable h₀)
    (hint : Integrable (fun x ↦ h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) π₀)
    (hlp : ∀ᵐ x ∂π₀, h₀ x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R₀ x)) :
    imcRepVarFunctional π₀ (imcOptRepKernel ϱ hϱ_m) h₀ ≤ imcRepVarFunctional π₀ R₀ h₀ := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hae_le : ∀ᵐ x ∂π₀,
      h₀ x ^ 2 * (Int.fract (ϱ x) * (1 - Int.fract (ϱ x))) ≤
        h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) := by
    filter_upwards [hlp] with x hx
    by_cases h0 : h₀ x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left
        (fract_mul_one_sub_le_variance_natCast_of_integral_eq (hx h0)
          (integral_natCast_of_unbiased hunb x))
        (sq_nonneg _)
  have hint_fr : Integrable (fun x ↦ h₀ x ^ 2 * (Int.fract (ϱ x) * (1 - Int.fract (ϱ x)))) π₀ :=
    hint.mono' ((hh₀.pow_const 2).mul ((measurable_fract.comp hϱ_m).mul
      (measurable_const.sub (measurable_fract.comp hϱ_m)))).aestronglyMeasurable
      (hae_le.mono fun x hle ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (fract_mul_one_sub_fract_nonneg (ϱ x)))]
        exact hle)
  rw [imcRepVarFunctional_imcOptRepKernel, imcFractRepVar_def, imcRepVarFunctional_def]
  exact integral_mono_ae hint_fr hint hae_le

/-- Characterization of equality in `imcRepVarFunctional_imcOptRepKernel_le`: equality holds iff
`R₀ x = shiftedBernoulliNatMeasure (ϱ x)` for `π₀`-a.e. `x` with `h₀ x ≠ 0`. -/
theorem imcRepVarFunctional_eq_imcFractRepVar_iff {π₀ : Measure X} {ϱ : X → ℝ}
    (hϱ_m : Measurable ϱ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) {h₀ : X → ℝ}
    (hh₀ : Measurable h₀)
    (hint : Integrable (fun x ↦ h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) π₀)
    (hlp : ∀ᵐ x ∂π₀, h₀ x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R₀ x)) :
    imcRepVarFunctional π₀ R₀ h₀ = imcFractRepVar π₀ ϱ h₀ ↔
      ∀ᵐ x ∂π₀, h₀ x ≠ 0 → R₀ x = shiftedBernoulliNatMeasure (ϱ x) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let g₁ : X → ℝ := fun x ↦ h₀ x ^ 2 * (Int.fract (ϱ x) * (1 - Int.fract (ϱ x)))
  let g₂ : X → ℝ := fun x ↦ h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)
  have hae_le : g₁ ≤ᵐ[π₀] g₂ := hlp.mono fun x hx ↦ by
    by_cases h0 : h₀ x = 0
    · simp [g₁, g₂, h0]
    · exact mul_le_mul_of_nonneg_left
        (fract_mul_one_sub_le_variance_natCast_of_integral_eq (hx h0)
          (integral_natCast_of_unbiased hunb x))
        (sq_nonneg _)
  have hint_fr : Integrable g₁ π₀ :=
    hint.mono' ((hh₀.pow_const 2).mul ((measurable_fract.comp hϱ_m).mul
      (measurable_const.sub (measurable_fract.comp hϱ_m)))).aestronglyMeasurable
      (hae_le.mono fun x hle ↦ by
        dsimp only [g₁]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (fract_mul_one_sub_fract_nonneg (ϱ x)))]
        exact hle)
  have hsub_int : Integrable (g₂ - g₁) π₀ := hint.sub hint_fr
  have hsub_nn : 0 ≤ᵐ[π₀] g₂ - g₁ := hae_le.mono fun x hx ↦ sub_nonneg.mpr hx
  rw [imcRepVarFunctional_def, imcFractRepVar_def, ← sub_eq_zero, ← integral_sub hint hint_fr]
  change (∫ x, (g₂ - g₁) x ∂π₀ = 0) ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int]
  constructor
  · intro hae_eq
    filter_upwards [hae_eq, hlp] with x hx hxlp h0
    have hvar_eq : variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) =
        Int.fract (ϱ x) * (1 - Int.fract (ϱ x)) := by
      have : h₀ x ^ 2 ≠ 0 := pow_ne_zero 2 h0
      have hsub0 : g₂ x - g₁ x = 0 := hx
      dsimp only [g₁, g₂] at hsub0
      exact mul_left_cancel₀ this (sub_eq_zero.mp hsub0)
    have hmap := (variance_natCast_eq_fract_mul_one_sub_iff_map_eq (hxlp h0)
      (integral_natCast_of_unbiased hunb x)).mp hvar_eq
    simpa using hmap
  · intro hae_opt
    filter_upwards [hae_opt] with x hx
    dsimp only [Pi.zero_apply, Pi.sub_apply, g₁, g₂]
    by_cases h0 : h₀ x = 0
    · simp [h0]
    · rw [hx h0, variance_natCast_shiftedBernoulliNatMeasure, sub_self]

/-- **Asymptotic variance optimality of `imcOptRepKernel`**: whenever `R₀` satisfies the unbiased
second-moment Poisson bounds (`Integrable (fun x ↦ h₀ x ^ 2 * Var[n; R₀ x]) π₀` and
`∀ᵐ x ∂π₀, h₀ x ≠ 0 → MemLp (fun n ↦ (n : ℝ)) 2 (R₀ x)`), replacing `R₀` by
`imcOptRepKernel ϱ hϱ_m` reduces or preserves `imcAsympVar`. -/
theorem imcAsympVar_imcOptRepKernel_le {π π₀ : Measure X} {κ : ℝ} (hκ : 0 < κ)
    {ϱ : X → ℝ} (hϱ_m : Measurable ϱ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {h H : X → ℝ} (hh : Measurable h)
    (hvar_int : Integrable (fun x ↦ imcCenteredObs π h x ^ 2 *
      variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) π₀)
    (hlp_ae : ∀ᵐ x ∂π₀, imcCenteredObs π h x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R₀ x)) :
    imcAsympVar π π₀ (imcOptRepKernel ϱ hϱ_m) κ h H ≤ imcAsympVar π π₀ R₀ κ h H := by
  have hle := imcRepVarFunctional_imcOptRepKernel_le hϱ_m hunb
    (measurable_imcCenteredObs π hh) hvar_int hlp_ae
  rw [imcAsympVar_def, imcAsympVar_def]
  gcongr

/-- Explicit upper bound `κ * V_inst + (4 * κ)⁻¹ * ∫ h₀^2 ∂π₀` on the IMC asymptotic variance at
the optimal shifted-Bernoulli replica kernel `imcOptRepKernel`. -/
noncomputable def imcVarUpperBound (π π₀ : Measure X) (κ : ℝ) (h H : X → ℝ) : ℝ :=
  κ * imcInstAsympVar π π₀ h H + (4 * κ)⁻¹ * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀

theorem imcVarUpperBound_def (π π₀ : Measure X) (κ : ℝ) (h H : X → ℝ) :
    imcVarUpperBound π π₀ κ h H =
      κ * imcInstAsympVar π π₀ h H + (4 * κ)⁻¹ * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀ := by rfl

/-- Bound `imcAsympVar π π₀ (imcOptRepKernel ϱ hϱ_m) κ h H ≤ imcVarUpperBound π π₀ κ h H` for
`κ > 0` whenever `imcCenteredObs π h ∈ L²(π₀)`. -/
theorem imcAsympVar_imcOptRepKernel_le_upperBound {π π₀ : Measure X} {κ : ℝ} (hκ : 0 < κ)
    {ϱ : X → ℝ} (hϱ_m : Measurable ϱ) {h H : X → ℝ}
    (hh₀_sq : Integrable (fun x ↦ imcCenteredObs π h x ^ 2) π₀) :
    imcAsympVar π π₀ (imcOptRepKernel ϱ hϱ_m) κ h H ≤ imcVarUpperBound π π₀ κ h H := by
  rw [imcAsympVar_def, imcRepVarFunctional_imcOptRepKernel, imcVarUpperBound_def]
  have hle := imcFractRepVar_le_one_fourth_mul π₀ ϱ hh₀_sq
  have hdiv := div_le_div_of_nonneg_right hle hκ.le
  rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc,
    show κ⁻¹ * (1 / 4 : ℝ) = (4 * κ)⁻¹ by field_simp [hκ.ne']] at hdiv
  linarith

/-- Optimal scaling factor `κ^*(h) = (1 / 2) * √((∫ x, h₀(x)^2 ∂π₀) / V_inst)` minimizing the
convex upper bound `κ ↦ κ * V_inst + (4 * κ)⁻¹ * ∫ x, h₀(x)^2 ∂π₀`. -/
noncomputable def imcOptKappa (π π₀ : Measure X) (h H : X → ℝ) : ℝ :=
  (1 / 2) * √((∫ x, imcCenteredObs π h x ^ 2 ∂π₀) / imcInstAsympVar π π₀ h H)

theorem imcOptKappa_def (π π₀ : Measure X) (h H : X → ℝ) :
    imcOptKappa π π₀ h H =
      (1 / 2) * √((∫ x, imcCenteredObs π h x ^ 2 ∂π₀) / imcInstAsympVar π π₀ h H) := by rfl

/-- Exact AM–GM optimization of `imcVarUpperBound`: for `V_inst > 0`, `A = ∫ h₀^2 ∂π₀ > 0`, and
every `κ > 0`, `√(V_inst * A) ≤ imcVarUpperBound π π₀ κ h H`, with equality if and only if
`κ = imcOptKappa π π₀ h H`. -/
theorem sqrt_le_imcVarUpperBound_and_eq_iff {π π₀ : Measure X} {h H : X → ℝ}
    (hV : 0 < imcInstAsympVar π π₀ h H)
    (hA : 0 < ∫ x, imcCenteredObs π h x ^ 2 ∂π₀) {κ : ℝ} (hκ : 0 < κ) :
    √(imcInstAsympVar π π₀ h H * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀) ≤
        imcVarUpperBound π π₀ κ h H ∧
      (imcVarUpperBound π π₀ κ h H =
        √(imcInstAsympVar π π₀ h H * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀) ↔
          κ = imcOptKappa π π₀ h H) := by
  let V := imcInstAsympVar π π₀ h H
  let A := ∫ x, imcCenteredObs π h x ^ 2 ∂π₀
  have hident : (κ * V + (4 * κ)⁻¹ * A) - √(V * A) =
      κ⁻¹ * (κ * √V - (1 / 2) * √A) ^ 2 := by
    have hsqV : √V ^ 2 = V := Real.sq_sqrt hV.le
    have hsqA : √A ^ 2 = A := Real.sq_sqrt hA.le
    have hmul : √(V * A) = √V * √A := Real.sqrt_mul hV.le A
    have h_ex : κ⁻¹ * (κ * √V - 1 / 2 * √A) ^ 2 =
        κ * √V ^ 2 + (4 * κ)⁻¹ * √A ^ 2 - √V * √A := by field_simp [hκ.ne']; ring
    rw [hmul, h_ex, hsqV, hsqA]
  have hub_eq : imcVarUpperBound π π₀ κ h H = κ * V + (4 * κ)⁻¹ * A := rfl
  have hopt_eq : imcOptKappa π π₀ h H = (1 / 2) * (√A / √V) := by
    rw [imcOptKappa_def, Real.sqrt_div hA.le]
  rw [hub_eq, hopt_eq]
  refine ⟨by
    have h0 := mul_nonneg (inv_nonneg.mpr hκ.le) (sq_nonneg (κ * √V - (1 / 2) * √A))
    linarith, ?_⟩
  rw [← sub_eq_zero, hident, mul_eq_zero, or_iff_right (inv_ne_zero hκ.ne'), sq_eq_zero_iff,
    sub_eq_zero]
  have hsqrtV : √V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  constructor
  · intro h1; rw [← mul_inv_cancel_right₀ hsqrtV κ, h1]; ring
  · intro h2; rw [h2]; field_simp [hsqrtV]

/-- At `κ = imcOptKappa π π₀ h H`, the IMC asymptotic variance under `imcOptRepKernel` is bounded
above by `√(imcInstAsympVar π π₀ h H * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀)`. -/
theorem imcAsympVar_imcOptKappa_le {π π₀ : Measure X} {ϱ : X → ℝ} (hϱ_m : Measurable ϱ)
    {h H : X → ℝ} (hV : 0 < imcInstAsympVar π π₀ h H)
    (hA : 0 < ∫ x, imcCenteredObs π h x ^ 2 ∂π₀)
    (hh₀_sq : Integrable (fun x ↦ imcCenteredObs π h x ^ 2) π₀) :
    imcAsympVar π π₀ (imcOptRepKernel ϱ hϱ_m) (imcOptKappa π π₀ h H) h H ≤
      √(imcInstAsympVar π π₀ h H * ∫ x, imcCenteredObs π h x ^ 2 ∂π₀) := by
  have hκ_pos : 0 < imcOptKappa π π₀ h H := by
    rw [imcOptKappa_def]; positivity
  have h1 := imcAsympVar_imcOptRepKernel_le_upperBound (H := H) hκ_pos hϱ_m hh₀_sq
  have h2 := (sqrt_le_imcVarUpperBound_and_eq_iff hV hA hκ_pos).2.mpr rfl
  linarith

end VarianceMinimization

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses on `Bool` -/

section Witnesses

private noncomputable def witnessBoolPi : Measure Bool :=
  ENNReal.ofReal (1 / 4) • Measure.dirac false + ENNReal.ofReal (3 / 4) • Measure.dirac true

private noncomputable def witnessBoolPi0 : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private instance : IsProbabilityMeasure witnessBoolPi :=
  ⟨by
    simp only [witnessBoolPi, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private instance : IsProbabilityMeasure witnessBoolPi0 :=
  ⟨by
    simp only [witnessBoolPi0, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private noncomputable def witnessBoolQ : Kernel Bool Bool := Kernel.const Bool witnessBoolPi0

private instance : IsMarkovKernel witnessBoolQ :=
  ⟨fun _ ↦ by dsimp [witnessBoolQ]; infer_instance⟩

private noncomputable def witnessRho : Bool → ℝ
  | false => 1 / 2
  | true => 3 / 2

private noncomputable def witnessBoolObs : Bool → ℝ
  | false => 0
  | true => 1

private noncomputable def witnessH : Bool → ℝ
  | false => -3 / 8
  | true => 3 / 8

private lemma witnessPi_abs_witnessPi0 : witnessBoolPi ≪ witnessBoolPi0 :=
  Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    simp only [witnessBoolPi0, add_apply, smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hs0
    have hf : Measure.dirac false s = 0 := hs0.1.resolve_left (by norm_num)
    have ht : Measure.dirac true s = 0 := hs0.2.resolve_left (by norm_num)
    simp [witnessBoolPi, hf, ht]

private lemma witnessRho_ae_eq :
    witnessRho =ᵐ[witnessBoolPi0] imcWeight witnessBoolPi witnessBoolPi0 1 := by
  have hwd :
      witnessBoolPi0.withDensity (fun b ↦ ENNReal.ofReal (witnessRho b)) = witnessBoolPi := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton]
    cases b
    · have h_f : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
      have h_t : Measure.dirac true ({false} : Set Bool) = 0 := by simp
      simp only [witnessRho, witnessBoolPi, witnessBoolPi0, add_apply, smul_apply, h_f, h_t,
        smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · have h_f : Measure.dirac false ({true} : Set Bool) = 0 := by simp
      have h_t : Measure.dirac true ({true} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
      simp only [witnessRho, witnessBoolPi, witnessBoolPi0, add_apply, smul_apply, h_f, h_t,
        smul_eq_mul, mul_one, mul_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hrn := witnessBoolPi0.rnDeriv_withDensity (f := fun b ↦ ENNReal.ofReal (witnessRho b))
    Measurable.of_discrete
  rw [hwd] at hrn
  filter_upwards [hrn] with b hb
  rw [imcWeight_one, hb, ENNReal.toReal_ofReal (by cases b <;> norm_num [witnessRho])]

private lemma integral_witnessPi (f : Bool → ℝ) :
    ∫ b, f b ∂witnessBoolPi = (1 / 4) * f false + (3 / 4) * f true := by
  have hf_fin : IsFiniteMeasure (ENNReal.ofReal (1 / 4) • Measure.dirac false) := ⟨by simp⟩
  have ht_fin : IsFiniteMeasure (ENNReal.ofReal (3 / 4) • Measure.dirac true) := ⟨by simp⟩
  rw [witnessBoolPi, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]

private lemma integral_witnessPi0 (f : Bool → ℝ) :
    ∫ b, f b ∂witnessBoolPi0 = (1 / 2) * f false + (1 / 2) * f true := by
  have hf_fin : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac false) := ⟨by simp⟩
  have ht_fin : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac true) := ⟨by simp⟩
  rw [witnessBoolPi0, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]

/-- **Positive witness on `Bool`**: target and instrumental laws `π ≠ π₀` (`π ≪ π₀`), i.i.d.
kernel `Q`, nonconstant observable `h` with Poisson solution `H`, optimal shifted-Bernoulli
replica kernel `R₀^*` and suboptimal replica kernel `R₀^sub` for `ϱ = dπ/dπ₀`, satisfying
`HasImcPoissonHypothesis` and strict variance reduction `7 / 32 < 9 / 32`. -/
theorem exists_nontrivial_imcClt_bool :
    ∃ (π π₀ : Measure Bool) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (ϱ h H : Bool → ℝ)
      (R₀_opt R₀_sub : Kernel Bool ℕ),
      π ≠ π₀ ∧ π ≪ π₀ ∧ (ϱ =ᵐ[π₀] imcWeight π π₀ 1) ∧
      IsUnbiasedRepKernel R₀_opt ϱ ∧ IsUnbiasedRepKernel R₀_sub ϱ ∧
      Q.Invariant π₀ ∧ Q.HasUniversalSLLN π₀ ∧
      HasImcPoissonHypothesis Q R₀_opt π π₀ h H ∧
      HasImcPoissonHypothesis Q R₀_sub π π₀ h H ∧
      imcAsympVar π π₀ R₀_opt 1 h H = 7 / 32 ∧
      imcAsympVar π π₀ R₀_opt 1 h H < imcAsympVar π π₀ R₀_sub 1 h H := by
  let R_opt : Kernel Bool ℕ := imcOptRepKernel witnessRho Measurable.of_discrete
  let μ_sub_true : Measure ℕ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 3
  have hμ_sub_prob : IsProbabilityMeasure μ_sub_true :=
    ⟨by
      simp only [μ_sub_true, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
        indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let R_sub : Kernel Bool ℕ :=
    { toFun := fun b ↦ if b then μ_sub_true else shiftedBernoulliNatMeasure (1 / 2)
      measurable' := Measurable.of_discrete }
  have hR_sub_mk : IsMarkovKernel R_sub :=
    ⟨fun b ↦ by
      cases b
      · change IsProbabilityMeasure (shiftedBernoulliNatMeasure (1 / 2)); infer_instance
      · exact hμ_sub_prob⟩
  have hunb_opt : IsUnbiasedRepKernel R_opt witnessRho :=
    isUnbiasedRepKernel_imcOptRepKernel Measurable.of_discrete
      fun b ↦ by cases b <;> norm_num [witnessRho]
  have hunb_sub : IsUnbiasedRepKernel R_sub witnessRho := by
    rw [isUnbiasedRepKernel_iff]
    refine ⟨hR_sub_mk, fun b ↦ by cases b <;> norm_num [witnessRho], fun b ↦ ?_⟩
    cases b
    · exact lintegral_natCast_shiftedBernoulliNatMeasure (by norm_num)
    · change ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ_sub_true = ENNReal.ofReal (3 / 2)
      dsimp only [μ_sub_true]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul, Nat.cast_zero, mul_zero,
        zero_add]
      have h3 : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
      rw [h3, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hQ_inv : witnessBoolQ.Invariant witnessBoolPi0 := by
    change witnessBoolPi0.bind witnessBoolQ = witnessBoolPi0
    ext s hs; rw [Measure.bind_apply hs witnessBoolQ.aemeasurable]
    simp only [witnessBoolQ, Kernel.const_apply, lintegral_const, measure_univ, mul_one]
  have hQ_const : witnessBoolQ.HasConstBoundedHarmonic := by
    rw [Kernel.hasConstBoundedHarmonic_iff]
    intro f hf
    refine ⟨∫ y, f y ∂witnessBoolPi0, fun b ↦ ?_⟩
    simpa [witnessBoolQ] using (hf.integral_eq b).symm
  have hQ_lln : witnessBoolQ.HasUniversalSLLN witnessBoolPi0 :=
    hQ_inv.hasUniversalSLLN_iff_hasConstBoundedHarmonic.mpr hQ_const
  have hh_mean : ∫ b, witnessBoolObs b ∂witnessBoolPi = 3 / 4 := by
    rw [integral_witnessPi]; norm_num [witnessBoolObs]
  have hh0_false : imcCenteredObs witnessBoolPi witnessBoolObs false = -3 / 4 := by
    rw [imcCenteredObs_apply, hh_mean]; norm_num [witnessBoolObs]
  have hh0_true : imcCenteredObs witnessBoolPi witnessBoolObs true = 1 / 4 := by
    rw [imcCenteredObs_apply, hh_mean]; norm_num [witnessBoolObs]
  have hH_mean : ∫ b, witnessH b ∂witnessBoolPi0 = 0 := by
    rw [integral_witnessPi0]; norm_num [witnessH]
  have hpt_ae : ∀ᵐ x ∂witnessBoolPi0, imcWeight witnessBoolPi witnessBoolPi0 1 x = witnessRho x :=
    witnessRho_ae_eq.symm
  have hf_eq : imcWeight witnessBoolPi witnessBoolPi0 1 false = 1 / 2 := by
    by_contra hne
    have h0 : witnessBoolPi0 {false} = 0 :=
      measure_mono_null (fun b hb ↦ by subst hb; exact hne) (ae_iff.mp hpt_ae)
    have h_f : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
    have h_t : Measure.dirac true ({false} : Set Bool) = 0 := by simp
    simp only [witnessBoolPi0, add_apply, smul_apply, h_f, h_t, smul_eq_mul, mul_one, mul_zero,
      add_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have ht_eq : imcWeight witnessBoolPi witnessBoolPi0 1 true = 3 / 2 := by
    by_contra hne
    have h0 : witnessBoolPi0 {true} = 0 :=
      measure_mono_null (fun b hb ↦ by subst hb; exact hne) (ae_iff.mp hpt_ae)
    have h_f : Measure.dirac false ({true} : Set Bool) = 0 := by simp
    have h_t : Measure.dirac true ({true} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
    simp only [witnessBoolPi0, add_apply, smul_apply, h_f, h_t, smul_eq_mul, mul_one, mul_zero,
      zero_add, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hpoiss_pt : ∀ x, witnessH x - ∫ y, witnessH y ∂witnessBoolQ x =
      imcWeight witnessBoolPi witnessBoolPi0 1 x *
        imcCenteredObs witnessBoolPi witnessBoolObs x := by
    intro b; simp only [witnessBoolQ, Kernel.const_apply, hH_mean, sub_zero]
    cases b
    · rw [hf_eq, hh0_false]; norm_num [witnessH]
    · rw [ht_eq, hh0_true]; norm_num [witnessH]
  have hfin_opt : ∫⁻ p : Bool × ℕ,
      ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs witnessBoolPi witnessBoolObs p.1) ^ 2)
        ∂(imcInstAugMeasure witnessBoolPi0 R_opt) < ⊤ := by
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd Measurable.of_discrete, lintegral_fintype]
    refine ENNReal.sum_lt_top.mpr fun b _ ↦
      ENNReal.mul_lt_top ?_ (measure_lt_top witnessBoolPi0 {b})
    dsimp only [R_opt]; rw [imcOptRepKernel_apply, lintegral_shiftedBernoulliNatMeasure]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hfin_sub : ∫⁻ p : Bool × ℕ,
      ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs witnessBoolPi witnessBoolObs p.1) ^ 2)
        ∂(imcInstAugMeasure witnessBoolPi0 R_sub) < ⊤ := by
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd Measurable.of_discrete, lintegral_fintype]
    refine ENNReal.sum_lt_top.mpr fun b _ ↦
      ENNReal.mul_lt_top ?_ (measure_lt_top witnessBoolPi0 {b})
    cases b
    · change ∫⁻ n : ℕ, ENNReal.ofReal _ ∂shiftedBernoulliNatMeasure (1 / 2) < ⊤
      rw [lintegral_shiftedBernoulliNatMeasure]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    · change ∫⁻ n : ℕ, ENNReal.ofReal _ ∂μ_sub_true < ⊤
      dsimp only [μ_sub_true]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hmemLp_b : MemLp witnessH 2 witnessBoolPi0 :=
    memLp_of_bounded (a := -1) (b := 1)
      (ae_of_all _ fun b ↦ by cases b <;> constructor <;> norm_num [witnessH])
      Measurable.of_discrete.aestronglyMeasurable 2
  have hpoiss_opt : HasImcPoissonHypothesis witnessBoolQ R_opt witnessBoolPi witnessBoolPi0
      witnessBoolObs witnessH := by
    rw [hasImcPoissonHypothesis_iff]
    exact ⟨Measurable.of_discrete, Integrable.of_finite, Measurable.of_discrete,
      hmemLp_b, fun _ ↦ Integrable.of_finite, hpoiss_pt, hfin_opt⟩
  have hpoiss_sub : HasImcPoissonHypothesis witnessBoolQ R_sub witnessBoolPi witnessBoolPi0
      witnessBoolObs witnessH := by
    rw [hasImcPoissonHypothesis_iff]
    exact ⟨Measurable.of_discrete, Integrable.of_finite, Measurable.of_discrete,
      hmemLp_b, fun _ ↦ Integrable.of_finite, hpoiss_pt, hfin_sub⟩
  have hinst_var :
      imcInstAsympVar witnessBoolPi witnessBoolPi0 witnessBoolObs witnessH = 9 / 64 := by
    rw [imcInstAsympVar_def, integral_witnessPi0, integral_witnessPi0]
    simp only [imcWeight_one]
    have hfl : (witnessBoolPi.rnDeriv witnessBoolPi0 false).toReal = 1 / 2 := by
      simpa [imcWeight_one] using hf_eq
    have htr : (witnessBoolPi.rnDeriv witnessBoolPi0 true).toReal = 3 / 2 := by
      simpa [imcWeight_one] using ht_eq
    rw [hfl, htr, hh0_false, hh0_true]
    norm_num [witnessH]
  have hfr_half : Int.fract (1 / 2 : ℝ) * (1 - Int.fract (1 / 2 : ℝ)) = 1 / 4 := by
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    rw [Int.fract, hfl]; norm_num
  have hfr_3half : Int.fract (3 / 2 : ℝ) * (1 - Int.fract (3 / 2 : ℝ)) = 1 / 4 := by
    have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    rw [Int.fract, hfl]; norm_num
  have hvar_opt :
      imcAsympVar witnessBoolPi witnessBoolPi0 R_opt 1 witnessBoolObs witnessH = 7 / 32 := by
    rw [imcAsympVar_def, hinst_var, imcRepVarFunctional_imcOptRepKernel, imcFractRepVar_def,
      integral_witnessPi0, hh0_false, hh0_true]
    dsimp only [witnessRho]; rw [hfr_half, hfr_3half]; norm_num
  have hvar_sub_true : variance (fun n : ℕ ↦ (n : ℝ)) μ_sub_true = 9 / 4 := by
    have hlp_sub : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ_sub_true := by
      refine (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr ?_
      dsimp only [μ_sub_true]
      have hf_fin : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℕ)) := ⟨by simp⟩
      have ht_fin : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (3 : ℕ)) := ⟨by simp⟩
      exact Integrable.add_measure
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
    rw [variance_eq_sub hlp_sub]
    have hint_fn (g : ℕ → ℝ) (hg0 : ‖g 0‖ₑ < ⊤) (hg3 : ‖g 3‖ₑ < ⊤) :
        ∫ n, g n ∂μ_sub_true = (1 / 2) * g 0 + (1 / 2) * g 3 := by
      dsimp only [μ_sub_true]
      rw [integral_add_measure ((integrable_dirac hg0).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac hg3).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]
    change (∫ n : ℕ, (n : ℝ) ^ 2 ∂μ_sub_true) - (∫ n : ℕ, (n : ℝ) ∂μ_sub_true) ^ 2 = 9 / 4
    rw [hint_fn _ (by simp) (by simp), hint_fn _ (by simp) (by simp)]; norm_num
  have hvar_sub :
      imcAsympVar witnessBoolPi witnessBoolPi0 R_sub 1 witnessBoolObs witnessH = 9 / 32 := by
    rw [imcAsympVar_def, hinst_var, imcRepVarFunctional_def, integral_witnessPi0,
      hh0_false, hh0_true]
    change 1 * (9 / 64) + 1⁻¹ * (1 / 2 * ((-3 / 4) ^ 2 *
        variance (fun n : ℕ ↦ (n : ℝ)) (shiftedBernoulliNatMeasure (1 / 2))) +
      1 / 2 * ((1 / 4) ^ 2 *
        variance (fun n : ℕ ↦ (n : ℝ)) μ_sub_true)) = 9 / 32
    rw [variance_natCast_shiftedBernoulliNatMeasure, hfr_half, hvar_sub_true]
    norm_num
  have hne : witnessBoolPi ≠ witnessBoolPi0 := by
    intro heq
    have h1 := congrArg (fun μ : Measure Bool ↦ (μ {false}).toReal) heq
    have h_f : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
    have h_t : Measure.dirac true ({false} : Set Bool) = 0 := by simp
    simp only [witnessBoolPi, witnessBoolPi0, add_apply, smul_apply, h_f, h_t, smul_eq_mul,
      mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    norm_num at h1
  exact ⟨witnessBoolPi, witnessBoolPi0, inferInstance, inferInstance, witnessBoolQ, inferInstance,
    witnessRho, witnessBoolObs, witnessH, R_opt, R_sub, hne, witnessPi_abs_witnessPi0,
    witnessRho_ae_eq, hunb_opt, hunb_sub, hQ_inv, hQ_lln, hpoiss_opt, hpoiss_sub,
    hvar_opt, by rw [hvar_opt, hvar_sub]; norm_num⟩

/-- **Negative witness on `Bool`**: there exist target and instrumental laws `π ≠ π₀` (`π ≪ π₀`),
an i.i.d. Markov kernel `Q`, a bounded observable `h`, and a heavy-tailed unbiased replica kernel
`R₀` (mean `3 / 2` via a dyadic tail `p_k = (3 / 4) * (1 / 4)^k` on `2^k`) whose second moment is
infinite, so `¬ HasImcPoissonHypothesis Q R₀ π π₀ h H` for every `H : Bool → ℝ`. -/
theorem exists_not_hasImcPoissonHypothesis_bool :
    ∃ (π π₀ : Measure Bool) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (R₀ : Kernel Bool ℕ) (ϱ h : Bool → ℝ),
      π ≠ π₀ ∧ IsUnbiasedRepKernel R₀ ϱ ∧
      ∀ H : Bool → ℝ, ¬ HasImcPoissonHypothesis Q R₀ π π₀ h H := by
  let μ_inf : Measure ℕ :=
    Measure.sum (fun k : ℕ ↦
      (ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 4) ^ k) • Measure.dirac (2 ^ k))
  have h14_sub : 1 - ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have h12_sub : 1 - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have hμ_inf_univ : μ_inf Set.univ = 1 := by
    dsimp only [μ_inf]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h14_sub]
    exact ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top
  have hprob_inf : IsProbabilityMeasure μ_inf := ⟨hμ_inf_univ⟩
  let R₀ : Kernel Bool ℕ := Kernel.const Bool μ_inf
  have hne : witnessBoolPi ≠ witnessBoolPi0 := by
    intro heq
    have h1 := congrArg (fun μ : Measure Bool ↦ (μ {false}).toReal) heq
    have h_f : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
    have h_t : Measure.dirac true ({false} : Set Bool) = 0 := by simp
    simp only [witnessBoolPi, witnessBoolPi0, add_apply, smul_apply, h_f, h_t, smul_eq_mul,
      mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    norm_num at h1
  refine ⟨witnessBoolPi, witnessBoolPi0, inferInstance, inferInstance, witnessBoolQ, inferInstance,
    R₀, fun _ ↦ 3 / 2, witnessBoolObs, hne, ?_, fun H hpoiss ↦ ?_⟩
  · rw [isUnbiasedRepKernel_iff]
    refine ⟨⟨fun _ ↦ hprob_inf⟩, fun _ ↦ by norm_num, fun _ ↦ ?_⟩
    dsimp only [R₀, Kernel.const_apply, μ_inf]
    rw [lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 4) ^ k * ((2 ^ k : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 2) ^ k := fun k ↦ by
      have h2k : ((2 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 ^ k := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
      rw [h2k, mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h12_sub]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [hasImcPoissonHypothesis_iff] at hpoiss
    have hfin := hpoiss.2.2.2.2.2.2
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd Measurable.of_discrete, lintegral_fintype]
      at hfin
    have hfalse_lt : (∫⁻ b : ℕ, ENNReal.ofReal ((b : ℝ) ^ 2 *
        (imcCenteredObs witnessBoolPi witnessBoolObs false) ^ 2) ∂(R₀ false)) *
        witnessBoolPi0 {false} < ⊤ :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun b : Bool ↦ (∫⁻ n : ℕ, ENNReal.ofReal
        ((n : ℝ) ^ 2 * (imcCenteredObs witnessBoolPi witnessBoolObs b) ^ 2) ∂(R₀ b)) *
        witnessBoolPi0 {b}) (fun _ _ ↦ zero_le) (Finset.mem_univ false)) hfin
    have hpi0_pos : witnessBoolPi0 {false} = ENNReal.ofReal (1 / 2) := by
      have h_f : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
      have h_t : Measure.dirac true ({false} : Set Bool) = 0 := by simp
      simp [witnessBoolPi0, h_f, h_t]
    have hh_mean : ∫ b, witnessBoolObs b ∂witnessBoolPi = 3 / 4 := by
      rw [integral_witnessPi]; norm_num [witnessBoolObs]
    have hh0_false : imcCenteredObs witnessBoolPi witnessBoolObs false = -3 / 4 := by
      rw [imcCenteredObs_apply, hh_mean]; norm_num [witnessBoolObs]
    have hinf : (∫⁻ b : ℕ, ENNReal.ofReal ((b : ℝ) ^ 2 *
        (imcCenteredObs witnessBoolPi witnessBoolObs false) ^ 2) ∂(R₀ false)) = ⊤ := by
      dsimp only [R₀, Kernel.const_apply, μ_inf]
      rw [lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hh0_false]
      have hterm : ∀ k : ℕ,
          (ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 4) ^ k) *
            ENNReal.ofReal (((2 ^ k : ℕ) : ℝ) ^ 2 * (-3 / 4 : ℝ) ^ 2) =
            ENNReal.ofReal (27 / 64) := fun k ↦ by
        have h1 : ENNReal.ofReal (((2 ^ k : ℕ) : ℝ) ^ 2 * (-3 / 4 : ℝ) ^ 2) =
            ENNReal.ofReal 4 ^ k * ENNReal.ofReal (9 / 16) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
            mul_comm k 2, pow_mul, ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [h1, ← mul_assoc, mul_assoc (ENNReal.ofReal (3 / 4)), ← mul_pow,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
          show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.ofReal_one, one_pow, mul_one,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      simp_rw [hterm]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
    rw [hinf, hpi0_pos, ENNReal.top_mul (by simp)] at hfalse_lt
    exact lt_irrefl ⊤ hfalse_lt

end Witnesses

end Papers.arxiv_2207_08271
