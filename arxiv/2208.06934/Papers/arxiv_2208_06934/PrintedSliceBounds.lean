module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_06934.Normalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianBounds
public import Papers.arxiv_2208_06934.SchwarzianNorm

import all Papers.arxiv_2208_06934.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.DiscDerivBounds
import Papers.arxiv_2208_06934.ODEComparison
import Papers.arxiv_2208_06934.SchwarzianIntegrability
import Papers.arxiv_2208_06934.SmallNormSliceBounds

/-!
# Slice Comparison and Dimension-Two Printed Lemma 3.3 Bounds

This module defines the literal printed Lemma 3.3 exponent `2γ = √(1 + b + a^2) - 1`
(`main.tex` line 547), proves the generic slice-to-growth comparison and partial-derivative
coordinate-weight estimates on `polydisk n`, and establishes the literal printed Lemma 3.3 growth
and gradient bounds in dimension `n = 2` for *Families of Homomorphic Mappings in the Polydisk*
(Martin Chuaqui and Rodrigo Hernández, `arXiv:2208.06934`), under standard Lean axioms.

## Main declarations

* `lemma33GammaPrinted`, `lemma33GammaPrinted_def`, `lemma33GammaPrinted_nonneg`: the literal
  printed exponent `γ_printed = (√(1 + b + a^2) - 1) / 2` from Lemma 3.3 (`main.tex` line 547).
* `le_lemma33GammaPrinted_of_sq`, `pde_solution_bounds_mono_gamma`,
  `pde_solution_bounds_of_slice_bounds`: generic ODE growth and gradient comparison from sharper
  `pdeSliceMat` and `pdeSliceVec` bounds.
* `norm_cPartial_le_of_coord_weight`, `norm_cPartial_diag_le_four`: weighted first-partial
  bounds for holomorphic functions on `polydisk n` with `(1 - ‖w b‖^2) * ‖f w‖ ≤ C`.
* `lemma33_pde_solution_bounds_printed_two`: literal printed Lemma 3.3 growth and gradient bounds
  in dimension `n = 2`.

## Source correspondence

* Section 3, Lemma 3.3 (, , line 547):
  `lemma33GammaPrinted` and dimension-two case `lemma33_pde_solution_bounds_printed_two`,
  plus slice-comparison machinery shared with the higher-dimensional proof in
  `PrintedGrowthBounds.lean`.

## Formalization Notes

* Lemma 3.3 requires `2 ≤ n` (see `README.md#formalization-notes`). Although line 547 omits
  the `+ a` term present in Lemma 3.2 and line 586, sharper slice bounds on `pdeSliceMat` and
  `pdeSliceVec` establish the literal printed exponent `lemma33GammaPrinted` for `n = 2` here
  and for all `2 ≤ n` in `PrintedGrowthBounds.lean`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2208_06934

/-! ### 1. Literal Printed Exponent and Generic Slice-to-Growth Comparison -/

/-- Literal printed Lemma 3.3 exponent `γ(n, α) = (√(1 + b + a^2) - 1) / 2` from `main.tex`
line 547. -/
def lemma33GammaPrinted (n : ℕ) (α : ℝ) : ℝ :=
  (Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) - 1) / 2

/-- Explicit formula for `lemma33GammaPrinted`. -/
lemma lemma33GammaPrinted_def (n : ℕ) (α : ℝ) :
    lemma33GammaPrinted n α =
      (Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) - 1) / 2 := by rfl

/-- Nonnegativity of `lemma33GammaPrinted n α` when `0 ≤ α`. -/
lemma lemma33GammaPrinted_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ lemma33GammaPrinted n α := by
  rw [lemma33GammaPrinted_def]
  have hb : 0 ≤ lemma33B n α := lemma33B_nonneg hα
  have h1 : 1 ≤ Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (lemma33A n α)])
  linarith

private def toEuclidCLM' (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  { toFun := fun x ↦ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℂ)).continuous }

private lemma radial_mem_polydisk' {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (t : ℂ) • ζ ∈ polydisk n := by
  rw [polydisk_def, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one]
  exact abs_lt.mpr ht

private lemma norm_radial_eq' {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • ζ‖ = t := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hζ, mul_one]

private lemma hasDerivAt_comp_radial' {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : (Fin n → ℂ) → E} (hg : DifferentiableOn ℂ g (polydisk n)) {ζ : Fin n → ℂ}
    (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • ζ)) (fderiv ℂ g ((t : ℂ) • ζ) ζ) t := by
  have hg_at : DifferentiableAt ℂ g ((t : ℂ) • ζ) :=
    hg.differentiableAt ((isOpen_polydisk n).mem_nhds (radial_mem_polydisk' hζ ht))
  have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • ζ) ζ t := by simpa using hsc.smul_const ζ
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
    (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline

private lemma continuousOn_sum' {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Sufficient algebraic criterion comparing a sharper radial exponent
`(a_t + √(1 + b_t + a_t^2) - 1) / 2` against `lemma33GammaPrinted n α`. -/
lemma le_lemma33GammaPrinted_of_sq {n : ℕ} {α a_t b_t : ℝ}
    (hα : 0 ≤ α) (ha_t : 0 ≤ a_t) (hb_t : 0 ≤ b_t)
    (hdiff : 0 ≤ lemma33B n α + lemma33A n α ^ 2 - b_t)
    (hsq : (2 * a_t) ^ 2 * (1 + lemma33B n α + lemma33A n α ^ 2) ≤
      (lemma33B n α + lemma33A n α ^ 2 - b_t) ^ 2) :
    (a_t + Real.sqrt (1 + b_t + a_t ^ 2) - 1) / 2 ≤ lemma33GammaPrinted n α := by
  rw [lemma33GammaPrinted_def]
  set a : ℝ := lemma33A n α
  set b : ℝ := lemma33B n α
  have hb : 0 ≤ b := lemma33B_nonneg hα
  set S : ℝ := Real.sqrt (1 + b + a ^ 2)
  have hS_ge1 : 1 ≤ S := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ S := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hS_sq : S ^ 2 = 1 + b + a ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg a])
  have h2aS_le : 2 * a_t * S ≤ b + a ^ 2 - b_t :=
    (sq_le_sq₀ (by positivity) hdiff).mp (by rw [mul_pow, hS_sq]; exact hsq)
  have h2aS_lt : 2 * a_t * S < S ^ 2 := by
    rw [hS_sq]; linarith
  have ha_le_S : a_t ≤ S := by
    by_contra hlt
    push Not at hlt
    have h1 : S ^ 2 < 2 * a_t * S := by nlinarith [hS_ge1]
    linarith
  have hrad_le : Real.sqrt (1 + b_t + a_t ^ 2) ≤ S - a_t := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith [hS_sq, h2aS_le]⟩
  linarith

/-- Generic slice-to-growth comparison on `polydisk n` (`2 ≤ n`): if
`(1 - ‖w‖^2) * ‖Aᵀ v‖ ≤ 2 a_t ‖v‖` and `√n (1 - ‖w‖^2)^2 ‖B‖ ≤ b_t`, then any normalized
solution `u` of `S` (`u(0) = 1`, `∇u(0) = 0`) satisfies the Lemma 3.3 bounds with exponent
`(a_t + √(1 + b_t + a_t^2) - 1) / 2`. -/
lemma pde_solution_bounds_of_slice_bounds {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n}
    {α a_t b_t : ℝ} (hS : polydiskPDEBounded S α) (ha_t : 0 ≤ a_t) (hb_t : 0 ≤ b_t)
    (hmat : ∀ w ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ = 1 → ∀ v : Fin n → ℂ,
      (1 - ‖w‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ w)ᵀ *ᵥ v) ≤ 2 * a_t * euclidNorm v)
    (hvec : ∀ w ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ = 1 →
      Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ w) ≤ b_t)
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0) {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    let γ := (a_t + Real.sqrt (1 + b_t + a_t ^ 2) - 1) / 2
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * γ) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ := by
  intro γ
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : 1 ≤ Real.sqrt (1 + b_t + a_t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + b_t + a_t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a_t])
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith
    simp only [norm_zero, add_zero, sub_zero, div_one, Real.one_rpow, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hu0, norm_one, hgrad0, euclidNorm_zero]
    exact ⟨by norm_num, by linarith⟩
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
    let r : ℝ := ‖z‖
    let ζ : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hrz_eq : (r : ℂ) • ζ = z := by
      dsimp only [ζ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
        one_smul]
    let φ : ℝ → Fin n → ℂ := fun t ↦ cGrad u ((t : ℂ) • ζ)
    let phi' : ℝ → ℝ := fun t ↦ Real.sqrt n * euclidNorm (φ t)
    let phi : ℝ → ℝ := fun t ↦ 1 + ∫ τ in (0 : ℝ)..t, phi' τ
    have hdu_diff : ∀ j : Fin n, DifferentiableOn ℂ (cPartial j u) (polydisk n) :=
      fun j ↦ differentiableOn_cPartial (isOpen_polydisk n) hu.1 j
    have hφ_cont_ioo : ContinuousOn φ (Ioo (-1 : ℝ) 1) := by
      rw [continuousOn_pi]; intro j
      have hc : ContinuousOn (fun t : ℝ ↦ cPartial j u ((t : ℂ) • ζ)) (Ioo (-1 : ℝ) 1) :=
        (hdu_diff j).continuousOn.comp
          ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
          (fun t ht ↦ radial_mem_polydisk' hζ_norm ht)
      simpa only [φ, cGrad_apply] using hc
    have hphi'_cont_ioo : ContinuousOn phi' (Ioo (-1 : ℝ) 1) := by
      have heq : (fun t ↦ euclidNorm (φ t)) = fun t ↦ ‖toEuclidCLM' n (φ t)‖ := by
        ext t; exact euclidNorm_eq_norm_toLp (φ t)
      exact continuousOn_const.mul (heq ▸ ((toEuclidCLM' n).continuous.comp_continuousOn
        hφ_cont_ioo).norm)
    have hico_sub : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hphi'_cont : ContinuousOn phi' (Ico 0 1) := hphi'_cont_ioo.mono hico_sub
    have hphi_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt phi (phi' t) (Ico 0 1) t := by
      intro t ht
      have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := hico_sub ht
      have hsub_uicc : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
        rw [uIcc_of_le ht.1]; exact fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
      have hsm : StronglyMeasurableAtFilter phi' (𝓝 t) := by
        rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht_ioo)]
        exact hphi'_cont_ioo.stronglyMeasurableAtFilter_nhdsWithin isOpen_Ioo.measurableSet t
      exact ((intervalIntegral.integral_hasDerivAt_right
        ((hphi'_cont_ioo.mono hsub_uicc).intervalIntegrable) hsm
        (hphi'_cont_ioo.continuousAt (isOpen_Ioo.mem_nhds ht_ioo))).const_add 1).hasDerivWithinAt
    have hphi_nonneg : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ phi t := fun t ht ↦ by
      have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, phi' τ :=
        intervalIntegral.integral_nonneg ht.1 fun τ _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _)
      dsimp only [phi]; linarith
    have hphi0 : phi 0 = 1 := by simp [phi]
    have hphi'0 : phi' 0 = 0 := by
      have h0 : φ 0 = 0 := by simp [φ, hgrad0]
      simp [phi', h0]
    have hu_le_phi : ∀ t ∈ Ico (0 : ℝ) 1, ‖u ((t : ℂ) • ζ)‖ ≤ phi t := by
      intro t ht
      let v : ℝ → ℂ := fun s ↦ u ((s : ℂ) • ζ)
      let v' : ℝ → ℂ := fun s ↦ ∑ i, ζ i * φ s i
      have hv_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt v (v' s) s := by
        intro s hs; rw [uIcc_of_le ht.1] at hs
        refine (hasDerivAt_comp_radial' hu.1 hζ_norm
          ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩).congr_deriv ?_
        rw [fderiv_apply_eq_sum_cPartial]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, smul_eq_mul]
      have hv'_cont : ContinuousOn v' (Icc 0 t) :=
        continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
          ((continuous_apply i).continuousOn.comp
            (hφ_cont_ioo.mono fun s (hs : s ∈ Icc 0 t) ↦
              ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩) (mapsTo_univ _ _))
      have hftc : v t = 1 + ∫ τ in (0 : ℝ)..t, v' τ := by
        have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv
          ((hv'_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)).symm
        have hv0 : v 0 = 1 := by simp [v, hu0]
        linear_combination h + hv0
      have hnorm_int : ‖∫ τ in (0 : ℝ)..t, v' τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖v' τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have hint_le : ∫ τ in (0 : ℝ)..t, ‖v' τ‖ ≤ ∫ τ in (0 : ℝ)..t, phi' τ :=
        intervalIntegral.integral_mono_on ht.1
          ((hv'_cont.norm.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)
          (((hphi'_cont.mono (Icc_subset_Ico_right ht.2)).mono
            (by rw [uIcc_of_le ht.1])).intervalIntegrable)
          fun τ _ ↦ (norm_dotProduct_le_euclidNorm ζ (φ τ)).trans
            (mul_le_mul_of_nonneg_right (by simpa [hζ_norm] using euclidNorm_le_sqrt_mul_norm ζ)
              (euclidNorm_nonneg _))
      calc ‖u ((t : ℂ) • ζ)‖ = ‖1 + ∫ τ in (0 : ℝ)..t, v' τ‖ := by rw [← hftc]
        _ ≤ ‖(1 : ℂ)‖ + ‖∫ τ in (0 : ℝ)..t, v' τ‖ := norm_add_le _ _
        _ = 1 + ‖∫ τ in (0 : ℝ)..t, v' τ‖ := by rw [norm_one]
        _ ≤ 1 + ∫ τ in (0 : ℝ)..t, phi' τ := add_le_add_right (hnorm_int.trans hint_le) 1
    have hphi'_ineq : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 1 →
        phi' t₂ - phi' t₁ ≤
          ∫ τ in t₁..t₂, (2 * a_t / (1 - τ ^ 2) * phi' τ + b_t / (1 - τ ^ 2) ^ 2 * phi τ) := by
      intro t₁ t₂ ht₁ h12 ht₂
      have hsub12 : Icc t₁ t₂ ⊆ Ioo (-1 : ℝ) 1 := fun τ hτ ↦
        ⟨by linarith [ht₁, hτ.1], hτ.2.trans_lt ht₂⟩
      let w : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦ toEuclidCLM' n (φ τ)
      let w' : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦ toEuclidCLM' n
        ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ + u ((τ : ℂ) • ζ) • pdeSliceVec S ζ ((τ : ℂ) • ζ))
      have hw_deriv : ∀ τ ∈ uIcc t₁ t₂, HasDerivAt w (w' τ) τ := by
        intro τ hτ; rw [uIcc_of_le h12] at hτ
        have hτ_ioo := hsub12 hτ
        have hτ_poly : (τ : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk' hζ_norm hτ_ioo
        have hφ_deriv : HasDerivAt φ
            ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ +
              u ((τ : ℂ) • ζ) • pdeSliceVec S ζ ((τ : ℂ) • ζ)) τ := by
          rw [hasDerivAt_pi]; intro j
          refine (hasDerivAt_comp_radial' (hdu_diff j) hζ_norm hτ_ioo).congr_deriv ?_
          rw [fderiv_apply_eq_sum_cPartial (cPartial j u) ((τ : ℂ) • ζ) ζ]
          have hsum_pde : ∑ i, ζ i • cPartial i (cPartial j u) ((τ : ℂ) • ζ) =
              ∑ i, ζ i * (∑ k, S.P k i j ((τ : ℂ) • ζ) * φ τ k +
                S.P0 i j ((τ : ℂ) • ζ) * u ((τ : ℂ) • ζ)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_eq_mul, ← cPartial2_def, hu.2 ((τ : ℂ) • ζ) hτ_poly i j]; rfl
          rw [hsum_pde]; simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
          congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply, pdeSliceMat_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          · simp only [Pi.smul_apply, smul_eq_mul, pdeSliceVec_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        simpa [w, w', Function.comp_def] using
          (toEuclidCLM' n).hasFDerivAt.comp_hasDerivAt τ hφ_deriv
      have hS' := hS; rw [polydiskPDEBounded_def] at hS'
      have hw'_cont : ContinuousOn w' (Icc t₁ t₂) := by
        refine (toEuclidCLM' n).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
        rw [continuousOn_pi]; intro j
        have hmat_j : ContinuousOn
            (fun τ : ℝ ↦ ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ) j) (Icc t₁ t₂) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pdeSliceMat_apply]
          refine continuousOn_sum' Finset.univ fun k _ ↦ (continuousOn_sum' Finset.univ fun i _ ↦
            continuousOn_const.mul ((hS'.1.2.1.1 k i j).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk' hζ_norm (hsub12 hτ))).mul
            ((continuous_apply k).continuousOn.comp (hφ_cont_ioo.mono hsub12) (mapsTo_univ _ _))
        have hvec_j : ContinuousOn
            (fun τ : ℝ ↦ u ((τ : ℂ) • ζ) * pdeSliceVec S ζ ((τ : ℂ) • ζ) j) (Icc t₁ t₂) := by
          refine (hu.1.continuousOn.comp
            ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
            fun τ hτ ↦ radial_mem_polydisk' hζ_norm (hsub12 hτ)).mul ?_
          simp_rw [pdeSliceVec_apply]
          exact continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
            ((hS'.1.2.1.2 i j).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk' hζ_norm (hsub12 hτ))
        simpa only [Pi.add_def, Pi.smul_apply, smul_eq_mul] using hmat_j.add hvec_j
      have hftc : w t₂ - w t₁ = ∫ τ in t₁..t₂, w' τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
          ((hw'_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable)).symm
      have hnorm_sub : ‖w t₂‖ - ‖w t₁‖ ≤ ∫ τ in t₁..t₂, ‖w' τ‖ := by
        have htri : ‖w t₂‖ ≤ ‖w t₂ - w t₁‖ + ‖w t₁‖ := by
          simpa [sub_add_cancel] using norm_add_le (w t₂ - w t₁) (w t₁)
        rw [hftc] at htri
        have hint_le : ‖∫ τ in t₁..t₂, w' τ‖ ≤ ∫ τ in t₁..t₂, ‖w' τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm h12
        linarith
      have hphi'_sub : phi' t₂ - phi' t₁ = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := by
        have hw1 : ‖w t₁‖ = euclidNorm (φ t₁) := (euclidNorm_eq_norm_toLp (φ t₁)).symm
        have hw2 : ‖w t₂‖ = euclidNorm (φ t₂) := (euclidNorm_eq_norm_toLp (φ t₂)).symm
        dsimp only [phi']; rw [hw1, hw2]; ring
      have hrhs_cont : ContinuousOn
          (fun τ ↦ 2 * a_t / (1 - τ ^ 2) * phi' τ + b_t / (1 - τ ^ 2) ^ 2 * phi τ)
          (Icc t₁ t₂) := by
        have h1_pos : ∀ τ ∈ Icc t₁ t₂, 0 < 1 - τ ^ 2 := fun τ hτ ↦ by
          nlinarith [ht₁.trans hτ.1, hτ.2.trans_lt ht₂]
        have hsub_ico : Icc t₁ t₂ ⊆ Ico 0 1 := fun τ hτ ↦ ⟨ht₁.trans hτ.1, hτ.2.trans_lt ht₂⟩
        have hphi_cont_ico : ContinuousOn phi (Ico 0 1) :=
          fun τ hτ ↦ (hphi_deriv τ hτ).continuousWithinAt
        exact ((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
          fun τ hτ ↦ (h1_pos τ hτ).ne').mul (hphi'_cont.mono hsub_ico)).add
          ((continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun τ hτ ↦ pow_ne_zero 2 (h1_pos τ hτ).ne').mul (hphi_cont_ico.mono hsub_ico))
      have hpt_le : ∀ τ ∈ Icc t₁ t₂,
          Real.sqrt n * ‖w' τ‖ ≤
            2 * a_t / (1 - τ ^ 2) * phi' τ + b_t / (1 - τ ^ 2) ^ 2 * phi τ := by
        intro τ hτ
        have hτ_ico : τ ∈ Ico (0 : ℝ) 1 := ⟨ht₁.trans hτ.1, hτ.2.trans_lt ht₂⟩
        have hden_pos : 0 < 1 - τ ^ 2 := by nlinarith [hτ_ico.1, hτ_ico.2]
        let zτ : Fin n → ℂ := (τ : ℂ) • ζ
        have hzτ_poly : zτ ∈ polydisk n := radial_mem_polydisk' hζ_norm (hico_sub hτ_ico)
        have hzτ_norm : ‖zτ‖ = τ := norm_radial_eq' hζ_norm hτ_ico.1
        have hw'_norm : ‖w' τ‖ ≤
            euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
              ‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ) := by
          rw [show ‖w' τ‖ = euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ +
            u zτ • pdeSliceVec S ζ zτ) from (euclidNorm_eq_norm_toLp _).symm]
          exact (euclidNorm_add_le _ _).trans (by rw [euclidNorm_smul])
        have hterm1 : Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
            2 * a_t / (1 - τ ^ 2) * phi' τ := by
          have hm : euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
              2 * a_t / (1 - τ ^ 2) * euclidNorm (φ τ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
            have h1 := hmat zτ hzτ_poly ζ hζ_norm (φ τ)
            rw [hzτ_norm] at h1; linarith
          calc Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ)
              ≤ Real.sqrt n * (2 * a_t / (1 - τ ^ 2) * euclidNorm (φ τ)) :=
                mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)
            _ = 2 * a_t / (1 - τ ^ 2) * phi' τ := by dsimp only [phi']; ring
        have hterm2 : Real.sqrt n * (‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ)) ≤
            b_t / (1 - τ ^ 2) ^ 2 * phi τ := by
          have hvec' : Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ) ≤ b_t / (1 - τ ^ 2) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
            have h1 := hvec zτ hzτ_poly ζ hζ_norm
            rw [hzτ_norm] at h1; linarith
          calc Real.sqrt n * (‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ))
              = ‖u zτ‖ * (Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ)) := by ring
            _ ≤ phi τ * (b_t / (1 - τ ^ 2) ^ 2) := mul_le_mul (hu_le_phi τ hτ_ico) hvec'
                (mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _)) (hphi_nonneg τ hτ_ico)
            _ = b_t / (1 - τ ^ 2) ^ 2 * phi τ := by ring
        calc Real.sqrt n * ‖w' τ‖
            ≤ Real.sqrt n * (euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
                ‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ)) :=
              mul_le_mul_of_nonneg_left hw'_norm (Real.sqrt_nonneg _)
          _ ≤ 2 * a_t / (1 - τ ^ 2) * phi' τ + b_t / (1 - τ ^ 2) ^ 2 * phi τ := by
              linarith [hterm1, hterm2]
      calc phi' t₂ - phi' t₁ = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := hphi'_sub
        _ ≤ Real.sqrt n * ∫ τ in t₁..t₂, ‖w' τ‖ :=
            mul_le_mul_of_nonneg_left hnorm_sub (Real.sqrt_nonneg _)
        _ = ∫ τ in t₁..t₂, Real.sqrt n * ‖w' τ‖ := (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ τ in t₁..t₂, (2 * a_t / (1 - τ ^ 2) * phi' τ + b_t / (1 - τ ^ 2) ^ 2 * phi τ) :=
            intervalIntegral.integral_mono_on h12
              ((hw'_cont.norm.const_mul (Real.sqrt n)).mono
                (by rw [uIcc_of_le h12])).intervalIntegrable
              ((hrhs_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable) hpt_le
    have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr_lt⟩
    have hcomp := ode_growth_comparison_integral ha_t hb_t hphi'_cont hphi_deriv hphi_nonneg
      hphi0 hphi'0 hphi'_ineq hr_ico
    have htwo_gamma : a_t + Real.sqrt (1 + b_t + a_t ^ 2) = 1 + 2 * γ := by dsimp only [γ]; ring
    have h1_le_sqrt : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_trans (by omega : 1 ≤ 2) hn)
    refine ⟨?_, ?_⟩
    · calc ‖u z‖ = ‖u ((r : ℂ) • ζ)‖ := by rw [hrz_eq]
        _ ≤ phi r := hu_le_phi r hr_ico
        _ ≤ 2 * ((1 + r) / (1 - r)) ^ γ := hcomp.2.2.1
    · calc euclidNorm (cGrad u z) = 1 * euclidNorm (φ r) := by dsimp only [φ]; rw [hrz_eq, one_mul]
        _ ≤ Real.sqrt n * euclidNorm (φ r) :=
            mul_le_mul_of_nonneg_right h1_le_sqrt (euclidNorm_nonneg _)
        _ ≤ 2 * (a_t + Real.sqrt (1 + b_t + a_t ^ 2)) / (1 - r ^ 2) *
              ((1 + r) / (1 - r)) ^ γ := hcomp.2.2.2
        _ = 2 * (1 + 2 * γ) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ := by rw [htwo_gamma]

/-- Monotonicity of the Lemma 3.3 growth and gradient bounds with respect to the exponent `γ`
when `z ∈ polydisk n` and `0 ≤ γ₁ ≤ γ₂`. -/
lemma pde_solution_bounds_mono_gamma {n : ℕ} {u : (Fin n → ℂ) → ℂ} {γ₁ γ₂ : ℝ}
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hu : ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₁ ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * γ₁) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₁) :
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * γ₂) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ := by
  have hz_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1_le : 1 ≤ (1 + ‖z‖) / (1 - ‖z‖) := (one_le_div h1mz_pos).mpr (by linarith [norm_nonneg z])
  have hrpow_le : ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₁ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le h1_le hγ
  have h1g : 0 ≤ 2 * (1 + 2 * γ₁) / (1 - ‖z‖ ^ 2) := by positivity
  have hrpow_nn : 0 ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ := Real.rpow_nonneg (by positivity) _
  refine ⟨hu.1.trans (mul_le_mul_of_nonneg_left hrpow_le zero_le_two), hu.2.trans ?_⟩
  calc 2 * (1 + 2 * γ₁) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₁
      ≤ 2 * (1 + 2 * γ₁) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ :=
        mul_le_mul_of_nonneg_left hrpow_le h1g
    _ ≤ 2 * (1 + 2 * γ₂) / (1 - ‖z‖ ^ 2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ₂ := by gcongr

/-! ### 2. Slice Derivative Helpers -/

private lemma update_mem_polydisk_p {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k : Fin n)
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) : Function.update z k s ∈ polydisk n := by
  rw [mem_polydisk_iff]; intro i
  by_cases hik : i = k
  · subst hik; simpa [Function.update_self, mem_ball_zero_iff] using hs
  · simpa [Function.update_of_ne hik] using mem_polydisk_iff.mp hz i

private lemma differentiable_update_p {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun s : ℂ ↦ Function.update z k s) := fun s ↦
  (hasFDerivAt_update z (i := k) s).differentiableAt

private lemma one_sub_pi_norm_sq_pos_p {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (by simpa [polydisk_def, mem_ball_zero_iff] using hz)
    two_ne_zero)

private lemma one_sub_pi_norm_sq_le_coord_p {n : ℕ} {z : Fin n → ℂ} (i : Fin n) :
    1 - ‖z‖ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by
  have hle : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  nlinarith [norm_nonneg (z i)]

private lemma slice_holomorphic_setup {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisk n)) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (a : Fin n) :
    DifferentiableOn ℂ (fun s : ℂ ↦ f (Function.update z a s)) (Metric.ball (0 : ℂ) 1) ∧
      z a ∈ Metric.ball (0 : ℂ) 1 ∧
      cPartial a f z = deriv (fun s : ℂ ↦ f (Function.update z a s)) (z a) :=
  ⟨hf.comp (differentiable_update_p z a).differentiableOn
      fun _ hs ↦ update_mem_polydisk_p hz a hs,
    by simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz a,
    cPartial_eq_deriv_update (hf.differentiableAt ((isOpen_polydisk n).mem_nhds hz)) a⟩

private lemma slice_diag_inv_bound {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (a : Fin n) {C : ℝ}
    (hbd : ∀ w ∈ polydisk n, (1 - ‖w a‖ ^ 2) * ‖f w‖ ≤ C) :
    0 ≤ C ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1,
      ‖f (Function.update z a s)‖ ≤ C / (1 - ‖s‖ ^ 2) := by
  refine ⟨(norm_nonneg (f 0)).trans (by simpa using hbd 0 (zero_mem_polydisk n)), fun s hs ↦ ?_⟩
  have hs_pos : 0 < 1 - ‖s‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs) two_ne_zero)
  have h1 := hbd (Function.update z a s) (update_mem_polydisk_p hz a hs)
  rw [Function.update_self] at h1
  exact (le_div_iff₀ hs_pos).mpr (by simpa [mul_comm] using h1)

/-- Off-coordinate slice derivative bound on `polydisk n`: if `f` is holomorphic on `polydisk n`
and `(1 - ‖w b‖^2) * ‖f w‖ ≤ C` for `b ≠ a`, then `‖cPartial a f z‖ ≤ C / (1 - ‖z‖^2)^2`. -/
lemma norm_cPartial_le_of_coord_weight {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisk n)) {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    {a b : Fin n} (hab : a ≠ b) {C : ℝ}
    (hbd : ∀ w ∈ polydisk n, (1 - ‖w b‖ ^ 2) * ‖f w‖ ≤ C) :
    ‖cPartial a f z‖ ≤ C / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos_p hz
  have hzb_pos : 0 < 1 - ‖z b‖ ^ 2 := lt_of_lt_of_le hden_pos (one_sub_pi_norm_sq_le_coord_p b)
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hbd 0 (zero_mem_polydisk n))
  obtain ⟨hg_diff, hza, hcP⟩ := slice_holomorphic_setup hf hz a
  have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1,
      ‖f (Function.update z a s)‖ ≤ C / (1 - ‖z b‖ ^ 2) := fun s hs ↦ by
    have h1 := hbd (Function.update z a s) (update_mem_polydisk_p hz a hs)
    rw [Function.update_of_ne hab.symm] at h1
    exact (le_div_iff₀ hzb_pos).mpr (by simpa [mul_comm] using h1)
  have hderiv := (disc_deriv_le_of_norm_le hg_diff hg_bd hza).trans_eq' (congrArg norm hcP.symm)
  calc ‖cPartial a f z‖
      ≤ C / ((1 - ‖z b‖ ^ 2) * (1 - ‖z a‖ ^ 2)) := by simpa [div_div] using hderiv
    _ ≤ C / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
        div_le_div_of_nonneg_left hC (mul_pos hden_pos hden_pos)
          (mul_le_mul (one_sub_pi_norm_sq_le_coord_p b) (one_sub_pi_norm_sq_le_coord_p a)
            hden_pos.le hzb_pos.le)
    _ = C / (1 - ‖z‖ ^ 2) ^ 2 := by ring

/-- Diagonal coordinate-slice derivative bound on `polydisk n`: if `f` is holomorphic on
`polydisk n` and `(1 - ‖w a‖^2) * ‖f w‖ ≤ C`, then `‖cPartial a f z‖ ≤ 4 * C / (1 - ‖z‖^2)^2`. -/
lemma norm_cPartial_diag_le_four {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisk n)) {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (a : Fin n) {C : ℝ} (hbd : ∀ w ∈ polydisk n, (1 - ‖w a‖ ^ 2) * ‖f w‖ ≤ C) :
    ‖cPartial a f z‖ ≤ 4 * C / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos_p hz
  obtain ⟨hC, hg_bd⟩ := slice_diag_inv_bound hz a hbd
  obtain ⟨hg_diff, hza, hcP⟩ := slice_holomorphic_setup hf hz a
  rw [hcP]
  exact (disc_deriv_le_of_one_sub_sq_inv hg_diff hg_bd hza).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord_p a) 2))

private lemma norm_cPartial_diag_le_ten_thirds {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisk n)) {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (a : Fin n) {C : ℝ} (hbd : ∀ w ∈ polydisk n, (1 - ‖w a‖ ^ 2) * ‖f w‖ ≤ C) :
    ‖cPartial a f z‖ ≤ (10 / 3) * C / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos_p hz
  obtain ⟨hC, hg_bd⟩ := slice_diag_inv_bound hz a hbd
  obtain ⟨hg_diff, hza, hcP⟩ := slice_holomorphic_setup hf hz a
  rw [hcP]
  exact (disc_deriv_le_ten_thirds_of_one_sub_sq_inv hg_diff hg_bd hza).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord_p a) 2))

/-! ### 3. Case `n = 2`: Sharp Slice Bounds and Printed Exponent Comparison -/

private lemma dim2_coeffs {S : SchwarzianPDE 2} {α : ℝ} (hS : polydiskPDEBounded S α)
    {w : Fin 2 → ℂ} (hw : w ∈ polydisk 2) :
    S.P 0 0 0 w = -S.P 1 0 1 w ∧ S.P 1 1 1 w = -S.P 0 0 1 w ∧
      S.P 0 1 1 w = 0 ∧ S.P 1 0 0 w = 0 ∧
      S.P 0 1 0 w = S.P 0 0 1 w ∧ S.P 1 1 0 w = S.P 1 0 1 w := by
  have hcan := (polydiskPDEBounded_def S α ▸ hS).1.1
  have h000 : S.P 0 0 0 w = -S.P 1 0 1 w := by
    have ht := hcan.1 w hw 0; rw [Fin.sum_univ_two] at ht; linear_combination ht
  have h111 : S.P 1 1 1 w = -S.P 0 0 1 w := by
    have ht := hcan.1 w hw 1; rw [Fin.sum_univ_two, hcan.2.1 w hw 0 1 0] at ht
    linear_combination ht
  exact ⟨h000, h111, hS.P_eq_zero_of_ne hw (by decide) (by decide),
    hS.P_eq_zero_of_ne hw (by decide) (by decide), hcan.2.1 w hw 0 1 0, hcan.2.1 w hw 1 1 0⟩

private lemma complex_parallelogram_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma dim2_master_ineq {S : SchwarzianPDE 2} {α : ℝ} (hS : polydiskPDEBounded S α)
    {z : Fin 2 → ℂ} (hz : z ∈ polydisk 2) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    c₀ ^ 2 * (c₀ ^ 2 + 4 * c₁ ^ 2) * ((1 - ‖z 0‖ ^ 2) ^ 2 * ‖S.P 1 0 1 z‖ ^ 2) +
      c₁ ^ 2 * (4 * c₀ ^ 2 + c₁ ^ 2) * ((1 - ‖z 1‖ ^ 2) ^ 2 * ‖S.P 0 0 1 z‖ ^ 2) ≤
      2 * α ^ 2 * (c₀ ^ 2 + c₁ ^ 2) ^ 2 := by
  have hS' := hS; rw [polydiskPDEBounded_def] at hS'
  obtain ⟨_, hbound⟩ := (hasPDEBound_iff S α).mp hS'.2
  let d₀ : ℝ := 1 - ‖z 0‖ ^ 2; let d₁ : ℝ := 1 - ‖z 1‖ ^ 2
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (one_sub_pi_norm_sq_pos_p hz)
    (one_sub_pi_norm_sq_le_coord_p 0)
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (one_sub_pi_norm_sq_pos_p hz)
    (one_sub_pi_norm_sq_le_coord_p 1)
  obtain ⟨hP000, hP111, hP011, hP100, hP010, hP110⟩ := dim2_coeffs hS hz
  let p : ℂ := S.P 1 0 1 z; let q : ℂ := S.P 0 0 1 z
  let vp : Fin 2 → ℂ := ![((c₀ * d₀ : ℝ) : ℂ), ((c₁ * d₁ : ℝ) : ℂ)]
  let vm : Fin 2 → ℂ := ![((c₀ * d₀ : ℝ) : ℂ), ((-(c₁ * d₁) : ℝ) : ℂ)]
  have hvp_b : bergmanNorm z vp ^ 2 = 2 * (c₀ ^ 2 + c₁ ^ 2) := by
    rw [bergmanNorm_sq, bergmanNormSq_def, Fin.sum_univ_two]
    simp only [vp, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hc₀, abs_of_nonneg hc₁, abs_of_pos hd₀_pos, abs_of_pos hd₁_pos]
    change 2 * ((c₀ * d₀) ^ 2 / d₀ ^ 2 + (c₁ * d₁) ^ 2 / d₁ ^ 2) = _
    field_simp [hd₀_pos.ne', hd₁_pos.ne']
  have hvm_b : bergmanNorm z vm ^ 2 = 2 * (c₀ ^ 2 + c₁ ^ 2) := by
    rw [bergmanNorm_sq, bergmanNormSq_def, Fin.sum_univ_two]
    simp only [vm, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg hc₁,
      abs_of_pos hd₀_pos, abs_of_pos hd₁_pos]
    change 2 * ((c₀ * d₀) ^ 2 / d₀ ^ 2 + (c₁ * d₁) ^ 2 / d₁ ^ 2) = _
    field_simp [hd₀_pos.ne', hd₁_pos.ne']
  have hquad_eval : ∀ v : Fin 2 → ℂ,
      pdeQuad S z v 0 = -(v 0 ^ 2 * p) + 2 * v 0 * v 1 * q ∧
        pdeQuad S z v 1 = 2 * v 0 * v 1 * p - v 1 ^ 2 * q := fun v ↦ by
    refine ⟨?_, ?_⟩ <;>
      · rw [pdeQuad_apply_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [hP000, hP111, hP011, hP100, hP010, hP110]; ring
  have hbp : bergmanNormSq z (pdeQuad S z vp) ≤ α ^ 2 * (2 * (c₀ ^ 2 + c₁ ^ 2)) ^ 2 := by
    rw [← bergmanNorm_sq, ← hvp_b, ← mul_pow]
    exact pow_le_pow_left₀ (bergmanNorm_nonneg _ _) (hbound z hz vp) 2
  have hbm : bergmanNormSq z (pdeQuad S z vm) ≤ α ^ 2 * (2 * (c₀ ^ 2 + c₁ ^ 2)) ^ 2 := by
    rw [← bergmanNorm_sq, ← hvm_b, ← mul_pow]
    exact pow_le_pow_left₀ (bergmanNorm_nonneg _ _) (hbound z hz vm) 2
  have hsum_b : bergmanNormSq z (pdeQuad S z vp) + bergmanNormSq z (pdeQuad S z vm) =
      4 * (c₀ ^ 2 * (c₀ ^ 2 + 4 * c₁ ^ 2) * (d₀ ^ 2 * ‖p‖ ^ 2) +
        c₁ ^ 2 * (4 * c₀ ^ 2 + c₁ ^ 2) * (d₁ ^ 2 * ‖q‖ ^ 2)) := by
    rw [bergmanNormSq_def, bergmanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two,
      (hquad_eval vp).1, (hquad_eval vp).2, (hquad_eval vm).1, (hquad_eval vm).2]
    simp only [vp, vm, Matrix.cons_val_zero, Matrix.cons_val_one]
    let X₀ : ℂ := -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p)
    let Y₀ : ℂ := 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * q
    let X₁ : ℂ := -(((c₁ * d₁ : ℝ) : ℂ) ^ 2 * q)
    let Y₁ : ℂ := 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * p
    rw [show -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p) +
        2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * q = X₀ + Y₀ from rfl,
      show -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p) +
        2 * ((c₀ * d₀ : ℝ) : ℂ) * ((-(c₁ * d₁) : ℝ) : ℂ) * q = X₀ - Y₀ by
        dsimp [X₀, Y₀]; push_cast; ring,
      show 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * p -
        ((c₁ * d₁ : ℝ) : ℂ) ^ 2 * q = X₁ + Y₁ by dsimp [X₁, Y₁]; ring,
      show 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((-(c₁ * d₁) : ℝ) : ℂ) * p -
        ((-(c₁ * d₁) : ℝ) : ℂ) ^ 2 * q = X₁ - Y₁ by dsimp [X₁, Y₁]; push_cast; ring]
    have hc₀d₀ : ‖((c₀ * d₀ : ℝ) : ℂ)‖ = c₀ * d₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc₀ hd₀_pos.le)]
    have hc₁d₁ : ‖((c₁ * d₁ : ℝ) : ℂ)‖ = c₁ * d₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc₁ hd₁_pos.le)]
    have hX₀ : ‖X₀‖ ^ 2 = c₀ ^ 4 * d₀ ^ 4 * ‖p‖ ^ 2 := by
      dsimp only [X₀]; rw [norm_neg, norm_mul, norm_pow, hc₀d₀, mul_pow]; ring
    have hY₀ : ‖Y₀‖ ^ 2 = 4 * c₀ ^ 2 * c₁ ^ 2 * d₀ ^ 2 * d₁ ^ 2 * ‖q‖ ^ 2 := by
      dsimp only [Y₀]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hc₀d₀, hc₁d₁]
      ring
    have hX₁ : ‖X₁‖ ^ 2 = c₁ ^ 4 * d₁ ^ 4 * ‖q‖ ^ 2 := by
      dsimp only [X₁]; rw [norm_neg, norm_mul, norm_pow, hc₁d₁, mul_pow]; ring
    have hY₁ : ‖Y₁‖ ^ 2 = 4 * c₀ ^ 2 * c₁ ^ 2 * d₀ ^ 2 * d₁ ^ 2 * ‖p‖ ^ 2 := by
      dsimp only [Y₁]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hc₀d₀, hc₁d₁]
      ring
    change 2 * (‖X₀ + Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ + Y₁‖ ^ 2 / d₁ ^ 2) +
        2 * (‖X₀ - Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ - Y₁‖ ^ 2 / d₁ ^ 2) = _
    rw [show 2 * (‖X₀ + Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ + Y₁‖ ^ 2 / d₁ ^ 2) +
        2 * (‖X₀ - Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ - Y₁‖ ^ 2 / d₁ ^ 2) =
        2 * ((‖X₀ + Y₀‖ ^ 2 + ‖X₀ - Y₀‖ ^ 2) / d₀ ^ 2 +
          (‖X₁ + Y₁‖ ^ 2 + ‖X₁ - Y₁‖ ^ 2) / d₁ ^ 2) by ring,
      complex_parallelogram_sq X₀ Y₀, complex_parallelogram_sq X₁ Y₁, hX₀, hY₀, hX₁, hY₁]
    field_simp [hd₀_pos.ne', hd₁_pos.ne']; ring
  linarith

/-- **Dimension-two (`n = 2`) case of the literal printed Lemma 3.3 bounds**: for any canonical
completely integrable system `S` on `polydisk 2` with `polydiskPDEBounded S α` and normalized
solution `u` (`u(0) = 1`, `∇u(0) = 0`), the bounds hold with `lemma33GammaPrinted 2 α`. -/
theorem lemma33_pde_solution_bounds_printed_two {S : SchwarzianPDE 2} {α : ℝ}
    (hS : polydiskPDEBounded S α) {u : (Fin 2 → ℂ) → ℂ} (hu : S.IsSolution (polydisk 2) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0) {z : Fin 2 → ℂ} (hz : z ∈ polydisk 2) :
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted 2 α ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * lemma33GammaPrinted 2 α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted 2 α := by
  have hS' := hS; rw [polydiskPDEBounded_def] at hS'
  have hα : 0 ≤ α := (hasPDEBound_iff S α).mp hS'.2 |>.1
  have hcan := hS'.1.1
  have hp_bd : ∀ w ∈ polydisk 2, (1 - ‖w 0‖ ^ 2) * ‖S.P 1 0 1 w‖ ≤ Real.sqrt (3 / 2) * α := by
    intro w hw
    have hd0 : 0 < 1 - ‖w 0‖ ^ 2 :=
      lt_of_lt_of_le (one_sub_pi_norm_sq_pos_p hw) (one_sub_pi_norm_sq_le_coord_p 0)
    have hm := dim2_master_ineq hS hw (Real.sqrt_nonneg 2) zero_le_one
    rw [Real.sq_sqrt zero_le_two] at hm
    have hnn_q : 0 ≤ (1 - ‖w 1‖ ^ 2) ^ 2 * ‖S.P 0 0 1 w‖ ^ 2 := by positivity
    have hsq : ((1 - ‖w 0‖ ^ 2) * ‖S.P 1 0 1 w‖) ^ 2 ≤ (Real.sqrt (3 / 2) * α) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_le_sq₀ (mul_nonneg hd0.le (norm_nonneg _)) (by positivity)).mp hsq
  have hq_bd : ∀ w ∈ polydisk 2, (1 - ‖w 1‖ ^ 2) * ‖S.P 0 0 1 w‖ ≤ Real.sqrt (3 / 2) * α := by
    intro w hw
    have hd1 : 0 < 1 - ‖w 1‖ ^ 2 :=
      lt_of_lt_of_le (one_sub_pi_norm_sq_pos_p hw) (one_sub_pi_norm_sq_le_coord_p 1)
    have hm := dim2_master_ineq hS hw zero_le_one (Real.sqrt_nonneg 2)
    rw [Real.sq_sqrt zero_le_two] at hm
    have hnn_p : 0 ≤ (1 - ‖w 0‖ ^ 2) ^ 2 * ‖S.P 1 0 1 w‖ ^ 2 := by positivity
    have hsq : ((1 - ‖w 1‖ ^ 2) * ‖S.P 0 0 1 w‖) ^ 2 ≤ (Real.sqrt (3 / 2) * α) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_le_sq₀ (mul_nonneg hd1.le (norm_nonneg _)) (by positivity)).mp hsq
  have hpq_sum : ∀ w ∈ polydisk 2,
      (1 - ‖w‖ ^ 2) ^ 2 * (‖S.P 1 0 1 w‖ ^ 2 + ‖S.P 0 0 1 w‖ ^ 2) ≤ (8 / 5) * α ^ 2 := by
    intro w hw
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_pi_norm_sq_pos_p hw
    have hm := dim2_master_ineq hS hw zero_le_one zero_le_one
    have h0_le : (1 - ‖w‖ ^ 2) ^ 2 ≤ (1 - ‖w 0‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord_p 0) 2
    have h1_le : (1 - ‖w‖ ^ 2) ^ 2 ≤ (1 - ‖w 1‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord_p 1) 2
    have h5 : 5 * ((1 - ‖w‖ ^ 2) ^ 2 * (‖S.P 1 0 1 w‖ ^ 2 + ‖S.P 0 0 1 w‖ ^ 2)) ≤ 8 * α ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h0_le (sq_nonneg ‖S.P 1 0 1 w‖),
        mul_le_mul_of_nonneg_right h1_le (sq_nonneg ‖S.P 0 0 1 w‖)]
    linarith
  let a_t : ℝ := Real.sqrt 2 * α; let b_t : ℝ := 13.1 * α + 5.1 * α ^ 2
  have ha_t : 0 ≤ a_t := by dsimp [a_t]; positivity
  have hb_t : 0 ≤ b_t := by dsimp [b_t]; positivity
  have hmat : ∀ w ∈ polydisk 2, ∀ ζ : Fin 2 → ℂ, ‖ζ‖ = 1 → ∀ v : Fin 2 → ℂ,
      (1 - ‖w‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ w)ᵀ *ᵥ v) ≤ 2 * a_t * euclidNorm v := by
    intro w hw ζ hζ v
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_pi_norm_sq_pos_p hw
    obtain ⟨hP000, hP111, hP011, hP100, hP010, hP110⟩ := dim2_coeffs hS hw
    let p : ℂ := S.P 1 0 1 w; let q : ℂ := S.P 0 0 1 w
    have hζ0 : ‖ζ 0‖ ≤ 1 := (norm_le_pi_norm ζ 0).trans hζ.le
    have hζ1 : ‖ζ 1‖ ≤ 1 := (norm_le_pi_norm ζ 1).trans hζ.le
    have hlin2 : ∀ a b : ℂ, ‖ζ 0 * a + ζ 1 * b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
      have ht : ‖ζ 0 * a + ζ 1 * b‖ ≤ ‖a‖ + ‖b‖ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hζ0)
          (mul_le_of_le_one_left (norm_nonneg _) hζ1))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖a‖ - ‖b‖)]
    have hfrob_sq : ∑ j : Fin 2, ∑ k : Fin 2, ‖(pdeSliceMat S ζ w)ᵀ j k‖ ^ 2 ≤
        5 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, pdeSliceMat_apply, Fin.sum_univ_two,
        hP000, hP111, hP011, hP100, hP010, hP110, mul_zero, add_zero, zero_add]
      have he00 := hlin2 (-p) q; rw [norm_neg] at he00
      have he11 := hlin2 p (-q); rw [norm_neg] at he11
      have he01 : ‖ζ 0 * q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ0)
      have he10 : ‖ζ 1 * p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ1)
      linarith
    have hfrob_le : (1 - ‖w‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ w)ᵀ j k‖ ^ 2) ≤
        2 * a_t := by
      have hsq : ((1 - ‖w‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ w)ᵀ j k‖ ^ 2)) ^ 2 ≤
          (2 * a_t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc (1 - ‖w‖ ^ 2) ^ 2 * ∑ j, ∑ k, ‖(pdeSliceMat S ζ w)ᵀ j k‖ ^ 2
            ≤ 5 * ((1 - ‖w‖ ^ 2) ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2)) := by
              nlinarith [mul_le_mul_of_nonneg_left hfrob_sq (sq_nonneg (1 - ‖w‖ ^ 2))]
          _ ≤ 5 * ((8 / 5) * α ^ 2) := mul_le_mul_of_nonneg_left (hpq_sum w hw) (by norm_num)
          _ = (2 * a_t) ^ 2 := by
              dsimp only [a_t]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc (1 - ‖w‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ w)ᵀ *ᵥ v)
        ≤ ((1 - ‖w‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ w)ᵀ j k‖ ^ 2)) *
            euclidNorm v := by
          nlinarith [mul_le_mul_of_nonneg_left
            (euclidNorm_mulVec_le_frobenius (pdeSliceMat S ζ w)ᵀ v) hden_pos.le]
      _ ≤ (2 * a_t) * euclidNorm v := mul_le_mul_of_nonneg_right hfrob_le (euclidNorm_nonneg v)
  have hvec : ∀ w ∈ polydisk 2, ∀ ζ : Fin 2 → ℂ, ‖ζ‖ = 1 →
      Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ w) ≤ b_t := by
    intro w hw ζ hζ
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_pi_norm_sq_pos_p hw
    obtain ⟨hP000, hP111, hP011, hP100, hP010, hP110⟩ := dim2_coeffs hS hw
    let p : ℂ := S.P 1 0 1 w; let q : ℂ := S.P 0 0 1 w
    have hPii_bound : ∀ i : Fin 2, ∀ y ∈ polydisk 2,
        (1 - ‖y i‖ ^ 2) * ‖S.P i i i y‖ ≤ Real.sqrt (3 / 2) * α := fun i y hy ↦ by
      fin_cases i
      · change (1 - ‖y 0‖ ^ 2) * ‖S.P 0 0 0 y‖ ≤ Real.sqrt (3 / 2) * α
        rw [(dim2_coeffs hS hy).1, norm_neg]; exact hp_bd y hy
      · change (1 - ‖y 1‖ ^ 2) * ‖S.P 1 1 1 y‖ ≤ Real.sqrt (3 / 2) * α
        rw [(dim2_coeffs hS hy).2.1, norm_neg]; exact hq_bd y hy
    let L00 := -cPartial 0 (S.P 0 0 0) w
    let L11 := -cPartial 1 (S.P 1 1 1) w
    let L01 := cPartial 1 (S.P 0 0 0) w - cPartial 0 (S.P 0 0 1) w
    have hP0_00 : S.P0 0 0 w = L00 + 2 * p ^ 2 := by
      have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical (n := 2) (by decide)
        (isOpen_polydisk 2) (convex_polydisk 2).isPreconnected hS'.1 hw 0 0
      have hev : S.P 1 0 0 =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isOpen_polydisk 2).mem_nhds hw] with y hy
        exact hS.P_eq_zero_of_ne hy (by decide) (by decide)
      rw [Fin.sum_univ_two, cPartial_def 1 (S.P 1 0 0) w, hev.fderiv_eq, fderiv_const_apply,
        zero_apply, add_zero, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        hP100, hP000, hP110] at hP0
      dsimp only [L00, p]; rw [hP0]; norm_num; ring
    have hP0_11 : S.P0 1 1 w = L11 + 2 * q ^ 2 := by
      have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical (n := 2) (by decide)
        (isOpen_polydisk 2) (convex_polydisk 2).isPreconnected hS'.1 hw 1 1
      have hev : S.P 0 1 1 =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isOpen_polydisk 2).mem_nhds hw] with y hy
        exact hS.P_eq_zero_of_ne hy (by decide) (by decide)
      rw [Fin.sum_univ_two, cPartial_def 0 (S.P 0 1 1) w, hev.fderiv_eq, fderiv_const_apply,
        zero_apply, zero_add, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        hP011, hP111, hP010] at hP0
      dsimp only [L11, q]; rw [hP0]; norm_num; ring
    have hP0_01 : S.P0 0 1 w = L01 - p * q := by
      have hP0 := SchwarzianPDE.P0_eq_of_ne_of_isCompletelyIntegrableCanonical (isOpen_polydisk 2)
        (convex_polydisk 2).isPreconnected hS'.1 hw (by decide : (0 : Fin 2) ≠ 1)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hP100, zero_mul, add_zero, hP010] at hP0
      dsimp only [L01, p, q]; rw [hP0]; ring
    let B_lin : Fin 2 → ℂ := ![ζ 0 * L00 + ζ 1 * L01, ζ 0 * L01 + ζ 1 * L11]
    let B_quad : Fin 2 → ℂ :=
      ![ζ 0 * (2 * p ^ 2) - ζ 1 * (p * q), -ζ 0 * (p * q) + ζ 1 * (2 * q ^ 2)]
    have hsplit : pdeSliceVec S ζ w = B_lin + B_quad := by
      ext j; rw [Pi.add_apply, pdeSliceVec_apply, Fin.sum_univ_two]
      fin_cases j
      · simp only [Fin.zero_eta, B_lin, B_quad, Matrix.cons_val_zero, hcan.2.2 w hw 1 0,
          hP0_00, hP0_01]; ring
      · dsimp only [Fin.mk_one, B_lin, B_quad]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hP0_01, hP0_11]; ring
    have hL00_bd : ‖L00‖ ≤ (10 / 3) * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 := by
      rw [show ‖L00‖ = ‖cPartial 0 (S.P 0 0 0) w‖ by simp [L00]]
      exact norm_cPartial_diag_le_ten_thirds (hS'.1.2.1.1 0 0 0) hw 0 (hPii_bound 0)
    have hL11_bd : ‖L11‖ ≤ (10 / 3) * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 := by
      rw [show ‖L11‖ = ‖cPartial 1 (S.P 1 1 1) w‖ by simp [L11]]
      exact norm_cPartial_diag_le_ten_thirds (hS'.1.2.1.1 1 1 1) hw 1 (hPii_bound 1)
    have hL01_bd : ‖L01‖ ≤ 2 * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 := by
      have hd1 := norm_cPartial_le_of_coord_weight (hS'.1.2.1.1 0 0 0) hw
        (by decide : (1 : Fin 2) ≠ 0) (hPii_bound 0)
      have hd2 := norm_cPartial_le_of_coord_weight (hS'.1.2.1.1 0 0 1) hw
        (by decide : (0 : Fin 2) ≠ 1) hq_bd
      have hadd : Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2 +
          Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2 =
          2 * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hd1 hd2).trans_eq hadd)
    have hζ0 : ‖ζ 0‖ ≤ 1 := (norm_le_pi_norm ζ 0).trans hζ.le
    have hζ1 : ‖ζ 1‖ ≤ 1 := (norm_le_pi_norm ζ 1).trans hζ.le
    have hB_lin_pi : ‖B_lin‖ ≤ (16 / 3) * Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        have hsum_bd : (10 / 3 : ℝ) * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 +
            2 * (Real.sqrt (3 / 2) * α) / (1 - ‖w‖ ^ 2) ^ 2 =
            (16 / 3) * Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2 := by ring
        fin_cases j
        · change ‖ζ 0 * L00 + ζ 1 * L01‖ ≤ (16 / 3) * Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2
          have ht : ‖ζ 0 * L00 + ζ 1 * L01‖ ≤ ‖L00‖ + ‖L01‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hζ0)
                (mul_le_of_le_one_left (norm_nonneg _) hζ1))
          exact ht.trans ((add_le_add hL00_bd hL01_bd).trans_eq hsum_bd)
        · change ‖ζ 0 * L01 + ζ 1 * L11‖ ≤ (16 / 3) * Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2
          have ht : ‖ζ 0 * L01 + ζ 1 * L11‖ ≤ ‖L01‖ + ‖L11‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hζ0)
                (mul_le_of_le_one_left (norm_nonneg _) hζ1))
          exact ht.trans ((add_le_add hL01_bd hL11_bd).trans_eq (by linarith))
    have hB_lin_eucl : Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin ≤ 13.1 * α := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have h1 : Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin ≤
          (32 / 3) * Real.sqrt (3 / 2) * α :=
        calc Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin
            ≤ Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * (Real.sqrt 2 * ‖B_lin‖) :=
              mul_le_mul_of_nonneg_left (by simpa using euclidNorm_le_sqrt_mul_norm B_lin)
                (by positivity)
          _ ≤ Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 *
                (Real.sqrt 2 * ((16 / 3) * Real.sqrt (3 / 2) * α / (1 - ‖w‖ ^ 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_lin_pi (Real.sqrt_nonneg _))
                (by positivity)
          _ = (32 / 3) * Real.sqrt (3 / 2) * α := by
              have hc : (1 - ‖w‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
              field_simp [hc]; rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt zero_le_two]; ring
      have hc_le : (32 / 3 : ℝ) * Real.sqrt (3 / 2) ≤ 13.1 :=
        (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right hc_le hα)
    have hB_quad_eucl : Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_quad ≤ 5.1 * α ^ 2 := by
      have h0 : ‖B_quad 0‖ ≤ 2 * ‖p‖ ^ 2 + ‖p‖ * ‖q‖ := by
        simp only [B_quad, Matrix.cons_val_zero]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        have h_1 : ‖ζ 0‖ * (2 * ‖p‖ ^ 2) ≤ 2 * ‖p‖ ^ 2 :=
          mul_le_of_le_one_left (by positivity) hζ0
        have h_2 : ‖ζ 1‖ * (‖p‖ * ‖q‖) ≤ ‖p‖ * ‖q‖ :=
          mul_le_of_le_one_left (by positivity) hζ1
        linarith
      have h1 : ‖B_quad 1‖ ≤ ‖p‖ * ‖q‖ + 2 * ‖q‖ ^ 2 := by
        dsimp only [B_quad]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        have h_1 : ‖ζ 0‖ * (‖p‖ * ‖q‖) ≤ ‖p‖ * ‖q‖ :=
          mul_le_of_le_one_left (by positivity) hζ0
        have h_2 : ‖ζ 1‖ * (2 * ‖q‖ ^ 2) ≤ 2 * ‖q‖ ^ 2 :=
          mul_le_of_le_one_left (by positivity) hζ1
        linarith
      have hsq_sum : euclidNorm B_quad ^ 2 ≤ 5 * (‖p‖ ^ 2 + ‖q‖ ^ 2) ^ 2 := by
        rw [euclidNorm_sq, Fin.sum_univ_two]
        have hid : 5 * (‖p‖ ^ 2 + ‖q‖ ^ 2) ^ 2 -
            ((2 * ‖p‖ ^ 2 + ‖p‖ * ‖q‖) ^ 2 + (‖p‖ * ‖q‖ + 2 * ‖q‖ ^ 2) ^ 2) =
            (‖p‖ - ‖q‖) ^ 4 + 2 * ‖p‖ ^ 2 * ‖q‖ ^ 2 := by ring
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
          show 0 ≤ (‖p‖ - ‖q‖) ^ 4 + 2 * ‖p‖ ^ 2 * ‖q‖ ^ 2 by positivity]
      have heuc_le : euclidNorm B_quad ≤ Real.sqrt 5 * (‖p‖ ^ 2 + ‖q‖ ^ 2) :=
        (sq_le_sq₀ (euclidNorm_nonneg _) (by positivity)).mp
          (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq_sum)
      have h1' : Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_quad ≤
          (8 / 5) * Real.sqrt 10 * α ^ 2 :=
        calc Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_quad
            ≤ Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * (Real.sqrt 5 * (‖p‖ ^ 2 + ‖q‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left heuc_le (by positivity)
          _ = (Real.sqrt 2 * Real.sqrt 5) * ((1 - ‖w‖ ^ 2) ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2)) := by ring
          _ ≤ Real.sqrt 10 * ((8 / 5) * α ^ 2) := by
              rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 5 = 10 by norm_num]
              exact mul_le_mul_of_nonneg_left (hpq_sum w hw) (Real.sqrt_nonneg _)
          _ = (8 / 5) * Real.sqrt 10 * α ^ 2 := by ring
      have hc_le : (8 / 5 : ℝ) * Real.sqrt 10 ≤ 5.1 :=
        (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      exact h1'.trans (mul_le_mul_of_nonneg_right hc_le (sq_nonneg α))
    rw [hsplit]
    calc Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm (B_lin + B_quad)
        ≤ Real.sqrt 2 * (1 - ‖w‖ ^ 2) ^ 2 * (euclidNorm B_lin + euclidNorm B_quad) :=
          mul_le_mul_of_nonneg_left (euclidNorm_add_le _ _) (by positivity)
      _ ≤ b_t := by dsimp [b_t]; linarith [hB_lin_eucl, hB_quad_eucl]
  have hcomp := pde_solution_bounds_of_slice_bounds (n := 2) le_rfl hS ha_t hb_t hmat hvec
    hu hu0 hgrad0 hz
  have hγ_nn : 0 ≤ (a_t + Real.sqrt (1 + b_t + a_t ^ 2) - 1) / 2 := by
    have h1 : 1 ≤ Real.sqrt (1 + b_t + a_t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + b_t + a_t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a_t])
    linarith
  have ha_eq : lemma33A 2 α ^ 2 = 5.12 * α ^ 2 := by
    rw [lemma33A_def]; norm_num; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hb_eq : lemma33B 2 α = 19.2 * α + 12.8 * α ^ 2 := by
    rw [lemma33B_def, lemma33A_def]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * (3 + 2 * α) * Real.sqrt 2 * (0.8 * (2 : ℝ) * Real.sqrt 2 * α)
        = 3.2 * (3 + 2 * α) * (Real.sqrt 2 * Real.sqrt 2) * α := by ring
      _ = 19.2 * α + 12.8 * α ^ 2 := by rw [hsq2]; ring
  have hdiff : 0 ≤ lemma33B 2 α + lemma33A 2 α ^ 2 - b_t := by
    rw [hb_eq, ha_eq]; dsimp only [b_t]; nlinarith [sq_nonneg α]
  have hsq_crit : (2 * a_t) ^ 2 * (1 + lemma33B 2 α + lemma33A 2 α ^ 2) ≤
      (lemma33B 2 α + lemma33A 2 α ^ 2 - b_t) ^ 2 := by
    rw [hb_eq, ha_eq]; dsimp only [a_t, b_t]
    rw [show (2 * (Real.sqrt 2 * α)) ^ 2 = 8 * α ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring]
    have hid : (19.2 * α + 12.8 * α ^ 2 + 5.12 * α ^ 2 - (13.1 * α + 5.1 * α ^ 2)) ^ 2 -
        8 * α ^ 2 * (1 + (19.2 * α + 12.8 * α ^ 2) + 5.12 * α ^ 2) =
        α ^ 2 * (29.21 + 2.804 * α + 20.9924 * α ^ 2) := by ring
    have hnn : 0 ≤ α ^ 2 * (29.21 + 2.804 * α + 20.9924 * α ^ 2) := by positivity
    linarith
  exact pde_solution_bounds_mono_gamma hz hγ_nn
    (le_lemma33GammaPrinted_of_sq hα ha_t hb_t hdiff hsq_crit) hcomp

end Papers.arxiv_2208_06934

end
