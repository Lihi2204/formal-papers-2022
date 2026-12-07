module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v2),
   https://arxiv.org/abs/2204.00875v2, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_00875.InvolutionTheorem

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Saturation, Optimality, Dominance Comparisons, and Bijection Invariance

This module formalizes the structural properties and remarks accompanying the involution KL–TV
inequality (Eq. (5)) in Domingos S. P. Salazar, *Lower bound for entropy production rate in
stochastic systems far from equilibrium* (`arXiv:2204.00875v2`, Section II, lines 141–150):

* Zero-TV and subsingleton saturation (`involution_klDiv_eq_zero_of_subsingleton`,
  `involution_eq_of_tvDistHalf_eq_zero`).
* Two-level saturating systems on `Fin 2` (`twoLevelInvolutionPMF`, `fin2Swap`) and embedded into
  any countable space with two distinct points (`twoPointEmbeddedPMF`, `twoPointSwap`), proving
  exact saturation `D(P ‖ P') = B(Δ(P, P'))`.
* Optimality / tightness of `involutionKLBound` on `[0, 1)`
  (`exists_saturating_involution_of_mem_Ico`, `involutionKLBound_optimal`).
* Dominance chains showing `B(Δ(P, P'))` refines both Pinsker's inequality `2 Δ(P, P')²` and the
  Bretagnolle–Huber inequality `-ln(1 - Δ(P, P')²)` (`involution_pinsker_dominance`,
  `involution_bretagnolleHuber_dominance`).
* Bijection / system-equivalence invariance under `g : S₁ ≃ S₂` (`conjInvolution`,
  `tvDistHalf_conjInvolution`, `klDiv_conjInvolution`).
* Non-degenerate three-state witness (`fin3WitnessPMF`, `fin3Witness_strict_gap`) exhibiting
  `0 < B(1/4) < D(P ‖ P') = (1/4) ln 2`.

## Main declarations

* `Papers.arxiv_2204_00875.involution_klDiv_eq_zero_of_subsingleton`,
  `Papers.arxiv_2204_00875.involution_eq_of_tvDistHalf_eq_zero`: zero-TV saturation.
* `Papers.arxiv_2204_00875.twoLevelInvolutionPMF`, `Papers.arxiv_2204_00875.fin2Swap`,
  `Papers.arxiv_2204_00875.twoPointEmbeddedPMF`, `Papers.arxiv_2204_00875.twoPointSwap`:
  two-level saturating systems.
* `Papers.arxiv_2204_00875.exists_saturating_involution_of_mem_Ico`,
  `Papers.arxiv_2204_00875.involutionKLBound_optimal`: tightness of `B(w)` among all TV lower
  bounds.
* `Papers.arxiv_2204_00875.involution_pinsker_dominance`,
  `Papers.arxiv_2204_00875.involution_bretagnolleHuber_dominance`: comparison hierarchies with
  Pinsker and Bretagnolle–Huber bounds.
* `Papers.arxiv_2204_00875.conjInvolution`, `Papers.arxiv_2204_00875.tvDistHalf_conjInvolution`,
  `Papers.arxiv_2204_00875.klDiv_conjInvolution`: invariance under state-space bijections.
* `Papers.arxiv_2204_00875.fin3WitnessPMF`, `Papers.arxiv_2204_00875.fin3Witness_strict_gap`:
  explicit non-saturating `Fin 3` witness.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v2`):
* Line 141: `involution_klDiv_eq_zero_of_subsingleton`, `involution_eq_of_tvDistHalf_eq_zero`,
  `twoLevelInvolutionPMF`, `fin2Swap`, `twoPointEmbeddedPMF`, `twoPointSwap`,
  `exists_saturating_involution_of_mem_Ico`, `involutionKLBound_optimal`.
* Lines 146–149: `involution_pinsker_dominance`, `eInvolution_pinsker_dominance`,
  `involution_bretagnolleHuber_dominance`, `eInvolution_bretagnolleHuber_dominance`.
* Line 150: `conjInvolution`, `tvDistHalf_conjInvolution`, `klDiv_conjInvolution`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

/-! ### Zero-TV and subsingleton saturation -/

section ZeroTVSaturation

/-- On a `Subsingleton` state space, any `PMF` `P` and self-map `m` satisfy `P.map m = P`, so both
`tvDistHalf` and `klDiv` vanish identically (`paper.tex`, line 141). -/
theorem involution_klDiv_eq_zero_of_subsingleton {S : Type*} [MeasurableSpace S] [Subsingleton S]
    (P : PMF S) (m : S → S) :
    tvDistHalf P.toMeasure (P.map m).toMeasure = 0 ∧
      klDiv P.toMeasure (P.map m).toMeasure = 0 := by
  have hm_id : m = id := funext fun s ↦ Subsingleton.elim (m s) s
  rw [hm_id, PMF.map_id]
  exact ⟨tvDistHalf_self P.toMeasure, klDiv_self P.toMeasure⟩

/-- On a discrete measurable space, vanishing normalized total variation `Δ(P, P.map m) = 0`
implies `P.map m = P` and `klDiv P (P.map m) = 0`. -/
theorem involution_eq_of_tvDistHalf_eq_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) (m : S → S)
    (h0 : tvDistHalf P.toMeasure (P.map m).toMeasure = 0) :
    P.map m = P ∧ klDiv P.toMeasure (P.map m).toMeasure = 0 := by
  have htv0 : MeasureTheory.tvDist P.toMeasure (P.map m).toMeasure = 0 := by
    rw [tvDistHalf_def] at h0; linarith
  have hmeas_eq : P.toMeasure = (P.map m).toMeasure := MeasureTheory.tvDist_eq_zero_iff.mp htv0
  have hpmf : P.map m = P := by
    ext s
    have hsing := congrArg (fun μ : Measure S ↦ μ {s}) hmeas_eq
    simpa [P.toMeasure_apply_singleton s (measurableSet_singleton s),
      (P.map m).toMeasure_apply_singleton s (measurableSet_singleton s)] using hsing.symm
  rw [hpmf]
  exact ⟨rfl, klDiv_self P.toMeasure⟩

end ZeroTVSaturation

/-! ### Two-level saturating systems -/

section TwoLevelSaturation

/-- Two-state probability distribution `(p, 1 - p)` on `Fin 2` for `p ∈ [0, 1]`
(`paper.tex`, line 141). -/
noncomputable def twoLevelInvolutionPMF (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : PMF (Fin 2) :=
  PMF.ofFintype ![ENNReal.ofReal p, ENNReal.ofReal (1 - p)] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `twoLevelInvolutionPMF`. -/
theorem twoLevelInvolutionPMF_def (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoLevelInvolutionPMF p hp =
      PMF.ofFintype ![ENNReal.ofReal p, ENNReal.ofReal (1 - p)] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel,
          ENNReal.ofReal_one]) := by rfl

/-- Mass at state `0` under `twoLevelInvolutionPMF p hp`. -/
@[simp]
theorem twoLevelInvolutionPMF_zero (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoLevelInvolutionPMF p hp 0 = ENNReal.ofReal p := by simp [twoLevelInvolutionPMF_def]

/-- Mass at state `1` under `twoLevelInvolutionPMF p hp`. -/
@[simp]
theorem twoLevelInvolutionPMF_one (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoLevelInvolutionPMF p hp 1 = ENNReal.ofReal (1 - p) := by simp [twoLevelInvolutionPMF_def]

/-- The swap involution `0 ↔ 1` on `Fin 2`. -/
def fin2Swap : Fin 2 → Fin 2 := ⇑(Equiv.swap (0 : Fin 2) 1)

/-- Definitional unfolding of `fin2Swap`. -/
theorem fin2Swap_def : fin2Swap = ⇑(Equiv.swap (0 : Fin 2) 1) := by rfl

/-- `fin2Swap` is an involution on `Fin 2`. -/
theorem fin2Swap_involutive : Function.Involutive fin2Swap := fun i ↦ by fin_cases i <;> decide

/-- `fin2Swap 0 = 1`. -/
@[simp]
theorem fin2Swap_zero : fin2Swap 0 = 1 := by decide

/-- `fin2Swap 1 = 0`. -/
@[simp]
theorem fin2Swap_one : fin2Swap 1 = 0 := by decide

/-- Normalized total variation of `(twoLevelInvolutionPMF p hp, fin2Swap)` equals `|2 * p - 1|`. -/
theorem tvDistHalf_twoLevelInvolutionPMF (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tvDistHalf (twoLevelInvolutionPMF p hp).toMeasure
      ((twoLevelInvolutionPMF p hp).map fin2Swap).toMeasure = |2 * p - 1| := by
  rw [tvDistHalf_pmf_eq_half_sum, Fin.sum_univ_two]
  simp only [pmf_map_involutive_apply _ fin2Swap_involutive, fin2Swap_zero, fin2Swap_one,
    twoLevelInvolutionPMF_zero, twoLevelInvolutionPMF_one, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  rw [show p - (1 - p) = 2 * p - 1 by ring, show 1 - p - p = -(2 * p - 1) by ring, abs_neg]
  ring

/-- For `p ∈ (0, 1)`, the two-level system has finite KL divergence under `fin2Swap`. -/
theorem klDiv_twoLevelInvolutionPMF_ne_top {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    klDiv (twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).toMeasure
      ((twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).map fin2Swap).toMeasure ≠ ∞ := by
  set hp' := Ioo_subset_Icc_self hp
  refine klDiv_ne_top ((pmf_toMeasure_ac_iff (twoLevelInvolutionPMF p hp')
    ((twoLevelInvolutionPMF p hp').map fin2Swap)).mpr fun i hi ↦ ?_) Integrable.of_finite
  rw [pmf_map_involutive_apply _ fin2Swap_involutive] at hi
  fin_cases i
  · change twoLevelInvolutionPMF p hp' (fin2Swap 0) = 0 at hi
    rw [fin2Swap_zero, twoLevelInvolutionPMF_one, ENNReal.ofReal_eq_zero] at hi; linarith [hp.2]
  · change twoLevelInvolutionPMF p hp' (fin2Swap 1) = 0 at hi
    rw [fin2Swap_one, twoLevelInvolutionPMF_zero, ENNReal.ofReal_eq_zero] at hi; linarith [hp.1]

/-- Exact real KL divergence of the two-level system for `p ∈ (0, 1)`:
`D(P ‖ P') = B(|2 * p - 1|)`. -/
theorem toReal_klDiv_twoLevelInvolutionPMF {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (klDiv (twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).toMeasure
      ((twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).map fin2Swap).toMeasure).toReal =
      involutionKLBound |2 * p - 1| := by
  set P := twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)
  rw [← tsum_entropyProdVar_mul_eq_toReal_klDiv P fin2Swap_involutive
    (klDiv_twoLevelInvolutionPMF_ne_top hp), tsum_fintype, Fin.sum_univ_two]
  have h1p_gt : 0 < 1 - p := sub_pos.mpr hp.2
  have hP0_ne : P 0 ≠ 0 := by simp [P, hp.1]
  have hP1_ne : P 1 ≠ 0 := by simp [P, hp.2]
  have he0 : entropyProdVar P fin2Swap 0 = Real.log (p / (1 - p)) := by
    have hexp := detailed_fluctuation_theorem P fin2Swap hP0_ne (by simpa using hP1_ne)
    simp only [P, fin2Swap_zero, twoLevelInvolutionPMF_zero, twoLevelInvolutionPMF_one,
      ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal h1p_gt.le] at hexp
    exact (Real.log_exp (entropyProdVar P fin2Swap 0)).symm.trans (congrArg Real.log hexp.symm)
  have he1 : entropyProdVar P fin2Swap 1 = -Real.log (p / (1 - p)) := by
    simpa [he0] using entropyProdVar_involutive P fin2Swap_involutive 0
  rw [he0, he1]
  simp only [P, twoLevelInvolutionPMF_zero, twoLevelInvolutionPMF_one,
    ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal h1p_gt.le]
  rw [← sub_mul_log_div_eq_involutionKLBound hp]
  ring

/-- Extended-nonnegative KL divergence of the two-level system for `p ∈ (0, 1)`:
`klDiv P P' = eInvolutionKLBound |2 * p - 1|`. -/
theorem klDiv_twoLevelInvolutionPMF {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    klDiv (twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).toMeasure
      ((twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp)).map fin2Swap).toMeasure =
      eInvolutionKLBound |2 * p - 1| := by
  have habs_lt : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [eInvolutionKLBound_of_lt_one habs_lt, ← toReal_klDiv_twoLevelInvolutionPMF hp,
    ENNReal.ofReal_toReal (klDiv_twoLevelInvolutionPMF_ne_top hp)]

/-- Transposition involution `s₁ ↔ s₂` fixing all other elements of `S` (`paper.tex`, line 141). -/
noncomputable def twoPointSwap {S : Type*} (s₁ s₂ : S) : S → S := by
  classical exact fun s ↦ Equiv.swap s₁ s₂ s

/-- Definitional unfolding of `twoPointSwap`. -/
theorem twoPointSwap_def {S : Type*} (s₁ s₂ : S) :
    twoPointSwap s₁ s₂ = (by classical exact fun s ↦ Equiv.swap s₁ s₂ s) := by rfl

/-- `twoPointSwap s₁ s₂` is an involution on `S`. -/
theorem twoPointSwap_involutive {S : Type*} (s₁ s₂ : S) :
    Function.Involutive (twoPointSwap s₁ s₂) := fun s ↦ by
  classical unfold twoPointSwap; exact Equiv.swap_apply_self s₁ s₂ s

/-- `twoPointSwap s₁ s₂ s₁ = s₂`. -/
@[simp]
theorem twoPointSwap_left {S : Type*} (s₁ s₂ : S) : twoPointSwap s₁ s₂ s₁ = s₂ := by
  classical unfold twoPointSwap; exact Equiv.swap_apply_left s₁ s₂

/-- `twoPointSwap s₁ s₂ s₂ = s₁`. -/
@[simp]
theorem twoPointSwap_right {S : Type*} (s₁ s₂ : S) : twoPointSwap s₁ s₂ s₂ = s₁ := by
  classical unfold twoPointSwap; exact Equiv.swap_apply_right s₁ s₂

/-- `twoPointSwap s₁ s₂ s = s` for `s ≠ s₁` and `s ≠ s₂`. -/
theorem twoPointSwap_of_ne {S : Type*} {s₁ s₂ s : S} (h₁ : s ≠ s₁) (h₂ : s ≠ s₂) :
    twoPointSwap s₁ s₂ s = s := by
  classical unfold twoPointSwap; exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- Two-point probability distribution supported on `{s₁, s₂} ⊆ S` with weights `(p, 1 - p)`
(`paper.tex`, line 141). -/
noncomputable def twoPointEmbeddedPMF {S : Type*} (s₁ s₂ : S) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) : PMF S :=
  (twoLevelInvolutionPMF p hp).map ![s₁, s₂]

/-- Definitional unfolding of `twoPointEmbeddedPMF`. -/
theorem twoPointEmbeddedPMF_def {S : Type*} (s₁ s₂ : S) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoPointEmbeddedPMF s₁ s₂ p hp = (twoLevelInvolutionPMF p hp).map ![s₁, s₂] := by rfl

private lemma vecTwo_injective {S : Type*} {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    Function.Injective ![s₁, s₂] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma pmf_map_injective_apply {α β : Type*} (P : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (P.map f) (f a) = P a := by
  classical
  rw [PMF.map_apply]
  simp_rw [show ∀ x : α, f a = f x ↔ x = a from fun x ↦ ⟨fun h ↦ (hf h).symm, fun h ↦ by rw [h]⟩]
  exact tsum_ite_eq a (fun x ↦ P x)

private lemma pmf_map_apply_of_notMem_range {α β : Type*} (P : PMF α) {f : α → β} {b : β}
    (hb : b ∉ Set.range f) : (P.map f) b = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro a
  simp [show b ≠ f a from fun h ↦ hb ⟨a, h.symm⟩]

/-- Mass at `s₁` under `twoPointEmbeddedPMF s₁ s₂ p hp` when `s₁ ≠ s₂`. -/
theorem twoPointEmbeddedPMF_apply_left {S : Type*} {s₁ s₂ : S} (hne : s₁ ≠ s₂) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    twoPointEmbeddedPMF s₁ s₂ p hp s₁ = ENNReal.ofReal p := by
  simpa [twoPointEmbeddedPMF_def] using
    pmf_map_injective_apply (twoLevelInvolutionPMF p hp) (vecTwo_injective hne) 0

/-- Mass at `s₂` under `twoPointEmbeddedPMF s₁ s₂ p hp` when `s₁ ≠ s₂`. -/
theorem twoPointEmbeddedPMF_apply_right {S : Type*} {s₁ s₂ : S} (hne : s₁ ≠ s₂) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    twoPointEmbeddedPMF s₁ s₂ p hp s₂ = ENNReal.ofReal (1 - p) := by
  simpa [twoPointEmbeddedPMF_def] using
    pmf_map_injective_apply (twoLevelInvolutionPMF p hp) (vecTwo_injective hne) 1

/-- Mass outside `{s₁, s₂}` vanishes under `twoPointEmbeddedPMF s₁ s₂ p hp`. -/
theorem twoPointEmbeddedPMF_apply_of_ne {S : Type*} {s₁ s₂ s : S} (h₁ : s ≠ s₁) (h₂ : s ≠ s₂)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoPointEmbeddedPMF s₁ s₂ p hp s = 0 := by
  rw [twoPointEmbeddedPMF_def]
  refine pmf_map_apply_of_notMem_range _ ?_
  rintro ⟨i, rfl⟩; fin_cases i <;> simp_all

private lemma twoPointEmbeddedPMF_map_twoPointSwap {S : Type*} (s₁ s₂ : S) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    (twoPointEmbeddedPMF s₁ s₂ p hp).map (twoPointSwap s₁ s₂) =
      ((twoLevelInvolutionPMF p hp).map fin2Swap).map ![s₁, s₂] := by
  rw [twoPointEmbeddedPMF_def, PMF.map_comp, PMF.map_comp]
  congr 1; ext i; fin_cases i <;> simp

private lemma klDiv_pmf_map_injective {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P Q : PMF α) {f : α → β} (hf : Function.Injective f) :
    klDiv (P.map f).toMeasure (Q.map f).toMeasure = klDiv P.toMeasure Q.toMeasure := by
  have hf_meas : Measurable f := measurable_of_countable_top f
  have hle1 : klDiv (P.map f).toMeasure (Q.map f).toMeasure ≤ klDiv P.toMeasure Q.toMeasure := by
    rw [← PMF.toMeasure_map f P hf_meas, ← PMF.toMeasure_map f Q hf_meas]
    exact klDiv_map_le P.toMeasure Q.toMeasure hf_meas
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    classical
    let g : β → α := fun b ↦ if hb : ∃ a : α, f a = b then hb.choose else a₀
    have hgf : g ∘ f = id := by
      ext a
      have hex : ∃ x : α, f x = f a := ⟨a, rfl⟩
      dsimp [g]; rw [dite_eq_left hex]; exact hf hex.choose_spec
    have hg_meas : Measurable g := measurable_of_countable_top g
    have hP_back : (P.map f).map g = P := by rw [PMF.map_comp, hgf, PMF.map_id]
    have hQ_back : (Q.map f).map g = Q := by rw [PMF.map_comp, hgf, PMF.map_id]
    have hle2 : klDiv P.toMeasure Q.toMeasure ≤ klDiv (P.map f).toMeasure (Q.map f).toMeasure := by
      have hstep := klDiv_map_le (P.map f).toMeasure (Q.map f).toMeasure hg_meas
      rwa [PMF.toMeasure_map g (P.map f) hg_meas, PMF.toMeasure_map g (Q.map f) hg_meas,
        hP_back, hQ_back] at hstep
    exact le_antisymm hle1 hle2
  · have hPQ : P = Q := by ext a; exact False.elim (hα ⟨a⟩)
    subst hPQ; simp [klDiv_self]

private lemma tvDistHalf_pmf_map_injective {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P Q : PMF α) {f : α → β} (hf : Function.Injective f) :
    tvDistHalf (P.map f).toMeasure (Q.map f).toMeasure = tvDistHalf P.toMeasure Q.toMeasure := by
  rw [tvDistHalf_pmf_eq_half_tsum, tvDistHalf_pmf_eq_half_tsum]
  congr 1
  set F : β → ℝ := fun b ↦ |((P.map f) b).toReal - ((Q.map f) b).toReal|
  have hsum_F : Summable F :=
    ((ENNReal.summable_toReal (P.map f).tsum_coe_ne_top).sub
      (ENNReal.summable_toReal (Q.map f).tsum_coe_ne_top)).abs
  have hcomp_eq : (fun a : α ↦ |(P a).toReal - (Q a).toReal|) = fun a ↦ F (f a) := by
    ext a; dsimp [F]; rw [pmf_map_injective_apply P hf a, pmf_map_injective_apply Q hf a]
  rw [hcomp_eq]
  have hle1 : ∑' a : α, F (f a) ≤ ∑' b : β, F b :=
    tsum_comp_le_tsum_of_inj hsum_F (fun _ ↦ abs_nonneg _) hf
  let S := {b : β // b ∈ Set.range f}
  let e : α ≃ S := Equiv.ofInjective f hf
  have hle2 : ∑' b : β, F b ≤ ∑' a : α, F (f a) := by
    have hvanish : ∀ b : β, b ∉ Set.range f → F b = 0 := fun b hnr ↦ by
      dsimp [F]; rw [pmf_map_apply_of_notMem_range P hnr, pmf_map_apply_of_notMem_range Q hnr]; simp
    have hind : F = (Set.range f).indicator F := by
      ext b
      by_cases hb : b ∈ Set.range f
      · rw [Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem hb, hvanish b hb]
    have heq : ∑' b : β, F b = ∑' a : α, F (f a) := by
      calc ∑' b : β, F b
          = ∑' b : β, (Set.range f).indicator F b := by rw [← hind]
        _ = ∑' b : S, F b.1 := (tsum_subtype (Set.range f) F).symm
        _ = ∑' a : α, F (e a).1 := (Equiv.tsum_eq e (fun b : S ↦ F b.1)).symm
        _ = ∑' a : α, F (f a) := rfl
    exact heq.le
  exact le_antisymm hle2 hle1

/-- Normalized total variation of `(twoPointEmbeddedPMF, twoPointSwap)` on any countable space `S`
with `s₁ ≠ s₂` equals `|2 * p - 1|` (`paper.tex`, line 141). -/
theorem tvDistHalf_twoPointEmbeddedPMF {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {s₁ s₂ : S} (hne : s₁ ≠ s₂) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tvDistHalf (twoPointEmbeddedPMF s₁ s₂ p hp).toMeasure
      ((twoPointEmbeddedPMF s₁ s₂ p hp).map (twoPointSwap s₁ s₂)).toMeasure = |2 * p - 1| := by
  rw [twoPointEmbeddedPMF_map_twoPointSwap, twoPointEmbeddedPMF_def,
    tvDistHalf_pmf_map_injective _ _ (vecTwo_injective hne), tvDistHalf_twoLevelInvolutionPMF]

/-- Exact KL divergence of the two-point embedded system on any countable space `S` with `s₁ ≠ s₂`:
`klDiv P P' = ENNReal.ofReal (involutionKLBound |2 * p - 1|)` (`paper.tex`, line 141). -/
theorem klDiv_twoPointEmbeddedPMF {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {s₁ s₂ : S} (hne : s₁ ≠ s₂) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    klDiv (twoPointEmbeddedPMF s₁ s₂ p (Ioo_subset_Icc_self hp)).toMeasure
      ((twoPointEmbeddedPMF s₁ s₂ p (Ioo_subset_Icc_self hp)).map
        (twoPointSwap s₁ s₂)).toMeasure =
      ENNReal.ofReal (involutionKLBound |2 * p - 1|) := by
  have habs_lt : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [twoPointEmbeddedPMF_map_twoPointSwap, twoPointEmbeddedPMF_def,
    klDiv_pmf_map_injective _ _ (vecTwo_injective hne), klDiv_twoLevelInvolutionPMF hp,
    eInvolutionKLBound_of_lt_one habs_lt]

/-- Real KL divergence of the two-point embedded system on any countable space `S` with `s₁ ≠ s₂`:
`(klDiv P P').toReal = involutionKLBound |2 * p - 1|`. -/
theorem toReal_klDiv_twoPointEmbeddedPMF {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {s₁ s₂ : S} (hne : s₁ ≠ s₂) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (klDiv (twoPointEmbeddedPMF s₁ s₂ p (Ioo_subset_Icc_self hp)).toMeasure
      ((twoPointEmbeddedPMF s₁ s₂ p (Ioo_subset_Icc_self hp)).map
        (twoPointSwap s₁ s₂)).toMeasure).toReal =
      involutionKLBound |2 * p - 1| := by
  rw [klDiv_twoPointEmbeddedPMF hne hp, ENNReal.toReal_ofReal (involutionKLBound_nonneg _)]

end TwoLevelSaturation

/-! ### Optimality and tightness of `involutionKLBound` -/

section Optimality

/-- Every prescribed normalized total variation `w ∈ [0, 1)` is realized with equality
`D(P ‖ P') = B(w)` by a two-state involutive system (`paper.tex`, line 141). -/
theorem exists_saturating_involution_of_mem_Ico {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    ∃ (P : PMF (Fin 2)) (m : Fin 2 → Fin 2), Function.Involutive m ∧
      tvDistHalf P.toMeasure (P.map m).toMeasure = w ∧
      klDiv P.toMeasure (P.map m).toMeasure ≠ ∞ ∧
      (klDiv P.toMeasure (P.map m).toMeasure).toReal = involutionKLBound w := by
  set p : ℝ := (1 + w) / 2
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [p]; linarith [hw.1], by dsimp [p]; linarith [hw.2]⟩
  have habs : |2 * p - 1| = w := by rw [show 2 * p - 1 = w by dsimp [p]; ring, abs_of_nonneg hw.1]
  refine ⟨twoLevelInvolutionPMF p (Ioo_subset_Icc_self hp), fin2Swap, fin2Swap_involutive, ?_,
    klDiv_twoLevelInvolutionPMF_ne_top hp, ?_⟩
  · rw [tvDistHalf_twoLevelInvolutionPMF, habs]
  · rw [toReal_klDiv_twoLevelInvolutionPMF hp, habs]

/-- Every prescribed `w ∈ [0, 1)` is saturated on any nontrivial countable discrete space `S`
(`paper.tex`, line 141). -/
theorem exists_saturating_involution_of_nontrivial {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nontrivial S]
    {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    ∃ (P : PMF S) (m : S → S), Function.Involutive m ∧
      tvDistHalf P.toMeasure (P.map m).toMeasure = w ∧
      klDiv P.toMeasure (P.map m).toMeasure ≠ ∞ ∧
      (klDiv P.toMeasure (P.map m).toMeasure).toReal = involutionKLBound w := by
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  set p : ℝ := (1 + w) / 2
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [p]; linarith [hw.1], by dsimp [p]; linarith [hw.2]⟩
  have habs : |2 * p - 1| = w := by rw [show 2 * p - 1 = w by dsimp [p]; ring, abs_of_nonneg hw.1]
  refine ⟨twoPointEmbeddedPMF s₁ s₂ p (Ioo_subset_Icc_self hp), twoPointSwap s₁ s₂,
    twoPointSwap_involutive s₁ s₂, ?_, ?_, ?_⟩
  · rw [tvDistHalf_twoPointEmbeddedPMF hne, habs]
  · rw [klDiv_twoPointEmbeddedPMF hne hp]; exact ENNReal.ofReal_ne_top
  · rw [toReal_klDiv_twoPointEmbeddedPMF hne hp, habs]

/-- **Optimality of `involutionKLBound`** (`paper.tex`, line 141): any lower bound `B_star` valid
for all finite-KL involutive pairs on `Fin 2` satisfies `B_star w ≤ involutionKLBound w` for every
`w ∈ [0, 1)`. -/
theorem involutionKLBound_optimal {B_star : ℝ → ℝ}
    (hbound : ∀ (P : PMF (Fin 2)) (m : Fin 2 → Fin 2), Function.Involutive m →
      klDiv P.toMeasure (P.map m).toMeasure ≠ ∞ →
      B_star (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
        (klDiv P.toMeasure (P.map m).toMeasure).toReal)
    {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    B_star w ≤ involutionKLBound w := by
  obtain ⟨P, m, hm, htv, hfin, hkl⟩ := exists_saturating_involution_of_mem_Ico hw
  have hle := hbound P m hm hfin
  rwa [htv, hkl] at hle

end Optimality

/-! ### Comparison chains with Pinsker and Bretagnolle–Huber bounds -/

section DominanceChains

/-- Algebraic bridge between `TauCeti`'s squared extended total variation `etvDist μ ν ^ 2` and
`ENNReal.ofReal ((2 * tvDistHalf μ ν) ^ 2)`. -/
theorem etvDist_sq_eq_ofReal_two_mul_tvDistHalf_sq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.etvDist μ ν ^ 2 = ENNReal.ofReal ((2 * tvDistHalf μ ν) ^ 2) := by
  have hetv : MeasureTheory.etvDist μ ν = ENNReal.ofReal (2 * tvDistHalf μ ν) := by
    rw [tvDistHalf_def, mul_div_cancel₀ _ (by norm_num), MeasureTheory.ofReal_tvDist]
  rw [hetv, sq, sq, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (tvDistHalf_nonneg μ ν))]

/-- Factored form `etvDist μ ν ^ 2 = 2 * ENNReal.ofReal (2 * tvDistHalf μ ν ^ 2)`. -/
theorem etvDist_sq_eq_two_mul_ofReal_two_mul_tvDistHalf_sq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.etvDist μ ν ^ 2 =
      2 * ENNReal.ofReal (2 * tvDistHalf μ ν ^ 2) := by
  rw [etvDist_sq_eq_ofReal_two_mul_tvDistHalf_sq,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- Pinsker's inequality in `tvDistHalf` normalization deduced directly from
`TauCeti.etvDist_sq_le_two_mul_klDiv`. -/
theorem ofReal_two_mul_tvDistHalf_sq_le_klDiv_of_pinsker {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (2 * tvDistHalf μ ν ^ 2) ≤ klDiv μ ν := by
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [etvDist_sq_eq_two_mul_ofReal_two_mul_tvDistHalf_sq, mul_comm 2, mul_comm 2 (klDiv μ ν)]
    at hpinsker
  have hdiv := ENNReal.div_le_div_right hpinsker 2
  rwa [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num),
    ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hdiv

private lemma tvDistHalf_mem_Ioo_of_klDiv_ne_top {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    tvDistHalf P.toMeasure (P.map m).toMeasure ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
  have hsupp : ∀ s : S, P s = 0 → P (m s) = 0 := fun s hs ↦ by
    have h1 := (pmf_toMeasure_ac_iff P (P.map m)).mp h_ac (m s)
      (by simpa [pmf_map_involutive_apply P hm, hm s] using hs)
    simpa [pmf_map_involutive_apply P hm, hm s] using h1
  exact ⟨by linarith [tvDistHalf_nonneg P.toMeasure (P.map m).toMeasure],
    tvDistHalf_lt_one_of_ac P hm hsupp⟩

/-- **Pinsker dominance chain (`ℝ` form)** (`paper.tex`, lines 146–148):
`2 * Δ(P, P')² ≤ B(Δ(P, P')) ≤ (klDiv P P').toReal` when `klDiv P P' ≠ ∞`. -/
theorem involution_pinsker_dominance {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    2 * tvDistHalf P.toMeasure (P.map m).toMeasure ^ 2 ≤
        involutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ∧
      involutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
        (klDiv P.toMeasure (P.map m).toMeasure).toReal :=
  ⟨two_mul_sq_le_involutionKLBound (tvDistHalf_mem_Ioo_of_klDiv_ne_top P hm hfin),
    involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf P hm hfin⟩

/-- **Pinsker dominance chain (`ℝ≥0∞` form)** (`paper.tex`, lines 146–148):
`ENNReal.ofReal (2 * Δ(P, P')²) ≤ eInvolutionKLBound (Δ(P, P')) ≤ klDiv P P'`. -/
theorem eInvolution_pinsker_dominance {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m) :
    ENNReal.ofReal (2 * tvDistHalf P.toMeasure (P.map m).toMeasure ^ 2) ≤
        eInvolutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ∧
      eInvolutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
        klDiv P.toMeasure (P.map m).toMeasure :=
  ⟨ofReal_two_mul_sq_le_eInvolutionKLBound (tvDistHalf_nonneg _ _),
    eInvolutionKLBound_tvDistHalf_le_klDiv_pmf P hm⟩

/-- Equivalence between `-log (1 - tvDist μ ν ^ 2 / 4)` and `-log (1 - tvDistHalf μ ν ^ 2)`. -/
theorem neg_log_one_sub_tvDist_sq_div_four_eq_tvDistHalf {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) :
    -Real.log (1 - MeasureTheory.tvDist μ ν ^ 2 / 4) =
      -Real.log (1 - tvDistHalf μ ν ^ 2) := by
  congr 2; rw [tvDistHalf_def]; ring

/-- Bretagnolle–Huber inequality in `tvDistHalf` normalization deduced from
`InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv`. -/
theorem ofReal_neg_log_one_sub_tvDistHalf_sq_le_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htv : tvDistHalf μ ν < 1) :
    ENNReal.ofReal (-Real.log (1 - tvDistHalf μ ν ^ 2)) ≤ klDiv μ ν := by
  have htv2 : MeasureTheory.tvDist μ ν < 2 := by rw [tvDistHalf_def] at htv; linarith
  simpa [neg_log_one_sub_tvDist_sq_div_four_eq_tvDistHalf] using
    InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv
      (μ := μ) (ν := ν) htv2

/-- **Bretagnolle–Huber dominance chain (`ℝ` form)** (`paper.tex`, line 148):
`-ln(1 - Δ(P, P')²) ≤ B(Δ(P, P')) ≤ (klDiv P P').toReal` when `klDiv P P' ≠ ∞`. -/
theorem involution_bretagnolleHuber_dominance {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    -Real.log (1 - tvDistHalf P.toMeasure (P.map m).toMeasure ^ 2) ≤
        involutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ∧
      involutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
        (klDiv P.toMeasure (P.map m).toMeasure).toReal :=
  ⟨neg_log_one_sub_sq_le_involutionKLBound (tvDistHalf_mem_Ioo_of_klDiv_ne_top P hm hfin),
    involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf P hm hfin⟩

/-- **Bretagnolle–Huber dominance chain (`ℝ≥0∞` form)** (`paper.tex`, line 148), refining
`InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv` via
`eInvolutionKLBound`. -/
theorem eInvolution_bretagnolleHuber_dominance {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (htv : tvDistHalf P.toMeasure (P.map m).toMeasure < 1) :
    ENNReal.ofReal
        (-Real.log (1 - MeasureTheory.tvDist P.toMeasure (P.map m).toMeasure ^ 2 / 4)) ≤
        eInvolutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ∧
      eInvolutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
        klDiv P.toMeasure (P.map m).toMeasure := by
  have hmem : tvDistHalf P.toMeasure (P.map m).toMeasure ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [tvDistHalf_nonneg P.toMeasure (P.map m).toMeasure], htv⟩
  refine ⟨?_, eInvolutionKLBound_tvDistHalf_le_klDiv_pmf P hm⟩
  rw [neg_log_one_sub_tvDist_sq_div_four_eq_tvDistHalf, eInvolutionKLBound_of_lt_one htv]
  exact ENNReal.ofReal_le_ofReal (neg_log_one_sub_sq_le_involutionKLBound hmem)

end DominanceChains

/-! ### Bijection and system-equivalence invariance -/

section BijectionInvariance

/-- Conjugate self-map `g ∘ m ∘ g⁻¹` transported across a bijection `g : S₁ ≃ S₂`
(`paper.tex`, line 150). -/
def conjInvolution {S₁ S₂ : Type*} (g : S₁ ≃ S₂) (m : S₁ → S₁) : S₂ → S₂ :=
  fun y ↦ g (m (g.symm y))

/-- Definitional unfolding of `conjInvolution`. -/
theorem conjInvolution_def {S₁ S₂ : Type*} (g : S₁ ≃ S₂) (m : S₁ → S₁) :
    conjInvolution g m = fun y ↦ g (m (g.symm y)) := by rfl

/-- Conjugation by a bijection `g : S₁ ≃ S₂` preserves involutivity (`paper.tex`, line 150). -/
theorem conjInvolution_involutive {S₁ S₂ : Type*} (g : S₁ ≃ S₂) {m : S₁ → S₁}
    (hm : Function.Involutive m) :
    Function.Involutive (conjInvolution g m) := fun y ↦ by
  simp [conjInvolution_def, hm (g.symm y)]

/-- Pushing forward `P.map g` along `conjInvolution g m` commutes with `g`:
`(P.map g).map (conjInvolution g m) = (P.map m).map g`. -/
theorem pmf_map_conjInvolution {S₁ S₂ : Type*} (P : PMF S₁) (g : S₁ ≃ S₂) (m : S₁ → S₁) :
    (P.map g).map (conjInvolution g m) = (P.map m).map g := by
  rw [PMF.map_comp, PMF.map_comp]; congr 1; ext s; simp [conjInvolution_def]

/-- Bijection invariance of `tvDistHalf` for `PMF` pushforwards along `g : S₁ ≃ S₂`. -/
theorem tvDistHalf_pmf_map_equiv {S₁ S₂ : Type*} [Countable S₁] [MeasurableSpace S₁]
    [MeasurableSingletonClass S₁] [Countable S₂] [MeasurableSpace S₂]
    [MeasurableSingletonClass S₂] (P Q : PMF S₁) (g : S₁ ≃ S₂) :
    tvDistHalf (P.map g).toMeasure (Q.map g).toMeasure = tvDistHalf P.toMeasure Q.toMeasure :=
  tvDistHalf_pmf_map_injective P Q g.injective

/-- Bijection invariance of `klDiv` for `PMF` pushforwards along `g : S₁ ≃ S₂`, proved via
data processing (`klDiv_map_le`) in both directions. -/
theorem klDiv_pmf_map_equiv {S₁ S₂ : Type*} [Countable S₁] [MeasurableSpace S₁]
    [MeasurableSingletonClass S₁] [Countable S₂] [MeasurableSpace S₂]
    [MeasurableSingletonClass S₂] (P Q : PMF S₁) (g : S₁ ≃ S₂) :
    klDiv (P.map g).toMeasure (Q.map g).toMeasure = klDiv P.toMeasure Q.toMeasure := by
  have hg : Measurable (⇑g) := measurable_of_countable_top g
  have hgs : Measurable (⇑g.symm) := measurable_of_countable_top g.symm
  have hle1 : klDiv (P.map g).toMeasure (Q.map g).toMeasure ≤ klDiv P.toMeasure Q.toMeasure := by
    rw [← PMF.toMeasure_map (⇑g) P hg, ← PMF.toMeasure_map (⇑g) Q hg]
    exact klDiv_map_le P.toMeasure Q.toMeasure hg
  have hP_back : (P.map g).map g.symm = P := by
    rw [PMF.map_comp]; convert PMF.map_id P; ext s; simp
  have hQ_back : (Q.map g).map g.symm = Q := by
    rw [PMF.map_comp]; convert PMF.map_id Q; ext s; simp
  have hle2 : klDiv P.toMeasure Q.toMeasure ≤ klDiv (P.map g).toMeasure (Q.map g).toMeasure := by
    have hstep := klDiv_map_le (P.map g).toMeasure (Q.map g).toMeasure hgs
    rwa [PMF.toMeasure_map (⇑g.symm) (P.map g) hgs, PMF.toMeasure_map (⇑g.symm) (Q.map g) hgs,
      hP_back, hQ_back] at hstep
  exact le_antisymm hle1 hle2

/-- Normalized total variation is invariant under system equivalence `g : S₁ ≃ S₂`
(`paper.tex`, line 150). -/
theorem tvDistHalf_conjInvolution {S₁ S₂ : Type*} [Countable S₁] [MeasurableSpace S₁]
    [MeasurableSingletonClass S₁] [Countable S₂] [MeasurableSpace S₂]
    [MeasurableSingletonClass S₂] (P : PMF S₁) (g : S₁ ≃ S₂) (m : S₁ → S₁) :
    tvDistHalf (P.map g).toMeasure ((P.map g).map (conjInvolution g m)).toMeasure =
      tvDistHalf P.toMeasure (P.map m).toMeasure := by
  rw [pmf_map_conjInvolution, tvDistHalf_pmf_map_equiv]

/-- Kullback–Leibler divergence is invariant under system equivalence `g : S₁ ≃ S₂`
(`paper.tex`, line 150). -/
theorem klDiv_conjInvolution {S₁ S₂ : Type*} [Countable S₁] [MeasurableSpace S₁]
    [MeasurableSingletonClass S₁] [Countable S₂] [MeasurableSpace S₂]
    [MeasurableSingletonClass S₂] (P : PMF S₁) (g : S₁ ≃ S₂) (m : S₁ → S₁) :
    klDiv (P.map g).toMeasure ((P.map g).map (conjInvolution g m)).toMeasure =
      klDiv P.toMeasure (P.map m).toMeasure := by
  rw [pmf_map_conjInvolution, klDiv_pmf_map_equiv]

/-- Universality of the involution KL–TV bound under bijections `g : S₁ ≃ S₂`
(`paper.tex`, line 150). -/
theorem involutionKLBound_conjInvolution_le_klDiv {S₁ S₂ : Type*}
    [Countable S₂] [MeasurableSpace S₂]
    [MeasurableSingletonClass S₂] (P : PMF S₁) (g : S₁ ≃ S₂) {m : S₁ → S₁}
    (hm : Function.Involutive m) :
    eInvolutionKLBound
        (tvDistHalf (P.map g).toMeasure ((P.map g).map (conjInvolution g m)).toMeasure) ≤
      klDiv (P.map g).toMeasure ((P.map g).map (conjInvolution g m)).toMeasure :=
  eInvolutionKLBound_tvDistHalf_le_klDiv_pmf (P.map g) (conjInvolution_involutive g hm)

end BijectionInvariance

/-! ### Non-degenerate three-state witness -/

section Fin3Witness

/-- Three-state probability distribution `P = ![1/2, 1/4, 1/4]` on `Fin 3`. -/
noncomputable def fin3WitnessPMF : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 4), ENNReal.ofReal (1 / 4)] (by
    rw [Fin.sum_univ_three]
    change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- Definitional unfolding of `fin3WitnessPMF`. -/
theorem fin3WitnessPMF_def :
    fin3WitnessPMF =
      PMF.ofFintype ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 4), ENNReal.ofReal (1 / 4)] (by
        rw [Fin.sum_univ_three]
        change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num) := by rfl

@[simp]
private lemma fin3WitnessPMF_zero : fin3WitnessPMF 0 = ENNReal.ofReal (1 / 2) := by
  simp [fin3WitnessPMF_def]

@[simp]
private lemma fin3WitnessPMF_one : fin3WitnessPMF 1 = ENNReal.ofReal (1 / 4) := by
  simp [fin3WitnessPMF_def]

@[simp]
private lemma fin3WitnessPMF_two : fin3WitnessPMF 2 = ENNReal.ofReal (1 / 4) := by
  rw [fin3WitnessPMF_def, PMF.ofFintype_apply]; rfl

/-- The involution `Equiv.swap 0 1` on `Fin 3` swapping states `0` and `1` while fixing `2`. -/
def fin3WitnessInvolution : Fin 3 → Fin 3 := ⇑(Equiv.swap (0 : Fin 3) 1)

/-- Definitional unfolding of `fin3WitnessInvolution`. -/
theorem fin3WitnessInvolution_def : fin3WitnessInvolution = ⇑(Equiv.swap (0 : Fin 3) 1) := by rfl

/-- `fin3WitnessInvolution` is an involution on `Fin 3`. -/
theorem fin3WitnessInvolution_involutive : Function.Involutive fin3WitnessInvolution := fun i ↦ by
  fin_cases i <;> decide

@[simp]
private lemma fin3WitnessInvolution_zero : fin3WitnessInvolution 0 = 1 := by decide

@[simp]
private lemma fin3WitnessInvolution_one : fin3WitnessInvolution 1 = 0 := by decide

@[simp]
private lemma fin3WitnessInvolution_two : fin3WitnessInvolution 2 = 2 := by decide

/-- Normalized total variation of `fin3WitnessPMF` under `fin3WitnessInvolution` equals `1 / 4`. -/
theorem tvDistHalf_fin3Witness :
    tvDistHalf fin3WitnessPMF.toMeasure
      (fin3WitnessPMF.map fin3WitnessInvolution).toMeasure = 1 / 4 := by
  rw [tvDistHalf_pmf_eq_half_sum, Fin.sum_univ_three]
  simp only [pmf_map_involutive_apply _ fin3WitnessInvolution_involutive,
    fin3WitnessInvolution_zero, fin3WitnessInvolution_one, fin3WitnessInvolution_two,
    fin3WitnessPMF_zero, fin3WitnessPMF_one, fin3WitnessPMF_two,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

/-- `fin3WitnessPMF` has finite KL divergence under `fin3WitnessInvolution`. -/
theorem klDiv_fin3Witness_ne_top :
    klDiv fin3WitnessPMF.toMeasure (fin3WitnessPMF.map fin3WitnessInvolution).toMeasure ≠ ∞ := by
  refine klDiv_ne_top ((pmf_toMeasure_ac_iff fin3WitnessPMF
    (fin3WitnessPMF.map fin3WitnessInvolution)).mpr fun i hi ↦ ?_) Integrable.of_finite
  rw [pmf_map_involutive_apply fin3WitnessPMF fin3WitnessInvolution_involutive] at hi
  fin_cases i
  · change fin3WitnessPMF (fin3WitnessInvolution 0) = 0 at hi; simp at hi
  · change fin3WitnessPMF (fin3WitnessInvolution 1) = 0 at hi; simp at hi
  · change fin3WitnessPMF (fin3WitnessInvolution 2) = 0 at hi; simp at hi

/-- Exact real KL divergence of `fin3WitnessPMF` under `fin3WitnessInvolution` equals
`(1 / 4) * log 2`. -/
theorem toReal_klDiv_fin3Witness :
    (klDiv fin3WitnessPMF.toMeasure
      (fin3WitnessPMF.map fin3WitnessInvolution).toMeasure).toReal = (1 / 4) * Real.log 2 := by
  rw [← tsum_entropyProdVar_mul_eq_toReal_klDiv fin3WitnessPMF fin3WitnessInvolution_involutive
    klDiv_fin3Witness_ne_top, tsum_fintype, Fin.sum_univ_three]
  have hP0_ne : fin3WitnessPMF 0 ≠ 0 := by simp
  have he0 : entropyProdVar fin3WitnessPMF fin3WitnessInvolution 0 = Real.log 2 := by
    have hexp := detailed_fluctuation_theorem fin3WitnessPMF fin3WitnessInvolution hP0_ne (by simp)
    simp only [fin3WitnessInvolution_zero, fin3WitnessPMF_zero, fin3WitnessPMF_one,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hexp
    have hexp' : Real.exp (entropyProdVar fin3WitnessPMF fin3WitnessInvolution 0) = 2 := by
      linarith
    exact (Real.log_exp _).symm.trans (congrArg Real.log hexp')
  have he1 : entropyProdVar fin3WitnessPMF fin3WitnessInvolution 1 = -Real.log 2 := by
    simpa [he0] using entropyProdVar_involutive fin3WitnessPMF fin3WitnessInvolution_involutive 0
  have he2 : entropyProdVar fin3WitnessPMF fin3WitnessInvolution 2 = 0 := by
    have hinv := entropyProdVar_involutive fin3WitnessPMF fin3WitnessInvolution_involutive 2
    rw [fin3WitnessInvolution_two] at hinv; linarith
  rw [he0, he1, he2]
  simp only [fin3WitnessPMF_zero, fin3WitnessPMF_one, fin3WitnessPMF_two,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

/-- Non-degenerate three-state gap: `0 < B(1/4) < D(P ‖ P')` for `P = ![1/2, 1/4, 1/4]`. -/
theorem fin3Witness_strict_gap :
    0 < involutionKLBound (1 / 4) ∧
      involutionKLBound (1 / 4) <
        (klDiv fin3WitnessPMF.toMeasure
          (fin3WitnessPMF.map fin3WitnessInvolution).toMeasure).toReal := by
  refine ⟨involutionKLBound_pos_of_mem_Ioo_ne_zero ⟨by norm_num, by norm_num⟩ (by norm_num), ?_⟩
  rw [toReal_klDiv_fin3Witness, involutionKLBound_eq_mul_log_div ⟨by norm_num, by norm_num⟩]
  have hlog : Real.log ((1 + 1 / 4 : ℝ) / (1 - 1 / 4)) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Fin3Witness

end Papers.arxiv_2204_00875
