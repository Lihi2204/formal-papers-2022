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


public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain

/-!
# Sub-Markov Kernels and the Rejection Transition Sub-Kernel

Foundational definitions and basic APIs for Section 3 of Charly Andral, Randal Douc, Hugo Marival,
and Christian P. Robert, *The Importance Markov Chain* (`arXiv:2207.08271`,
`arxiv2_main.tex`, lines 335–385):
1. `Papers.«arxiv-2207.08271».IsSubMarkovKernel` and closure under composition and powers.
2. Step kernels `Papers.«arxiv-2207.08271».rejectionAcceptKernel` and
   `Papers.«arxiv-2207.08271».rejectionRejectKernel`, and the rejection transition sub-kernel
   `Papers.«arxiv-2207.08271».rejectionSubKernel` with trajectory series, telescoping mass,
   `IsMarkovKernel` criteria, and Bellman equations.

## Main declarations

* `Papers.«arxiv-2207.08271».IsSubMarkovKernel`, `Papers.«arxiv-2207.08271».isSubMarkovKernel_iff`,
  `Papers.«arxiv-2207.08271».measure_le_one_of_isSubMarkovKernel`,
  `Papers.«arxiv-2207.08271».rejectionAcceptKernel`,
  `Papers.«arxiv-2207.08271».rejectionRejectKernel`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel`.
* `Papers.«arxiv-2207.08271».lintegral_rejectionSubKernel`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_of_integrable`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_of_bdd`,
  `Papers.«arxiv-2207.08271».rejectionSubKernel_univ_eq_sub_iInf`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_rejectionSubKernel`,
  `Papers.«arxiv-2207.08271».lintegral_rejectionSubKernel_eq_add`,
  `Papers.«arxiv-2207.08271».integral_rejectionSubKernel_eq_add`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{eq:def:rej}`: `rejectionSubKernel`, `lintegral_rejectionSubKernel`,
    `integral_rejectionSubKernel_of_integrable`, `integral_rejectionSubKernel_of_bdd`,
    `rejectionSubKernel_univ_eq_sub_iInf`, `isMarkovKernel_rejectionSubKernel`.
  * `\label{eq:S recursive}`: `lintegral_rejectionSubKernel_eq_add`,
    `integral_rejectionSubKernel_eq_add`.

-/

public section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### Sub-Markov Kernels -/

section SubMarkovKernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A kernel `κ : Kernel α β` is a *sub-Markov kernel* if every transition measure `κ a` assigns
total mass at most `1` to `Set.univ`. -/
class IsSubMarkovKernel (κ : Kernel α β) : Prop where
  /-- Every slice `κ a` assigns mass at most `1` to the whole space. -/
  measure_univ_le_one : ∀ a, κ a Set.univ ≤ 1

@[simp, grind =]
theorem isSubMarkovKernel_iff {κ : Kernel α β} : IsSubMarkovKernel κ ↔ ∀ a, κ a Set.univ ≤ 1 :=
  ⟨fun h ↦ h.measure_univ_le_one, fun h ↦ ⟨h⟩⟩

/-- Every transition probability of a sub-Markov kernel is bounded above by `1`. -/
theorem measure_le_one_of_isSubMarkovKernel (κ : Kernel α β) [IsSubMarkovKernel κ]
    (a : α) (s : Set β) :
    κ a s ≤ 1 := (measure_mono (subset_univ s)).trans (IsSubMarkovKernel.measure_univ_le_one a)

/-- Every Markov kernel is a sub-Markov kernel. -/
instance (priority := 100) IsMarkovKernel.toIsSubMarkovKernel {κ : Kernel α β} [IsMarkovKernel κ] :
    IsSubMarkovKernel κ := ⟨fun _ ↦ prob_le_one⟩

/-- Every zero-or-Markov kernel is a sub-Markov kernel. -/
instance (priority := 100) IsZeroOrMarkovKernel.toIsSubMarkovKernel {κ : Kernel α β}
    [IsZeroOrMarkovKernel κ] : IsSubMarkovKernel κ where
  measure_univ_le_one a := by
    rcases eq_zero_or_isMarkovKernel κ with rfl | _
    · simp
    · exact prob_le_one

/-- Every sub-Markov kernel is uniformly finite with bound `1`. -/
instance (priority := 100) IsSubMarkovKernel.toIsFiniteKernel {κ : Kernel α β}
    [h : IsSubMarkovKernel κ] : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h.measure_univ_le_one⟩⟩

/-- The zero kernel is a sub-Markov kernel. -/
instance isSubMarkovKernel_zero : IsSubMarkovKernel (0 : Kernel α β) := ⟨fun _ ↦ by simp⟩

/-- Composition preserves the sub-Markov property. -/
instance IsSubMarkovKernel.comp (η : Kernel β γ) [IsSubMarkovKernel η]
    (κ : Kernel α β) [IsSubMarkovKernel κ] : IsSubMarkovKernel (η ∘ₖ κ) where
  measure_univ_le_one a := by
    rw [Kernel.comp_apply' _ _ _ .univ]
    exact (lintegral_mono fun b ↦ measure_le_one_of_isSubMarkovKernel η b univ).trans
      ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂κ a = κ a univ).le.trans
        (measure_le_one_of_isSubMarkovKernel κ a univ))

/-- Every natural power of a sub-Markov kernel is a sub-Markov kernel. -/
instance IsSubMarkovKernel.pow (κ : Kernel α α) [IsSubMarkovKernel κ] (n : ℕ) :
    IsSubMarkovKernel (κ ^ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsSubMarkovKernel Kernel.id)
  | succ n _ => exact inferInstanceAs (IsSubMarkovKernel ((κ ^ n) ∘ₖ κ))

end SubMarkovKernel

/-! ### Single-Step Accepted and Rejected Kernels and the Rejection Sub-Markov Kernel -/

section RejectionSubKernel

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_withDensity_right (Q : Kernel X X) {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun x ↦ (Q x).withDensity w :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    exact (Measure.measurable_lintegral (hw.indicator hs)).comp Q.measurable

private theorem integrable_of_bdd_finite {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) : Integrable h μ :=
  (integrable_const C).mono' hh.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)

/-- Single-step accepted sub-kernel of `Q` weighted by `y ↦ ENNReal.ofReal (min 1 (ρ y))` when `ρ`
is measurable, and `0` otherwise. -/
noncomputable def rejectionAcceptKernel (Q : Kernel X X) (ρ : X → ℝ) : Kernel X X :=
  @dite _ (Measurable ρ) (Classical.propDecidable _)
    (fun hρ ↦ ⟨fun x ↦ (Q x).withDensity (fun y ↦ ENNReal.ofReal (min 1 (ρ y))),
      measurable_withDensity_right Q (ENNReal.measurable_ofReal.comp (measurable_const.min hρ))⟩)
    (fun _ ↦ 0)

@[simp] theorem rejectionAcceptKernel_of_not_measurable (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : ¬ Measurable ρ) : rejectionAcceptKernel Q ρ = 0 := dite_eq_right hρ

@[simp, grind =] theorem rejectionAcceptKernel_apply (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : Measurable ρ) (x : X) :
    rejectionAcceptKernel Q ρ x = (Q x).withDensity (fun y ↦ ENNReal.ofReal (min 1 (ρ y))) := by
  rw [rejectionAcceptKernel, dite_eq_left hρ]; rfl

theorem rejectionAcceptKernel_apply_of_le_one (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hle : ∀ y, ρ y ≤ 1) (x : X) :
    rejectionAcceptKernel Q ρ x = (Q x).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  rw [rejectionAcceptKernel_apply Q hρ x]; congr 1; ext y; rw [min_eq_right (hle y)]

@[simp] theorem rejectionAcceptKernel_one (Q : Kernel X X) : rejectionAcceptKernel Q 1 = Q := by
  ext1 x; rw [rejectionAcceptKernel_apply Q (ρ := 1) measurable_const x]; simp

@[simp] theorem rejectionAcceptKernel_zero (Q : Kernel X X) : rejectionAcceptKernel Q 0 = 0 := by
  ext1 x; rw [rejectionAcceptKernel_apply Q (ρ := 0) measurable_const x]; simp

/-- For any sub-Markov kernel `Q`, `rejectionAcceptKernel Q ρ` is a sub-Markov kernel. -/
instance instIsSubMarkovKernelRejectionAcceptKernel (Q : Kernel X X) [IsSubMarkovKernel Q]
    (ρ : X → ℝ) : IsSubMarkovKernel (rejectionAcceptKernel Q ρ) where
  measure_univ_le_one x := by
    by_cases hρ : Measurable ρ
    · rw [rejectionAcceptKernel_apply Q hρ x, withDensity_apply _ .univ, Measure.restrict_univ]
      exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_one.mpr (min_le_left 1 (ρ y))).trans
        ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂Q x = Q x univ).le.trans
          (measure_le_one_of_isSubMarkovKernel Q x univ))
    · rw [rejectionAcceptKernel_of_not_measurable Q hρ]; simp

/-- Single-step rejected sub-kernel of `Q` weighted by `y ↦ 1 - ENNReal.ofReal (min 1 (ρ y))` when
`ρ` is measurable, and `0` otherwise. -/
noncomputable def rejectionRejectKernel (Q : Kernel X X) (ρ : X → ℝ) : Kernel X X :=
  @dite _ (Measurable ρ) (Classical.propDecidable _)
    (fun hρ ↦ ⟨fun x ↦ (Q x).withDensity (fun y ↦ 1 - ENNReal.ofReal (min 1 (ρ y))),
      measurable_withDensity_right Q
        (measurable_const.sub (ENNReal.measurable_ofReal.comp (measurable_const.min hρ)))⟩)
    (fun _ ↦ 0)

@[simp] theorem rejectionRejectKernel_of_not_measurable (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : ¬ Measurable ρ) : rejectionRejectKernel Q ρ = 0 := dite_eq_right hρ

@[simp, grind =] theorem rejectionRejectKernel_apply (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : Measurable ρ) (x : X) : rejectionRejectKernel Q ρ x =
      (Q x).withDensity (fun y ↦ 1 - ENNReal.ofReal (min 1 (ρ y))) := by
  rw [rejectionRejectKernel, dite_eq_left hρ]; rfl

theorem rejectionRejectKernel_apply_of_mem_Icc (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) (x : X) :
    rejectionRejectKernel Q ρ x = (Q x).withDensity (fun y ↦ ENNReal.ofReal (1 - ρ y)) := by
  rw [rejectionRejectKernel_apply Q hρ x]; congr 1; ext y
  rw [min_eq_right (hIcc y).2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (hIcc y).1]

@[simp] theorem rejectionRejectKernel_one (Q : Kernel X X) : rejectionRejectKernel Q 1 = 0 := by
  ext1 x; rw [rejectionRejectKernel_apply Q (ρ := 1) measurable_const x]; simp

@[simp] theorem rejectionRejectKernel_zero (Q : Kernel X X) : rejectionRejectKernel Q 0 = Q := by
  ext1 x; rw [rejectionRejectKernel_apply Q (ρ := 0) measurable_const x]; simp

/-- For any sub-Markov kernel `Q`, `rejectionRejectKernel Q ρ` is a sub-Markov kernel. -/
instance instIsSubMarkovKernelRejectionRejectKernel (Q : Kernel X X) [IsSubMarkovKernel Q]
    (ρ : X → ℝ) : IsSubMarkovKernel (rejectionRejectKernel Q ρ) where
  measure_univ_le_one x := by
    by_cases hρ : Measurable ρ
    · rw [rejectionRejectKernel_apply Q hρ x, withDensity_apply _ .univ, Measure.restrict_univ]
      exact (lintegral_mono fun _ ↦ tsub_le_self).trans
        ((by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂Q x = Q x univ).le.trans
          (measure_le_one_of_isSubMarkovKernel Q x univ))
    · rw [rejectionRejectKernel_of_not_measurable Q hρ]; simp

/-- The *rejection sub-Markov kernel* `S` associated with an instrumental kernel `Q : Kernel X X`
and an acceptance function `ρ : X → ℝ`, defined as the Neumann series
`Kernel.sum (fun k ↦ rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k))` (falling back
to `0` when `¬ Measurable ρ`). -/
@[expose] noncomputable def rejectionSubKernel (Q : Kernel X X) (ρ : X → ℝ) : Kernel X X :=
  Kernel.sum fun k : ℕ ↦ rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k)

theorem rejectionSubKernel_def (Q : Kernel X X) (ρ : X → ℝ) : rejectionSubKernel Q ρ =
    Kernel.sum fun k : ℕ ↦ rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k) := rfl

@[simp] theorem rejectionSubKernel_of_not_measurable (Q : Kernel X X) {ρ : X → ℝ}
    (hρ : ¬ Measurable ρ) : rejectionSubKernel Q ρ = 0 := by
  rw [rejectionSubKernel_def]; simp [rejectionAcceptKernel_of_not_measurable Q hρ]

@[simp] theorem rejectionSubKernel_one (Q : Kernel X X) : rejectionSubKernel Q 1 = Q := by
  ext x s hs
  rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hs, tsum_eq_zero_add' CompleteLattice.summable]
  have htail : ∀ k : ℕ,
      (rejectionAcceptKernel Q 1 ∘ₖ (rejectionRejectKernel Q 1 ^ (k + 1))) x s = 0 := fun k ↦ by
    have hpow : (0 : Kernel X X) ^ (k + 1) = 0 := by rw [pow_succ]; exact Kernel.comp_zero _
    rw [rejectionRejectKernel_one, hpow, Kernel.comp_zero, zero_apply, FunLike.coe_zero,
      Pi.zero_apply]
  simp_rw [htail]; simp [pow_zero, Kernel.one_def]

@[simp] theorem rejectionSubKernel_one' (Q : Kernel X X) : rejectionSubKernel Q (fun _ ↦ 1) = Q :=
  rejectionSubKernel_one Q

@[simp] theorem rejectionSubKernel_zero (Q : Kernel X X) : rejectionSubKernel Q 0 = 0 := by
  rw [rejectionSubKernel_def]; simp

@[simp] theorem rejectionSubKernel_zero' (Q : Kernel X X) : rejectionSubKernel Q (fun _ ↦ 0) = 0 :=
  rejectionSubKernel_zero Q

/-- Kernel-level recursive Bellman identity: `S = Q_acc + S ∘ₖ Q_rej`. -/
theorem rejectionSubKernel_eq_add_comp (Q : Kernel X X) (ρ : X → ℝ) :
    rejectionSubKernel Q ρ =
      rejectionAcceptKernel Q ρ + rejectionSubKernel Q ρ ∘ₖ rejectionRejectKernel Q ρ := by
  ext x s hs
  rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hs, tsum_eq_zero_add' CompleteLattice.summable,
    pow_zero, Kernel.one_def, Kernel.comp_id, add_apply, FunLike.coe_add, Pi.add_apply,
    Kernel.comp_sum_left, Kernel.sum_apply' _ x hs]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [pow_succ]
  change ((rejectionAcceptKernel Q ρ ∘ₖ
    ((rejectionRejectKernel Q ρ ^ k) ∘ₖ rejectionRejectKernel Q ρ)) x) s = _
  rw [Kernel.comp_assoc]

private theorem accept_comp_pow_add_reject_pow_succ (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (x : X) (K : ℕ) :
    (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ K)) x univ +
      (rejectionRejectKernel Q ρ ^ (K + 1)) x univ =
      ∫⁻ y, Q y univ ∂(rejectionRejectKernel Q ρ ^ K) x := by
  have hm₁ : Measurable fun y ↦ ENNReal.ofReal (min 1 (ρ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min hρ)
  have hsum_y : ∀ y, rejectionAcceptKernel Q ρ y univ + rejectionRejectKernel Q ρ y univ =
      Q y univ := fun y ↦ by
    rw [rejectionAcceptKernel_apply Q hρ y, rejectionRejectKernel_apply Q hρ y,
      withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← lintegral_add_left hm₁]
    have hpt : (fun z ↦ ENNReal.ofReal (min 1 (ρ z)) + (1 - ENNReal.ofReal (min 1 (ρ z)))) =
        fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun z ↦ add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr (min_le_left 1 (ρ z)))
    rw [hpt, lintegral_const, one_mul]
  have hpow : rejectionRejectKernel Q ρ ^ (K + 1) =
      rejectionRejectKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ K) := pow_succ' _ K
  rw [hpow, Kernel.comp_apply' _ _ _ .univ, Kernel.comp_apply' _ _ _ .univ,
    ← lintegral_add_left (Kernel.measurable_coe _ .univ), lintegral_congr hsum_y]

private theorem sum_range_accept_comp_pow_add_le_one (Q : Kernel X X) [IsSubMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (x : X) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k)) x univ) +
      (rejectionRejectKernel Q ρ ^ K) x univ ≤ 1 := by
  induction K with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ K ih =>
    rw [Finset.sum_range_succ, add_assoc, accept_comp_pow_add_reject_pow_succ Q hρ x K]
    have hle : ∫⁻ y, Q y univ ∂(rejectionRejectKernel Q ρ ^ K) x ≤
        (rejectionRejectKernel Q ρ ^ K) x univ :=
      (lintegral_mono fun y ↦ measure_le_one_of_isSubMarkovKernel Q y univ).trans_eq (by simp)
    exact (add_le_add_right hle _).trans (by simpa only [add_comm] using ih)

private theorem sum_range_accept_comp_pow_add_eq_one (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (x : X) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k)) x univ) +
      (rejectionRejectKernel Q ρ ^ K) x univ = 1 := by
  induction K with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ K ih =>
    rw [Finset.sum_range_succ, add_assoc, accept_comp_pow_add_reject_pow_succ Q hρ x K]
    simp [ih]

/-- For any sub-Markov kernel `Q` and acceptance function `ρ`, `rejectionSubKernel Q ρ` is a
sub-Markov kernel. -/
instance instIsSubMarkovKernelRejectionSubKernel (Q : Kernel X X) [IsSubMarkovKernel Q]
    (ρ : X → ℝ) : IsSubMarkovKernel (rejectionSubKernel Q ρ) where
  measure_univ_le_one x := by
    by_cases hρ : Measurable ρ
    · rw [rejectionSubKernel_def, Kernel.sum_apply' _ x .univ]
      exact ENNReal.tsum_le_of_sum_range_le fun K ↦
        le_self_add.trans (sum_range_accept_comp_pow_add_le_one Q hρ x K)
    · rw [rejectionSubKernel_of_not_measurable Q hρ]; simp

/-- Support property of `rejectionSubKernel`: for measurable `ρ`, the nonpositive region
`{y | ρ y ≤ 0}` carries zero transition mass from every starting state `x`. -/
theorem rejectionSubKernel_apply_setOf_nonpos (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (x : X) : rejectionSubKernel Q ρ x {y | ρ y ≤ 0} = 0 := by
  have hs : MeasurableSet {y : X | ρ y ≤ 0} := measurableSet_le hρ measurable_const
  rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hs]
  have hacc : ∀ z : X, rejectionAcceptKernel Q ρ z {y | ρ y ≤ 0} = 0 := fun z ↦ by
    rw [rejectionAcceptKernel_apply Q hρ z, withDensity_apply _ hs]
    exact (setLIntegral_eq_zero_iff hs
      (ENNReal.measurable_ofReal.comp (measurable_const.min hρ))).mpr
      (ae_of_all _ fun y hy ↦ ENNReal.ofReal_eq_zero.mpr ((min_le_right 1 (ρ y)).trans hy))
  simp [Kernel.comp_apply' _ _ _ hs, hacc]

/-- First-step (`k = 0`) lower bound: for measurable `ρ` with `ρ ≤ 1` everywhere,
`∫⁻ y in A, ENNReal.ofReal (ρ y) ∂(Q x) ≤ rejectionSubKernel Q ρ x A`. -/
theorem setLIntegral_le_rejectionSubKernel_apply (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hle : ∀ y, ρ y ≤ 1) (x : X) (A : Set X) :
    ∫⁻ y in A, ENNReal.ofReal (ρ y) ∂(Q x) ≤ rejectionSubKernel Q ρ x A := by
  let B := toMeasurable (rejectionSubKernel Q ρ x) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ A
  calc ∫⁻ y in A, ENNReal.ofReal (ρ y) ∂(Q x)
    _ ≤ (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ 0)) x B := by
      rw [pow_zero, Kernel.one_def, Kernel.comp_id,
        rejectionAcceptKernel_apply_of_le_one Q hρ hle x, withDensity_apply _ hB]
      exact lintegral_mono_set (subset_toMeasurable _ A)
    _ ≤ rejectionSubKernel Q ρ x B := by
      rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hB]
      exact Summable.le_tsum
        (f := fun n ↦ (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ n)) x B)
        CompleteLattice.summable 0 fun _ _ ↦ zero_le
    _ = rejectionSubKernel Q ρ x A := measure_toMeasurable A

/-! ### Recursive Bellman Equations (`ℝ≥0∞` and Bounded `ℝ`) -/

/-- Recursive Bellman equation in `ℝ≥0∞` for `rejectionSubKernel`: for measurable `ρ : X → [0, 1]`
and measurable `h : X → ℝ≥0∞`,
`∫⁻ y, h y ∂(rejectionSubKernel Q ρ x) = ∫⁻ y, ENNReal.ofReal (ρ y) * h y ∂(Q x) +
  ∫⁻ y, ENNReal.ofReal (1 - ρ y) * (∫⁻ z, h z ∂(rejectionSubKernel Q ρ y)) ∂(Q x)`. -/
theorem lintegral_rejectionSubKernel_eq_add (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ y, h y ∂(rejectionSubKernel Q ρ x) = (∫⁻ y, ENNReal.ofReal (ρ y) * h y ∂Q x) +
      ∫⁻ y, ENNReal.ofReal (1 - ρ y) * (∫⁻ z, h z ∂rejectionSubKernel Q ρ y) ∂Q x := by
  have hmS : Measurable fun y ↦ ∫⁻ z, h z ∂rejectionSubKernel Q ρ y :=
    (Measure.measurable_lintegral hh).comp (rejectionSubKernel Q ρ).measurable
  have hm_acc : Measurable fun y ↦ ENNReal.ofReal (ρ y) := ENNReal.measurable_ofReal.comp hρ
  have hm_rej : Measurable fun y ↦ ENNReal.ofReal (1 - ρ y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  conv_lhs => rw [rejectionSubKernel_eq_add_comp Q ρ]
  rw [add_apply, lintegral_add_measure,
    rejectionAcceptKernel_apply_of_le_one Q hρ (fun y ↦ (hIcc y).2) x,
    lintegral_withDensity_eq_lintegral_mul _ hm_acc hh, Kernel.lintegral_comp _ _ x hh,
    rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc x,
    lintegral_withDensity_eq_lintegral_mul _ hm_rej hmS]
  simp only [Pi.mul_apply]

/-- Recursive Bellman equation in `ℝ` for `rejectionSubKernel`: for any sub-Markov kernel `Q`,
measurable `ρ : X → [0, 1]`, and bounded measurable `h : X → ℝ`,
`∫ y, h y ∂(rejectionSubKernel Q ρ x) = ∫ y, ρ y * h y ∂(Q x) +
  ∫ y, (1 - ρ y) * (∫ z, h z ∂(rejectionSubKernel Q ρ y)) ∂(Q x)`. -/
theorem integral_rejectionSubKernel_eq_add (Q : Kernel X X) [IsSubMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    (hbdd : ∃ C, ∀ y, |h y| ≤ C) (x : X) :
    ∫ y, h y ∂(rejectionSubKernel Q ρ x) = (∫ y, ρ y * h y ∂Q x) +
      ∫ y, (1 - ρ y) * (∫ z, h z ∂rejectionSubKernel Q ρ y) ∂Q x := by
  obtain ⟨C, hC⟩ := hbdd
  have hm_acc : Measurable fun y ↦ ENNReal.ofReal (ρ y) := ENNReal.measurable_ofReal.comp hρ
  have hm_rej : Measurable fun y ↦ ENNReal.ofReal (1 - ρ y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  conv_lhs => rw [rejectionSubKernel_eq_add_comp Q ρ]
  rw [add_apply, integral_add_measure (integrable_of_bdd_finite hh hC)
      (integrable_of_bdd_finite hh hC), Kernel.integral_comp (integrable_of_bdd_finite hh hC),
    rejectionAcceptKernel_apply_of_le_one Q hρ (fun y ↦ (hIcc y).2) x,
    integral_withDensity_eq_integral_toReal_smul hm_acc (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc x,
    integral_withDensity_eq_integral_toReal_smul hm_rej (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun y ↦ ?_) <;> dsimp only
  · rw [smul_eq_mul, ENNReal.toReal_ofReal (hIcc y).1]
  · rw [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hIcc y).2)]

/-! ### Trajectory Series Formula, Telescoping Mass, and `IsMarkovKernel` Criterion -/

private theorem eq_max_zero_sub_max_neg_zero (r : ℝ) : r = max r 0 - max (-r) 0 := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]
private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, f i) = ∏ m ∈ Finset.range k, f (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]
private theorem prod_Icc_one_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (k + 1), f i) = (∏ i ∈ Finset.Icc 1 k, f i) * f (k + 1) := by
  rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ, ← prod_Icc_one_eq_prod_range]
private theorem prefix_prod_eq_prod_Icc {α M : Type*} [CommMonoid M] (g : α → M) (k : ℕ)
    (ω : ℕ → α) :
    (∏ j : Fin k, g ((fun i : Fin (k + 1) ↦ ω i.1) j.succ)) = ∏ i ∈ Finset.Icc 1 k, g (ω i) := by
  rw [prod_Icc_one_eq_prod_range, ← Fin.prod_univ_eq_prod_range (fun m ↦ g (ω (m + 1))) k]; rfl
private theorem lintegral_eval_succ_mul_prod_Icc_markovChainLaw
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (k : ℕ) {ψ g : α → ℝ≥0∞} (hψ : Measurable ψ) (hg : Measurable g) :
    ∫⁻ ω, ψ (ω (k + 1)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ =
      ∫⁻ ω, (∫⁻ z, ψ z ∂κ (ω k)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ := by
  let Φ : (Fin (k + 1) → α) → ℝ≥0∞ := fun w ↦ ∏ j : Fin k, g (w j.succ)
  have hΦ : Measurable Φ := Finset.measurable_prod _ fun j _ ↦ hg.comp (measurable_pi_apply j.succ)
  have hpre : Measurable fun (ω : ℕ → α) (i : Fin (k + 1)) ↦ ω i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_pair : Measurable fun p : (Fin (k + 1) → α) × α ↦ ψ p.2 * Φ p.1 :=
    (hψ.comp measurable_snd).mul (hΦ.comp measurable_fst)
  have hm_κ : Measurable fun w : Fin (k + 1) → α ↦ (∫⁻ z, ψ z ∂κ (w (Fin.last k))) * Φ w :=
    ((Measure.measurable_lintegral hψ).comp (κ.measurable.comp
      (measurable_pi_apply (Fin.last k)))).mul hΦ
  simp_rw [fun ω ↦ (prefix_prod_eq_prod_Icc g k ω).symm]
  calc ∫⁻ ω, ψ (ω (k + 1)) * Φ (fun i : Fin (k + 1) ↦ ω i.1) ∂markovChainLaw ν κ
    _ = ∫⁻ p, ψ p.2 * Φ p.1 ∂
          ((markovChainLaw ν κ).map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) :=
        (lintegral_map hm_pair (hpre.prodMk (measurable_pi_apply (k + 1)))).symm
    _ = ∫⁻ w, (∫⁻ z, ψ z ∂κ (w (Fin.last k))) * Φ w ∂
          ((markovChainLaw ν κ).map fun ω (i : Fin (k + 1)) ↦ ω i.1) := by
        rw [markovChainLaw_map_prefix_succ_eq_compProd ν κ k, Measure.lintegral_compProd hm_pair]
        exact lintegral_congr fun w ↦ by rw [Kernel.comap_apply, lintegral_mul_const (Φ w) hψ]
    _ = ∫⁻ ω, (∫⁻ z, ψ z ∂κ (ω k)) * Φ (fun i : Fin (k + 1) ↦ ω i.1) ∂markovChainLaw ν κ := by
        simpa [Fin.val_last] using lintegral_map hm_κ hpre

/-- Path-law evaluation of the `k`-fold rejected sub-kernel `rejectionRejectKernel Q ρ ^ k` under
`markovChainLaw (Measure.dirac x) Q`. -/
theorem lintegral_rejectionRejectKernel_pow (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) (k : ℕ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (x : X) : ∫⁻ y, f y ∂((rejectionRejectKernel Q ρ ^ k) x) =
      ∫⁻ ω, f (ω k) * (∏ i ∈ Finset.Icc 1 k, ENNReal.ofReal (1 - ρ (ω i))) ∂
        markovChainLaw (Measure.dirac x) Q := by
  induction k generalizing f with
  | zero =>
    have hmap := lintegral_map hf (measurable_pi_apply (0 : ℕ))
      (μ := markovChainLaw (Measure.dirac x) Q)
    rw [markovChainLaw_map_eval_zero, lintegral_dirac' x hf] at hmap
    simp [Kernel.one_def, Kernel.lintegral_id' hf x, hmap.symm]
  | succ k ih =>
    have hm_rej : Measurable fun z ↦ ENNReal.ofReal (1 - ρ z) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
    have hstep_f : ∀ y, ∫⁻ z, f z ∂rejectionRejectKernel Q ρ y =
        ∫⁻ z, f z * ENNReal.ofReal (1 - ρ z) ∂Q y := fun y ↦ by
      rw [rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc y,
        lintegral_withDensity_eq_lintegral_mul _ hm_rej hf]
      exact lintegral_congr fun z ↦ mul_comm _ _
    have hm_f_rej : Measurable fun z ↦ f z * ENNReal.ofReal (1 - ρ z) := hf.mul hm_rej
    have hm_int : Measurable fun y ↦ ∫⁻ z, f z * ENNReal.ofReal (1 - ρ z) ∂Q y :=
      (Measure.measurable_lintegral hm_f_rej).comp Q.measurable
    have hpow : rejectionRejectKernel Q ρ ^ (k + 1) =
        rejectionRejectKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k) := pow_succ' _ k
    rw [hpow, Kernel.lintegral_comp _ _ x hf, lintegral_congr hstep_f, ih hm_int,
      ← lintegral_eval_succ_mul_prod_Icc_markovChainLaw (Measure.dirac x) Q k hm_f_rej hm_rej]
    exact lintegral_congr fun ω ↦ by rw [prod_Icc_one_succ]; ring

/-- Trajectory series formula for `rejectionSubKernel` in `ℝ≥0∞`: for any Markov kernel `Q`,
measurable `ρ : X → [0, 1]`, measurable `h : X → ℝ≥0∞`, and `x : X`,
`∫⁻ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫⁻ ω, h (ω (k + 1)) *
  ENNReal.ofReal (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
  markovChainLaw (Measure.dirac x) Q`. -/
theorem lintegral_rejectionSubKernel (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫⁻ ω, h (ω (k + 1)) *
      ENNReal.ofReal (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q := by
  have hm_acc : Measurable fun z ↦ ENNReal.ofReal (ρ z) := ENNReal.measurable_ofReal.comp hρ
  have hm_rej : Measurable fun z ↦ ENNReal.ofReal (1 - ρ z) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  rw [rejectionSubKernel_def, Kernel.sum_apply, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hstep : ∀ y, ∫⁻ z, h z ∂rejectionAcceptKernel Q ρ y =
      ∫⁻ z, h z * ENNReal.ofReal (ρ z) ∂Q y := fun y ↦ by
    rw [rejectionAcceptKernel_apply_of_le_one Q hρ (fun z ↦ (hIcc z).2) y,
      lintegral_withDensity_eq_lintegral_mul _ hm_acc hh]
    exact lintegral_congr fun z ↦ mul_comm _ _
  have hm_h_acc : Measurable fun z ↦ h z * ENNReal.ofReal (ρ z) := hh.mul hm_acc
  have hm_int : Measurable fun y ↦ ∫⁻ z, h z * ENNReal.ofReal (ρ z) ∂Q y :=
    (Measure.measurable_lintegral hm_h_acc).comp Q.measurable
  rw [Kernel.lintegral_comp _ _ x hh, lintegral_congr hstep,
    lintegral_rejectionRejectKernel_pow Q hρ hIcc k hm_int x,
    ← lintegral_eval_succ_mul_prod_Icc_markovChainLaw (Measure.dirac x) Q k hm_h_acc hm_rej]
  refine lintegral_congr fun ω ↦ ?_
  rw [mul_assoc]; congr 1
  rw [ENNReal.ofReal_mul (hIcc (ω (k + 1))).1,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hIcc (ω i)).2]

/-- Setwise trajectory series formula for `rejectionSubKernel Q ρ x A` on any measurable set `A`. -/
theorem rejectionSubKernel_apply_eq_tsum (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {A : Set X} (hA : MeasurableSet A) (x : X) :
    rejectionSubKernel Q ρ x A = ∑' k : ℕ, ∫⁻ ω, A.indicator 1 (ω (k + 1)) *
      ENNReal.ofReal (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_rejectionSubKernel Q hρ hIcc (measurable_one.indicator hA) x

private def trajWeight (ρ : X → ℝ) (k : ℕ) (ω : ℕ → X) : ℝ :=
  ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))
private theorem measurable_trajWeight {ρ : X → ℝ} (hρ : Measurable ρ) (k : ℕ) :
    Measurable (trajWeight ρ k) :=
  (hρ.comp (measurable_pi_apply (k + 1))).mul
    (Finset.measurable_prod _ fun i _ ↦ (measurable_const.sub hρ).comp (measurable_pi_apply i))
omit [MeasurableSpace X] in
private theorem trajWeight_nonneg {ρ : X → ℝ} (hIcc : ∀ y, ρ y ∈ Icc 0 1) (k : ℕ) (ω : ℕ → X) :
    0 ≤ trajWeight ρ k ω :=
  mul_nonneg (hIcc (ω (k + 1))).1 (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hIcc (ω i)).2)
private theorem integral_rejectionSubKernel_nonneg_aux (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    (hnn : ∀ y, 0 ≤ h y) {x : X} (hint : Integrable h (rejectionSubKernel Q ρ x)) :
    Summable (fun k : ℕ ↦ ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂
        markovChainLaw (Measure.dirac x) Q) ∧
      ∫ y, h y ∂(rejectionSubKernel Q ρ x) =
        ∑' k : ℕ, ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂markovChainLaw (Measure.dirac x) Q := by
  let L : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ ω, ENNReal.ofReal (h (ω (k + 1))) *
    ENNReal.ofReal (trajWeight ρ k ω) ∂markovChainLaw (Measure.dirac x) Q
  have htsum_eq : ∫⁻ y, ENNReal.ofReal (h y) ∂rejectionSubKernel Q ρ x = ∑' k, L k :=
    lintegral_rejectionSubKernel Q hρ hIcc (ENNReal.measurable_ofReal.comp hh) x
  have hlt_top : (∑' k, L k) ≠ ⊤ := by
    rw [← htsum_eq]
    have hnorm : (fun y ↦ ENNReal.ofReal (h y)) = fun y ↦ ‖h y‖ₑ :=
      funext fun y ↦ (Real.eNorm_eq_ofReal (hnn y)).symm
    rw [hnorm]; exact hint.2.ne
  have hLk_ne_top : ∀ k, L k ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top hlt_top
      ((CompleteLattice.summable : Summable L).le_tsum k fun _ _ ↦ zero_le)
  have hterm : ∀ k, ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂
      markovChainLaw (Measure.dirac x) Q = (L k).toReal := fun k ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ mul_nonneg (hnn (ω (k + 1))) (trajWeight_nonneg hIcc k ω))
      ((hh.comp (measurable_pi_apply (k + 1))).mul
        (measurable_trajWeight hρ k)).aestronglyMeasurable]
    congr 1; exact lintegral_congr fun ω ↦ ENNReal.ofReal_mul (hnn (ω (k + 1)))
  simp_rw [hterm]; refine ⟨ENNReal.summable_toReal hlt_top, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hh.aestronglyMeasurable, htsum_eq,
    ENNReal.tsum_toReal_eq hLk_ne_top]
private theorem integrable_trajectory_term (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {g : X → ℝ} (hg : Measurable g) {x : X}
    (hgi : Integrable g (rejectionSubKernel Q ρ x)) (k : ℕ) :
    Integrable (fun ω : ℕ → X ↦ g (ω (k + 1)) * trajWeight ρ k ω)
      (markovChainLaw (Measure.dirac x) Q) := by
  refine ⟨((hg.comp (measurable_pi_apply (k + 1))).mul
    (measurable_trajWeight hρ k)).aestronglyMeasurable, ?_⟩
  let M : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, ‖g (ω (n + 1))‖ₑ *
    ENNReal.ofReal (trajWeight ρ n ω) ∂markovChainLaw (Measure.dirac x) Q
  have hnorm_eq : ∀ ω : ℕ → X, ‖g (ω (k + 1)) * trajWeight ρ k ω‖ₑ =
      ‖g (ω (k + 1))‖ₑ * ENNReal.ofReal (trajWeight ρ k ω) :=
    fun ω ↦ by rw [eNorm_mul, Real.eNorm_eq_ofReal (trajWeight_nonneg hIcc k ω)]
  simp_rw [hasFiniteIntegral_def, hnorm_eq]
  have hts : ∫⁻ y, ‖g y‖ₑ ∂rejectionSubKernel Q ρ x = ∑' n, M n :=
    lintegral_rejectionSubKernel Q hρ hIcc hg.eNorm x
  exact lt_of_le_of_lt ((CompleteLattice.summable : Summable M).le_tsum k fun _ _ ↦ zero_le)
    (hts ▸ hgi.2)
private theorem summable_and_integral_rejectionSubKernel_of_integrable (Q : Kernel X X)
    [IsMarkovKernel Q] {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ}
    (hh : Measurable h) {x : X} (hint : Integrable h (rejectionSubKernel Q ρ x)) :
    Summable (fun k : ℕ ↦ ∫ ω, h (ω (k + 1)) *
        (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
        markovChainLaw (Measure.dirac x) Q) ∧
      ∫ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫ ω, h (ω (k + 1)) *
        (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
        markovChainLaw (Measure.dirac x) Q := by
  change Summable (fun k : ℕ ↦ ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂_) ∧
    ∫ y, h y ∂_ = ∑' k : ℕ, ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂_
  let hpos : X → ℝ := fun y ↦ max (h y) 0; let hneg : X → ℝ := fun y ↦ max (-h y) 0
  have hm_pos : Measurable hpos := hh.max measurable_const
  have hm_neg : Measurable hneg := hh.neg.max measurable_const
  obtain ⟨hs_pos, heq_pos⟩ := integral_rejectionSubKernel_nonneg_aux Q hρ hIcc hm_pos
    (fun _ ↦ le_max_right _ _) hint.pos_part
  obtain ⟨hs_neg, heq_neg⟩ := integral_rejectionSubKernel_nonneg_aux Q hρ hIcc hm_neg
    (fun _ ↦ le_max_right _ _) hint.neg_part
  have hdecomp : ∀ y, h y = hpos y - hneg y := fun y ↦ eq_max_zero_sub_max_neg_zero (h y)
  have hterm : ∀ k, ∫ ω, h (ω (k + 1)) * trajWeight ρ k ω ∂markovChainLaw (Measure.dirac x) Q =
      (∫ ω, hpos (ω (k + 1)) * trajWeight ρ k ω ∂markovChainLaw (Measure.dirac x) Q) -
        ∫ ω, hneg (ω (k + 1)) * trajWeight ρ k ω ∂markovChainLaw (Measure.dirac x) Q := fun k ↦ by
    have hpt : (fun ω : ℕ → X ↦ h (ω (k + 1)) * trajWeight ρ k ω) =
        fun ω ↦ hpos (ω (k + 1)) * trajWeight ρ k ω - hneg (ω (k + 1)) * trajWeight ρ k ω :=
      funext fun ω ↦ by rw [hdecomp (ω (k + 1)), sub_mul]
    rw [hpt, integral_sub (integrable_trajectory_term Q hρ hIcc hm_pos hint.pos_part k)
      (integrable_trajectory_term Q hρ hIcc hm_neg hint.neg_part k)]
  refine ⟨(hs_pos.sub hs_neg).congr (fun k ↦ (hterm k).symm), ?_⟩
  have hlhs : ∫ y, h y ∂rejectionSubKernel Q ρ x =
      (∫ y, hpos y ∂rejectionSubKernel Q ρ x) - ∫ y, hneg y ∂rejectionSubKernel Q ρ x := by
    simp_rw [fun y ↦ hdecomp y]; exact integral_sub hint.pos_part hint.neg_part
  rw [hlhs, heq_pos, heq_neg, ← hs_pos.tsum_sub hs_neg]
  exact tsum_congr fun k ↦ (hterm k).symm

/-- Summability of the trajectory expectation series for any measurable `h : X → ℝ` integrable
with respect to `rejectionSubKernel Q ρ x`. -/
theorem summable_integral_rejectionSubKernel_of_integrable (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    {x : X} (hint : Integrable h (rejectionSubKernel Q ρ x)) :
    Summable fun k : ℕ ↦ ∫ ω, h (ω (k + 1)) *
      (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q :=
  (summable_and_integral_rejectionSubKernel_of_integrable Q hρ hIcc hh hint).1

/-- Trajectory series formula for `rejectionSubKernel` in `ℝ` for any measurable `h : X → ℝ`
integrable under `rejectionSubKernel Q ρ x`. -/
theorem integral_rejectionSubKernel_of_integrable (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    {x : X} (hint : Integrable h (rejectionSubKernel Q ρ x)) :
    ∫ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫ ω, h (ω (k + 1)) *
      (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q :=
  (summable_and_integral_rejectionSubKernel_of_integrable Q hρ hIcc hh hint).2

/-- Trajectory series formula in `ℝ` for nonnegative measurable integrable `h : X → ℝ`. -/
theorem integral_rejectionSubKernel_of_nonneg (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    (hnn : ∀ y, 0 ≤ h y) {x : X} (hint : Integrable h (rejectionSubKernel Q ρ x)) :
    ∫ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫ ω, h (ω (k + 1)) *
      (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q :=
  (integral_rejectionSubKernel_nonneg_aux Q hρ hIcc hh hnn hint).2

/-- Trajectory series formula in `ℝ` for bounded measurable `h : X → ℝ`. -/
theorem integral_rejectionSubKernel_of_bdd (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) {h : X → ℝ} (hh : Measurable h)
    (hbdd : ∃ C, ∀ y, |h y| ≤ C) (x : X) :
    ∫ y, h y ∂(rejectionSubKernel Q ρ x) = ∑' k : ℕ, ∫ ω, h (ω (k + 1)) *
      (ρ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, (1 - ρ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q := by
  obtain ⟨C, hC⟩ := hbdd
  exact integral_rejectionSubKernel_of_integrable Q hρ hIcc hh (integrable_of_bdd_finite hh hC)

private theorem antitone_reject_prod_lintegral (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) (x : X) :
    Antitone fun K : ℕ ↦ ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂
      markovChainLaw (Measure.dirac x) Q :=
  fun _ _ hle ↦ lintegral_mono fun ω ↦
    Finset.prod_le_prod_of_subset_of_le_one (Finset.Icc_subset_Icc_right hle)
      fun i _ _ ↦ ENNReal.ofReal_le_one.mpr (by linarith [(hIcc (ω i)).1])
private theorem rejectionSubKernel_univ_add_iInf_eq_one (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) (x : X) :
    rejectionSubKernel Q ρ x univ + (⨅ K : ℕ, ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K,
      ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q) = 1 := by
  let a : ℕ → ℝ≥0∞ := fun k ↦
    (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k)) x univ
  let r : ℕ → ℝ≥0∞ := fun K ↦
    ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q
  have hsum : ∀ K, (∑ k ∈ Finset.range K, a k) + r K = 1 := fun K ↦ by
    have hr_eq : (rejectionRejectKernel Q ρ ^ K) x univ = r K := by
      have h := lintegral_rejectionRejectKernel_pow Q hρ hIcc K
        (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const x
      rw [lintegral_const, one_mul] at h; simp_rw [one_mul] at h; exact h
    rw [← hr_eq]; exact sum_range_accept_comp_pow_add_eq_one Q hρ x K
  have ht_a : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, a k) atTop
      (𝓝 (rejectionSubKernel Q ρ x univ)) := by
    rw [rejectionSubKernel_def, Kernel.sum_apply' _ x .univ]; exact ENNReal.tendsto_nat_tsum a
  have ht_r := tendsto_atTop_iInf (antitone_reject_prod_lintegral Q hIcc x)
  exact tendsto_nhds_unique ((ht_a.add ht_r).congr hsum) tendsto_const_nhds

/-- Telescoping total-mass identity for `rejectionSubKernel`:
`rejectionSubKernel Q ρ x Set.univ = 1 - ⨅ K : ℕ, ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K,
  ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q`. -/
theorem rejectionSubKernel_univ_eq_sub_iInf (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) (x : X) :
    rejectionSubKernel Q ρ x univ = 1 - ⨅ K : ℕ, ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K,
      ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q := by
  have hfin : (⨅ K : ℕ, ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂
      markovChainLaw (Measure.dirac x) Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ 0).trans (by simp))
  exact ENNReal.eq_sub_of_add_eq hfin (rejectionSubKernel_univ_add_iInf_eq_one Q hρ hIcc x)

/-- Characterization of when `rejectionSubKernel Q ρ` is a Markov kernel in terms of the vanishing
asymptotic survival probability of infinite rejection. -/
theorem isMarkovKernel_rejectionSubKernel_iff (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1) :
    IsMarkovKernel (rejectionSubKernel Q ρ) ↔ ∀ x, Tendsto (fun K : ℕ ↦ ∫⁻ ω,
      ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q)
      atTop (𝓝 0) := by
  constructor
  · intro hM x
    let r : ℕ → ℝ≥0∞ := fun K ↦
      ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂markovChainLaw (Measure.dirac x) Q
    have ht_r := tendsto_atTop_iInf (antitone_reject_prod_lintegral Q hIcc x)
    have hadd : rejectionSubKernel Q ρ x univ + ⨅ K, r K = 1 :=
      rejectionSubKernel_univ_add_iInf_eq_one Q hρ hIcc x
    rw [(hM.isProbabilityMeasure x).measure_univ] at hadd
    have h1 : (1 : ℝ≥0∞) + ⨅ K, r K = 1 + 0 := by rwa [add_zero]
    rwa [(ENNReal.add_right_inj ENNReal.one_ne_top).mp h1] at ht_r
  · intro hlim; refine ⟨fun x ↦ ⟨?_⟩⟩
    have hiInf := tendsto_nhds_unique
      (tendsto_atTop_iInf (antitone_reject_prod_lintegral Q hIcc x)) (hlim x)
    rw [rejectionSubKernel_univ_eq_sub_iInf Q hρ hIcc x, hiInf, tsub_zero]

/-- Criterion for `IsMarkovKernel (rejectionSubKernel Q ρ)` when the probability of `K`
consecutive rejections tends to `0` as `K → ∞` from every starting state `x`. -/
theorem isMarkovKernel_rejectionSubKernel (Q : Kernel X X) [IsMarkovKernel Q] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hIcc : ∀ y, ρ y ∈ Icc 0 1)
    (hlim : ∀ x, Tendsto (fun K : ℕ ↦ ∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂
      markovChainLaw (Measure.dirac x) Q) atTop (𝓝 0)) : IsMarkovKernel (rejectionSubKernel Q ρ) :=
  (isMarkovKernel_rejectionSubKernel_iff Q hρ hIcc).mpr hlim

/-- Whenever `ρ` is uniformly bounded below by `η > 0` and at most `1`, `rejectionSubKernel Q ρ`
is a Markov kernel. -/
theorem isMarkovKernel_rejectionSubKernel_of_forall_le (Q : Kernel X X) [IsMarkovKernel Q]
    {ρ : X → ℝ} (hρ : Measurable ρ) {η : ℝ} (hη : 0 < η) (hlo : ∀ y, η ≤ ρ y)
    (hhi : ∀ y, ρ y ≤ 1) : IsMarkovKernel (rejectionSubKernel Q ρ) := by
  have hIcc : ∀ y, ρ y ∈ Icc 0 1 := fun y ↦ ⟨hη.le.trans (hlo y), hhi y⟩
  refine isMarkovKernel_rejectionSubKernel Q hρ hIcc fun x ↦ ?_
  have hbound : ∀ K : ℕ, (∫⁻ ω, ∏ i ∈ Finset.Icc 1 K, ENNReal.ofReal (1 - ρ (ω i)) ∂
      markovChainLaw (Measure.dirac x) Q) ≤ ENNReal.ofReal (1 - η) ^ K := fun K ↦ by
    refine (lintegral_mono fun ω ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact (Finset.prod_le_prod (g := fun _ ↦ ENNReal.ofReal (1 - η)) fun i _ ↦
      ENNReal.ofReal_le_ofReal (by linarith [hlo (ω i)])).trans_eq
        (by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel])
  have hlt1 : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (fun _ ↦ zero_le) hbound

end RejectionSubKernel

end Papers.arxiv_2207_08271
