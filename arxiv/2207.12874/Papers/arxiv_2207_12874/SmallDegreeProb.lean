module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.Neighborhoods
public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Small Probability of Equal Degrees in Random Bipartite Subgraphs

This module formalizes the random-subset anti-concentration lemma (`\ref{small-prob-same-degree}`)
from Section 3.2 ("Degree control from pair-stars and pair-matchings") of Eoin Long and
Laurențiu Ploscaru (`main.tex`, `arXiv:2207.12874v2`).

All results are proved under standard Lean axioms by decomposing the uniform Boolean hypercube
measure `uniformBoolCubeMeasure V₂` across an exposed diversity subset `T : Finset V₂` and its
complement `V₂ \ T`, then applying the Littlewood–Offord inequality `littlewood_offord_real_le`
on `T → Bool` and integrating over the complement.

## Main declarations

- `boolToFinset`, `boolToFinset_def`, `mem_boolToFinset`, `boolToFinset_injective`:
  conversion from Boolean indicator vectors `V → Bool` to `Finset V`.
- `bipDeg_boolToFinset_eq_sum`, `bipDegDiff_boolToFinset_eq_sum`: linear-form formulas for
  degrees and degree differences in `boolToFinset b`.
- `uniformBoolCubeMeasure_real_sum_eq_le`: randomness-exposure Littlewood–Offord estimate on a
  large subset `T : Finset V₂`.
- `small_prob_same_degree_pair` (`\ref{small-prob-same-degree}` (i)): for pairs `x, y : V₁` with
  `|div(x, y)| ≥ δ * |V₂|`, `P(d^W(x) = d^W(y)) ≤ C * |V₂| ^ (-1/2)`.
- `small_prob_same_degree_orderedPair` (`\ref{small-prob-same-degree}` (ii)): for pairs
  `(x₁, y₁)` (ordered) and `(x₂, y₂)` with `|divb(x₁, y₁) \ N(x₂)| ≥ δ * |V₂|` and
  `|divb(x₁, y₁) \ N(y₂)| ≥ δ * |V₂|`,
  `P(deg-diff^W(x₁, y₁) = deg-diff^W(x₂, y₂)) ≤ C * |V₂| ^ (-1/2)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 3.2,
Lemma `\ref{small-prob-same-degree}` (lines 507–528).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Boolean Indicator Subsets and Degree Sums -/

section BoolFinset

/-- Convert a Boolean indicator vector `b : V → Bool` into the corresponding subset
`{v : V | b v = true}` as a `Finset V`. -/
@[expose] def boolToFinset {V : Type*} [Fintype V] (b : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ b v = true

/-- Definitional unfolding of `boolToFinset`. -/
theorem boolToFinset_def {V : Type*} [Fintype V] (b : V → Bool) :
    boolToFinset b = Finset.univ.filter fun v ↦ b v = true :=
  rfl

/-- Membership characterization for `boolToFinset`. -/
@[simp, grind =]
theorem mem_boolToFinset {V : Type*} [Fintype V] (b : V → Bool) (v : V) :
    v ∈ boolToFinset b ↔ b v = true := by
  simp [boolToFinset_def]

/-- `boolToFinset` is injective on `V → Bool`. -/
theorem boolToFinset_injective {V : Type*} [Fintype V] :
    Function.Injective (boolToFinset (V := V)) := by
  intro b₁ b₂ h
  ext v
  have hv := Finset.ext_iff.mp h v
  simp only [mem_boolToFinset] at hv
  cases hb₁ : b₁ v <;> cases hb₂ : b₂ v <;> simp_all

/-- Real-valued degree of `u : V₁` into `boolToFinset b` expressed as a Boolean linear form over
`V₂`. -/
theorem bipDeg_boolToFinset_eq_sum {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (b : V₂ → Bool) (u : V₁) :
    (bipDeg G (boolToFinset b) u : ℝ) =
      ∑ v : V₂, if b v then (if G.Adj (Sum.inl u) (Sum.inr v) then (1 : ℝ) else 0) else 0 := by
  classical
  have hfilter : Finset.univ.filter (fun v ↦ b v = true ∧ G.Adj (Sum.inl u) (Sum.inr v)) =
      bipNbr G (boolToFinset b) u := by
    ext v; simp
  rw [bipDeg_def, ← hfilter, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases hb : b v <;> by_cases hadj : G.Adj (Sum.inl u) (Sum.inr v) <;> simp [hadj]

/-- Real-valued degree difference `bipDegDiff G (boolToFinset b) u w` expressed as a Boolean
linear form over `V₂`. -/
theorem bipDegDiff_boolToFinset_eq_sum {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (b : V₂ → Bool) (u w : V₁) :
    (bipDegDiff G (boolToFinset b) u w : ℝ) =
      ∑ v : V₂, if b v then
        ((if G.Adj (Sum.inl u) (Sum.inr v) then (1 : ℝ) else 0) -
          (if G.Adj (Sum.inl w) (Sum.inr v) then (1 : ℝ) else 0))
      else 0 := by
  rw [bipDegDiff_def]
  push_cast
  rw [bipDeg_boolToFinset_eq_sum, bipDeg_boolToFinset_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases b v <;> simp

end BoolFinset

/-! ### 2. Randomness-Exposure Littlewood–Offord Estimate -/

section Exposure

private lemma sum_split_finset {V₂ : Type*} [Fintype V₂] (T : Finset V₂)
    [DecidablePred (· ∈ T)] (f : V₂ → ℝ) (b : V₂ → Bool) :
    (∑ v : V₂, if b v then f v else 0) =
      (∑ v : T, if b v.1 then f v.1 else 0) +
        ∑ v : {v : V₂ // v ∉ T}, if b v.1 then f v.1 else 0 := by
  convert (Fintype.sum_subtype_add_sum_subtype (fun v ↦ v ∈ T)
    (fun v ↦ if b v then f v else 0)).symm

/-- Randomness-exposure Littlewood–Offord bound: if `T : Finset V₂` satisfies `δ * |V₂| ≤ |T|`,
`w : T → ℝ` has no zero entries, and `off` is any real-valued function of the coordinates outside
`T`, then the uniform Boolean cube probability that `∑ v ∈ T, b v * w v = off (b|_{V₂ \ T})` is
at most `(1 / √δ) * |V₂| ^ (-1/2)`. -/
theorem uniformBoolCubeMeasure_real_sum_eq_le {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    (T : Finset V₂) {δ : ℝ} (hδ : 0 < δ) (hT : δ * (Fintype.card V₂ : ℝ) ≤ (T.card : ℝ))
    (w : T → ℝ) (hw : ∀ v : T, w v ≠ 0) (off : ({v : V₂ // v ∉ T} → Bool) → ℝ) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool | (∑ v : T, if b v.1 then w v else 0) = off fun v ↦ b v.1} ≤
      (1 / Real.sqrt δ) * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos_real : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hcard_pos) hT
  have hT_pos : 0 < T.card := Nat.cast_pos.mp hT_pos_real
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hT_pos
  have hw_ne : w ≠ 0 := fun h0 ↦ hw ⟨v₀, hv₀⟩ (congrFun h0 ⟨v₀, hv₀⟩)
  have hsupp : (Function.support w).ncard = T.card := by
    have hs : Function.support w = Set.univ := by
      ext v
      simp [Function.mem_support, hw v]
    rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  let e : (V₂ → Bool) ≃ᵐ ((T → Bool) × ({v : V₂ // v ∉ T} → Bool)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V₂ ↦ Bool) (fun v ↦ v ∈ T)
  have hmp : MeasurePreserving e (uniformBoolCubeMeasure V₂)
      ((uniformBoolCubeMeasure T).prod (uniformBoolCubeMeasure {v : V₂ // v ∉ T})) := by
    simp only [uniformBoolCubeMeasure_def]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : V₂ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) (fun v ↦ v ∈ T)
  let E : Set (V₂ → Bool) :=
    {b : V₂ → Bool | (∑ v : T, if b v.1 then w v else 0) = off fun v ↦ b v.1}
  let E' : Set ((T → Bool) × ({v : V₂ // v ∉ T} → Bool)) :=
    {p | (∑ v : T, if p.1 v then w v else 0) = off p.2}
  have hpre : e ⁻¹' E' = E := by
    ext b
    rfl
  have hE'_meas : MeasurableSet E' := .of_discrete
  have hmeas_eq : uniformBoolCubeMeasure V₂ E =
      ((uniformBoolCubeMeasure T).prod (uniformBoolCubeMeasure {v : V₂ // v ∉ T})) E' := by
    rw [← hpre, hmp.measure_preimage hE'_meas.nullMeasurableSet]
  have hbound : uniformBoolCubeMeasure V₂ E ≤ ENNReal.ofReal (1 / Real.sqrt (T.card : ℝ)) := by
    rw [hmeas_eq, Measure.prod_apply_symm hE'_meas]
    calc ∫⁻ bOut : ({v : V₂ // v ∉ T} → Bool),
          uniformBoolCubeMeasure T ((fun bIn ↦ (bIn, bOut)) ⁻¹' E')
          ∂(uniformBoolCubeMeasure {v : V₂ // v ∉ T})
      _ ≤ ∫⁻ _ : ({v : V₂ // v ∉ T} → Bool), ENNReal.ofReal (1 / Real.sqrt (T.card : ℝ))
          ∂(uniformBoolCubeMeasure {v : V₂ // v ∉ T}) := by
        refine lintegral_mono fun bOut ↦ ?_
        have hlo := littlewood_offord_real_le hw_ne (off bOut)
        rw [hsupp] at hlo
        have hslice : (fun bIn : T → Bool ↦ (bIn, bOut)) ⁻¹' E' =
            {bIn : T → Bool | (∑ v : T, if bIn v then w v else 0) = off bOut} := rfl
        rw [hslice, ← ENNReal.ofReal_toReal (measure_ne_top (uniformBoolCubeMeasure T) _),
          ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal hlo
      _ = ENNReal.ofReal (1 / Real.sqrt (T.card : ℝ)) := by
        rw [lintegral_const, measure_univ, mul_one]
  have hreal_bound : (uniformBoolCubeMeasure V₂).real E ≤ 1 / Real.sqrt (T.card : ℝ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  refine hreal_bound.trans ?_
  have hsqrt_le : Real.sqrt δ * Real.sqrt (Fintype.card V₂ : ℝ) ≤ Real.sqrt (T.card : ℝ) := by
    rw [← Real.sqrt_mul hδ.le]
    exact Real.sqrt_le_sqrt hT
  have hsqrt_pos : 0 < Real.sqrt δ * Real.sqrt (Fintype.card V₂ : ℝ) := by positivity
  have hrpow : ((Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ))) =
      1 / Real.sqrt (Fintype.card V₂ : ℝ) := by
    rw [Real.rpow_neg hcard_pos.le, ← Real.sqrt_eq_rpow, one_div]
  calc 1 / Real.sqrt (T.card : ℝ)
    _ ≤ 1 / (Real.sqrt δ * Real.sqrt (Fintype.card V₂ : ℝ)) :=
      one_div_le_one_div_of_le hsqrt_pos hsqrt_le
    _ = (1 / Real.sqrt δ) * (1 / Real.sqrt (Fintype.card V₂ : ℝ)) := by ring
    _ = (1 / Real.sqrt δ) * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

end Exposure

/-! ### 3. Main Anti-Concentration Estimates (`\ref{small-prob-same-degree}`) -/

section SmallDegreeProb

/-- **Lemma (`\ref{small-prob-same-degree}` (i))**: For `δ > 0`, there is `C > 0` depending only
on `δ` such that if `x, y : V₁` satisfy `|div_G(x, y)| ≥ δ |V₂|`, then for a uniformly random
subset `W = boolToFinset b ⊆ V₂`, `P(d_G^W(x) = d_G^W(y)) ≤ C |V₂| ^ (-1/2)`. -/
theorem small_prob_same_degree_pair :
    ∀ {δ : ℝ}, 0 < δ → ∃ C > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
      (G : SimpleGraph (V₁ ⊕ V₂)) (x y : V₁),
      δ * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ) →
      (uniformBoolCubeMeasure V₂).real
          {b : V₂ → Bool | bipDeg G (boolToFinset b) x = bipDeg G (boolToFinset b) y} ≤
        C * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro δ hδ
  refine ⟨1 / Real.sqrt δ, by positivity, fun {V₁ V₂} _ _ _ G x y hdiv ↦ ?_⟩
  classical
  let T : Finset V₂ := bipDiv G x y
  let f : V₂ → ℝ := fun v ↦
    (if G.Adj (Sum.inl x) (Sum.inr v) then (1 : ℝ) else 0) -
      (if G.Adj (Sum.inl y) (Sum.inr v) then (1 : ℝ) else 0)
  have hw : ∀ v : T, f v.1 ≠ 0 := by
    intro ⟨v, hv⟩
    rw [mem_bipDiv] at hv
    rcases hv with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · simp [f, hx, hy]
    · simp [f, hx, hy]
  let off : ({v : V₂ // v ∉ T} → Bool) → ℝ :=
    fun bOut ↦ - ∑ v : {v : V₂ // v ∉ T}, if bOut v then f v.1 else 0
  have hevent :
      {b : V₂ → Bool | bipDeg G (boolToFinset b) x = bipDeg G (boolToFinset b) y} =
        {b : V₂ → Bool | (∑ v : T, if b v.1 then f v.1 else 0) = off fun v ↦ b v.1} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    have hdiff : (bipDeg G (boolToFinset b) x : ℝ) - (bipDeg G (boolToFinset b) y : ℝ) =
        ∑ v : V₂, if b v then f v else 0 := by
      rw [bipDeg_boolToFinset_eq_sum, bipDeg_boolToFinset_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases hb : b v <;> simp [f]
    rw [← @Nat.cast_inj ℝ, ← sub_eq_zero, hdiff, sum_split_finset T f b]
    simp [off, add_eq_zero_iff_eq_neg]
  rw [hevent]
  exact uniformBoolCubeMeasure_real_sum_eq_le T hδ hdiv (fun v ↦ f v.1) hw off

/-- **Lemma (`\ref{small-prob-same-degree}` (ii))**: For `δ > 0`, there is `C > 0` depending only
on `δ` such that if `(x₁, y₁)` is an ordered pair and `(x₂, y₂)` is any pair in `V₁` with
`|divb_G(x₁, y₁) \ N_G(x₂)| ≥ δ |V₂|` and `|divb_G(x₁, y₁) \ N_G(y₂)| ≥ δ |V₂|`, then for a
uniformly random subset `W = boolToFinset b ⊆ V₂`,
`P(deg-diff_G^W(x₁, y₁) = deg-diff_G^W(x₂, y₂)) ≤ C |V₂| ^ (-1/2)`. -/
theorem small_prob_same_degree_orderedPair :
    ∀ {δ : ℝ}, 0 < δ → ∃ C > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
      [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂)) (x₁ y₁ x₂ y₂ : V₁),
      IsOrderedPair G x₁ y₁ →
      δ * (Fintype.card V₂ : ℝ) ≤ ((bipDivb G x₁ y₁ \ bipNbr G Finset.univ x₂).card : ℝ) →
      δ * (Fintype.card V₂ : ℝ) ≤ ((bipDivb G x₁ y₁ \ bipNbr G Finset.univ y₂).card : ℝ) →
      (uniformBoolCubeMeasure V₂).real
          {b : V₂ → Bool |
            bipDegDiff G (boolToFinset b) x₁ y₁ = bipDegDiff G (boolToFinset b) x₂ y₂} ≤
        C * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro δ hδ
  refine ⟨1 / Real.sqrt δ, by positivity, fun {V₁ V₂} _ _ _ _ G x₁ y₁ x₂ y₂ hord hT _ ↦ ?_⟩
  classical
  let T : Finset V₂ := bipDivb G x₁ y₁ \ bipNbr G Finset.univ x₂
  let g : V₂ → ℝ := fun v ↦
    ((if G.Adj (Sum.inl x₁) (Sum.inr v) then (1 : ℝ) else 0) -
      (if G.Adj (Sum.inl y₁) (Sum.inr v) then (1 : ℝ) else 0)) -
    ((if G.Adj (Sum.inl x₂) (Sum.inr v) then (1 : ℝ) else 0) -
      (if G.Adj (Sum.inl y₂) (Sum.inr v) then (1 : ℝ) else 0))
  have hw : ∀ v : T, g v.1 ≠ 0 := by
    intro ⟨v, hv⟩
    rw [Finset.mem_sdiff, mem_bipDivb_of_isOrderedPair hord, mem_bipNbr] at hv
    have hx₁ : G.Adj (Sum.inl x₁) (Sum.inr v) := hv.1.1
    have hy₁ : ¬ G.Adj (Sum.inl y₁) (Sum.inr v) := hv.1.2
    have hx₂ : ¬ G.Adj (Sum.inl x₂) (Sum.inr v) := fun h ↦ hv.2 ⟨Finset.mem_univ v, h⟩
    dsimp only [g]
    split_ifs <;> norm_num
  let off : ({v : V₂ // v ∉ T} → Bool) → ℝ :=
    fun bOut ↦ - ∑ v : {v : V₂ // v ∉ T}, if bOut v then g v.1 else 0
  have hevent :
      {b : V₂ → Bool |
        bipDegDiff G (boolToFinset b) x₁ y₁ = bipDegDiff G (boolToFinset b) x₂ y₂} =
        {b : V₂ → Bool | (∑ v : T, if b v.1 then g v.1 else 0) = off fun v ↦ b v.1} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    have hdiff : (bipDegDiff G (boolToFinset b) x₁ y₁ : ℝ) -
        (bipDegDiff G (boolToFinset b) x₂ y₂ : ℝ) = ∑ v : V₂, if b v then g v else 0 := by
      rw [bipDegDiff_boolToFinset_eq_sum, bipDegDiff_boolToFinset_eq_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases hb : b v <;> simp [g]
    rw [← @Int.cast_inj ℝ, ← sub_eq_zero, hdiff, sum_split_finset T g b]
    simp [off, add_eq_zero_iff_eq_neg]
  rw [hevent]
  exact uniformBoolCubeMeasure_real_sum_eq_le T hδ hT (fun v ↦ g v.1) hw off

end SmallDegreeProb

end Papers.arxiv_2207_12874
