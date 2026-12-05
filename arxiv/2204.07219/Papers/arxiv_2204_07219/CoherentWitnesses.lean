module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.CoherentPair

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Attainment, Sharpness, and Non-Vacuity Witnesses (`arXiv:2204.07219`)

Explicit finite-space constructions in every universe `u` establishing sharpness and non-vacuity
for Stanisław Cichomski and Fedor Petrov, *"A combinatorial proof of the Burdzy–Pitman
conjecture"* (`BiPv2.tex`, Sections 1 and 3):

1. `exists_isFiniteCoherentIndepPair_measureReal_eq`: for every $\delta \in (0, 1]$, an explicit
   two-valued coherent independent pair on a four-point product space attaining the exact upper
   bound $2\delta(1 - \delta)$.
2. `exists_isCoherentIndepPair_measureReal_gt_of_le_half`: for every $\delta \in [0, 1/2]$, a
   two-valued coherent independent pair achieving tail probability $1 > 2\delta(1 - \delta)$,
   proving sharpness of the threshold $\delta > 1/2$.
3. `exists_isCoherentPair_not_indep_measureReal_gt`: at $\delta = 2/3 \in (1/2, 1]$, a coherent
   (dependent) pair on a three-point space with tail probability $1/2 > 4/9 = 2\delta(1 - \delta)$,
   proving sharpness of the independence hypothesis.
4. `exists_extremal_and_interior_isCoherentIndepPair_three_quarters`: joint non-vacuity witness
   at $\delta = 3/4 \in (1/2, 1]$ exhibiting both an extremal pair attaining $3/8$ and an
   almost-surely non-constant interior pair with tail probability $8/25 \in (0, 3/8)$.
-/

public section

namespace Papers.arxiv_2204_07219

open Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory

/-! ### Finite discrete probability space helpers for explicit witnesses -/

private noncomputable def discreteWeightMeasure {α : Type*} (w : α → ℝ) : @Measure α ⊤ :=
  @Measure.sum α α ⊤ (fun a ↦ ENNReal.ofReal (w a) • @Measure.dirac α ⊤ a)

private lemma discreteWeightMeasure_apply {α : Type*} [Fintype α]
    (w : α → ℝ) (S : Set α) [DecidablePred (· ∈ S)] :
    discreteWeightMeasure w S = ∑ a : α, if a ∈ S then ENNReal.ofReal (w a) else 0 := by
  let _ : MeasurableSpace α := ⊤
  have hS : MeasurableSet S := trivial
  rw [discreteWeightMeasure, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' a hS, smul_eq_mul, Set.indicator_apply, Pi.one_apply]
  by_cases ha : a ∈ S <;> simp [ha]

private lemma discreteWeightMeasure_real_apply {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (S : Set α) [DecidablePred (· ∈ S)] :
    (discreteWeightMeasure w).real S = ∑ a : α, if a ∈ S then w a else 0 := by
  classical
  rw [Measure.real, discreteWeightMeasure_apply]
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · simp [ha, ENNReal.toReal_ofReal (hw a)]
  · simp [ha]

private lemma isProbabilityMeasure_discreteWeightMeasure {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    @IsProbabilityMeasure α ⊤ (discreteWeightMeasure w) := by
  classical
  refine @IsProbabilityMeasure.mk α ⊤ (discreteWeightMeasure w) ?_
  rw [discreteWeightMeasure_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one]

private lemma setIntegral_discreteWeightMeasure {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) (T : Set α)
    [DecidablePred (· ∈ T)] (h : α → ℝ) :
    let _ : MeasurableSpace α := ⊤
    ∫ a in T, h a ∂(discreteWeightMeasure w) = ∑ a : α, if a ∈ T then w a * h a else 0 := by
  classical
  intro _
  let P : Measure α := discreteWeightMeasure w
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_discreteWeightMeasure hw hsum
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hT : MeasurableSet T := trivial
  have h_ind_int : Integrable (T.indicator h) P := Integrable.of_finite
  rw [← integral_indicator hT, integral_fintype h_ind_int]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hwa : P.real {a} = w a := by
    rw [discreteWeightMeasure_real_apply hw {a}]
    simp
  rw [smul_eq_mul, hwa, Set.indicator_apply]
  by_cases ha : a ∈ T <;> simp [ha]

private lemma ae_eq_condExp_comap_discreteWeightMeasure {α β : Type*} [Fintype α]
    [Finite β] [DecidableEq β] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : α, w a = 1) (g : α → β) (A : Set α) [DecidablePred (· ∈ A)] (f : β → ℝ)
    (hfiber : ∀ b : β, (∑ a : α, if g a = b then w a * f b else 0) =
      ∑ a : α, if g a = b ∧ a ∈ A then w a else 0) :
    let _ : MeasurableSpace α := ⊤
    let P : Measure α := discreteWeightMeasure w
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_discreteWeightMeasure hw hsum
    let 𝒢 : MeasurableSpace α := @MeasurableSpace.comap α β g ⊤
    (f ∘ g) =ᵐ[P] P[A.indicator (1 : α → ℝ) | 𝒢] := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let mα : MeasurableSpace α := ⊤
  let mβ : MeasurableSpace β := ⊤
  let P : Measure α := discreteWeightMeasure w
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_discreteWeightMeasure hw hsum
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let 𝒢 : MeasurableSpace α := @MeasurableSpace.comap α β g ⊤
  have h𝒢 : 𝒢 ≤ mα := le_top
  have h_f_meas : @Measurable β ℝ ⊤ _ f := measurable_of_countable f
  have h_g_meas : @Measurable α β 𝒢 ⊤ g := @comap_measurable α β ⊤ g
  have h_fg_meas : @Measurable α ℝ 𝒢 _ (f ∘ g) := h_f_meas.comp h_g_meas
  have h_int_ind : Integrable (A.indicator (1 : α → ℝ)) P := Integrable.of_finite
  have h_int_fg : Integrable (f ∘ g) P := Integrable.of_finite
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 h_int_ind
    (fun _ _ _ ↦ h_int_fg.integrableOn) (fun s hs _ ↦ ?_)
    h_fg_meas.stronglyMeasurable.aestronglyMeasurable
  rcases hs with ⟨S, _, rfl⟩
  rw [setIntegral_discreteWeightMeasure hw hsum (g ⁻¹' S) (f ∘ g),
    setIntegral_discreteWeightMeasure hw hsum (g ⁻¹' S) (A.indicator (1 : α → ℝ))]
  simp only [Set.mem_preimage, Function.comp_apply]
  have h_lhs : (∑ a : α, if g a ∈ S then w a * f (g a) else 0) =
      ∑ b : β, if b ∈ S then (∑ a : α, if g a = b then w a * f b else 0) else 0 := by
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hga : g a = b <;> simp [hga, hb]
    · simp only [hb, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hga : g a = b <;> simp [hga, hb]
  have h_rhs : (∑ a : α, if g a ∈ S then w a * A.indicator (1 : α → ℝ) a else 0) =
      ∑ b : β, if b ∈ S then (∑ a : α, if g a = b ∧ a ∈ A then w a else 0) else 0 := by
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hga : g a = b <;> by_cases haA : a ∈ A <;> simp [hga, hb, haA]
    · simp only [hb, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hga : g a = b <;> simp [hga, hb]
  rw [h_lhs, h_rhs]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ S
  · simp [hb, hfiber b]
  · simp [hb]

/-! ### Attainment and hypothesis-sharpness witnesses -/

/-- For every universe `u` and every `δ ∈ (0, 1]`, there exists a probability space `(Ω, mΩ, P)`
in `Type u`, independent sub-σ-algebras `𝒢, ℋ ≤ mΩ`, a measurable event `A`, and a two-valued
coherent independent pair `(X, Y)` agreeing almost everywhere with `P[A.indicator 1 | 𝒢]` and
`P[A.indicator 1 | ℋ]` such that both `(X, Y)` and the canonical conditional expectation pair
attain `P.real {ω | δ ≤ |X ω - Y ω|} = 2 * δ * (1 - δ)`. -/
theorem exists_isFiniteCoherentIndepPair_measureReal_eq.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω) (X Y : Ω → ℝ),
      MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
      IsFiniteCoherentIndepPair (mΩ := mΩ) P 2 X Y ∧
      X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] ∧
      Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] ∧
      P.real {ω | δ ≤ |X ω - Y ω|} = 2 * δ * (1 - δ) ∧
      P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
        (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = 2 * δ * (1 - δ) := by
  classical
  rcases hδ with ⟨hδ_pos, hδ_le⟩
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
  let Ω : Type u := ULift.{u} (Bool × Bool)
  let mΩ : MeasurableSpace Ω := ⊤
  let wb : Bool → ℝ := fun b ↦ if b then δ else 1 - δ
  have hwb_nonneg : ∀ b, 0 ≤ wb b := fun b ↦ by cases b <;> simp [wb, hδ_nonneg, h1δ_nonneg]
  let w : Ω → ℝ := fun ω ↦ wb ω.down.1 * wb ω.down.2
  have hw_nonneg : ∀ ω : Ω, 0 ≤ w ω := fun ω ↦ mul_nonneg (hwb_nonneg _) (hwb_nonneg _)
  have h_ulift_sum_real : ∀ f : Bool × Bool → ℝ,
      (∑ ω : Ω, f ω.down) = (f (true, true) + f (true, false)) +
        (f (false, true) + f (false, false)) := by
    intro f
    have h_eq : (∑ ω : Ω, f ω.down) = ∑ p : Bool × Bool, f p :=
      Equiv.ulift.sum_comp f
    rw [h_eq, Fintype.sum_prod_type]
    simp [add_assoc]
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    have h1 := h_ulift_sum_real (fun p ↦ wb p.1 * wb p.2)
    dsimp only [w]
    rw [h1]
    simp only [wb, ↓reduceIte, Bool.false_eq_true]
    ring
  let P : @Measure Ω ⊤ := discreteWeightMeasure w
  have hP : @IsProbabilityMeasure Ω ⊤ P :=
    isProbabilityMeasure_discreteWeightMeasure hw_nonneg hw_sum
  let fst : Ω → Bool := fun ω ↦ ω.down.1
  let snd : Ω → Bool := fun ω ↦ ω.down.2
  let 𝒢 : MeasurableSpace Ω := @MeasurableSpace.comap Ω Bool fst ⊤
  let ℋ : MeasurableSpace Ω := @MeasurableSpace.comap Ω Bool snd ⊤
  have h𝒢 : 𝒢 ≤ mΩ := le_top
  have hℋ : ℋ ≤ mΩ := le_top
  have h_real_ne_top : ∀ S : Set Ω, P S = ENNReal.ofReal (P.real S) :=
    fun S ↦ (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
  have hIndep : @Indep Ω 𝒢 ℋ ⊤ P := by
    rw [@Indep_iff Ω 𝒢 ℋ ⊤ P]
    rintro t₁ t₂ ⟨S₁, _, rfl⟩ ⟨S₂, _, rfl⟩
    rw [h_real_ne_top, h_real_ne_top (fst ⁻¹' S₁), h_real_ne_top (snd ⁻¹' S₂),
      ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    rw [discreteWeightMeasure_real_apply hw_nonneg,
      discreteWeightMeasure_real_apply hw_nonneg,
      discreteWeightMeasure_real_apply hw_nonneg]
    have h1 := h_ulift_sum_real (fun p ↦ if p.1 ∈ S₁ ∧ p.2 ∈ S₂ then wb p.1 * wb p.2 else 0)
    have h2 := h_ulift_sum_real (fun p ↦ if p.1 ∈ S₁ then wb p.1 * wb p.2 else 0)
    have h3 := h_ulift_sum_real (fun p ↦ if p.2 ∈ S₂ then wb p.1 * wb p.2 else 0)
    simp only [fst, snd, Set.mem_inter_iff, Set.mem_preimage, w]
    rw [h1, h2, h3]
    by_cases ht₁ : true ∈ S₁ <;> by_cases hf₁ : false ∈ S₁ <;>
      by_cases ht₂ : true ∈ S₂ <;> by_cases hf₂ : false ∈ S₂ <;>
      simp [ht₁, hf₁, ht₂, hf₂, wb] <;> ring
  let A : Set Ω := {ULift.up (true, true)}
  let fval : Bool → ℝ := fun b ↦ if b then δ else 0
  let X : Ω → ℝ := fval ∘ fst
  let Y : Ω → ℝ := fval ∘ snd
  have h_mem_A : ∀ ω : Ω, (ω = ULift.up (true, true)) ↔ (ω.down = (true, true)) :=
    fun ω ↦ ⟨fun h ↦ by subst h; rfl, fun h ↦ ULift.ext h⟩
  have hX : X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum fst A fval (fun b ↦ ?_)
    simp only [A, Set.mem_singleton_iff, h_mem_A]
    have h1 := h_ulift_sum_real (fun p ↦ if p.1 = b then (wb p.1 * wb p.2) * fval b else 0)
    have h2 := h_ulift_sum_real (fun p ↦ if p.1 = b ∧ p = (true, true) then wb p.1 * wb p.2 else 0)
    dsimp only [fst, w]
    rw [h1, h2]
    cases b <;> simp [wb, fval]; ring
  have hY : Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum snd A fval (fun b ↦ ?_)
    simp only [A, Set.mem_singleton_iff, h_mem_A]
    have h1 := h_ulift_sum_real (fun p ↦ if p.2 = b then (wb p.1 * wb p.2) * fval b else 0)
    have h2 := h_ulift_sum_real (fun p ↦ if p.2 = b ∧ p = (true, true) then wb p.1 * wb p.2 else 0)
    dsimp only [snd, w]
    rw [h1, h2]
    cases b <;> simp [wb, fval]; ring
  have hCI : @IsCoherentIndepPair Ω ⊤ P X Y :=
    (@isCoherentIndepPair_iff_exists_indep Ω ⊤ P hP X Y).mpr
      ⟨𝒢, ℋ, h𝒢, hℋ, A, trivial, hIndep, hX, hY⟩
  have h_range_fval : ∀ g : Ω → Bool, (Set.range (fval ∘ g)).Finite ∧
      (Set.range (fval ∘ g)).ncard ≤ 2 := by
    intro g
    have hsub : Set.range (fval ∘ g) ⊆ (({δ, 0} : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨ω, rfl⟩
      dsimp only [Function.comp_apply]
      cases g ω <;> simp [fval]
    refine ⟨({δ, 0} : Finset ℝ).finite_toSet.subset hsub, ?_⟩
    calc
      (Set.range (fval ∘ g)).ncard ≤ (({δ, 0} : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub ({δ, 0} : Finset ℝ).finite_toSet
      _ = ({δ, 0} : Finset ℝ).card := Set.ncard_coe_finset _
      _ ≤ 2 := Finset.card_le_two
  have hFCI : @IsFiniteCoherentIndepPair Ω ⊤ P 2 X Y :=
    ⟨hCI, (h_range_fval fst).1, (h_range_fval fst).2, (h_range_fval snd).1, (h_range_fval snd).2⟩
  have h_tail_XY : P.real {ω | δ ≤ |X ω - Y ω|} = 2 * δ * (1 - δ) := by
    rw [discreteWeightMeasure_real_apply hw_nonneg]
    have h1 := h_ulift_sum_real
      (fun p ↦ if δ ≤ |fval p.1 - fval p.2| then wb p.1 * wb p.2 else 0)
    dsimp only [Set.mem_ofPred_eq, X, Y, Function.comp_apply, fst, snd, w]
    rw [h1]
    have hnot : ¬ δ ≤ 0 := not_le.mpr hδ_pos
    have hpos_abs : δ ≤ |δ| := by rw [abs_of_pos hδ_pos]
    simp only [fval, wb, ↓reduceIte, Bool.false_eq_true, sub_self, abs_zero, hnot, sub_zero,
      hpos_abs, zero_sub, abs_neg]
    ring
  have h_tail_ce : P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
      (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = 2 * δ * (1 - δ) := by
    have h_ae : ({ω : Ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
        (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} : Set Ω) =ᵐ[P] {ω | δ ≤ |X ω - Y ω|} := by
      filter_upwards [hX, hY] with ω hXω hYω
      simp [← hXω, ← hYω]
    rw [Measure.real, measure_congr h_ae, ← Measure.real, h_tail_XY]
  exact ⟨Ω, ⊤, P, hP, 𝒢, ℋ, h𝒢, hℋ, A, X, Y, trivial, hIndep, hFCI, hX, hY, h_tail_XY, h_tail_ce⟩

/-- Sharpness of the hypothesis `1 / 2 < δ`: for every `δ ∈ [0, 1 / 2]`, there exists a finite
probability space and a two-valued coherent independent pair `(X, Y)` satisfying
`P.real {ω | δ ≤ |X ω - Y ω|} = 1 > 2 * δ * (1 - δ)`. -/
theorem exists_isCoherentIndepPair_measureReal_gt_of_le_half.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ),
      IsFiniteCoherentIndepPair P 2 X Y ∧
      P.real {ω | δ ≤ |X ω - Y ω|} = 1 ∧
      2 * δ * (1 - δ) < P.real {ω | δ ≤ |X ω - Y ω|} := by
  classical
  rcases hδ with ⟨_, hδ_le⟩
  let Ω : Type u := ULift.{u} Bool
  let mΩ : MeasurableSpace Ω := ⊤
  let w : Ω → ℝ := fun _ ↦ 1 / 2
  have hw_nonneg : ∀ ω : Ω, 0 ≤ w ω := fun _ ↦ by norm_num [w]
  have h_ulift_sum : ∀ f : Bool → ℝ, (∑ ω : Ω, f ω.down) = f true + f false := by
    intro f
    have h_eq : (∑ ω : Ω, f ω.down) = ∑ b : Bool, f b := Equiv.ulift.sum_comp f
    rw [h_eq, Fintype.sum_bool]
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    have h1 := h_ulift_sum (fun _ ↦ (1 / 2 : ℝ))
    dsimp only [w]
    rw [h1]
    norm_num
  let P : @Measure Ω ⊤ := discreteWeightMeasure w
  have hP : @IsProbabilityMeasure Ω ⊤ P :=
    isProbabilityMeasure_discreteWeightMeasure hw_nonneg hw_sum
  let gConst : Ω → Unit := fun _ ↦ ()
  let gId : Ω → Bool := fun ω ↦ ω.down
  let 𝒢 : MeasurableSpace Ω := @MeasurableSpace.comap Ω Unit gConst ⊤
  let ℋ : MeasurableSpace Ω := @MeasurableSpace.comap Ω Bool gId ⊤
  have hIndep : @Indep Ω 𝒢 ℋ ⊤ P := by
    rw [@Indep_iff Ω 𝒢 ℋ ⊤ P]
    rintro t₁ t₂ ⟨S₁, _, rfl⟩ _
    by_cases hS : () ∈ S₁
    · have ht₁ : gConst ⁻¹' S₁ = Set.univ := by ext ω; simp [gConst, hS]
      rw [ht₁, Set.univ_inter, @measure_univ Ω ⊤ P hP, one_mul]
    · have ht₁ : gConst ⁻¹' S₁ = ∅ := by ext ω; simp [gConst, hS]
      rw [ht₁, Set.empty_inter, measure_empty, zero_mul]
  let A : Set Ω := {ULift.up true}
  let fX : Unit → ℝ := fun _ ↦ 1 / 2
  let fY : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Ω → ℝ := fX ∘ gConst
  let Y : Ω → ℝ := fY ∘ gId
  have h_mem_A : ∀ ω : Ω, (ω ∈ A) ↔ (ω.down = true) :=
    fun ω ↦ ⟨fun hA ↦ by cases ω; cases hA; rfl, fun h0 ↦ ULift.ext h0⟩
  have hX : X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum gConst A fX (fun u ↦ ?_)
    cases u
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun _ ↦ (1 / 2 : ℝ) * (1 / 2))
    have h2 := h_ulift_sum (fun b ↦ if b = true then (1 / 2 : ℝ) else 0)
    dsimp only [gConst, w, fX]
    simp only [↓reduceIte, true_and]
    rw [h1, h2]
    norm_num
  have hY : Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum gId A fY (fun b ↦ ?_)
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun x ↦ if x = b then (1 / 2 : ℝ) * fY b else 0)
    have h2 := h_ulift_sum (fun x ↦ if x = b ∧ x = true then (1 / 2 : ℝ) else 0)
    dsimp only [gId, w]
    rw [h1, h2]
    cases b <;> simp [fY]
  have hCI : @IsCoherentIndepPair Ω ⊤ P X Y :=
    (@isCoherentIndepPair_iff_exists_indep Ω ⊤ P hP X Y).mpr
      ⟨𝒢, ℋ, le_top, le_top, A, trivial, hIndep, hX, hY⟩
  have hX_fin : (Set.range X).Finite ∧ (Set.range X).ncard ≤ 2 := by
    have hsub : Set.range X ⊆ (({1 / 2} : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨_, rfl⟩
      simp [X, fX]
    refine ⟨({1 / 2} : Finset ℝ).finite_toSet.subset hsub, ?_⟩
    calc
      (Set.range X).ncard ≤ (({1 / 2} : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub ({1 / 2} : Finset ℝ).finite_toSet
      _ = ({1 / 2} : Finset ℝ).card := Set.ncard_coe_finset _
      _ ≤ 2 := by simp
  have hY_fin : (Set.range Y).Finite ∧ (Set.range Y).ncard ≤ 2 := by
    have hsub : Set.range Y ⊆ (({1, 0} : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨ω, rfl⟩
      cases ω.down <;> simp [Y, fY, gId]
    refine ⟨({1, 0} : Finset ℝ).finite_toSet.subset hsub, ?_⟩
    calc
      (Set.range Y).ncard ≤ (({1, 0} : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub ({1, 0} : Finset ℝ).finite_toSet
      _ = ({1, 0} : Finset ℝ).card := Set.ncard_coe_finset _
      _ ≤ 2 := Finset.card_le_two
  have hFCI : @IsFiniteCoherentIndepPair Ω ⊤ P 2 X Y :=
    ⟨hCI, hX_fin.1, hX_fin.2, hY_fin.1, hY_fin.2⟩
  have h_tail : P.real {ω | δ ≤ |X ω - Y ω|} = 1 := by
    have h_univ : ({ω : Ω | δ ≤ |X ω - Y ω|} : Set Ω) = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Y, fX, fY, gConst, gId,
        Function.comp_apply]
      cases ω.down <;> norm_num <;> exact hδ_le
    rw [h_univ]
    exact @probReal_univ Ω ⊤ P hP
  have h_gt : 2 * δ * (1 - δ) < 1 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  exact ⟨Ω, ⊤, P, hP, X, Y, hFCI, h_tail, h_tail.symm ▸ h_gt⟩

/-- Sharpness of the independence hypothesis: at `δ = 2 / 3 ∈ (1 / 2, 1]`, there exists a finite
probability space and a coherent (dependent) pair `(X, Y)` satisfying `¬ IndepFun X Y P` and
`P.real {ω | δ ≤ |X ω - Y ω|} = 1 / 2 > 4 / 9 = 2 * δ * (1 - δ)`. -/
theorem exists_isCoherentPair_not_indep_measureReal_gt.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ) (δ : ℝ),
      δ ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧
      IsCoherentPair P X Y ∧
      ¬ IndepFun X Y P ∧
      P.real {ω | δ ≤ |X ω - Y ω|} = 1 / 2 ∧
      2 * δ * (1 - δ) < P.real {ω | δ ≤ |X ω - Y ω|} := by
  classical
  let Ω : Type u := ULift.{u} (Fin 3)
  let mΩ : MeasurableSpace Ω := ⊤
  let wFin : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let w : Ω → ℝ := fun ω ↦ wFin ω.down
  have hw_nonneg : ∀ ω : Ω, 0 ≤ w ω := by
    rintro ⟨i⟩
    fin_cases i <;> norm_num [w, wFin]
  have h_ulift_sum : ∀ f : Fin 3 → ℝ, (∑ ω : Ω, f ω.down) = f 0 + f 1 + f 2 := by
    intro f
    have h_eq : (∑ ω : Ω, f ω.down) = ∑ i : Fin 3, f i := Equiv.ulift.sum_comp f
    rw [h_eq, Fin.sum_univ_three]
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    have h1 := h_ulift_sum wFin
    dsimp only [w]
    rw [h1]
    norm_num [wFin]
  let P : @Measure Ω ⊤ := discreteWeightMeasure w
  have hP : @IsProbabilityMeasure Ω ⊤ P :=
    isProbabilityMeasure_discreteWeightMeasure hw_nonneg hw_sum
  let g : Ω → Bool := fun ω ↦ decide (ω.down = 0 ∨ ω.down = 1)
  let h : Ω → Bool := fun ω ↦ decide (ω.down = 0 ∨ ω.down = 2)
  let 𝒢 : MeasurableSpace Ω := @MeasurableSpace.comap Ω Bool g ⊤
  let ℋ : MeasurableSpace Ω := @MeasurableSpace.comap Ω Bool h ⊤
  let A : Set Ω := {ULift.up 0}
  let fval : Bool → ℝ := fun b ↦ if b then 2 / 3 else 0
  let X : Ω → ℝ := fval ∘ g
  let Y : Ω → ℝ := fval ∘ h
  have h_mem_A : ∀ ω : Ω, (ω ∈ A) ↔ (ω.down = 0) :=
    fun ω ↦ ⟨fun hA ↦ by cases ω; cases hA; rfl, fun h0 ↦ ULift.ext h0⟩
  have hX : X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum g A fval (fun b ↦ ?_)
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun i ↦ if decide (i = 0 ∨ i = 1) = b then wFin i * fval b else 0)
    have h2 := h_ulift_sum (fun i ↦ if decide (i = 0 ∨ i = 1) = b ∧ i = 0 then wFin i else 0)
    dsimp only [g, w]
    rw [h1, h2]
    cases b <;> norm_num [wFin, fval]
  have hY : Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum h A fval (fun b ↦ ?_)
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun i ↦ if decide (i = 0 ∨ i = 2) = b then wFin i * fval b else 0)
    have h2 := h_ulift_sum (fun i ↦ if decide (i = 0 ∨ i = 2) = b ∧ i = 0 then wFin i else 0)
    dsimp only [h, w]
    rw [h1, h2]
    cases b <;> norm_num [wFin, fval]
  have hCoh : @IsCoherentPair Ω ⊤ P X Y :=
    ⟨hP, 𝒢, ℋ, le_top, le_top, A, trivial, hX, hY⟩
  have hNotIndep : ¬ @IndepFun Ω ℝ ℝ ⊤ _ _ X Y P := by
    intro hInd
    have h_eq := hInd.measure_inter_preimage_eq_mul {0} {0}
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have h_real : P.real (X ⁻¹' {0} ∩ Y ⁻¹' {0}) =
        P.real (X ⁻¹' {0}) * P.real (Y ⁻¹' {0}) := by
      simp only [Measure.real, h_eq, ENNReal.toReal_mul]
    rw [discreteWeightMeasure_real_apply hw_nonneg,
      discreteWeightMeasure_real_apply hw_nonneg,
      discreteWeightMeasure_real_apply hw_nonneg] at h_real
    have h_inter : (∑ ω : Ω, if ω ∈ X ⁻¹' {0} ∩ Y ⁻¹' {0} then w ω else 0) = 0 := by
      have h1 := h_ulift_sum (fun i ↦
        if fval (decide (i = 0 ∨ i = 1)) = 0 ∧ fval (decide (i = 0 ∨ i = 2)) = 0
        then wFin i else 0)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, X, Y,
        Function.comp_apply, g, h, w]
      rw [h1]
      norm_num [wFin, fval]
    have h_X0 : (∑ ω : Ω, if ω ∈ X ⁻¹' {0} then w ω else 0) = 1 / 4 := by
      have h1 := h_ulift_sum (fun i ↦ if fval (decide (i = 0 ∨ i = 1)) = 0 then wFin i else 0)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, X, Function.comp_apply, g, w]
      rw [h1]
      norm_num [wFin, fval]
    have h_Y0 : (∑ ω : Ω, if ω ∈ Y ⁻¹' {0} then w ω else 0) = 1 / 4 := by
      have h1 := h_ulift_sum (fun i ↦ if fval (decide (i = 0 ∨ i = 2)) = 0 then wFin i else 0)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Y, Function.comp_apply, h, w]
      rw [h1]
      norm_num [wFin, fval]
    rw [h_inter, h_X0, h_Y0] at h_real
    norm_num at h_real
  let δ : ℝ := 2 / 3
  have hδ_mem : δ ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  have h_tail : P.real {ω | δ ≤ |X ω - Y ω|} = 1 / 2 := by
    rw [discreteWeightMeasure_real_apply hw_nonneg]
    have h1 := h_ulift_sum (fun i ↦
      if δ ≤ |fval (decide (i = 0 ∨ i = 1)) - fval (decide (i = 0 ∨ i = 2))|
      then wFin i else 0)
    dsimp only [Set.mem_ofPred_eq, X, Y, Function.comp_apply, g, h, w]
    rw [h1]
    norm_num [wFin, fval, δ]
  have h_gt : 2 * δ * (1 - δ) < P.real {ω | δ ≤ |X ω - Y ω|} := by
    rw [h_tail]
    norm_num [δ]
  exact ⟨Ω, ⊤, P, hP, X, Y, δ, hδ_mem, hCoh, hNotIndep, h_tail, h_gt⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

private lemma exists_interior_isCoherentIndepPair_three_quarters.{u} :
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (X₂ Y₂ : Ω₂ → ℝ),
      IsCoherentIndepPair P₂ X₂ Y₂ ∧
      (∀ c : ℝ, ¬ (X₂ =ᵐ[P₂] fun _ ↦ c)) ∧
      (∀ c : ℝ, ¬ (Y₂ =ᵐ[P₂] fun _ ↦ c)) ∧
      0 < P₂.real {ω | (3 / 4 : ℝ) ≤ |X₂ ω - Y₂ ω|} ∧
      P₂.real {ω | (3 / 4 : ℝ) ≤ |X₂ ω - Y₂ ω|} < 2 * (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ)) := by
  classical
  let Ω₂ : Type u := ULift.{u} (Fin 2 × Fin 2)
  let _ : MeasurableSpace Ω₂ := ⊤
  let _ : MeasurableSpace (Fin 2) := ⊤
  let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let w : Ω₂ → ℝ := fun ω ↦ p ω.down.1 * p ω.down.2
  have hw_nonneg : ∀ ω : Ω₂, 0 ≤ w ω := fun ω ↦ by
    rcases ω with ⟨⟨i, j⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num [w, p]
  have h_ulift_sum : ∀ f : Fin 2 × Fin 2 → ℝ,
      (∑ ω : Ω₂, f ω.down) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
    intro f
    have h_eq : (∑ ω : Ω₂, f ω.down) = ∑ ij : Fin 2 × Fin 2, f ij := Equiv.ulift.sum_comp f
    rw [h_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hw_sum : ∑ ω : Ω₂, w ω = 1 := by
    have h1 := h_ulift_sum (fun ij ↦ p ij.1 * p ij.2)
    dsimp only [w]
    rw [h1]
    norm_num [p]
  let P₂ : @Measure Ω₂ ⊤ := discreteWeightMeasure w
  have hP₂ : @IsProbabilityMeasure Ω₂ ⊤ P₂ :=
    isProbabilityMeasure_discreteWeightMeasure hw_nonneg hw_sum
  let fst₂ : Ω₂ → Fin 2 := fun ω ↦ ω.down.1
  let snd₂ : Ω₂ → Fin 2 := fun ω ↦ ω.down.2
  let 𝒢₂ : MeasurableSpace Ω₂ := @MeasurableSpace.comap Ω₂ (Fin 2) fst₂ ⊤
  let ℋ₂ : MeasurableSpace Ω₂ := @MeasurableSpace.comap Ω₂ (Fin 2) snd₂ ⊤
  let A₂ : Set Ω₂ := {ULift.up (0, 0)}
  let fval : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 / 5 else 0
  let X₂ : Ω₂ → ℝ := fval ∘ fst₂
  let Y₂ : Ω₂ → ℝ := fval ∘ snd₂
  have h_mem_A : ∀ ω : Ω₂, (ω ∈ A₂) ↔ (ω.down = (0, 0)) :=
    fun ω ↦ ⟨fun hA ↦ by cases ω; cases hA; rfl, fun h0 ↦ ULift.ext h0⟩
  have hX₂ : X₂ =ᵐ[P₂] P₂[A₂.indicator (1 : Ω₂ → ℝ) | 𝒢₂] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum fst₂ A₂ fval (fun b ↦ ?_)
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun ij ↦ if ij.1 = b then p ij.1 * p ij.2 * fval b else 0)
    have h2 := h_ulift_sum (fun ij ↦ if ij.1 = b ∧ ij = (0, 0) then p ij.1 * p ij.2 else 0)
    dsimp only [fst₂, w]
    rw [h1, h2]
    fin_cases b <;> norm_num [p, fval]
  have hY₂ : Y₂ =ᵐ[P₂] P₂[A₂.indicator (1 : Ω₂ → ℝ) | ℋ₂] := by
    refine ae_eq_condExp_comap_discreteWeightMeasure hw_nonneg hw_sum snd₂ A₂ fval (fun b ↦ ?_)
    simp_rw [h_mem_A]
    have h1 := h_ulift_sum (fun ij ↦ if ij.2 = b then p ij.1 * p ij.2 * fval b else 0)
    have h2 := h_ulift_sum (fun ij ↦ if ij.2 = b ∧ ij = (0, 0) then p ij.1 * p ij.2 else 0)
    dsimp only [snd₂, w]
    rw [h1, h2]
    fin_cases b <;> norm_num [p, fval]
  have hCoh : @IsCoherentPair Ω₂ ⊤ P₂ X₂ Y₂ := by
    rw [@isCoherentPair_iff Ω₂ ⊤ P₂ hP₂ X₂ Y₂]
    exact ⟨𝒢₂, ℋ₂, le_top, le_top, A₂, trivial, hX₂, hY₂⟩
  have hIndep : @IndepFun Ω₂ ℝ ℝ ⊤ _ _ X₂ Y₂ P₂ := by
    have h_coord : @IndepFun Ω₂ (Fin 2) (Fin 2) ⊤ ⊤ ⊤ fst₂ snd₂ P₂ := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₂ _),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top P₂ _) (measure_ne_top P₂ _)),
        ENNReal.toReal_mul]
      congr 1
      simp only [← measureReal_def]
      rw [@discreteWeightMeasure_real_apply Ω₂ _ w hw_nonneg,
        @discreteWeightMeasure_real_apply Ω₂ _ w hw_nonneg,
        @discreteWeightMeasure_real_apply Ω₂ _ w hw_nonneg]
      have h1 := h_ulift_sum (fun ij ↦ if ij.1 ∈ s ∧ ij.2 ∈ t then p ij.1 * p ij.2 else 0)
      have h2 := h_ulift_sum (fun ij ↦ if ij.1 ∈ s then p ij.1 * p ij.2 else 0)
      have h3 := h_ulift_sum (fun ij ↦ if ij.2 ∈ t then p ij.1 * p ij.2 else 0)
      simp only [Set.mem_inter_iff, Set.mem_preimage, fst₂, snd₂, w]
      rw [h1, h2, h3]
      by_cases hs0 : (0 : Fin 2) ∈ s <;> by_cases hs1 : (1 : Fin 2) ∈ s <;>
        by_cases ht0 : (0 : Fin 2) ∈ t <;> by_cases ht1 : (1 : Fin 2) ∈ t <;>
        simp [hs0, hs1, ht0, ht1] <;> norm_num [p]
    exact @IndepFun.comp Ω₂ (Fin 2) (Fin 2) ℝ ℝ ⊤ P₂ fst₂ snd₂ ⊤ ⊤ _ _ fval fval h_coord
      (measurable_of_countable fval) (measurable_of_countable fval)
  have hCI₂ : @IsCoherentIndepPair Ω₂ ⊤ P₂ X₂ Y₂ :=
    (@isCoherentIndepPair_iff Ω₂ ⊤ P₂ X₂ Y₂).mpr ⟨hCoh, hIndep⟩
  have h_atom_pos : ∀ ij : Fin 2 × Fin 2, P₂ {ULift.up ij} ≠ 0 := by
    intro ij hzero
    have hreal0 : (@Measure.real Ω₂ ⊤ P₂ {ULift.up ij}) = 0 := by
      simp [measureReal_def, hzero]
    rw [@discreteWeightMeasure_real_apply Ω₂ _ w hw_nonneg] at hreal0
    have hsum_eq : (∑ ω : Ω₂, if ω ∈ ({ULift.up ij} : Set Ω₂) then w ω else 0) =
        p ij.1 * p ij.2 := by
      have h1 := h_ulift_sum (fun kl ↦ if kl = ij then p kl.1 * p kl.2 else 0)
      have h_mem : ∀ ω : Ω₂, (ω ∈ ({ULift.up ij} : Set Ω₂)) ↔ (ω.down = ij) :=
        fun ω ↦ ⟨fun h ↦ by cases ω; cases h; rfl, fun h ↦ ULift.ext h⟩
      simp_rw [h_mem]
      dsimp only [w]
      rw [h1]
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hsum_eq] at hreal0
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [p] at hreal0
  have hX₂_nonconst : ∀ c : ℝ, ¬ (X₂ =ᵐ[P₂] fun _ ↦ c) := by
    intro c hae
    have h00 : X₂ (ULift.up (0, 0)) = c := by
      by_contra hne
      exact h_atom_pos (0, 0)
        (measure_mono_null (fun ω hω ↦ by subst hω; exact hne) hae)
    have h10 : X₂ (ULift.up (1, 0)) = c := by
      by_contra hne
      exact h_atom_pos (1, 0)
        (measure_mono_null (fun ω hω ↦ by subst hω; exact hne) hae)
    have h45 : X₂ (ULift.up (0, 0)) = 4 / 5 := by simp [X₂, fst₂, fval]
    have h0 : X₂ (ULift.up (1, 0)) = 0 := by simp [X₂, fst₂, fval]
    linarith
  have hY₂_nonconst : ∀ c : ℝ, ¬ (Y₂ =ᵐ[P₂] fun _ ↦ c) := by
    intro c hae
    have h00 : Y₂ (ULift.up (0, 0)) = c := by
      by_contra hne
      exact h_atom_pos (0, 0)
        (measure_mono_null (fun ω hω ↦ by subst hω; exact hne) hae)
    have h01 : Y₂ (ULift.up (0, 1)) = c := by
      by_contra hne
      exact h_atom_pos (0, 1)
        (measure_mono_null (fun ω hω ↦ by subst hω; exact hne) hae)
    have h45 : Y₂ (ULift.up (0, 0)) = 4 / 5 := by simp [Y₂, snd₂, fval]
    have h0 : Y₂ (ULift.up (0, 1)) = 0 := by simp [Y₂, snd₂, fval]
    linarith
  have htail₂ : (@Measure.real Ω₂ ⊤ P₂ {ω | (3 / 4 : ℝ) ≤ |X₂ ω - Y₂ ω|}) = 8 / 25 := by
    rw [@discreteWeightMeasure_real_apply Ω₂ _ w hw_nonneg]
    have h1 := h_ulift_sum (fun ij ↦
      if (3 / 4 : ℝ) ≤ |fval ij.1 - fval ij.2| then p ij.1 * p ij.2 else 0)
    dsimp only [Set.mem_ofPred_eq, X₂, Y₂, Function.comp_apply, fst₂, snd₂, w]
    rw [h1]
    norm_num [p, fval]
  exact ⟨Ω₂, ⊤, P₂, X₂, Y₂, hCI₂, hX₂_nonconst, hY₂_nonconst,
    by rw [htail₂]; norm_num, by rw [htail₂]; norm_num⟩

/-- Joint non-vacuity check at the interior threshold `δ = 3 / 4 ∈ (1 / 2, 1]`: in every universe
`u`, there exists both an extremal coherent independent pair attaining
`P₁.real {ω | δ ≤ |X₁ ω - Y₁ ω|} = 3 / 8 = 2 * δ * (1 - δ)` and a strictly interior, almost-surely
non-constant coherent independent pair satisfying
`0 < P₂.real {ω | δ ≤ |X₂ ω - Y₂ ω|} < 2 * δ * (1 - δ)`. -/
theorem exists_extremal_and_interior_isCoherentIndepPair_three_quarters.{u} :
    let δ : ℝ := 3 / 4
    δ ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧
      (∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (X₁ Y₁ : Ω₁ → ℝ),
        IsCoherentIndepPair P₁ X₁ Y₁ ∧
        P₁.real {ω | δ ≤ |X₁ ω - Y₁ ω|} = 2 * δ * (1 - δ)) ∧
      (∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (X₂ Y₂ : Ω₂ → ℝ),
        IsCoherentIndepPair P₂ X₂ Y₂ ∧
        (∀ c : ℝ, ¬ (X₂ =ᵐ[P₂] fun _ ↦ c)) ∧
        (∀ c : ℝ, ¬ (Y₂ =ᵐ[P₂] fun _ ↦ c)) ∧
        0 < P₂.real {ω | δ ≤ |X₂ ω - Y₂ ω|} ∧
        P₂.real {ω | δ ≤ |X₂ ω - Y₂ ω|} < 2 * δ * (1 - δ)) := by
  dsimp only
  have hδ : (3 / 4 : ℝ) ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Ω₁, mΩ₁, P₁, _, _, _, _, _, _, X₁, Y₁, _, _, hFCI₁, _, _, htail₁, _⟩ :=
    exists_isFiniteCoherentIndepPair_measureReal_eq.{u} (δ := 3 / 4) ⟨by norm_num, by norm_num⟩
  exact ⟨hδ, ⟨Ω₁, mΩ₁, P₁, X₁, Y₁,
      (@IsFiniteCoherentIndepPair.isCoherentIndepPair Ω₁ mΩ₁ P₁ 2 X₁ Y₁ hFCI₁), htail₁⟩,
    exists_interior_isCoherentIndepPair_three_quarters.{u}⟩

end Papers.arxiv_2204_07219

end
