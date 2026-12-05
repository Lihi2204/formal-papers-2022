module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10427.ContinuousWalkDefs

import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Papers.arxiv_2210_10427.ContinuousWitnessSpeed
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Path-Regularity Counterexample for Sampled Environments

This module proves that the path-regularity (right-continuity) hypothesis on the continuous-time
environment `(η_t)_{t ≥ 0}` in `measurable_sigmaEnv` is strictly necessary: there exists a
stationary, reversible, pointwise-measurable product-in-time environment `η` together with an
independent unit-rate Poisson clock `M` for which the sampled configuration `\sigma_0 = \eta_{T_0}`
fails to be measurable.

## Main declarations

- `Papers.«arxiv-2210.10427».counterexample_non_rightContinuous_sigmaEnv`: non-measurability of
  `\sigma_0 = \eta_{T_0}` for a stationary, reversible product-in-time environment lacking
  right-continuity.

## Source correspondence

- `antisymmetry.tex`:
  - Section 2.1 and Section 4 (L128–L137, L243): path-regularity requirement for
    `\sigma_n = \eta_{T_n}` (`counterexample_non_rightContinuous_sigmaEnv`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

section NonRightContinuousCounterexample

/-- **Path-regularity counterexample for sampled environments**: there exists a continuous-time
environment `η` that is pointwise measurable, space-time stationary, and time-reversible, together
with an independent unit-rate Poisson process `M`, for which the sampled configuration
`\sigma_0 = \eta_{T_0}` fails to be measurable without path regularity (right-continuity). -/
theorem counterexample_non_rightContinuous_sigmaEnv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η : ℝ≥0 → Ω → ℤ → Bool) (M : Ω → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (η t)) ∧
      IsStationaryContEnv P η ∧ IsReversibleContEnv P η ∧
      IsPoissonRandomMeasure P M nnvolume ∧
      IndepFun M (fun ω t ↦ η t ω) P ∧
      ¬ Measurable (sigmaEnv η M 0) := by
  let Ω₁ := ℕ → ℝ≥0
  let Ω₂ := ℝ≥0 → Bool
  let Q₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let p12 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Q₂ : Measure Ω₂ := bernoulliHomMeasure ℝ≥0 p12
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure Q₁ := inferInstance
  have : IsProbabilityMeasure Q₂ := inferInstance
  let P : Measure (Ω₁ × Ω₂) := Q₁.prod Q₂
  let η : ℝ≥0 → (Ω₁ × Ω₂) → ℤ → Bool := fun t ω _ ↦ ω.2 t
  let M : (Ω₁ × Ω₂) → Measure ℝ≥0 := fun ω ↦ renewalArrivalMeasure (fun k w ↦ w k) ω.1
  have hη_meas : ∀ t, Measurable (η t) := fun t ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply t).comp measurable_snd
  have hη_stat : IsStationaryContEnv P η := by
    intro t x
    have hmL : Measurable fun ω : Ω₁ × Ω₂ ↦ contEnvShift t x (fun s ↦ η s ω) :=
      (measurable_contEnvShift t x).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω₁ × Ω₂ ↦ fun s ↦ η s ω := measurable_pi_iff.mpr hη_meas
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    let cLift : Ω₂ → ℝ≥0 → ℤ → Bool := fun f s _ ↦ f s
    have hcLift : Measurable cLift :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply s
    let shiftT : Ω₂ → Ω₂ := fun f s ↦ f (t + s)
    have hshift : Measurable shiftT := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t + s)
    have hcompL : (fun ω : Ω₁ × Ω₂ ↦ contEnvShift t x (fun s ↦ η s ω)) =
        (cLift ∘ shiftT) ∘ Prod.snd := rfl
    have hcompR : (fun ω : Ω₁ × Ω₂ ↦ fun s ↦ η s ω) = cLift ∘ Prod.snd := rfl
    rw [hcompL, hcompR, ← Measure.map_map (hcLift.comp hshift) measurable_snd,
      ← Measure.map_map hcLift measurable_snd, measurePreserving_snd.map_eq,
      ← Measure.map_map hcLift hshift]
    dsimp only [Q₂, shiftT]
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
  have hη_rev : IsReversibleContEnv P η := by
    intro T _
    have hmL : Measurable fun ω : Ω₁ × Ω₂ ↦ contEnvRev T (fun s ↦ η s ω) :=
      (measurable_contEnvRev T).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω₁ × Ω₂ ↦ contEnvRestrict T (fun s ↦ η s ω) :=
      (measurable_contEnvRestrict T).comp (measurable_pi_iff.mpr hη_meas)
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    let cRestr : (Set.Icc (0 : ℝ≥0) T → Bool) → (Set.Icc (0 : ℝ≥0) T → ℤ → Bool) :=
      fun g s _ ↦ g s
    have hcRestr : Measurable cRestr :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply s
    let eL : Set.Icc (0 : ℝ≥0) T → ℝ≥0 := fun s ↦ T - s.1
    let eR : Set.Icc (0 : ℝ≥0) T → ℝ≥0 := fun s ↦ s.1
    have heL : Function.Injective eL := fun a b h ↦ by
      have ha : a.1 ≤ T := a.2.2
      have hb : b.1 ≤ T := b.2.2
      dsimp only [eL] at h
      have h1 := congrArg (T - ·) h
      rw [tsub_tsub_cancel_of_le ha, tsub_tsub_cancel_of_le hb] at h1
      exact Subtype.ext h1
    have heR : Function.Injective eR := fun _ _ h ↦ Subtype.ext h
    let restrL : Ω₂ → Set.Icc (0 : ℝ≥0) T → Bool := fun f s ↦ f (eL s)
    let restrR : Ω₂ → Set.Icc (0 : ℝ≥0) T → Bool := fun f s ↦ f (eR s)
    have hL_meas : Measurable restrL := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (eL s)
    have hR_meas : Measurable restrR := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (eR s)
    have hcompL : (fun ω : Ω₁ × Ω₂ ↦ contEnvRev T (fun s ↦ η s ω)) =
        (cRestr ∘ restrL) ∘ Prod.snd := rfl
    have hcompR : (fun ω : Ω₁ × Ω₂ ↦ contEnvRestrict T (fun s ↦ η s ω)) =
        (cRestr ∘ restrR) ∘ Prod.snd := rfl
    rw [hcompL, hcompR, ← Measure.map_map (hcRestr.comp hL_meas) measurable_snd,
      ← Measure.map_map (hcRestr.comp hR_meas) measurable_snd, measurePreserving_snd.map_eq,
      ← Measure.map_map hcRestr hL_meas, ← Measure.map_map hcRestr hR_meas]
    dsimp only [Q₂, restrL, restrR]
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj heL,
      Measure.map_infinitePi_infinitePi_of_inj heR]
  have hM : IsPoissonRandomMeasure P M nnvolume := by
    have hM₀ : Measurable (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) :=
      measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k
    have hM_meas : Measurable M := hM₀.comp measurable_fst
    have hid : IdentDistrib (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) M Q₁ P := by
      refine ⟨hM₀.aemeasurable, hM_meas.aemeasurable, ?_⟩
      have hcomp : M = (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hM₀ measurable_fst, measurePreserving_fst.map_eq]
    exact isPoissonRandomMeasure_nnrealExp_pi.of_identDistrib hM_meas hid
  have hMη_indep : IndepFun M (fun ω t ↦ η t ω) P :=
    indepFun_prod (measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  refine ⟨Ω₁ × Ω₂, inferInstance, P, η, M, inferInstance, hη_meas, hη_stat, hη_rev, hM,
    hMη_indep, fun hm ↦ ?_⟩
  let DependsOnCountable : Set (Ω₁ × Ω₂) → Prop := fun E ↦
    ∃ C : Set ℝ≥0, C.Countable ∧ ∀ (w : Ω₁) (f g : Ω₂), (∀ t ∈ C, f t = g t) →
      ((w, f) ∈ E ↔ (w, g) ∈ E)
  let m₀ : MeasurableSpace (Ω₁ × Ω₂) :=
    { MeasurableSet' := DependsOnCountable
      measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun s ⟨C, hC, hs⟩ ↦
        ⟨C, hC, fun w f g hfg ↦ not_congr (hs w f g hfg)⟩
      measurableSet_iUnion := fun s hs ↦ by
        choose C hC hspec using hs
        refine ⟨⋃ n : ℕ, C n, Set.countable_iUnion hC, fun w f g hfg ↦ ?_⟩
        simp only [Set.mem_iUnion]
        exact exists_congr fun n ↦
          hspec n w f g fun t ht ↦ hfg t (Set.mem_iUnion.mpr ⟨n, ht⟩) }
  have hle : (Prod.instMeasurableSpace : MeasurableSpace (Ω₁ × Ω₂)) ≤ m₀ := by
    refine sup_le ?_ ?_
    · refine MeasurableSpace.comap_le_iff_le_map.mpr fun A _ ↦
        ⟨∅, Set.countable_empty, fun _ _ _ _ ↦ Iff.rfl⟩
    · refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
      change MeasurableSpace.pi ≤ _
      refine iSup_le fun t ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun B _ ↦
        ⟨{t}, Set.countable_singleton t, fun w f g hfg ↦ ?_⟩
      change f t ∈ B ↔ g t ∈ B
      rw [hfg t (Set.mem_singleton t)]
  let E : Set (Ω₁ × Ω₂) := {ω | sigmaEnv η M 0 ω 0 = true}
  have hE_meas : @MeasurableSet (Ω₁ × Ω₂) Prod.instMeasurableSpace E :=
    ((measurable_pi_apply (0 : ℤ)).comp hm) (measurableSet_singleton true)
  have hE_m0 : m₀.MeasurableSet' E := hle E hE_meas
  obtain ⟨C, hC_count, hC_spec⟩ := hE_m0
  let C_real : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' C ∪ {x : ℝ | -x ∈ ((↑) : ℝ≥0 → ℝ) '' C}
  have hC_real : C_real.Countable := by
    refine (hC_count.image _).union ?_
    have himg : {x : ℝ | -x ∈ ((↑) : ℝ≥0 → ℝ) '' C} =
        Neg.neg '' (((↑) : ℝ≥0 → ℝ) '' C) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨z, hz, hy⟩
        exact ⟨(z : ℝ), ⟨z, hz, rfl⟩, by linarith⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, hyx⟩
        exact ⟨z, hz, by linarith⟩
    rw [himg]
    exact (hC_count.image _).image _
  have hex : ∃ r : ℝ, r ∉ C_real := by
    by_contra hnot
    push Not at hnot
    have huniv : C_real = Set.univ := Set.eq_univ_iff_forall.mpr hnot
    exact Cardinal.not_countable_real (huniv ▸ hC_real)
  obtain ⟨r, hr⟩ := hex
  let t₀ : ℝ≥0 := ⟨|r|, abs_nonneg r⟩
  have ht₀_coe : (t₀ : ℝ) = |r| := rfl
  have ht₀ : t₀ ∉ C := fun ht ↦ hr (by
    rcases abs_choice r with h | h
    · exact Or.inl ⟨t₀, ht, by rw [ht₀_coe, h]⟩
    · exact Or.inr ⟨t₀, ht, by rw [ht₀_coe, h]⟩)
  let w : Ω₁ := fun _ ↦ t₀
  let f : Ω₂ := fun _ ↦ true
  let g : Ω₂ := fun t ↦ if t = t₀ then false else true
  have hagree : ∀ t ∈ C, f t = g t := fun t ht ↦ by
    have hne : t ≠ t₀ := fun heq ↦ ht₀ (heq ▸ ht)
    simp [f, g, hne]
  have hocc_t₀ : ∀ u : Ω₂, poissonOccTime M 0 (w, u) = t₀ := fun u ↦ by
    rw [poissonOccTime_def]
    dsimp only [M]
    rw [occurrenceTime_renewalArrivalMeasure]
    simp [arrival_succ, w]
  have hmem_f : (w, f) ∈ E := by
    change sigmaEnv η M 0 (w, f) 0 = true
    rw [sigmaEnv_def, hocc_t₀ f]
  have hnot_g : (w, g) ∉ E := by
    change ¬ (sigmaEnv η M 0 (w, g) 0 = true)
    rw [sigmaEnv_def, hocc_t₀ g]
    have hg0 : η t₀ (w, g) 0 = false := by simp [η, g]
    rw [hg0]
    exact Bool.false_ne_true
  exact hnot_g ((hC_spec w f g hagree).mp hmem_f)

end NonRightContinuousCounterexample

end Papers.arxiv_2210_10427
