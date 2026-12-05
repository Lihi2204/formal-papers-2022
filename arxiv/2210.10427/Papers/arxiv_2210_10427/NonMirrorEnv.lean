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

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2210_10427.MirrorSymmetry
public import Papers.arxiv_2210_10427.PoissonRefreshEnv

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Dynamic Reversible Non-Mirror-Symmetric Environments (`antisymmetry.tex`, L86)

This module constructs genuine dynamic, space-time stationary, time-reversible Boolean spin
environments on `ℤ` that fail spatial mirror invariance (`x ↦ -x`), as discussed in Section `1`
(L86) of `arxiv-2210.10427`:

1. `asymRule ζ x = ζ x && (!(ζ (x + 1)) || ζ (x + 2))`, a local asymmetric kinetically
   constrained rule for which `(true, true, false, false)` on `{0, 1, 2, 3}` is impossible while
   its spatial reflection `(false, false, true, true)` occurs with positive probability under
   `bernoulliHomMeasure ℤ (1/2)`.
2. `exists_dynamic_non_mirror_symmetric_env`: dynamic discrete-time stationary reversible
   non-mirror-symmetric witness.
3. `exists_dynamic_cont_non_mirror_symmetric_env`: dynamic right-continuous continuous-time
   stationary reversible non-mirror-symmetric witness built via `poissonRefreshEnv`.

## Main declarations

- `Papers.«arxiv-2210.10427».asymRule`: local asymmetric spatial spin rule on `ℤ → Bool`.
- `Papers.«arxiv-2210.10427».asymRule_pattern_impossible`,
  `Papers.«arxiv-2210.10427».asymRule_not_mirror_invariant`: mirror asymmetry of `asymRule`.
- `Papers.«arxiv-2210.10427».exists_dynamic_non_mirror_symmetric_env`,
  `Papers.«arxiv-2210.10427».exists_dynamic_cont_non_mirror_symmetric_env`: dynamic
  non-mirror-symmetric stationary reversible witnesses in discrete and continuous time.

## Source correspondence

- `antisymmetry.tex`, Section 1 (L86): existence of
  translation-invariant, reversible, non-mirror-symmetric environments.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Local asymmetric spin rule and mirror asymmetry -/

section AsymmetricRule

/-- Local asymmetric spin rule on `ℤ → Bool`, depending on `(x, x + 1, x + 2)`:
`asymRule ζ x = ζ x && (!(ζ (x + 1)) || ζ (x + 2))`. -/
def asymRule (ζ : ℤ → Bool) (x : ℤ) : Bool :=
  ζ x && (!(ζ (x + 1)) || ζ (x + 2))

/-- Definitional expansion of `asymRule`. -/
theorem asymRule_def (ζ : ℤ → Bool) :
    asymRule ζ = fun x ↦ ζ x && (!(ζ (x + 1)) || ζ (x + 2)) := rfl

/-- Evaluation of `asymRule` at `x : ℤ`. -/
@[simp, grind =]
theorem asymRule_apply (ζ : ℤ → Bool) (x : ℤ) :
    asymRule ζ x = (ζ x && (!(ζ (x + 1)) || ζ (x + 2))) := rfl

/-- `asymRule` is measurable on `ℤ → Bool`. -/
@[fun_prop]
theorem measurable_asymRule : Measurable asymRule := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  have hf : Measurable (fun p : (Bool × Bool) × Bool ↦ p.1.1 && (!p.1.2 || p.2)) :=
    measurable_of_countable _
  have hg : Measurable (fun ζ : ℤ → Bool ↦ ((ζ x, ζ (x + 1)), ζ (x + 2))) :=
    ((measurable_pi_apply x).prodMk (measurable_pi_apply (x + 1))).prodMk
      (measurable_pi_apply (x + 2))
  exact hf.comp hg

/-- `asymRule` commutes with spatial translations `shiftConfig y`. -/
theorem asymRule_shiftConfig (y : ℤ) (ζ : ℤ → Bool) :
    shiftConfig y (asymRule ζ) = asymRule (shiftConfig y ζ) := by
  ext x
  simp only [shiftConfig_apply, asymRule_apply, add_right_comm]

/-- No configuration `ζ : ℤ → Bool` realizes `(1, 1, 0, 0)` on `{0, 1, 2, 3}` under
`asymRule`. -/
theorem asymRule_pattern_impossible (ζ : ℤ → Bool) :
    ¬ (asymRule ζ 0 = true ∧ asymRule ζ 1 = true ∧
        asymRule ζ 2 = false ∧ asymRule ζ 3 = false) := by
  rintro ⟨h0, h1, h2, h3⟩
  simp only [asymRule_apply, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at h0 h1 h2 h3
  cases h0' : ζ 0 <;> cases h1' : ζ 1 <;> cases h2' : ζ 2 <;>
    cases h3' : ζ 3 <;> cases h4' : ζ 4 <;> simp_all

private lemma bernoulliHalf_cylinder_pos (I : Finset ℤ) (target : ℤ → Bool) :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    0 < bernoulliHomMeasure ℤ p (⋂ i ∈ I, (fun ζ : ℤ → Bool ↦ ζ i) ⁻¹' {target i}) := by
  intro p
  rw [bernoulliHomMeasure_def]
  have hind := iIndepFun_eval_bernoulliProdMeasure (fun _ : ℤ ↦ p)
  have hprod := hind.measure_inter_preimage_eq_mul I
    (sets := fun i ↦ {target i}) (fun _ _ ↦ measurableSet_singleton _)
  rw [hprod, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt ?_
  cases ht : target i
  · rw [show (fun ζ : ℤ → Bool ↦ ζ i) ⁻¹' {false} = {ζ | ζ i = false} from rfl,
      bernoulliProdMeasure_eval_false]
    rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num [p, unitInterval.coe_symm_eq]
  · rw [show (fun ζ : ℤ → Bool ↦ ζ i) ⁻¹' {true} = {ζ | ζ i = true} from rfl,
      bernoulliProdMeasure_eval_true]
    rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num [p]

private lemma asymRule_shiftInvariant :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := (bernoulliHomMeasure ℤ p).map asymRule
    ∀ x : ℤ, μ.map (shiftConfig x) = μ := by
  intro p μ x
  rw [show μ = (bernoulliHomMeasure ℤ p).map asymRule from rfl,
    Measure.map_map (measurable_shiftConfig x) measurable_asymRule]
  have hcomm : shiftConfig x ∘ asymRule = asymRule ∘ shiftConfig x := by
    ext ζ z
    exact congrFun (asymRule_shiftConfig x ζ) z
  rw [hcomm, ← Measure.map_map measurable_asymRule (measurable_shiftConfig x),
    map_shiftConfig_bernoulliHomMeasure x p]

private lemma asymRule_eval0_true_pos :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := (bernoulliHomMeasure ℤ p).map asymRule
    0 < μ {ζ | ζ 0 = true} := by
  intro p μ
  have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  rw [show μ = (bernoulliHomMeasure ℤ p).map asymRule from rfl,
    Measure.map_apply measurable_asymRule hset]
  let I : Finset ℤ := {0, 1, 2}
  let target : ℤ → Bool := fun i ↦ if i = 0 then true else false
  let C : Set (ℤ → Bool) := ⋂ i ∈ I, (fun ζ : ℤ → Bool ↦ ζ i) ⁻¹' {target i}
  have hC_sub : C ⊆ asymRule ⁻¹' {ζ | ζ 0 = true} := by
    intro ζ hζ
    have hval (i : ℤ) (hi : i ∈ I) : ζ i = target i := Set.mem_iInter₂.mp hζ i hi
    simp [asymRule_apply, hval 0 (by decide), hval 1 (by decide), target]
  exact lt_of_lt_of_le (bernoulliHalf_cylinder_pos I target) (measure_mono hC_sub)

private lemma asymRule_eval0_false_pos :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := (bernoulliHomMeasure ℤ p).map asymRule
    0 < μ {ζ | ζ 0 = false} := by
  intro p μ
  have hpre : {ζ : ℤ → Bool | ζ 0 = false} = (fun ζ : ℤ → Bool ↦ ζ 0) ⁻¹' {false} := rfl
  have hset : MeasurableSet ((fun ζ : ℤ → Bool ↦ ζ 0) ⁻¹' {false}) :=
    (measurableSet_singleton false).preimage (measurable_pi_apply 0)
  rw [show μ = (bernoulliHomMeasure ℤ p).map asymRule from rfl, hpre,
    Measure.map_apply measurable_asymRule hset]
  have hsub1 :
      {ζ : ℤ → Bool | ζ 0 = false} ⊆ asymRule ⁻¹' ((fun ζ : ℤ → Bool ↦ ζ 0) ⁻¹' {false}) := by
    intro ζ hζ
    have h0 : ζ 0 = false := hζ
    simp [asymRule_apply, h0]
  have hpos1 : 0 < bernoulliHomMeasure ℤ p {ζ | ζ 0 = false} := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eval_false]
    rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num [p, unitInterval.coe_symm_eq]
  exact lt_of_lt_of_le hpos1 (measure_mono hsub1)

/-- Pushing forward `bernoulliHomMeasure ℤ (1 / 2)` by `asymRule` breaks mirror invariance
`x ↦ -x`. -/
theorem asymRule_not_mirror_invariant :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := (bernoulliHomMeasure ℤ p).map asymRule
    μ.map mirrorConfig ≠ μ := by
  intro p μ hEq
  let ν := bernoulliHomMeasure ℤ p
  let A : Set (ℤ → Bool) :=
    {ξ | ξ 0 = true ∧ ξ 1 = true ∧ ξ 2 = false ∧ ξ 3 = false}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.inter ((measurableSet_singleton true).preimage (measurable_pi_apply 0))
      (MeasurableSet.inter ((measurableSet_singleton true).preimage (measurable_pi_apply 1))
        (MeasurableSet.inter ((measurableSet_singleton false).preimage (measurable_pi_apply 2))
          ((measurableSet_singleton false).preimage (measurable_pi_apply 3))))
  have h_zero : μ A = 0 := by
    rw [show μ = ν.map asymRule from rfl, Measure.map_apply measurable_asymRule hA_meas]
    have hemp : asymRule ⁻¹' A = ∅ := by
      ext ζ
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, A, Set.mem_ofPred_eq]
      exact asymRule_pattern_impossible ζ
    rw [hemp, measure_empty]
  have h_pos : 0 < (μ.map mirrorConfig) A := by
    rw [Measure.map_apply measurable_mirrorConfig hA_meas, show μ = ν.map asymRule from rfl,
      Measure.map_apply measurable_asymRule (measurable_mirrorConfig hA_meas)]
    let I : Finset ℤ := Finset.Icc (-3 : ℤ) 2
    let target : ℤ → Bool := fun i ↦ if i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 then true else false
    let C : Set (ℤ → Bool) := ⋂ i ∈ I, (fun ζ : ℤ → Bool ↦ ζ i) ⁻¹' {target i}
    have hsub : C ⊆ asymRule ⁻¹' (mirrorConfig ⁻¹' A) := by
      intro ζ hζ
      have hval (i : ℤ) (hi : i ∈ I) : ζ i = target i := Set.mem_iInter₂.mp hζ i hi
      have hm3 : ζ (-3) = false := by simpa [target] using hval (-3) (by decide)
      have hm2 : ζ (-2) = false := by simpa [target] using hval (-2) (by decide)
      have hm1 : ζ (-1) = true := by simpa [target] using hval (-1) (by decide)
      have h0 : ζ 0 = true := by simpa [target] using hval 0 (by decide)
      have h1 : ζ 1 = true := by simpa [target] using hval 1 (by decide)
      have h2 : ζ 2 = true := by simpa [target] using hval 2 (by decide)
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, mirrorConfig_apply, asymRule_apply,
        neg_zero]
      norm_num only
      rw [h0, h1, h2, hm1, hm2, hm3]
      decide
    exact lt_of_lt_of_le (bernoulliHalf_cylinder_pos I target) (measure_mono hsub)
  rw [hEq, h_zero] at h_pos
  exact lt_irrefl 0 h_pos

end AsymmetricRule

/-! ### Dynamic discrete and continuous non-mirror-symmetric witnesses -/

section NonMirrorWitnesses

/-- **Dynamic discrete-time non-mirror-symmetric witness**: there exists a dynamic (non-constant
in time) space-time stationary and time-reversible discrete-time Boolean spin environment whose
distribution is not invariant under spatial mirror reflection `x ↦ -x`. -/
theorem exists_dynamic_non_mirror_symmetric_env :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : ℕ → Ω → ℤ → Bool),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (η n)) ∧
      IsStationaryDiscreteEnv P η ∧ IsReversibleDiscreteEnv P η ∧
      ¬ IdentDistrib (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω n ↦ η n ω) P P ∧
      P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℤ → Bool) := (bernoulliHomMeasure ℤ p).map asymRule
  let Ω := ℕ → (ℤ → Bool)
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  let η : ℕ → Ω → ℤ → Bool := fun n ω ↦ ω n
  have hη_meas : ∀ n, Measurable (η n) := fun n ↦ measurable_pi_apply n
  have hη_stat : IsStationaryDiscreteEnv P η := by
    intro t x
    have hmL : Measurable fun ω : Ω ↦ discreteEnvShift t x (fun s ↦ η s ω) :=
      (measurable_discreteEnvShift t x).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω ↦ fun s ↦ η s ω := measurable_pi_iff.mpr hη_meas
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) =
        (fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s)) ∘ (fun ω s ↦ ω (t + s)) := rfl
    have h1 : Measurable fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s) :=
      measurable_pi_iff.mpr fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply s)
    have h2 : Measurable fun (ω : Ω) s ↦ ω (t + s) :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t + s)
    rw [show (fun ω : Ω ↦ fun s ↦ η s ω) = id from rfl, Measure.map_id, hcomp,
      ← Measure.map_map h1 h2, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
    have hi := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).comp
      (fun _ ↦ shiftConfig x) (fun _ ↦ measurable_shiftConfig x)
    have hm_shift := hi.map_fun_eq_infinitePi_map
      (fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply s))
    dsimp only [P]
    rw [show (fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s)) =
          fun ζ s ↦ (shiftConfig x ∘ fun w : ℕ → ℤ → Bool ↦ w s) ζ from rfl, hm_shift]
    congr 1
    funext s
    rw [← Measure.map_map (measurable_shiftConfig x) (measurable_pi_apply s),
      Measure.infinitePi_map_eval, asymRule_shiftInvariant x]
  have hη_rev : IsReversibleDiscreteEnv P η := by
    intro N _
    have hmL : Measurable fun ω : Ω ↦ discreteEnvRev N (fun s ↦ η s ω) :=
      (measurable_discreteEnvRev N).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω ↦ discreteEnvRestrict N (fun s ↦ η s ω) :=
      (measurable_discreteEnvRestrict N).comp (measurable_pi_iff.mpr hη_meas)
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    let eL : Set.Icc (0 : ℕ) N → ℕ := fun t ↦ N - t.1
    let eR : Set.Icc (0 : ℕ) N → ℕ := fun t ↦ t.1
    have heL : Function.Injective eL := fun a b h ↦ by
      have ha : a.1 ≤ N := a.2.2
      have hb : b.1 ≤ N := b.2.2
      dsimp only [eL] at h
      exact Subtype.ext (by omega)
    have heR : Function.Injective eR := fun a b h ↦ Subtype.ext h
    change P.map (fun ω t ↦ ω (eL t)) = P.map (fun ω t ↦ ω (eR t))
    rw [Measure.map_infinitePi_infinitePi_of_inj heL,
      Measure.map_infinitePi_infinitePi_of_inj heR]
  have hnot_mir : ¬ IdentDistrib (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω n ↦ η n ω) P P := by
    intro hid
    have h0 := hid.comp (measurable_pi_apply (0 : ℕ))
    have hmap : μ.map mirrorConfig = μ := by
      have hEq := h0.map_eq
      change P.map (mirrorConfig ∘ fun ω : Ω ↦ ω 0) = P.map (fun ω : Ω ↦ ω 0) at hEq
      rw [← Measure.map_map measurable_mirrorConfig (measurable_pi_apply 0),
        Measure.infinitePi_map_eval] at hEq
      exact hEq
    exact asymRule_not_mirror_invariant hmap
  have hdyn : P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
    have hind : IndepFun (fun ω : Ω ↦ η 0 ω 0) (fun ω : Ω ↦ η 1 ω 0) P :=
      (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun (by decide : (0 : ℕ) ≠ 1) |>.comp
        (measurable_pi_apply 0) (measurable_pi_apply 0)
    let E0 : Set Ω := (fun ω : Ω ↦ η 0 ω 0) ⁻¹' {true}
    let E1 : Set Ω := (fun ω : Ω ↦ η 1 ω 0) ⁻¹' {false}
    have hsub : E0 ∩ E1 ⊆ {ω | η 0 ω 0 ≠ η 1 ω 0} := by
      rintro ω ⟨h0, h1⟩ heq
      dsimp only [E0, E1] at h0 h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      rw [h0, h1] at heq
      exact Bool.false_ne_true heq.symm
    have hinter := hind.measure_inter_preimage_eq_mul {true} {false}
      (measurableSet_singleton true) (measurableSet_singleton false)
    have hE0_pos : 0 < P E0 := by
      have hm0 : Measurable fun ω : Ω ↦ ω 0 := measurable_pi_apply 0
      have hset0 : MeasurableSet {ζ : ℤ → Bool | ζ 0 = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply 0)
      have heq0 : E0 = (fun ω : Ω ↦ ω 0) ⁻¹' {ζ : ℤ → Bool | ζ 0 = true} := rfl
      rw [heq0, ← Measure.map_apply hm0 hset0, Measure.infinitePi_map_eval]
      exact asymRule_eval0_true_pos
    have hE1_pos : 0 < P E1 := by
      have hm1 : Measurable fun ω : Ω ↦ ω 1 := measurable_pi_apply 1
      have hset1 : MeasurableSet {ζ : ℤ → Bool | ζ 0 = false} :=
        (measurableSet_singleton false).preimage (measurable_pi_apply 0)
      have heq1 : E1 = (fun ω : Ω ↦ ω 1) ⁻¹' {ζ : ℤ → Bool | ζ 0 = false} := rfl
      rw [heq1, ← Measure.map_apply hm1 hset1, Measure.infinitePi_map_eval]
      exact asymRule_eval0_false_pos
    have hpos_int : 0 < P (E0 ∩ E1) := by
      change 0 < P ((fun ω : Ω ↦ η 0 ω 0) ⁻¹' {true} ∩ (fun ω : Ω ↦ η 1 ω 0) ⁻¹' {false})
      rw [hinter]
      exact ENNReal.mul_pos hE0_pos.ne' hE1_pos.ne'
    exact (lt_of_lt_of_le hpos_int (measure_mono hsub)).ne'
  exact ⟨Ω, inferInstance, P, η, inferInstance, hη_meas, hη_stat, hη_rev, hnot_mir, hdyn⟩

/-- **Dynamic continuous-time non-mirror-symmetric witness**: there exists a dynamic (non-constant
in time), everywhere right-continuous, space-time stationary and time-reversible continuous-time
Boolean spin environment whose distribution is not invariant under spatial mirror reflection
`x ↦ -x`. -/
theorem exists_dynamic_cont_non_mirror_symmetric_env :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : ℝ≥0 → Ω → ℤ → Bool),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (η t)) ∧
      (∀ ω, IsRightContinuous (fun t ↦ η t ω)) ∧
      IsStationaryContEnv P η ∧ IsReversibleContEnv P η ∧
      ¬ IdentDistrib (fun ω t ↦ mirrorContEnv η t ω) (fun ω t ↦ η t ω) P P ∧
      P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℤ → Bool) := (bernoulliHomMeasure ℤ p).map asymRule
  let P := poissonRefreshMeasure μ
  let Q₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hQ₁ : IsProbabilityMeasure Q₁ := inferInstance
  have hM := isPoissonRandomMeasure_poissonRefreshEnv μ
  have hbridge01 : ∀ᵐ ω ∂P,
      renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 ∧
      renewalCountNat (fun k w ↦ w.1 k) 1 ω =
        ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) ω) (Set.Ioc 0 1)).toNNReal⌋₊ := by
    have hind : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) Q₁ := iIndepFun_eval_infinitePi _
    have hlaw : ∀ k, HasLaw (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) (expMeasure (1 : ℝ≥0)) Q₁ := fun k ↦ by
      refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
      have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) = NNReal.toReal ∘ fun w : ℕ → ℝ≥0 ↦ w k := rfl
      rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
        Measure.infinitePi_map_eval, nnrealExpMeasure_def,
        Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      simp only [NNReal.coe_one]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
      exact Real.coe_toNNReal x hx.le
    have hioc := ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure hind hlaw
    have hiocP : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        renewalArrivalMeasure (fun k (w' : ℕ → ℝ≥0) ↦ w' k) ω.1 (Set.Ioc 0 s) =
          (renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) s ω.1 : ℝ≥0∞) :=
      measurePreserving_fst.quasiMeasurePreserving.ae hioc
    filter_upwards [hiocP] with ω hω
    have hcnt0 := renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 ω
    have hcnt1 := renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 ω
    have h0 := hω 0
    have h1 := hω 1
    simp only [Set.Ioc_self, measure_empty] at h0
    have hN0 : renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 := by
      rw [hcnt0]
      exact Nat.cast_eq_zero.mp h0.symm
    have hN1 :
        ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) ω) (Set.Ioc 0 1)).toNNReal⌋₊ =
          renewalCountNat (fun k w ↦ w.1 k) 1 ω := by
      rw [renewalArrivalMeasure_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst ω, h1, hcnt1]
      simp
    exact ⟨hN0, hN1.symm⟩
  refine ⟨(ℕ → ℝ≥0) × (ℕ → ℤ → Bool), inferInstance, P, poissonRefreshEnv, inferInstance,
    measurable_poissonRefreshEnv, isRightContinuous_poissonRefreshEnv,
    isStationaryContEnv_poissonRefreshEnv μ asymRule_shiftInvariant,
    isReversibleContEnv_poissonRefreshEnv μ, ?_, ?_⟩
  · intro hid
    have h0 := hid.comp (measurable_pi_apply (0 : ℝ≥0))
    have hL : (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ mirrorContEnv poissonRefreshEnv 0 ω) =ᵐ[P]
        mirrorConfig ∘ fun ω ↦ ω.2 0 := by
      filter_upwards [hbridge01] with ω ⟨hN0, _⟩
      ext z
      simp [mirrorContEnv_apply, poissonRefreshEnv_def, hN0]
    have hR : (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ poissonRefreshEnv 0 ω) =ᵐ[P]
        fun ω ↦ ω.2 0 := by
      filter_upwards [hbridge01] with ω ⟨hN0, _⟩
      ext z
      simp [poissonRefreshEnv_def, hN0]
    have hEq := h0.map_eq
    change P.map (fun ω ↦ mirrorContEnv poissonRefreshEnv 0 ω) =
      P.map (fun ω ↦ poissonRefreshEnv 0 ω) at hEq
    rw [Measure.map_congr hL, Measure.map_congr hR,
      ← Measure.map_map measurable_mirrorConfig ((measurable_pi_apply (0 : ℕ)).comp measurable_snd)]
      at hEq
    have hmap_ω0 : P.map (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ ω.2 0) = μ := by
      have hcomp : (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ ω.2 0) =
          (fun ζ : ℕ → ℤ → Bool ↦ ζ 0) ∘ Prod.snd := rfl
      dsimp only [P]
      rw [poissonRefreshMeasure_def, hcomp,
        ← Measure.map_map (measurable_pi_apply 0) measurable_snd,
        measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
    rw [hmap_ω0] at hEq
    exact asymRule_not_mirror_invariant hEq
  · have hcnt1_pos :
        0 < P {ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) |
          renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 ∧
          renewalCountNat (fun k w ↦ w.1 k) 1 ω = 1} := by
      have hhas := hM.hasLaw_natFloor (A := Set.Ioc 0 1) measurableSet_Ioc (by simp)
      have hae_eq : {ω | renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 ∧
            renewalCountNat (fun k w ↦ w.1 k) 1 ω = 1} =ᵐ[P]
          {ω | ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) ω) (Set.Ioc 0 1)).toNNReal⌋₊ = 1} := by
        filter_upwards [hbridge01] with ω ⟨hN0, hN1⟩
        rw [hN0, hN1]
        simp
      rw [measure_congr hae_eq]
      change 0 < poissonRefreshMeasure μ
        {ω | ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) ω) (Set.Ioc 0 1)).toNNReal⌋₊ = 1}
      rw [hhas.measure_eq (p := fun k : ℕ ↦ k = 1) (measurableSet_singleton 1)]
      have hvol : (nnvolume (Set.Ioc (0 : ℝ≥0) 1)).toNNReal = 1 := by simp
      rw [hvol, show {k : ℕ | k = 1} = {1} from rfl]
      exact pos_iff_ne_zero.mpr
        ((poissonMeasure_singleton_ne_zero_iff 1 1).mpr (Or.inl one_ne_zero))
    let E : Set ((ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) :=
      {ω | renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 ∧
        renewalCountNat (fun k w ↦ w.1 k) 1 ω = 1} ∩
        {ω | ω.2 0 0 = true ∧ ω.2 1 0 = false}
    have hE_sub : E ⊆ {ω | poissonRefreshEnv 0 ω 0 ≠ poissonRefreshEnv 1 ω 0} := by
      rintro ω ⟨⟨hN0, hN1⟩, h0, h1⟩ heq
      simp only [poissonRefreshEnv_def] at heq
      rw [hN0, hN1, h0, h1] at heq
      exact Bool.false_ne_true heq.symm
    have hE_prod : E =
        {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
          renewalCountNat (fun k w' ↦ w' k) 1 w = 1} ×ˢ
        {ζ : ℕ → ℤ → Bool | ζ 0 0 = true ∧ ζ 1 0 = false} := by
      ext ⟨w, ζ⟩
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
      rw [renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 (w, ζ),
        renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 (w, ζ)]
    have hP_prod : P E =
        Q₁ {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
          renewalCountNat (fun k w' ↦ w' k) 1 w = 1} *
        (Measure.infinitePi fun _ : ℕ ↦ μ)
          {ζ : ℕ → ℤ → Bool | ζ 0 0 = true ∧ ζ 1 0 = false} := by
      dsimp only [P, Q₁]
      rw [poissonRefreshMeasure_def, hE_prod, Measure.prod_prod]
    have hcnt_pos' : 0 < Q₁ {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
        renewalCountNat (fun k w' ↦ w' k) 1 w = 1} := by
      have hp := Measure.prod_prod (μ := Q₁) (ν := Measure.infinitePi fun _ : ℕ ↦ μ)
        {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
          renewalCountNat (fun k w' ↦ w' k) 1 w = 1} Set.univ
      rw [measure_univ, mul_one] at hp
      have heq : {ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) |
          renewalCountNat (fun k w ↦ w.1 k) 0 ω = 0 ∧
          renewalCountNat (fun k w ↦ w.1 k) 1 ω = 1} =
          {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
            renewalCountNat (fun k w' ↦ w' k) 1 w = 1} ×ˢ Set.univ := by
        ext ⟨w, ζ⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
        rw [renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 (w, ζ),
          renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 (w, ζ)]
      change 0 < (Q₁.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) _ at hcnt1_pos
      rw [← hp, ← heq]
      exact hcnt1_pos
    have hζ_pos' : 0 < (Measure.infinitePi fun _ : ℕ ↦ μ)
        {ζ : ℕ → ℤ → Bool | ζ 0 0 = true ∧ ζ 1 0 = false} := by
      have hind := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun (by decide : (0 : ℕ) ≠ 1)
        |>.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
      change 0 < (Measure.infinitePi fun _ : ℕ ↦ μ)
          (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true} ∩
           ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false})
      rw [hind.measure_inter_preimage_eq_mul {true} {false} (measurableSet_singleton true)
        (measurableSet_singleton false)]
      have hm0 : (Measure.infinitePi fun _ : ℕ ↦ μ)
          (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true}) =
          μ {ζ | ζ 0 = true} := by
        have hpre : ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true} =
            (fun ζ : ℕ → ℤ → Bool ↦ ζ 0) ⁻¹' {ζ : ℤ → Bool | ζ 0 = true} := rfl
        have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = true} :=
          (measurableSet_singleton true).preimage (measurable_pi_apply 0)
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hset, Measure.infinitePi_map_eval]
      have hm1 : (Measure.infinitePi fun _ : ℕ ↦ μ)
          (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false}) =
          μ {ζ | ζ 0 = false} := by
        have hpre : ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false} =
            (fun ζ : ℕ → ℤ → Bool ↦ ζ 1) ⁻¹' {ζ : ℤ → Bool | ζ 0 = false} := rfl
        have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = false} :=
          (measurableSet_singleton false).preimage (measurable_pi_apply 0)
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hset, Measure.infinitePi_map_eval]
      rw [hm0, hm1]
      exact ENNReal.mul_pos asymRule_eval0_true_pos.ne' asymRule_eval0_false_pos.ne'
    have hE_pos : 0 < P E := by
      rw [hP_prod]
      exact ENNReal.mul_pos hcnt_pos'.ne' hζ_pos'.ne'
    exact (lt_of_lt_of_le hE_pos (measure_mono hE_sub)).ne'

end NonMirrorWitnesses

end Papers.arxiv_2210_10427
