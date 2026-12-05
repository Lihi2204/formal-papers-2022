module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.Dependence.MaximalCorr

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration

/-!
# Markov Property, Reversibility, and State-Space Predicates

This module formalizes the two-sided Markov property (`IsMarkovChain`), time-reversal symmetry
(`IsReversible`), countable-state and two-state predicates (`IsCountableState`, `IsTwoState`),
time-symmetry, shift/product stability, and `betaDep_rvSigma_lt_one_of_countable_ae` for
Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (Setting 1.1 Parts 4–5, lines 311–433).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Function

namespace Papers.arxiv_2210_00355

section DefinitionsAndAPI

/-- A $\mathbb{Z}$-indexed process `X : ℤ → Ω → E` is a Markov chain under `P` if every
coordinate is measurable and for every `t : ℤ` and every future event `B ∈ futureSigma X t`,
`P[1_B | pastSigma X t] =ᵐ[P] P[1_B | rvSigma (X t)]`. -/
def IsMarkovChain {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  (∀ k : ℤ, Measurable (X k)) ∧
    ∀ (t : ℤ) (B : Set Ω), MeasurableSet[futureSigma X t] B →
      P[B.indicator (1 : Ω → ℝ) | pastSigma X t] =ᵐ[P]
        P[B.indicator (1 : Ω → ℝ) | rvSigma (X t)]

/-- Definitional unfolding of `IsMarkovChain`. -/
lemma isMarkovChain_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsMarkovChain X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ (t : ℤ) (B : Set Ω), MeasurableSet[futureSigma X t] B →
          P[B.indicator (1 : Ω → ℝ) | pastSigma X t] =ᵐ[P]
            P[B.indicator (1 : Ω → ℝ) | rvSigma (X t)] :=
  Iff.rfl

/-- Characterization of `IsMarkovChain`. -/
lemma isMarkovChain_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsMarkovChain X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ (t : ℤ) (B : Set Ω), MeasurableSet[futureSigma X t] B →
          P[B.indicator (1 : Ω → ℝ) | pastSigma X t] =ᵐ[P]
            P[B.indicator (1 : Ω → ℝ) | rvSigma (X t)] :=
  Iff.rfl

/-- Coordinate measurability extracted from `IsMarkovChain`. -/
lemma IsMarkovChain.measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsMarkovChain X P) :
    ∀ k : ℤ, Measurable (X k) :=
  hX.1

private lemma integrable_mul_of_ae_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} {M₁ M₂ : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ᵐ ω ∂P, |f ω| ≤ M₁) (hbg : ∀ᵐ ω ∂P, |g ω| ≤ M₂) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine Integrable.of_bound (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (M₁ * M₂) ?_
  filter_upwards [hbf, hbg] with ω h1 h2
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

private lemma condExp_eq_condExp_of_indicator {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ m₂)
    (hind : ∀ B : Set Ω, MeasurableSet[m₁] B →
      P[B.indicator (1 : Ω → ℝ) | m₂] =ᵐ[P] P[B.indicator (1 : Ω → ℝ) | m₃])
    {f : Ω → ℝ} (hf_int : Integrable f P) (hf_meas : Measurable[m₁] f) :
    P[f | m₂] =ᵐ[P] P[f | m₃] := by
  have hm₃_le : m₃ ≤ mΩ := hm₃.trans hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂ hf_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hm₃).aestronglyMeasurable).symm
  let Q : (Ω → ℝ) → Prop := fun g ↦ ∫ ω in s, P[g | m₃] ω ∂P = ∫ ω in s, g ω ∂P
  have h_closed : IsClosed {g : lpMeas ℝ ℝ m₁ 1 P | Q g} := by
    let incl : lpMeas ℝ ℝ m₁ 1 P →L[ℝ] (Ω →₁[P] ℝ) := Submodule.subtypeL _
    let T1 : lpMeas ℝ ℝ m₁ 1 P → ℝ :=
      fun g ↦ ∫ ω in s, (condExpL1CLM ℝ hm₃_le P (incl g) : Ω → ℝ) ω ∂P
    let T2 : lpMeas ℝ ℝ m₁ 1 P → ℝ := fun g ↦ ∫ ω in s, (incl g : Ω → ℝ) ω ∂P
    have hset : {g : lpMeas ℝ ℝ m₁ 1 P | Q g} = {g | T1 g = T2 g} := by
      ext g; simp only [Set.mem_ofPred_eq, Q, T1, T2]
      have hg_int : Integrable (g : Ω → ℝ) P := L1.integrable_coeFn (g : Ω →₁[P] ℝ)
      have hce : P[(g : Ω → ℝ) | m₃] =ᵐ[P] (condExpL1CLM ℝ hm₃_le P (incl g) : Ω → ℝ) := by
        refine (condExp_ae_eq_condExpL1CLM hm₃_le hg_int).trans ?_
        have hcoe : hg_int.toL1 (g : Ω → ℝ) = incl g := by
          ext1; exact (Integrable.coeFn_toL1 hg_int).trans ae_eq_rfl
        rw [hcoe]
      rw [setIntegral_congr_ae (hm₂ s hs) (hce.mono fun ω hω _ ↦ hω)]; rfl
    rw [hset]
    exact isClosed_eq
      ((continuous_setIntegral s).comp ((condExpL1CLM ℝ hm₃_le P).continuous.comp incl.continuous))
      ((continuous_setIntegral s).comp incl.continuous)
  refine MemLp.induction_stronglyMeasurable hm₁ ENNReal.one_ne_top Q ?_ ?_ h_closed ?_
    (memLp_one_iff_integrable.mpr hf_int) hf_meas.stronglyMeasurable.aestronglyMeasurable
  · intro c B hB _
    have hci : B.indicator (fun _ ↦ c) = c • B.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    have hce : P[B.indicator (fun _ ↦ c) | m₃] =ᵐ[P] P[B.indicator (fun _ ↦ c) | m₂] := by
      have hmk : c • P[B.indicator (1 : Ω → ℝ) | m₃] =ᵐ[P]
          c • P[B.indicator (1 : Ω → ℝ) | m₂] :=
        (hind B hB).symm.mono fun ω hω ↦ by simp only [Pi.smul_apply, hω]
      rw [hci]
      exact ((condExp_smul (μ := P) c (B.indicator (1 : Ω → ℝ)) m₃).trans hmk).trans
        (condExp_smul (μ := P) c (B.indicator (1 : Ω → ℝ)) m₂).symm
    dsimp [Q]; rw [setIntegral_congr_ae (hm₂ s hs) (hce.mono fun ω hω _ ↦ hω)]
    exact setIntegral_condExp hm₂ ((integrable_const c).indicator (hm₁ B hB)) hs
  · intro u v _ hu hv _ _ hQu hQv
    rw [memLp_one_iff_integrable] at hu hv; dsimp [Q] at hQu hQv ⊢
    rw [setIntegral_congr_ae (hm₂ s hs) ((condExp_add hu hv m₃).mono fun ω hω _ ↦ hω)]
    have h1 : ∫ ω in s, (P[u | m₃] + P[v | m₃]) ω ∂P =
        ∫ ω in s, P[u | m₃] ω ∂P + ∫ ω in s, P[v | m₃] ω ∂P :=
      integral_add integrable_condExp.integrableOn integrable_condExp.integrableOn
    have h2 : ∫ ω in s, (u + v) ω ∂P = ∫ ω in s, u ω ∂P + ∫ ω in s, v ω ∂P :=
      integral_add hu.integrableOn hv.integrableOn
    change ∫ ω in s, (P[u | m₃] + P[v | m₃]) ω ∂P = ∫ ω in s, (u + v) ω ∂P
    rw [h1, h2, hQu, hQv]
  · intro u v huv _ hQu; dsimp [Q] at hQu ⊢
    rw [← setIntegral_congr_ae (hm₂ s hs) ((condExp_congr_ae huv).mono fun ω hω _ ↦ hω), hQu]
    exact setIntegral_congr_ae (hm₂ s hs) (huv.mono fun ω hω _ ↦ hω)

/-- Future conditional expectation factorization for integrable functions under `IsMarkovChain`. -/
theorem IsMarkovChain.condExp_future_eq_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsMarkovChain X P) {t : ℤ} {f : Ω → ℝ}
    (hf_int : Integrable f P) (hf_meas : Measurable[futureSigma X t] f) :
    P[f | pastSigma X t] =ᵐ[P] P[f | rvSigma (X t)] :=
  condExp_eq_condExp_of_indicator (ProbabilityTheory.futureSigma_le hX.1 t)
    (ProbabilityTheory.pastSigma_le hX.1 t) (rvSigma_le_pastSigma X le_rfl) (hX.2 t) hf_int hf_meas

/-- Future conditional expectation factorization for square-integrable functions under
`IsMarkovChain`. -/
theorem IsMarkovChain.condExp_future_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsMarkovChain X P) {t : ℤ}
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hf_meas : Measurable[futureSigma X t] f) :
    P[f | pastSigma X t] =ᵐ[P] P[f | rvSigma (X t)] :=
  hX.condExp_future_eq_of_integrable (hf.integrable one_le_two) hf_meas

/-- Time-symmetry of the Markov property on events: conditional probability of a past event
`A ∈ pastSigma X t` given `futureSigma X t` equals its conditional probability given
`rvSigma (X t)`. -/
theorem IsMarkovChain.condExp_past_eq_condExp_rvSigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsMarkovChain X P) {t : ℤ} {A : Set Ω} (hA : MeasurableSet[pastSigma X t] A) :
    P[A.indicator (1 : Ω → ℝ) | futureSigma X t] =ᵐ[P]
      P[A.indicator (1 : Ω → ℝ) | rvSigma (X t)] := by
  have hpast_le : pastSigma X t ≤ ‹MeasurableSpace Ω› := ProbabilityTheory.pastSigma_le hX.1 t
  have hfut_le : futureSigma X t ≤ ‹MeasurableSpace Ω› := ProbabilityTheory.futureSigma_le hX.1 t
  have hrv_le : rvSigma (X t) ≤ ‹MeasurableSpace Ω› := rvSigma_le (hX.1 t)
  let indA : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  let g : Ω → ℝ := P[indA | rvSigma (X t)]
  have hindA_meas : StronglyMeasurable[pastSigma X t] indA := stronglyMeasurable_const.indicator hA
  have hindA_int : Integrable indA P := (integrable_const 1).indicator (hpast_le A hA)
  have hindA_bdd : ∀ᵐ ω ∂P, |indA ω| ≤ 1 := ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [indA, hω]
  have hg_sm : StronglyMeasurable[rvSigma (X t)] g := stronglyMeasurable_condExp
  have hg_bdd : ∀ᵐ ω ∂P, |g ω| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs hindA_bdd
  refine (ae_eq_condExp_of_forall_setIntegral_eq hfut_le hindA_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun B hB _ ↦ ?_)
    (hg_sm.mono (rvSigma_le_futureSigma X le_rfl)).aestronglyMeasurable).symm
  let indB : Ω → ℝ := B.indicator (1 : Ω → ℝ)
  have hindB_meas : StronglyMeasurable[futureSigma X t] indB :=
    stronglyMeasurable_const.indicator hB
  have hindB_int : Integrable indB P := (integrable_const 1).indicator (hfut_le B hB)
  have hindB_bdd : ∀ᵐ ω ∂P, |indB ω| ≤ 1 := ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp [indB, hω]
  let f_rv : Ω → ℝ := P[indB | rvSigma (X t)]
  have hf_rv_sm : StronglyMeasurable[rvSigma (X t)] f_rv := stronglyMeasurable_condExp
  have hf_rv_bdd : ∀ᵐ ω ∂P, |f_rv ω| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs hindB_bdd
  have hB_ind : ∀ f : Ω → ℝ, (∀ᵐ ω ∂P, |f ω| ≤ 1) → Measurable f →
      ∫ ω in B, f ω ∂P = ∫ ω, f ω * indB ω ∂P := fun f _ _ ↦ by
    rw [← integral_indicator (hfut_le B hB)]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ B <;> simp [indB, hω])
  calc
    ∫ ω in B, g ω ∂P = ∫ ω, g ω * indB ω ∂P :=
        hB_ind g hg_bdd (hg_sm.mono hrv_le).measurable
    _ = ∫ ω, P[g * indB | rvSigma (X t)] ω ∂P := (integral_condExp hrv_le).symm
    _ = ∫ ω, g ω * f_rv ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg_sm
          (integrable_mul_of_ae_bdd (hg_sm.mono hrv_le).measurable
            (hindB_meas.mono hfut_le).measurable hg_bdd hindB_bdd) hindB_int)
    _ = ∫ ω, P[indA * f_rv | rvSigma (X t)] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hf_rv_sm
          (integrable_mul_of_ae_bdd (hindA_meas.mono hpast_le).measurable
            (hf_rv_sm.mono hrv_le).measurable hindA_bdd hf_rv_bdd) hindA_int).symm
    _ = ∫ ω, indA ω * f_rv ω ∂P := integral_condExp hrv_le
    _ = ∫ ω, indA ω * P[indB | pastSigma X t] ω ∂P :=
        integral_congr_ae ((hX.2 t B hB).mono fun ω hω ↦ by dsimp [f_rv]; rw [hω])
    _ = ∫ ω, P[indA * indB | pastSigma X t] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hindA_meas
          (integrable_mul_of_ae_bdd (hindA_meas.mono hpast_le).measurable
            (hindB_meas.mono hfut_le).measurable hindA_bdd hindB_bdd) hindB_int).symm
    _ = ∫ ω, indA ω * indB ω ∂P := integral_condExp hpast_le
    _ = ∫ ω in B, indA ω ∂P := (hB_ind indA hindA_bdd (hindA_meas.mono hpast_le).measurable).symm

/-- Time-symmetry of the Markov property for integrable past functions. -/
theorem IsMarkovChain.condExp_past_eq_condExp_rvSigma_of_integrable {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsMarkovChain X P) {t : ℤ} {f : Ω → ℝ}
    (hf_int : Integrable f P) (hf_meas : Measurable[pastSigma X t] f) :
    P[f | futureSigma X t] =ᵐ[P] P[f | rvSigma (X t)] :=
  condExp_eq_condExp_of_indicator (ProbabilityTheory.pastSigma_le hX.1 t)
    (ProbabilityTheory.futureSigma_le hX.1 t) (rvSigma_le_futureSigma X le_rfl)
    (fun _ hA ↦ hX.condExp_past_eq_condExp_rvSigma hA) hf_int hf_meas

/-- Time-symmetry of the Markov property for square-integrable past functions. -/
theorem IsMarkovChain.condExp_past_eq_condExp_rvSigma_of_memLp {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsMarkovChain X P) {t : ℤ} {f : Ω → ℝ}
    (hf : MemLp f 2 P) (hf_meas : Measurable[pastSigma X t] f) :
    P[f | futureSigma X t] =ᵐ[P] P[f | rvSigma (X t)] :=
  hX.condExp_past_eq_condExp_rvSigma_of_integrable (hf.integrable one_le_two) hf_meas

private lemma futureSigma_timeReversed {Ω E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) :
    futureSigma (fun k ω ↦ X (-k) ω) t = pastSigma X (-t) := by
  rw [futureSigma_eq_iSup, pastSigma_eq_iSup]
  refine le_antisymm (iSup₂_le fun k hk ↦ le_iSup₂ (f := fun m (_ : m ≤ -t) ↦ rvSigma (X m))
    (-k) (by omega)) (iSup₂_le fun k hk ↦ ?_)
  have : rvSigma (X k) = rvSigma (fun ω ↦ X (-(-k)) ω) := by simp
  rw [this]; exact le_iSup₂ (f := fun m (_ : t ≤ m) ↦ rvSigma (fun ω ↦ X (-m) ω)) (-k) (by omega)

private lemma pastSigma_timeReversed {Ω E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) :
    pastSigma (fun k ω ↦ X (-k) ω) t = futureSigma X (-t) := by
  rw [pastSigma_eq_iSup, futureSigma_eq_iSup]
  refine le_antisymm (iSup₂_le fun k hk ↦ le_iSup₂ (f := fun m (_ : -t ≤ m) ↦ rvSigma (X m))
    (-k) (by omega)) (iSup₂_le fun k hk ↦ ?_)
  have : rvSigma (X k) = rvSigma (fun ω ↦ X (-(-k)) ω) := by simp
  rw [this]; exact le_iSup₂ (f := fun m (_ : m ≤ t) ↦ rvSigma (fun ω ↦ X (-m) ω)) (-k) (by omega)

/-- The time-reversed process `k ↦ X (-k)` of a Markov chain is again a Markov chain. -/
theorem IsMarkovChain.timeReversed {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsMarkovChain X P) :
    IsMarkovChain (fun k ω ↦ X (-k) ω) P := by
  refine ⟨fun k ↦ hX.1 (-k), fun t B hB ↦ ?_⟩
  rw [futureSigma_timeReversed] at hB; rw [pastSigma_timeReversed]
  exact hX.condExp_past_eq_condExp_rvSigma hB

private lemma futureSigma_shift {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (s t : ℤ) :
    futureSigma (fun k ω ↦ X (k + s) ω) t = futureSigma X (t + s) := by
  rw [futureSigma_eq_iSup, futureSigma_eq_iSup]
  refine le_antisymm (iSup₂_le fun k hk ↦ le_iSup₂ (f := fun m (_ : t + s ≤ m) ↦ rvSigma (X m))
    (k + s) (by omega)) (iSup₂_le fun k hk ↦ ?_)
  have : rvSigma (X k) = rvSigma (fun ω ↦ X ((k - s) + s) ω) := by simp
  rw [this]
  exact le_iSup₂ (f := fun m (_ : t ≤ m) ↦ rvSigma (fun ω ↦ X (m + s) ω)) (k - s) (by omega)

private lemma pastSigma_shift {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (s t : ℤ) :
    pastSigma (fun k ω ↦ X (k + s) ω) t = pastSigma X (t + s) := by
  rw [pastSigma_eq_iSup, pastSigma_eq_iSup]
  refine le_antisymm (iSup₂_le fun k hk ↦ le_iSup₂ (f := fun m (_ : m ≤ t + s) ↦ rvSigma (X m))
    (k + s) (by omega)) (iSup₂_le fun k hk ↦ ?_)
  have : rvSigma (X k) = rvSigma (fun ω ↦ X ((k - s) + s) ω) := by simp
  rw [this]
  exact le_iSup₂ (f := fun m (_ : m ≤ t) ↦ rvSigma (fun ω ↦ X (m + s) ω)) (k - s) (by omega)

/-- Time-shift invariance of the Markov property. -/
theorem IsMarkovChain.shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsMarkovChain X P) (s : ℤ) :
    IsMarkovChain (fun k ω ↦ X (k + s) ω) P := by
  refine ⟨fun k ↦ hX.1 (k + s), fun t B hB ↦ ?_⟩
  rw [futureSigma_shift] at hB; rw [pastSigma_shift]; exact hX.2 (t + s) B hB

@[instance_reducible]
private def coordPast (E : Type*) [MeasurableSpace E] (t : ℤ) : MeasurableSpace (ℤ → E) :=
  ⨆ (k : ℤ) (_ : k ≤ t), MeasurableSpace.comap (fun x : ℤ → E ↦ x k) inferInstance

@[instance_reducible]
private def coordFuture (E : Type*) [MeasurableSpace E] (t : ℤ) : MeasurableSpace (ℤ → E) :=
  ⨆ (k : ℤ) (_ : t ≤ k), MeasurableSpace.comap (fun x : ℤ → E ↦ x k) inferInstance

private lemma coordPast_le (E : Type*) [MeasurableSpace E] (t : ℤ) :
    coordPast E t ≤ MeasurableSpace.pi := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private lemma coordFuture_le (E : Type*) [MeasurableSpace E] (t : ℤ) :
    coordFuture E t ≤ MeasurableSpace.pi := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

/-- For a strictly stationary process on a finite measure space, the Markov property holds at all
times `t : ℤ` if and only if it holds at time `t = 0`. -/
theorem isMarkovChain_iff_timeZero_of_stationary {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hstat : IsStrictlyStationary X P) :
    IsMarkovChain X P ↔
      ∀ B : Set Ω, MeasurableSet[futureSigma X 0] B →
        P[B.indicator (1 : Ω → ℝ) | pastSigma X 0] =ᵐ[P]
          P[B.indicator (1 : Ω → ℝ) | rvSigma (X 0)] := by
  refine ⟨fun hmc B hB ↦ hmc.2 0 B hB, fun h0 ↦ ⟨hstat.1, fun t B hB ↦ ?_⟩⟩
  let τ : Ω → (ℤ → E) := fun ω k ↦ X k ω
  let τt : Ω → (ℤ → E) := fun ω k ↦ X (k + t) ω
  have hτ : Measurable τ := Measurable.of_eval hstat.1
  have hτt : Measurable τt := Measurable.of_eval fun k ↦ hstat.1 (k + t)
  have hmap : P.map τt = P.map τ := (isStrictlyStationary_iff_map_shift.mp hstat).2 t
  have hpast0 : pastSigma X 0 = (coordPast E 0).comap τ := by
    rw [pastSigma_eq_iSup]; dsimp [coordPast]
    simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  have hfut0 : futureSigma X 0 = (coordFuture E 0).comap τ := by
    rw [futureSigma_eq_iSup]; dsimp [coordFuture]
    simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  have hpastt : pastSigma X t = (coordPast E 0).comap τt := by
    rw [← zero_add t, ← pastSigma_shift, pastSigma_eq_iSup]; dsimp [coordPast]
    simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  have hfutt : futureSigma X t = (coordFuture E 0).comap τt := by
    rw [← zero_add t, ← futureSigma_shift, futureSigma_eq_iSup]; dsimp [coordFuture]
    simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  rw [hfutt] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  let B' : Set Ω := τ ⁻¹' B₀
  have hB' : MeasurableSet[futureSigma X 0] B' := by rw [hfut0]; exact ⟨B₀, hB₀, rfl⟩
  let g₀ : Ω → ℝ := P[B'.indicator (1 : Ω → ℝ) | rvSigma (X 0)]
  obtain ⟨h, hh_meas, hh_eq⟩ :=
    Measurable.exists_eq_measurable_comp (stronglyMeasurable_condExp (m := rvSigma (X 0))
      (f := B'.indicator (1 : Ω → ℝ)) (μ := P)).measurable
  let gt : Ω → ℝ := fun ω ↦ h (X t ω)
  have hgt_sm : StronglyMeasurable[rvSigma (X t)] gt :=
    (hh_meas.comp (measurable_rvSigma (X t))).stronglyMeasurable
  have hgt_int : Integrable gt P := by
    have hX_map : P.map (X t) = P.map (X 0) := (hstat.identDistrib_coord t 0).map_eq
    change Integrable (h ∘ X t) P
    rw [← integrable_map_measure hh_meas.aestronglyMeasurable (hstat.1 t).aemeasurable, hX_map,
      integrable_map_measure hh_meas.aestronglyMeasurable (hstat.1 0).aemeasurable]
    exact hh_eq.symm ▸ integrable_condExp
  have hint_Bt : Integrable ((τt ⁻¹' B₀).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator (hτt (coordFuture_le E 0 B₀ hB₀))
  have hset_eq : ∀ A : Set Ω, MeasurableSet[pastSigma X t] A →
      ∫ ω in A, gt ω ∂P = ∫ ω in A, (τt ⁻¹' B₀).indicator (1 : Ω → ℝ) ω ∂P := by
    intro A hA; rw [hpastt] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
    have hA₀m : MeasurableSet A₀ := coordPast_le E 0 A₀ hA₀
    have hB₀m : MeasurableSet B₀ := coordFuture_le E 0 B₀ hB₀
    have hLHS1 : ∫ ω in τt ⁻¹' A₀, gt ω ∂P = ∫ ω in τ ⁻¹' A₀, g₀ ω ∂P := by
      let Fh : (ℤ → E) → ℝ := fun x ↦ h (x 0)
      have hFh : AEStronglyMeasurable Fh (P.map τt) :=
        (hh_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
      have h1 : gt = fun ω ↦ Fh (τt ω) := by ext ω; simp [gt, Fh, τt]
      have h2 : g₀ = fun ω ↦ Fh (τ ω) := by dsimp [g₀]; rw [hh_eq]; ext ω; simp [Fh, τ]
      rw [h1, h2, ← setIntegral_map hA₀m hFh hτt.aemeasurable, hmap]
      exact setIntegral_map hA₀m (hmap ▸ hFh) hτ.aemeasurable
    have hLHS2 : ∫ ω in τ ⁻¹' A₀, g₀ ω ∂P = ∫ ω in τ ⁻¹' A₀, B'.indicator (1 : Ω → ℝ) ω ∂P := by
      rw [setIntegral_congr_ae (hτ hA₀m) ((h0 B' hB').symm.mono fun ω hω _ ↦ hω)]
      exact setIntegral_condExp (ProbabilityTheory.pastSigma_le hstat.1 0)
        ((integrable_const 1).indicator (hτ hB₀m)) (by rw [hpast0]; exact ⟨A₀, hA₀, rfl⟩)
    have hRHS : ∫ ω in τ ⁻¹' A₀, B'.indicator (1 : Ω → ℝ) ω ∂P =
        ∫ ω in τt ⁻¹' A₀, (τt ⁻¹' B₀).indicator (1 : Ω → ℝ) ω ∂P := by
      rw [setIntegral_indicator (hτ hB₀m), setIntegral_indicator (hτt hB₀m)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, ← Set.preimage_inter]
      rw [← MeasureTheory.map_measureReal_apply hτ (hA₀m.inter hB₀m),
        ← MeasureTheory.map_measureReal_apply hτt (hA₀m.inter hB₀m), hmap]
    exact hLHS1.trans (hLHS2.trans hRHS)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ProbabilityTheory.pastSigma_le hstat.1 t) hint_Bt
    (fun _ _ _ ↦ hgt_int.integrableOn) (fun A hA _ ↦ hset_eq A hA)
    (hgt_sm.mono (rvSigma_le_pastSigma X le_rfl)).aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq (rvSigma_le (hstat.1 t)) hint_Bt
      (fun _ _ _ ↦ hgt_int.integrableOn)
      (fun A hA _ ↦ hset_eq A (rvSigma_le_pastSigma X le_rfl A hA)) hgt_sm.aestronglyMeasurable)

private lemma pastSigma_eq_iSup_coord {Ω E F ι : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {W : ι → ℤ → Ω → F} {X : ℤ → Ω → E}
    (hrv : ∀ k : ℤ, rvSigma (X k) = ⨆ i, rvSigma (W i k)) (t : ℤ) :
    pastSigma X t = ⨆ i, pastSigma (W i) t := by
  simp_rw [pastSigma_eq_iSup, hrv]
  exact le_antisymm
    (iSup₂_le fun k hk ↦ iSup_le fun i ↦
      le_iSup_of_le i (le_iSup₂ (f := fun m (_ : m ≤ t) ↦ rvSigma (W i m)) k hk))
    (iSup_le fun i ↦ iSup₂_le fun k hk ↦
      le_iSup_of_le k (le_iSup_of_le hk (le_iSup (fun j ↦ rvSigma (W j k)) i)))

private lemma futureSigma_eq_iSup_coord {Ω E F ι : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {W : ι → ℤ → Ω → F} {X : ℤ → Ω → E}
    (hrv : ∀ k : ℤ, rvSigma (X k) = ⨆ i, rvSigma (W i k)) (t : ℤ) :
    futureSigma X t = ⨆ i, futureSigma (W i) t := by
  simp_rw [futureSigma_eq_iSup, hrv]
  exact le_antisymm
    (iSup₂_le fun k hk ↦ iSup_le fun i ↦
      le_iSup_of_le i (le_iSup₂ (f := fun m (_ : t ≤ m) ↦ rvSigma (W i m)) k hk))
    (iSup_le fun i ↦ iSup₂_le fun k hk ↦
      le_iSup_of_le k (le_iSup_of_le hk (le_iSup (fun j ↦ rvSigma (W j k)) i)))

private lemma iSup_eq_generateFrom_finsetInter {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    (⨆ i, m i) = MeasurableSpace.generateFrom
      {B : Set Ω | ∃ (s : Finset ι) (f : ι → Set Ω),
        (∀ i ∈ s, MeasurableSet[m i] (f i)) ∧ B = ⋂ i ∈ s, f i} := by
  refine le_antisymm (iSup_le fun i B hB ↦ MeasurableSpace.measurableSet_generateFrom
    ⟨{i}, fun _ ↦ B, fun j hj ↦ by simp only [Finset.mem_singleton] at hj; exact hj ▸ hB, by simp⟩)
    (MeasurableSpace.generateFrom_le ?_)
  rintro B ⟨s, f, hf, rfl⟩
  exact MeasurableSet.biInter s.countable_toSet fun i hi ↦ le_iSup m i (f i) (hf i hi)

private lemma isPiSystem_finsetInter {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    IsPiSystem {B : Set Ω | ∃ (s : Finset ι) (f : ι → Set Ω),
      (∀ i ∈ s, MeasurableSet[m i] (f i)) ∧ B = ⋂ i ∈ s, f i} := by
  classical
  rintro _ ⟨s₁, f₁, hf₁, rfl⟩ _ ⟨s₂, f₂, hf₂, rfl⟩ _
  refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then f₁ i else Set.univ) ∩
      (if i ∈ s₂ then f₂ i else Set.univ), fun i _ ↦ MeasurableSet.inter ?_ ?_, ?_⟩
  · split_ifs with h1; exacts [hf₁ i h1, @MeasurableSet.univ Ω (m i)]
  · split_ifs with h2; exacts [hf₂ i h2, @MeasurableSet.univ Ω (m i)]
  · ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ i _ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun i hi1 ↦ ?_, fun i hi2 ↦ ?_⟩⟩
    · split_ifs with hi1 <;> [exact h1 i hi1; exact Set.mem_univ ω]
    · split_ifs with hi2 <;> [exact h2 i hi2; exact Set.mem_univ ω]
    · simpa [hi1] using (h i (Or.inl hi1)).1
    · simpa [hi2] using (h i (Or.inr hi2)).2

private lemma indicator_biInter_finset_eq_prod {Ω ι : Type*}
    {s u : Finset ι} [DecidablePred (· ∈ s)] (hsu : s ⊆ u) (f : ι → Set Ω) (ω : Ω) :
    (⋂ i ∈ s, f i).indicator (1 : Ω → ℝ) ω =
      ∏ i ∈ u, (if i ∈ s then f i else Set.univ).indicator (1 : Ω → ℝ) ω := by
  by_cases hω : ω ∈ ⋂ i ∈ s, f i
  · rw [Set.indicator_of_mem hω, Pi.one_apply, Finset.prod_eq_one]
    intro i _; split_ifs with hi
    · rw [Set.indicator_of_mem ((Set.mem_iInter₂.mp hω) i hi), Pi.one_apply]
    · simp
  · rw [Set.indicator_of_notMem hω]; simp only [Set.mem_iInter, not_forall] at hω
    rcases hω with ⟨i₀, hi₀, hnot_mem⟩
    refine (Finset.prod_eq_zero (hsu hi₀) ?_).symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h, Set.indicator_of_notMem hnot_mem]

/-- If a measurable process `X` is coordinatewise generated by an independent family of Markov
chains `W i` (`rvSigma (X k) = ⨆ i, rvSigma (W i k)`), then `X` itself is a Markov chain. -/
theorem isMarkovChain_of_iIndep_rvSigma_eq_iSup
    {Ω E F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {W : ι → ℤ → Ω → F} {X : ℤ → Ω → E}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω k ↦ W i k ω) P)
    (hmc : ∀ i, IsMarkovChain (W i) P) (hX : ∀ k : ℤ, Measurable (X k))
    (hrv : ∀ k : ℤ, rvSigma (X k) = ⨆ i, rvSigma (W i k)) :
    IsMarkovChain X P := by
  classical
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ⟨hX, fun t ↦ ?_⟩
  have hpast_le : pastSigma X t ≤ ‹MeasurableSpace Ω› := ProbabilityTheory.pastSigma_le hX t
  have hfut_le : futureSigma X t ≤ ‹MeasurableSpace Ω› := ProbabilityTheory.futureSigma_le hX t
  have hrv_le : rvSigma (X t) ≤ ‹MeasurableSpace Ω› := rvSigma_le (hX t)
  have hrv_past : rvSigma (X t) ≤ pastSigma X t := rvSigma_le_pastSigma X le_rfl
  let mCoord : ι → MeasurableSpace Ω :=
    fun i ↦ MeasurableSpace.comap (fun ω k ↦ W i k ω) inferInstance
  have hmCoord_le : ∀ i, mCoord i ≤ ‹MeasurableSpace Ω› := fun i ↦
    (Measurable.of_eval fun k ↦ (hmc i).1 k).comap_le
  have hpast_coord : ∀ i, pastSigma (W i) t ≤ mCoord i := fun i ↦ by
    rw [pastSigma_eq_iSup]
    exact iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp
      (comap_measurable (fun ω m ↦ W i m ω))).comap_le
  have hfut_coord : ∀ i, futureSigma (W i) t ≤ mCoord i := fun i ↦ by
    rw [futureSigma_eq_iSup]
    exact iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp
      (comap_measurable (fun ω m ↦ W i m ω))).comap_le
  have hprod_indep : ∀ (u : Finset ι) (φ : ι → Ω → ℝ),
      (∀ i ∈ u, Measurable[mCoord i] (φ i)) →
      ∫ ω, ∏ i ∈ u, φ i ω ∂P = ∏ i ∈ u, ∫ ω, φ i ω ∂P := by
    intro u φ hφm
    let ψ : ∀ i : u, (ℤ → F) → ℝ := fun i ↦ Classical.choose
      (Measurable.exists_eq_measurable_comp (hφm i.1 i.2))
    have hψ := fun i : u ↦ Classical.choose_spec
      (Measurable.exists_eq_measurable_comp (hφm i.1 i.2))
    have hind_φ : ProbabilityTheory.iIndepFun (fun i : u ↦ φ i.1) P := by
      have hc := (hindep.restrict u).comp (fun i : u ↦ ψ i) (fun i ↦ (hψ i).1)
      convert hc using 2 with i; exact (hψ i).2
    have hpi : (fun ω ↦ ∏ i ∈ u, φ i ω) = fun ω ↦ ∏ i : u, φ i.1 ω :=
      funext fun ω ↦ (Finset.prod_coe_sort u (fun i ↦ φ i ω)).symm
    rw [hpi, hind_φ.integral_fun_prod_eq_prod_integral (fun i ↦
      ((hφm i.1 i.2).mono (hmCoord_le i.1) le_rfl).aestronglyMeasurable)]
    exact Finset.prod_coe_sort u (fun i ↦ ∫ ω, φ i ω ∂P)
  have hfut_gen := (futureSigma_eq_iSup_coord hrv t).trans
    (iSup_eq_generateFrom_finsetInter (fun i ↦ futureSigma (W i) t))
  refine MeasurableSpace.induction_on_inter (m := futureSigma X t) hfut_gen
    (isPiSystem_finsetInter (fun i ↦ futureSigma (W i) t))
    (C := fun B _ ↦ P[B.indicator (1 : Ω → ℝ) | pastSigma X t] =ᵐ[P]
      P[B.indicator (1 : Ω → ℝ) | rvSigma (X t)]) ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨s, f, hf, rfl⟩
    let Y : ι → Ω → ℝ := fun i ↦
      if i ∈ s then P[(f i).indicator (1 : Ω → ℝ) | rvSigma (W i t)] else 1
    let Z : Ω → ℝ := fun ω ↦ ∏ i ∈ s, Y i ω
    have hYm_rv : ∀ i, Measurable[rvSigma (W i t)] (Y i) := fun i ↦ by
      dsimp [Y]; split_ifs; exacts [stronglyMeasurable_condExp.measurable, measurable_const]
    have hY_bdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ 1 := fun i ↦ by
      dsimp [Y]; split_ifs
      · exact ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all P fun ω ↦ by
          by_cases hω : ω ∈ f i <;> simp [hω])
      · exact ae_of_all P fun _ ↦ by norm_num
    have hZ_sm_rv : StronglyMeasurable[rvSigma (X t)] Z := by
      rw [hrv t]
      exact (Finset.measurable_prod s fun i _ ↦
        (hYm_rv i).mono (le_iSup (fun j ↦ rvSigma (W j t)) i) le_rfl).stronglyMeasurable
    have hZ_int : Integrable Z P := Integrable.of_bound
      (hZ_sm_rv.mono hrv_le).aestronglyMeasurable 1 (by
        filter_upwards [s.eventually_all.mpr fun i _ ↦ hY_bdd i] with ω hω
        rw [Real.norm_eq_abs]; dsimp [Z]; rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) hω)
    let B : Set Ω := ⋂ i ∈ s, f i
    have hBm_fut : MeasurableSet[futureSigma X t] B := by
      rw [futureSigma_eq_iSup_coord hrv t]
      exact MeasurableSet.biInter s.countable_toSet fun i hi ↦
        le_iSup (fun j ↦ futureSigma (W j) t) i (f i) (hf i hi)
    have hB_int : Integrable (B.indicator (1 : Ω → ℝ)) P :=
      (integrable_const 1).indicator (hfut_le B hBm_fut)
    have hset : ∀ A : Set Ω, MeasurableSet[pastSigma X t] A →
        ∫ ω in A, Z ω ∂P = ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P := by
      have hpast_gen := (pastSigma_eq_iSup_coord hrv t).trans
        (iSup_eq_generateFrom_finsetInter (fun i ↦ pastSigma (W i) t))
      have h_rect : ∀ (s' : Finset ι) (g : ι → Set Ω),
          (∀ i ∈ s', MeasurableSet[pastSigma (W i) t] (g i)) →
          ∫ ω in (⋂ i ∈ s', g i), Z ω ∂P =
            ∫ ω in (⋂ i ∈ s', g i), B.indicator (1 : Ω → ℝ) ω ∂P := by
        intro s' g hg
        let u : Finset ι := s ∪ s'
        let f' : ι → Set Ω := fun i ↦ if i ∈ s then f i else Set.univ
        let g' : ι → Set Ω := fun i ↦ if i ∈ s' then g i else Set.univ
        have hf'm : ∀ i, MeasurableSet[futureSigma (W i) t] (f' i) := fun i ↦ by
          dsimp [f']; split_ifs with hi; exacts [hf i hi, @MeasurableSet.univ Ω _]
        have hg'm : ∀ i, MeasurableSet[pastSigma (W i) t] (g' i) := fun i ↦ by
          dsimp [g']; split_ifs with hi; exacts [hg i hi, @MeasurableSet.univ Ω _]
        have hZ_eq : ∀ ω, Z ω = ∏ i ∈ u, Y i ω := fun ω ↦ by
          dsimp [Z]; refine Finset.prod_subset Finset.subset_union_left fun i _ his ↦ ?_
          dsimp [Y]; exact congrFun (ite_eq_right_iff.mpr fun h ↦ absurd h his) ω
        have hAm : MeasurableSet (⋂ i ∈ s', g i) := hpast_le _ (by
          rw [pastSigma_eq_iSup_coord hrv t]; exact MeasurableSet.biInter s'.countable_toSet
            fun i hi ↦ le_iSup (fun j ↦ pastSigma (W j) t) i (g i) (hg i hi))
        rw [← integral_indicator hAm, ← integral_indicator hAm]
        have h_lhs : ∫ ω, (⋂ i ∈ s', g i).indicator Z ω ∂P =
            ∫ ω, ∏ i ∈ u, ((g' i).indicator (1 : Ω → ℝ) ω * Y i ω) ∂P :=
          integral_congr_ae (ae_of_all P fun ω ↦ by
            have h1 : (⋂ i ∈ s', g i).indicator Z ω =
                (⋂ i ∈ s', g i).indicator (1 : Ω → ℝ) ω * Z ω := by
              by_cases hω : ω ∈ ⋂ i ∈ s', g i <;> simp [hω]
            rw [h1, indicator_biInter_finset_eq_prod (u := u) Finset.subset_union_right g ω,
              hZ_eq ω]
            dsimp only [g']; rw [Finset.prod_mul_distrib])
        have h_rhs : ∫ ω, (⋂ i ∈ s', g i).indicator (B.indicator (1 : Ω → ℝ)) ω ∂P =
            ∫ ω, ∏ i ∈ u, ((g' i).indicator (1 : Ω → ℝ) ω * (f' i).indicator (1 : Ω → ℝ) ω) ∂P :=
          integral_congr_ae (ae_of_all P fun ω ↦ by
            have h1 : (⋂ i ∈ s', g i).indicator (B.indicator (1 : Ω → ℝ)) ω =
                (⋂ i ∈ s', g i).indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω := by
              by_cases hω : ω ∈ ⋂ i ∈ s', g i <;> simp [hω]
            rw [h1, indicator_biInter_finset_eq_prod (u := u) Finset.subset_union_right g ω,
              indicator_biInter_finset_eq_prod (u := u) Finset.subset_union_left f ω]
            dsimp only [f', g']; rw [Finset.prod_mul_distrib])
        rw [h_lhs, h_rhs,
          hprod_indep u (fun i ω ↦ (g' i).indicator (1 : Ω → ℝ) ω * Y i ω) (fun i _ ↦
            ((measurable_const.indicator (hg'm i)).mono (hpast_coord i) le_rfl).mul
              ((hYm_rv i).mono ((rvSigma_le_pastSigma (W i) le_rfl).trans (hpast_coord i))
                le_rfl)),
          hprod_indep u (fun i ω ↦ (g' i).indicator (1 : Ω → ℝ) ω * (f' i).indicator (1 : Ω → ℝ) ω)
            (fun i _ ↦ ((measurable_const.indicator (hg'm i)).mono (hpast_coord i) le_rfl).mul
              ((measurable_const.indicator (hf'm i)).mono (hfut_coord i) le_rfl))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hgf_int : Integrable ((g' i).indicator (1 : Ω → ℝ) * (f' i).indicator (1 : Ω → ℝ)) P :=
          integrable_mul_of_ae_bdd (M₁ := 1) (M₂ := 1)
            ((measurable_const.indicator (hg'm i)).mono ((hpast_coord i).trans (hmCoord_le i))
              le_rfl)
            ((measurable_const.indicator (hf'm i)).mono ((hfut_coord i).trans (hmCoord_le i))
              le_rfl)
            (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ g' i <;> simp [hω])
            (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ f' i <;> simp [hω])
        have hY_eq_rv : Y i =ᵐ[P] P[(f' i).indicator (1 : Ω → ℝ) | rvSigma (W i t)] := by
          dsimp [Y, f']; split_ifs
          · rfl
          · have h1 : (Set.univ : Set Ω).indicator (1 : Ω → ℝ) = 1 := by ext; simp
            rw [h1]
            exact EventuallyEq.of_eq (condExp_const (rvSigma_le ((hmc i).1 t)) (1 : ℝ)).symm
        calc
          ∫ ω, (g' i).indicator (1 : Ω → ℝ) ω * Y i ω ∂P
              = ∫ ω, (g' i).indicator (1 : Ω → ℝ) ω *
                  P[(f' i).indicator (1 : Ω → ℝ) | pastSigma (W i) t] ω ∂P :=
                integral_congr_ae (hY_eq_rv.mp (((hmc i).2 t (f' i) (hf'm i)).mono
                  fun ω h1 h2 ↦ by dsimp only; rw [h2, ← h1]))
          _ = ∫ ω, P[(g' i).indicator (1 : Ω → ℝ) * (f' i).indicator (1 : Ω → ℝ) |
                pastSigma (W i) t] ω ∂P :=
                integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
                  (stronglyMeasurable_const.indicator (hg'm i)) hgf_int
                  ((integrable_const 1).indicator
                    ((hfut_coord i).trans (hmCoord_le i) _ (hf'm i)))).symm
          _ = ∫ ω, (g' i).indicator (1 : Ω → ℝ) ω * (f' i).indicator (1 : Ω → ℝ) ω ∂P :=
                integral_condExp (ProbabilityTheory.pastSigma_le (hmc i).1 t)
      intro A hA
      refine MeasurableSpace.induction_on_inter (m := pastSigma X t) hpast_gen
        (isPiSystem_finsetInter (fun i ↦ pastSigma (W i) t))
        (C := fun A _ ↦ ∫ ω in A, Z ω ∂P = ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P)
        (by simp) (by rintro _ ⟨s', g, hg, rfl⟩; exact h_rect s' g hg) ?_ ?_ A hA
      · intro A hA ihA
        have hAm : MeasurableSet A := hpast_le A hA
        have h_univ : ∫ ω, Z ω ∂P = ∫ ω, B.indicator (1 : Ω → ℝ) ω ∂P := by
          simpa using h_rect ∅ (fun _ ↦ Set.univ) (fun _ h ↦ absurd h (Finset.notMem_empty _))
        linarith [integral_add_compl hAm hZ_int, integral_add_compl hAm hB_int]
      · intro g hg_disj hg_m ihg
        have hgm : ∀ i, MeasurableSet (g i) := fun i ↦ hpast_le (g i) (hg_m i)
        rw [integral_iUnion hgm hg_disj hZ_int.integrableOn,
          integral_iUnion hgm hg_disj hB_int.integrableOn]
        simp_rw [ihg]
    exact (ae_eq_condExp_of_forall_setIntegral_eq hpast_le hB_int (fun _ _ _ ↦ hZ_int.integrableOn)
      (fun A hA _ ↦ hset A hA) (hZ_sm_rv.mono hrv_past).aestronglyMeasurable).symm.trans
      (ae_eq_condExp_of_forall_setIntegral_eq hrv_le hB_int (fun _ _ _ ↦ hZ_int.integrableOn)
        (fun A hA _ ↦ hset A (hrv_past A hA)) hZ_sm_rv.aestronglyMeasurable)
  · intro B hB ihB
    have hindc : Bᶜ.indicator (1 : Ω → ℝ) = 1 - B.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    have hB_int : Integrable (B.indicator (1 : Ω → ℝ)) P :=
      (integrable_const 1).indicator (hfut_le B hB)
    rw [hindc]
    exact ((condExp_sub (integrable_const (1 : ℝ)) hB_int (pastSigma X t)).trans
      ((EventuallyEq.of_eq (condExp_const hpast_le (1 : ℝ))).sub ihB)).trans
      ((condExp_sub (integrable_const (1 : ℝ)) hB_int (rvSigma (X t))).trans
      ((EventuallyEq.of_eq (condExp_const hrv_le (1 : ℝ))).sub EventuallyEq.rfl)).symm
  · intro f hf_disj hf_m ihf
    have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ hfut_le (f n) (hf_m n)
    have hind_sum : (⋃ n, f n).indicator (1 : Ω → ℝ) =
        fun ω ↦ ∑' n, (f n).indicator (1 : Ω → ℝ) ω := by
      ext ω; by_cases hω : ω ∈ ⋃ n, f n
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        rcases Set.mem_iUnion.mp hω with ⟨n₀, hn₀⟩
        rw [tsum_eq_single n₀ (fun n hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hf_disj hne.symm) hn₀) _), Set.indicator_of_mem hn₀, Pi.one_apply]
      · rw [Set.indicator_of_notMem hω]
        simp [fun n ↦ Set.indicator_of_notMem (fun hn ↦ hω (Set.mem_iUnion.mpr ⟨n, hn⟩))
          (1 : Ω → ℝ)]
    have hsum_ne_top : ∑' n, ∫⁻ ω, ‖(f n).indicator (1 : Ω → ℝ) ω‖ₑ ∂P ≠ ∞ := by
      have hterm : ∀ n, ∫⁻ ω, ‖(f n).indicator (1 : Ω → ℝ) ω‖ₑ ∂P = P (f n) := fun n ↦ by
        have hnorm : (fun ω ↦ ‖(f n).indicator (1 : Ω → ℝ) ω‖ₑ) =
            (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext ω; by_cases hω : ω ∈ f n <;> simp [hω]
        rw [hnorm, lintegral_indicator (hfm n), lintegral_const]; simp
      simp_rw [hterm, ← measure_iUnion hf_disj hfm]; exact measure_ne_top P _
    have haesm : ∀ n, AEStronglyMeasurable ((f n).indicator (1 : Ω → ℝ)) P := fun n ↦
      (stronglyMeasurable_const.indicator (hfm n)).aestronglyMeasurable
    rw [hind_sum]
    filter_upwards [condExp_tsum (m := pastSigma X t) haesm hsum_ne_top,
      condExp_tsum (m := rvSigma (X t)) haesm hsum_ne_top, ae_all_iff.mpr ihf] with ω h1 h2 hn
    rw [h1, h2]; exact tsum_congr hn

/-- A $\mathbb{Z}$-indexed process `X : ℤ → Ω → E` is reversible under `P` if every coordinate is
measurable and the time-reversed trajectory `(X (-k))_{k ∈ ℤ}` has the same law as `X`. -/
def IsReversible {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  (∀ k : ℤ, Measurable (X k)) ∧ P.map (fun ω k ↦ X (-k) ω) = P.map (fun ω k ↦ X k ω)

/-- Definitional unfolding of `IsReversible`. -/
lemma isReversible_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsReversible X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧ P.map (fun ω k ↦ X (-k) ω) = P.map (fun ω k ↦ X k ω) :=
  Iff.rfl

/-- Characterization of `IsReversible`. -/
lemma isReversible_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsReversible X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧ P.map (fun ω k ↦ X (-k) ω) = P.map (fun ω k ↦ X k ω) :=
  Iff.rfl

/-- Coordinate measurability extracted from `IsReversible`. -/
lemma IsReversible.measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsReversible X P) :
    ∀ k : ℤ, Measurable (X k) :=
  hX.1

/-- `IdentDistrib` version of reversibility. -/
theorem IsReversible.identDistrib {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsReversible X P) :
    ProbabilityTheory.IdentDistrib (fun ω k ↦ X (-k) ω) (fun ω k ↦ X k ω) P P :=
  ⟨(Measurable.of_eval fun k ↦ hX.1 (-k)).aemeasurable,
    (Measurable.of_eval hX.1).aemeasurable, hX.2⟩

/-- Reversibility is preserved by measurable state-space transformations. -/
theorem IsReversible.comp {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsReversible X P)
    {g : E → F} (hg : Measurable g) :
    IsReversible (fun k ω ↦ g (X k ω)) P := by
  refine ⟨fun k ↦ hg.comp (hX.1 k), ?_⟩
  let φ : (ℤ → E) → (ℤ → F) := fun x k ↦ g (x k)
  have hmap : Measurable φ := Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k)
  rw [show (fun ω k ↦ g (X (-k) ω)) = φ ∘ fun ω k ↦ X (-k) ω from rfl,
    show (fun ω k ↦ g (X k ω)) = φ ∘ fun ω k ↦ X k ω from rfl,
    ← Measure.map_map hmap (Measurable.of_eval fun k ↦ hX.1 (-k)), hX.2,
    Measure.map_map hmap (Measurable.of_eval hX.1)]

/-- A process `X : ℤ → Ω → E` has countable state space if there exists a countable subset
`S : Set E` containing `X k ω` for all `k` and `ω`. -/
def IsCountableState {Ω E : Type*} (X : ℤ → Ω → E) : Prop :=
  ∃ S : Set E, S.Countable ∧ ∀ k : ℤ, ∀ ω : Ω, X k ω ∈ S

/-- Definitional unfolding of `IsCountableState`. -/
lemma isCountableState_def {Ω E : Type*} (X : ℤ → Ω → E) :
    IsCountableState X ↔ ∃ S : Set E, S.Countable ∧ ∀ k : ℤ, ∀ ω : Ω, X k ω ∈ S :=
  Iff.rfl

/-- Characterization of `IsCountableState`. -/
lemma isCountableState_iff {Ω E : Type*} {X : ℤ → Ω → E} :
    IsCountableState X ↔ ∃ S : Set E, S.Countable ∧ ∀ k : ℤ, ∀ ω : Ω, X k ω ∈ S :=
  Iff.rfl

private lemma sum_partition_real {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {k : ℕ} {A : Fin k → Set Ω}
    (hA : IsFiniteMeasurablePartition m A) : ∑ i : Fin k, P.real (A i) = 1 := by
  rw [← MeasureTheory.measureReal_iUnion_fintype hA.2.1 (fun i ↦ hm _ (hA.1 i)), hA.2.2,
    probReal_univ]

private lemma sum_inter_partition_real {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {I J : ℕ} {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) :
    ∑ i : Fin I, ∑ j : Fin J, P.real (A i ∩ B j) = 1 := by
  have hinner : ∀ i : Fin I, ∑ j : Fin J, P.real (A i ∩ B j) = P.real (A i) := fun i ↦ by
    rw [← MeasureTheory.measureReal_iUnion_fintype
        (fun j₁ j₂ hj ↦ (hB.2.1 hj).mono Set.inter_subset_right Set.inter_subset_right)
        (fun j ↦ (hmA _ (hA.1 i)).inter (hmB _ (hB.1 j))),
      ← Set.inter_iUnion, hB.2.2, Set.inter_univ]
  simp_rw [hinner]; exact sum_partition_real hmA hA

/-- Countable-state processes (even almost surely) cannot satisfy
`betaDep (rvSigma (X j)) (rvSigma (X k)) P = 1`. -/
theorem betaDep_rvSigma_lt_one_of_countable_ae {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] {X : ℤ → Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t))
    (hS : ∃ S : Set E, S.Countable ∧ ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω ∈ S) (j k : ℤ) :
    betaDep (rvSigma (X j)) (rvSigma (X k)) P < 1 := by
  classical
  rcases hS with ⟨S, hS_cnt, hS_ae⟩
  let T : Set (E × E) := S ×ˢ S; have hT_cnt : T.Countable := hS_cnt.prod hS_cnt
  let U : Set Ω := ⋃ p ∈ T, {ω | X j ω = p.1 ∧ X k ω = p.2}
  have hU_ae : ∀ᵐ ω ∂P, ω ∈ U := by
    filter_upwards [hS_ae j, hS_ae k] with ω hj hk
    exact Set.mem_biUnion (Set.mk_mem_prod hj hk) ⟨rfl, rfl⟩
  have hU_pos : 0 < P U := by
    have hUc : P Uᶜ = 0 := ae_iff.mp (hU_ae.mono fun ω hω ↦ hω)
    have hUm : MeasurableSet U := MeasurableSet.biUnion hT_cnt fun p _ ↦
      ((hX j) (measurableSet_singleton p.1)).inter ((hX k) (measurableSet_singleton p.2))
    have hadd := measure_add_measure_compl hUm (μ := P)
    rw [hUc, add_zero, measure_univ] at hadd; rw [hadd]; exact zero_lt_one
  have hex_pair : ∃ p ∈ T, 0 < P {ω | X j ω = p.1 ∧ X k ω = p.2} := by
    by_contra! hzero
    exact hU_pos.ne' ((measure_biUnion_null_iff hT_cnt).mpr fun p hp ↦
      le_antisymm (hzero p hp) bot_le)
  rcases hex_pair with ⟨⟨s₀, t₀⟩, _, hpair_pos⟩
  let A₀ : Set Ω := X j ⁻¹' {s₀}; let B₀ : Set Ω := X k ⁻¹' {t₀}
  have hAB_pos : 0 < P (A₀ ∩ B₀) :=
    (show A₀ ∩ B₀ = {ω | X j ω = s₀ ∧ X k ω = t₀} by ext ω; simp [A₀, B₀]) ▸ hpair_pos
  have hAB_ne : (A₀ ∩ B₀).Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, measure_empty] at hAB_pos; exact lt_irrefl 0 hAB_pos
  rcases hAB_ne with ⟨ω₀, hω₀A, hω₀B⟩
  have hs₀ : X j ω₀ = s₀ := Set.mem_singleton_iff.mp hω₀A
  have ht₀ : X k ω₀ = t₀ := Set.mem_singleton_iff.mp hω₀B
  let δ : ℝ := P.real (A₀ ∩ B₀)
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hAB_pos.ne' (measure_ne_top P _)
  have hδ_le1 : δ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  suffices hle : betaDep (rvSigma (X j)) (rvSigma (X k)) P ≤ 1 - δ ^ 2 by
    linarith [sq_pos_of_pos hδ_pos]
  rw [betaDep_le_iff (rvSigma_le (hX j)) (rvSigma_le (hX k))]
  intro I J hI hJ A B hA hB
  rcases Set.mem_iUnion.mp (hA.2.2 ▸ Set.mem_univ ω₀) with ⟨i₀, hi₀⟩
  rcases Set.mem_iUnion.mp (hB.2.2 ▸ Set.mem_univ ω₀) with ⟨l₀, hl₀⟩
  have hsubA : A₀ ⊆ A i₀ := fun ω hω ↦ by
    rcases hA.1 i₀ with ⟨S_A, _, hS_A⟩; rw [← hS_A] at hi₀ ⊢
    simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hω, hs₀] using hi₀
  have hsubB : B₀ ⊆ B l₀ := fun ω hω ↦ by
    rcases hB.1 l₀ with ⟨S_B, _, hS_B⟩; rw [← hS_B] at hl₀ ⊢
    simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hω, ht₀] using hl₀
  have hδ2_inter : δ ^ 2 ≤ P.real (A i₀ ∩ B l₀) :=
    (by nlinarith : δ ^ 2 ≤ δ).trans (measureReal_mono (Set.inter_subset_inter hsubA hsubB))
  have hδ2_mul : δ ^ 2 ≤ P.real (A i₀) * P.real (B l₀) := by
    have hδA : δ ≤ P.real (A i₀) := measureReal_mono (Set.inter_subset_left.trans hsubA)
    have hδB : δ ≤ P.real (B l₀) := measureReal_mono (Set.inter_subset_right.trans hsubB)
    nlinarith
  let f : Fin I × Fin J → ℝ :=
    fun p ↦ |P.real (A p.1 ∩ B p.2) - P.real (A p.1) * P.real (B p.2)|
  let g : Fin I × Fin J → ℝ :=
    fun p ↦ P.real (A p.1 ∩ B p.2) + P.real (A p.1) * P.real (B p.2)
  have hfg_p0 : f (i₀, l₀) ≤ g (i₀, l₀) - 2 * δ ^ 2 := by
    dsimp [f, g]; rw [abs_le]; constructor <;> linarith
  have hsum_fg : ∑ p : Fin I × Fin J, f p ≤ (∑ p : Fin I × Fin J, g p) - 2 * δ ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (i₀, l₀))
    have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (i₀, l₀))
    have hrest : ∑ p ∈ Finset.univ.erase (i₀, l₀), f p ≤
        ∑ p ∈ Finset.univ.erase (i₀, l₀), g p := Finset.sum_le_sum fun p _ ↦
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg measureReal_nonneg,
          abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)])
    linarith
  have hsum_g : ∑ p : Fin I × Fin J, g p = 2 := by
    rw [Fintype.sum_prod_type]; simp_rw [g, Finset.sum_add_distrib]
    rw [sum_inter_partition_real (rvSigma_le (hX j)) (rvSigma_le (hX k)) hA hB,
      ← Finset.sum_mul_sum, sum_partition_real (rvSigma_le (hX j)) hA,
      sum_partition_real (rvSigma_le (hX k)) hB]
    norm_num
  rw [show ∑ i, ∑ l, |P.real (A i ∩ B l) - P.real (A i) * P.real (B l)| =
      ∑ p : Fin I × Fin J, f p from (Fintype.sum_prod_type f).symm]
  linarith

/-- Any countable-state process satisfies `betaDep (rvSigma (X j)) (rvSigma (X k)) P < 1`. -/
theorem IsCountableState.betaDep_rvSigma_lt_one {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] {X : ℤ → Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t)) (hcnt : IsCountableState X)
    (j k : ℤ) :
    betaDep (rvSigma (X j)) (rvSigma (X k)) P < 1 :=
  let ⟨S, hS_cnt, hS_mem⟩ := hcnt
  betaDep_rvSigma_lt_one_of_countable_ae hX ⟨S, hS_cnt, fun t ↦ ae_of_all P (hS_mem t)⟩ j k

/-- A process `X : ℤ → Ω → E` is two-state if there exist `a b : E` such that every `X k ω`
equals `a` or `b`. -/
def IsTwoState {Ω E : Type*} (X : ℤ → Ω → E) : Prop :=
  ∃ a b : E, ∀ k : ℤ, ∀ ω : Ω, X k ω = a ∨ X k ω = b

/-- Definitional unfolding of `IsTwoState`. -/
lemma isTwoState_def {Ω E : Type*} (X : ℤ → Ω → E) :
    IsTwoState X ↔ ∃ a b : E, ∀ k : ℤ, ∀ ω : Ω, X k ω = a ∨ X k ω = b :=
  Iff.rfl

/-- Characterization of `IsTwoState`. -/
lemma isTwoState_iff {Ω E : Type*} {X : ℤ → Ω → E} :
    IsTwoState X ↔ ∃ a b : E, ∀ k : ℤ, ∀ ω : Ω, X k ω = a ∨ X k ω = b :=
  Iff.rfl

/-- Every two-state process is countable-state. -/
lemma IsTwoState.isCountableState {Ω E : Type*} {X : ℤ → Ω → E} (hX : IsTwoState X) :
    IsCountableState X := by
  rcases hX with ⟨a, b, hab⟩
  exact ⟨{a, b}, (Set.toFinite {a, b}).countable, fun k ω ↦ hab k ω⟩

end DefinitionsAndAPI

end Papers.arxiv_2210_00355
