module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Jerry Lin, Raul Astudillo, Peter I.
   Frazier, Eytan Bakshy, "Preference Exploration for Efficient Bayesian Optimization with
   Multiple Outcomes", arXiv:2203.11382 (v1), https://arxiv.org/abs/2203.11382. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11382.Defs
public import Papers.arxiv_2203_11382.GaussianEUBO
public import Papers.arxiv_2203_11382.ProbitRegret
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# One-Step Optimal Preference Exploration Under Noiseless Comparisons (Theorem 1)

This module proves Theorem 1 from Lin, Astudillo, Frazier, and Bakshy (`arXiv:2203.11382v1`):
- equivalence `argmax_valueOfInfo_eq_argmax_lookaheadValue` between the sets of maximizers of the
  one-step value of information `V_λ` and the one-step lookahead expected maximum utility `W_λ`,
- the upper bound `lookaheadValue_zero_le_eubo_of_maximizers` showing that for any query
  `(y₁, y₂)` and posterior-optimal actions `y₁_opt, y₂_opt ∈ 𝒮`,
  `W_0(y₁, y₂) ≤ EUBO_0(y₁_opt, y₂_opt)`,
- Theorem 1 (`theorem_1` and `theorem_1_euclidean`): under noiseless comparisons (`λ = 0`) and
  continuous Gaussian process mean `μg` and covariance `Kg` over a compact nonempty outcome set
  `𝒮`, the set of maximizers of `EUBO_0` over `𝒮 ×ˢ 𝒮` is nonempty and contained in the set of
  global maximizers of `V_0` over `Y × Y` (and over `ℝ^k × ℝ^k`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_11382.argmax_valueOfInfo_eq_argmax_lookaheadValue`: equality of the maximizer
  sets of `valueOfInfo` and `lookaheadValue`.
- `Papers.arxiv_2203_11382.lookaheadValue_zero_le_eubo_of_maximizers`: bound
  `W_0(y₁, y₂) ≤ EUBO_0(y₁_opt, y₂_opt)` via posterior-optimal decisions on `𝒮`.
- `Papers.arxiv_2203_11382.theorem_1`: Theorem 1 on compact nonempty sets `𝒮`.
- `Papers.arxiv_2203_11382.theorem_1_euclidean`: Theorem 1 on `EuclideanSpace ℝ (Fin k)`.

## Source correspondence

- `paper.tex` Section 4.1: Theorem 1.
- `sm.tex` Section 2.1 (, `\eqref{eq:thm1_equiv}`, `\eqref{eq:lemma}`): Proof of
  Theorem 1 and intermediate bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11382

open MeasureTheory ProbabilityTheory Set

section OptimalPE

variable {Ω Y : Type*} [MeasurableSpace Ω]

/-- Equivalence between maximizing the one-step value of information `V_λ` and maximizing the
one-step lookahead expected maximum utility `W_λ` (`sm.tex`, Section 2.1, `\eqref{eq:thm1_equiv}`):
since `sup_{y ∈ 𝒮} E[g(y)]` does not depend on `(y₁, y₂)`, both objectives share the exact same
maximizer set on every subset `S ⊆ Y × Y`. -/
theorem argmax_valueOfInfo_eq_argmax_lookaheadValue
    (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ) (𝒮 : Set Y) (S : Set (Y × Y)) :
    argmaxSet (fun p : Y × Y ↦ valueOfInfo P g lam 𝒮 p.1 p.2) S =
      argmaxSet (fun p : Y × Y ↦ lookaheadValue P g lam 𝒮 p.1 p.2) S := by
  ext p
  simp only [mem_argmaxSet_iff, IsMaxOn, IsMaxFilter, Filter.eventually_principal,
    valueOfInfo_def, sub_le_sub_iff_right]

private lemma measureReal_mul_condExpectedUtility_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (g : Y → Ω → ℝ) (y₁ y₂ : Y) (b : Bool) (y : Y) :
    (P.prod (gaussianReal 0 1)).real {ωz | probitResponse g 0 y₁ y₂ ωz = b} *
        condExpectedUtility P g 0 y₁ y₂ b y =
      ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = b},
        g y ωz.1 ∂(P.prod (gaussianReal 0 1)) := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  set E : Set (Ω × ℝ) := {ωz | probitResponse g 0 y₁ y₂ ωz = b}
  rw [condExpectedUtility_def]
  by_cases hE : P'.real E = 0
  · have hE0 : P' E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (x := P' E)).mp hE).resolve_right (measure_ne_top P' E)
    rw [hE, zero_mul, setIntegral_measure_zero _ hE0]
  · exact mul_inv_cancel_left₀ hE _

private lemma sSup_condExpectedUtility_eq_of_isMaxOn
    {P : Measure Ω} {g : Y → Ω → ℝ} {lam : ℝ} {𝒮 : Set Y} {y₁ y₂ y_opt : Y} {b : Bool}
    (hy_opt : y_opt ∈ 𝒮) (hmax : IsMaxOn (condExpectedUtility P g lam y₁ y₂ b) 𝒮 y_opt) :
    sSup ((condExpectedUtility P g lam y₁ y₂ b) '' 𝒮) =
      condExpectedUtility P g lam y₁ y₂ b y_opt := by
  have hne : 𝒮.Nonempty := ⟨y_opt, hy_opt⟩
  have hbdd : BddAbove ((condExpectedUtility P g lam y₁ y₂ b) '' 𝒮) := by
    refine ⟨condExpectedUtility P g lam y₁ y₂ b y_opt, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  refine le_antisymm ?_ (le_csSup hbdd (mem_image_of_mem _ hy_opt))
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

private lemma setIntegral_true_add_false_max_eq_eubo_zero_of_aestronglyMeasurable
    {P : Measure Ω} {g : Y → Ω → ℝ}
    {y₁ y₂ z₁ z₂ : Y}
    (hg₁ : AEStronglyMeasurable (g y₁) P) (hg₂ : AEStronglyMeasurable (g y₂) P)
    (hz₁ : Integrable (g z₁) P) (hz₂ : Integrable (g z₂) P) :
    (∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true},
        max (g z₁ ωz.1) (g z₂ ωz.1) ∂(P.prod (gaussianReal 0 1))) +
      (∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false},
        max (g z₁ ωz.1) (g z₂ ωz.1) ∂(P.prod (gaussianReal 0 1))) =
      eubo P g 0 z₁ z₂ := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  set f₁ : Ω → ℝ := hg₁.mk (g y₁)
  set f₂ : Ω → ℝ := hg₂.mk (g y₂)
  have hf₁_meas : Measurable f₁ := hg₁.stronglyMeasurable_mk.measurable
  have hf₂_meas : Measurable f₂ := hg₂.stronglyMeasurable_mk.measurable
  have hae₁ : (fun ωz : Ω × ℝ ↦ g y₁ ωz.1) =ᵐ[P'] (fun ωz ↦ f₁ ωz.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg₁.ae_eq_mk
  have hae₂ : (fun ωz : Ω × ℝ ↦ g y₂ ωz.1) =ᵐ[P'] (fun ωz ↦ f₂ ωz.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg₂.ae_eq_mk
  set E' : Set (Ω × ℝ) := {ωz | Real.sqrt 2 * 0 * ωz.2 ≤ f₁ ωz.1 - f₂ ωz.1}
  have hE'_meas : MeasurableSet E' :=
    measurableSet_le (measurable_const.mul measurable_snd)
      ((hf₁_meas.comp measurable_fst).sub (hf₂_meas.comp measurable_fst))
  have hE_true : {ωz | probitResponse g 0 y₁ y₂ ωz = true} =ᵐ[P'] E' := by
    filter_upwards [hae₁, hae₂] with ωz h₁ h₂
    simp only [mem_ofPred_eq, probitResponse_eq_true_iff, h₁, h₂, E']
  have hE_false : {ωz | probitResponse g 0 y₁ y₂ ωz = false} =ᵐ[P'] E'ᶜ := by
    filter_upwards [hae₁, hae₂] with ωz h₁ h₂
    simp only [mem_ofPred_eq, mem_compl_iff, probitResponse_eq_false_iff, not_le, h₁, h₂, E']
  have hmax : Integrable (fun ω ↦ max (g z₁ ω) (g z₂ ω)) P := hz₁.sup hz₂
  have hmax_int : Integrable (fun ωz : Ω × ℝ ↦ max (g z₁ ωz.1) (g z₂ ωz.1)) P' :=
    measurePreserving_fst.integrable_comp_of_integrable hmax
  have hmap : P'.map Prod.fst = P := by
    rw [← Measure.fst, Measure.fst_prod]
  have hmeas_max : AEStronglyMeasurable (fun ω ↦ max (g z₁ ω) (g z₂ ω)) (P'.map Prod.fst) := by
    rw [hmap]
    exact hmax.aestronglyMeasurable
  have hint_fst : ∫ ωz, max (g z₁ ωz.1) (g z₂ ωz.1) ∂P' = ∫ ω, max (g z₁ ω) (g z₂ ω) ∂P := by
    have h1 : ∫ ωz, max (g z₁ ωz.1) (g z₂ ωz.1) ∂P' =
        ∫ ω, max (g z₁ ω) (g z₂ ω) ∂(P'.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable hmeas_max).symm
    rwa [hmap] at h1
  rw [setIntegral_congr_set hE_true, setIntegral_congr_set hE_false,
    integral_add_compl hE'_meas hmax_int, hint_fst,
    eubo_zero_eq P hz₁.aestronglyMeasurable hz₂.aestronglyMeasurable]

/-- Key upper bound on the one-step lookahead value under noiseless comparisons
(`sm.tex`, Section 2.1, `\eqref{eq:lemma}`): for any candidate query `(y₁, y₂) : Y × Y` and
posterior-optimal actions `y₁_opt, y₂_opt ∈ 𝒮` maximizing `E[g(·) | (y₁, y₂, true)]` and
`E[g(·) | (y₁, y₂, false)]` over `𝒮`, we have `W_0(y₁, y₂) ≤ EUBO_0(y₁_opt, y₂_opt)`. -/
theorem lookaheadValue_zero_le_eubo_of_maximizers
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ}
    {𝒮 : Set Y} {y₁ y₂ y₁_opt y₂_opt : Y}
    (hy₁_opt : y₁_opt ∈ 𝒮) (hy₂_opt : y₂_opt ∈ 𝒮)
    (hmax₁ : IsMaxOn (condExpectedUtility P g 0 y₁ y₂ true) 𝒮 y₁_opt)
    (hmax₂ : IsMaxOn (condExpectedUtility P g 0 y₁ y₂ false) 𝒮 y₂_opt)
    (hg₁ : AEStronglyMeasurable (g y₁) P) (hg₂ : AEStronglyMeasurable (g y₂) P)
    (hy₁_opt_int : Integrable (g y₁_opt) P) (hy₂_opt_int : Integrable (g y₂_opt) P) :
    lookaheadValue P g 0 𝒮 y₁ y₂ ≤ eubo P g 0 y₁_opt y₂_opt := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  have hmax_int :
      Integrable (fun ωz : Ω × ℝ ↦ max (g y₁_opt ωz.1) (g y₂_opt ωz.1)) P' :=
    measurePreserving_fst.integrable_comp_of_integrable (hy₁_opt_int.sup hy₂_opt_int)
  have hle_true :
      ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true}, g y₁_opt ωz.1 ∂P' ≤
        ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true},
          max (g y₁_opt ωz.1) (g y₂_opt ωz.1) ∂P' := by
    refine setIntegral_mono_ae
      (measurePreserving_fst.integrable_comp_of_integrable hy₁_opt_int).integrableOn
      hmax_int.integrableOn
      (Filter.Eventually.of_forall fun ωz ↦ le_max_left _ _)
  have hle_false :
      ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false}, g y₂_opt ωz.1 ∂P' ≤
        ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false},
          max (g y₁_opt ωz.1) (g y₂_opt ωz.1) ∂P' := by
    refine setIntegral_mono_ae
      (measurePreserving_fst.integrable_comp_of_integrable hy₂_opt_int).integrableOn
      hmax_int.integrableOn
      (Filter.Eventually.of_forall fun ωz ↦ le_max_right _ _)
  rw [lookaheadValue_def, Fintype.sum_bool,
    sSup_condExpectedUtility_eq_of_isMaxOn hy₁_opt hmax₁,
    sSup_condExpectedUtility_eq_of_isMaxOn hy₂_opt hmax₂,
    measureReal_mul_condExpectedUtility_zero, measureReal_mul_condExpectedUtility_zero,
    ← setIntegral_true_add_false_max_eq_eubo_zero_of_aestronglyMeasurable
      hg₁ hg₂ hy₁_opt_int hy₂_opt_int]
  exact add_le_add hle_true hle_false

/-- Theorem 1 (, `paper.tex` Section 4.1, `sm.tex` Section 2.1): under noiseless
comparisons (`λ = 0`) and continuous Gaussian process mean `μg` and covariance `Kg` over a
compact nonempty outcome set `𝒮`, the set of maximizers of `EUBO_0` over `𝒮 ×ˢ 𝒮` is nonempty and
contained in the set of global maximizers of `V_0` over `Y × Y`. -/
theorem theorem_1 [TopologicalSpace Y]
    {P : Measure Ω} {g : Y → Ω → ℝ}
    {𝒮 : Set Y} (h𝒮 : IsCompact 𝒮) (h𝒮_ne : 𝒮.Nonempty)
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : Y × Y ↦ cov[g p.1, g p.2; P]) :
    (argmaxSet (fun p : Y × Y ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮)).Nonempty ∧
    argmaxSet (fun p : Y × Y ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮) ⊆
      argmaxSet (fun p : Y × Y ↦ valueOfInfo P g 0 𝒮 p.1 p.2) Set.univ := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have heubo_cont : Continuous fun p : Y × Y ↦ eubo P g 0 p.1 p.2 :=
    continuous_eubo_zero_of_isGaussianProcess hg_meas hGP hμ hK
  refine ⟨?_, ?_⟩
  · rcases (h𝒮.prod h𝒮).exists_isMaxOn (h𝒮_ne.prod h𝒮_ne) heubo_cont.continuousOn with
      ⟨p_star, hp_mem, hp_max⟩
    exact ⟨p_star, mem_argmaxSet_iff.mpr ⟨hp_mem, hp_max⟩⟩
  · rw [argmax_valueOfInfo_eq_argmax_lookaheadValue]
    intro p hp
    rw [mem_argmaxSet_iff, mem_prod] at hp
    rcases hp with ⟨⟨hp₁, hp₂⟩, hp_max⟩
    refine mem_argmaxSet_iff.mpr ⟨mem_univ p, fun q _ ↦ ?_⟩
    have hcont_true : Continuous (condExpectedUtility P g 0 q.1 q.2 true) :=
      continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK 0 q.1 q.2 true
    have hcont_false : Continuous (condExpectedUtility P g 0 q.1 q.2 false) :=
      continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK 0 q.1 q.2 false
    rcases h𝒮.exists_isMaxOn h𝒮_ne hcont_true.continuousOn with ⟨q₁_opt, hq₁_mem, hq₁_max⟩
    rcases h𝒮.exists_isMaxOn h𝒮_ne hcont_false.continuousOn with ⟨q₂_opt, hq₂_mem, hq₂_max⟩
    have hstep1 : lookaheadValue P g 0 𝒮 q.1 q.2 ≤ eubo P g 0 q₁_opt q₂_opt :=
      lookaheadValue_zero_le_eubo_of_maximizers hq₁_mem hq₂_mem hq₁_max hq₂_max
        (hg_meas q.1).aestronglyMeasurable (hg_meas q.2).aestronglyMeasurable
        (hGP.hasGaussianLaw_eval q₁_opt).integrable (hGP.hasGaussianLaw_eval q₂_opt).integrable
    have hstep2 : eubo P g 0 q₁_opt q₂_opt ≤ eubo P g 0 p.1 p.2 :=
      hp_max (mk_mem_prod hq₁_mem hq₂_mem)
    have hp_cont_true : Continuous (condExpectedUtility P g 0 p.1 p.2 true) :=
      continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK 0 p.1 p.2 true
    have hp_cont_false : Continuous (condExpectedUtility P g 0 p.1 p.2 false) :=
      continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK 0 p.1 p.2 false
    have hstep3 : eubo P g 0 p.1 p.2 ≤ lookaheadValue P g 0 𝒮 p.1 p.2 :=
      eubo_le_lookaheadValue hp₁ hp₂
        (hGP.hasGaussianLaw_eval p.1).integrable (hGP.hasGaussianLaw_eval p.2).integrable
        (h𝒮.bddAbove_image hp_cont_true.continuousOn)
        (h𝒮.bddAbove_image hp_cont_false.continuousOn)
    exact (hstep1.trans hstep2).trans hstep3

/-- Specialization of Theorem 1 to compact nonempty outcome sets `𝒮 ⊆ ℝ^k`. -/
theorem theorem_1_euclidean {k : ℕ}
    {P : Measure Ω} {g : EuclideanSpace ℝ (Fin k) → Ω → ℝ}
    {𝒮 : Set (EuclideanSpace ℝ (Fin k))} (h𝒮 : IsCompact 𝒮) (h𝒮_ne : 𝒮.Nonempty)
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      cov[g p.1, g p.2; P]) :
    (argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮)).Nonempty ∧
    argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮) ⊆
      argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        valueOfInfo P g 0 𝒮 p.1 p.2) Set.univ :=
  theorem_1 h𝒮 h𝒮_ne hg_meas hGP hμ hK

end OptimalPE

end Papers.arxiv_2203_11382
