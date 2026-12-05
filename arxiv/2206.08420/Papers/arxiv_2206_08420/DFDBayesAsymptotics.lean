module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.DiscreteFisherDivergence
public import Papers.arxiv_2206_08420.GeneralisedBvM
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# DFD-Bayes Asymptotics, Invariances, and Limitations

Formalizes the DFD-Bayes posterior (`def: dksd-bayes`, `eq: DFD posterior`), its population and
empirical loss equivalence (`eq: our fn`), normalizing-constant, prior-rescaling, and
order-isomorphism invariances (Section 3.2 remarks), finite-domain count aggregation (`rem: cost`),
Standing Assumption 2 (`asmp:standing`) and derivative assumption (`asmp:derivative`), verification
of C1, C2, C4 (`supplement_text.tex:387-464`), well-specified uniqueness (`main_text.tex:264`),
Theorem 1 (`thm_bvm` and `thm_bvm_of_eq`) via `GeneralisedBvM.asmp_general_bvm`, and mixture
proportion insensitivity (`sec:limitation`, `main_text.tex:372-382`) under standard Lean
axioms for `arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

universe u v

/-! ### DFD-Bayes Posterior and Losses (`def: dksd-bayes`, `eq: DFD posterior`, `eq: our fn`) -/

section DFDBayesDefs

variable {d : ℕ} {S : Fin d → Type u} [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- DFD-Bayes generalised posterior measure (`def: dksd-bayes`, `eq: DFD posterior`):
$\pi_n^D(\mathrm{d}\theta) \propto \exp(-\beta n L_n(\theta))\,\psi_0(\mathrm{d}\theta)$. -/
noncomputable def dfdBayesPosterior {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) : Measure E :=
  gibbsPosterior ψ₀ (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) data n)

/-- Unfolding equation for `dfdBayesPosterior`. -/
theorem dfdBayesPosterior_def {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesPosterior ψ₀ pModel data n β =
      gibbsPosterior ψ₀ (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) data n) := by rfl

/-- Evaluation of `dfdBayesPosterior` on a measurable set. -/
theorem dfdBayesPosterior_apply {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    dfdBayesPosterior ψ₀ pModel data n β s = ∫⁻ θ in s, ENNReal.ofReal
      (gibbsDensity ψ₀ (fun ϑ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel ϑ) data n) θ) ∂ψ₀ :=
  gibbsPosterior_apply ψ₀ _ hs

/-- Density of `dfdBayesPosterior` with respect to the prior measure `ψ₀`. -/
noncomputable def dfdBayesDensity {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) (θ : E) : ℝ :=
  gibbsDensity ψ₀ (fun ϑ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel ϑ) data n) θ

/-- Unfolding equation for `dfdBayesDensity`. -/
theorem dfdBayesDensity_def {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesDensity ψ₀ pModel data n β =
      gibbsDensity ψ₀ (fun ϑ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel ϑ) data n) := by rfl

/-- Pointwise evaluation of `dfdBayesDensity`. -/
@[simp] theorem dfdBayesDensity_apply {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) (θ : E) :
    dfdBayesDensity ψ₀ pModel data n β θ =
      (gibbsPartition ψ₀ (fun ϑ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel ϑ) data n))⁻¹ *
        Real.exp (-(β * (n : ℝ) * empiricalDFDLoss (pModel θ) data n)) :=
  gibbsDensity_apply ψ₀ _ θ

/-- Shifting `empiricalDFDLoss` by any `θ`-independent constant `c` leaves `dfdBayesPosterior`
invariant (`weightedGibbsPosterior_add_const`). -/
theorem dfdBayesPosterior_add_const {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β c : ℝ) :
    gibbsPosterior ψ₀ (fun θ ↦ β * (n : ℝ) * (empiricalDFDLoss (pModel θ) data n + c)) =
      dfdBayesPosterior ψ₀ pModel data n β := by
  rw [dfdBayesPosterior_def, gibbsPosterior_def, gibbsPosterior_def,
    show (fun θ ↦ β * (n : ℝ) * (empiricalDFDLoss (pModel θ) data n + c)) =
      fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) data n + β * (n : ℝ) * c from
      funext fun _ ↦ by ring]
  exact weightedGibbsPosterior_add_const ψ₀ (fun _ ↦ 1) _ (β * (n : ℝ) * c)

/-- Pointwise DFD loss contribution $R(\bm{x}, \theta)$ (`supplement_text.tex:392`). -/
noncomputable def dfdLossPointwise {E : Type*} (pModel : E → X S → ℝ) (θ : E) (x : X S) : ℝ :=
  empiricalDFDIntegrand (pModel θ) x

/-- Unfolding equation for `dfdLossPointwise`. -/
theorem dfdLossPointwise_def {E : Type*} (pModel : E → X S → ℝ) :
    (dfdLossPointwise pModel : E → X S → ℝ) =
      fun θ x ↦ empiricalDFDIntegrand (pModel θ) x := by rfl

/-- Pointwise evaluation of `dfdLossPointwise`. -/
@[simp] theorem dfdLossPointwise_apply {E : Type*} (pModel : E → X S → ℝ) (θ : E) (x : X S) :
    dfdLossPointwise pModel θ x = empiricalDFDIntegrand (pModel θ) x := by rfl

/-- Population DFD loss $D(\theta) = \mathbb{E}_{X \sim p}[R(X, \theta)]$
(`supplement_text.tex:394`). -/
noncomputable def dfdPopLoss {E : Type*} (pModel : E → X S → ℝ) (p : X S → ℝ) (θ : E) : ℝ :=
  ∑' x : X S, p x * dfdLossPointwise pModel θ x

/-- Unfolding equation for `dfdPopLoss`. -/
theorem dfdPopLoss_def {E : Type*} (pModel : E → X S → ℝ) (p : X S → ℝ) :
    dfdPopLoss pModel p = fun θ ↦ ∑' x : X S, p x * dfdLossPointwise pModel θ x := by rfl

/-- Pointwise evaluation of `dfdPopLoss`. -/
@[simp] theorem dfdPopLoss_apply {E : Type*} (pModel : E → X S → ℝ) (p : X S → ℝ) (θ : E) :
    dfdPopLoss pModel p θ = ∑' x : X S, p x * dfdLossPointwise pModel θ x := by rfl

/-- Bridge from `discreteFisherDiv (pModel θ) p` to `dfdPopLoss pModel p θ` plus the
$\theta$-independent Fisher energy of $p$. -/
theorem discreteFisherDiv_eq_dfdPopLoss_add {E : Type*} {pModel : E → X S → ℝ} {p : X S → ℝ}
    {θ : E} (hpθ : ∀ x, pModel θ x ≠ 0) (hp : IsPosProbDist p)
    (hpθL2 : InL2Vec p (scoreRatio (pModel θ))) (hpL2 : InL2Vec p (scoreRatio p)) :
    discreteFisherDiv (pModel θ) p =
      dfdPopLoss pModel p θ + ∑' x : X S, p x * ∑ i : Fin d, scoreRatio p x i ^ 2 := by
  simpa only [dfdPopLoss_apply, dfdLossPointwise_apply] using
    discreteFisherDiv_eq_tsum_empiricalDFDIntegrand_add hpθ hp hpθL2 hpL2

/-- Expression of `dfdPopLoss` as `discreteFisherDiv` minus the $\theta$-independent score
energy of $p$. -/
theorem dfdPopLoss_eq_discreteFisherDiv_sub {E : Type*} {pModel : E → X S → ℝ} {p : X S → ℝ}
    {θ : E} (hpθ : ∀ x, pModel θ x ≠ 0) (hp : IsPosProbDist p)
    (hpθL2 : InL2Vec p (scoreRatio (pModel θ))) (hpL2 : InL2Vec p (scoreRatio p)) :
    dfdPopLoss pModel p θ =
      discreteFisherDiv (pModel θ) p - ∑' x : X S, p x * ∑ i : Fin d, scoreRatio p x i ^ 2 := by
  linarith [discreteFisherDiv_eq_dfdPopLoss_add hpθ hp hpθL2 hpL2]

/-- Bochner integral representation of `dfdPopLoss` with respect to `posProbMeasure p`. -/
theorem dfdPopLoss_eq_integral [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {E : Type*} {pModel : E → X S → ℝ} {p : X S → ℝ}
    (hp : ∀ x, 0 ≤ p x) {θ : E}
    (hint : Integrable (dfdLossPointwise pModel θ) (posProbMeasure p)) :
    dfdPopLoss pModel p θ = ∫ x : X S, dfdLossPointwise pModel θ x ∂posProbMeasure p := by
  rw [dfdPopLoss_apply, integral_posProbMeasure_eq_tsum hp hint]
  exact tsum_congr fun _ ↦ (smul_eq_mul _ _).symm

end DFDBayesDefs

/-! ### Standing and Derivative Assumptions (`asmp:standing`, `asmp:derivative`) -/

section Assumptions

variable {d : ℕ} {S : Fin d → Type u} [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Standing Assumption 2 (`asmp:standing`): mutually independent samples from positive probability
distribution `p` with finite second moments of score ratios for both `p` and `pModel θ`
($\theta \in \Theta$). -/
def HasStandingAssumptions [MeasurableSpace (X S)] {E Ω : Type*} [MeasurableSpace Ω]
    (p : X S → ℝ) (pModel : E → X S → ℝ) (Θ : Set E) (P : Measure Ω)
    (Xsamp : ℕ → Ω → X S) : Prop :=
  IsPosProbDist p ∧ InL2Vec p (scoreRatio p) ∧
    (∀ θ ∈ Θ, IsPosProbDist (pModel θ) ∧ InL2Vec p (scoreRatio (pModel θ))) ∧
    (∀ i, HasLaw (Xsamp i) (posProbMeasure p) P) ∧ iIndepFun Xsamp P

/-- Unfolding equation for `HasStandingAssumptions`. -/
theorem hasStandingAssumptions_def [MeasurableSpace (X S)] {E Ω : Type*} [MeasurableSpace Ω] :
    (HasStandingAssumptions (S := S) (E := E) (Ω := Ω)) =
      fun p pModel Θ P Xsamp ↦ IsPosProbDist p ∧ InL2Vec p (scoreRatio p) ∧
        (∀ θ ∈ Θ, IsPosProbDist (pModel θ) ∧ InL2Vec p (scoreRatio (pModel θ))) ∧
        (∀ i, HasLaw (Xsamp i) (posProbMeasure p) P) ∧ iIndepFun Xsamp P := by rfl

/-- Characterization of `HasStandingAssumptions`. -/
theorem hasStandingAssumptions_iff [MeasurableSpace (X S)] {E Ω : Type*}
    [MeasurableSpace Ω] (p : X S → ℝ) (pModel : E → X S → ℝ) (Θ : Set E) (P : Measure Ω)
    (Xsamp : ℕ → Ω → X S) :
    HasStandingAssumptions p pModel Θ P Xsamp ↔
      IsPosProbDist p ∧ InL2Vec p (scoreRatio p) ∧
        (∀ θ ∈ Θ, IsPosProbDist (pModel θ) ∧ InL2Vec p (scoreRatio (pModel θ))) ∧
        (∀ i, HasLaw (Xsamp i) (posProbMeasure p) P) ∧ iIndepFun Xsamp P := by rfl

/-- Under `HasStandingAssumptions`, `P` is a probability measure (`P Set.univ = 1`). -/
theorem isProbabilityMeasure_of_hasStandingAssumptions [MeasurableSpace (X S)]
    [MeasurableSingletonClass (X S)] {E Ω : Type*} [MeasurableSpace Ω] {p : X S → ℝ}
    {pModel : E → X S → ℝ} {Θ : Set E} {P : Measure Ω} {Xsamp : ℕ → Ω → X S}
    (h : HasStandingAssumptions p pModel Θ P Xsamp) : IsProbabilityMeasure P :=
  have : IsProbabilityMeasure (posProbMeasure p) := isProbabilityMeasure_posProbMeasure h.1
  (h.2.2.2.1 0).isProbabilityMeasure

/-- Backward model ratio $r_{j-}(\bm{x}, \theta) = p_\theta(\bm{x}^{j-}) / p_\theta(\bm{x})$
(`supplement_text.tex:389`). -/
noncomputable def rMinus {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) (θ : E) : ℝ :=
  extZero (pModel θ) (coordMinus j (embedX x)) / pModel θ x

/-- Unfolding equation for `rMinus`. -/
theorem rMinus_def {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) :
    rMinus pModel j x =
      fun θ ↦ extZero (pModel θ) (coordMinus j (embedX x)) / pModel θ x := by rfl

/-- Pointwise evaluation of `rMinus`. -/
@[simp] theorem rMinus_apply {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) (θ : E) :
    rMinus pModel j x θ = extZero (pModel θ) (coordMinus j (embedX x)) / pModel θ x := by rfl

/-- Forward model ratio $r_{j+}(\bm{x}, \theta) = p_\theta(\bm{x}) / p_\theta(\bm{x}^{j+})$
(`supplement_text.tex:389`). -/
noncomputable def rPlus {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) (θ : E) : ℝ :=
  pModel θ x / pModel θ (coordPlusX j x)

/-- Unfolding equation for `rPlus`. -/
theorem rPlus_def {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) :
    rPlus pModel j x = fun θ ↦ pModel θ x / pModel θ (coordPlusX j x) := by rfl

/-- Pointwise evaluation of `rPlus`. -/
@[simp] theorem rPlus_apply {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S) (θ : E) :
    rPlus pModel j x θ = pModel θ x / pModel θ (coordPlusX j x) := by rfl

/-- Forward shift identity $r_{j+}(\bm{x}, \theta) = r_{j-}(\bm{x}^{j+}, \theta)$. -/
theorem rPlus_eq_rMinus_coordPlusX {E : Type*} (pModel : E → X S → ℝ) (j : Fin d) (x : X S)
    (θ : E) : rPlus pModel j x θ = rMinus pModel j (coordPlusX j x) θ := by
  rw [rPlus_apply, rMinus_apply, coordMinus_embedX_coordPlusX, extZero_embedX]

/-- Decomposition of `dfdLossPointwise` in terms of `rPlus` and `rMinus`
(`supplement_text.tex:392`). -/
theorem dfdLossPointwise_eq_sum_rPlus_rMinus {E : Type*} (pModel : E → X S → ℝ) (θ : E)
    (x : X S) :
    dfdLossPointwise pModel θ x =
      ∑ j : Fin d, (1 - 2 * rPlus pModel j x θ + rMinus pModel j x θ ^ 2) := by
  simp [dfdLossPointwise_apply, empiricalDFDIntegrand_apply, rPlus_apply, rMinus_apply]

/-- Derivative and integrable envelope assumption (`asmp:derivative`, `main_text.tex:269-275`). -/
def HasDerivativeAssumption [MeasurableSpace (X S)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : X S → ℝ) (pModel : E → X S → ℝ) (U : Set E) : Prop :=
  (∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U) ∧
  (∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) ∧
  (∀ j : Fin d, ∀ s : Fin 3,
    (∃ M1 : X S → ℝ, Integrable M1 (posProbMeasure p) ∧
      ∀ x, ∀ θ ∈ U, ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rPlus pModel j x ϑ) θ‖ ≤ M1 x) ∧
    (∃ M2 : X S → ℝ, Integrable M2 (posProbMeasure p) ∧ ∀ x, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rMinus pModel j x ϑ ^ 2) θ‖ ≤ M2 x))

/-- Unfolding equation for `HasDerivativeAssumption`. -/
theorem hasDerivativeAssumption_def [MeasurableSpace (X S)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    (HasDerivativeAssumption (S := S) (E := E)) = fun p pModel U ↦
      (∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U) ∧
      (∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) ∧
      (∀ j : Fin d, ∀ s : Fin 3,
        (∃ M1 : X S → ℝ, Integrable M1 (posProbMeasure p) ∧ ∀ x, ∀ θ ∈ U,
          ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rPlus pModel j x ϑ) θ‖ ≤ M1 x) ∧
        (∃ M2 : X S → ℝ, Integrable M2 (posProbMeasure p) ∧ ∀ x, ∀ θ ∈ U,
          ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rMinus pModel j x ϑ ^ 2) θ‖ ≤ M2 x)) := by rfl

/-- Characterization of `HasDerivativeAssumption`. -/
@[simp] theorem hasDerivativeAssumption_iff [MeasurableSpace (X S)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : X S → ℝ) (pModel : E → X S → ℝ) (U : Set E) :
    HasDerivativeAssumption p pModel U ↔
      (∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U) ∧
      (∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) ∧
      (∀ j : Fin d, ∀ s : Fin 3,
        (∃ M1 : X S → ℝ, Integrable M1 (posProbMeasure p) ∧ ∀ x, ∀ θ ∈ U,
          ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rPlus pModel j x ϑ) θ‖ ≤ M1 x) ∧
        (∃ M2 : X S → ℝ, Integrable M2 (posProbMeasure p) ∧ ∀ x, ∀ θ ∈ U,
          ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ rMinus pModel j x ϑ ^ 2) θ‖ ≤ M2 x)) := by rfl

/-- Smoothness `ContDiffOn ℝ 3` of `rPlus pModel j x` on `U`. -/
theorem rPlus_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pModel : E → X S → ℝ} {U : Set E} (h_cd : ∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U)
    (h_pos : ∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) (j : Fin d) (x : X S) :
    ContDiffOn ℝ 3 (fun ϑ ↦ rPlus pModel j x ϑ) U :=
  (h_cd x).div (h_cd (coordPlusX j x)) fun θ hθ ↦ (h_pos _ θ hθ).ne'

/-- Smoothness `ContDiffOn ℝ 3` of `rMinus pModel j x` on `U`. -/
theorem rMinus_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pModel : E → X S → ℝ} {U : Set E} (h_cd : ∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U)
    (h_pos : ∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) (j : Fin d) (x : X S) :
    ContDiffOn ℝ 3 (fun ϑ ↦ rMinus pModel j x ϑ) U := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · exact ((h_cd fun i ↦ (coordMinus j (embedX x) i).get (h i)).congr fun _ _ ↦ by
      simp [extZero_def, h]).div (h_cd x) fun θ hθ ↦ (h_pos x θ hθ).ne'
  · exact ((contDiffOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp [extZero_def, h]).div
      (h_cd x) fun θ hθ ↦ (h_pos x θ hθ).ne'

/-- Smoothness `ContDiffOn ℝ 3` of `rMinus pModel j x ϑ ^ 2` on `U`. -/
theorem rMinus_sq_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pModel : E → X S → ℝ} {U : Set E} (h_cd : ∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U)
    (h_pos : ∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) (j : Fin d) (x : X S) :
    ContDiffOn ℝ 3 (fun ϑ ↦ rMinus pModel j x ϑ ^ 2) U :=
  (rMinus_contDiffOn h_cd h_pos j x).pow 2

/-- Smoothness `ContDiffOn ℝ 3` of `dfdLossPointwise pModel · x` on `U`. -/
theorem dfdLossPointwise_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pModel : E → X S → ℝ} {U : Set E} (h_cd : ∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ pModel θ x) U)
    (h_pos : ∀ x : X S, ∀ θ ∈ U, 0 < pModel θ x) (x : X S) :
    ContDiffOn ℝ 3 (fun ϑ ↦ dfdLossPointwise pModel ϑ x) U :=
  (ContDiffOn.sum fun j _ ↦ (contDiffOn_const.sub ((rPlus_contDiffOn h_cd h_pos j x).const_smul
    (2 : ℝ))).add (rMinus_sq_contDiffOn h_cd h_pos j x)).congr
    fun ϑ _ ↦ dfdLossPointwise_eq_sum_rPlus_rMinus pModel ϑ x

/-- Integrability of `dfdLossPointwise pModel θ` against `posProbMeasure p`
(`supplement_text.tex:403-412`). -/
theorem dfdLossPointwise_integrable [MeasurableSpace (X S)] [Countable (X S)]
    [MeasurableSingletonClass (X S)] {E : Type*} {pModel : E → X S → ℝ} {p : X S → ℝ}
    (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p)) {θ : E}
    (hpθ : IsPosProbDist (pModel θ)) (hpθL2 : InL2Vec p (scoreRatio (pModel θ))) :
    Integrable (dfdLossPointwise pModel θ) (posProbMeasure p) := by
  rw [integrable_posProbMeasure_iff hp.nonneg]
  have hemp : Summable (fun x : X S ↦ p x * dfdLossPointwise pModel θ x) :=
    (((inL2Vec_iff_summable_sum hp.nonneg (scoreRatio (pModel θ))).mp hpθL2).add
      ((summable_q_mul_fwdDiv_scoreRatio hp hpθL2 hpL2).mul_left 2)).congr fun x ↦ by
        rw [dfdLossPointwise_apply,
          empiricalDFDIntegrand_eq (hpθ.ne_zero x) (fun i ↦ hpθ.ne_zero (coordPlusX i x))]; ring
  exact hemp.abs.congr fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg x)]

/-- Integrable dominating envelope for `iteratedFDeriv ℝ (s.val + 1)` (`s : Fin 3`) of
`dfdLossPointwise pModel · x` on an open set `U` under `HasDerivativeAssumption`. -/
theorem exists_integrable_norm_iteratedFDeriv_dfdLossPointwise [MeasurableSpace (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ}
    {pModel : E → X S → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hDeriv : HasDerivativeAssumption p pModel U) (s : Fin 3) :
    ∃ G : X S → ℝ, Integrable G (posProbMeasure p) ∧ (∀ x, 0 ≤ G x) ∧ ∀ x : X S, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θ‖ ≤ G x := by
  choose M1 hM1 using fun j : Fin d ↦ (hDeriv.2.2 j s).1
  choose M2 hM2 using fun j : Fin d ↦ (hDeriv.2.2 j s).2
  refine ⟨fun x ↦ ∑ j : Fin d, (2 * |M1 j x| + |M2 j x|),
    integrable_finsetSum Finset.univ fun j _ ↦ ((hM1 j).1.abs.const_mul 2).add (hM2 j).1.abs,
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun x θ hθ ↦ ?_⟩
  have hs : ((s.val + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : s.val + 1 ≤ 3)
  have h1 j :=
    ((rPlus_contDiffOn hDeriv.1 hDeriv.2.1 j x).contDiffAt (hU_open.mem_nhds hθ)).of_le hs
  have h2 j :=
    ((rMinus_sq_contDiffOn hDeriv.1 hDeriv.2.1 j x).contDiffAt (hU_open.mem_nhds hθ)).of_le hs
  rw [show (fun ϑ ↦ dfdLossPointwise pModel ϑ x) = fun ϑ ↦ ∑ j : Fin d,
      ((1 : ℝ) + (-(2 : ℝ)) • rPlus pModel j x ϑ + rMinus pModel j x ϑ ^ 2) from funext fun ϑ ↦
      (dfdLossPointwise_eq_sum_rPlus_rMinus pModel ϑ x).trans
        (Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring),
    iteratedFDeriv_fun_sum_apply fun j _ ↦
      (contDiffAt_const.add ((h1 j).const_smul (-(2 : ℝ)))).add (h2 j)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [fun_iteratedFDeriv_add_apply (contDiffAt_const.add ((h1 j).const_smul (-(2 : ℝ)))) (h2 j),
    fun_iteratedFDeriv_add_apply contDiffAt_const ((h1 j).const_smul (-(2 : ℝ))),
    show iteratedFDeriv ℝ (s.val + 1) (fun _ : E ↦ (1 : ℝ)) θ = 0 from by
      rw [iteratedFDeriv_const_of_ne (by omega : s.val + 1 ≠ 0) (1 : ℝ)]; rfl,
    zero_add, iteratedFDeriv_const_smul_apply' (h1 j)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (((hM2 j).2 x θ hθ).trans (le_abs_self _)))
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (((hM1 j).2 x θ hθ).trans (le_abs_self _)) (by norm_num)

/-- Integrable dominating envelope for `‖fderiv ℝ (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θ‖`
on open `U`. -/
theorem exists_integrable_norm_fderiv_dfdLossPointwise [MeasurableSpace (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ}
    {pModel : E → X S → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hDeriv : HasDerivativeAssumption p pModel U) :
    ∃ G : X S → ℝ, Integrable G (posProbMeasure p) ∧ (∀ x, 0 ≤ G x) ∧
      ∀ x : X S, ∀ θ ∈ U, ‖fderiv ℝ (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θ‖ ≤ G x :=
  let ⟨G, hG⟩ := exists_integrable_norm_iteratedFDeriv_dfdLossPointwise hU_open hDeriv 0
  ⟨G, hG.1, hG.2.1, fun x θ hθ ↦ by
    simpa [Fin.val_zero, zero_add, norm_iteratedFDeriv_one] using hG.2.2 x θ hθ⟩

/-- Integrable dominating envelope for `‖iteratedFDeriv ℝ 2 (dfdLossPointwise pModel · x) θ‖`
on open `U`. -/
theorem exists_integrable_norm_iteratedFDeriv_two_dfdLossPointwise [MeasurableSpace (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ}
    {pModel : E → X S → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hDeriv : HasDerivativeAssumption p pModel U) :
    ∃ G : X S → ℝ, Integrable G (posProbMeasure p) ∧ (∀ x, 0 ≤ G x) ∧ ∀ x : X S, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ 2 (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θ‖ ≤ G x := by
  simpa using exists_integrable_norm_iteratedFDeriv_dfdLossPointwise hU_open hDeriv 1

/-- Integrable dominating envelope for `‖iteratedFDeriv ℝ 3 (dfdLossPointwise pModel · x) θ‖`
on open `U`. -/
theorem exists_integrable_norm_iteratedFDeriv_three_dfdLossPointwise [MeasurableSpace (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ}
    {pModel : E → X S → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hDeriv : HasDerivativeAssumption p pModel U) :
    ∃ G : X S → ℝ, Integrable G (posProbMeasure p) ∧ (∀ x, 0 ≤ G x) ∧ ∀ x : X S, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ 3 (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θ‖ ≤ G x := by
  simpa using exists_integrable_norm_iteratedFDeriv_dfdLossPointwise hU_open hDeriv 2

end Assumptions

/-! ### Verification of C1, C2, and C4 (`supplement_text.tex:387-464`) -/

section ConditionsC1C2C4

variable {d : ℕ} {S : Fin d → Type u} [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
variable [MeasurableSpace (X S)] [Countable (X S)] [MeasurableSingletonClass (X S)]

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma strong_law_ae_posProbMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : X S → ℝ} {Xsamp : ℕ → Ω → X S} (hLaw : ∀ i, HasLaw (Xsamp i) (posProbMeasure p) P)
    (hIndep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Xsamp)) {f : X S → ℝ}
    (hf : Integrable f (posProbMeasure p)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (Xsamp k ω))
      atTop (𝓝 (∫ x, f x ∂posProbMeasure p)) := by
  have hm : Measurable f := measurable_of_countable f
  have hs := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ f (Xsamp k ω))
    ((hLaw 0).integrable_comp hf) (fun i j hij ↦ (hIndep hij).comp hm hm)
    fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp hm
  rw [show (∫ x, f (Xsamp 0 x) ∂P) = ∫ x, f x ∂posProbMeasure p from
    (hLaw 0).integral_comp hm.aestronglyMeasurable] at hs
  exact hs.mono fun _ hω ↦ hω.congr fun _ ↦ by simp [div_eq_inv_mul]

/-- **Condition C1** (`supplement_text.tex:399-412`): for each `θ ∈ Θ`, the empirical DFD loss
converges almost surely to the population DFD loss `dfdPopLoss pModel p θ`. -/
theorem dfdLoss_tendsto_ae {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : X S → ℝ} {pModel : E → X S → ℝ} {Θ : Set E} {Xsamp : ℕ → Ω → X S}
    (hStand : HasStandingAssumptions p pModel Θ P Xsamp) {θ : E} (hθ : θ ∈ Θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
      atTop (𝓝 (dfdPopLoss pModel p θ)) :=
  let hpθ := hStand.2.2.1 θ hθ
  let hint := dfdLossPointwise_integrable hStand.1 hStand.2.1 hpθ.1 hpθ.2
  (strong_law_ae_posProbMeasure hStand.2.2.2.1
    (fun _ _ hij ↦ hStand.2.2.2.2.indepFun hij) hint).mono fun _ hω ↦
    (dfdPopLoss_eq_integral hStand.1.nonneg hint).symm ▸ hω.congr fun _ ↦ by
      simp [empiricalDFDLoss_apply]

/-- **Condition C2** (`supplement_text.tex:416-440`): for every `ω` and `n`, `empiricalDFDLoss`
is `ContDiffOn ℝ 3` on `U`, and for each `s : Fin 3`, `‖iteratedFDeriv ℝ (s.val + 1) ... θ‖`
is almost surely eventually uniformly bounded on `U`. -/
theorem dfdLoss_contDiffOn_and_bound {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {P : Measure Ω} {p : X S → ℝ} {pModel : E → X S → ℝ} {Θ U : Set E}
    {Xsamp : ℕ → Ω → X S} (hStand : HasStandingAssumptions p pModel Θ P Xsamp)
    (hDeriv : HasDerivativeAssumption p pModel U) (hU_open : IsOpen U) :
    (∀ ω (n : ℕ), ContDiffOn ℝ 3 (fun θ ↦ empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n) U) ∧
    (∀ s : Fin 3, ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ (s.val + 1)
      (fun ϑ ↦ empiricalDFDLoss (pModel ϑ) (fun k ↦ Xsamp k ω) n) θ‖ ≤ M) := by
  have hfn ω (n : ℕ) : (fun θ ↦ empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n) = fun θ ↦
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, dfdLossPointwise pModel θ (Xsamp k ω) :=
    funext fun _ ↦ by simp [empiricalDFDLoss_apply, dfdLossPointwise_apply]
  refine ⟨fun ω n ↦ hfn ω n ▸ (ContDiffOn.sum fun _ _ ↦
    dfdLossPointwise_contDiffOn hDeriv.1 hDeriv.2.1 _).const_smul _, fun s ↦ ?_⟩
  obtain ⟨G, hG_int, _, hG_bd⟩ :=
    exists_integrable_norm_iteratedFDeriv_dfdLossPointwise hU_open hDeriv s
  refine (strong_law_ae_posProbMeasure hStand.2.2.2.1
    (fun _ _ hij ↦ hStand.2.2.2.2.indepFun hij) hG_int).mono fun ω hω ↦
    ⟨(∫ x, G x ∂posProbMeasure p) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hω.eventually (Iio_mem_nhds (lt_add_one (∫ x, G x ∂posProbMeasure p)))] with n _ h_sum θ hθ
  have hcd k : ContDiffAt ℝ (s.val + 1) (fun ϑ ↦ dfdLossPointwise pModel ϑ (Xsamp k ω)) θ :=
    ((dfdLossPointwise_contDiffOn hDeriv.1 hDeriv.2.1 (Xsamp k ω)).contDiffAt
      (hU_open.mem_nhds hθ)).of_le (by exact_mod_cast (by omega : s.val + 1 ≤ 3))
  rw [hfn, iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun k _ ↦ hcd k),
    iteratedFDeriv_fun_sum_apply fun k _ ↦ hcd k, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ hG_bd (Xsamp k ω) θ hθ)) (by positivity)).trans h_sum.le

private lemma euclideanHessian_dfdPopLoss_eq_integral {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {p : X S → ℝ}
    {pModel : EuclideanSpace ℝ ι → X S → ℝ} {Θ U : Set (EuclideanSpace ℝ ι)}
    {Xsamp : ℕ → Ω → X S} (hStand : HasStandingAssumptions p pModel Θ P Xsamp)
    (hDeriv : HasDerivativeAssumption p pModel U) (hU_sub : U ⊆ Θ) (hU_open : IsOpen U)
    {θStar : EuclideanSpace ℝ ι} (hθ_star : θStar ∈ U) (i j : ι) :
    Integrable (fun x : X S ↦
      euclideanHessian (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θStar i j) (posProbMeasure p) ∧
    euclideanHessian (dfdPopLoss pModel p) θStar i j =
      ∫ x, euclideanHessian (fun ϑ ↦ dfdLossPointwise pModel ϑ x) θStar i j
        ∂posProbMeasure p := by
  let g (x : X S) (ϑ : EuclideanSpace ℝ ι) := dfdLossPointwise pModel ϑ x
  obtain ⟨G₁, hG₁_int, _, hG₁_bd⟩ := exists_integrable_norm_fderiv_dfdLossPointwise hU_open hDeriv
  obtain ⟨G₂, hG₂_int, _, hG₂_bd⟩ :=
    exists_integrable_norm_iteratedFDeriv_two_dfdLossPointwise hU_open hDeriv
  have hcd x {θ} (hθ : θ ∈ U) : ContDiffAt ℝ 3 (g x) θ :=
    (dfdLossPointwise_contDiffOn hDeriv.1 hDeriv.2.1 x).contDiffAt (hU_open.mem_nhds hθ)
  have hint_g {θ} (hθ : θ ∈ U) :=
    let m := hStand.2.2.1 θ (hU_sub hθ); dfdLossPointwise_integrable hStand.1 hStand.2.1 m.1 m.2
  have hpop_fd {θ₀} (hθ₀ : θ₀ ∈ U) :
      HasFDerivAt (dfdPopLoss pModel p) (∫ x, fderiv ℝ (g x) θ₀ ∂posProbMeasure p) θ₀ :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hθ₀)
      (.of_forall fun _ ↦ .of_discrete) (hint_g hθ₀) .of_discrete (ae_of_all _ hG₁_bd) hG₁_int
      (ae_of_all _ fun x _ hθ ↦ ((hcd x hθ).differentiableAt (by norm_num)).hasFDerivAt)
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hθ₀) fun _ hθ ↦
        dfdPopLoss_eq_integral hStand.1.nonneg (hint_g hθ))
  have hbd2 x θ (hθ : θ ∈ U) : ‖fderiv ℝ (fderiv ℝ (g x)) θ‖ ≤ G₂ x := by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    exact hG₂_bd x θ hθ
  have hI₂ := hG₂_int.mono' (f := fun x ↦ fderiv ℝ (fderiv ℝ (g x)) θStar) .of_discrete
    (ae_of_all _ fun x ↦ hbd2 x θStar hθ_star)
  have hpop_fd2 : HasFDerivAt (fderiv ℝ (dfdPopLoss pModel p))
      (∫ x, fderiv ℝ (fderiv ℝ (g x)) θStar ∂posProbMeasure p) θStar :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hθ_star)
      (.of_forall fun _ ↦ .of_discrete) (hG₁_int.mono' .of_discrete
        (ae_of_all _ fun x ↦ hG₁_bd x θStar hθ_star)) .of_discrete (ae_of_all _ hbd2) hG₂_int
      (ae_of_all _ fun x _ hθ ↦ (((hcd x hθ).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU_open.mem_nhds hθ_star) fun _ hθ ↦ (hpop_fd hθ).fderiv)
  let ev₁ : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
  let ev₂ : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
  let Φ := ev₂.comp ev₁
  have hev_pt (x : X S) :
      euclideanHessian (g x) θStar i j = Φ (fderiv ℝ (fderiv ℝ (g x)) θStar) := by
    simp [Φ, ev₁, ev₂, euclideanHessian_apply]
  refine ⟨(Φ.integrable_comp hI₂).congr (.of_forall fun x ↦ (hev_pt x).symm), ?_⟩
  rw [euclideanHessian_apply, hpop_fd2.fderiv]
  change Φ (∫ x, fderiv ℝ (fderiv ℝ (g x)) θStar ∂posProbMeasure p) = _
  rw [← Φ.integral_comp_comm hI₂]
  exact integral_congr_ae (.of_forall fun x ↦ (hev_pt x).symm)

/-- **Condition C4** (`supplement_text.tex:444-460`): almost surely, the Hessian of
`β * empiricalDFDLoss` at `θStar ∈ U` converges to
`β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar`. -/
theorem dfdHessian_tendsto_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {p : X S → ℝ} {pModel : EuclideanSpace ℝ ι → X S → ℝ}
    {Θ U : Set (EuclideanSpace ℝ ι)} {Xsamp : ℕ → Ω → X S}
    (hStand : HasStandingAssumptions p pModel Θ P Xsamp)
    (hDeriv : HasDerivativeAssumption p pModel U) (hU_sub : U ⊆ Θ) (hU_open : IsOpen U)
    {θStar : EuclideanSpace ℝ ι} (hθ_star : θStar ∈ U) (β : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ euclideanHessian
        (fun θ ↦ β * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n) θStar)
      atTop (𝓝 (β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar)) := by
  have h_all : ∀ᵐ ω ∂P, ∀ i j : ι, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      euclideanHessian (fun ϑ ↦ dfdLossPointwise pModel ϑ (Xsamp k ω)) θStar i j)
      atTop (𝓝 (euclideanHessian (dfdPopLoss pModel p) θStar i j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      let ⟨hint, heq⟩ := euclideanHessian_dfdPopLoss_eq_integral hStand hDeriv hU_sub hU_open
        hθ_star i j
      heq ▸ strong_law_ae_posProbMeasure hStand.2.2.2.1
        (fun _ _ hij ↦ hStand.2.2.2.2.indepFun hij) hint
  have h_eqH : euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar =
      euclideanHessian (dfdPopLoss pModel p) θStar := by
    have hfd : fderiv ℝ (fun θ ↦ discreteFisherDiv (pModel θ) p) =ᶠ[𝓝 θStar]
        fderiv ℝ (dfdPopLoss pModel p) :=
      (eventually_eventually_nhds.mpr (Filter.eventually_of_mem (hU_open.mem_nhds hθ_star)
        fun θ hθ ↦ let m := hStand.2.2.1 θ (hU_sub hθ)
          discreteFisherDiv_eq_dfdPopLoss_add m.1.ne_zero hStand.1 m.2 hStand.2.1)).mono
        fun _ hθ ↦ by rw [Filter.EventuallyEq.fderiv_eq hθ, fderiv_add_const]
    ext i j; rw [euclideanHessian_apply, euclideanHessian_apply, hfd.fderiv_eq]
  refine h_all.mono fun ω hω ↦ ?_; rw [h_eqH]
  change Tendsto (fun n i j ↦ euclideanHessian
      (fun θ ↦ β * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n) θStar i j) atTop
    (𝓝 fun i j ↦ (β • euclideanHessian (dfdPopLoss pModel p) θStar) i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  have hcd k {θ} (hθ : θ ∈ U) := (dfdLossPointwise_contDiffOn hDeriv.1 hDeriv.2.1
    (Xsamp k ω)).contDiffAt (hU_open.mem_nhds hθ)
  have h_hd2 (n : ℕ) : HasFDerivAt
      (fderiv ℝ (fun ϑ ↦ β * empiricalDFDLoss (pModel ϑ) (fun k ↦ Xsamp k ω) n))
      ((β * (n : ℝ)⁻¹) • ∑ k ∈ Finset.range n,
        fderiv ℝ (fderiv ℝ (fun ϑ ↦ dfdLossPointwise pModel ϑ (Xsamp k ω))) θStar) θStar :=
    ((HasFDerivAt.fun_sum fun k _ ↦ (((hcd k hθ_star).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).const_smul _
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hθ_star) fun θ hθ ↦ by
        rw [show (fun ϑ ↦ β * empiricalDFDLoss (pModel ϑ) (fun k ↦ Xsamp k ω) n) = fun ϑ ↦
          (β * (n : ℝ)⁻¹) * ∑ k ∈ Finset.range n, dfdLossPointwise pModel ϑ (Xsamp k ω) from
          funext fun _ ↦ by simp [empiricalDFDLoss_apply, mul_assoc]]
        exact ((HasFDerivAt.fun_sum fun k _ ↦ ((hcd k hθ).differentiableAt
          (by norm_num)).hasFDerivAt).const_mul _).fderiv)
  exact (hω i j).const_mul β |>.congr fun n ↦ by
    rw [euclideanHessian_apply, (h_hd2 n).fderiv]; simp [euclideanHessian_apply, mul_assoc]

end ConditionsC1C2C4

/-! ### Theorem 1 (`thm:bvm`, `main_text.tex:292-305`) -/

section MainTheorem2

variable {d : ℕ} {S : Fin d → Type u} [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
variable [MeasurableSpace (X S)] [Countable (X S)] [MeasurableSingletonClass (X S)]

omit [MeasurableSpace (X S)] [Countable (X S)] [MeasurableSingletonClass (X S)] in
private lemma aestronglyMeasurable_empiricalDFDLoss {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {pModel : E → X S → ℝ}
    (h_meas : ∀ x : X S, AEStronglyMeasurable (fun θ ↦ pModel θ x) μ) (data : ℕ → X S) (n : ℕ)
    (β : ℝ) : AEStronglyMeasurable (fun θ ↦ β * empiricalDFDLoss (pModel θ) data n) μ := by
  have hae j x :
      AEStronglyMeasurable (fun θ ↦ extZero (pModel θ) (coordMinus j (embedX x))) μ :=
    if h : ∀ i, (coordMinus j (embedX x) i).isSome then
      (h_meas fun i ↦ (coordMinus j (embedX x) i).get (h i)).congr
        (.of_forall fun _ ↦ by simp [extZero_def, h])
    else (aestronglyMeasurable_const (b := (0 : ℝ))).congr
      (.of_forall fun _ ↦ by simp [extZero_def, h])
  simp only [empiricalDFDLoss_def, empiricalDFDIntegrand_def]
  exact ((Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun _ _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (aestronglyMeasurable_const.sub
      (((h_meas _).aemeasurable.div (h_meas _).aemeasurable).aestronglyMeasurable.const_mul 2)
      ).add (((hae j _).aemeasurable.div (h_meas _).aemeasurable).aestronglyMeasurable.pow 2)
      ).const_mul (n : ℝ)⁻¹).const_mul β

/-- **Theorem 1 (`thm:bvm`, repaired with `U`-separation and outside-`U` separation)**:
under Standing Assumptions 1–2, derivative assumptions on bounded convex open `U ⊆ Θ`, positive
continuous prior `π` at `θStar ∈ U`, minimizer sequence `θ_n` in `U`, `U`-separation of
`discreteFisherDiv`, outside-`U` separation of `empiricalDFDLoss`, and nonsingular asymptotic
Hessian `H_* = β • H(DFD)`, the DFD-Bayes posterior concentrates on every ball around `θStar`
and its $\sqrt{n}$-rescaled density converges in $L^1$ to $\mathcal{N}(0, H_*^{-1})$ almost
surely. -/
theorem thm_bvm
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Measure Ω} {Xsamp : ℕ → Ω → X S} {p : X S → ℝ}
    {pModel : EuclideanSpace ℝ ι → X S → ℝ}
    {Θ U : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ) (hU_sub : U ⊆ Θ)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    (hStand : HasStandingAssumptions p pModel Θ P Xsamp)
    (hDeriv : HasDerivativeAssumption p pModel U)
    (h_meas : ∀ x : X S, AEStronglyMeasurable (fun θ ↦ pModel θ x) (volume.restrict Θ))
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι} (hθ_star : θStar ∈ U)
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {θ_n : ℕ → Ω → EuclideanSpace ℝ ι}
    (h_min : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, θ_n n ω ∈ U ∧
      ∀ θ ∈ Θ, empiricalDFDLoss (pModel (θ_n n ω)) (fun k ↦ Xsamp k ω) n ≤
        empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ →
      discreteFisherDiv (pModel θStar) p + δ ≤ discreteFisherDiv (pModel θ) p)
    (h_sep_out : ∃ δ₀ > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ θ ∈ Θ \ U,
      dfdPopLoss pModel p θStar + δ₀ ≤ empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
    {β : ℝ} (hβ : 0 < β)
    (h_H_det : IsUnit (β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar).det) :
    ∀ᵐ ω ∂P,
      (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (dfdBayesPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) pModel
          (fun k ↦ Xsamp k ω) n β).real (Metric.ball θStar ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
        |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
          (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
          (θ_n n ω) (√(n : ℝ)) u -
          TauCeti.Probability.multivariateGaussianPDFReal 0
            (β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar)⁻¹ u| ∂volume)
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasStandingAssumptions hStand
  let D_n (n : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ ι) : ℝ :=
    β * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n
  obtain ⟨h_cd, h_bd⟩ := dfdLoss_contDiffOn_and_bound hStand hDeriv hU_open
  have hD_b1 : ∀ᵐ ω ∂P, ∃ M₁ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ M₁ :=
    (h_bd 0).mono fun ω ⟨M, hM⟩ ↦ ⟨β * M, hM.mono fun n hn θ hθ ↦ by
      have hd := ((h_cd ω n).contDiffAt (hU_open.mem_nhds hθ)).differentiableAt (by norm_num)
      rw [show D_n n ω = fun ϑ ↦ β * empiricalDFDLoss (pModel ϑ) (fun k ↦ Xsamp k ω) n from rfl,
        (hd.hasFDerivAt.const_mul β).fderiv, norm_smul, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Fin.val_zero, zero_add, norm_iteratedFDeriv_one] using hn θ hθ) hβ.le⟩
  have hD_b3 : ∀ᵐ ω ∂P, ∃ M₃ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ 3 (D_n n ω) θ‖ ≤ M₃ :=
    (h_bd 2).mono fun ω ⟨M, hM⟩ ↦ ⟨β * M, hM.mono fun n hn θ hθ ↦ by
      rw [show D_n n ω = fun ϑ ↦ β • empiricalDFDLoss (pModel ϑ) (fun k ↦ Xsamp k ω) n from rfl,
        iteratedFDeriv_const_smul_apply' ((h_cd ω n).contDiffAt (hU_open.mem_nhds hθ)),
        norm_smul, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left (hn θ hθ) hβ.le⟩
  have h_sep_U' : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ →
      β * dfdPopLoss pModel p θStar + δ ≤ β * dfdPopLoss pModel p θ :=
    fun ε hε ↦ let ⟨δ, hδp, hδ⟩ := h_sep_U ε hε; ⟨β * δ, mul_pos hβ hδp, fun θ hθU hd ↦ by
      have ms := hStand.2.2.1 θStar (hU_sub hθ_star); have mθ := hStand.2.2.1 θ (hU_sub hθU)
      rw [dfdPopLoss_eq_discreteFisherDiv_sub mθ.1.ne_zero hStand.1 mθ.2 hStand.2.1,
        dfdPopLoss_eq_discreteFisherDiv_sub ms.1.ne_zero hStand.1 ms.2 hStand.2.1]
      nlinarith [hδ θ hθU hd]⟩
  obtain ⟨δ₀, hδ₀_pos, h_out⟩ := h_sep_out
  have h_bvm := asmp_general_bvm hΘ hU_sub hU_bdd hU_conv hU_open hπ_nn hπ_supp hπ_int hθ_star
    hπ_cont hπ_pos (ae_of_all _ fun _ n ↦ aestronglyMeasurable_empiricalDFDLoss h_meas _ n β)
    (fun θ hθ ↦ (dfdLoss_tendsto_ae hStand (hU_sub hθ)).mono fun _ hω ↦ hω.const_mul β)
    (ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦ (h_cd ω n).const_smul β) hD_b1 hD_b3
    (h_min.mono fun ω hω ↦ hω.mono fun n ⟨h1, h2⟩ ↦
      ⟨h1, fun θ hθ ↦ mul_le_mul_of_nonneg_left (h2 θ hθ) hβ.le⟩)
    h_sep_U' ⟨β * δ₀, mul_pos hβ hδ₀_pos, h_out.mono fun ω hω ↦ hω.mono fun n hn θ hθ ↦ by
      nlinarith [hn θ hθ]⟩
    (dfdHessian_tendsto_ae hStand hDeriv hU_sub hU_open hθ_star β) h_H_det
  have hpot ω (n : ℕ) :
      (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n) =
        fun θ ↦ (n : ℝ) * D_n n ω θ := funext fun _ ↦ by dsimp only [D_n]; ring
  exact h_bvm.mono fun ω ⟨hb, hl⟩ ↦ ⟨fun ε hε ↦ (hb ε hε).congr fun n ↦ by
    rw [dfdBayesPosterior_def, hpot], hl.congr fun n ↦ by rw [hpot]⟩

/-- **Specialization `Θ = U` of `thm_bvm`**: when `Θ = U`, measurability on `Θ` follows from
`ContDiffOn` on `U` and outside-`U` separation holds vacuously (`Θ \ U = ∅`). -/
theorem thm_bvm_of_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Measure Ω} {Xsamp : ℕ → Ω → X S} {p : X S → ℝ}
    {pModel : EuclideanSpace ℝ ι → X S → ℝ}
    {Θ U : Set (EuclideanSpace ℝ ι)} (hΘ_eq : Θ = U)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    (hStand : HasStandingAssumptions p pModel Θ P Xsamp)
    (hDeriv : HasDerivativeAssumption p pModel U)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι} (hθ_star : θStar ∈ U)
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {θ_n : ℕ → Ω → EuclideanSpace ℝ ι}
    (h_min : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, θ_n n ω ∈ U ∧
      ∀ θ ∈ Θ, empiricalDFDLoss (pModel (θ_n n ω)) (fun k ↦ Xsamp k ω) n ≤
        empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ →
      discreteFisherDiv (pModel θStar) p + δ ≤ discreteFisherDiv (pModel θ) p)
    {β : ℝ} (hβ : 0 < β)
    (h_H_det : IsUnit (β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar).det) :
    ∀ᵐ ω ∂P,
      (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (dfdBayesPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) pModel
          (fun k ↦ Xsamp k ω) n β).real (Metric.ball θStar ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
        |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
          (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) (fun k ↦ Xsamp k ω) n)
          (θ_n n ω) (√(n : ℝ)) u -
          TauCeti.Probability.multivariateGaussianPDFReal 0
            (β • euclideanHessian (fun θ ↦ discreteFisherDiv (pModel θ) p) θStar)⁻¹ u| ∂volume)
        atTop (𝓝 0) :=
  thm_bvm (hΘ_eq ▸ hU_open.measurableSet) hΘ_eq.ge hU_bdd hU_conv hU_open hStand hDeriv
    (fun x ↦ hΘ_eq ▸ ((hDeriv.1 x).continuousOn.aestronglyMeasurable hU_open.measurableSet))
    hπ_nn hπ_supp hπ_int hθ_star hπ_cont hπ_pos h_min h_sep_U
    ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ Eventually.of_forall
      fun _ _ h ↦ absurd (hΘ_eq ▸ h.1) h.2⟩ hβ h_H_det

end MainTheorem2

/-! ### Invariances and Structural Properties (`main_text.tex:192, 202-206, 234-241, 264, 372-382`)
-/

section InvariancesAndProperties

variable {d : ℕ} {S : Fin d → Type u} [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Dividing `pModel θ` by any nonzero `θ`-dependent normalizing constant `Z θ` leaves `rMinus`
unchanged. -/
theorem rMinus_div {E : Type*} (pTilde : E → X S → ℝ) (Z : E → ℝ) (j : Fin d) (x : X S)
    {θ : E} (hZ : Z θ ≠ 0) :
    rMinus (fun ϑ y ↦ pTilde ϑ y / Z ϑ) j x θ = rMinus pTilde j x θ := by
  by_cases hall : ∀ i, (coordMinus j (embedX x) i).isSome <;>
    simp [rMinus_apply, extZero_def, hall, div_div_div_cancel_right₀ hZ]

/-- Dividing `pModel θ` by any nonzero `θ`-dependent normalizing constant `Z θ` leaves `rPlus`
unchanged. -/
theorem rPlus_div {E : Type*} (pTilde : E → X S → ℝ) (Z : E → ℝ) (j : Fin d) (x : X S)
    {θ : E} (hZ : Z θ ≠ 0) :
    rPlus (fun ϑ y ↦ pTilde ϑ y / Z ϑ) j x θ = rPlus pTilde j x θ := by
  simp [rPlus_apply, div_div_div_cancel_right₀ hZ]

/-- Dividing `pModel θ` by any nonzero normalizing constant `Z θ` leaves `dfdLossPointwise`
unchanged. -/
theorem dfdLossPointwise_div {E : Type*} (pTilde : E → X S → ℝ) (Z : E → ℝ) {θ : E} (hZ : Z θ ≠ 0)
    (x : X S) :
    dfdLossPointwise (fun ϑ y ↦ pTilde ϑ y / Z ϑ) θ x = dfdLossPointwise pTilde θ x := by
  rw [dfdLossPointwise_eq_sum_rPlus_rMinus, dfdLossPointwise_eq_sum_rPlus_rMinus]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rPlus_div pTilde Z j x hZ, rMinus_div pTilde Z j x hZ]

/-- Dividing `pModel θ` by any nonzero normalizing constant `Z θ` leaves `dfdPopLoss` unchanged. -/
theorem dfdPopLoss_div {E : Type*} (pTilde : E → X S → ℝ) (Z : E → ℝ) (p : X S → ℝ)
    {θ : E} (hZ : Z θ ≠ 0) :
    dfdPopLoss (fun ϑ y ↦ pTilde ϑ y / Z ϑ) p θ = dfdPopLoss pTilde p θ := by
  simp only [dfdPopLoss_apply, dfdLossPointwise_div pTilde Z hZ]

/-- Normalizing-constant invariance of `dfdBayesDensity` (`main_text.tex:192, 234-236`): dividing
`pTilde θ` by `Z θ ≠ 0` leaves the DFD-Bayes posterior density unchanged. -/
theorem dfdBayesDensity_div {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pTilde : E → X S → ℝ) (Z : E → ℝ) (hZ : ∀ θ, Z θ ≠ 0) (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesDensity ψ₀ (fun ϑ y ↦ pTilde ϑ y / Z ϑ) data n β =
      dfdBayesDensity ψ₀ pTilde data n β := by
  have hemp : (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (fun y ↦ pTilde θ y / Z θ) data n) =
      fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pTilde θ) data n := funext fun θ ↦ by
    have hc : (fun y ↦ pTilde θ y / Z θ) = fun y ↦ (Z θ)⁻¹ * pTilde θ y :=
      funext fun y ↦ div_eq_inv_mul _ _
    rw [hc, empiricalDFDLoss_const_mul (inv_ne_zero (hZ θ))]
  simp only [dfdBayesDensity_def, hemp]

/-- Normalizing-constant invariance of `dfdBayesPosterior` (`main_text.tex:192, 234-236`): the
intractable `θ`-dependent normalizer `Z θ ≠ 0` cancels completely in `dfdBayesPosterior`. -/
theorem dfdBayesPosterior_div {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pTilde : E → X S → ℝ) (Z : E → ℝ) (hZ : ∀ θ, Z θ ≠ 0) (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesPosterior ψ₀ (fun ϑ y ↦ pTilde ϑ y / Z ϑ) data n β =
      dfdBayesPosterior ψ₀ pTilde data n β := by
  have hemp : (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (fun y ↦ pTilde θ y / Z θ) data n) =
      fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pTilde θ) data n := funext fun θ ↦ by
    have hc : (fun y ↦ pTilde θ y / Z θ) = fun y ↦ (Z θ)⁻¹ * pTilde θ y :=
      funext fun y ↦ div_eq_inv_mul _ _
    rw [hc, empiricalDFDLoss_const_mul (inv_ne_zero (hZ θ))]
  simp only [dfdBayesPosterior_def, hemp]

/-- Scaling the prior measure `ψ₀` by any positive constant `c` leaves `gibbsPosterior`
invariant. -/
theorem gibbsPosterior_smul {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E) (Φ : E → ℝ)
    {c : ℝ} (hc : 0 < c) :
    gibbsPosterior (ENNReal.ofReal c • ψ₀) Φ = gibbsPosterior ψ₀ Φ := by
  have hpart : gibbsPartition (ENNReal.ofReal c • ψ₀) Φ = c * gibbsPartition ψ₀ Φ := by
    simp only [gibbsPartition_eq_integral, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
      smul_eq_mul]
  have hdens : gibbsDensity (ENNReal.ofReal c • ψ₀) Φ =
      fun θ ↦ c⁻¹ * gibbsDensity ψ₀ Φ θ := funext fun θ ↦ by
    rw [gibbsDensity_apply, hpart, mul_inv, gibbsDensity_apply]; ring
  simp only [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]
  rw [hdens]
  have hofReal : (fun θ ↦ ENNReal.ofReal (c⁻¹ * gibbsDensity ψ₀ Φ θ)) =
      ENNReal.ofReal c⁻¹ • fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) := funext fun θ ↦ by
    change ENNReal.ofReal (c⁻¹ * gibbsDensity ψ₀ Φ θ) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (gibbsDensity ψ₀ Φ θ)
    exact ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)
  rw [hofReal, withDensity_smul_measure, withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]

/-- Scaling the prior measure `ψ₀` by any positive constant `c` leaves `dfdBayesPosterior`
invariant. -/
theorem dfdBayesPosterior_smul {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E)
    (pModel : E → X S → ℝ) (data : ℕ → X S) (n : ℕ) (β : ℝ) {c : ℝ} (hc : 0 < c) :
    dfdBayesPosterior (ENNReal.ofReal c • ψ₀) pModel data n β =
      dfdBayesPosterior ψ₀ pModel data n β :=
  gibbsPosterior_smul ψ₀ _ hc

/-- Scaling a nonnegative prior density `π` by any positive constant `c` leaves
`dfdBayesPosterior` invariant. -/
theorem dfdBayesPosterior_withDensity_const_mul {E : Type*} [MeasurableSpace E] (ν₀ : Measure E)
    (π : E → ℝ) {c : ℝ} (hc : 0 < c) (pModel : E → X S → ℝ)
    (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesPosterior (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (c * π θ))) pModel data n β =
      dfdBayesPosterior (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) pModel data n β := by
  have hwd : (fun θ ↦ ENNReal.ofReal (c * π θ)) =
      ENNReal.ofReal c • fun θ ↦ ENNReal.ofReal (π θ) := funext fun θ ↦ by
    change ENNReal.ofReal (c * π θ) = ENNReal.ofReal c * ENNReal.ofReal (π θ)
    exact ENNReal.ofReal_mul hc.le
  rw [hwd, withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  exact dfdBayesPosterior_smul _ pModel data n β hc

/-- Order-preserving transformation invariance of `dfdBayesDensity` (`main_text.tex:238-241`). -/
theorem dfdBayesDensity_comp_orderIso {S' : Fin d → Type v}
    [∀ i, LinearOrder (S' i)] [∀ i, LocallyFiniteOrder (S' i)] (e : ∀ i, S i ≃o S' i)
    {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E) (pModel : E → X S' → ℝ)
    (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesDensity ψ₀ (fun θ y ↦ pModel θ (fun j ↦ e j (y j))) data n β =
      dfdBayesDensity ψ₀ pModel (fun k j ↦ e j (data k j)) n β := by
  have hemp : (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss
        (fun y ↦ pModel θ (fun j ↦ e j (y j))) data n) =
      fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) (fun k j ↦ e j (data k j)) n :=
    funext fun θ ↦ by rw [empiricalDFDLoss_comp_orderIso e (pModel θ) data n]
  simp only [dfdBayesDensity_def, hemp]

/-- Order-preserving transformation invariance of `dfdBayesPosterior` (`main_text.tex:238-241`).
-/
theorem dfdBayesPosterior_comp_orderIso {S' : Fin d → Type v}
    [∀ i, LinearOrder (S' i)] [∀ i, LocallyFiniteOrder (S' i)] (e : ∀ i, S i ≃o S' i)
    {E : Type*} [MeasurableSpace E] (ψ₀ : Measure E) (pModel : E → X S' → ℝ)
    (data : ℕ → X S) (n : ℕ) (β : ℝ) :
    dfdBayesPosterior ψ₀ (fun θ y ↦ pModel θ (fun j ↦ e j (y j))) data n β =
      dfdBayesPosterior ψ₀ pModel (fun k j ↦ e j (data k j)) n β := by
  have hemp : (fun θ ↦ β * (n : ℝ) * empiricalDFDLoss
        (fun y ↦ pModel θ (fun j ↦ e j (y j))) data n) =
      fun θ ↦ β * (n : ℝ) * empiricalDFDLoss (pModel θ) (fun k j ↦ e j (data k j)) n :=
    funext fun θ ↦ by rw [empiricalDFDLoss_comp_orderIso e (pModel θ) data n]
  simp only [dfdBayesPosterior_def, hemp]

/-- Count-data aggregation for finite state spaces (`rem: cost`, `main_text.tex:202-206`):
grouping identical observations reduces the empirical DFD sum over `n` samples to a sum over the
state space `X S` weighted by empirical counts. -/
theorem empiricalDFDLoss_eq_sum_count [Fintype (X S)] [DecidableEq (X S)] (p : X S → ℝ)
    (data : ℕ → X S) (n : ℕ) :
    empiricalDFDLoss p data n = (n : ℝ)⁻¹ * ∑ x : X S,
      (((Finset.range n).filter fun k ↦ data k = x).card : ℝ) * empiricalDFDIntegrand p x := by
  rw [empiricalDFDLoss_apply]; congr 1
  calc ∑ k ∈ Finset.range n, empiricalDFDIntegrand p (data k)
    _ = ∑ k ∈ Finset.range n, ∑ x : X S,
          if data k = x then empiricalDFDIntegrand p x else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp
    _ = ∑ x : X S, ∑ k ∈ Finset.range n,
          if data k = x then empiricalDFDIntegrand p x else 0 := Finset.sum_comm
    _ = ∑ x : X S, (((Finset.range n).filter fun k ↦ data k = x).card : ℝ) *
          empiricalDFDIntegrand p x := Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Well-specified model unique minimizer (`main_text.tex:264`): if `p = pModel θStar` and the
family `{pModel θ | θ ∈ Θ}` is identifiable at `θStar` with `IsPosProbDist` and `InL2Vec`
membership, then `θStar` is the unique global zero-minimizer of `θ ↦ discreteFisherDiv (pModel θ) p`
on `Θ`. -/
theorem discreteFisherDiv_strict_min_of_mem {E : Type*} {p : X S → ℝ}
    {pModel : E → X S → ℝ} {Θ : Set E} {θStar : E} (hθ_star : θStar ∈ Θ)
    (hp_well : pModel θStar = p) (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    (hMod : ∀ θ ∈ Θ, IsPosProbDist (pModel θ) ∧ InL2Vec p (scoreRatio (pModel θ)))
    (hIdent : ∀ θ ∈ Θ, pModel θ = p → θ = θStar) :
    discreteFisherDiv (pModel θStar) p = 0 ∧
      ∀ θ ∈ Θ, θ ≠ θStar → 0 < discreteFisherDiv (pModel θ) p := by
  have h0 : discreteFisherDiv (pModel θStar) p = 0 :=
    (discreteFisherDiv_eq_zero_iff (hMod θStar hθ_star).1 hp (hMod θStar hθ_star).2
      hpL2).mpr hp_well
  refine ⟨h0, fun θ hθ hne ↦ lt_of_le_of_ne (discreteFisherDiv_nonneg hp.nonneg) fun heq ↦ hne ?_⟩
  exact hIdent θ hθ
    ((discreteFisherDiv_eq_zero_iff (hMod θ hθ).1 hp (hMod θ hθ).2 hpL2).mp heq.symm)

omit [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] in
private lemma extZero_linear (a b : ℝ) (f g : X S → ℝ) (y : XStar S) :
    extZero (fun x ↦ a * f x + b * g x) y = a * extZero f y + b * extZero g y := by
  by_cases hall : ∀ i, (y i).isSome <;> simp [extZero_def, hall]

/-- Mixture-proportion insensitivity on separated component support (`sec:limitation`,
`main_text.tex:372-382`): for `p_θ = (1 - θ) p₁ + θ p₂` (`θ ≠ 1`), if `p₂` vanishes at `x`
and its backward shift `x^{i-}`, the `i`-th score ratio of `p_θ` at `x` is independent of `θ`
and equals `scoreRatio p₁ x i`. -/
theorem scoreRatio_twoMixture_eq_left {p₁ p₂ : X S → ℝ} {x : X S} {i : Fin d} {θ : ℝ}
    (hθ : θ ≠ 1) (hp₂ : p₂ x = 0)
    (hp₂_minus : extZero p₂ (coordMinus i (embedX x)) = 0) :
    scoreRatio (fun y ↦ (1 - θ) * p₁ y + θ * p₂ y) x i = scoreRatio p₁ x i := by
  have hc : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  rw [scoreRatio_apply, bwdDiff_apply, extZero_linear]
  simp only [hp₂, hp₂_minus, mul_zero, add_zero]
  rw [← mul_sub, mul_div_mul_left _ _ hc, ← bwdDiff_apply, ← scoreRatio_apply]

/-- Symmetric right-component version of `scoreRatio_twoMixture_eq_left` (`sec:limitation`). -/
theorem scoreRatio_twoMixture_eq_right {p₁ p₂ : X S → ℝ} {x : X S} {i : Fin d} {θ : ℝ}
    (hθ : θ ≠ 0) (hp₁ : p₁ x = 0)
    (hp₁_minus : extZero p₁ (coordMinus i (embedX x)) = 0) :
    scoreRatio (fun y ↦ (1 - θ) * p₁ y + θ * p₂ y) x i = scoreRatio p₂ x i := by
  rw [scoreRatio_apply, bwdDiff_apply, extZero_linear]
  simp only [hp₁, hp₁_minus, mul_zero, zero_add]
  rw [← mul_sub, mul_div_mul_left _ _ hθ, ← bwdDiff_apply, ← scoreRatio_apply]

/-- Pointwise empirical DFD integrand invariance for a separated two-component mixture
(`main_text.tex:378-382`). -/
theorem empiricalDFDIntegrand_twoMixture_eq_left {p₁ p₂ : X S → ℝ} {x : X S} {θ : ℝ}
    (hθ : θ ≠ 1) (hp₂ : p₂ x = 0)
    (hp₂_plus : ∀ i : Fin d, p₂ (coordPlusX i x) = 0)
    (hp₂_minus : ∀ i : Fin d, extZero p₂ (coordMinus i (embedX x)) = 0) :
    empiricalDFDIntegrand (fun y ↦ (1 - θ) * p₁ y + θ * p₂ y) x = empiricalDFDIntegrand p₁ x := by
  have hc : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  simp only [empiricalDFDIntegrand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [extZero_linear, hp₂, hp₂_plus i, hp₂_minus i, mul_zero, add_zero,
    mul_div_mul_left _ _ hc]

/-- Symmetric right-component version of `empiricalDFDIntegrand_twoMixture_eq_left`. -/
theorem empiricalDFDIntegrand_twoMixture_eq_right {p₁ p₂ : X S → ℝ} {x : X S} {θ : ℝ}
    (hθ : θ ≠ 0) (hp₁ : p₁ x = 0)
    (hp₁_plus : ∀ i : Fin d, p₁ (coordPlusX i x) = 0)
    (hp₁_minus : ∀ i : Fin d, extZero p₁ (coordMinus i (embedX x)) = 0) :
    empiricalDFDIntegrand (fun y ↦ (1 - θ) * p₁ y + θ * p₂ y) x = empiricalDFDIntegrand p₂ x := by
  simp only [empiricalDFDIntegrand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [extZero_linear, hp₁, hp₁_plus i, hp₁_minus i, mul_zero, zero_add,
    mul_div_mul_left _ _ hθ]

/-- Exact loss insensitivity to mixing proportions when data lie in separated component regions
`R₁, R₂` (`sec:limitation`, `main_text.tex:378-382`). -/
theorem empiricalDFDLoss_twoMixture_const_of_separated {p₁ p₂ : X S → ℝ} {R₁ R₂ : Set (X S)}
    (hR₁ : ∀ x ∈ R₁, p₂ x = 0 ∧ (∀ i, p₂ (coordPlusX i x) = 0) ∧
      ∀ i, extZero p₂ (coordMinus i (embedX x)) = 0)
    (hR₂ : ∀ x ∈ R₂, p₁ x = 0 ∧ (∀ i, p₁ (coordPlusX i x) = 0) ∧
      ∀ i, extZero p₁ (coordMinus i (embedX x)) = 0)
    {data : ℕ → X S} {n : ℕ} (hdata : ∀ k < n, data k ∈ R₁ ∨ data k ∈ R₂)
    {θ₁ θ₂ : ℝ} (hθ₁0 : θ₁ ≠ 0) (hθ₁1 : θ₁ ≠ 1) (hθ₂0 : θ₂ ≠ 0) (hθ₂1 : θ₂ ≠ 1) :
    empiricalDFDLoss (fun y ↦ (1 - θ₁) * p₁ y + θ₁ * p₂ y) data n =
      empiricalDFDLoss (fun y ↦ (1 - θ₂) * p₁ y + θ₂ * p₂ y) data n := by
  simp only [empiricalDFDLoss_apply]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases hdata k (Finset.mem_range.mp hk) with hk₁ | hk₂
  · obtain ⟨h1, h2, h3⟩ := hR₁ (data k) hk₁
    rw [empiricalDFDIntegrand_twoMixture_eq_left hθ₁1 h1 h2 h3,
      empiricalDFDIntegrand_twoMixture_eq_left hθ₂1 h1 h2 h3]
  · obtain ⟨h1, h2, h3⟩ := hR₂ (data k) hk₂
    rw [empiricalDFDIntegrand_twoMixture_eq_right hθ₁0 h1 h2 h3,
      empiricalDFDIntegrand_twoMixture_eq_right hθ₂0 h1 h2 h3]

/-- On separated component regions `R₁, R₂`, the DFD-Bayes posterior Radon–Nikodym density
relative to the prior is flat on `(0, 1)`. -/
theorem dfdBayesDensity_twoMixture_const_of_separated {ψ₀ : Measure ℝ} {p₁ p₂ : X S → ℝ}
    {R₁ R₂ : Set (X S)}
    (hR₁ : ∀ x ∈ R₁, p₂ x = 0 ∧ (∀ i, p₂ (coordPlusX i x) = 0) ∧
      ∀ i, extZero p₂ (coordMinus i (embedX x)) = 0)
    (hR₂ : ∀ x ∈ R₂, p₁ x = 0 ∧ (∀ i, p₁ (coordPlusX i x) = 0) ∧
      ∀ i, extZero p₁ (coordMinus i (embedX x)) = 0)
    {data : ℕ → X S} {n : ℕ} (hdata : ∀ k < n, data k ∈ R₁ ∨ data k ∈ R₂) (β : ℝ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo 0 1) (hθ₂ : θ₂ ∈ Set.Ioo 0 1) :
    dfdBayesDensity ψ₀ (fun θ y ↦ (1 - θ) * p₁ y + θ * p₂ y) data n β θ₁ =
      dfdBayesDensity ψ₀ (fun θ y ↦ (1 - θ) * p₁ y + θ * p₂ y) data n β θ₂ := by
  simp only [dfdBayesDensity_apply]
  rw [empiricalDFDLoss_twoMixture_const_of_separated hR₁ hR₂ hdata
    hθ₁.1.ne' hθ₁.2.ne hθ₂.1.ne' hθ₂.2.ne]

end InvariancesAndProperties

end Papers.arxiv_2206_08420
