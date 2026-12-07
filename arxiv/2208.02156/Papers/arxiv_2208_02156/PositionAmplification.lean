module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Direct Position Measurement and Pointer Amplification (`arXiv:2208.02156`, Section 3)

This module formalizes Section 3 of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"*
(`arXiv:2208.02156v1`), which treats the direct measurement of particle position $x$ via an
amplifying detection device with macroscopic pointer reading $a$ as classical Bayesian inference:

1. **Measure-theoretic position–pointer channel and Radon–Nikodym Bayes rule**: given a prior
   measure $P$ on particle configurations $\mathcal{X}$ and a Markov likelihood kernel
   $L : \mathrm{Kernel}\,\mathcal{X}\,\mathcal{A}$ representing the amplifier $P(a \mid x)$, we
   define the joint distribution `jointPositionPointer` ($P \otimes_m L$), the marginal pointer
   distribution `marginalPointer` ($L \circ_m P$), and the posterior kernel
   `posteriorPositionKernel` ($L^\dagger P$), establishing Markovianity, disintegration, and the
   Radon–Nikodym Bayes theorem (`posteriorPositionKernel_eq_withDensity`).
2. **Density Bayes formula (`Eq. (8)`)**: for prior and likelihood densities with respect to
   reference measures $\mu, \nu$, we define `marginalDensity`
   $P(a) = \int P(x) P(a \mid x)\,dx$ and `bayesPosteriorDensity`
   $P(x \mid a) = P(x) \frac{P(a \mid x)}{P(a)}$, prove unit total posterior mass
   (`lintegral_bayesPosteriorDensity_eq_one`), and identify the resulting posterior measure with
   Mathlib's `ProbabilityTheory.posterior` (`withDensity_bayesPosteriorDensity_eq_posterior`).
3. **Discrete lattice / `PMF` specialization and noiseless limit**: `bayesPosteriorPMF`,
   `bayesPosteriorPMF_apply`, and `bayesPosteriorPMF_noiseless`, showing that an injective
   deterministic amplifier $a = f(x)$ recovers the pre-existing ontic position $x$ with probability
   $1$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 275–310):
- Equation (8) (line 300): `jointPositionPointer`, `marginalPointer`, `posteriorPositionKernel`,
  `posteriorPositionKernel_eq_withDensity`, `marginalDensity`, `bayesPosteriorDensity`,
  `lintegral_bayesPosteriorDensity_eq_one`, `withDensity_bayesPosteriorDensity_eq_posterior`,
  `bayesPosteriorPMF`, `bayesPosteriorPMF_apply`, `bayesPosteriorPMF_noiseless`.

## Formalization notes

None in Section 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2208_02156

section MeasureBayesUpdate

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

/-- Joint distribution $P(x, a) = P(x) P(a \mid x)$ of particle position $x \in \mathcal{X}$ and
macroscopic pointer reading $a \in \mathcal{A}$ (`main.tex:294–301`). -/
@[expose]
noncomputable def jointPositionPointer (P : Measure X) (L : Kernel X A) : Measure (X × A) :=
  P ⊗ₘ L

/-- Definitional expansion of `jointPositionPointer`. -/
lemma jointPositionPointer_def (P : Measure X) (L : Kernel X A) :
    jointPositionPointer P L = P ⊗ₘ L :=
  rfl

/-- Marginal pointer distribution $P(a) = \int_{\mathcal{X}} P(x) P(a \mid x)\,dx$ induced by
prior $P$ and amplifier kernel $L$ (`Eq. (8)`, `main.tex:300`). -/
@[expose]
noncomputable def marginalPointer (P : Measure X) (L : Kernel X A) : Measure A :=
  L ∘ₘ P

/-- Definitional expansion of `marginalPointer`. -/
lemma marginalPointer_def (P : Measure X) (L : Kernel X A) :
    marginalPointer P L = L ∘ₘ P :=
  rfl

variable [StandardBorelSpace X] [Nonempty X]

/-- Bayesian posterior kernel $P(x \mid a)$ (`L†P`) inferring the pre-existing microscopic
position $x$ from an observed pointer reading $a$ (`Eq. (8)`, `main.tex:300`). -/
@[expose]
noncomputable def posteriorPositionKernel (P : Measure X) (L : Kernel X A)
    [IsFiniteMeasure P] [IsFiniteKernel L] : Kernel A X :=
  L†P

/-- Definitional expansion of `posteriorPositionKernel`. -/
lemma posteriorPositionKernel_def (P : Measure X) (L : Kernel X A)
    [IsFiniteMeasure P] [IsFiniteKernel L] :
    posteriorPositionKernel P L = L†P :=
  rfl

/-- The posterior position kernel $P(x \mid a)$ is a Markov kernel. -/
theorem posteriorPositionKernel_isMarkov (P : Measure X) (L : Kernel X A)
    [IsFiniteMeasure P] [IsFiniteKernel L] :
    IsMarkovKernel (posteriorPositionKernel P L) := by
  rw [posteriorPositionKernel_def]
  infer_instance

/-- Disintegration identity relating the pointer marginal + posterior position kernel to the
swapped joint position–pointer distribution (`Eq. (8)`). -/
theorem compProd_posteriorPositionKernel (P : Measure X) (L : Kernel X A)
    [IsFiniteMeasure P] [IsFiniteKernel L] :
    (marginalPointer P L) ⊗ₘ (posteriorPositionKernel P L) =
      (jointPositionPointer P L).map Prod.swap := by
  rw [marginalPointer_def, posteriorPositionKernel_def, jointPositionPointer_def]
  exact compProd_posterior_eq_map_swap

/-- Radon–Nikodym Bayes theorem (`Eq. (8)`, `main.tex:300`): when $L(x) \ll L \circ_m P$ for
$P$-a.e. $x$, the posterior position distribution given $a$ has Radon–Nikodym derivative
$x \mapsto \frac{d L(x)}{d(L \circ_m P)}(a)$ with respect to the prior $P$. -/
theorem posteriorPositionKernel_eq_withDensity (P : Measure X) (L : Kernel X A)
    [IsFiniteMeasure P] [IsFiniteKernel L] [MeasurableSpace.CountableOrCountablyGenerated X A]
    (h_ac : ∀ᵐ x ∂P, L x ≪ marginalPointer P L) :
    ∀ᵐ a ∂(marginalPointer P L),
      posteriorPositionKernel P L a =
        P.withDensity (fun x ↦ L.rnDeriv (Kernel.const X (marginalPointer P L)) x a) := by
  rw [marginalPointer_def, posteriorPositionKernel_def]
  exact posterior_eq_withDensity h_ac

end MeasureBayesUpdate

section DensityBayesFormula

variable {X A : Type*} [MeasurableSpace X]

/-- Marginal pointer density $P(a) = \int_{\mathcal{X}} P(x) P(a \mid x)\,d\mu(x)$ (`Eq. (8)`,
`main.tex:300`). -/
@[expose]
noncomputable def marginalDensity (μ : Measure X) (priorDens : X → ℝ≥0∞)
    (likelihoodDens : X → A → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  ∫⁻ x, priorDens x * likelihoodDens x a ∂μ

/-- Definitional expansion of `marginalDensity`. -/
lemma marginalDensity_def (μ : Measure X) (priorDens : X → ℝ≥0∞)
    (likelihoodDens : X → A → ℝ≥0∞) (a : A) :
    marginalDensity μ priorDens likelihoodDens a = ∫⁻ x, priorDens x * likelihoodDens x a ∂μ :=
  rfl

/-- Bayes posterior density $P(x \mid a) = P(x) \frac{P(a \mid x)}{P(a)}$ (`Eq. (8)`,
`main.tex:300`). -/
@[expose]
noncomputable def bayesPosteriorDensity (μ : Measure X) (priorDens : X → ℝ≥0∞)
    (likelihoodDens : X → A → ℝ≥0∞) (x : X) (a : A) : ℝ≥0∞ :=
  priorDens x * (likelihoodDens x a / marginalDensity μ priorDens likelihoodDens a)

/-- Definitional expansion of `bayesPosteriorDensity` matching `Eq. (8)`. -/
lemma bayesPosteriorDensity_def (μ : Measure X) (priorDens : X → ℝ≥0∞)
    (likelihoodDens : X → A → ℝ≥0∞) (x : X) (a : A) :
    bayesPosteriorDensity μ priorDens likelihoodDens x a =
      priorDens x * (likelihoodDens x a / marginalDensity μ priorDens likelihoodDens a) :=
  rfl

/-- Posterior normalization (`Eq. (8)`): for any pointer value $a$ with nonzero finite marginal
density $0 < P(a) < \infty$, the Bayesian posterior density integrates over $x$ to $1$. -/
theorem lintegral_bayesPosteriorDensity_eq_one (μ : Measure X) {priorDens : X → ℝ≥0∞}
    {likelihoodDens : X → A → ℝ≥0∞} {a : A}
    (h_meas : Measurable (fun x ↦ priorDens x * likelihoodDens x a))
    (hm_ne_zero : marginalDensity μ priorDens likelihoodDens a ≠ 0)
    (hm_ne_top : marginalDensity μ priorDens likelihoodDens a ≠ ⊤) :
    ∫⁻ x, bayesPosteriorDensity μ priorDens likelihoodDens x a ∂μ = 1 := by
  have hrew : (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) =
      (fun x ↦ (priorDens x * likelihoodDens x a) *
        (marginalDensity μ priorDens likelihoodDens a)⁻¹) := by
    ext x
    rw [bayesPosteriorDensity_def, div_eq_mul_inv, mul_assoc]
  rw [hrew, lintegral_mul_const _ h_meas, ← marginalDensity_def,
    ENNReal.mul_inv_cancel hm_ne_zero hm_ne_top]

/-- Measure-theoretic identification (`Eq. (8)`): when prior $P = \mu.\mathrm{withDensity}\,p$ and
amplifier kernel $L(x) = \nu.\mathrm{withDensity}\,L(x, \cdot)$ are given by measurable densities,
the measure with density `bayesPosteriorDensity` equals the conditional posterior $L^\dagger P$
for $(L \circ_m P)$-almost every pointer observation $a$. -/
theorem withDensity_bayesPosteriorDensity_eq_posterior
    [MeasurableSpace A] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) (ν : Measure A) [SFinite μ] [SFinite ν]
    (priorDens : X → ℝ≥0∞) (likelihoodDens : X → A → ℝ≥0∞)
    (hp_meas : Measurable priorDens)
    (hl_meas : Measurable (Function.uncurry likelihoodDens))
    (hP_fin : IsFiniteMeasure (μ.withDensity priorDens))
    (L : Kernel X A) [IsMarkovKernel L]
    (hL_eq : ∀ x, L x = ν.withDensity (likelihoodDens x)) :
    ∀ᵐ a ∂(L ∘ₘ μ.withDensity priorDens),
      (L†(μ.withDensity priorDens)) a =
        μ.withDensity (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) := by
  let P : Measure X := μ.withDensity priorDens
  have hmarg_meas : Measurable (marginalDensity μ priorDens likelihoodDens) :=
    Measurable.lintegral_prod_left' ((hp_meas.comp measurable_fst).mul hl_meas)
  have hmarg_eq : L ∘ₘ P = ν.withDensity (marginalDensity μ priorDens likelihoodDens) := by
    ext s hs
    rw [Measure.bind_apply hs L.aemeasurable]
    have h1 : (fun x ↦ L x s) = (fun x ↦ ∫⁻ a in s, likelihoodDens x a ∂ν) := by
      ext x
      rw [hL_eq x, withDensity_apply _ hs]
    simp_rw [h1, P]
    have hLs_meas : Measurable (fun x ↦ ∫⁻ a in s, likelihoodDens x a ∂ν) :=
      Measurable.lintegral_prod_right' (ν := ν.restrict s) hl_meas
    rw [lintegral_withDensity_eq_lintegral_mul₀ hp_meas.aemeasurable hLs_meas.aemeasurable]
    have hprod : (∫⁻ x, (priorDens * fun y ↦ ∫⁻ a in s, likelihoodDens y a ∂ν) x ∂μ) =
        ∫⁻ x, ∫⁻ a in s, priorDens x * likelihoodDens x a ∂ν ∂μ := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      exact (lintegral_const_mul _ (hl_meas.comp measurable_prodMk_left)).symm
    rw [hprod, lintegral_lintegral_swap]
    · rw [withDensity_apply _ hs]
      rfl
    · exact ((hp_meas.comp measurable_fst).mul hl_meas).aemeasurable
  let g : A → X → ℝ≥0∞ :=
    fun a x ↦ likelihoodDens x a / marginalDensity μ priorDens likelihoodDens a
  have hg_meas : Measurable (Function.uncurry g) :=
    (hl_meas.comp measurable_swap).div (hmarg_meas.comp measurable_fst)
  let η : Kernel A X := Kernel.withDensity (Kernel.const A P) g
  have hη_eq : ∀ a,
      η a = μ.withDensity (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) := by
    intro a
    rw [Kernel.withDensity_apply _ hg_meas, Kernel.const_apply]
    simp only [P]
    have hg_a : Measurable (g a) := hg_meas.comp (measurable_prodMk_left (x := a))
    rw [← MeasureTheory.withDensity_mul μ hp_meas hg_a]
    rfl
  have hη_le : ∀ a, η a Set.univ ≤ 1 := by
    intro a
    rw [hη_eq a, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have ha_meas : Measurable (fun x ↦ priorDens x * likelihoodDens x a) :=
      hp_meas.mul (hl_meas.comp (measurable_prodMk_right (y := a)))
    by_cases hm0 : marginalDensity μ priorDens likelihoodDens a = 0
    · have hae0 : ∀ᵐ x ∂μ, priorDens x * likelihoodDens x a = 0 :=
        (lintegral_eq_zero_iff ha_meas).mp hm0
      have hpost_meas : Measurable (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) :=
        hp_meas.mul ((hl_meas.comp (measurable_prodMk_right (y := a))).div_const _)
      have hzero : ∫⁻ x, bayesPosteriorDensity μ priorDens likelihoodDens x a ∂μ = 0 := by
        rw [lintegral_eq_zero_iff hpost_meas]
        filter_upwards [hae0] with x hx
        rcases mul_eq_zero.mp hx with hx0 | hx0
        · simp [bayesPosteriorDensity_def, hx0]
        · simp [bayesPosteriorDensity_def, hx0]
      rw [hzero]
      exact zero_le_one
    · by_cases hm_top : marginalDensity μ priorDens likelihoodDens a = ⊤
      · have hzero :
            (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) = fun _ ↦ 0 := by
          ext x
          rw [bayesPosteriorDensity_def, hm_top, ENNReal.div_top, mul_zero]
        rw [hzero, lintegral_zero]
        exact zero_le_one
      · rw [lintegral_bayesPosteriorDensity_eq_one μ ha_meas hm0 hm_top]
  have hη_fin : IsFiniteKernel η := ⟨1, ENNReal.one_lt_top, fun a ↦ hη_le a⟩
  have hmarg_ne_top : ∀ᵐ a ∂ν, marginalDensity μ priorDens likelihoodDens a ≠ ⊤ := by
    refine (ae_lt_top hmarg_meas (lt_top_iff_ne_top.mp ?_)).mono fun a ha ↦ ha.ne
    calc ∫⁻ a, marginalDensity μ priorDens likelihoodDens a ∂ν
        = (L ∘ₘ P) Set.univ := by
          rw [hmarg_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = ∫⁻ x, L x Set.univ ∂P := Measure.bind_apply MeasurableSet.univ L.aemeasurable
      _ = P Set.univ := by simp
      _ < ⊤ := measure_lt_top P Set.univ
  have hcomp : (L ∘ₘ P) ⊗ₘ η = (P ⊗ₘ L).map Prod.swap := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs]
    have hlhs_rew : (∫⁻ a in s, η a t ∂(L ∘ₘ P)) =
        ∫⁻ a in s, marginalDensity μ priorDens likelihoodDens a *
          ∫⁻ x in t, bayesPosteriorDensity μ priorDens likelihoodDens x a ∂μ ∂ν := by
      have hη_int : (∫⁻ a in s, η a t ∂(L ∘ₘ P)) =
          ∫⁻ a in s, ∫⁻ x in t, bayesPosteriorDensity μ priorDens likelihoodDens x a ∂μ ∂(L ∘ₘ P) :=
        setLIntegral_congr_fun hs fun a _ ↦ by rw [hη_eq a, withDensity_apply _ ht]
      have hpost_meas : Measurable (fun a ↦
          ∫⁻ x in t, bayesPosteriorDensity μ priorDens likelihoodDens x a ∂μ) := by
        refine Measurable.lintegral_prod_right' (ν := μ.restrict t)
          (f := fun p : A × X ↦ bayesPosteriorDensity μ priorDens likelihoodDens p.2 p.1) ?_
        exact (hp_meas.comp measurable_snd).mul
          ((hl_meas.comp measurable_swap).div (hmarg_meas.comp measurable_fst))
      rw [hη_int, hmarg_eq, setLIntegral_withDensity_eq_lintegral_mul₀
        hmarg_meas.aemeasurable hpost_meas.aemeasurable hs]
      rfl
    rw [hlhs_rew]
    have hrhs_rew : (∫⁻ x in t, L x s ∂P) =
        ∫⁻ a in s, ∫⁻ x in t, priorDens x * likelihoodDens x a ∂μ ∂ν := by
      have h1 : (fun x ↦ L x s) = (fun x ↦ ∫⁻ a in s, likelihoodDens x a ∂ν) := by
        ext x; rw [hL_eq x, withDensity_apply _ hs]
      simp_rw [h1, P]
      have hLs_meas : Measurable (fun x ↦ ∫⁻ a in s, likelihoodDens x a ∂ν) :=
        Measurable.lintegral_prod_right' (ν := ν.restrict s) hl_meas
      rw [setLIntegral_withDensity_eq_lintegral_mul₀
        hp_meas.aemeasurable hLs_meas.aemeasurable ht]
      have hprod : (∫⁻ x in t, (priorDens * fun y ↦ ∫⁻ a in s, likelihoodDens y a ∂ν) x ∂μ) =
          ∫⁻ x in t, ∫⁻ a in s, priorDens x * likelihoodDens x a ∂ν ∂μ := by
        refine setLIntegral_congr_fun ht (fun x _ ↦ ?_)
        simp only [Pi.mul_apply]
        exact (lintegral_const_mul _ (hl_meas.comp measurable_prodMk_left)).symm
      rw [hprod, lintegral_lintegral_swap]
      rw [Measure.prod_restrict]
      exact ((hp_meas.comp measurable_fst).mul hl_meas).aemeasurable.restrict
    rw [hrhs_rew, ← lintegral_indicator hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [hmarg_ne_top] with a ha_top
    by_cases has : a ∈ s
    · simp only [Set.indicator_of_mem has]
      have ha_meas : Measurable (fun x ↦ priorDens x * likelihoodDens x a) :=
        hp_meas.mul (hl_meas.comp (measurable_prodMk_right (y := a)))
      by_cases ha0 : marginalDensity μ priorDens likelihoodDens a = 0
      · have hae0 : ∀ᵐ x ∂μ, priorDens x * likelihoodDens x a = 0 :=
          (lintegral_eq_zero_iff ha_meas).mp ha0
        have hrhs0 : ∫⁻ x in t, priorDens x * likelihoodDens x a ∂μ = 0 := by
          rw [← lintegral_indicator ht, lintegral_eq_zero_iff (ha_meas.indicator ht)]
          filter_upwards [hae0] with x hx
          by_cases hxt : x ∈ t <;> simp [hxt, hx]
        simp [ha0, hrhs0]
      · have hrew : (fun x ↦ bayesPosteriorDensity μ priorDens likelihoodDens x a) =
            (fun x ↦ (priorDens x * likelihoodDens x a) *
              (marginalDensity μ priorDens likelihoodDens a)⁻¹) := by
          ext x
          rw [bayesPosteriorDensity_def, div_eq_mul_inv, mul_assoc]
        rw [hrew, ← lintegral_indicator ht, ← lintegral_indicator ht]
        simp_rw [Set.indicator_mul_const]
        rw [lintegral_mul_const _ (ha_meas.indicator ht), ← mul_assoc,
          mul_comm (marginalDensity _ _ _ _), mul_assoc,
          ENNReal.mul_inv_cancel ha0 ha_top, mul_one]
    · simp only [Set.indicator_of_notMem has]
  filter_upwards [ae_eq_posterior_of_compProd_eq hcomp] with a ha
  rw [← ha, hη_eq a]

end DensityBayesFormula

section DiscretePMFBayes

/-- Discrete Bayes posterior `PMF` $P(x \mid a) = P(x) \frac{P(a \mid x)}{P(a)}$ on countable or
lattice position and pointer spaces (`Eq. (8)`, `main.tex:300`). -/
@[expose]
noncomputable def bayesPosteriorPMF {X A : Type*} (p : PMF X) (L : X → PMF A)
    (a : A) (ha : (p.bind L) a ≠ 0) : PMF X :=
  ⟨fun x ↦ p x * (L x a / (p.bind L) a),
    CompleteLattice.summable.hasSum_iff.2 (by
      simp_rw [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right, ← PMF.bind_apply]
      exact ENNReal.mul_inv_cancel ha (PMF.apply_ne_top (p.bind L) a))⟩

/-- Pointwise evaluation of `bayesPosteriorPMF` (`Eq. (8)`, `main.tex:300`):
$P(x \mid a) = P(x) \frac{P(a \mid x)}{P(a)}$. -/
@[simp, grind =]
lemma bayesPosteriorPMF_apply {X A : Type*} (p : PMF X) (L : X → PMF A)
    (a : A) (ha : (p.bind L) a ≠ 0) (x : X) :
    bayesPosteriorPMF p L a ha x = p x * (L x a / (p.bind L) a) :=
  rfl

/-- Noiseless calibration limit (`main.tex:302–307`): when an amplifier maps positions $x$
deterministically via an injective map $f : \mathcal{X} \to \mathcal{A}$ ($L(x) = \delta_{f(x)}$),
observing $a = f(x)$ recovers the pre-existing ontic position $x$ with probability $1$. -/
theorem bayesPosteriorPMF_noiseless {X A : Type*} (p : PMF X) {f : X → A}
    (hf : Function.Injective f) {x : X} (hx : p x ≠ 0) :
    have ha : (p.bind (fun y ↦ PMF.pure (f y))) (f x) ≠ 0 := by
      rw [PMF.bind_apply]
      have hterm : p x * PMF.pure (f x) (f x) ≠ 0 := by simp [hx]
      intro h0
      have h0' : ∀ z, p z * PMF.pure (f z) (f x) = 0 := tsum_eq_zero_iff.mp h0
      exact hterm (h0' x)
    bayesPosteriorPMF p (fun y ↦ PMF.pure (f y)) (f x) ha = PMF.pure x := by
  intro ha
  ext y
  rw [bayesPosteriorPMF_apply, PMF.bind_apply]
  have hsum : (∑' z, p z * PMF.pure (f z) (f x)) = p x := by
    rw [tsum_eq_single x]
    · simp
    · intro z hz
      have hfz : f x ≠ f z := fun h ↦ hz (hf h.symm)
      simp [PMF.pure_apply_of_ne (f z) (f x) hfz]
  rw [hsum]
  by_cases hyx : y = x
  · subst hyx
    simp only [PMF.pure_apply_self, one_div]
    exact ENNReal.mul_inv_cancel hx (PMF.apply_ne_top p y)
  · have hfy : f x ≠ f y := fun h ↦ hyx (hf h.symm)
    simp [PMF.pure_apply_of_ne (f y) (f x) hfy, PMF.pure_apply_of_ne x y hyx]

end DiscretePMFBayes

end Papers.arxiv_2208_02156
