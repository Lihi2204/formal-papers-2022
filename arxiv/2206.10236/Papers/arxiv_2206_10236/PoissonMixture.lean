module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2206_10236.AltNormal

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Poisson Mixture Representations from Alternative Normal Representations

This module formalizes the Poisson mixture representation theory from Sections 2.3 and 3.4 of
Ludwig Baringhaus and Rudolf Grübel, *Mixture representations of noncentral distributions*
(`arXiv:2206.10236v1`, lines 427–466 and 660–681).

Given two families of discrete probability mass functions `{c_n : n ∈ ℕ}` and `{m_η : η > 0}` on
`ℕ` satisfying the Poisson mixture identity
`e^{-η} η^k / k! = ∑_{n=0}^∞ m_η(n) c_n(k)` for all `k ∈ ℕ` and `η > 0`, the forward direction
(`hasLaw_comp_poisson_of_poissonMixture`, `identDistrib_sq_add_of_poissonMixture`) shows that a
hierarchical random index `N = B_{M_η}` is `Poisson(η)`-distributed and induces a mixture
representation `(X + δ)^2 =_{\mathcal{D}} Y_{B_{M_η}}` of the noncentral chi-squared distribution
`χ²_1(δ^2)` with `η = δ^2 / 2`.

Conversely (`\label{thm:mixPo}`), from any admissible pair `(p, q, t₀)` (`IsAltNormalPair p q t₀`)
in the normal-case construction of `AltNormal.lean`, defining the conditional weights
`altNormalPoissonCompPMF p q c₀ n k` (`c_n(k)` on `n ∈ B` and an arbitrary PMF `c₀ n` for
`n ∉ B`) and `altNormalPoissonMixPMF p q t₀ η n := w_θ(n)` at `θ = u⁻¹(√(2η))` produces a valid
mixture representation of the Poisson family (`isPoissonMixtureRep_altNormal`).

## Main declarations

* `Papers.«arxiv-2206.10236».IsPoissonMixtureRep`: definition of a mixture
  representation `({c_n}, {m_η})` of the Poisson family on `ℕ` (`\label{eq:mixPo}`).
* `Papers.«arxiv-2206.10236».poissonMeasure_eq_bind_of_isPoissonMixtureRep`,
  `Papers.«arxiv-2206.10236».hasLaw_comp_poisson_of_poissonMixture`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_of_poissonMixture`: forward
  construction from a Poisson mixture representation to `N = B_{M_η} ~ Poisson(η)` and
  `(X + δ)^2 =_{\mathcal{D}} Z_{M_η}` with `Z_j = Y_{B_j}`.
* `Papers.«arxiv-2206.10236».altNormalPoissonCompPMF`,
  `Papers.«arxiv-2206.10236».altNormalPoissonMixPMF`,
  `Papers.«arxiv-2206.10236».hasSum_altNormalPoissonCompPMF`,
  `Papers.«arxiv-2206.10236».hasSum_altNormalPoissonMixPMF`,
  `Papers.«arxiv-2206.10236».hasSum_altNormalPoissonMix_eq_poisson`,
  `Papers.«arxiv-2206.10236».isPoissonMixtureRep_altNormal`: the converse theorem
  (`\label{thm:mixPo}`) proving that every admissible pair `(p, q, t₀)` yields a mixture
  representation of the Poisson family.

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`):
  - Section 2.3 (`\label{eq:mixPo}`, lines 433–449): `IsPoissonMixtureRep`,
    `poissonMeasure_eq_bind_of_isPoissonMixtureRep`, `hasLaw_comp_poisson_of_poissonMixture`,
    `identDistrib_sq_add_of_poissonMixture`.
  - Section 2.3 (`\label{thm:mixPo}`, lines 453–466) and Section 3.4 (lines 660–681):
    `altNormalPoissonCompPMF`, `altNormalPoissonMixPMF`, `hasSum_altNormalPoissonCompPMF`,
    `hasSum_altNormalPoissonMixPMF`, `hasSum_altNormalPoissonMix_eq_poisson`,
    `isPoissonMixtureRep_altNormal`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter Finset FormalMultilinearSeries MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Mixture representations of the Poisson family and forward direction -/

/-- A pair of families `{c_n : n ∈ ℕ}` and `{m_η : η > 0}` of probability mass functions on `ℕ`
forms a mixture representation of the Poisson family (`\label{eq:mixPo}`) when
`∑_{n=0}^∞ m_η(n) c_n(k) = e^{-η} η^k / k!` for all `η > 0` and `k ∈ ℕ`. -/
structure IsPoissonMixtureRep (c : ℕ → ℕ → ℝ) (m : ℝ → ℕ → ℝ) : Prop where
  /-- Nonnegativity of each component PMF `c_n`. -/
  c_nonneg : ∀ n k, 0 ≤ c n k
  /-- Each component PMF `c_n` sums to `1`. -/
  c_hasSum : ∀ n, HasSum (c n) 1
  /-- Nonnegativity of each mixing PMF `m_η` for `η > 0`. -/
  m_nonneg : ∀ ⦃η : ℝ⦄, 0 < η → ∀ n, 0 ≤ m η n
  /-- Each mixing PMF `m_η` sums to `1` for `η > 0`. -/
  m_hasSum : ∀ ⦃η : ℝ⦄, 0 < η → HasSum (m η) 1
  /-- Pointwise mixture identity (`\label{eq:mixPo}`). -/
  mix_eq : ∀ ⦃η : ℝ⦄, 0 < η → ∀ k : ℕ,
    HasSum (fun n ↦ m η n * c n k) (Real.exp (-η) * η ^ k / (Nat.factorial k : ℝ))

/-- Discrete measure on `ℕ` defined by a real weight function `w : ℕ → ℝ`. -/
def discreteWeightMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k

theorem discreteWeightMeasure_def (w : ℕ → ℝ) :
    discreteWeightMeasure w = Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k := (rfl)

/-- If `w ≥ 0` sums to `1`, then `discreteWeightMeasure w` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_discreteWeightMeasure {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) : IsProbabilityMeasure (discreteWeightMeasure w) := by
  constructor
  rw [discreteWeightMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Real singleton mass of `discreteWeightMeasure w` when `w ≥ 0`. -/
theorem discreteWeightMeasure_real_singleton {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (k : ℕ) :
    (discreteWeightMeasure w).real {k} = w k := by
  rw [measureReal_def, discreteWeightMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp [hw k]
  · intro j hj; simp [hj]

/-- Measure-level Poisson mixture identity: for any `IsPoissonMixtureRep c m` and `η > 0`,
`poissonMeasure η` equals
`(discreteWeightMeasure (m η)).bind (fun n ↦ discreteWeightMeasure (c n))`. -/
theorem poissonMeasure_eq_bind_of_isPoissonMixtureRep {c : ℕ → ℕ → ℝ} {m : ℝ → ℕ → ℝ}
    (h : IsPoissonMixtureRep c m) {η : ℝ≥0} (hη : 0 < (η : ℝ)) :
    poissonMeasure η =
      (discreteWeightMeasure (m η)).bind (fun n ↦ discreteWeightMeasure (c n)) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton k) Measurable.of_discrete.aemeasurable,
    lintegral_countable', poissonMeasure_singleton]
  have hterm : ∀ n : ℕ, discreteWeightMeasure (c n) {k} * discreteWeightMeasure (m η) {n} =
      ENNReal.ofReal (m η n * c n k) := fun n ↦ by
    have hc : discreteWeightMeasure (c n) {k} = ENNReal.ofReal (c n k) := by
      rw [discreteWeightMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
        tsum_eq_single k]
      · simp
      · intro j hj; simp [hj]
    have hm : discreteWeightMeasure (m η) {n} = ENNReal.ofReal (m η n) := by
      rw [discreteWeightMeasure_def, Measure.sum_apply _ (measurableSet_singleton n),
        tsum_eq_single n]
      · simp
      · intro j hj; simp [hj]
    rw [hc, hm, mul_comm, ← ENNReal.ofReal_mul (h.m_nonneg hη n)]
  simp_rw [hterm]
  have hmix := h.mix_eq hη k
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (h.m_nonneg hη n) (h.c_nonneg n k))
    hmix.summable, hmix.tsum_eq]

private lemma hasLaw_eval_discrete {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure ℕ} {K : ℕ → Measure α}
    {M : Ω → ℕ} {Z : ℕ → Ω → α}
    (hM : HasLaw M ρ P) (hZ : ∀ n, HasLaw (Z n) (K n) P)
    (hindep : IndepFun M (fun ω n ↦ Z n ω) P) :
    HasLaw (fun ω ↦ Z (M ω) ω) (ρ.bind K) P := by
  have hseq_meas : AEMeasurable (fun ω n ↦ Z n ω) P :=
    aemeasurable_pi_iff.2 fun n ↦ (hZ n).aemeasurable
  have heval_meas : Measurable fun z : ℕ × (ℕ → α) ↦ z.2 z.1 :=
    measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
  have hcomp := (hasLaw_map (P := ρ.prod (P.map fun ω n ↦ Z n ω)) heval_meas.aemeasurable).fun_comp
    (hindep.hasLaw_prod hM (hasLaw_map hseq_meas))
  refine ⟨hcomp.aemeasurable, hcomp.map_eq.trans ?_⟩
  let _ : IsProbabilityMeasure ρ := hM.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (P.map fun ω n ↦ Z n ω) :=
    (hasLaw_map hseq_meas).isProbabilityMeasure_iff.mp inferInstance
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
    heval_meas.aemeasurable]
  refine Measure.bind_congr_right (ae_of_all _ fun n ↦ ?_)
  dsimp only
  rw [Measure.map_map heval_meas measurable_prodMk_left]
  change Measure.map (fun f : ℕ → α ↦ f n) (P.map fun ω n ↦ Z n ω) = K n
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable hseq_meas]
  exact (hZ n).map_eq

/-- Forward random-variable Poisson construction (`arXiv:2206.10236v1`, lines 440–442):
if `({c_n}, {m_η})` is a mixture representation of the Poisson family, `B_n` has law
`discreteWeightMeasure (c n)` for each `n`, and `M_η` has law `discreteWeightMeasure (m η)`
independently of the sequence `(B_n)`, then `B_{M_η} ~ Poisson(η)`. -/
theorem hasLaw_comp_poisson_of_poissonMixture
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → ℕ → ℝ} {m : ℝ → ℕ → ℝ} (h : IsPoissonMixtureRep c m)
    {η : ℝ≥0} (hη : 0 < (η : ℝ)) {M : Ω → ℕ} {B : ℕ → Ω → ℕ}
    (hM : HasLaw M (discreteWeightMeasure (m η)) P)
    (hB : ∀ n, HasLaw (B n) (discreteWeightMeasure (c n)) P)
    (hindep : IndepFun M (fun ω n ↦ B n ω) P) :
    HasLaw (fun ω ↦ B (M ω) ω) (poissonMeasure η) P := by
  rw [poissonMeasure_eq_bind_of_isPoissonMixtureRep h hη]
  exact hasLaw_eval_discrete hM hB hindep

/-- Forward noncentral chi-squared mixture induced by a Poisson mixture representation
(`arXiv:2206.10236v1`, lines 442–449): setting `Z_j = Y_{B_j}` where `Y_k ~ χ²_{2k+1}`,
`B_j ~ c_j`, `M_η ~ m_η` (`η = δ^2 / 2`, `δ ≠ 0`), with `M_η`, `(B_j)`, and `(Y_k)` mutually
independent, we obtain `(X + δ)^2 =_{\mathcal{D}} Y_{B_{M_η}}`. -/
theorem identDistrib_sq_add_of_poissonMixture
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {c : ℕ → ℕ → ℝ} {m : ℝ → ℕ → ℝ} (h : IsPoissonMixtureRep c m)
    {δ : ℝ} (hδ : δ ≠ 0) {X : Ω → ℝ} {M : Ω' → ℕ} {B : ℕ → Ω' → ℕ} {Y : ℕ → Ω' → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hM : HasLaw M (discreteWeightMeasure (m (δ ^ 2 / 2))) P')
    (hB : ∀ n, HasLaw (B n) (discreteWeightMeasure (c n)) P')
    (hY : ∀ k, HasLaw (Y k) (chiSquaredMeasure (2 * k + 1)) P')
    (hMB_indep : IndepFun M (fun ω' n ↦ B n ω') P')
    (hMBY_indep : IndepFun (fun ω' ↦ (M ω', fun n ↦ B n ω')) (fun ω' k ↦ Y k ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2) (fun ω' ↦ Y (B (M ω') ω') ω') P P' := by
  let η : ℝ≥0 := ‖δ‖₊ ^ 2 / 2
  have hη_coe : (η : ℝ) = δ ^ 2 / 2 := by
    simp [η, NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  have hη_pos : 0 < (η : ℝ) := by rw [hη_coe]; positivity
  rw [← hη_coe] at hM
  have hN : HasLaw (fun ω' ↦ B (M ω') ω') (poissonMeasure η) P' :=
    hasLaw_comp_poisson_of_poissonMixture h hη_pos hM hB hMB_indep
  have heval_nat : Measurable fun z : ℕ × (ℕ → ℕ) ↦ z.2 z.1 :=
    measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
  have hNY_indep : IndepFun (fun ω' ↦ B (M ω') ω') (fun ω' k ↦ Y k ω') P' := by
    simpa only [Function.comp_def, id_eq] using hMBY_indep.comp heval_nat measurable_id
  have hRHS := hasLaw_eval_discrete hN hY hNY_indep
  have hbind : (poissonMeasure η).bind (fun k : ℕ ↦ chiSquaredMeasure (2 * k + 1)) =
      noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2) := by
    rw [noncentralChiSquaredMeasure_eq_sum zero_le_one]
    ext s hs
    rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable',
      Measure.sum_apply _ hs]
    refine tsum_congr fun k ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, mul_comm, show (1 : ℝ) + 2 * (k : ℝ) = 2 * (k : ℝ) + 1 by
      ring]
  rw [hbind] at hRHS
  have hLHS : HasLaw (fun ω ↦ (X ω + δ) ^ 2) (noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2)) P := by
    have h1 : (gaussianReal 0 1).map (fun x ↦ δ + 1 * x) = gaussianReal δ 1 := by
      simpa using gaussianReal_map_const_add_const_mul 0 1 δ 1
    have hshift : HasLaw (fun ω ↦ X ω + δ) (gaussianReal δ 1) P :=
      ((HasLaw.mk (by fun_prop) h1).fun_comp hX).congr (ae_of_all _ fun ω ↦ by ring)
    exact (HasLaw.mk (by fun_prop) (gaussianReal_map_sq_noncentral δ)).fun_comp hshift
  exact hLHS.identDistrib hRHS

/-! ### 2. Converse theorem: Poisson mixtures from alternative normal representations -/

/-- Component PMF `c_n(k)` from Theorem `\label{thm:mixPo}`: for `n ∈ altNormalSupport p q`,
`c_n(k) = (b_n k! 2^k)⁻¹ ∑_{l=2k}^n p_l^{*2k} q_{n-l}` if `2k ≤ n` and `0` otherwise; for
`n ∉ altNormalSupport p q`, `c_n(k) = c₀ n k` for an arbitrary fallback family `c₀`. -/
def altNormalPoissonCompPMF (p q : ℕ → ℝ) (c₀ : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ := by
  classical
  exact if n ∈ altNormalSupport p q then
    if 2 * k ≤ n then
      (altNormalCoeff p q n * (Nat.factorial k : ℝ) * 2 ^ k)⁻¹ *
        ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)
    else 0
  else c₀ n k

theorem altNormalPoissonCompPMF_of_mem_of_le {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ} {n k : ℕ}
    (hn : n ∈ altNormalSupport p q) (hk : 2 * k ≤ n) :
    altNormalPoissonCompPMF p q c₀ n k =
      (altNormalCoeff p q n * (Nat.factorial k : ℝ) * 2 ^ k)⁻¹ *
        ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l) := by
  unfold altNormalPoissonCompPMF
  rw [ite_eq_left hn, ite_eq_left hk]

theorem altNormalPoissonCompPMF_of_mem_of_gt {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ} {n k : ℕ}
    (hn : n ∈ altNormalSupport p q) (hk : n < 2 * k) :
    altNormalPoissonCompPMF p q c₀ n k = 0 := by
  unfold altNormalPoissonCompPMF
  rw [ite_eq_left hn, ite_eq_right (not_le.mpr hk)]

theorem altNormalPoissonCompPMF_of_notMem {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ} {n k : ℕ}
    (hn : n ∉ altNormalSupport p q) :
    altNormalPoissonCompPMF p q c₀ n k = c₀ n k := by
  unfold altNormalPoissonCompPMF
  rw [ite_eq_right hn]

/-- Mixing PMF `m_η(n) = w_θ(n)` from Theorem `\label{thm:mixPo}`, where
`θ = u⁻¹(√(2η))` (`η = u(θ)^2 / 2`). -/
def altNormalPoissonMixPMF (p q : ℕ → ℝ) (t₀ : ℝ≥0∞) (η : ℝ) (n : ℕ) : ℝ :=
  altNormalWeight p q (altNormalTheta p q t₀ (Real.sqrt (2 * η))) n

theorem altNormalPoissonMixPMF_def (p q : ℕ → ℝ) (t₀ : ℝ≥0∞) (η : ℝ) (n : ℕ) :
    altNormalPoissonMixPMF p q t₀ η n =
      altNormalWeight p q (altNormalTheta p q t₀ (Real.sqrt (2 * η))) n := (rfl)

/-- Nonnegativity of `altNormalPoissonCompPMF p q c₀ n k`. -/
theorem altNormalPoissonCompPMF_nonneg {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m) (hc₀ : ∀ n k, 0 ≤ c₀ n k) (n k : ℕ) :
    0 ≤ altNormalPoissonCompPMF p q c₀ n k := by
  by_cases hn : n ∈ altNormalSupport p q
  · by_cases hk : 2 * k ≤ n
    · rw [altNormalPoissonCompPMF_of_mem_of_le hn hk]
      refine mul_nonneg (inv_nonneg.mpr ?_) ?_
      · exact mul_nonneg (mul_nonneg (altNormalCoeff_nonneg hp hq n) (Nat.cast_nonneg _))
          (by positivity)
      · exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (seqConvPower_nonneg hp (2 * k) l) (hq (n - l))
    · rw [altNormalPoissonCompPMF_of_mem_of_gt hn (not_le.mp hk)]
  · rw [altNormalPoissonCompPMF_of_notMem hn]
    exact hc₀ n k

/-- Each `altNormalPoissonCompPMF p q c₀ n` sums to `1`. -/
theorem hasSum_altNormalPoissonCompPMF {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ}
    (hc₀_sum : ∀ n, HasSum (c₀ n) 1) (n : ℕ) :
    HasSum (altNormalPoissonCompPMF p q c₀ n) 1 := by
  by_cases hn : n ∈ altNormalSupport p q
  · have hfin : HasSum (altNormalPoissonCompPMF p q c₀ n)
        (∑ k ∈ Finset.range (n / 2 + 1), altNormalPoissonCompPMF p q c₀ n k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        exact altNormalPoissonCompPMF_of_mem_of_gt hn (by omega)
    have hbn_pos : 0 < altNormalCoeff p q n := mem_altNormalSupport_iff.mp hn
    have hsum_eq : ∑ k ∈ Finset.range (n / 2 + 1), altNormalPoissonCompPMF p q c₀ n k = 1 := by
      have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
          altNormalPoissonCompPMF p q c₀ n k =
            (altNormalCoeff p q n)⁻¹ *
              ((∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
                ((Nat.factorial k : ℝ) * 2 ^ k)) := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [altNormalPoissonCompPMF_of_mem_of_le hn (by omega)]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← altNormalCoeff_def,
        inv_mul_cancel₀ hbn_pos.ne']
    rwa [hsum_eq] at hfin
  · exact (hc₀_sum n).congr_fun fun k ↦ altNormalPoissonCompPMF_of_notMem hn

/-- Nonnegativity of `altNormalPoissonMixPMF p q t₀ η n` for `η > 0`. -/
theorem altNormalPoissonMixPMF_nonneg {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {η : ℝ} (hη : 0 < η) (n : ℕ) : 0 ≤ altNormalPoissonMixPMF p q t₀ η n := by
  have hδ : Real.sqrt (2 * η) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨hθ0, _, _⟩ := altNormalTheta_spec h hδ
  exact altNormalWeight_nonneg h hθ0 n

/-- Each mixing PMF `altNormalPoissonMixPMF p q t₀ η` (`η > 0`) sums to `1`. -/
theorem hasSum_altNormalPoissonMixPMF {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {η : ℝ} (hη : 0 < η) : HasSum (altNormalPoissonMixPMF p q t₀ η) 1 := by
  have hδ : Real.sqrt (2 * η) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨hθ0, hθt₀, _⟩ := altNormalTheta_spec h hδ
  exact hasSum_altNormalWeight h hθ0 hθt₀

/-- Relation between `altNormalDensityReal p q n` and `altNormalPoissonCompPMF p q c₀ n` on
`n ∈ B`. -/
private lemma altNormalDensityReal_eq_sum_comp {p q : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ} {n : ℕ}
    (hn : n ∈ altNormalSupport p q) (x : ℝ) :
    altNormalDensityReal p q n x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        altNormalPoissonCompPMF p q c₀ n k * chiSquaredPDFReal (2 * k + 1) x := by
  rw [altNormalDensityReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [altNormalPoissonCompPMF_of_mem_of_le hn (by omega)]
  ring

/-- Helper: rewriting `m_η(n) * h_n(x)` as `∑' k, m_η(n) * c_n(k) * g_{2k+1}(x)` for every `n`. -/
private lemma altNormalWeight_mul_densityReal_eq_tsum {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {c₀ : ℕ → ℕ → ℝ} {η : ℝ} (hη : 0 < η) (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ altNormalPoissonMixPMF p q t₀ η n *
        altNormalPoissonCompPMF p q c₀ n k * chiSquaredPDFReal (2 * k + 1) x)
      (altNormalPoissonMixPMF p q t₀ η n * altNormalDensityReal p q n x) := by
  have hδ : Real.sqrt (2 * η) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨hθ0, hθt₀, _⟩ := altNormalTheta_spec h hδ
  by_cases hn : n ∈ altNormalSupport p q
  · rw [altNormalDensityReal_eq_sum_comp (c₀ := c₀) hn x, Finset.mul_sum]
    have hfin : HasSum (fun k : ℕ ↦ altNormalPoissonMixPMF p q t₀ η n *
          altNormalPoissonCompPMF p q c₀ n k * chiSquaredPDFReal (2 * k + 1) x)
        (∑ k ∈ Finset.range (n / 2 + 1), altNormalPoissonMixPMF p q t₀ η n *
          altNormalPoissonCompPMF p q c₀ n k * chiSquaredPDFReal (2 * k + 1) x) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [altNormalPoissonCompPMF_of_mem_of_gt hn (by omega), mul_zero, zero_mul]
    have hsum_eq : ∑ k ∈ Finset.range (n / 2 + 1),
        altNormalPoissonMixPMF p q t₀ η n * altNormalPoissonCompPMF p q c₀ n k *
          chiSquaredPDFReal (2 * k + 1) x =
        ∑ k ∈ Finset.range (n / 2 + 1),
          altNormalPoissonMixPMF p q t₀ η n *
            (altNormalPoissonCompPMF p q c₀ n k * chiSquaredPDFReal (2 * k + 1) x) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hsum_eq] at hfin
  · have hw0 : altNormalPoissonMixPMF p q t₀ η n = 0 := by
      rw [altNormalPoissonMixPMF_def]
      exact le_antisymm (not_lt.mp ((altNormalWeight_pos_iff h hθ0 hθt₀ n).not.mpr hn))
        (altNormalWeight_nonneg h hθ0 n)
    simp [hw0]

/-- Key power-series coefficient comparison (`\label{thm:mixPo}`, Section 3.4, lines 662–681):
for every admissible pair `(p, q, t₀)`, fallback PMF family `c₀`, `η > 0`, and `k : ℕ`,
`∑_{n=0}^∞ m_η(n) c_n(k) = e^{-η} η^k / k!`. -/
theorem hasSum_altNormalPoissonMix_eq_poisson {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {c₀ : ℕ → ℕ → ℝ} (hc₀_nn : ∀ n k, 0 ≤ c₀ n k)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    HasSum (fun n : ℕ ↦ altNormalPoissonMixPMF p q t₀ η n * altNormalPoissonCompPMF p q c₀ n k)
      (Real.exp (-η) * η ^ k / (Nat.factorial k : ℝ)) := by
  set δ := Real.sqrt (2 * η)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
  have hη_eq : δ ^ 2 / 2 = η := by linarith
  have hm_nn : ∀ n, 0 ≤ altNormalPoissonMixPMF p q t₀ η n := altNormalPoissonMixPMF_nonneg h hη
  have hc_nn : ∀ n j, 0 ≤ altNormalPoissonCompPMF p q c₀ n j :=
    altNormalPoissonCompPMF_nonneg h.p_nonneg h.q_nonneg hc₀_nn
  have hdouble : ∀ x : ℝ, 0 < x →
      let F : ℕ × ℕ → ℝ := fun nj ↦
        altNormalPoissonMixPMF p q t₀ η nj.1 *
          altNormalPoissonCompPMF p q c₀ nj.1 nj.2 * chiSquaredPDFReal (2 * nj.2 + 1) x
      Summable F ∧
        (∑' j : ℕ, (∑' n : ℕ, altNormalPoissonMixPMF p q t₀ η n *
            altNormalPoissonCompPMF p q c₀ n j) * chiSquaredPDFReal (2 * j + 1) x) =
          noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x := by
    intro x hx
    set F : ℕ × ℕ → ℝ := fun nj ↦
      altNormalPoissonMixPMF p q t₀ η nj.1 *
        altNormalPoissonCompPMF p q c₀ nj.1 nj.2 * chiSquaredPDFReal (2 * nj.2 + 1) x
    have hF_nn : ∀ nj, 0 ≤ F nj := fun nj ↦
      mul_nonneg (mul_nonneg (hm_nn nj.1) (hc_nn nj.1 nj.2))
        (chiSquaredPDFReal_nonneg (by positivity) x)
    have hrow : ∀ n, HasSum (fun j ↦ F (n, j))
        (altNormalPoissonMixPMF p q t₀ η n * altNormalDensityReal p q n x) := fun n ↦
      altNormalWeight_mul_densityReal_eq_tsum h hη n x
    have houter : HasSum (fun n ↦ altNormalPoissonMixPMF p q t₀ η n * altNormalDensityReal p q n x)
        (noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) :=
      hasSum_altNormalWeight_mul_density h hδ_pos.ne' hx
    have hF_sum : Summable F := by
      rw [summable_prod_of_nonneg hF_nn]
      refine ⟨fun n ↦ (hrow n).summable, ?_⟩
      exact houter.summable.congr fun n ↦ ((hrow n).tsum_eq).symm
    refine ⟨hF_sum, ?_⟩
    have hcomm : ∑' j : ℕ, ∑' n : ℕ, F (n, j) = ∑' n : ℕ, ∑' j : ℕ, F (n, j) := by
      rw [← hF_sum.tsum_prod' (fun n ↦ hF_sum.prod_factor n), ← (Equiv.prodComm ℕ ℕ).tsum_eq F]
      exact (hF_sum.prod_symm.tsum_prod' (fun j ↦ hF_sum.prod_symm.prod_factor j)).symm
    have hlhs : ∑' j : ℕ, (∑' n : ℕ, altNormalPoissonMixPMF p q t₀ η n *
        altNormalPoissonCompPMF p q c₀ n j) * chiSquaredPDFReal (2 * j + 1) x =
        ∑' j : ℕ, ∑' n : ℕ, F (n, j) := by
      refine tsum_congr fun j ↦ ?_
      rw [← tsum_mul_right]
    rw [hlhs, hcomm]
    calc
      ∑' n : ℕ, ∑' j : ℕ, F (n, j) =
          ∑' n : ℕ, altNormalPoissonMixPMF p q t₀ η n * altNormalDensityReal p q n x :=
        tsum_congr fun n ↦ (hrow n).tsum_eq
      _ = noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x := houter.tsum_eq
  set S : ℕ → ℝ := fun j ↦
    ∑' n : ℕ, altNormalPoissonMixPMF p q t₀ η n * altNormalPoissonCompPMF p q c₀ n j
  set A : ℕ → ℝ := fun j ↦
    (Real.exp (-η) * η ^ j / (Nat.factorial j : ℝ)) /
      (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2))
  set B : ℕ → ℝ := fun j ↦ S j / (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2))
  have hS_summable : ∀ j, Summable fun n : ℕ ↦
      altNormalPoissonMixPMF p q t₀ η n * altNormalPoissonCompPMF p q c₀ n j := fun j ↦ by
    have h1 := (hdouble 1 one_pos).1.prod_symm.prod_factor j
    have hg1_pos : 0 < chiSquaredPDFReal (2 * j + 1) 1 := by
      rw [chiSquaredPDFReal_odd j one_pos]
      have hG : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    refine (h1.mul_right (chiSquaredPDFReal (2 * j + 1) 1)⁻¹).congr fun n ↦ ?_
    exact mul_inv_cancel_right₀ hg1_pos.ne' _
  have hA_nn : ∀ j, 0 ≤ A j := fun j ↦ by
    have hG : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ by
    have hG : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hm_nn n) (hc_nn n j)) (by positivity)
  have hscale : ∀ (j : ℕ) {x : ℝ}, 0 < x →
      Real.sqrt (2 * x) * Real.exp (x / 2) * chiSquaredPDFReal (2 * j + 1) x =
        x ^ j / (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2)) := fun j {x} hx ↦ by
    rw [chiSquaredPDFReal_odd j hx]
    have hx_rpow : x ^ ((j : ℝ) - 1 / 2) = x ^ j / Real.sqrt x := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have h2_rpow : (2 : ℝ) ^ ((j : ℝ) + 1 / 2) = 2 ^ j * Real.sqrt 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hsqrt2x : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul two_pos.le x
    have hexp_mul : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    rw [hx_rpow, h2_rpow, hsqrt2x]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hG : Real.Gamma ((j : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    calc
      Real.sqrt 2 * Real.sqrt x * Real.exp (x / 2) *
          (x ^ j / Real.sqrt x * Real.exp (-x / 2) /
            (2 ^ j * Real.sqrt 2 * Real.Gamma ((j : ℝ) + 1 / 2))) =
        (Real.exp (x / 2) * Real.exp (-x / 2)) *
          ((Real.sqrt 2 * Real.sqrt x * (x ^ j / Real.sqrt x)) /
            (2 ^ j * Real.sqrt 2 * Real.Gamma ((j : ℝ) + 1 / 2))) := by ring
      _ = x ^ j / (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2)) := by
        rw [hexp_mul, one_mul]
        field_simp [hs2, hsx, h2j, hG]
  have hA_hasSum : ∀ {x : ℝ}, 0 < x →
      HasSum (fun j : ℕ ↦ A j * x ^ j)
        (Real.sqrt (2 * x) * Real.exp (x / 2) * noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) := by
    intro x hx
    have hsum_cl : HasSum (fun j : ℕ ↦
        (poissonMeasure (‖δ‖₊ ^ 2 / 2)).real {j} * chiSquaredPDFReal (1 + 2 * (j : ℝ)) x)
        (noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) := by
      rw [noncentralChiSquaredPDFReal_of_pos zero_le_one hx]
      exact (summable_poisson_mul_chiSquaredPDFReal 1 (‖δ‖₊ ^ 2) hx).hasSum
    have hmul := hsum_cl.mul_left (Real.sqrt (2 * x) * Real.exp (x / 2))
    refine hmul.congr_fun fun j ↦ ?_
    have hl : ((‖δ‖₊ ^ 2 / 2 : ℝ≥0) : ℝ) = η := by
      rw [← hη_eq]
      simp [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
    rw [poissonMeasure_real_singleton, hl, show (1 : ℝ) + 2 * (j : ℝ) = 2 * (j : ℝ) + 1 by ring]
    symm
    calc
      Real.sqrt (2 * x) * Real.exp (x / 2) *
          (Real.exp (-η) * η ^ j / (Nat.factorial j : ℝ) * chiSquaredPDFReal (2 * j + 1) x) =
        (Real.exp (-η) * η ^ j / (Nat.factorial j : ℝ)) *
          (Real.sqrt (2 * x) * Real.exp (x / 2) * chiSquaredPDFReal (2 * j + 1) x) := by ring
      _ = (Real.exp (-η) * η ^ j / (Nat.factorial j : ℝ)) *
          (x ^ j / (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2))) := by rw [hscale j hx]
      _ = A j * x ^ j := by simp only [A]; ring
  have hB_hasSum : ∀ {x : ℝ}, 0 < x →
      HasSum (fun j : ℕ ↦ B j * x ^ j)
        (Real.sqrt (2 * x) * Real.exp (x / 2) * noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) := by
    intro x hx
    obtain ⟨hF_sum, hF_eq⟩ := hdouble x hx
    have hsum_mix : HasSum (fun j : ℕ ↦ S j * chiSquaredPDFReal (2 * j + 1) x)
        (noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) := by
      rw [← hF_eq]
      have hsumm : Summable fun j : ℕ ↦ S j * chiSquaredPDFReal (2 * j + 1) x := by
        refine (hF_sum.prod_symm.prod).congr fun j ↦ ?_
        dsimp only [S]
        rw [← tsum_mul_right]
        rfl
      exact hsumm.hasSum
    have hmul := hsum_mix.mul_left (Real.sqrt (2 * x) * Real.exp (x / 2))
    refine hmul.congr_fun fun j ↦ ?_
    symm
    calc
      Real.sqrt (2 * x) * Real.exp (x / 2) * (S j * chiSquaredPDFReal (2 * j + 1) x) =
        S j * (Real.sqrt (2 * x) * Real.exp (x / 2) * chiSquaredPDFReal (2 * j + 1) x) := by
        ring
      _ = S j * (x ^ j / (2 ^ j * Real.Gamma ((j : ℝ) + 1 / 2))) := by rw [hscale j hx]
      _ = B j * x ^ j := by simp only [B]; ring
  have hfps_of_nonneg : ∀ (a : ℕ → ℝ), (∀ j, 0 ≤ a j) → Summable a →
      HasFPowerSeriesOnBall (fun x : ℝ ↦ ∑' j : ℕ, a j * x ^ j) (ofScalars ℝ a) 0 1 := by
    intro a ha hsum
    have hrad : (1 : ℝ≥0∞) ≤ (ofScalars ℝ a).radius := by
      refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ le_radius_of_summable_norm _ ?_
      have hr_le : (r : ℝ) ≤ 1 := by exact_mod_cast hr1.le
      refine hsum.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      rw [ofScalars_norm, Real.norm_of_nonneg (ha j)]
      exact mul_le_of_le_one_right (ha j) (pow_le_one₀ r.coe_nonneg hr_le)
    refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs] at hy
    have hnorm : Summable fun j ↦ ‖a j * y ^ j‖ := by
      refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (ha j), norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (ha j) (pow_le_one₀ (abs_nonneg y) hy.le)
    simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using hnorm.of_norm.hasSum
  have hA_fps := hfps_of_nonneg A hA_nn (by simpa using (hA_hasSum one_pos).summable)
  have hB_fps := hfps_of_nonneg B hB_nn (by simpa using (hB_hasSum one_pos).summable)
  have heq_pos : (fun x : ℝ ↦ ∑' j : ℕ, A j * x ^ j) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x : ℝ ↦ ∑' j : ℕ, B j * x ^ j := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hA_hasSum hx).tsum_eq, (hB_hasSum hx).tsum_eq]
  have hA_ana : AnalyticOnNhd ℝ (fun x : ℝ ↦ ∑' j : ℕ, A j * x ^ j) (Metric.eball 0 1) :=
    hA_fps.analyticOnNhd
  have hB_ana : AnalyticOnNhd ℝ (fun x : ℝ ↦ ∑' j : ℕ, B j * x ^ j) (Metric.eball 0 1) :=
    hB_fps.analyticOnNhd
  have h0_mem : (0 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := Metric.mem_eball_self zero_lt_one
  have hfreq : ∃ᶠ x in 𝓝[≠] (0 : ℝ),
      (∑' j : ℕ, A j * x ^ j) = ∑' j : ℕ, B j * x ^ j := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact Filter.Frequently.filter_mono heq_pos.frequently hle
  have heq_ball : EqOn (fun x : ℝ ↦ ∑' j : ℕ, A j * x ^ j)
      (fun x : ℝ ↦ ∑' j : ℕ, B j * x ^ j) (Metric.eball 0 1) :=
    hA_ana.eqOn_of_preconnected_of_frequently_eq hB_ana
      (convex_eball (0 : ℝ) 1).isPreconnected h0_mem hfreq
  have hseries_eq : ofScalars ℝ A = ofScalars ℝ B :=
    (hA_fps.hasFPowerSeriesAt).eq_formalMultilinearSeries
      ((hB_fps.congr heq_ball.symm).hasFPowerSeriesAt)
  have hAk_eq_Bk : A k = B k := by
    have hpt := DFunLike.congr_fun (congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p k)
      hseries_eq) (fun _ : Fin k ↦ (1 : ℝ))
    simpa [ofScalars_apply_eq] using hpt
  have hden_ne : (2 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := by
    have hG : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hS_eq : S k = Real.exp (-η) * η ^ k / (Nat.factorial k : ℝ) := by
    have hmul := congrArg (· * (2 ^ k * Real.Gamma ((k : ℝ) + 1 / 2))) hAk_eq_Bk.symm
    simpa only [A, B, div_mul_cancel₀ _ hden_ne] using hmul
  rw [← hS_eq]
  exact (hS_summable k).hasSum

/-- **Theorem `\label{thm:mixPo}`**: every admissible pair `(p, q, t₀)` (`IsAltNormalPair p q t₀`)
together with any fallback family of probability mass functions `c₀` on `ℕ \ B` yields a mixture
representation `IsPoissonMixtureRep` of the Poisson family on `ℕ`. -/
theorem isPoissonMixtureRep_altNormal {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {c₀ : ℕ → ℕ → ℝ} (hc₀_nn : ∀ n k, 0 ≤ c₀ n k) (hc₀_sum : ∀ n, HasSum (c₀ n) 1) :
    IsPoissonMixtureRep (altNormalPoissonCompPMF p q c₀) (altNormalPoissonMixPMF p q t₀) where
  c_nonneg := altNormalPoissonCompPMF_nonneg h.p_nonneg h.q_nonneg hc₀_nn
  c_hasSum := hasSum_altNormalPoissonCompPMF hc₀_sum
  m_nonneg := fun _ hη ↦ altNormalPoissonMixPMF_nonneg h hη
  m_hasSum := fun _ hη ↦ hasSum_altNormalPoissonMixPMF h hη
  mix_eq := fun _ hη k ↦ hasSum_altNormalPoissonMix_eq_poisson h hc₀_nn hη k

end Papers.arxiv_2206_10236
