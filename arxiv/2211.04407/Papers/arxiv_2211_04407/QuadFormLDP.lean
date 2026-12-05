module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.HelmertLaplace
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Quadratic-Form Large Deviation Principle and Universal Exponential Tail Bound

This module formalizes Section 8 (–, lines 1271–1525) of
Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower Bounds via Infinite Constellations*
(`arXiv:2211.04407`, `multipack-ppp-journal-mod2.tex`).

## Mathematical overview

1. **Uniform cube probability measure and coordinate transposition**:
   - `uniformScaledCubeMeasure n K`: normalized Lebesgue probability measure on $[-K, K]^n$,
     atomless (`NullSingletonClass`) when $n \ge 1$ and supported on `scaledCube n K`.
   - `transposeMeasurableEquiv`, `measurePreserving_transposeMeasurableEquiv`, and
     `measure_pi_listAvgRadSq_le_eq`: measure-preserving coordinate transposition relating
     $L$ i.i.d. points in $[-K, K]^n$ to $n$ i.i.d. evaluations of `centeringQuadForm` on
     $[-K, K]^L$.
2. **Exact universal non-asymptotic Chernoff upper bound (`measure_pi_listAvgRadSq_le_exp_bound`)**:
   - Using `scaledCube_mgf_le` at $\lambda^* = \frac{L-1}{2LN}$ and Cramér's non-asymptotic
     Chernoff bound (`prob_empiricalMean_le_le_exp_cramerRateNeg`), establishes
     $$\mathbb{P}_K\bigl(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le nN\bigr) \le
       \exp(-n\,E(K))$$
     for **every** $n \ge 1$, $L \ge 2$, $K > 0$, $N > 0$, with zero $o(n)$ error term.
3. **Fixed-$K$ Cramér LDP and large-$K$ Laplace rate limit**:
   - Exact mean $\mathbb{E}_K[g(X)] = \frac{L - 1}{3} K^2$
     (`integral_centeringQuadForm_uniformScaledCubeMeasure`), finiteness and convexity of the
     rate function below the mean, and fixed-$K$ large deviation limit
     (`\eqref{eqn:ldp-to-be-cont}`).
   - Large-$K$ Laplace rate limit (`\eqref{eqn:lapace-result}`–`\eqref{eqn:ldp-result}`):
     $\lim_{K \to \infty} \bigl(I_K^-(LN) - (L - 1)\ln(2K)\bigr) =
       \frac{L-1}{2}\ln\frac{L-1}{2\pi\mathrm{e}NL} - \frac{1}{2}\ln L$.
4. **Erratum disproofs for Lemma  (lines 1277–1286)**:
   - `not_avgRadExponent_pos_sign`: the positive sign $+n E(K)$ on line 1280 contradicts
     $\mathbb{P} \le 1$ (and exponential decay $\le \mathrm{e}^{-n E(K)}$) once $E(K) > 0$.
   - `prob_avgRadSq_le_eq_one_and_avgRadExponent_neg`: even after correcting the sign to
     $-n E(K)$, the $o(n)$ error term cannot be independent of $K$ for fixed $K$ (at $L = 2$,
     $K = 1$, $N = 2$, the probability equals $1$ for every $n \ge 1$, whereas $-E(1) > 0$).

## Main declarations

- `Papers.arxiv_2211_04407.uniformScaledCubeMeasure`,
  `Papers.arxiv_2211_04407.isProbabilityMeasure_uniformScaledCubeMeasure`,
  `Papers.arxiv_2211_04407.nullSingletonClass_uniformScaledCubeMeasure`
- `Papers.arxiv_2211_04407.transposeMeasurableEquiv`,
  `Papers.arxiv_2211_04407.measurePreserving_transposeMeasurableEquiv`,
  `Papers.arxiv_2211_04407.measure_pi_listAvgRadSq_le_eq`
- `Papers.arxiv_2211_04407.avgRadExponent`,
  `Papers.arxiv_2211_04407.le_cramerRateNeg_centeringQuadForm`,
  `Papers.arxiv_2211_04407.measure_pi_listAvgRadSq_le_exp_bound`
- `Papers.arxiv_2211_04407.integral_centeringQuadForm_uniformScaledCubeMeasure`,
  `Papers.arxiv_2211_04407.tendsto_inv_mul_log_prob_listAvgRadSq_le`,
  `Papers.arxiv_2211_04407.tendsto_cramerRateNeg_sub_log`
- `Papers.arxiv_2211_04407.not_avgRadExponent_pos_sign`,
  `Papers.arxiv_2211_04407.prob_avgRadSq_le_eq_one_and_avgRadExponent_neg`

## Source correspondence

- `\eqref{eqn:apply-avg-rad-alternative}`–`\eqref{eqn:ppp-to-bound-clean}`:
  `transposeMeasurableEquiv`, `measurePreserving_transposeMeasurableEquiv`,
  `measure_pi_listAvgRadSq_le_eq`
-  (`\eqref{eqn:ldp-to-be-cont}`):
  `integral_centeringQuadForm_uniformScaledCubeMeasure`, `tendsto_inv_mul_log_prob_listAvgRadSq_le`
-  (`\eqref{eqn:to-be-max}`–`\eqref{eqn:ldp-result}`):
  `avgRadExponent`, `le_cramerRateNeg_centeringQuadForm`,
  `measure_pi_listAvgRadSq_le_exp_bound`, `tendsto_cramerRateNeg_sub_log`
-  (Erratum):
  `not_avgRadExponent_pos_sign`, `prob_avgRadSq_le_eq_one_and_avgRadExponent_neg`

## Formalization Notes

- Lemma  (lines 1277–1286) states
  $\mathbb{P}(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le nN) = \mathrm{e}^{n E(K) + o(n)}$
  with positive sign $+n E(K)$ and claims the $o(n)$ error term is independent of $K$. Both
  claims are refuted (`not_avgRadExponent_pos_sign`,
  `prob_avgRadSq_le_eq_one_and_avgRadExponent_neg`), while the exact non-asymptotic upper bound
  $\le \mathrm{e}^{-n E(K)}$ (`measure_pi_listAvgRadSq_le_exp_bound`), fixed-$K$ Cramér limit
  (`tendsto_inv_mul_log_prob_listAvgRadSq_le`), and large-$K$ rate limit
  (`tendsto_cramerRateNeg_sub_log`) hold. Documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Uniform Measure on `[-K, K]^n` and Coordinate Transposition -/

section UniformCubeAndTranspose

/-- The uniform Lebesgue probability measure on `scaledCube n K` ($[-K, K]^n$). -/
def uniformScaledCubeMeasure (n : ℕ) (K : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (ENNReal.ofReal ((2 * K) ^ n))⁻¹ • volume.restrict (scaledCube n K)

/-- Definitional unfolding of `uniformScaledCubeMeasure`. -/
theorem uniformScaledCubeMeasure_def (n : ℕ) (K : ℝ) :
    uniformScaledCubeMeasure n K =
      (ENNReal.ofReal ((2 * K) ^ n))⁻¹ • volume.restrict (scaledCube n K) := by rfl

/-- Compactness of `scaledCube n K` for every $n \in \mathbb{N}$ and $K \in \mathbb{R}$. -/
theorem isCompact_scaledCube (n : ℕ) (K : ℝ) : IsCompact (scaledCube n K) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have himg : scaledCube n K = e '' Set.pi univ (fun _ : Fin n ↦ Icc (-K) K) := by
    ext x
    simp only [mem_scaledCube, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

/-- For $K > 0$, `uniformScaledCubeMeasure n K` is a probability measure. -/
theorem isProbabilityMeasure_uniformScaledCubeMeasure {n : ℕ} {K : ℝ} (hK : 0 < K) :
    IsProbabilityMeasure (uniformScaledCubeMeasure n K) := by
  refine ⟨?_⟩
  rw [uniformScaledCubeMeasure_def, smul_apply, Measure.restrict_apply_univ,
    volume_scaledCube hK.le, smul_eq_mul]
  have hpos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- `uniformScaledCubeMeasure n K` assigns measure zero to the complement of `scaledCube n K`. -/
theorem uniformScaledCubeMeasure_compl_eq_zero (n : ℕ) (K : ℝ) :
    uniformScaledCubeMeasure n K (scaledCube n K)ᶜ = 0 := by
  rw [uniformScaledCubeMeasure_def, smul_apply,
    Measure.restrict_apply (isCompact_scaledCube n K).measurableSet.compl,
    compl_inter_self, measure_empty, smul_zero]

/-- For $n \ge 1$ and any $K \in \mathbb{R}$, `uniformScaledCubeMeasure n K` has no atoms
(`NullSingletonClass`). -/
theorem nullSingletonClass_uniformScaledCubeMeasure {n : ℕ} (hn : 1 ≤ n) (K : ℝ) :
    NullSingletonClass (uniformScaledCubeMeasure n K) := by
  refine ⟨fun x ↦ ?_⟩
  have hvol_zero : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    let i₀ : Fin n := ⟨0, hn⟩
    have : NullSingletonClass (volume : Measure (Fin n → ℝ)) :=
      Measure.pi_nullSingletonClass i₀
    have hmp := PiLp.volume_preserving_ofLp (Fin n)
    have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' {x.ofLp} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩
    rw [← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      measure_singleton]
  have hle : volume.restrict (scaledCube n K) {x} ≤ volume {x} :=
    Measure.restrict_apply_le _ _
  have hres0 : volume.restrict (scaledCube n K) {x} = 0 := le_antisymm (hle.trans_eq hvol_zero)
    bot_le
  rw [uniformScaledCubeMeasure_def, smul_apply, hres0, smul_zero]

/-- Integral with respect to `uniformScaledCubeMeasure n K` ($K > 0$) equals the normalized
Lebesgue set integral over `scaledCube n K`. -/
theorem integral_uniformScaledCubeMeasure {n : ℕ} {K : ℝ} (hK : 0 < K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, f x ∂(uniformScaledCubeMeasure n K) =
      ((2 * K) ^ n)⁻¹ * ∫ x in scaledCube n K, f x := by
  rw [uniformScaledCubeMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]

/-- Every continuous function $f : \mathbb{R}^n \to \mathbb{R}$ is integrable with respect to
`uniformScaledCubeMeasure n K` ($K > 0$). -/
theorem integrable_of_continuous_uniformScaledCubeMeasure {n : ℕ} {K : ℝ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Integrable f (uniformScaledCubeMeasure n K) := by
  rw [uniformScaledCubeMeasure_def]
  have hfin : (ENNReal.ofReal ((2 * K) ^ n))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) n)).ne'
  exact (hf.continuousOn.integrableOn_compact (isCompact_scaledCube n K)).smul_measure hfin

/-- One-dimensional uniform probability measure on $[-K, K]$. -/
private def uIccMeasure (K : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * K))⁻¹ • volume.restrict (Icc (-K) K)

private lemma isProbabilityMeasure_uIccMeasure {K : ℝ} (hK : 0 < K) :
    IsProbabilityMeasure (uIccMeasure K) := by
  refine ⟨?_⟩
  rw [uIccMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_neg_eq_add, ← two_mul, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

/-- `WithLp.ofLp` is measure-preserving from `uniformScaledCubeMeasure d K` to the `d`-fold product
of `uIccMeasure K`. -/
private lemma measurePreserving_ofLp_uniformScaledCubeMeasure {d : ℕ} {K : ℝ} (hK : 0 < K) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (uniformScaledCubeMeasure d K) (Measure.pi fun _ : Fin d ↦ uIccMeasure K) := by
  have : IsProbabilityMeasure (uniformScaledCubeMeasure d K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  have : ∀ _ : Fin d, IsProbabilityMeasure (uIccMeasure K) :=
    fun _ ↦ isProbabilityMeasure_uIccMeasure hK
  refine ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi hs)]
  rw [uniformScaledCubeMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)]
  have hpre_eq : ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.pi univ s) ∩
      scaledCube d K =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ (fun j ↦ s j ∩ Icc (-K) K) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_scaledCube,
      MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [hpre_eq]
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hms : MeasurableSet (Set.pi univ (fun j : Fin d ↦ s j ∩ Icc (-K) K)) :=
    MeasurableSet.univ_pi fun j ↦ (hs j).inter measurableSet_Icc
  rw [hmp.measure_preimage hms.nullMeasurableSet, MeasureTheory.volume_pi_pi]
  have hpow : ENNReal.ofReal ((2 * K) ^ d) = (ENNReal.ofReal (2 * K)) ^ d :=
    ENNReal.ofReal_pow (by linarith) d
  have hprod : (ENNReal.ofReal (2 * K))⁻¹ ^ d = ∏ _ : Fin d, (ENNReal.ofReal (2 * K))⁻¹ := by
    simp
  rw [hpow, ENNReal.inv_pow, hprod, ← Finset.prod_mul_distrib]
  simp only [uIccMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]

/-- Coordinate-transpose measurable equivalence between `Fin L → ℝⁿ` and `Fin n → ℝ^L`. -/
def transposeMeasurableEquiv (L n : ℕ) :
    (Fin L → EuclideanSpace ℝ (Fin n)) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin L)) where
  toFun x j := WithLp.toLp 2 (fun i : Fin L ↦ x i j)
  invFun y i := WithLp.toLp 2 (fun j : Fin n ↦ y j i)
  left_inv x := by ext i j; rfl
  right_inv y := by ext j i; rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun j ↦
      (MeasurableEquiv.toLp 2 (Fin L → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) i).measurable.comp (measurable_pi_apply j)

/-- `transposeMeasurableEquiv L n` preserves the product of uniform cube measures. -/
theorem measurePreserving_transposeMeasurableEquiv {L n : ℕ} {K : ℝ} (hK : 0 < K) :
    MeasurePreserving (transposeMeasurableEquiv L n)
      (Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
      (Measure.pi fun _ : Fin n ↦ uniformScaledCubeMeasure L K) := by
  have : ∀ _ : Fin L, IsProbabilityMeasure (uniformScaledCubeMeasure n K) :=
    fun _ ↦ isProbabilityMeasure_uniformScaledCubeMeasure hK
  have : ∀ _ : Fin n, IsProbabilityMeasure (uniformScaledCubeMeasure L K) :=
    fun _ ↦ isProbabilityMeasure_uniformScaledCubeMeasure hK
  have : IsProbabilityMeasure (uIccMeasure K) := isProbabilityMeasure_uIccMeasure hK
  let eSwap : ((_ : Fin L) × Fin n) ≃ ((_ : Fin n) × Fin L) :=
    (Equiv.sigmaEquivProd (Fin L) (Fin n)).trans
      ((Equiv.prodComm (Fin L) (Fin n)).trans (Equiv.sigmaEquivProd (Fin n) (Fin L)).symm)
  let e1 : (Fin L → EuclideanSpace ℝ (Fin n)) ≃ᵐ (Fin L → Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let e2 : (Fin L → Fin n → ℝ) ≃ᵐ ((_ : Fin L) × Fin n → ℝ) :=
    (MeasurableEquiv.piCurry fun (_ : Fin L) (_ : Fin n) ↦ ℝ).symm
  let e3 : ((_ : Fin L) × Fin n → ℝ) ≃ᵐ ((_ : Fin n) × Fin L → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSwap
  let e4 : ((_ : Fin n) × Fin L → ℝ) ≃ᵐ (Fin n → Fin L → ℝ) :=
    MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin L) ↦ ℝ
  let e5 : (Fin n → Fin L → ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin L)) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.toLp 2 (Fin L → ℝ)
  have h1 : MeasurePreserving e1
      (Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin n ↦ uIccMeasure K) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_ofLp_uniformScaledCubeMeasure hK
  have h2 : MeasurePreserving e2
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin n ↦ uIccMeasure K)
      (Measure.pi fun _ : (_ : Fin L) × Fin n ↦ uIccMeasure K) :=
    (TauCeti.measurePreserving_piCurry fun (_ : Fin L) (_ : Fin n) ↦ uIccMeasure K).symm
  have h3 : MeasurePreserving e3
      (Measure.pi fun _ : (_ : Fin L) × Fin n ↦ uIccMeasure K)
      (Measure.pi fun _ : (_ : Fin n) × Fin L ↦ uIccMeasure K) :=
    measurePreserving_piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ uIccMeasure K) eSwap
  have h4 : MeasurePreserving e4
      (Measure.pi fun _ : (_ : Fin n) × Fin L ↦ uIccMeasure K)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin L ↦ uIccMeasure K) :=
    TauCeti.measurePreserving_piCurry fun (_ : Fin n) (_ : Fin L) ↦ uIccMeasure K
  have h5 : MeasurePreserving e5
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin L ↦ uIccMeasure K)
      (Measure.pi fun _ : Fin n ↦ uniformScaledCubeMeasure L K) :=
    measurePreserving_pi _ _ fun _ ↦ (measurePreserving_ofLp_uniformScaledCubeMeasure hK).symm
  have hcomp : (⇑e5 ∘ ⇑e4 ∘ ⇑e3 ∘ ⇑e2 ∘ ⇑e1) = ⇑(transposeMeasurableEquiv L n) := by
    funext x
    ext j i
    rfl
  have hmp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  rwa [hcomp] at hmp

/-- Restricting an infinite product measure on `ℕ` to the first $n$ coordinates is
measure-preserving into the `Fin n`-indexed product measure. -/
private lemma measurePreserving_infinitePi_restrict_fin {α : Type*} [MeasurableSpace α]
    (n : ℕ) (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : ℕ → α) (j : Fin n) ↦ ω j.1)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  let eRange : Fin n ≃ Finset.range n :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 : MeasurePreserving (Finset.range n).restrict
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Finset.range n ↦ μ) :=
    ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1,
      Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) eRange.symm)
      (Measure.pi fun _ : Finset.range n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) eRange.symm
  have hcomp : ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) eRange.symm) ∘
      (Finset.range n).restrict) = fun (ω : ℕ → α) (j : Fin n) ↦ ω j.1 := by
    funext ω j
    rfl
  have hmp := h2.comp h1
  rwa [hcomp] at hmp

/-- **Coordinate-transpose probability identity (`\eqref{eqn:ppp-to-bound-clean}`)**:
for $n \ge 1$, $L \ge 1$, $K > 0$, and $R_{\mathrm{sq}} \in \mathbb{R}$,
$$\mathbb{P}_K\bigl(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le R_{\mathrm{sq}}\bigr) =
  \mathbb{P}_{\infty, K}\left(\frac{1}{n}\sum_{j=0}^{n-1} g(Y_j) \le
    \frac{L\, R_{\mathrm{sq}}}{n}\right)$$
where $(Y_j)_{j \in \mathbb{N}}$ are i.i.d. uniform on $[-K, K]^L$. -/
theorem measure_pi_listAvgRadSq_le_eq {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℝ} (hK : 0 < K)
    (R_sq : ℝ) :
    (Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
        {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ R_sq} =
      (Measure.infinitePi fun _ : ℕ ↦ uniformScaledCubeMeasure L K)
        {ω : ℕ → EuclideanSpace ℝ (Fin L) |
          (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, centeringQuadForm (ω j).ofLp ≤
            (L : ℝ) * R_sq / (n : ℝ)} := by
  have : IsProbabilityMeasure (uniformScaledCubeMeasure L K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E_mid : Set (Fin n → EuclideanSpace ℝ (Fin L)) :=
    {y | (n : ℝ)⁻¹ * ∑ j : Fin n, centeringQuadForm (y j).ofLp ≤ (L : ℝ) * R_sq / (n : ℝ)}
  have hE_mid_meas : MeasurableSet E_mid := by
    have hcont : Continuous fun y : Fin n → EuclideanSpace ℝ (Fin L) ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, centeringQuadForm (y j).ofLp := by
      simp_rw [centeringQuadForm_def]
      refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
      refine (continuous_finsetSum _ fun i _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) i).comp
          (continuous_apply j)).pow 2).sub
        (continuous_const.mul ((continuous_finsetSum _ fun i _ ↦
          (PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) i).comp
            (continuous_apply j)).pow 2))
    exact hcont.measurable measurableSet_Iic
  have hpre1 : (transposeMeasurableEquiv L n) ⁻¹' E_mid =
      {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ R_sq} := by
    ext x
    simp only [mem_preimage, E_mid, mem_ofPred_eq]
    have hsum_eq : ∑ j : Fin n, centeringQuadForm ((transposeMeasurableEquiv L n x j).ofLp) =
        (L : ℝ) * listAvgRadSq x := by
      symm
      exact listAvgRadSq_mul_eq_sum_centeringQuadForm hL x
    rw [hsum_eq]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_div_cancel₀ _ hn_pos.ne'] at h1
      exact le_of_mul_le_mul_left h1 hL_pos
    · intro h
      have h1 : (L : ℝ) * listAvgRadSq x ≤ (L : ℝ) * R_sq := mul_le_mul_of_nonneg_left h hL_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hn_pos).le
      exact h2.trans_eq (inv_mul_eq_div _ _)
  have hpre2 : (fun (ω : ℕ → EuclideanSpace ℝ (Fin L)) (j : Fin n) ↦ ω j.1) ⁻¹' E_mid =
      {ω : ℕ → EuclideanSpace ℝ (Fin L) |
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, centeringQuadForm (ω j).ofLp ≤
          (L : ℝ) * R_sq / (n : ℝ)} := by
    ext ω
    simp only [mem_preimage, E_mid, mem_ofPred_eq,
      Fin.sum_univ_eq_sum_range (fun k ↦ centeringQuadForm (ω k).ofLp) n]
  have hm1 := (measurePreserving_transposeMeasurableEquiv (L := L) (n := n) hK).measure_preimage
    hE_mid_meas.nullMeasurableSet
  have hm2 := (measurePreserving_infinitePi_restrict_fin n
    (uniformScaledCubeMeasure L K)).measure_preimage hE_mid_meas.nullMeasurableSet
  rw [hpre1] at hm1
  rw [hpre2] at hm2
  exact hm1.trans hm2.symm

end UniformCubeAndTranspose

/-! ### 2. Universal Non-Asymptotic Chernoff Upper Bound -/

section NonAsymptoticBound

/-- The target asymptotic error exponent $E(K)$ (,
`\eqref{eqn:ldp-result}`):
$$E(K) = \frac{L - 1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL} - \frac{1}{2}\ln L +
  (L - 1)\ln(2K).$$ -/
def avgRadExponent (L : ℕ) (N K : ℝ) : ℝ :=
  ((L - 1 : ℕ) : ℝ) / 2 * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
    2⁻¹ * Real.log (L : ℝ) + ((L - 1 : ℕ) : ℝ) * Real.log (2 * K)

/-- Definitional unfolding of `avgRadExponent`. -/
theorem avgRadExponent_def (L : ℕ) (N K : ℝ) :
    avgRadExponent L N K =
      ((L - 1 : ℕ) : ℝ) / 2 * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
        2⁻¹ * Real.log (L : ℝ) + ((L - 1 : ℕ) : ℝ) * Real.log (2 * K) := by rfl

/-- Continuity of `x ↦ centeringQuadForm x.ofLp` on `EuclideanSpace ℝ (Fin L)`. -/
private lemma continuous_centeringQuadForm (L : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) := by
  simp_rw [centeringQuadForm_def]
  refine (continuous_finsetSum _ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) i).pow 2).sub ?_
  exact continuous_const.mul ((continuous_finsetSum _ fun i _ ↦
    PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) i).pow 2)

/-- Every real parameter $t \in \mathbb{R}$ belongs to `integrableExpSet` of
`x ↦ centeringQuadForm x.ofLp` under `uniformScaledCubeMeasure L K` ($K > 0$). -/
theorem integrableExpSet_centeringQuadForm_eq_univ (L : ℕ) {K : ℝ} (hK : 0 < K) :
    integrableExpSet (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
      (uniformScaledCubeMeasure L K) = Set.univ := by
  ext t
  refine iff_true_intro (integrable_of_continuous_uniformScaledCubeMeasure hK ?_)
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_centeringQuadForm L))

/-- Upper bound `centeringQuadForm x.ofLp ≤ L * K^2` on `scaledCube L K`. -/
private lemma centeringQuadForm_le_of_mem_scaledCube {L : ℕ} {K : ℝ}
    {x : EuclideanSpace ℝ (Fin L)} (hx : x ∈ scaledCube L K) :
    centeringQuadForm x.ofLp ≤ (L : ℝ) * K ^ 2 := by
  rw [centeringQuadForm_def]
  have hnonneg : 0 ≤ (L : ℝ)⁻¹ * (∑ i : Fin L, x i) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (sq_nonneg _)
  have hsum : ∑ i : Fin L, (x i) ^ 2 ≤ (L : ℝ) * K ^ 2 := by
    calc ∑ i : Fin L, (x i) ^ 2
      _ ≤ ∑ _ : Fin L, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := (mem_scaledCube.mp hx) i
          have habs : |x i| ≤ K := abs_le.mpr ⟨hi.1, hi.2⟩
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i)]) habs
      _ = (L : ℝ) * K ^ 2 := by simp
  linarith

/-- Explicit positive lower bound on `mgf (centeringQuadForm) (uniformScaledCubeMeasure L K) t`
for $t \le 0$ and $K > 0$. -/
private lemma exp_le_mgf_centeringQuadForm {L : ℕ} {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : t ≤ 0) :
    Real.exp (t * ((L : ℝ) * K ^ 2)) ≤
      mgf (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
        (uniformScaledCubeMeasure L K) t := by
  have : IsProbabilityMeasure (uniformScaledCubeMeasure L K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  rw [mgf]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin L) ↦
      Real.exp (t * centeringQuadForm x.ofLp)) (uniformScaledCubeMeasure L K) :=
    integrable_of_continuous_uniformScaledCubeMeasure hK
      (Real.continuous_exp.comp (continuous_const.mul (continuous_centeringQuadForm L)))
  have hae : ∀ᵐ x ∂(uniformScaledCubeMeasure L K),
      Real.exp (t * ((L : ℝ) * K ^ 2)) ≤ Real.exp (t * centeringQuadForm x.ofLp) := by
    have hsupp : (scaledCube L K : Set (EuclideanSpace ℝ (Fin L))) ∈
        ae (uniformScaledCubeMeasure L K) :=
      mem_ae_iff.mpr (uniformScaledCubeMeasure_compl_eq_zero L K)
    filter_upwards [hsupp] with x hx
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (centeringQuadForm_le_of_mem_scaledCube hx) ht)
  calc Real.exp (t * ((L : ℝ) * K ^ 2))
    _ = ∫ _ : EuclideanSpace ℝ (Fin L), Real.exp (t * ((L : ℝ) * K ^ 2))
          ∂(uniformScaledCubeMeasure L K) := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, Real.exp (t * centeringQuadForm x.ofLp) ∂(uniformScaledCubeMeasure L K) :=
        integral_mono_ae (integrable_const _) hint hae

/-- Exact MGF evaluation via `projectedHelmertCube L` (`\eqref{eqn:to-be-cont-lap}`). -/
theorem mgf_centeringQuadForm_eq_projectedHelmertCube {L : ℕ} (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K)
    (lam : ℝ) :
    mgf (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
        (uniformScaledCubeMeasure L K) (-lam) =
      ((2 : ℝ) ^ L)⁻¹ *
        ∫ y' in projectedHelmertCube L,
          Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
            (helmertFiberUpper L y' - helmertFiberLower L y') := by
  rw [mgf, integral_uniformScaledCubeMeasure hK]
  have heq : (fun x : EuclideanSpace ℝ (Fin L) ↦ Real.exp (-lam * centeringQuadForm x.ofLp)) =
      fun x ↦ Real.exp ((-lam) * centeringQuadForm x.ofLp) := rfl
  rw [heq, ← scaledCube_mgf_eq_projectedHelmertCube hL hK lam]

/-- Universal CGF upper bound for all $L \ge 2$, $K > 0$, $\lambda > 0$:
$$\Lambda_K(-\lambda) \le \frac{L - 1}{2}\ln\frac{\pi}{(2K)^2 \lambda} + \frac{1}{2}\ln L.$$ -/
theorem cgf_centeringQuadForm_le {L : ℕ} (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) :
    cgf (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
        (uniformScaledCubeMeasure L K) (-lam) ≤
      ((L - 1 : ℕ) : ℝ) / 2 * Real.log (Real.pi / ((2 * K) ^ 2 * lam)) +
        2⁻¹ * Real.log (L : ℝ) := by
  have hmgf_pos : 0 < mgf (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
      (uniformScaledCubeMeasure L K) (-lam) :=
    (Real.exp_pos _).trans_le (exp_le_mgf_centeringQuadForm hK (neg_nonpos.mpr hlam.le))
  have hmgf_le : mgf (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
      (uniformScaledCubeMeasure L K) (-lam) ≤
      (Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * Real.sqrt L := by
    rw [mgf, integral_uniformScaledCubeMeasure hK]
    simpa [neg_mul] using scaledCube_mgf_le hL hK hlam
  have hlog := Real.log_le_log hmgf_pos hmgf_le
  have hL_pos : (0 : ℝ) < L := by positivity
  have harg_pos : 0 < Real.pi / ((2 * K) ^ 2 * lam) := by positivity
  have hp_pos : 0 < (Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos harg_pos _
  rw [cgf]
  calc Real.log (mgf (fun x ↦ centeringQuadForm x.ofLp) (uniformScaledCubeMeasure L K) (-lam))
    _ ≤ Real.log ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * Real.sqrt L) :=
        hlog
    _ = Real.log ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2)) +
          Real.log (Real.sqrt L) := Real.log_mul hp_pos.ne' (Real.sqrt_pos.mpr hL_pos).ne'
    _ = ((L - 1 : ℕ) : ℝ) / 2 * Real.log (Real.pi / ((2 * K) ^ 2 * lam)) +
          2⁻¹ * Real.log (L : ℝ) := by
        rw [Real.log_rpow harg_pos, Real.log_sqrt hL_pos.le]
        ring

/-- Universal rate lower bound: for **all** $L \ge 2$, $K > 0$, $N > 0$,
`ENNReal.ofReal (avgRadExponent L N K) ≤ cramerRateNeg (centeringQuadForm) μ_K (L * N)`. -/
theorem le_cramerRateNeg_centeringQuadForm {L : ℕ} (hL : 2 ≤ L) {K N : ℝ}
    (hK : 0 < K) (hN : 0 < N) :
    ENNReal.ofReal (avgRadExponent L N K) ≤
      cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
        (uniformScaledCubeMeasure L K) ((L : ℝ) * N) := by
  have hL_pos : (0 : ℝ) < L := by positivity
  have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  let lam : ℝ := ((L - 1 : ℕ) : ℝ) / (2 * (L : ℝ) * N)
  have hlam : 0 < lam := by
    have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    positivity
  have hmem : -lam ∈ integrableExpSet
      (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
      (uniformScaledCubeMeasure L K) := by
    rw [integrableExpSet_centeringQuadForm_eq_univ L hK]
    trivial
  have hle := le_cramerRateNeg_of_mem hmem (neg_nonpos.mpr hlam.le) ((L : ℝ) * N)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
  have hcgf := cgf_centeringQuadForm_le hL hK hlam
  have h1 : Real.pi / ((2 * K) ^ 2 * lam) =
      (2 * Real.pi * N * L / (L - 1 : ℝ)) / (2 * K) ^ 2 := by
    dsimp only [lam]
    rw [hL1_cast]
    have hL1_ne : (L : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    field_simp [hK.ne', hN.ne', hL_pos.ne', hL1_ne]
  have h2 : -lam * ((L : ℝ) * N) = -(((L - 1 : ℕ) : ℝ) / 2) := by
    dsimp only [lam]
    field_simp [hL_pos.ne', hN.ne']
  have hlog_id : -(((L - 1 : ℕ) : ℝ) / 2) -
      ((L - 1 : ℕ) : ℝ) / 2 * Real.log (Real.pi / ((2 * K) ^ 2 * lam)) -
      2⁻¹ * Real.log (L : ℝ) = avgRadExponent L N K := by
    rw [h1]
    have hL1_posR : (0 : ℝ) < (L : ℝ) - 1 := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    have hpos_num : 0 < 2 * Real.pi * N * L / (L - 1 : ℝ) := by positivity
    have hpos_den : 0 < (2 * K) ^ 2 := by positivity
    rw [Real.log_div hpos_num.ne' hpos_den.ne',
      show (2 * K) ^ 2 = (2 * K) ^ (2 : ℕ) by rfl, Real.log_pow]
    have hlog_inv : Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) =
        -Real.log (2 * Real.pi * N * L / (L - 1 : ℝ)) - 1 := by
      have hid : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) =
          ((2 * Real.pi * N * L / (L - 1 : ℝ)) * Real.exp 1)⁻¹ := by
        field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hN.ne', hL_pos.ne', hL1_posR.ne']
      rw [hid, Real.log_inv, Real.log_mul hpos_num.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [avgRadExponent_def, hlog_inv, hL1_cast]
    ring
  linarith

/-- **Exact universal non-asymptotic Chernoff upper bound** (Section 8.1):
for **every** $n \ge 1$, $L \ge 2$, $K > 0$, $N > 0$,
$$\mathbb{P}_K\bigl(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le nN\bigr) \le
  \exp\bigl(-n\,E(K)\bigr).$$ -/
theorem measure_pi_listAvgRadSq_le_exp_bound {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    (Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
        {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * avgRadExponent L N K)) := by
  have : IsProbabilityMeasure (uniformScaledCubeMeasure L K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  have : IsProbabilityMeasure (uniformScaledCubeMeasure n K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  by_cases hE : 0 ≤ avgRadExponent L N K
  · have hL1 : 1 ≤ L := by omega
    rw [measure_pi_listAvgRadSq_le_eq hn hL1 hK ((n : ℝ) * N)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrhs : (L : ℝ) * ((n : ℝ) * N) / (n : ℝ) = (L : ℝ) * N := by
      field_simp [hn_pos.ne']
    rw [hrhs]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    let P := Measure.infinitePi fun _ : ℕ ↦ uniformScaledCubeMeasure L K
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin L)) → ℝ := fun j ω ↦ centeringQuadForm (ω j).ofLp
    have hX_meas : Measurable (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) :=
      (continuous_centeringQuadForm L).measurable
    have hindep : iIndepFun X P :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformScaledCubeMeasure L K) (fun _ ↦ hX_meas)
    have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦ by
      have hk : P.map (X k) = (uniformScaledCubeMeasure L K).map
          (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) := by
        have hcomp : X k = (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) ∘
            (fun ω : ℕ → EuclideanSpace ℝ (Fin L) ↦ ω k) := rfl
        rw [hcomp, ← Measure.map_map hX_meas (measurable_pi_apply k),
          Measure.infinitePi_map_eval]
      have h0 : P.map (X 0) = (uniformScaledCubeMeasure L K).map
          (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) := by
        have hcomp : X 0 = (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) ∘
            (fun ω : ℕ → EuclideanSpace ℝ (Fin L) ↦ ω 0) := rfl
        rw [hcomp, ← Measure.map_map hX_meas (measurable_pi_apply 0),
          Measure.infinitePi_map_eval]
      exact ⟨(hX_meas.comp (measurable_pi_apply k)).aemeasurable,
        (hX_meas.comp (measurable_pi_apply 0)).aemeasurable, hk.trans h0.symm⟩
    have hcher := prob_empiricalMean_le_le_exp_cramerRateNeg hindep hident m ((L : ℝ) * N)
    have hrate_eq : cramerRateNeg (X 0) P ((L : ℝ) * N) =
        cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
          (uniformScaledCubeMeasure L K) ((L : ℝ) * N) := by
      have h0 : IdentDistrib (X 0)
          (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
          P (uniformScaledCubeMeasure L K) := by
        refine ⟨(hX_meas.comp (measurable_pi_apply 0)).aemeasurable, hX_meas.aemeasurable, ?_⟩
        have hcomp : X 0 = (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) ∘
            (fun ω : ℕ → EuclideanSpace ℝ (Fin L) ↦ ω 0) := rfl
        rw [hcomp, ← Measure.map_map hX_meas (measurable_pi_apply 0),
          Measure.infinitePi_map_eval]
      exact congrFun h0.cramerRateNeg_eq ((L : ℝ) * N)
    rw [hrate_eq] at hcher
    have hle := le_cramerRateNeg_centeringQuadForm hL hK hN
    have hle_ereal : (ENNReal.ofReal (avgRadExponent L N K) : EReal) ≤
        (cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
          (uniformScaledCubeMeasure L K) ((L : ℝ) * N) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
    have hmul : ((((m : ℝ) + 1) : EReal) * (ENNReal.ofReal (avgRadExponent L N K) : EReal)) ≤
        (((m : ℝ) + 1 : EReal) *
          (cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
            (uniformScaledCubeMeasure L K) ((L : ℝ) * N) : EReal)) := by
      gcongr
    have hcoe : ((((m : ℝ) + 1) : EReal) * (ENNReal.ofReal (avgRadExponent L N K) : EReal)) =
        ((((m : ℝ) + 1) * avgRadExponent L N K : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hE, ← EReal.coe_one, ← EReal.coe_add,
        ← EReal.coe_mul]
    have hneg : -(((m : ℝ) + 1 : EReal) *
          (cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
            (uniformScaledCubeMeasure L K) ((L : ℝ) * N) : EReal)) ≤
        ((-(((m : ℝ) + 1) * avgRadExponent L N K) : ℝ) : EReal) := by
      rw [EReal.coe_neg, EReal.neg_le_neg_iff]
      exact hcoe ▸ hmul
    have hexp_le : EReal.exp (-(((m : ℝ) + 1 : EReal) *
          (cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
            (uniformScaledCubeMeasure L K) ((L : ℝ) * N) : EReal))) ≤
        ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) * avgRadExponent L N K)) := by
      calc EReal.exp _
        _ ≤ EReal.exp (((-(((m : ℝ) + 1) * avgRadExponent L N K) : ℝ) : EReal)) :=
            EReal.exp_monotone hneg
        _ = ENNReal.ofReal (Real.exp (-(((m : ℝ) + 1) * avgRadExponent L N K))) :=
            EReal.exp_coe _
        _ = ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) * avgRadExponent L N K)) := by
            push_cast
            ring_nf
    have hset_eq : P {ω | ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), X k ω ≤ (L : ℝ) * N} =
        P {ω | ((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (m + 1), centeringQuadForm (ω j).ofLp ≤ (L : ℝ) * N} := by
      congr 1
      ext ω
      push_cast
      rfl
    exact hset_eq ▸ hcher.trans hexp_le
  · push Not at hE
    have hone_le : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * avgRadExponent L N K)) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : 0 ≤ (n : ℝ) * (-avgRadExponent L N K) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    exact (prob_le_one).trans hone_le

end NonAsymptoticBound

/-! ### 3. Fixed-`K` Cramér LDP and Large-`K` Laplace Rate Limit -/

section FixedAndLargeKLDP

/-- Exact 1D integrals on `uIccMeasure K`: $\mathbb{E}[s] = 0$ and $\mathbb{E}[s^2] = K^2 / 3$. -/
private lemma uIccMeasure_moments {K : ℝ} (hK : 0 < K) :
    (∫ s : ℝ, s ∂(uIccMeasure K)) = 0 ∧ (∫ s : ℝ, s ^ 2 ∂(uIccMeasure K)) = K ^ 2 / 3 := by
  have hIoc : volume.restrict (Icc (-K) K) = volume.restrict (Ioc (-K) K) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have h1 : (∫ s : ℝ, s ∂(uIccMeasure K)) = 0 := by
    rw [uIccMeasure, integral_smul_measure, smul_eq_mul, hIoc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hpow := integral_pow (a := -K) (b := K) 1
    simp only [pow_one] at hpow
    rw [hpow]
    ring
  have h2 : (∫ s : ℝ, s ^ 2 ∂(uIccMeasure K)) = K ^ 2 / 3 := by
    rw [uIccMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), hIoc, ← intervalIntegral.integral_of_le (by linarith)]
    have hpow := integral_pow (a := -K) (b := K) 2
    rw [hpow]
    field_simp [hK.ne']
    ring
  exact ⟨h1, h2⟩

/-- Exact expectation $\mathbb{E}_K[g(X)] = \frac{L - 1}{3} K^2$ ($L \ge 1$, $K > 0$). -/
theorem integral_centeringQuadForm_uniformScaledCubeMeasure {L : ℕ} (hL : 1 ≤ L)
    {K : ℝ} (hK : 0 < K) :
    ∫ x : EuclideanSpace ℝ (Fin L), centeringQuadForm x.ofLp ∂(uniformScaledCubeMeasure L K) =
      ((L : ℝ) - 1) / 3 * K ^ 2 := by
  have : IsProbabilityMeasure (uIccMeasure K) := isProbabilityMeasure_uIccMeasure hK
  have : ∀ _ : Fin L, IsProbabilityMeasure (uIccMeasure K) :=
    fun _ ↦ isProbabilityMeasure_uIccMeasure hK
  have hmp := measurePreserving_ofLp_uniformScaledCubeMeasure (d := L) hK
  let e := (MeasurableEquiv.toLp 2 (Fin L → ℝ)).symm
  have he_eq : (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp) =
      fun x ↦ centeringQuadForm (e x) := by
    ext x
    rw [MeasurableEquiv.toLp_symm_apply]
  rw [he_eq, hmp.integral_comp' centeringQuadForm]
  let ν : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ uIccMeasure K
  have : IsProbabilityMeasure ν := inferInstance
  have hmom := uIccMeasure_moments hK
  have hfin : (ENNReal.ofReal (2 * K))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hint1_s : Integrable (fun s : ℝ ↦ s) (uIccMeasure K) := by
    rw [uIccMeasure]
    exact (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).smul_measure hfin
  have hint2_s : Integrable (fun s : ℝ ↦ s ^ 2) (uIccMeasure K) := by
    rw [uIccMeasure]
    exact ((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc).smul_measure hfin
  have hint1 : ∀ i : Fin L, Integrable (fun t : Fin L → ℝ ↦ t i) ν := fun i ↦
    (measurePreserving_eval (fun _ : Fin L ↦ uIccMeasure K) i).integrable_comp_of_integrable
      hint1_s
  have hint2 : ∀ i : Fin L, Integrable (fun t : Fin L → ℝ ↦ t i ^ 2) ν := fun i ↦
    (measurePreserving_eval (fun _ : Fin L ↦ uIccMeasure K) i).integrable_comp_of_integrable
      hint2_s
  have hindep : iIndepFun (fun i (t : Fin L → ℝ) ↦ t i) ν :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hint_prod : ∀ i j : Fin L, i ≠ j → Integrable (fun t : Fin L → ℝ ↦ t i * t j) ν :=
    fun i j hij ↦ (hindep.indepFun hij).integrable_mul (hint1 i) (hint1 j)
  have heval1 : ∀ i : Fin L, ∫ t : Fin L → ℝ, t i ∂ν = 0 := fun i ↦ by
    have hpi := measurePreserving_eval (fun _ : Fin L ↦ uIccMeasure K) i
    have hm := integral_map (μ := ν) (φ := Function.eval i) (f := fun s : ℝ ↦ s)
      hpi.measurable.aemeasurable measurable_id.aestronglyMeasurable
    change ∫ s : ℝ, s ∂(Measure.pi fun _ : Fin L ↦ uIccMeasure K).map (Function.eval i) =
      ∫ t : Fin L → ℝ, t i ∂ν at hm
    rw [hpi.map_eq, hmom.1] at hm
    exact hm.symm
  have heval2 : ∀ i : Fin L, ∫ t : Fin L → ℝ, t i ^ 2 ∂ν = K ^ 2 / 3 := fun i ↦ by
    have hpi := measurePreserving_eval (fun _ : Fin L ↦ uIccMeasure K) i
    have hm := integral_map (μ := ν) (φ := Function.eval i) (f := fun s : ℝ ↦ s ^ 2)
      hpi.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable
    change ∫ s : ℝ, s ^ 2 ∂(Measure.pi fun _ : Fin L ↦ uIccMeasure K).map (Function.eval i) =
      ∫ t : Fin L → ℝ, t i ^ 2 ∂ν at hm
    rw [hpi.map_eq, hmom.2] at hm
    exact hm.symm
  have heval_prod : ∀ i j : Fin L, i ≠ j → ∫ t : Fin L → ℝ, t i * t j ∂ν = 0 := fun i j hij ↦ by
    have hmul := (hindep.indepFun hij).integral_mul_eq_mul_integral
      (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable
    change ∫ t : Fin L → ℝ, t i * t j ∂ν = (∫ t : Fin L → ℝ, t i ∂ν) * ∫ t : Fin L → ℝ, t j ∂ν
      at hmul
    rw [hmul, heval1 i, heval1 j, mul_zero]
  simp_rw [centeringQuadForm_eq_offDiag]
  have hint_sq_sum : Integrable (fun t : Fin L → ℝ ↦ ∑ i : Fin L, t i ^ 2) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint2 i
  have hint_off_sum : Integrable (fun t : Fin L → ℝ ↦
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum _ fun j hj ↦
        hint_prod i j (Finset.mem_filter.mp hj).2.ne
  rw [integral_sub (hint_sq_sum.const_mul _) (hint_off_sum.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hint2 i]
  have hoff_zero : (∫ t : Fin L → ℝ,
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j ∂ν) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum _ fun j hj ↦ hint_prod i j (Finset.mem_filter.mp hj).2.ne]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hint_prod i j (Finset.mem_filter.mp hj).2.ne]
    refine Finset.sum_eq_zero fun j hj ↦ heval_prod i j (Finset.mem_filter.mp hj).2.ne
  rw [hoff_zero, mul_zero, sub_zero]
  simp_rw [heval2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  field_simp [hL_pos.ne']

/-- For every $L \ge 1$, $K > 0$, and $y > 0$, the left Cramér rate `cramerRateNeg` at $y$ is
strictly less than `⊤`. -/
theorem cramerRateNeg_centeringQuadForm_lt_top {L : ℕ} (hL : 1 ≤ L) {K y : ℝ}
    (hK : 0 < K) (hy : 0 < y) :
    cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
      (uniformScaledCubeMeasure L K) y < ⊤ := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let μ := uniformScaledCubeMeasure L K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformScaledCubeMeasure hK
  let X : EuclideanSpace ℝ (Fin L) → ℝ := fun x ↦ centeringQuadForm x.ofLp
  let ε : ℝ := min K (Real.sqrt (y / L))
  have hε_pos : 0 < ε := lt_min hK (Real.sqrt_pos.mpr (div_pos hy hL_pos))
  have hε_le_K : ε ≤ K := min_le_left K _
  have hε_sq : (L : ℝ) * ε ^ 2 ≤ y := by
    have h1 : ε ≤ Real.sqrt (y / L) := min_le_right K _
    have h2 : ε ^ 2 ≤ y / L := by
      calc ε ^ 2 ≤ (Real.sqrt (y / L)) ^ 2 := sq_le_sq' (by linarith) h1
        _ = y / L := Real.sq_sqrt (div_nonneg hy.le hL_pos.le)
    calc (L : ℝ) * ε ^ 2 ≤ (L : ℝ) * (y / L) := mul_le_mul_of_nonneg_left h2 hL_pos.le
      _ = y := mul_div_cancel₀ _ hL_pos.ne'
  have hsub : scaledCube L ε ⊆ scaledCube L K := by
    intro x hx
    rw [mem_scaledCube] at hx ⊢
    intro i
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hμ_sub : μ (scaledCube L ε) = ENNReal.ofReal ((ε / K) ^ L) := by
    dsimp only [μ]
    rw [uniformScaledCubeMeasure_def, smul_apply,
      Measure.restrict_apply (isCompact_scaledCube L ε).measurableSet,
      inter_eq_left.mpr hsub, volume_scaledCube hε_pos.le, smul_eq_mul,
      ← ENNReal.ofReal_inv_of_pos (pow_pos (by linarith) L),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by linarith) L))]
    congr 1
    rw [inv_mul_eq_div, mul_pow, mul_pow, div_pow,
      mul_div_mul_left _ _ (pow_ne_zero L two_ne_zero)]
  have hbound : ∀ t ≤ 0, t * y - cgf X μ t ≤ -(L : ℝ) * Real.log (ε / K) := fun t ht ↦ by
    have hint : Integrable (fun x ↦ Real.exp (t * X x)) μ :=
      integrable_of_continuous_uniformScaledCubeMeasure hK
        (Real.continuous_exp.comp (continuous_const.mul (continuous_centeringQuadForm L)))
    have hle_set : (ε / K) ^ L * Real.exp (t * y) ≤ mgf X μ t := by
      have h1 : ∫ _ in scaledCube L ε, Real.exp (t * y) ∂μ ≤
          ∫ x in scaledCube L ε, Real.exp (t * X x) ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (by finiteness))
          hint.integrableOn (isCompact_scaledCube L ε).measurableSet fun x hx ↦ ?_
        have hX_le : X x ≤ y := (centeringQuadForm_le_of_mem_scaledCube hx).trans hε_sq
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hX_le ht)
      have h2 : ∫ _ in scaledCube L ε, Real.exp (t * y) ∂μ = (ε / K) ^ L * Real.exp (t * y) := by
        rw [setIntegral_const, Measure.real_def, hμ_sub,
          ENNReal.toReal_ofReal (pow_nonneg (div_pos hε_pos hK).le L), smul_eq_mul]
      have h3 : ∫ x in scaledCube L ε, Real.exp (t * X x) ∂μ ≤ mgf X μ t :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      linarith
    have hpos_lhs : 0 < (ε / K) ^ L * Real.exp (t * y) :=
      mul_pos (pow_pos (div_pos hε_pos hK) L) (Real.exp_pos _)
    have hlog := Real.log_le_log hpos_lhs hle_set
    rw [Real.log_mul (pow_pos (div_pos hε_pos hK) L).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog
    rw [cgf]
    linarith
  have hsSup : cramerRateNeg X μ y ≤ ENNReal.ofReal (-(L : ℝ) * Real.log (ε / K)) := by
    rw [cramerRateNeg_def]
    refine sSup_le ?_
    rintro _ ⟨t, ⟨_, ht0⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hbound t ht0)
  exact hsSup.trans_lt ENNReal.ofReal_lt_top

/-- Left-continuity bound via convexity for `cramerRate` on `(0, E[g]]`:
`sInf (cramerRate X μ '' Iio a) ≤ cramerRate X μ a`. -/
private lemma cramerRate_Iio_inf_le {L : ℕ} (hL : 1 ≤ L) {K a : ℝ} (hK : 0 < K)
    (ha_pos : 0 < a) (ha_le : a ≤ ((L : ℝ) - 1) / 3 * K ^ 2) :
    let X : EuclideanSpace ℝ (Fin L) → ℝ := fun x ↦ centeringQuadForm x.ofLp
    let μ := uniformScaledCubeMeasure L K
    sInf (cramerRate X μ '' Iio a) ≤ cramerRate X μ a := by
  intro X μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformScaledCubeMeasure hK
  have hX_int : Integrable X μ :=
    integrable_of_continuous_uniformScaledCubeMeasure hK (continuous_centeringQuadForm L)
  have hmean : μ[X] = ((L : ℝ) - 1) / 3 * K ^ 2 :=
    integral_centeringQuadForm_uniformScaledCubeMeasure hL hK
  have ha_le_m : a ≤ μ[X] := hmean ▸ ha_le
  have ha2_pos : 0 < a / 2 := half_pos ha_pos
  have ha2_le_m : a / 2 ≤ μ[X] := by linarith
  have ha_lt_top : cramerRate X μ a < ⊤ := by
    rw [cramerRate_eq_cramerRateNeg_of_le hX_int ha_le_m]
    exact cramerRateNeg_centeringQuadForm_lt_top hL hK ha_pos
  have ha2_lt_top : cramerRate X μ (a / 2) < ⊤ := by
    rw [cramerRate_eq_cramerRateNeg_of_le hX_int ha2_le_m]
    exact cramerRateNeg_centeringQuadForm_lt_top hL hK ha2_pos
  let r₁ : ℝ := (cramerRate X μ a).toReal
  let r₂ : ℝ := (cramerRate X μ (a / 2)).toReal
  have hr₁_eq : cramerRate X μ a = ENNReal.ofReal r₁ :=
    (ENNReal.ofReal_toReal ha_lt_top.ne).symm
  have hr₂_eq : cramerRate X μ (a / 2) = ENNReal.ofReal r₂ :=
    (ENNReal.ofReal_toReal ha2_lt_top.ne).symm
  have hr₂_nn : 0 ≤ r₂ := ENNReal.toReal_nonneg
  have hε_bd : ∀ ε : ℝ, 0 < ε →
      sInf (cramerRate X μ '' Iio a) ≤ cramerRate X μ a + ENNReal.ofReal ε :=
    fun ε hε ↦ by
      let θr : ℝ := min (1 / 2) (ε / (r₂ + 1))
      have hθ_pos : 0 < θr := lt_min (by norm_num) (div_pos hε (by positivity))
      have hθ_lt1 : θr < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let θ : ℝ≥0 := ⟨θr, hθ_pos.le⟩
      let θ' : ℝ≥0 := ⟨1 - θr, by linarith⟩
      have hsum : θ' + θ = 1 := by
        apply Subtype.ext
        change (1 - θr) + θr = 1
        ring
      let y : ℝ := (θ' : ℝ) * a + (θ : ℝ) * (a / 2)
      have hy_lt : y < a := by
        change (1 - θr) * a + θr * (a / 2) < a
        nlinarith
      have hcombo := cramerRate_combo_le X μ (x := a) (y := a / 2) hsum
      have htheta_r2 : (θ : ℝ≥0∞) * cramerRate X μ (a / 2) ≤ ENNReal.ofReal ε := by
        rw [hr₂_eq, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (θ : ℝ) from θ.2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (θ : ℝ) ≤ ε / (r₂ + 1) := min_le_right _ _
        calc (θ : ℝ) * r₂ ≤ (ε / (r₂ + 1)) * r₂ := mul_le_mul_of_nonneg_right h1 hr₂_nn
          _ ≤ (ε / (r₂ + 1)) * (r₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ _ (by positivity)
      have hleft_le : (θ' : ℝ≥0∞) * cramerRate X μ a ≤ cramerRate X μ a := by
        have h1r : (θ' : ℝ) ≤ 1 := by
          change 1 - θr ≤ 1
          linarith
        have h1nn : θ' ≤ 1 := by exact_mod_cast h1r
        have h1 : (θ' : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr h1nn
        exact (mul_le_mul_left h1 _).trans_eq (one_mul _)
      have hsInf_le : sInf (cramerRate X μ '' Iio a) ≤ cramerRate X μ y :=
        sInf_le (mem_image_of_mem _ hy_lt)
      exact hsInf_le.trans (hcombo.trans (add_le_add hleft_le htheta_r2))
  exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (hε_bd (ε : ℝ) (by exact_mod_cast hε)).trans_eq (by simp [ENNReal.ofReal_coe_nnreal])

/-- **Fixed-$K$ Cramér large deviation limit (`\eqref{eqn:ldp-to-be-cont}`)**:
for $L \ge 2$, $K > 0$, $N > 0$,
$$\frac{1}{n} \ln \mathbb{P}_K\bigl(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le nN\bigr)
  \xrightarrow{n \to \infty} - I_K^-(L N).$$ -/
theorem tendsto_inv_mul_log_prob_listAvgRadSq_le {L : ℕ} (hL : 2 ≤ L) {K N : ℝ}
    (hK : 0 < K) (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
        ENNReal.log ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure (n + 1) K)
          {x : Fin L → EuclideanSpace ℝ (Fin (n + 1)) |
            listAvgRadSq x ≤ ((n + 1 : ℝ)) * N}))
      atTop
      (𝓝 (-((cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
        (uniformScaledCubeMeasure L K) ((L : ℝ) * N) : ℝ≥0∞) : EReal))) := by
  have : IsProbabilityMeasure (uniformScaledCubeMeasure L K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  let μ := uniformScaledCubeMeasure L K
  let X₀ : EuclideanSpace ℝ (Fin L) → ℝ := fun x ↦ centeringQuadForm x.ofLp
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin L)) → ℝ := fun j ω ↦ X₀ (ω j)
  have hX_meas : Measurable X₀ := (continuous_centeringQuadForm L).measurable
  have hindep : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (fun _ ↦ hX_meas)
  have hident0 : IdentDistrib (X 0) X₀ P μ := by
    refine ⟨(hX_meas.comp (measurable_pi_apply 0)).aemeasurable, hX_meas.aemeasurable, ?_⟩
    have hcomp : X 0 = X₀ ∘ (fun ω : ℕ → EuclideanSpace ℝ (Fin L) ↦ ω 0) := rfl
    rw [hcomp, ← Measure.map_map hX_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    have hk : P.map (X k) = μ.map X₀ := by
      have hcomp : X k = X₀ ∘ (fun ω : ℕ → EuclideanSpace ℝ (Fin L) ↦ ω k) := rfl
      rw [hcomp, ← Measure.map_map hX_meas (measurable_pi_apply k), Measure.infinitePi_map_eval]
    exact ⟨(hX_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hX_meas.comp (measurable_pi_apply 0)).aemeasurable, hk.trans hident0.map_eq.symm⟩
  have hX₀_int : Integrable X₀ μ :=
    integrable_of_continuous_uniformScaledCubeMeasure hK (continuous_centeringQuadForm L)
  have hrew : (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
      ENNReal.log ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure (n + 1) K)
        {x : Fin L → EuclideanSpace ℝ (Fin (n + 1)) |
          listAvgRadSq x ≤ ((n + 1 : ℝ)) * N})) =
      fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤
          (L : ℝ) * N}) := by
    ext n
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hn1
    have hmeq := measure_pi_listAvgRadSq_le_eq (n := n + 1) (L := L) hn1 hL1 hK
      (((n + 1 : ℝ)) * N)
    have hrhs : (L : ℝ) * (((n + 1 : ℝ)) * N) / ((n + 1 : ℕ) : ℝ) = (L : ℝ) * N := by
      push_cast
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hncast : ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) := by push_cast; rfl
    have heq_rhs :
        {ω : ℕ → EuclideanSpace ℝ (Fin L) |
          ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ (L : ℝ) * N} =
        {ω : ℕ → EuclideanSpace ℝ (Fin L) |
          ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (n + 1), centeringQuadForm (ω j).ofLp ≤
          (L : ℝ) * (((n + 1 : ℝ)) * N) / ((n + 1 : ℕ) : ℝ)} := by
      congr 1
      ext ω
      simp only [X, X₀]
      rw [hrhs, hncast]
    rw [heq_rhs, ← hmeq]
  rw [hrew]
  have hrate_neg_eq : cramerRateNeg (X 0) P ((L : ℝ) * N) = cramerRateNeg X₀ μ ((L : ℝ) * N) :=
    congrFun hident0.cramerRateNeg_eq ((L : ℝ) * N)
  have hrate_eq : cramerRate (X 0) P = cramerRate X₀ μ := hident0.cramerRate_eq
  have hmean : μ[X₀] = ((L : ℝ) - 1) / 3 * K ^ 2 :=
    integral_centeringQuadForm_uniformScaledCubeMeasure hL1 hK
  have ha_pos : 0 < (L : ℝ) * N := mul_pos hL_pos hN
  have hsup : limsup (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤
          (L : ℝ) * N})) atTop ≤
      -((cramerRateNeg X₀ μ ((L : ℝ) * N) : ℝ≥0∞) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    exact (ereal_mul_log_prob_empiricalMean_le_le hindep hident n ((L : ℝ) * N)).trans_eq
      (by rw [hrate_neg_eq])
  have hinf : -((cramerRateNeg X₀ μ ((L : ℝ) * N) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤
          (L : ℝ) * N})) atTop := by
    have hopen := le_liminf_empiricalMean_isOpen hindep hident (G := Iio ((L : ℝ) * N)) isOpen_Iio
    have hmono_lim : liminf (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
          ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
            (Iio ((L : ℝ) * N)))) atTop ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal)) *
          ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤
            (L : ℝ) * N})) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      have hmeas : AEMeasurable (fun ω ↦ ((n + 1 : ℝ))⁻¹ *
          ∑ k ∈ Finset.range (n + 1), X k ω) P :=
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
      rw [Measure.map_apply_of_aemeasurable hmeas isOpen_Iio.measurableSet]
      refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono fun ω hω ↦ ?_))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))
      exact (mem_Iio.mp (mem_preimage.mp hω)).le
    have hrate_sInf : -((cramerRateNeg X₀ μ ((L : ℝ) * N) : ℝ≥0∞) : EReal) ≤
        -((sInf (cramerRate (X 0) P '' Iio ((L : ℝ) * N)) : ℝ≥0∞) : EReal) := by
      rw [hrate_eq, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      by_cases hle : (L : ℝ) * N ≤ μ[X₀]
      · rw [← cramerRate_eq_cramerRateNeg_of_le hX₀_int hle]
        exact cramerRate_Iio_inf_le hL1 hK ha_pos (hmean ▸ hle)
      · rw [not_le] at hle
        rw [cramerRateNeg_eq_zero_of_ge hX₀_int hle.le]
        have hsInf0 : sInf (cramerRate X₀ μ '' Iio ((L : ℝ) * N)) ≤ 0 :=
          (sInf_le (mem_image_of_mem _ hle)).trans (cramerRate_integral_eq_zero hX₀_int).le
        exact hsInf0
    exact hrate_sInf.trans (hopen.trans hmono_lim)
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

/-- Helper for Laplace upper bound: $\ln u \le u - 1$ implies
$-\lambda a + b \ln \lambda \le -b + b \ln(b / a)$ for $a, b, \lambda > 0$. -/
private lemma neg_mul_add_mul_log_le {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) :
    -lam * a + b * Real.log lam ≤ -b + b * Real.log (b / a) := by
  have hu : 0 < a * lam / b := by positivity
  have hlog := Real.log_le_sub_one_of_pos hu
  have hsplit : Real.log (a * lam / b) = Real.log lam - Real.log (b / a) := by
    have h1 : a * lam / b = lam / (b / a) := by field_simp [ha.ne', hb.ne']
    rw [h1, Real.log_div hlam.ne' (div_pos hb ha).ne']
  have hmul := mul_le_mul_of_nonneg_left (hsplit ▸ hlog) hb.le
  have hid : b * (a * lam / b - 1) = lam * a - b := by
    field_simp [hb.ne']
  linarith

/-- **Large-$K$ Laplace rate limit (`\eqref{eqn:lapace-result}`–`\eqref{eqn:ldp-result}`)**:
for every $L \ge 2$ and $N > 0$,
$$\lim_{K \to \infty} \Bigl(I_K^-(L N) - (L - 1)\ln(2 K)\Bigr) =
  \frac{L - 1}{2}\ln\frac{L - 1}{2\pi\mathrm{e} N L} - \frac{1}{2}\ln L.$$ -/
theorem tendsto_cramerRateNeg_sub_log {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    Tendsto (fun K : ℝ ↦
        (cramerRateNeg (fun x : EuclideanSpace ℝ (Fin L) ↦ centeringQuadForm x.ofLp)
          (uniformScaledCubeMeasure L K) ((L : ℝ) * N)).toReal -
          ((L - 1 : ℕ) : ℝ) * Real.log (2 * K))
      atTop
      (𝓝 (((L - 1 : ℕ) : ℝ) / 2 * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
        2⁻¹ * Real.log (L : ℝ))) := by
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  let d : ℝ := ((L - 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast (by omega : 0 < L - 1)
  have hd_cast : d = (L : ℝ) - 1 := by
    dsimp only [d]
    rw [Nat.cast_sub hL1, Nat.cast_one]
  let C_lim : ℝ := d / 2 * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
    2⁻¹ * Real.log (L : ℝ)
  let X : EuclideanSpace ℝ (Fin L) → ℝ := fun x ↦ centeringQuadForm x.ofLp
  let Φ : ℝ → ℝ := fun M ↦ ∫ y' in projectedHelmertCube L,
    Real.exp (-M * ‖y'‖ ^ 2) * (helmertFiberUpper L y' - helmertFiberLower L y')
  have hΦ_anti : AntitoneOn Φ (Ici 0) := fun M₁ _ M₂ _ hM ↦ by
    have hP_props := projectedHelmertCube_props hL1
    have hcont : ∀ M : ℝ, IntegrableOn (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
        Real.exp (-M * ‖y'‖ ^ 2) * (helmertFiberUpper L y' - helmertFiberLower L y'))
        (projectedHelmertCube L) volume := fun M ↦
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (continuous_helmertFiberDiff L)).continuousOn.integrableOn_compact hP_props.1
    refine setIntegral_mono_on (hcont M₂) (hcont M₁) hP_props.2.2.1 fun y' hy' ↦ ?_
    have hdiff_nn : 0 ≤ helmertFiberUpper L y' - helmertFiberLower L y' :=
      helmertFiberDiff_nonneg_of_mem hy'
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hdiff_nn
    exact mul_le_mul_of_nonneg_right (neg_le_neg hM) (sq_nonneg _)
  have hlap := isEquivalent_projectedHelmertCube_laplace hL one_pos
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let δ : ℝ := 1 - Real.exp (-ε)
  have hδ_pos : 0 < δ := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
  have hbound_lap : ∀ᶠ x : ℝ in atTop,
      ‖Φ (x ^ 2) - (Real.pi / x ^ 2) ^ (d / 2) * (2 * Real.sqrt L)‖ ≤
        δ * ‖(Real.pi / x ^ 2) ^ (d / 2) * (2 * Real.sqrt L)‖ := by
    have ho := hlap.isLittleO.bound hδ_pos
    filter_upwards [ho] with x hx
    simpa [Φ, d] using hx
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hbound_lap.and (eventually_ge_atTop (1 : ℝ)))
  let M₀ : ℝ := x₀ ^ 2
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hx0_1 := (hx₀ x₀ le_rfl).2
    dsimp only [M₀]
    nlinarith
  have hΦ_ge_large : ∀ M : ℝ, M₀ ≤ M →
      Real.exp (-ε) * ((Real.pi / M) ^ (d / 2) * (2 * Real.sqrt L)) ≤ Φ M := fun M hM ↦ by
    have hx_ge : x₀ ≤ Real.sqrt M := by
      have hx0_nn : 0 ≤ x₀ := by linarith [(hx₀ x₀ le_rfl).2]
      calc x₀ = Real.sqrt (x₀ ^ 2) := (Real.sqrt_sq hx0_nn).symm
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
    have hstep := (hx₀ (Real.sqrt M) hx_ge).1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (hM₀_ge1.trans hM)
    have hsqM : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
    rw [hsqM] at hstep
    have hV_pos : 0 < (Real.pi / M) ^ (d / 2) * (2 * Real.sqrt L) := by positivity
    rw [Real.norm_of_nonneg hV_pos.le, Real.norm_eq_abs, abs_sub_le_iff] at hstep
    dsimp only [δ] at hstep
    linarith
  have hΦ_M0_pos : 0 < Φ M₀ :=
    lt_of_lt_of_le (by positivity) (hΦ_ge_large M₀ le_rfl)
  have hlog_tend : Tendsto (fun K : ℝ ↦ d * Real.log (2 * K)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)).const_mul_atTop
      hd_pos
  have hev_K1 : ∀ᶠ K : ℝ in atTop,
      -Real.log (((2 : ℝ) ^ L)⁻¹ * Φ M₀) - C_lim ≤ d * Real.log (2 * K) :=
    (tendsto_atTop.mp hlog_tend) _
  have hev_K2 : ∀ᶠ K : ℝ in atTop, -C_lim ≤ d * Real.log (2 * K) :=
    (tendsto_atTop.mp hlog_tend) _
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_K1.and (hev_K2.and (eventually_gt_atTop (0 : ℝ))))
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hK_pos : 0 < K := (hK₀ K hK).2.2
  have hK_1 : -Real.log (((2 : ℝ) ^ L)⁻¹ * Φ M₀) - C_lim ≤ d * Real.log (2 * K) :=
    (hK₀ K hK).1
  have hK_2 : -C_lim ≤ d * Real.log (2 * K) := (hK₀ K hK).2.1
  let μ := uniformScaledCubeMeasure L K
  have hlt_top := cramerRateNeg_centeringQuadForm_lt_top hL1 hK_pos (mul_pos hL_pos hN)
  have hlow : C_lim ≤ (cramerRateNeg X μ ((L : ℝ) * N)).toReal - d * Real.log (2 * K) := by
    have h1 : avgRadExponent L N K ≤ (cramerRateNeg X μ ((L : ℝ) * N)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp
        (le_cramerRateNeg_centeringQuadForm hL hK_pos hN)
    have hE_eq : avgRadExponent L N K = C_lim + d * Real.log (2 * K) := by
      rw [avgRadExponent_def]
    linarith
  have hupper_t : ∀ t : ℝ, t ≤ 0 →
      t * ((L : ℝ) * N) - cgf X μ t ≤ C_lim + ε + d * Real.log (2 * K) := fun t ht ↦ by
    let lam : ℝ := -t
    have hlam_nn : 0 ≤ lam := neg_nonneg.mpr ht
    have hmgf_eq : mgf X μ (-lam) = ((2 : ℝ) ^ L)⁻¹ * Φ (K ^ 2 * lam) := by
      rw [mgf_centeringQuadForm_eq_projectedHelmertCube hL hK_pos lam]
      congr 1
      refine setIntegral_congr_fun (projectedHelmertCube_props hL1).2.2.1 fun y' _ ↦ ?_
      ring_nf
    have ht_eq : t = -lam := by ring
    rw [ht_eq, cgf, hmgf_eq]
    by_cases hregime : M₀ ≤ K ^ 2 * lam
    · have hlam_pos : 0 < lam := by
        by_contra hle
        have hlam0 : lam = 0 := le_antisymm (not_lt.mp hle) hlam_nn
        rw [hlam0, mul_zero] at hregime
        linarith
      have hΦ_lb := hΦ_ge_large (K ^ 2 * lam) hregime
      have hmgf_lb : Real.exp (-ε) *
          ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) * Real.sqrt L) ≤
          ((2 : ℝ) ^ L)⁻¹ * Φ (K ^ 2 * lam) := by
        have hpow2 : (2 : ℝ) ^ L = (2 : ℝ) ^ d * 2 := by
          have hL_eq : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hL_eq, pow_succ]
          rw [← Real.rpow_natCast]
        have hrpow2 : (4 : ℝ) ^ (d / 2) = (2 : ℝ) ^ d := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          congr 1
          ring
        have h4 : (2 * K) ^ 2 * lam = 4 * (K ^ 2 * lam) := by ring
        have hpi_eq : (Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) * Real.sqrt L =
            ((2 : ℝ) ^ L)⁻¹ * ((Real.pi / (K ^ 2 * lam)) ^ (d / 2) * (2 * Real.sqrt L)) := by
          rw [h4, show Real.pi / (4 * (K ^ 2 * lam)) = (Real.pi / (K ^ 2 * lam)) / 4 by ring,
            Real.div_rpow (div_nonneg Real.pi_pos.le (mul_pos (sq_pos_of_pos hK_pos) hlam_pos).le)
              zero_le_four, hrpow2, hpow2]
          ring
        calc Real.exp (-ε) * ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) * Real.sqrt L)
          _ = ((2 : ℝ) ^ L)⁻¹ *
                (Real.exp (-ε) * ((Real.pi / (K ^ 2 * lam)) ^ (d / 2) * (2 * Real.sqrt L))) := by
              rw [hpi_eq]; ring
          _ ≤ ((2 : ℝ) ^ L)⁻¹ * Φ (K ^ 2 * lam) :=
              mul_le_mul_of_nonneg_left hΦ_lb (by positivity)
      have hpos_rhs : 0 < Real.exp (-ε) *
          ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) * Real.sqrt L) := by positivity
      have hlog_lb := Real.log_le_log hpos_rhs hmgf_lb
      have hlog_lhs : Real.log (Real.exp (-ε) *
          ((Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) * Real.sqrt L)) =
          -ε + d / 2 * Real.log Real.pi - d * Real.log (2 * K) - d / 2 * Real.log lam +
            2⁻¹ * Real.log (L : ℝ) := by
        have h1 : 0 < Real.pi / ((2 * K) ^ 2 * lam) := by positivity
        have h2 : 0 < (Real.pi / ((2 * K) ^ 2 * lam)) ^ (d / 2) := Real.rpow_pos_of_pos h1 _
        rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos h2 (Real.sqrt_pos.mpr hL_pos)).ne',
          Real.log_exp, Real.log_mul h2.ne' (Real.sqrt_pos.mpr hL_pos).ne',
          Real.log_rpow h1, Real.log_sqrt hL_pos.le,
          Real.log_div Real.pi_pos.ne' (mul_pos (pow_pos (by linarith) 2) hlam_pos).ne',
          Real.log_mul (pow_pos (by linarith) 2).ne' hlam_pos.ne',
          show (2 * K) ^ 2 = (2 * K) ^ (2 : ℕ) by rfl, Real.log_pow]
        ring
      have hmax_lam := neg_mul_add_mul_log_le (mul_pos hL_pos hN) (half_pos hd_pos) hlam_pos
      have hlog_clim : -((d / 2) : ℝ) + (d / 2) * Real.log ((d / 2) / ((L : ℝ) * N)) -
          d / 2 * Real.log Real.pi - 2⁻¹ * Real.log (L : ℝ) = C_lim := by
        dsimp only [C_lim]
        have hid : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) =
            ((d / 2) / ((L : ℝ) * N)) / (Real.pi * Real.exp 1) := by
          rw [hd_cast]
          field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hN.ne', hL_pos.ne']
        rw [hid, Real.log_div (div_pos (half_pos hd_pos) (mul_pos hL_pos hN)).ne'
            (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
          Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        ring
      linarith
    · rw [not_le] at hregime
      have hΦ_mono : Φ M₀ ≤ Φ (K ^ 2 * lam) :=
        hΦ_anti (show (0 : ℝ) ≤ K ^ 2 * lam by positivity)
          (zero_le_one.trans hM₀_ge1) hregime.le
      have hmgf_lb : ((2 : ℝ) ^ L)⁻¹ * Φ M₀ ≤ ((2 : ℝ) ^ L)⁻¹ * Φ (K ^ 2 * lam) :=
        mul_le_mul_of_nonneg_left hΦ_mono (by positivity)
      have hlog_lb := Real.log_le_log (mul_pos (by positivity) hΦ_M0_pos) hmgf_lb
      have hlam_nonpos : -lam * ((L : ℝ) * N) ≤ 0 := by nlinarith [mul_pos hL_pos hN]
      linarith
  have hrate_ub : cramerRateNeg X μ ((L : ℝ) * N) ≤
      ENNReal.ofReal (C_lim + ε + d * Real.log (2 * K)) := by
    rw [cramerRateNeg_def]
    refine sSup_le ?_
    rintro _ ⟨t, ⟨_, ht0⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hupper_t t ht0)
  have hhigh : (cramerRateNeg X μ ((L : ℝ) * N)).toReal - d * Real.log (2 * K) ≤ C_lim + ε := by
    have hnn : 0 ≤ C_lim + ε + d * Real.log (2 * K) := by linarith
    have hto := ENNReal.toReal_le_of_le_ofReal hnn hrate_ub
    linarith
  dsimp only [d, C_lim, X, μ, ε] at hlow hhigh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end FixedAndLargeKLDP

/-! ### 4. Erratum Disproofs for Lemma  -/

section AvgRadExponentErratum

/-- **Erratum 1 for  (positive sign `+n E(K)` fails)**:
for every $L \ge 2$ and $N > 0$, there exists $K > 0$ with $E(K) > 0$. For any such $K$ and any
error sequence `err : ℕ → ℝ` with `err n / n → 0`, the literal formula
$\mathbb{P}_K(\overline{\mathrm{rad}}^2(X_1,\dots,X_L) \le nN) =
  \mathrm{e}^{n E(K) + \mathrm{err}(n)}$
fails for all sufficiently large $n$ (in fact the LHS decays to $0$ while the RHS diverges to
$+\infty$). -/
theorem not_avgRadExponent_pos_sign {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ 0 < avgRadExponent L N K ∧
      Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
        {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N}).toReal)
        atTop (𝓝 0) ∧
      ∀ err : ℕ → ℝ, Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (𝓝 0) →
        ¬ ∀ᶠ n : ℕ in atTop,
          ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
            {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N}).toReal =
            Real.exp ((n : ℝ) * avgRadExponent L N K + err n) := by
  have hd_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have htend : Tendsto (fun K : ℝ ↦ avgRadExponent L N K) atTop atTop := by
    have hlog : Tendsto (fun K : ℝ ↦ ((L - 1 : ℕ) : ℝ) * Real.log (2 * K)) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop zero_lt_two)).const_mul_atTop hd_pos
    simpa only [avgRadExponent_def] using tendsto_const_nhds.add_atTop hlog
  obtain ⟨K, hE_pos, hK_pos⟩ :=
    ((tendsto_atTop.mp htend) 1).and (eventually_gt_atTop (0 : ℝ)) |>.exists
  let E := avgRadExponent L N K
  have hE : 0 < E := by dsimp [E]; linarith
  have hdecay : Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
        {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N}).toReal)
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * E)) atTop (𝓝 0) := by
      have hneg_atBot : Tendsto (fun n : ℕ ↦ -(n : ℝ) * E) atTop atBot := by
        simpa [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hE)
      exact Real.tendsto_exp_atBot.comp hneg_atBot
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hexp0
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (measure_pi_listAvgRadSq_le_exp_bound hn hL hK_pos hN)
  refine ⟨K, hK_pos, hE, hdecay, fun err herr heq ↦ ?_⟩
  have hev_err : ∀ᶠ n : ℕ in atTop, -(E / 2) ≤ err n / (n : ℝ) :=
    ((tendsto_order.mp herr).1 (-(E / 2)) (by linarith)).mono fun _ h ↦ h.le
  have hev_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Nat.cast_pos.mpr hn
  have hev_rhs : ∀ᶠ n : ℕ in atTop, 1 < Real.exp ((n : ℝ) * E + err n) := by
    filter_upwards [hev_err, hev_pos] with n hn_err hn_pos
    have h1 : (n : ℝ) * (E / 2) ≤ (n : ℝ) * E + err n := by
      have hmul := mul_le_mul_of_nonneg_left hn_err hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
      linarith
    have hpos : 0 < (n : ℝ) * E + err n := lt_of_lt_of_le (by positivity) h1
    exact Real.one_lt_exp_iff.mpr hpos
  obtain ⟨n, _, h_eq, h_gt1⟩ := (hev_pos.and (heq.and hev_rhs)).exists
  have : IsProbabilityMeasure (uniformScaledCubeMeasure n K) :=
    isProbabilityMeasure_uniformScaledCubeMeasure hK_pos
  have hle1 : ((Measure.pi fun _ : Fin L ↦ uniformScaledCubeMeasure n K)
      {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
  linarith

/-- **Erratum 2 for  ($o(n)$ cannot be independent of $K$)**:
for fixed $L = 2$, $N = 2$, $K = 1$:
1. For **every** $n \ge 1$, the probability equals $1$, while $E(1) < 0$.
2. Even with the corrected minus sign $-n E(K) + \mathrm{err}(n)$, there is **no** error sequence
   `err : ℕ → ℝ` with `err n / n → 0` independent of $K$ that matches the probability for all
   $K > 0$. -/
theorem prob_avgRadSq_le_eq_one_and_avgRadExponent_neg :
    (∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin 2 ↦ uniformScaledCubeMeasure n 1)
        {x : Fin 2 → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * 2} = 1) ∧
    avgRadExponent 2 2 1 < 0 ∧
    ¬ ∃ err : ℕ → ℝ, Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ K : ℝ, 0 < K → ∀ᶠ n : ℕ in atTop,
        ((Measure.pi fun _ : Fin 2 ↦ uniformScaledCubeMeasure n K)
          {x : Fin 2 → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * 2}).toReal =
          Real.exp (-(n : ℝ) * avgRadExponent 2 2 K + err n) := by
  have hprob1 : ∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin 2 ↦ uniformScaledCubeMeasure n 1)
        {x : Fin 2 → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * 2} = 1 := fun n hn ↦ by
    have : IsProbabilityMeasure (uniformScaledCubeMeasure n 1) :=
      isProbabilityMeasure_uniformScaledCubeMeasure one_pos
    let P := Measure.pi fun _ : Fin 2 ↦ uniformScaledCubeMeasure n 1
    let good : Set (Fin 2 → EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i : Fin 2, x i ∈ scaledCube n 1}
    have hgood_sub : good ⊆
        {x : Fin 2 → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * 2} := fun x hx ↦ by
      rw [mem_ofPred_eq, listAvgRadSq_eq_pairwise_dist_sq]
      have hdist_le : ‖x 0 - x 1‖ ^ 2 ≤ 4 * (n : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin n, ‖(x 0 - x 1) j‖ ^ 2
          _ ≤ ∑ _ : Fin n, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have h0 := (mem_scaledCube.mp (hx 0)) j
              have h1 := (mem_scaledCube.mp (hx 1)) j
              have habs : |(x 0 - x 1) j| ≤ 2 := by
                rw [PiLp.sub_apply, abs_le]
                exact ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
              rw [Real.norm_eq_abs]
              exact (sq_le_sq' (by linarith [abs_nonneg ((x 0 - x 1) j)]) habs).trans_eq
                (by norm_num : (2 : ℝ) ^ 2 = 4)
          _ = 4 * (n : ℝ) := by simp [mul_comm]
      have hsum : (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2) =
          2 * ‖x 0 - x 1‖ ^ 2 := by
        rw [Fin.sum_univ_two]
        have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton, norm_sub_rev (x 1) (x 0)]
        ring
      rw [hsum]
      norm_num
      linarith
    have hgood_compl : P goodᶜ = 0 := by
      have hsub_union : goodᶜ ⊆ ⋃ i : Fin 2, Function.eval i ⁻¹' (scaledCube n 1)ᶜ := by
        intro x hx
        simp only [good, mem_compl_iff, mem_ofPred_eq, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact mem_iUnion.mpr ⟨i, hi⟩
      refine measure_mono_null hsub_union (measure_iUnion_null fun i ↦ ?_)
      exact Measure.pi_eval_preimage_null (fun _ : Fin 2 ↦ uniformScaledCubeMeasure n 1)
        (uniformScaledCubeMeasure_compl_eq_zero n 1)
    have hge1 : 1 ≤ P good := by
      have h1 : P good + P goodᶜ = P univ := by
        have hnull : NullMeasurableSet good P :=
          NullMeasurableSet.of_compl (NullMeasurableSet.of_null hgood_compl)
        exact measure_add_measure_compl₀ hnull
      rw [hgood_compl, add_zero, measure_univ] at h1
      exact h1.ge
    exact le_antisymm prob_le_one (hge1.trans (measure_mono hgood_sub))
  have hE_neg : avgRadExponent 2 2 1 < 0 := by
    have h1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [avgRadExponent_def, h1, h2]
    have hcombine : 1 / 2 * Real.log ((2 - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * 2 * 2)) -
        2⁻¹ * Real.log (2 : ℝ) + 1 * Real.log (2 * 1) =
        2⁻¹ * Real.log (1 / (4 * Real.pi * Real.exp 1)) := by
      have hid1 : (2 - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * 2 * 2) =
          (8 * Real.pi * Real.exp 1)⁻¹ := by ring
      have hid2 : 1 / (4 * Real.pi * Real.exp 1) = (4 * Real.pi * Real.exp 1)⁻¹ := by ring
      have hid3 : (8 * Real.pi * Real.exp 1)⁻¹ = (4 * Real.pi * Real.exp 1)⁻¹ * 2⁻¹ := by ring
      rw [hid1, hid2, hid3, Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_inv, mul_one]
      ring
    rw [hcombine]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlt1 : 1 / (4 * Real.pi * Real.exp 1) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hlog_neg : Real.log (1 / (4 * Real.pi * Real.exp 1)) < 0 :=
      Real.log_neg (by positivity) hlt1
    linarith
  refine ⟨hprob1, hE_neg, ?_⟩
  rintro ⟨err, herr, hall⟩
  have heq1 := hall 1 one_pos
  have hev_err : ∀ᶠ n : ℕ in atTop, avgRadExponent 2 2 1 / 2 ≤ err n / (n : ℝ) :=
    ((tendsto_order.mp herr).1 (avgRadExponent 2 2 1 / 2) (by linarith)).mono fun _ h ↦ h.le
  have hev_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn, h_eq, h_err⟩ := (hev_pos.and (heq1.and hev_err)).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hprob1 n hn, ENNReal.toReal_one] at h_eq
  have hlog := congrArg Real.log h_eq
  rw [Real.log_one, Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left h_err hn_pos.le
  rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
  have hpos_rhs : 0 < -(n : ℝ) * avgRadExponent 2 2 1 + err n := by nlinarith
  linarith

end AvgRadExponentErratum

end Papers.arxiv_2211_04407
