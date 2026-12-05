module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.FanoAppendix
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.Statistics.HighDimensional.MetricAssouad
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Embedding of Isotonic Regression into Optimal Transport Regression

Formalization of the first half of the proof of Theorem  in Section 3 of
`arXiv:2206.01447v1` (lines 215–236):
1. **Dirac embedding** (`diracRegressor`, `diracResponse`, `diracSampleEmbed`): embeds
   $x \in [a, b]$ as $\delta_x \in \mathcal{W}_2([a, b])$ and $y \in \mathbb{R}$ as
   $\delta_y \in \mathcal{W}_2(\mathbb{R})$. Shows $T \# \delta_x = \delta_{T(x)}$,
   $d_{\mathcal{W}_2}(\delta_{y_1}, \delta_{y_2}) = |y_1 - y_2|$, and that the Fréchet
   least-squares functional $M_N(T)$ on $\{(\delta_{X_i}, \delta_{Y_i})\}_{i=1}^N$ reduces
   identically to $\frac{1}{2N}\sum_{i=1}^N (T(X_i) - Y_i)^2$.
2. **Gaussian-shifted Dirac submodel** (`unitIntervalUniform`, `diracUniformRegressorLaw`,
   `gaussianShiftNoise`, `isotonicPairLaw`, `isotonicSampleLaw`, `gaussianDiracOTLaw`):
   constructs $\Omega = [0, 1]$, $P_M$ supported on $\{\delta_x : x \in [0, 1]\}$ with density
   $p = \mathrm{Unif}([0, 1])$, proving $Q = p$, and sets $T_{\epsilon_i}(x) = x + \sigma Z_i$ with
   $Z_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ ($\sigma > 0$), verifying
   `AssumptionNoise` and embedding isotonic regression minimax risk into OT regression minimax
   risk (`isotonicMinimaxRiskL2_le_otMinimaxRiskL2`).
3. **Product-Gaussian KL divergence identity and bracketing-to-KL covering bound**
   (`klDiv_isotonicSampleLaw_same_var`, `isSqrtKLCover_of_isL2BracketingCover`): proves
   $D(P_{T_1}^{\otimes N} \Vert P_{T_2}^{\otimes N}) = \frac{N}{2\sigma^2}\|T_1 - T_2\|_{L^2(Q)}^2$
   and constructs a finite square-root KL cover from any finite $L^2(Q)$-bracketing cover.

## Main declarations

- `diracRegressor`, `diracResponse`, `diracSampleEmbed`, `pushforwardRegressor_dirac`,
  `pushforwardWasserstein_dirac`, `dist_diracResponse`, `frechetLeastSquaresObj_dirac`: Dirac
  embedding and Fréchet least-squares reduction.
- `unitIntervalUniform`, `diracUniformRegressorLaw`, `avgRegressorMeasure_diracUniformRegressorLaw`:
  uniform Dirac regressor law with $Q = \mathrm{Unif}([0, 1])$.
- `gaussianShiftNoise`, `gaussianCondKernel`, `isotonicPairLaw`, `isotonicSampleLaw`,
  `gaussianDiracOTLaw`, `isotonicMinimaxRiskL2_le_otMinimaxRiskL2`: Gaussian-shifted isotonic
  submodel and minimax risk reduction.
- `klDiv_isotonicPairLaw_same_var`, `klDiv_isotonicSampleLaw_same_var`,
  `isSqrtKLCover_of_isL2BracketingCover`: exact product Gaussian KL divergence formula and
  $L^2$-bracketing to square-root KL covering reduction.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`), Section 3:
- Lines 219–220: `unitIntervalUniform`, `diracUniformRegressorLaw`,
  `avgRegressorMeasure_diracUniformRegressorLaw`.
- Lines 221–226: `gaussianShiftNoise`, `isotonicPairLaw`, `isotonicSampleLaw`,
  `gaussianDiracOTLaw`, `frechetLeastSquaresObj_dirac`,
  `isotonicMinimaxRiskL2_le_otMinimaxRiskL2`.
- Lines 227–236: `klDiv_isotonicPairLaw_same_var`, `klDiv_isotonicSampleLaw_same_var`,
  `isSqrtKLCover_of_isL2BracketingCover`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Dirac Embedding and Reduction of Fréchet Least Squares -/

section DiracEmbedding

variable {a b : ℝ}

/-- Embed a point $x \in [a, b]$ as the Dirac probability distribution $\delta_x$ in
$\mathcal{W}_2([a, b])$. -/
@[expose] def diracRegressor (x : DomainInterval a b) : RegressorSpace a b :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by
      rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x _]
      simp [diracProba])

/-- Embed a real number $y \in \mathbb{R}$ as the Dirac probability distribution $\delta_y$ in
$\mathcal{W}_2(\mathbb{R})$. -/
@[expose] def diracResponse (y : ℝ) : ResponseSpace :=
  TauCeti.WassersteinSpace.mk (diracProba y)
    (by
      rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist y _]
      simp [diracProba])

/-- The underlying measure of `diracRegressor x` is `Measure.dirac x`. -/
@[simp, grind =]
theorem coe_diracRegressor (x : DomainInterval a b) :
    ((diracRegressor x : ProbabilityMeasure (DomainInterval a b)) :
      Measure (DomainInterval a b)) = Measure.dirac x := by
  rw [diracRegressor, TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- The underlying measure of `diracResponse y` is `Measure.dirac y`. -/
@[simp, grind =]
theorem coe_diracResponse (y : ℝ) :
    ((diracResponse y : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac y := by
  rw [diracResponse, TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- `diracRegressor` is measurable. -/
theorem measurable_diracRegressor : Measurable (diracRegressor (a := a) (b := b)) :=
  TauCeti.WassersteinSpace.measurable_mk measurable_diracProba _

/-- `diracResponse` is measurable. -/
theorem measurable_diracResponse : Measurable diracResponse :=
  TauCeti.WassersteinSpace.measurable_mk measurable_diracProba _

/-- Embed an $N$-sample $(X_i, Y_i)_{i=1}^N \in ([a, b] \times \mathbb{R})^N$ as Dirac pairs
$(\delta_{X_i}, \delta_{Y_i})_{i=1}^N \in
  (\mathcal{W}_2([a, b]) \times \mathcal{W}_2(\mathbb{R}))^N$. -/
@[expose] def diracSampleEmbed (N : ℕ) (s : Fin N → DomainInterval a b × ℝ) :
    Fin N → RegressorSpace a b × ResponseSpace :=
  fun i ↦ (diracRegressor (s i).1, diracResponse (s i).2)

/-- `diracSampleEmbed N` is measurable. -/
theorem measurable_diracSampleEmbed (N : ℕ) :
    Measurable (diracSampleEmbed (a := a) (b := b) N) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_diracRegressor.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
      (measurable_diracResponse.comp (measurable_snd.comp (measurable_pi_apply i)))

/-- Pushing forward $\delta_x \in \mathcal{W}_2([a, b])$ by $T \in \mathcal{T}$ gives
$\delta_{T(x)} \in \mathcal{W}_2(\mathbb{R})$. -/
@[simp, grind =]
theorem pushforwardWasserstein_dirac {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (x : DomainInterval a b) :
    pushforwardWasserstein hT (diracRegressor x) = diracResponse (T x : ℝ) := by
  apply TauCeti.WassersteinSpace.ext
  ext s hs
  simp

/-- Pushing forward $\delta_x \in \mathcal{W}_2([a, b])$ by $T \in \mathcal{T}$ gives
$\delta_{T(x)} \in \mathcal{W}_2([a, b])$. -/
@[simp, grind =]
theorem pushforwardRegressor_dirac {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (x : DomainInterval a b) :
    pushforwardRegressor hT (diracRegressor x) = diracRegressor (T x) := by
  apply TauCeti.WassersteinSpace.ext
  ext s hs
  rw [coe_pushforwardRegressor, coe_diracRegressor, coe_diracRegressor,
    Measure.map_dirac' (measurable_of_mem_optimalTransportMapSet hT)]

/-- Pushing forward $\delta_x \in \mathcal{W}_2([a, b])$ by a monotone error map $T_\epsilon$
gives $\delta_{T_\epsilon(x)} \in \mathcal{W}_2(\mathbb{R})$. -/
@[simp, grind =]
theorem pushforwardMonotoneError_dirac {T_eps : DomainInterval a b → ℝ}
    (hmono : Monotone T_eps) (x : DomainInterval a b) :
    pushforwardMonotoneError hmono (diracRegressor x) = diracResponse (T_eps x) := by
  apply TauCeti.WassersteinSpace.ext
  ext s hs
  simp

/-- The $2$-Wasserstein distance between two Dirac response measures $\delta_{y_1}$ and
$\delta_{y_2}$ equals $|y_1 - y_2|$. -/
theorem dist_diracResponse (y₁ y₂ : ℝ) :
    dist (diracResponse y₁) (diracResponse y₂) = |y₁ - y₂| := by
  rw [TauCeti.WassersteinSpace.dist_def]
  simp [TauCeti.wassersteinEDist_dirac_dirac, edist_dist, Real.dist_eq]

/-- On Dirac observation pairs $\{(\delta_{X_i}, \delta_{Y_i})\}_{i=1}^N$, the Fréchet
least-squares objective $M_N(T)$ reduces to the classical isotonic least-squares objective
$\frac{1}{2N}\sum_{i=1}^N (T(X_i) - Y_i)^2$. -/
theorem frechetLeastSquaresObj_dirac {N : ℕ} {Q : Measure (DomainInterval a b)}
    (X : Fin N → DomainInterval a b) (Y : Fin N → ℝ)
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q) :
    frechetLeastSquaresObj (fun i ↦ diracRegressor (X i)) (fun i ↦ diracResponse (Y i)) hT =
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ((T (X i) : ℝ) - Y i) ^ 2 := by
  rw [frechetLeastSquaresObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pushforwardWasserstein_dirac, dist_diracResponse, sq_abs]

end DiracEmbedding

/-! ### 2. Gaussian-Shifted Dirac Submodel on $[0, 1]$ (Lines 219–226) -/

section GaussianSubmodel

/-- The uniform probability measure $p = \mathrm{Unif}([0, 1])$ on `DomainInterval 0 1`. -/
@[expose] def unitIntervalUniform : Measure (DomainInterval 0 1) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val

/-- `unitIntervalUniform` is a probability measure on `DomainInterval 0 1`. -/
scoped instance isProbabilityMeasure_unitIntervalUniform :
    IsProbabilityMeasure unitIntervalUniform := by
  refine ⟨?_⟩
  rw [unitIntervalUniform, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs) _
    MeasurableSet.univ]
  have hr : Subtype.val '' (Set.univ : Set (DomainInterval 0 1)) = Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [hr, Measure.restrict_apply measurableSet_Icc, Set.inter_self]
  simp

/-- The Dirac regressor law $P_M = p.\mathrm{map}\,\delta$ supported on
$\{\delta_x : x \in [0, 1]\}$ with density $p = \mathrm{Unif}([0, 1])$. -/
@[expose] def diracUniformRegressorLaw : Measure (RegressorSpace 0 1) :=
  unitIntervalUniform.map diracRegressor

/-- `diracUniformRegressorLaw` is a probability measure. -/
scoped instance isProbabilityMeasure_diracUniformRegressorLaw :
    IsProbabilityMeasure diracUniformRegressorLaw :=
  ⟨by rw [diracUniformRegressorLaw, Measure.map_apply measurable_diracRegressor MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- **Identity $Q = p$ (line 220)**: the linear average regressor measure induced by
`diracUniformRegressorLaw` equals `unitIntervalUniform`. -/
theorem avgRegressorMeasure_diracUniformRegressorLaw :
    avgRegressorMeasure diracUniformRegressorLaw = unitIntervalUniform := by
  ext A hA
  rw [avgRegressorMeasure_apply diracUniformRegressorLaw hA, diracUniformRegressorLaw,
    lintegral_map _ measurable_diracRegressor]
  · simp_rw [coe_diracRegressor]
    calc ∫⁻ x : DomainInterval 0 1, Measure.dirac x A ∂unitIntervalUniform
        = ∫⁻ x : DomainInterval 0 1, A.indicator 1 x ∂unitIntervalUniform := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ A <;> simp [Measure.dirac_apply', hA, hx]
      _ = unitIntervalUniform A := lintegral_indicator_one hA
  · exact (Measure.measurable_coe hA).comp
      (measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)

/-- The product standard Gaussian probability measure $\mathbb{P}_0 = \mathcal{N}(0, 1)^{\otimes N}$
on $\mathbb{R}^N$. -/
@[expose] def stdGaussianProdMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 1

/-- `stdGaussianProdMeasure N` is a probability measure. -/
scoped instance isProbabilityMeasure_stdGaussianProdMeasure (N : ℕ) :
    IsProbabilityMeasure (stdGaussianProdMeasure N) :=
  Measure.pi.instIsProbabilityMeasure _

/-- The Gaussian-shift noise process $T_{\epsilon_i}(\omega)(x) = x + \sigma \omega_i$ on
$[0, 1]$ with $\sigma > 0$, satisfying `AssumptionNoise 0 1 N (Fin N → ℝ)` (lines 221–224). -/
@[expose] def gaussianShiftNoise (N : ℕ) (σ : ℝ) : AssumptionNoise 0 1 N (Fin N → ℝ) where
  prob := stdGaussianProdMeasure N
  isProb := isProbabilityMeasure_stdGaussianProdMeasure N
  errMap := fun i ω x ↦ (x : ℝ) + σ * ω i
  mono := fun _ _ _ _ hxy ↦ by
    have hxy' : (_ : ℝ) ≤ (_ : ℝ) := Subtype.coe_le_coe.mpr hxy
    linarith
  measurable_uncurry := fun i ↦
    (continuous_subtype_val.measurable.comp measurable_snd).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  indep := by
    have hind : iIndepFun (fun i (ω : Fin N → ℝ) ↦ ω i) (stdGaussianProdMeasure N) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hind.comp (fun _ (z : ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * z) fun _ ↦
      measurable_pi_iff.mpr fun _ ↦ measurable_const.add (measurable_const.mul measurable_id)
  identDistrib := fun i j ↦ by
    have hmap : ∀ k : Fin N,
        Measure.map (fun (ω : Fin N → ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * ω k)
          (stdGaussianProdMeasure N) =
          (gaussianReal 0 1).map (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * z) := fun k ↦ by
      have hcomp :
          (fun (ω : Fin N → ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * ω k) =
            (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * z) ∘
              (fun ω : Fin N → ℝ ↦ ω k) := rfl
      have hg : Measurable (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + σ * z) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_const.add (measurable_const.mul measurable_id)
      rw [hcomp, ← Measure.map_map hg (measurable_pi_apply k), stdGaussianProdMeasure,
        (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k).map_eq]
    rw [hmap i, hmap j]
  unbiased := fun i ↦ Filter.Eventually.of_forall fun x _ ↦ by
    have hpres := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i
    have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      MemLp.integrable one_le_two (memLp_id_gaussianReal 2)
    have hint_eval : Integrable (fun ω : Fin N → ℝ ↦ ω i) (stdGaussianProdMeasure N) := by
      refine (integrable_map_measure measurable_id.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp ?_
      unfold stdGaussianProdMeasure
      rw [hpres.map_eq]
      exact hint_id
    rw [integral_add (integrable_const x) (hint_eval.const_mul σ), integral_const,
      integral_const_mul,
      ← integral_map (f := fun z : ℝ ↦ z) (φ := fun ω : Fin N → ℝ ↦ ω i)
        (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable]
    unfold stdGaussianProdMeasure
    rw [hpres.map_eq, integral_id_gaussianReal]
    simp

/-- The conditional Gaussian Markov kernel $x \mapsto \mathcal{N}(T(x), v)$ on
`DomainInterval 0 1`. -/
@[expose] def gaussianCondKernel (v : ℝ≥0) (T : DomainInterval 0 1 → DomainInterval 0 1)
    (hT : Measurable T) : Kernel (DomainInterval 0 1) ℝ where
  toFun x := gaussianReal (T x : ℝ) v
  measurable' := measurable_gaussianReal.comp
    ((continuous_subtype_val.measurable.comp hT).prodMk measurable_const)

/-- `gaussianCondKernel v T hT` is a Markov kernel. -/
scoped instance isMarkovKernel_gaussianCondKernel (v : ℝ≥0)
    (T : DomainInterval 0 1 → DomainInterval 0 1) (hT : Measurable T) :
    IsMarkovKernel (gaussianCondKernel v T hT) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (T x : ℝ) v))⟩

/-- Single-pair Gaussian isotonic regression law $P_T^{(1)} = p \otimes_m \mathcal{N}(T(x), v)$ on
$[0, 1] \times \mathbb{R}$. -/
@[expose] def isotonicPairLaw (v : ℝ≥0) (T : DomainInterval 0 1 → DomainInterval 0 1)
    (hT : Measurable T) : Measure (DomainInterval 0 1 × ℝ) :=
  unitIntervalUniform ⊗ₘ gaussianCondKernel v T hT

/-- `isotonicPairLaw v T hT` is a probability measure. -/
scoped instance isProbabilityMeasure_isotonicPairLaw (v : ℝ≥0)
    (T : DomainInterval 0 1 → DomainInterval 0 1) (hT : Measurable T) :
    IsProbabilityMeasure (isotonicPairLaw v T hT) := by
  unfold isotonicPairLaw
  infer_instance

/-- $N$-sample i.i.d. Gaussian isotonic regression law $P_T^{(N)} = (P_T^{(1)})^{\otimes N}$ on
$([0, 1] \times \mathbb{R})^N$. -/
@[expose] def isotonicSampleLaw (N : ℕ) (v : ℝ≥0) (T : DomainInterval 0 1 → DomainInterval 0 1)
    (hT : Measurable T) : Measure (Fin N → DomainInterval 0 1 × ℝ) :=
  Measure.pi fun _ : Fin N ↦ isotonicPairLaw v T hT

/-- `isotonicSampleLaw N v T hT` is a probability measure. -/
scoped instance isProbabilityMeasure_isotonicSampleLaw (N : ℕ) (v : ℝ≥0)
    (T : DomainInterval 0 1 → DomainInterval 0 1) (hT : Measurable T) :
    IsProbabilityMeasure (isotonicSampleLaw N v T hT) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma lintegral_fin_nat_prod_eq_prod' {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Fin n → Measure E} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_empty_univ]
  | succ n ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    calc
      ∫⁻ x : Fin (n + 1) → E, ∏ i : Fin (n + 1), f i (x i) ∂(Measure.pi μ)
          = ∫⁻ p : E × (Fin n → E), f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
              ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
            rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
            refine lintegral_congr fun p ↦ ?_
            simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove,
              Fin.cons_zero, Fin.cons_succ, cast_eq]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y : Fin n → E, ∏ i : Fin n, f (Fin.succ i) (y i)
              ∂(Measure.pi fun i : Fin n ↦ μ i.succ) :=
            lintegral_prod_mul (hf 0).aemeasurable
              (Finset.measurable_prod Finset.univ fun (i : Fin n) _ ↦
                (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
            rw [ih fun i ↦ hf i.succ]
      _ = ∏ i : Fin (n + 1), ∫⁻ x, f i x ∂(μ i) :=
            (Fin.prod_univ_succ fun i ↦ ∫⁻ x, f i x ∂(μ i)).symm

private lemma isotonicSampleLaw_one_eq_map_prod (N : ℕ)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Measurable T₀) :
    isotonicSampleLaw N 1 T₀ hT₀ =
      ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod (stdGaussianProdMeasure N)).map
        (fun p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) ↦
          fun i ↦ (p.1 i, (T₀ (p.1 i) : ℝ) + p.2 i)) := by
  let φ : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) → (Fin N → DomainInterval 0 1 × ℝ) :=
    fun p i ↦ (p.1 i, (T₀ (p.1 i) : ℝ) + p.2 i)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        (((continuous_subtype_val.measurable.comp hT₀).comp
          ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd))
  change Measure.pi (fun _ : Fin N ↦ isotonicPairLaw 1 T₀ hT₀) = _
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hφ)]
  have hslice : ∀ x : Fin N → DomainInterval 0 1,
      stdGaussianProdMeasure N (Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin N, gaussianCondKernel 1 T₀ hT₀ (x i) (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i : Fin N ↦ {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, φ]
    have hpi : stdGaussianProdMeasure N
        (Set.univ.pi fun i : Fin N ↦ {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i}) =
        ∏ i : Fin N, gaussianReal 0 1 {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} :=
      Measure.pi_pi _ _
    rw [hpre, hpi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpre_i : {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} =
        ((T₀ (x i) : ℝ) + ·) ⁻¹' (Prod.mk (x i) ⁻¹' s i) := rfl
    rw [hpre_i, ← Measure.map_apply (measurable_const_add _) (measurable_prodMk_left (hs i)),
      gaussianReal_map_const_add, zero_add]
    rfl
  simp_rw [hslice]
  rw [lintegral_fin_nat_prod_eq_prod'
    (fun i ↦ ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.compProd_apply (hs i)).symm

/-- The `N`-sample Dirac-embedded Gaussian isotonic law is the `N`-fold product of the
Dirac-embedded single-pair law. -/
theorem gaussianDiracOTLaw_domains_sampleLaw_eq (N : ℕ)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Measurable T₀) :
    (isotonicSampleLaw N 1 T₀ hT₀).map (diracSampleEmbed N) =
      Measure.pi fun _ : Fin N ↦
        (isotonicPairLaw 1 T₀ hT₀).map (fun q ↦ (diracRegressor q.1, diracResponse q.2)) := by
  have hpair_meas : Measurable fun q : DomainInterval 0 1 × ℝ ↦
      (diracRegressor q.1, diracResponse q.2) :=
    (measurable_diracRegressor.comp measurable_fst).prodMk
      (measurable_diracResponse.comp measurable_snd)
  have : IsProbabilityMeasure ((isotonicPairLaw 1 T₀ hT₀).map
      (fun q : DomainInterval 0 1 × ℝ ↦ (diracRegressor q.1, diracResponse q.2))) :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_diracSampleEmbed N) (MeasurableSet.univ_pi hs)]
  have hpre : diracSampleEmbed N ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin N ↦
        (fun q : DomainInterval 0 1 × ℝ ↦ (diracRegressor q.1, diracResponse q.2)) ⁻¹' s i := by
    ext x; simp [diracSampleEmbed]
  rw [hpre, isotonicSampleLaw, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Measure.map_apply hpair_meas (hs i)).symm

/-- Model (1) pushforward representation for `gaussianDiracOTLaw N`: pushing forward
`diracUniformRegressorLaw^{\otimes N} \times \mathcal{N}(0, 1)^{\otimes N}` via
$(\mu_i, \omega) \mapsto (\mu_i, T_{\epsilon_i}(\omega)\#(T_0\#\mu_i))$ yields the
Dirac-embedded isotonic Gaussian sample law. -/
theorem gaussianDiracOTLaw_sampleLaw_eq (N : ℕ) {Q : Measure (DomainInterval 0 1)}
    (T₀ : optimalTransportMapSet 0 1 Q) :
    (isotonicSampleLaw N 1 T₀.1 (measurable_of_mem_optimalTransportMapSet T₀.2)).map
        (diracSampleEmbed N) =
      Measure.map
        (fun p : (Fin N → RegressorSpace 0 1) × (Fin N → ℝ) ↦
          fun i ↦ (p.1 i, pushforwardMonotoneError ((gaussianShiftNoise N 1).mono i p.2)
            (pushforwardRegressor T₀.2 (p.1 i))))
        ((Measure.pi fun _ : Fin N ↦ diracUniformRegressorLaw).prod
          (gaussianShiftNoise N 1).prob) := by
  have hT₀ : Measurable T₀.1 := measurable_of_mem_optimalTransportMapSet T₀.2
  let ψ : (Fin N → DomainInterval 0 1) → (Fin N → RegressorSpace 0 1) :=
    fun X i ↦ diracRegressor (X i)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦ measurable_diracRegressor.comp (measurable_pi_apply i)
  have hpi_reg : Measure.pi (fun _ : Fin N ↦ diracUniformRegressorLaw) =
      (Measure.pi fun _ : Fin N ↦ unitIntervalUniform).map ψ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs)]
    have hpre : ψ ⁻¹' Set.univ.pi s = Set.univ.pi fun i : Fin N ↦ diracRegressor ⁻¹' s i := by
      ext X; simp [ψ]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [diracUniformRegressorLaw, Measure.map_apply measurable_diracRegressor (hs i)]
  let F : (Fin N → RegressorSpace 0 1) × (Fin N → ℝ) →
      Fin N → RegressorSpace 0 1 × ResponseSpace :=
    fun p i ↦ (p.1 i, pushforwardMonotoneError ((gaussianShiftNoise N 1).mono i p.2)
      (pushforwardRegressor T₀.2 (p.1 i)))
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((gaussianShiftNoise N 1).measurable_pushforwardMonotoneError i).comp
        (measurable_snd.prodMk ((measurable_pushforwardRegressor T₀.2).comp
          ((measurable_pi_apply i).comp measurable_fst))))
  let φ : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) → Fin N → DomainInterval 0 1 × ℝ :=
    fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        (((continuous_subtype_val.measurable.comp hT₀).comp
          ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd))
  have hcomp : F ∘ Prod.map ψ id = diracSampleEmbed N ∘ φ := by
    funext p i
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, F, Prod.map_fst, ψ, diracSampleEmbed, φ]
    rw [pushforwardRegressor_dirac T₀.2 (p.1 i), pushforwardMonotoneError_dirac]
    dsimp [gaussianShiftNoise]
    rw [one_mul]
  change (isotonicSampleLaw N 1 T₀.1 hT₀).map (diracSampleEmbed N) =
    Measure.map F ((Measure.pi fun _ : Fin N ↦ diracUniformRegressorLaw).prod
      (stdGaussianProdMeasure N))
  symm
  calc Measure.map F ((Measure.pi fun _ : Fin N ↦ diracUniformRegressorLaw).prod
        (stdGaussianProdMeasure N))
      = Measure.map F (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).map ψ).prod
          ((stdGaussianProdMeasure N).map id)) := by rw [hpi_reg, Measure.map_id]
    _ = Measure.map F (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (stdGaussianProdMeasure N)).map (Prod.map ψ id)) := by
          rw [Measure.map_prod_map _ _ hψ measurable_id]
    _ = ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (stdGaussianProdMeasure N)).map (F ∘ Prod.map ψ id) :=
          Measure.map_map hF (hψ.prodMap measurable_id)
    _ = ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (stdGaussianProdMeasure N)).map (diracSampleEmbed N ∘ φ) := by rw [hcomp]
    _ = (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (stdGaussianProdMeasure N)).map φ).map (diracSampleEmbed N) :=
          (Measure.map_map (measurable_diracSampleEmbed N) hφ).symm
    _ = (isotonicSampleLaw N 1 T₀.1 hT₀).map (diracSampleEmbed N) := by
          rw [isotonicSampleLaw_one_eq_map_prod N hT₀]

/-- The concrete Gaussian-shifted Dirac optimal transport regression model
(`OTRegressionLaw 0 1 N`) with variance $v = 1$ ($\sigma = 1$). -/
@[expose] def gaussianDiracOTLaw (N : ℕ) : OTRegressionLaw 0 1 N where
  hab := zero_le_one
  regressorLaw := diracUniformRegressorLaw
  isProb_regressorLaw := isProbabilityMeasure_diracUniformRegressorLaw
  Ω₀ := Fin N → ℝ
  instMeas_Ω₀ := inferInstance
  noise := gaussianShiftNoise N 1
  domains := fun T₀ ↦
    { hab := zero_le_one
      pairLaw := (isotonicPairLaw 1 T₀.1 (measurable_of_mem_optimalTransportMapSet T₀.2)).map
        (fun q ↦ (diracRegressor q.1, diracResponse q.2))
      isProb_pairLaw := ⟨by
        have hpm : Measurable fun q : DomainInterval 0 1 × ℝ ↦
            (diracRegressor q.1, diracResponse q.2) :=
          (measurable_diracRegressor.comp measurable_fst).prodMk
            (measurable_diracResponse.comp measurable_snd)
        rw [Measure.map_apply hpm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      sampleLaw := (isotonicSampleLaw N 1 T₀.1
        (measurable_of_mem_optimalTransportMapSet T₀.2)).map (diracSampleEmbed N)
      sampleLaw_eq := by
        exact gaussianDiracOTLaw_domains_sampleLaw_eq N
          (measurable_of_mem_optimalTransportMapSet T₀.2) }
  sampleLaw_eq := fun T₀ ↦ by
    dsimp only
    exact gaussianDiracOTLaw_sampleLaw_eq N T₀

/-- The $L^2(\mathrm{Unif}([0, 1]))$ minimax risk of the reduced Gaussian isotonic regression
problem on $([0, 1] \times \mathbb{R})^N$. -/
@[expose] def isotonicMinimaxRiskL2 (N : ℕ) (v : ℝ≥0) : ℝ :=
  let Q := unitIntervalUniform
  let 𝒯 := optimalTransportMapSet 0 1 Q
  sInf {R : ℝ | ∃ (est : (Fin N → DomainInterval 0 1 × ℝ) →
      DomainInterval 0 1 → DomainInterval 0 1),
    (∀ s, est s ∈ 𝒯) ∧
    (∀ x, Measurable fun s ↦ est s x) ∧
    (∀ T₀, Measurable fun s ↦ l2IntervalDist Q (est s) T₀) ∧
    R = sSup {E : ℝ | ∃ (T₀ : 𝒯),
      E = ∫ s, l2IntervalDist Q (est s) T₀.1 ∂(isotonicSampleLaw N v T₀.1
        (measurable_of_mem_optimalTransportMapSet T₀.2))}}

/-- **Minimax risk embedding (lines 225–226)**: the $L^2(\mathrm{Unif}([0, 1]))$ minimax risk of
Gaussian isotonic regression (`v = 1`) lower-bounds `otMinimaxRiskL2 (gaussianDiracOTLaw N)`. -/
theorem isotonicMinimaxRiskL2_le_otMinimaxRiskL2 (N : ℕ) :
    isotonicMinimaxRiskL2 N 1 ≤ otMinimaxRiskL2 (gaussianDiracOTLaw N) := by
  have hQ : avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw = unitIntervalUniform :=
    avgRegressorMeasure_diracUniformRegressorLaw
  have hmem_iff : ∀ f,
      f ∈ optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw) ↔
        f ∈ optimalTransportMapSet 0 1 unitIntervalUniform := fun f ↦ by rw [hQ]
  let Tconst : DomainInterval 0 1 → DomainInterval 0 1 :=
    fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hTconst : Tconst ∈ optimalTransportMapSet 0 1 unitIntervalUniform := by
    refine ⟨fun _ _ _ ↦ le_rfl, Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hfun : extendIntervalMap Tconst = fun _ ↦ (0 : ℝ) := by
      ext u; simp [extendIntervalMap_def, Tconst]
    rw [hfun]
    exact ⟨(differentiableAt_const (0 : ℝ)).differentiableWithinAt, by simp⟩
  refine le_csInf ?_ ?_
  · refine ⟨sSup {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1
          (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
        E = ∫ sample, l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
          Tconst T₀.1 ∂((gaussianDiracOTLaw N).sampleLaw T₀)},
      fun _ ↦ Tconst, fun _ ↦ (hmem_iff Tconst).mpr hTconst,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const, rfl⟩
  · rintro R ⟨est, hest_mem, hest_meas, hest_l2, rfl⟩
    let estIso : (Fin N → DomainInterval 0 1 × ℝ) → DomainInterval 0 1 → DomainInterval 0 1 :=
      fun s ↦ est (diracSampleEmbed N s)
    refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro R' ⟨est', _, _, _, rfl⟩
      have hbdd : BddAbove {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1 unitIntervalUniform,
          E = ∫ s, l2IntervalDist unitIntervalUniform (est' s) T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
            (measurable_of_mem_optimalTransportMapSet T₀.2))} := by
        refine ⟨1, ?_⟩
        rintro _ ⟨T₀, rfl⟩
        calc ∫ s, l2IntervalDist unitIntervalUniform (est' s) T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
              (measurable_of_mem_optimalTransportMapSet T₀.2))
            ≤ ∫ _s, (1 : ℝ) ∂(isotonicSampleLaw N 1 T₀.1
              (measurable_of_mem_optimalTransportMapSet T₀.2)) := by
              refine integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ l2IntervalDist_nonneg _ _ _)
                (integrable_const 1)
                (Filter.Eventually.of_forall fun s ↦ ?_)
              dsimp only
              rw [l2IntervalDist_def]
              have hsq : ∫ x, (((est' s) x : ℝ) - (T₀.1 x : ℝ)) ^ 2 ∂unitIntervalUniform ≤ 1 := by
                calc ∫ x, (((est' s) x : ℝ) - (T₀.1 x : ℝ)) ^ 2 ∂unitIntervalUniform
                    ≤ ∫ _x, (1 : ℝ) ∂unitIntervalUniform := by
                      refine integral_mono_of_nonneg
                        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                        (integrable_const 1)
                        (Filter.Eventually.of_forall fun x ↦ ?_)
                      have h1 : (0 : ℝ) ≤ (est' s x : ℝ) := (est' s x).2.1
                      have h2 : (est' s x : ℝ) ≤ 1 := (est' s x).2.2
                      have h3 : (0 : ℝ) ≤ (T₀.1 x : ℝ) := (T₀.1 x).2.1
                      have h4 : (T₀.1 x : ℝ) ≤ 1 := (T₀.1 x).2.2
                      nlinarith
                  _ = 1 := by simp
              exact Real.sqrt_le_one.mpr hsq
          _ = 1 := by simp
      exact (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _).trans
        (le_csSup hbdd ⟨⟨Tconst, hTconst⟩, rfl⟩)
    · refine ⟨estIso, fun s ↦ (hmem_iff (est (diracSampleEmbed N s))).mp (hest_mem _),
        fun x ↦ (hest_meas x).comp (measurable_diracSampleEmbed N),
        fun T₀ ↦ ?_, ?_⟩
      · have h := hest_l2 T₀
        rw [hQ] at h
        exact h.comp (measurable_diracSampleEmbed N)
      · congr 1
        ext E
        constructor
        · rintro ⟨⟨f, hf⟩, rfl⟩
          have hf' := (hmem_iff f).mp hf
          refine ⟨⟨f, hf'⟩, ?_⟩
          have hm : Measurable fun sample ↦
              l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
                (est sample) f :=
            hest_l2 f
          rw [show (gaussianDiracOTLaw N).sampleLaw ⟨f, hf⟩ =
              (isotonicSampleLaw N 1 f (measurable_of_mem_optimalTransportMapSet hf)).map
                (diracSampleEmbed N) from rfl]
          dsimp only
          rw [integral_map (measurable_diracSampleEmbed N).aemeasurable hm.aestronglyMeasurable]
          dsimp only [estIso]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          rw [hQ]
        · rintro ⟨⟨f, hf⟩, rfl⟩
          have hf' := (hmem_iff f).mpr hf
          refine ⟨⟨f, hf'⟩, ?_⟩
          have hm : Measurable fun sample ↦
              l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
                (est sample) f :=
            hest_l2 f
          rw [show (gaussianDiracOTLaw N).sampleLaw ⟨f, hf'⟩ =
              (isotonicSampleLaw N 1 f (measurable_of_mem_optimalTransportMapSet hf')).map
                (diracSampleEmbed N) from rfl]
          dsimp only
          rw [integral_map (measurable_diracSampleEmbed N).aemeasurable hm.aestronglyMeasurable]
          dsimp only [estIso]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          rw [hQ]

/-! ### 3. Product-Gaussian KL Divergence Identity and Bracketing-to-KL Reduction (Lines 227–236) -/

/-- **Single-pair Gaussian KL divergence identity (line 235)**: for any measurable maps
$T_1, T_2 : [0, 1] \to [0, 1]$ and variance $v > 0$,
$$D(P_{T_1}^{(1)} \Vert P_{T_2}^{(1)}) =
  \frac{1}{2v} \|T_1 - T_2\|_{L^2(\mathrm{Unif}([0, 1]))}^2.$$ -/
theorem klDiv_isotonicPairLaw_same_var {v : ℝ≥0} (hv : v ≠ 0)
    {T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) :
    klDiv (isotonicPairLaw v T₁ hT₁) (isotonicPairLaw v T₂ hT₂) =
      ENNReal.ofReal (l2IntervalDist unitIntervalUniform T₁ T₂ ^ 2 / (2 * (v : ℝ))) := by
  rw [isotonicPairLaw, isotonicPairLaw, TauCeti.klDiv_compProd_right]
  have hker : ∀ x : DomainInterval 0 1,
      klDiv (gaussianCondKernel v T₁ hT₁ x) (gaussianCondKernel v T₂ hT₂ x) =
        ENNReal.ofReal (((T₁ x : ℝ) - (T₂ x : ℝ)) ^ 2 / (2 * (v : ℝ))) := fun x ↦
    klDiv_gaussianReal_same_var _ _ hv
  simp_rw [hker]
  have hint : Integrable (fun x : DomainInterval 0 1 ↦
      ((T₁ x : ℝ) - (T₂ x : ℝ)) ^ 2 / (2 * (v : ℝ))) unitIntervalUniform := by
    refine Integrable.mono' (integrable_const (1 / (2 * (v : ℝ)))) ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (((continuous_subtype_val.measurable.comp hT₁).sub
        (continuous_subtype_val.measurable.comp hT₂)).pow_const 2 |>.div_const
          _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (0 : ℝ) ≤ (T₁ x : ℝ) := (T₁ x).2.1
      have h2 : (T₁ x : ℝ) ≤ 1 := (T₁ x).2.2
      have h3 : (0 : ℝ) ≤ (T₂ x : ℝ) := (T₂ x).2.1
      have h4 : (T₂ x : ℝ) ≤ 1 := (T₂ x).2.2
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  congr 1
  rw [integral_div, l2IntervalDist_def,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- **Product-Gaussian KL divergence identity (lines 234–236)**: for $N$ i.i.d. observations
with noise variance $v > 0$,
$$D(P_{T_1}^{\otimes N} \Vert P_{T_2}^{\otimes N}) =
  \frac{N}{2v} \|T_1 - T_2\|_{L^2(\mathrm{Unif}([0, 1]))}^2.$$ -/
theorem klDiv_isotonicSampleLaw_same_var (N : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    {T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) :
    klDiv (isotonicSampleLaw N v T₁ hT₁) (isotonicSampleLaw N v T₂ hT₂) =
      ENNReal.ofReal ((N : ℝ) * l2IntervalDist unitIntervalUniform T₁ T₂ ^ 2 / (2 * (v : ℝ))) := by
  rw [isotonicSampleLaw, isotonicSampleLaw,
    klDiv_pi_fin_const (isotonicPairLaw v T₁ hT₁) (isotonicPairLaw v T₂ hT₂) N,
    klDiv_isotonicPairLaw_same_var hv hT₁ hT₂]
  have hN : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
  rw [hN, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_div_assoc']

/-- Clamped midpoint map $m_{l,u}(x) = \max(0, \min(1, \frac{l(x) + u(x)}{2}))$ on $[0, 1]$. -/
@[expose] def bracketMidpointInterval (l u : DomainInterval 0 1 → ℝ) (x : DomainInterval 0 1) :
    DomainInterval 0 1 :=
  ⟨max 0 (min 1 ((l x + u x) / 2)), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

/-- For any $T : [0, 1] \to [0, 1]$ inside the bracket $[l, u]$, the pointwise distance to the
clamped midpoint $m_{l,u}$ is at most $\frac{1}{2}(u(x) - l(x))$. -/
theorem abs_sub_bracketMidpointInterval_le {l u : DomainInterval 0 1 → ℝ}
    {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hmem : (fun x ↦ (T x : ℝ)) ∈ ProbabilityTheory.functionBracket l u)
    (x : DomainInterval 0 1) :
    |(T x : ℝ) - (bracketMidpointInterval l u x : ℝ)| ≤ (u x - l x) / 2 := by
  have hl : l x ≤ (T x : ℝ) := (hmem x).1
  have hu : (T x : ℝ) ≤ u x := (hmem x).2
  have hT0 : (0 : ℝ) ≤ (T x : ℝ) := (T x).2.1
  have hT1 : (T x : ℝ) ≤ 1 := (T x).2.2
  simp only [bracketMidpointInterval]
  rcases le_or_gt ((l x + u x) / 2) 0 with hle0 | hgt0
  · have hm : max 0 (min 1 ((l x + u x) / 2)) = 0 :=
      max_eq_left ((min_le_right 1 _).trans hle0)
    rw [hm, sub_zero, abs_of_nonneg hT0]
    linarith
  · rcases le_or_gt 1 ((l x + u x) / 2) with hge1 | hlt1
    · have hm : max 0 (min 1 ((l x + u x) / 2)) = 1 := by
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      rw [hm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hT1)]
      linarith
    · have hm : max 0 (min 1 ((l x + u x) / 2)) = (l x + u x) / 2 := by
        rw [min_eq_right hlt1.le, max_eq_right hgt0.le]
      rw [hm, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- **$L^2$-bracketing cover to square-root KL cover reduction (lines 232–236)**: if a finite
family $\{T_j\}_{j \in \mathrm{Fin}\,M}$ of measurable maps $[0, 1] \to [0, 1]$ is covered by a
finite $L^2(\mathrm{Unif}([0, 1]))$ $\eta$-bracketing cover $\mathcal{B}$ whose brackets are
measurable, then the induced product-Gaussian laws $\{P_{T_j}^{(N)}\}_{j \in \mathrm{Fin}\,M}$
admit a finite square-root KL $\epsilon$-cover of size at most $|\mathcal{B}|$ for
$\epsilon = \sqrt{N / (8v)}\,\eta$. -/
theorem isSqrtKLCover_of_isL2BracketingCover (N : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    {M : ℕ} (T : Fin M → DomainInterval 0 1 → DomainInterval 0 1)
    (hT_meas : ∀ j, Measurable (T j))
    {η : ℝ} (hη : 0 ≤ η) {ℬ : Finset ((DomainInterval 0 1 → ℝ) × (DomainInterval 0 1 → ℝ))}
    (hℬ_meas : ∀ p ∈ ℬ, Measurable p.1 ∧ Measurable p.2)
    (hℬ_cov : ProbabilityTheory.IsL2BracketingCover unitIntervalUniform η
      (Set.range fun j x ↦ (T j x : ℝ)) ℬ) :
    ∃ C : Finset (Measure (Fin N → DomainInterval 0 1 × ℝ)),
      C.card ≤ ℬ.card ∧
      IsSqrtKLCover (fun j ↦ isotonicSampleLaw N v (T j) (hT_meas j))
        (Real.sqrt ((N : ℝ) / (8 * (v : ℝ))) * η) C := by
  classical
  have hmid_meas : ∀ p : (DomainInterval 0 1 → ℝ) × (DomainInterval 0 1 → ℝ),
      Measurable p.1 → Measurable p.2 → Measurable (bracketMidpointInterval p.1 p.2) := by
    intro p hp1 hp2
    have hm : Measurable (fun x : DomainInterval 0 1 ↦ max 0 (min 1 ((p.1 x + p.2 x) / 2))) :=
      measurable_const.max (measurable_const.min ((hp1.add hp2).div_const 2))
    exact hm.subtype_mk
  let f : ((DomainInterval 0 1 → ℝ) × (DomainInterval 0 1 → ℝ)) →
      Measure (Fin N → DomainInterval 0 1 × ℝ) := fun p ↦
    if hp : Measurable p.1 ∧ Measurable p.2 then
      isotonicSampleLaw N v (bracketMidpointInterval p.1 p.2) (hmid_meas p hp.1 hp.2)
    else
      isotonicSampleLaw N v (fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩) measurable_const
  refine ⟨ℬ.image f, Finset.card_image_le, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨p, _, rfl⟩
    dsimp only [f]
    split_ifs <;> infer_instance
  · intro j
    obtain ⟨p, hpℬ, hmem⟩ := hℬ_cov.2 _ (Set.mem_range_self j)
    have hp_meas := hℬ_meas p hpℬ
    refine ⟨f p, Finset.mem_image_of_mem f hpℬ, ?_, ?_⟩
    · simp only [f, hp_meas, and_self, ↓reduceDIte,
        klDiv_isotonicSampleLaw_same_var N hv (hT_meas j) (hmid_meas p hp_meas.1 hp_meas.2)]
      exact ENNReal.ofReal_ne_top
    · simp only [f, hp_meas, and_self, ↓reduceDIte,
        klDiv_isotonicSampleLaw_same_var N hv (hT_meas j) (hmid_meas p hp_meas.1 hp_meas.2)]
      rw [ENNReal.toReal_ofReal (by positivity)]
      have hbr := hℬ_cov.1 p hpℬ
      have hsq_le : l2IntervalDist unitIntervalUniform (T j)
          (bracketMidpointInterval p.1 p.2) ^ 2 ≤ η ^ 2 / 4 := by
        rw [l2IntervalDist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hint1 : Integrable (fun x : DomainInterval 0 1 ↦
            ((T j x : ℝ) - (bracketMidpointInterval p.1 p.2 x : ℝ)) ^ 2) unitIntervalUniform := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
            (Filter.Eventually.of_forall fun x ↦ ?_)
          · exact (((continuous_subtype_val.measurable.comp (hT_meas j)).sub
              (continuous_subtype_val.measurable.comp
                (hmid_meas p hp_meas.1 hp_meas.2))).pow_const 2).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : (0 : ℝ) ≤ (T j x : ℝ) := (T j x).2.1
            have h2 : (T j x : ℝ) ≤ 1 := (T j x).2.2
            have h3 : (0 : ℝ) ≤ (bracketMidpointInterval p.1 p.2 x : ℝ) :=
              (bracketMidpointInterval p.1 p.2 x).2.1
            have h4 : (bracketMidpointInterval p.1 p.2 x : ℝ) ≤ 1 :=
              (bracketMidpointInterval p.1 p.2 x).2.2
            nlinarith
        have hint2 : Integrable (fun x : DomainInterval 0 1 ↦ ((p.2 x - p.1 x) / 2) ^ 2)
            unitIntervalUniform := by
          have hsub : Integrable (fun x ↦ (p.2 x - p.1 x) ^ 2) unitIntervalUniform :=
            (hbr.2.1.sub hbr.1).integrable_sq
          have hrew : (fun x : DomainInterval 0 1 ↦ ((p.2 x - p.1 x) / 2) ^ 2) =
              fun x ↦ ((p.2 x - p.1 x) ^ 2) / 4 := by ext x; ring
          rw [hrew]
          exact hsub.div_const 4
        calc ∫ x, ((T j x : ℝ) - (bracketMidpointInterval p.1 p.2 x : ℝ)) ^ 2 ∂unitIntervalUniform
            ≤ ∫ x, ((p.2 x - p.1 x) / 2) ^ 2 ∂unitIntervalUniform := by
              refine integral_mono hint1 hint2 fun x ↦ ?_
              have habs := abs_sub_bracketMidpointInterval_le hmem x
              have hnn : 0 ≤ (p.2 x - p.1 x) / 2 := by have := hbr.2.2.1 x; linarith
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
          _ = (∫ x, (p.2 x - p.1 x) ^ 2 ∂unitIntervalUniform) / 4 := by
              have hrew : (fun x : DomainInterval 0 1 ↦ ((p.2 x - p.1 x) / 2) ^ 2) =
                  fun x ↦ ((p.2 x - p.1 x) ^ 2) / 4 := by ext x; ring
              rw [hrew, integral_div]
          _ ≤ η ^ 2 / 4 := by
              have hl2 : ProbabilityTheory.l2Norm unitIntervalUniform (fun a ↦ p.2 a - p.1 a) ≤ η :=
                hbr.2.2.2
              rw [← ProbabilityTheory.l2Norm_sq]
              exact div_le_div_of_nonneg_right
                (sq_le_sq.mpr (by rwa [abs_of_nonneg (ProbabilityTheory.l2Norm_nonneg _ _),
                  abs_of_nonneg hη])) (by norm_num)
      have hprod_le : (N : ℝ) * l2IntervalDist unitIntervalUniform (T j)
          (bracketMidpointInterval p.1 p.2) ^ 2 / (2 * (v : ℝ)) ≤
          ((N : ℝ) / (8 * (v : ℝ))) * η ^ 2 := by
        calc (N : ℝ) * l2IntervalDist unitIntervalUniform (T j)
              (bracketMidpointInterval p.1 p.2) ^ 2 / (2 * (v : ℝ))
            ≤ (N : ℝ) * (η ^ 2 / 4) / (2 * (v : ℝ)) := by gcongr
          _ = ((N : ℝ) / (8 * (v : ℝ))) * η ^ 2 := by ring
      calc Real.sqrt ((N : ℝ) * l2IntervalDist unitIntervalUniform (T j)
            (bracketMidpointInterval p.1 p.2) ^ 2 / (2 * (v : ℝ)))
          ≤ Real.sqrt (((N : ℝ) / (8 * (v : ℝ))) * η ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt ((N : ℝ) / (8 * (v : ℝ))) * Real.sqrt (η ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((N : ℝ) / (8 * (v : ℝ))) * η := by
            rw [Real.sqrt_sq hη]

end GaussianSubmodel

end Papers.arxiv_2206_01447
