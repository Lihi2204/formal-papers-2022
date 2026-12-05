module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Zhigljavsky, Jack Noonan, "Covering
   of high-dimensional sets", arXiv:2211.02312, https://arxiv.org/abs/2211.02312. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02312.OptimalCovering
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.SublevelLimit
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop

/-!
# Quantization Error and Weak Covering

This module formalizes the "Quantization and approximate covering" section of Anatoly Zhigljavsky
and Jack Noonan's article *Covering of high-dimensional sets* (`arXiv:2211.02312`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2211_02312.uniformDomainMeasure`,
  `Papers.arxiv_2211_02312.isProbabilityMeasure_uniformDomainMeasure`,
  `Papers.arxiv_2211_02312.coveringCdf`,
  `Papers.arxiv_2211_02312.coveringCdf_eq_volume_real_div`,
  `Papers.arxiv_2211_02312.isCdf_coveringCdf`:
  the uniform probability measure $P_{\mathrm{un}}$ on a domain $X$ and the covering cumulative
  distribution function $F(r, X_n) = \mathrm{vol}(B(X_n, r)) / \mathrm{vol}(X)$.
* `Papers.arxiv_2211_02312.volume_designBallsUnionOn_sdiff_le`,
  `Papers.arxiv_2211_02312.coveringCdf_zero`,
  `Papers.arxiv_2211_02312.lipschitzWith_coveringCdf`,
  `Papers.arxiv_2211_02312.continuous_coveringCdf`,
  `Papers.arxiv_2211_02312.absolutelyContinuousOnInterval_coveringCdf`,
  `Papers.arxiv_2211_02312.absolutelyContinuous_stieltjesMeasure_coveringCdf`,
  `Papers.arxiv_2211_02312.absolutelyContinuous_map_designPointDist`,
  `Papers.arxiv_2211_02312.strictMonoOn_coveringCdf`:
  Lipschitz regularity, continuity, absolute continuity, and strict monotonicity of
  `coveringCdf` on $[0, \mathrm{CR}(X_n)]$ for compact convex domains in finite-dimensional
  real normed spaces with Haar–Lebesgue volume.
* `Papers.arxiv_2211_02312.quantizationError`,
  `Papers.arxiv_2211_02312.map_designPointDist_eq_stieltjesMeasure`,
  `Papers.arxiv_2211_02312.quantizationError_eq_integral_stieltjes`,
  `Papers.arxiv_2211_02312.quantizationError_eq_integral_one_sub_coveringCdf`,
  `Papers.arxiv_2211_02312.essSup_designPointDist_eq_coveringRadius`,
  `Papers.arxiv_2211_02312.quantizationError_rpow_eq_toReal_eLpNorm`,
  `Papers.arxiv_2211_02312.tendsto_quantizationError_rpow_atTop`:
  the quantization error $\theta_p(X_n)$ of order $p > 0$, its Stieltjes and layer-cake
  representations, identification of the essential supremum with $\mathrm{CR}(X_n)$, and the
  $L^p \to L^\infty$ limit $\theta_p(X_n)^{1/p} \to \mathrm{CR}(X_n)$ as $p \to \infty$.
* `Papers.arxiv_2211_02312.weakCoveringRadius`,
  `Papers.arxiv_2211_02312.coveringCdf_weakCoveringRadius`,
  `Papers.arxiv_2211_02312.weakCoveringRadius_eq_of_coveringCdf_eq`,
  `Papers.arxiv_2211_02312.tendsto_weakCoveringRadius_nhdsGT_zero`,
  `Papers.arxiv_2211_02312.exists_weakCoveringRadius_unitInterval`:
  the weak $(1 - \gamma)$-covering radius $r_{1 - \gamma}$, quantile characterization and
  uniqueness, convergence $r_{1 - \gamma} \to \mathrm{CR}(X_n)$ as $\gamma \to 0^+$, and an
  explicit benchmark calculation on $[0, 1]$ with two uniform midpoint centers.

## Source correspondence

`covering_encyclop.tex`, compiled lines 224–277 ("Quantization and
approximate covering"):
* Lines 231–237: `coveringCdf_eq_volume_real_div` via `designBallsUnionOn`.
* Lines 240–246: `uniformDomainMeasure`, `coveringCdf`, `coveringCdf_zero`,
  `coveringCdf_coveringRadius`, `lipschitzWith_coveringCdf`, `continuous_coveringCdf`,
  `absolutelyContinuousOnInterval_coveringCdf`,
  `absolutelyContinuous_stieltjesMeasure_coveringCdf`, `absolutelyContinuous_map_designPointDist`,
  `strictMonoOn_coveringCdf`.
* Lines 250–262: `quantizationError`,
  `map_designPointDist_eq_stieltjesMeasure`, `quantizationError_eq_integral_stieltjes`,
  `quantizationError_eq_integral_one_sub_coveringCdf`, `essSup_designPointDist_eq_coveringRadius`,
  `quantizationError_rpow_eq_toReal_eLpNorm`, `tendsto_quantizationError_rpow_atTop`.
* Lines 270–277 (weak $(1 - \gamma)$-covering): `weakCoveringRadius`,
  `coveringCdf_weakCoveringRadius`, `weakCoveringRadius_eq_of_coveringCdf_eq`,
  `tendsto_weakCoveringRadius_nhdsGT_zero`, `exists_weakCoveringRadius_unitInterval`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_02312

/-! ### Uniform domain probability measure and covering CDF -/

section UniformDomainAndCoveringCdf

/-- The uniform probability measure $P_{\mathrm{un}}(A) = \mathrm{vol}(A \cap X) / \mathrm{vol}(X)$
normalized on a domain $X$. -/
noncomputable def uniformDomainMeasure {E : Type*} [MeasureSpace E] (X : Set E) : Measure E :=
  (volume X)⁻¹ • volume.restrict X

/-- Definitional unfolding of `uniformDomainMeasure`. -/
theorem uniformDomainMeasure_def {E : Type*} [MeasureSpace E] (X : Set E) :
    uniformDomainMeasure X = (volume X)⁻¹ • volume.restrict X := by
  rfl

/-- On a measurable domain $X$, `uniformDomainMeasure X` evaluates on any set $A$ as
`(volume X)⁻¹ * volume (A ∩ X)`. -/
theorem uniformDomainMeasure_apply {E : Type*} [MeasureSpace E] {X : Set E}
    (hX : MeasurableSet X) (A : Set E) :
    uniformDomainMeasure X A = (volume X)⁻¹ * volume (A ∩ X) := by
  rw [uniformDomainMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply' hX]

/-- On a measurable domain $X$, the real mass `(uniformDomainMeasure X).real A` equals
`volume.real (A ∩ X) / volume.real X`. -/
theorem uniformDomainMeasure_real_apply {E : Type*} [MeasureSpace E] {X : Set E}
    (hX : MeasurableSet X) (A : Set E) :
    (uniformDomainMeasure X).real A = volume.real (A ∩ X) / volume.real X := by
  rw [Measure.real, uniformDomainMeasure_apply hX A, ENNReal.toReal_mul, ENNReal.toReal_inv,
    mul_comm, ← div_eq_mul_inv]
  rfl

/-- When $X$ has nonzero finite volume, `uniformDomainMeasure X` is a probability measure. -/
theorem isProbabilityMeasure_uniformDomainMeasure {E : Type*} [MeasureSpace E] {X : Set E}
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) :
    IsProbabilityMeasure (uniformDomainMeasure X) := by
  refine ⟨?_⟩
  rw [uniformDomainMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hX0 hX_top]

/-- On a compact domain of positive volume in a space whose volume is finite on compacts,
`uniformDomainMeasure X` is a probability measure. -/
theorem isProbabilityMeasure_uniformDomainMeasure_of_isCompact {E : Type*} [TopologicalSpace E]
    [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)] {X : Set E}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) :
    IsProbabilityMeasure (uniformDomainMeasure X) :=
  isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_comp.measure_lt_top.ne

/-- On a measurable domain $X$, almost every point under `uniformDomainMeasure X` belongs to $X$.
-/
theorem ae_mem_uniformDomainMeasure {E : Type*} [MeasureSpace E] {X : Set E}
    (hX : MeasurableSet X) :
    ∀ᵐ x ∂uniformDomainMeasure X, x ∈ X := by
  rw [ae_iff, uniformDomainMeasure_apply hX,
    show {a : E | a ∉ X} ∩ X = ∅ by ext a; simp, measure_empty, mul_zero]

/-- The covering cumulative distribution function
$F(r, X_n) = P_{\mathrm{un}}(\{x : \rho(x, X_n) \le r\})$ associated to a finite design
$X_n$ on $X$. -/
noncomputable def coveringCdf {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (r : ℝ) : ℝ :=
  ProbabilityTheory.sublevelCdf (uniformDomainMeasure X) (fun x ↦ designPointDist x X_n) r

/-- Function-level unfolding of `coveringCdf`. -/
theorem coveringCdf_def {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) :
    coveringCdf X X_n =
      ProbabilityTheory.sublevelCdf (uniformDomainMeasure X) (fun x ↦ designPointDist x X_n) := by
  rfl

/-- Pointwise evaluation of `coveringCdf`. -/
@[simp, grind =]
theorem coveringCdf_apply {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (r : ℝ) :
    coveringCdf X X_n r =
      ProbabilityTheory.sublevelCdf (uniformDomainMeasure X) (fun x ↦ designPointDist x X_n) r := by
  rfl

/-- On a measurable domain $X$ with nonempty design $X_n$, `coveringCdf X X_n r` equals the
covered volume proportion `volume.real (designBallsUnionOn X X_n r) / volume.real X`. -/
theorem coveringCdf_eq_volume_real_div {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    {X : Set E} (hX : MeasurableSet X) {X_n : Finset E} (hXn : X_n.Nonempty) (r : ℝ) :
    coveringCdf X X_n r = volume.real (designBallsUnionOn X X_n r) / volume.real X := by
  rw [coveringCdf_apply, sublevelCdf_apply, uniformDomainMeasure_real_apply hX]
  congr 2
  rw [designBallsUnionOn_eq_sep_le hXn r]
  ext x
  simp [and_comm]

/-- When $E$ has open measurable sets and $X$ has nonzero finite volume, `coveringCdf X X_n`
satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_coveringCdf {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {X : Set E} (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤)
    (X_n : Finset E) :
    ProbabilityTheory.IsCdf (coveringCdf X X_n) := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  rw [coveringCdf_def]
  exact isCdf_sublevelCdf (continuous_designPointDist X_n).measurable.aemeasurable

/-- `coveringCdf X X_n` is everywhere nonnegative. -/
theorem coveringCdf_nonneg {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (r : ℝ) :
    0 ≤ coveringCdf X X_n r :=
  sublevelCdf_nonneg (uniformDomainMeasure X) _ r

/-- On a domain of positive finite volume, `coveringCdf X X_n r` is at most `1`. -/
theorem coveringCdf_le_one {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] {X : Set E}
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) (X_n : Finset E) (r : ℝ) :
    coveringCdf X X_n r ≤ 1 := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  exact sublevelCdf_le_one (uniformDomainMeasure X) _ r

/-- On a domain of finite measure under `uniformDomainMeasure X`, `coveringCdf X X_n` is
monotone nondecreasing. -/
theorem monotone_coveringCdf {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] {X : Set E}
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) (X_n : Finset E) :
    Monotone (coveringCdf X X_n) := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  exact monotone_sublevelCdf _

/-- For negative radii $r < 0$, `coveringCdf X X_n r = 0`. -/
theorem coveringCdf_of_neg {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) {r : ℝ} (hr : r < 0) :
    coveringCdf X X_n r = 0 := by
  have hempty : {x : E | designPointDist x X_n ≤ r} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hr.trans_le (designPointDist_nonneg x X_n)
  rw [coveringCdf_apply, sublevelCdf_apply, hempty, measureReal_empty]

/-- On a bounded domain of nonzero finite volume, `coveringCdf X X_n r = 1` whenever
`coveringRadius X X_n ≤ r`. -/
theorem coveringCdf_ge_coveringRadius {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    {X : Set E} (hX_bd : Bornology.IsBounded X) (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤)
    (X_n : Finset E) {r : ℝ} (hr : coveringRadius X X_n ≤ r) :
    coveringCdf X X_n r = 1 := by
  have hsub : X ⊆ {x : E | designPointDist x X_n ≤ r} := fun x hx ↦
    (designPointDist_le_coveringRadius hX_bd X_n hx).trans hr
  rw [coveringCdf_apply, sublevelCdf_apply, Measure.real, uniformDomainMeasure_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply_superset hsub,
    ENNReal.inv_mul_cancel hX0 hX_top, ENNReal.toReal_one]

/-- On a bounded domain of nonzero finite volume, `coveringCdf X X_n` reaches `1` at
`coveringRadius X X_n`. -/
theorem coveringCdf_coveringRadius {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    {X : Set E} (hX_bd : Bornology.IsBounded X) (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤)
    (X_n : Finset E) :
    coveringCdf X X_n (coveringRadius X X_n) = 1 :=
  coveringCdf_ge_coveringRadius hX_bd hX0 hX_top X_n le_rfl

end UniformDomainAndCoveringCdf

/-! ### Regularity, absolute continuity, and strict monotonicity of `coveringCdf` -/

section RegularityAndStrictMono

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Annular shell bound: for $0 \le r_1 \le r_2$, the volume increment of $B(X_n, r)$ is bounded
above by `X_n.card * volume.real (ball 0 1) * (r₂ ^ finrank ℝ E - r₁ ^ finrank ℝ E)`. -/
theorem volume_designBallsUnionOn_sdiff_le (X : Set E) (X_n : Finset E) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume.real (designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁) ≤
      (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        (r₂ ^ Module.finrank ℝ E - r₁ ^ Module.finrank ℝ E) := by
  have hsub : designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁ ⊆
      ⋃ y ∈ X_n, (Metric.closedBall y r₂ \ Metric.closedBall y r₁) := by
    intro z ⟨hz2, hz1⟩
    rw [mem_designBallsUnionOn] at hz2 hz1
    obtain ⟨hzX, y, hy, hzy⟩ := hz2
    refine Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_closedBall.mpr hzy, fun h1 ↦ ?_⟩
    exact hz1 ⟨hzX, y, hy, Metric.mem_closedBall.mp h1⟩
  have hfin_ball : ∀ y ∈ X_n, volume (Metric.closedBall y r₂ \ Metric.closedBall y r₁) ≠ ⊤ :=
    fun y _ ↦ (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_closedBall.measure_lt_top
      |>.ne
  have hfin_union : volume (⋃ y ∈ X_n, (Metric.closedBall y r₂ \ Metric.closedBall y r₁)) ≠ ⊤ :=
    ((measure_biUnion_finset_le X_n _).trans_lt
      (ENNReal.sum_lt_top.mpr fun y hy ↦ (hfin_ball y hy).lt_top)).ne
  have hshell : ∀ y ∈ X_n,
      volume.real (Metric.closedBall y r₂ \ Metric.closedBall y r₁) =
        volume.real (Metric.ball (0 : E) 1) *
          (r₂ ^ Module.finrank ℝ E - r₁ ^ Module.finrank ℝ E) := by
    intro y _
    rw [measureReal_sdiff (Metric.closedBall_subset_closedBall hr) measurableSet_closedBall
        Metric.isBounded_closedBall.measure_lt_top.ne,
      Measure.addHaar_real_closedBall volume y (hr₁.trans hr),
      Measure.addHaar_real_closedBall volume y hr₁]
    ring
  calc
    volume.real (designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁)
        ≤ volume.real (⋃ y ∈ X_n, (Metric.closedBall y r₂ \ Metric.closedBall y r₁)) :=
          measureReal_mono hsub hfin_union
    _ ≤ ∑ y ∈ X_n, volume.real (Metric.closedBall y r₂ \ Metric.closedBall y r₁) :=
          measureReal_biUnion_finset_le X_n _
    _ = ∑ _y ∈ X_n,
          volume.real (Metric.ball (0 : E) 1) *
            (r₂ ^ Module.finrank ℝ E - r₁ ^ Module.finrank ℝ E) :=
          Finset.sum_congr rfl hshell
    _ = (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          (r₂ ^ Module.finrank ℝ E - r₁ ^ Module.finrank ℝ E) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- In dimension at least $1$, for a compact domain $X$ and nonempty design $X_n$,
`coveringCdf X X_n 0 = 0`. -/
theorem coveringCdf_zero [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    {X_n : Finset E} (hXn : X_n.Nonempty) :
    coveringCdf X X_n 0 = 0 := by
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  rw [coveringCdf_eq_volume_real_div hX_meas hXn]
  have hsub : designBallsUnionOn X X_n 0 ⊆ (X_n : Set E) := by
    intro z hz
    obtain ⟨_, y, hy, hzy⟩ := mem_designBallsUnionOn.mp hz
    have h0 : dist z y = 0 := le_antisymm hzy dist_nonneg
    rwa [dist_eq_zero.mp h0]
  have hnull : volume (X_n : Set E) = 0 := X_n.finite_toSet.measure_zero volume
  have hvol0 : volume.real (designBallsUnionOn X X_n 0) = 0 := by
    rw [Measure.real, measure_mono_null hsub hnull, ENNReal.toReal_zero]
  rw [hvol0, zero_div]

/-- In dimension at least $1$, for a compact domain $X$ and nonempty design $X_n$,
`coveringCdf X X_n r = 0` for all $r \le 0$. -/
theorem coveringCdf_of_nonpos [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    {X_n : Finset E} (hXn : X_n.Nonempty) {r : ℝ} (hr : r ≤ 0) :
    coveringCdf X X_n r = 0 := by
  rcases hr.lt_or_eq with hlt | rfl
  · exact coveringCdf_of_neg X X_n hlt
  · exact coveringCdf_zero hX_comp hXn

private lemma pow_sub_pow_le_of_Icc {d : ℕ} (_hd : 0 < d) {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) :
    b ^ d - a ^ d ≤ (d : ℝ) * M ^ (d - 1) * (b - a) := by
  have h := abs_pow_sub_pow_le (a := b) (b := a) (n := d)
  have hb0 : 0 ≤ b := ha.trans hab
  have hmax : max |b| |a| ≤ M :=
    max_le (by rw [abs_of_nonneg hb0]; exact hbM) (by rw [abs_of_nonneg ha]; exact hab.trans hbM)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab d)),
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  calc
    b ^ d - a ^ d ≤ (b - a) * (d : ℝ) * max |b| |a| ^ (d - 1) := h
    _ ≤ (b - a) * (d : ℝ) * M ^ (d - 1) := by gcongr
    _ = (d : ℝ) * M ^ (d - 1) * (b - a) := by ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
private lemma measurableSet_designBallsUnionOn {X : Set E} (hX_meas : MeasurableSet X)
    (X_n : Finset E) (r : ℝ) :
    MeasurableSet (designBallsUnionOn X X_n r) := by
  rw [designBallsUnionOn_def, designBallsUnion_def]
  exact (Finset.measurableSet_biUnion X_n fun _ _ ↦ measurableSet_closedBall).inter hX_meas

/-- Explicit Lipschitz increment bound for `coveringCdf X X_n` on `ℝ` when `Nontrivial E`,
`IsCompact X`, `0 < volume X`, and `X_n.Nonempty`. -/
theorem coveringCdf_sub_le [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    coveringCdf X X_n r₂ - coveringCdf X X_n r₁ ≤
      ((Module.finrank ℝ E : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        (coveringRadius X X_n) ^ (Module.finrank ℝ E - 1) / volume.real X) * (r₂ - r₁) := by
  set CR := coveringRadius X X_n
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have hCR_nn : 0 ≤ CR := coveringRadius_nonneg X X_n
  have hclamp : ∀ r : ℝ, coveringCdf X X_n r = coveringCdf X X_n (max 0 (min r CR)) := by
    intro r
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [min_eq_left (hr0.trans hCR_nn), max_eq_left hr0,
        coveringCdf_of_nonpos hX_comp hXn hr0, coveringCdf_zero hX_comp hXn]
    · rcases le_or_gt r CR with hrCR | hrCR
      · rw [min_eq_left hrCR, max_eq_right hr0.le]
      · rw [min_eq_right hrCR.le, max_eq_right hCR_nn,
          coveringCdf_ge_coveringRadius hX_comp.isBounded hX_pos.ne' hX_top X_n hrCR.le,
          coveringCdf_coveringRadius hX_comp.isBounded hX_pos.ne' hX_top X_n]
  let a := max 0 (min r₁ CR)
  let b := max 0 (min r₂ CR)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hbCR : b ≤ CR := max_le hCR_nn (min_le_right r₂ CR)
  have hab : a ≤ b := max_le_max_left 0 (min_le_min_right CR hr)
  have hba_diff : b - a ≤ r₂ - r₁ := by
    dsimp [a, b]
    rw [min_def, min_def, max_def, max_def]
    split_ifs <;> linarith
  have hvolX_pos : 0 < volume.real X := ENNReal.toReal_pos hX_pos.ne' hX_top
  have hsdiff_eq :
      coveringCdf X X_n b - coveringCdf X X_n a =
        volume.real (designBallsUnionOn X X_n b \ designBallsUnionOn X X_n a) / volume.real X := by
    rw [coveringCdf_eq_volume_real_div hX_meas hXn b,
      coveringCdf_eq_volume_real_div hX_meas hXn a, ← sub_div,
      measureReal_sdiff (designBallsUnionOn_mono X X_n hab)
        (measurableSet_designBallsUnionOn hX_meas X_n a)
        ((measure_mono fun _ hx ↦ (mem_designBallsUnionOn.mp hx).1).trans_lt
          hX_comp.measure_lt_top).ne]
  have hpow : b ^ d - a ^ d ≤ (d : ℝ) * CR ^ (d - 1) * (b - a) :=
    pow_sub_pow_le_of_Icc hd_pos ha0 hab hbCR
  have hinc := volume_designBallsUnionOn_sdiff_le X X_n ha0 hab
  have hprod_nn : 0 ≤ (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hC_nn : 0 ≤ (d : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
      CR ^ (d - 1) / volume.real X :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      measureReal_nonneg) (pow_nonneg hCR_nn _)) hvolX_pos.le
  rw [hclamp r₂, hclamp r₁, hsdiff_eq]
  calc
    volume.real (designBallsUnionOn X X_n b \ designBallsUnionOn X X_n a) / volume.real X
        ≤ ((X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) * (b ^ d - a ^ d)) /
            volume.real X :=
          div_le_div_of_nonneg_right hinc hvolX_pos.le
    _ ≤ ((X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          ((d : ℝ) * CR ^ (d - 1) * (b - a))) / volume.real X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hprod_nn) hvolX_pos.le
    _ = ((d : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          CR ^ (d - 1) / volume.real X) * (b - a) := by ring
    _ ≤ ((d : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          CR ^ (d - 1) / volume.real X) * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_left hba_diff hC_nn

/-- Global Lipschitz continuity of `coveringCdf X X_n` on `ℝ` when `Nontrivial E`, `IsCompact X`,
`0 < volume X`, and `X_n.Nonempty`. -/
theorem lipschitzWith_coveringCdf [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    LipschitzWith
      (((Module.finrank ℝ E : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        (coveringRadius X X_n) ^ (Module.finrank ℝ E - 1) / volume.real X).toNNReal)
      (coveringCdf X X_n) := by
  set L : ℝ :=
    (Module.finrank ℝ E : ℝ) * (X_n.card : ℝ) * volume.real (Metric.ball (0 : E) 1) *
      (coveringRadius X X_n) ^ (Module.finrank ℝ E - 1) / volume.real X
  have hL_nn : 0 ≤ L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      measureReal_nonneg) (pow_nonneg (coveringRadius_nonneg X X_n) _)) measureReal_nonneg
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, Real.dist_eq]
  have hmono := monotone_coveringCdf hX_pos.ne' hX_comp.measure_lt_top.ne X_n
  rcases le_total r₁ r₂ with hr | hr
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hr)), neg_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hr)]
    exact coveringCdf_sub_le hX_comp hX_pos hXn hr
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hr)), abs_of_nonneg (sub_nonneg.mpr hr)]
    exact coveringCdf_sub_le hX_comp hX_pos hXn hr

/-- Continuity of `coveringCdf X X_n` on `ℝ` when `Nontrivial E`, `IsCompact X`, `0 < volume X`,
and `X_n.Nonempty`. -/
@[continuity, fun_prop]
theorem continuous_coveringCdf [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    Continuous (coveringCdf X X_n) :=
  (lipschitzWith_coveringCdf hX_comp hX_pos hXn).continuous

/-- `coveringCdf X X_n` is `AbsolutelyContinuousOnInterval` on `[0, coveringRadius X X_n]`
when `Nontrivial E`, `IsCompact X`, `0 < volume X`, and `X_n.Nonempty`. -/
theorem absolutelyContinuousOnInterval_coveringCdf [Nontrivial E] {X : Set E}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    AbsolutelyContinuousOnInterval (coveringCdf X X_n) 0 (coveringRadius X X_n) :=
  (lipschitzWith_coveringCdf hX_comp hX_pos hXn).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Classical $\varepsilon$-$\delta$ interval-sum absolute continuity of `coveringCdf X X_n` on
`[0, coveringRadius X X_n]`. -/
theorem coveringCdf_sum_dist_lt_of_totalLength_lt [Nontrivial E] {X : Set E}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (n : ℕ) (I : ℕ → ℝ × ℝ),
        (∀ i ∈ Finset.range n,
          (I i).1 ∈ Set.Icc 0 (coveringRadius X X_n) ∧
          (I i).2 ∈ Set.Icc 0 (coveringRadius X X_n)) →
        Set.PairwiseDisjoint (Finset.range n) (fun i ↦ Set.uIoc (I i).1 (I i).2) →
        ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 < δ →
        ∑ i ∈ Finset.range n, dist (coveringCdf X X_n (I i).1) (coveringCdf X X_n (I i).2) < ε := by
  have hac := (absolutelyContinuousOnInterval_iff (coveringCdf X X_n) 0 (coveringRadius X X_n)).mp
    (absolutelyContinuousOnInterval_coveringCdf hX_comp hX_pos hXn)
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hac ε hε
  refine ⟨δ, hδ, fun n I hmem hdisj hlen ↦ h (n, I) ?_ hlen⟩
  refine ⟨fun i hi ↦ ?_, hdisj⟩
  simpa [Set.uIcc_of_le (coveringRadius_nonneg X X_n)] using hmem i hi

/-- The Lebesgue–Stieltjes probability measure induced by `coveringCdf X X_n` is absolutely
continuous with respect to Lebesgue measure `volume` on `ℝ`. -/
theorem absolutelyContinuous_stieltjesMeasure_coveringCdf [Nontrivial E] {X : Set E}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    (isCdf_coveringCdf hX_pos.ne' hX_comp.measure_lt_top.ne X_n).toStieltjesFunction.measure ≪
      (volume : Measure ℝ) := by
  set F : ℝ → ℝ := coveringCdf X X_n
  have hF_cdf := isCdf_coveringCdf hX_pos.ne' hX_comp.measure_lt_top.ne X_n
  have hF_lip := lipschitzWith_coveringCdf hX_comp hX_pos hXn
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (deriv F x)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (measurable_deriv F)
  have hF_deriv_nn : ∀ x : ℝ, 0 ≤ deriv F x := fun x ↦ hF_cdf.monotone.deriv_nonneg
  have h_eq : hF_cdf.toStieltjesFunction.measure = (volume : Measure ℝ).withDensity g := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hac : AbsolutelyContinuousOnInterval F a b :=
      hF_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hint : IntegrableOn (deriv F) (Set.Ioc a b) volume :=
      (hac.intervalIntegrable_deriv).1
    have hftc : ∫ x in Set.Ioc a b, deriv F x = F b - F a := by
      rw [← intervalIntegral.integral_of_le hab.le]
      exact hac.integral_deriv_eq_sub
    have h_ofReal :
        ENNReal.ofReal (F b - F a) = ∫⁻ x in Set.Ioc a b, g x ∂(volume : Measure ℝ) := by
      rw [← hftc, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hF_deriv_nn)]
    rw [StieltjesFunction.measure_Ioc, hF_cdf.coe_toStieltjesFunction, h_ofReal,
      withDensity_apply g measurableSet_Ioc]
  rw [h_eq]
  exact withDensity_absolutelyContinuous (volume : Measure ℝ) g

/-- For a convex set $X$ with positive Haar–Lebesgue volume, the interior of $X$ is nonempty. -/
theorem nonempty_interior_of_convex_volume_pos {X : Set E} (hX_conv : Convex ℝ X)
    (hX_pos : 0 < volume X) :
    (interior X).Nonempty := by
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top hX_conv]
  by_contra hne
  have hnull : volume (affineSpan ℝ X : Set E) = 0 :=
    Measure.addHaar_affineSubspace volume (affineSpan ℝ X) hne
  have hzero : volume X = 0 := measure_mono_null (subset_affineSpan ℝ X) hnull
  exact hX_pos.ne' hzero

/-- On a compact convex domain $X$ of positive volume, `coveringCdf X X_n r < 1` for every
radius $r < \mathrm{CR}(X_n)$. -/
theorem coveringCdf_lt_one_of_lt_coveringRadius {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) (X_n : Finset E) {r : ℝ}
    (hr : r < coveringRadius X X_n) :
    coveringCdf X X_n r < 1 := by
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_top
  have hX_ne : X.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hX_pos
    exact lt_irrefl 0 hX_pos
  have hint_ne : (interior X).Nonempty := nonempty_interior_of_convex_volume_pos hX_conv hX_pos
  have hclos : closure (interior X) = X := by
    rw [hX_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne,
      hX_comp.isClosed.closure_eq]
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_designPointDist_eq_coveringRadius hX_comp hX_ne X_n
  have hx₁_clos : x₁ ∈ closure (interior X) := hclos.symm ▸ hx₁
  have hU_open : IsOpen {y : E | r < designPointDist y X_n} :=
    isOpen_lt continuous_const (continuous_designPointDist X_n)
  have hx₁_mem : x₁ ∈ {y : E | r < designPointDist y X_n} := by
    rw [Set.mem_ofPred_eq, hx₁_eq]
    exact hr
  obtain ⟨y₁, hy₁_gt, hy₁_int⟩ := (mem_closure_iff_nhds.mp hx₁_clos) _ (hU_open.mem_nhds hx₁_mem)
  let V : Set E := interior X ∩ {y : E | r < designPointDist y X_n}
  have hV_open : IsOpen V := isOpen_interior.inter hU_open
  have hV_ne : V.Nonempty := ⟨y₁, hy₁_int, hy₁_gt⟩
  have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_ne
  have hV_subX : V ⊆ X := Set.inter_subset_left.trans interior_subset
  have hV_sub_gt : V ⊆ {y : E | r < designPointDist y X_n} := Set.inter_subset_right
  have hV_pos_un : 0 < (uniformDomainMeasure X) V := by
    rw [uniformDomainMeasure_apply hX_meas V, Set.inter_eq_left.mpr hV_subX]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hX_top) hV_pos.ne'
  have hgt_pos : 0 < (uniformDomainMeasure X) {y : E | r < designPointDist y X_n} :=
    hV_pos_un.trans_le (measure_mono hV_sub_gt)
  have hcompl : {y : E | r < designPointDist y X_n} = {y : E | designPointDist y X_n ≤ r}ᶜ := by
    ext y
    simp
  have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
    (continuous_designPointDist X_n).measurable
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_le hD_meas measurable_const)] at hgt_pos
  have hlt1 : (uniformDomainMeasure X) {y : E | designPointDist y X_n ≤ r} < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hle1 : (uniformDomainMeasure X) {y : E | designPointDist y X_n ≤ r} ≤ 1 := prob_le_one
    have heq1 : (uniformDomainMeasure X) {y : E | designPointDist y X_n ≤ r} = 1 :=
      le_antisymm hle1 hge
    rw [heq1, tsub_self] at hgt_pos
    exact lt_irrefl 0 hgt_pos
  have hreal_lt : (uniformDomainMeasure X).real {y : E | designPointDist y X_n ≤ r} < 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
  simpa [coveringCdf_apply, sublevelCdf_apply] using hreal_lt

/-- On a compact convex domain $X$ of positive volume meeting $X_n$, `0 < coveringCdf X X_n r`
for every $r > 0$. -/
theorem coveringCdf_pos_of_pos_of_inter_nonempty {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) {X_n : Finset E}
    (hinter : (X ∩ (X_n : Set E)).Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < coveringCdf X X_n r := by
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_top
  have hint_ne : (interior X).Nonempty := nonempty_interior_of_convex_volume_pos hX_conv hX_pos
  have hclos : closure (interior X) = X := by
    rw [hX_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne,
      hX_comp.isClosed.closure_eq]
  obtain ⟨x₀, hx₀X, hx₀Xn⟩ := hinter
  have hx₀_clos : x₀ ∈ closure (interior X) := hclos.symm ▸ hx₀X
  have hU_open : IsOpen {y : E | designPointDist y X_n < r} :=
    isOpen_lt (continuous_designPointDist X_n) continuous_const
  have hx₀_mem : x₀ ∈ {y : E | designPointDist y X_n < r} := by
    rw [Set.mem_ofPred_eq, designPointDist_zero_of_mem (Finset.mem_coe.mp hx₀Xn)]
    exact hr
  obtain ⟨y₀, hy₀_lt, hy₀_int⟩ := (mem_closure_iff_nhds.mp hx₀_clos) _ (hU_open.mem_nhds hx₀_mem)
  let V : Set E := interior X ∩ {y : E | designPointDist y X_n < r}
  have hV_open : IsOpen V := isOpen_interior.inter hU_open
  have hV_ne : V.Nonempty := ⟨y₀, hy₀_int, hy₀_lt⟩
  have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_ne
  have hV_subX : V ⊆ X := Set.inter_subset_left.trans interior_subset
  have hV_sub_le : V ⊆ {y : E | designPointDist y X_n ≤ r} :=
    Set.inter_subset_right.trans fun _ hy ↦ le_of_lt (Set.mem_ofPred_eq.mp hy)
  have hV_pos_un : 0 < (uniformDomainMeasure X) V := by
    rw [uniformDomainMeasure_apply hX_meas V, Set.inter_eq_left.mpr hV_subX]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hX_top) hV_pos.ne'
  have hle_pos : 0 < (uniformDomainMeasure X) {y : E | designPointDist y X_n ≤ r} :=
    hV_pos_un.trans_le (measure_mono hV_sub_le)
  rw [coveringCdf_apply, sublevelCdf_apply, Measure.real]
  exact ENNReal.toReal_pos hle_pos.ne' (measure_ne_top (uniformDomainMeasure X) _)

/-- On a compact convex domain $X$ of positive volume in dimension at least $1$ meeting $X_n$,
`coveringCdf X X_n` is strictly increasing on $[0, \mathrm{CR}(X_n)]$. -/
theorem strictMonoOn_coveringCdf [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) {X_n : Finset E}
    (hinter : (X ∩ (X_n : Set E)).Nonempty) :
    StrictMonoOn (coveringCdf X X_n) (Set.Icc 0 (coveringRadius X X_n)) := by
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have hX_ne : X.Nonempty := ⟨hinter.some, hinter.some_mem.1⟩
  have hXn : X_n.Nonempty := ⟨hinter.some, Finset.mem_coe.mp hinter.some_mem.2⟩
  have hint_ne : (interior X).Nonempty := nonempty_interior_of_convex_volume_pos hX_conv hX_pos
  have hclos : closure (interior X) = X := by
    rw [hX_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne,
      hX_comp.isClosed.closure_eq]
  have hint_conv : Convex ℝ (interior X) := hX_conv.interior
  intro r₁ hr₁ r₂ hr₂ hr12
  rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
  · rw [coveringCdf_zero hX_comp hXn]
    exact coveringCdf_pos_of_pos_of_inter_nonempty hX_comp hX_conv hX_pos hinter hr12
  · obtain ⟨x₀, hx₀X, hx₀Xn⟩ := hinter
    obtain ⟨x₁, hx₁X, hx₁_eq⟩ := exists_mem_designPointDist_eq_coveringRadius hX_comp hX_ne X_n
    have hx₀_clos : x₀ ∈ closure (interior X) := hclos.symm ▸ hx₀X
    have hx₁_clos : x₁ ∈ closure (interior X) := hclos.symm ▸ hx₁X
    have hU0_open : IsOpen {y : E | designPointDist y X_n < r₁} :=
      isOpen_lt (continuous_designPointDist X_n) continuous_const
    have hU1_open : IsOpen {y : E | r₁ < designPointDist y X_n} :=
      isOpen_lt continuous_const (continuous_designPointDist X_n)
    have hx₀_mem : x₀ ∈ {y : E | designPointDist y X_n < r₁} := by
      rw [Set.mem_ofPred_eq, designPointDist_zero_of_mem (Finset.mem_coe.mp hx₀Xn)]
      exact hr₁_pos
    have hx₁_mem : x₁ ∈ {y : E | r₁ < designPointDist y X_n} := by
      rw [Set.mem_ofPred_eq, hx₁_eq]
      exact hr12.trans_le hr₂.2
    obtain ⟨y₀, hy₀_lt, hy₀_int⟩ := (mem_closure_iff_nhds.mp hx₀_clos) _ (hU0_open.mem_nhds hx₀_mem)
    obtain ⟨y₁, hy₁_gt, hy₁_int⟩ := (mem_closure_iff_nhds.mp hx₁_clos) _ (hU1_open.mem_nhds hx₁_mem)
    have hy₀_mem : y₀ ∈ interior X := hy₀_int
    have hy₁_mem : y₁ ∈ interior X := hy₁_int
    have hex_mid : ∃ z ∈ interior X, r₁ < designPointDist z X_n ∧ designPointDist z X_n < r₂ := by
      rcases lt_or_ge (designPointDist y₁ X_n) r₂ with hy₁_lt | hy₁_ge
      · exact ⟨y₁, hy₁_mem, hy₁_gt, hy₁_lt⟩
      · let γ : ℝ → E := fun t ↦ (1 - t) • y₀ + t • y₁
        have hγ_cont : Continuous (fun t : ℝ ↦ designPointDist (γ t) X_n) :=
          (continuous_designPointDist X_n).comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        have hmid_mem :
            (r₁ + r₂) / 2 ∈ Set.Icc (designPointDist (γ 0) X_n) (designPointDist (γ 1) X_n) := by
          have h0 : designPointDist (γ 0) X_n < r₁ := by
            dsimp [γ]
            simpa using hy₀_lt
          have h1 : r₂ ≤ designPointDist (γ 1) X_n := by
            dsimp [γ]
            simpa using hy₁_ge
          exact ⟨by linarith, by linarith⟩
        obtain ⟨t, ht_Icc, ht_eq⟩ :=
          intermediate_value_Icc zero_le_one hγ_cont.continuousOn hmid_mem
        dsimp only at ht_eq
        refine ⟨γ t, hint_conv hy₀_mem hy₁_mem (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (by ring),
          ?_, ?_⟩ <;> rw [ht_eq] <;> linarith
    obtain ⟨z, hz_int, hz_gt, hz_lt⟩ := hex_mid
    let V : Set E :=
      interior X ∩ {y : E | r₁ < designPointDist y X_n ∧ designPointDist y X_n < r₂}
    have hV_open : IsOpen V :=
      isOpen_interior.inter
        ((isOpen_lt continuous_const (continuous_designPointDist X_n)).inter
          (isOpen_lt (continuous_designPointDist X_n) continuous_const))
    have hV_pos : 0 < volume.real V := by
      have hpos := hV_open.measure_pos volume ⟨z, hz_int, hz_gt, hz_lt⟩
      have hV_fin : volume V ≠ ⊤ :=
        (measure_mono (Set.inter_subset_left.trans interior_subset)).trans_lt
          hX_comp.measure_lt_top |>.ne
      exact ENNReal.toReal_pos hpos.ne' hV_fin
    have hV_sub : V ⊆ designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁ := by
      intro y ⟨hy_int, hy_gt, hy_lt⟩
      refine ⟨mem_designBallsUnionOn.mpr ⟨interior_subset hy_int, ?_⟩, fun h1 ↦ ?_⟩
      · exact (designPointDist_le_iff hXn).mp hy_lt.le
      · have hle : designPointDist y X_n ≤ r₁ :=
          (designPointDist_le_iff hXn).mpr (mem_designBallsUnionOn.mp h1).2
        exact not_le_of_gt hy_gt hle
    have hsdiff_fin :
        volume (designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁) ≠ ⊤ :=
      (measure_mono (Set.sdiff_subset.trans fun _ hx ↦ (mem_designBallsUnionOn.mp hx).1)).trans_lt
        hX_comp.measure_lt_top |>.ne
    have hvolX_pos : 0 < volume.real X := ENNReal.toReal_pos hX_pos.ne' hX_top
    have hdiff_pos :
        0 < volume.real (designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁) :=
      hV_pos.trans_le (measureReal_mono hV_sub hsdiff_fin)
    have hinc :
        coveringCdf X X_n r₂ - coveringCdf X X_n r₁ =
          volume.real (designBallsUnionOn X X_n r₂ \ designBallsUnionOn X X_n r₁) /
            volume.real X := by
      rw [coveringCdf_eq_volume_real_div hX_meas hXn r₂,
        coveringCdf_eq_volume_real_div hX_meas hXn r₁, ← sub_div,
        measureReal_sdiff (designBallsUnionOn_mono X X_n hr12.le)
          (measurableSet_designBallsUnionOn hX_meas X_n r₁)
          ((measure_mono fun _ hx ↦ (mem_designBallsUnionOn.mp hx).1).trans_lt
            hX_comp.measure_lt_top).ne]
    linarith [div_pos hdiff_pos hvolX_pos]

/-- Variant of `strictMonoOn_coveringCdf` when the nonempty design $X_n$ is contained in $X$. -/
theorem strictMonoOn_coveringCdf_of_subset [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty)
    (hsub : (X_n : Set E) ⊆ X) :
    StrictMonoOn (coveringCdf X X_n) (Set.Icc 0 (coveringRadius X X_n)) := by
  obtain ⟨x₀, hx₀⟩ := hXn
  exact strictMonoOn_coveringCdf hX_comp hX_conv hX_pos ⟨x₀, hsub hx₀, hx₀⟩

end RegularityAndStrictMono

/-! ### Quantization error, Stieltjes and layer-cake integrals, and `L^p → L^∞` limit -/

section QuantizationErrorAndLimit

/-- The quantization error $\theta_p(X_n) = \mathbb{E}_U[\rho(U, X_n)^p]$ of order $p$ under
the uniform distribution `uniformDomainMeasure X`. -/
noncomputable def quantizationError {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (p : ℝ) : ℝ :=
  ∫ x, designPointDist x X_n ^ p ∂uniformDomainMeasure X

/-- Definitional unfolding of `quantizationError`. -/
theorem quantizationError_def {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (p : ℝ) :
    quantizationError X X_n p = ∫ x, designPointDist x X_n ^ p ∂uniformDomainMeasure X := by
  rfl

/-- Identification of the pushforward law of `designPointDist · X_n` under
`uniformDomainMeasure X` with the Lebesgue–Stieltjes measure of `coveringCdf X X_n`. -/
theorem map_designPointDist_eq_stieltjesMeasure {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {X : Set E} (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤)
    (X_n : Finset E) :
    (uniformDomainMeasure X).map (fun x ↦ designPointDist x X_n) =
      (isCdf_coveringCdf hX0 hX_top X_n).toStieltjesFunction.measure := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
    (continuous_designPointDist X_n).measurable
  have hF_cdf := isCdf_coveringCdf hX0 hX_top X_n
  have : IsProbabilityMeasure hF_cdf.toStieltjesFunction.measure :=
    hF_cdf.isProbabilityMeasure_measure
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun r ↦ ?_)
  rw [← sublevelCdf_eq_cdf_map hD_meas.aemeasurable r, ← coveringCdf_apply, hF_cdf.cdf_measure]

/-- Under `IsAddHaarMeasure`, `IsCompact X`, `0 < volume X`, `[Nontrivial E]`, and `X_n.Nonempty`,
the pushforward law of `designPointDist · X_n` is absolutely continuous with respect to Lebesgue
measure on `ℝ`. -/
theorem absolutelyContinuous_map_designPointDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) :
    (uniformDomainMeasure X).map (fun x ↦ designPointDist x X_n) ≪ (volume : Measure ℝ) := by
  rw [map_designPointDist_eq_stieltjesMeasure hX_pos.ne' hX_comp.measure_lt_top.ne X_n]
  exact absolutelyContinuous_stieltjesMeasure_coveringCdf hX_comp hX_pos hXn

/-- Lebesgue–Stieltjes integral representation of `quantizationError` over
`(0, coveringRadius X X_n]` for $p > 0$. -/
theorem quantizationError_eq_integral_stieltjes {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {X : Set E} (hX_bd : Bornology.IsBounded X) (hX0 : volume X ≠ 0)
    (hX_top : volume X ≠ ⊤) (X_n : Finset E) {p : ℝ} (hp : 0 < p) :
    quantizationError X X_n p =
      ∫ r in Set.Ioc 0 (coveringRadius X X_n), r ^ p ∂
        (isCdf_coveringCdf hX0 hX_top X_n).toStieltjesFunction.measure := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
    (continuous_designPointDist X_n).measurable
  have hpow_meas : Measurable (fun r : ℝ ↦ r ^ p) := measurable_id.pow_const p
  let ν : Measure ℝ := (isCdf_coveringCdf hX0 hX_top X_n).toStieltjesFunction.measure
  have : IsProbabilityMeasure ν :=
    (isCdf_coveringCdf hX0 hX_top X_n).isProbabilityMeasure_measure
  have hint_map : quantizationError X X_n p = ∫ r, r ^ p ∂ν := by
    dsimp only [ν]
    rw [quantizationError_def, ← map_designPointDist_eq_stieltjesMeasure hX0 hX_top X_n,
      integral_map hD_meas.aemeasurable hpow_meas.stronglyMeasurable.aestronglyMeasurable]
  rw [hint_map]
  set CR := coveringRadius X X_n
  have hCR_nn : 0 ≤ CR := coveringRadius_nonneg X X_n
  have hnull_Iio : ν (Set.Iio 0) = 0 := by
    have hF_cdf := isCdf_coveringCdf hX0 hX_top X_n
    rw [StieltjesFunction.measure_Iio _ (by simpa using hF_cdf.tendsto_atBot)]
    have hll : Function.leftLim hF_cdf.toStieltjesFunction 0 = 0 := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hF_cdf.coe_toStieltjesFunction]
      exact (coveringCdf_of_neg X X_n hr).symm
    rw [hll, sub_zero, ENNReal.ofReal_zero]
  have hnull_Ioi : ν (Set.Ioi CR) = 0 := by
    have hF_cdf := isCdf_coveringCdf hX0 hX_top X_n
    rw [StieltjesFunction.measure_Ioi _ (by simpa using hF_cdf.tendsto_atTop),
      hF_cdf.coe_toStieltjesFunction, coveringCdf_coveringRadius hX_bd hX0 hX_top X_n, sub_self,
      ENNReal.ofReal_zero]
  have hcompl : (Set.Icc 0 CR)ᶜ = Set.Iio 0 ∪ Set.Ioi CR := by
    ext r
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and,
      not_le]
    constructor
    · intro h
      by_cases h0 : 0 ≤ r
      · exact Or.inr (h h0)
      · exact Or.inl (lt_of_not_ge h0)
    · rintro (h | h) h0
      · exact absurd h0 (not_le_of_gt h)
      · exact h
  have hnull_compl : ν (Set.Icc 0 CR)ᶜ = 0 := by
    rw [hcompl, measure_union_null hnull_Iio hnull_Ioi]
  have hint_Icc : ∫ r, r ^ p ∂ν = ∫ r in Set.Icc 0 CR, r ^ p ∂ν := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (Set.subset_univ _) ?_
    filter_upwards [ae_iff.mpr hnull_compl] with r hr hmem
    exact False.elim (hmem.2 hr)
  rw [hint_Icc]
  have hIcc_eq : Set.Icc 0 CR = {0} ∪ Set.Ioc 0 CR := by
    ext r
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨hr0, hrCR⟩
      rcases hr0.eq_or_lt with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, hrCR⟩
    · rintro (rfl | ⟨hpos, hrCR⟩)
      · exact ⟨le_rfl, hCR_nn⟩
      · exact ⟨hpos.le, hrCR⟩
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc 0 CR) := by
    rw [Set.disjoint_left]
    rintro r rfl hr
    exact lt_irrefl 0 hr.1
  have hbdd : ∀ r ∈ Set.Icc 0 CR, ‖r ^ p‖ ≤ CR ^ p := by
    intro r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1 p)]
    exact Real.rpow_le_rpow hr.1 hr.2 hp.le
  have hint_on_Icc : IntegrableOn (fun r : ℝ ↦ r ^ p) (Set.Icc 0 CR) ν :=
    IntegrableOn.of_bound (measure_lt_top ν _) hpow_meas.stronglyMeasurable.aestronglyMeasurable
      (CR ^ p) (ae_restrict_of_forall_mem measurableSet_Icc hbdd)
  have hint_zero : IntegrableOn (fun r : ℝ ↦ r ^ p) ({0} : Set ℝ) ν :=
    hint_on_Icc.mono_set (by intro r hr; rw [hr]; exact ⟨le_rfl, hCR_nn⟩)
  have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r ^ p) (Set.Ioc 0 CR) ν :=
    hint_on_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hIcc_eq, setIntegral_union hdisj measurableSet_Ioc hint_zero hint_Ioc]
  have hzero_int : ∫ r in ({0} : Set ℝ), r ^ p ∂ν = 0 := by
    have hcongr : ∫ r in ({0} : Set ℝ), r ^ p ∂ν = ∫ _r in ({0} : Set ℝ), (0 : ℝ) ∂ν :=
      setIntegral_congr_fun (measurableSet_singleton 0) fun r hr ↦ by
        rw [hr, Real.zero_rpow hp.ne']
    rw [hcongr, integral_zero]
  rw [hzero_int, zero_add]

/-- Layer-cake representation of `quantizationError`: for $p > 0$ on a bounded domain $X$ of
nonzero finite volume, $\theta_p(X_n) = \int_0^{\mathrm{CR}(X_n)} p r^{p - 1} (1 - F(r, X_n))\,dr$.
-/
theorem quantizationError_eq_integral_one_sub_coveringCdf {E : Type*} [PseudoMetricSpace E]
    [MeasureSpace E] [OpensMeasurableSpace E] {X : Set E} (hX_bd : Bornology.IsBounded X)
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) (X_n : Finset E) {p : ℝ} (hp : 0 < p) :
    quantizationError X X_n p =
      ∫ r in Set.Ioc 0 (coveringRadius X X_n),
        p * r ^ (p - 1) * (1 - coveringCdf X X_n r) := by
  let μ := uniformDomainMeasure X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
    (continuous_designPointDist X_n).measurable
  set CR := coveringRadius X X_n
  have hCR_nn : 0 ≤ CR := coveringRadius_nonneg X X_n
  have hae_le_CR : ∀ᵐ x ∂μ, designPointDist x X_n ≤ CR := by
    have hfull : μ {x : E | designPointDist x X_n ≤ CR} = 1 := by
      have h := coveringCdf_coveringRadius hX_bd hX0 hX_top X_n
      rw [coveringCdf_apply, sublevelCdf_apply, Measure.real] at h
      have hne_top : μ {x : E | designPointDist x X_n ≤ CR} ≠ ⊤ := measure_ne_top μ _
      rwa [← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff' hne_top ENNReal.one_ne_top] at h
    have hc : μ {x : E | designPointDist x X_n ≤ CR}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_le hD_meas measurable_const)).mpr hfull
    rw [ae_iff]
    simpa [Set.compl_ofPred] using hc
  have hint_lhs : Integrable (fun x : E ↦ designPointDist x X_n ^ p) μ := by
    refine Integrable.of_mem_Icc 0 (CR ^ p) (hD_meas.pow_const p).aemeasurable ?_
    filter_upwards [hae_le_CR] with x hx
    exact ⟨Real.rpow_nonneg (designPointDist_nonneg x X_n) p,
      Real.rpow_le_rpow (designPointDist_nonneg x X_n) hx hp.le⟩
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun x ↦ designPointDist_nonneg x X_n) hD_meas.aemeasurable hp
  have htail : ∀ r : ℝ, μ {x : E | r < designPointDist x X_n} =
      ENNReal.ofReal (1 - coveringCdf X X_n r) := by
    intro r
    have hcompl : {x : E | r < designPointDist x X_n} = {x : E | designPointDist x X_n ≤ r}ᶜ := by
      ext x; simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_le hD_meas measurable_const),
      coveringCdf_apply, sublevelCdf_apply, Measure.real,
      ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have h_Ioi_eq :
      ∫⁻ r in Set.Ioi 0, μ {x : E | r < designPointDist x X_n} * ENNReal.ofReal (r ^ (p - 1)) =
        ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r ^ (p - 1) * (1 - coveringCdf X X_n r)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [htail r, ← ENNReal.ofReal_mul (sub_nonneg.mpr (coveringCdf_le_one hX0 hX_top X_n r)),
      mul_comm]
  have h_Ioi_split :
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r ^ (p - 1) * (1 - coveringCdf X X_n r)) =
        ∫⁻ r in Set.Ioc 0 CR, ENNReal.ofReal (r ^ (p - 1) * (1 - coveringCdf X X_n r)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hCR_nn,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have hzero_tail :
        ∫⁻ r in Set.Ioi CR, ENNReal.ofReal (r ^ (p - 1) * (1 - coveringCdf X X_n r)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans (lintegral_zero)
      rw [coveringCdf_ge_coveringRadius hX_bd hX0 hX_top X_n hr.le, sub_self, mul_zero,
        ENNReal.ofReal_zero]
    rw [hzero_tail, add_zero]
  have h_lintegral :
      ∫⁻ x, ENNReal.ofReal (designPointDist x X_n ^ p) ∂μ =
        ∫⁻ r in Set.Ioc 0 CR,
          ENNReal.ofReal (p * r ^ (p - 1) * (1 - coveringCdf X X_n r)) := by
    rw [hlayer, h_Ioi_eq, h_Ioi_split, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [← ENNReal.ofReal_mul hp.le]
    congr 1
    ring
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1)) (Set.Ioc 0 CR) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
  have hrhs_int : IntegrableOn (fun r : ℝ ↦ p * r ^ (p - 1) * (1 - coveringCdf X X_n r))
      (Set.Ioc 0 CR) volume := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ p * (1 - coveringCdf X X_n r))
        (volume.restrict (Set.Ioc 0 CR)) :=
      ((measurable_const.sub (monotone_coveringCdf hX0 hX_top X_n).measurable).const_mul p)
        |>.aestronglyMeasurable
    have hbound : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 CR)),
        ‖p * (1 - coveringCdf X X_n r)‖ ≤ p := by
      filter_upwards with r
      have h0 : 0 ≤ 1 - coveringCdf X X_n r := sub_nonneg.mpr (coveringCdf_le_one hX0 hX_top X_n r)
      have h1 : 1 - coveringCdf X X_n r ≤ 1 := sub_le_self 1 (coveringCdf_nonneg X X_n r)
      rw [Real.norm_of_nonneg (mul_nonneg hp.le h0)]
      exact mul_le_of_le_one_right hp.le h1
    have hmul : IntegrableOn (fun r : ℝ ↦ p * (1 - coveringCdf X X_n r) * r ^ (p - 1))
        (Set.Ioc 0 CR) volume := hrpow_int.bdd_mul hmeas hbound
    exact hmul.congr_fun (fun r _ ↦ by dsimp only; ring) measurableSet_Ioc
  have hlhs_eq :
      quantizationError X X_n p = (∫⁻ x, ENNReal.ofReal (designPointDist x X_n ^ p) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (designPointDist_nonneg x X_n) p)
      hint_lhs.aestronglyMeasurable
  have hrhs_eq :
      ∫ r in Set.Ioc 0 CR, p * r ^ (p - 1) * (1 - coveringCdf X X_n r) =
        (∫⁻ r in Set.Ioc 0 CR,
          ENNReal.ofReal (p * r ^ (p - 1) * (1 - coveringCdf X X_n r))).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ hrhs_int.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hr.1.le _))
      (sub_nonneg.mpr (coveringCdf_le_one hX0 hX_top X_n r))
  rw [hlhs_eq, h_lintegral, ← hrhs_eq]

/-- For every $p > 0$, the $p$-th root of `quantizationError X X_n p` equals the real $L^p$ norm of
`designPointDist · X_n` with respect to `uniformDomainMeasure X`. -/
theorem quantizationError_rpow_eq_toReal_eLpNorm {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] (X : Set E) (X_n : Finset E) {p : ℝ} (hp : 0 < p) :
    (quantizationError X X_n p) ^ (1 / p) =
      (eLpNorm (fun x ↦ designPointDist x X_n) (ENNReal.ofReal p)
        (uniformDomainMeasure X)).toReal := by
  let μ := uniformDomainMeasure X
  have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
    (continuous_designPointDist X_n).measurable
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hD_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  have h_enorm :
      (fun x : E ↦ ‖designPointDist x X_n‖ₑ ^ p) =
        fun x : E ↦ ENNReal.ofReal (designPointDist x X_n ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (designPointDist_nonneg x X_n),
      ← ENNReal.ofReal_rpow_of_nonneg (designPointDist_nonneg x X_n) hp.le]
  rw [h_enorm, quantizationError_def]
  congr 1
  by_cases hint : Integrable (fun x : E ↦ designPointDist x X_n ^ p) μ
  · exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (designPointDist_nonneg x X_n) p)
      hint.aestronglyMeasurable
  · rw [integral_undef hint]
    have htop : ∫⁻ x, ENNReal.ofReal (designPointDist x X_n ^ p) ∂μ = ⊤ := by
      by_contra hlt
      have hfin : HasFiniteIntegral (fun x : E ↦ designPointDist x X_n ^ p) μ := by
        rw [hasFiniteIntegral_iff_norm]
        refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hlt)
        refine lintegral_mono fun x ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (designPointDist_nonneg x X_n) p)]
      exact hint ⟨(hD_meas.pow_const p).aestronglyMeasurable, hfin⟩
    rw [htop, ENNReal.toReal_top]

section HaarEssSupAndLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- On a compact convex domain $X$ of positive Haar–Lebesgue volume, the essential supremum of
`‖designPointDist x X_n‖ₑ` under `uniformDomainMeasure X` equals
`ENNReal.ofReal (coveringRadius X X_n)`. -/
theorem essSup_designPointDist_eq_coveringRadius {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) (X_n : Finset E) :
    essSup (fun x ↦ ‖designPointDist x X_n‖ₑ) (uniformDomainMeasure X) =
      ENNReal.ofReal (coveringRadius X X_n) := by
  let μ := uniformDomainMeasure X
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  set CR := coveringRadius X X_n
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le (ENNReal.ofReal CR) ?_
    filter_upwards [ae_mem_uniformDomainMeasure hX_meas] with x hx
    rw [Real.eNorm_of_nonneg (designPointDist_nonneg x X_n)]
    exact ENNReal.ofReal_le_ofReal (designPointDist_le_coveringRadius hX_comp.isBounded X_n hx)
  · rcases eq_or_lt_of_le (coveringRadius_nonneg X X_n) with h0 | hpos
    · rw [show CR = 0 from h0.symm, ENNReal.ofReal_zero]
      exact bot_le
    · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
      have ht_top : t < ⊤ := ht.trans_le le_top
      have h_lt_CR : t.toReal < CR := by
        rw [← ENNReal.ofReal_toReal ht_top.ne] at ht
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp ht
      have hcdf_lt : coveringCdf X X_n t.toReal < 1 :=
        coveringCdf_lt_one_of_lt_coveringRadius hX_comp hX_conv hX_pos X_n h_lt_CR
      have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_top
      have hD_meas : Measurable (fun x : E ↦ designPointDist x X_n) :=
        (continuous_designPointDist X_n).measurable
      have hpos_meas : 0 < μ {x : E | t < ‖designPointDist x X_n‖ₑ} := by
        have hsub : {x : E | t.toReal < designPointDist x X_n} ⊆
            {x : E | t < ‖designPointDist x X_n‖ₑ} := by
          intro x hx
          rw [Set.mem_ofPred_eq, Real.eNorm_of_nonneg (designPointDist_nonneg x X_n),
            ← ENNReal.ofReal_toReal ht_top.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hx)).mpr hx
        have hmeas_gt : 0 < μ.real {x : E | t.toReal < designPointDist x X_n} := by
          have hcompl : {x : E | t.toReal < designPointDist x X_n} =
              {x : E | designPointDist x X_n ≤ t.toReal}ᶜ := by
            ext x; simp
          rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hD_meas measurable_const)]
          have hcdf_eq : μ.real {x : E | designPointDist x X_n ≤ t.toReal} =
              coveringCdf X X_n t.toReal := by
            rw [← sublevelCdf_apply, ← coveringCdf_apply]
          linarith
        have hmeas_pos : 0 < μ {x : E | t.toReal < designPointDist x X_n} := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          rw [Measure.real, h0, ENNReal.toReal_zero] at hmeas_gt
          exact lt_irrefl 0 hmeas_gt
        exact hmeas_pos.trans_le (measure_mono hsub)
      by_contra hlt_ess
      rw [not_le] at hlt_ess
      have hae : ∀ᵐ x ∂μ, ‖designPointDist x X_n‖ₑ ≤ t :=
        (ae_le_essSup (μ := μ)).mono fun x hx ↦ hx.trans hlt_ess.le
      rw [ae_iff] at hae
      simp only [not_le] at hae
      exact hpos_meas.ne' hae

/-- On a compact convex domain $X$ of positive Haar–Lebesgue volume, the $L^\infty$ seminorm of
`designPointDist · X_n` under `uniformDomainMeasure X` equals
`ENNReal.ofReal (coveringRadius X X_n)`. -/
theorem eLpNorm_top_designPointDist_eq_coveringRadius {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) (X_n : Finset E) :
    eLpNorm (fun x ↦ designPointDist x X_n) ⊤ (uniformDomainMeasure X) =
      ENNReal.ofReal (coveringRadius X X_n) := by
  rw [eLpNorm_exponent_top (continuous_designPointDist X_n).aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm, essSup_designPointDist_eq_coveringRadius hX_comp hX_conv hX_pos]

/-- Convergence of the $p$-th root of the quantization error to the covering radius:
$\theta_p(X_n)^{1/p} \to \mathrm{CR}(X_n)$ as $p \to \infty$. -/
theorem tendsto_quantizationError_rpow_atTop {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) (X_n : Finset E) :
    Tendsto (fun p : ℝ ↦ (quantizationError X X_n p) ^ (1 / p)) atTop
      (nhds (coveringRadius X X_n)) := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure_of_isCompact hX_comp hX_pos
  have hlim_nn : Tendsto
      (fun q : ℝ≥0 ↦ eLpNorm (fun x ↦ designPointDist x X_n) q (uniformDomainMeasure X))
      atTop (nhds (eLpNorm (fun x ↦ designPointDist x X_n) ⊤ (uniformDomainMeasure X))) :=
    TauCeti.tendsto_eLpNorm_atTop
  have hlim_real : Tendsto
      (fun p : ℝ ↦
        (eLpNorm (fun x ↦ designPointDist x X_n) p.toNNReal (uniformDomainMeasure X)).toReal)
      atTop (nhds (coveringRadius X X_n)) := by
    have hcont : ContinuousAt ENNReal.toReal
        (eLpNorm (fun x ↦ designPointDist x X_n) ⊤ (uniformDomainMeasure X)) := by
      rw [eLpNorm_top_designPointDist_eq_coveringRadius hX_comp hX_conv hX_pos X_n]
      exact ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top
    have h_eq : (eLpNorm (fun x ↦ designPointDist x X_n) ⊤ (uniformDomainMeasure X)).toReal =
        coveringRadius X X_n := by
      rw [eLpNorm_top_designPointDist_eq_coveringRadius hX_comp hX_conv hX_pos X_n,
        ENNReal.toReal_ofReal (coveringRadius_nonneg X X_n)]
    rw [← h_eq]
    exact (hcont.tendsto.comp hlim_nn).comp tendsto_real_toNNReal_atTop
  refine hlim_real.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [quantizationError_rpow_eq_toReal_eLpNorm X X_n hp, ENNReal.ofReal_eq_coe_nnreal hp.le,
    Real.toNNReal_of_nonneg hp.le]

end HaarEssSupAndLimit

end QuantizationErrorAndLimit

/-! ### Weak covering radius, convergence as `γ → 0⁺`, and 1D benchmark -/

section WeakCoveringAndUnitInterval

/-- The weak $(1 - \gamma)$-covering radius $r_{1 - \gamma} = F^{-1}(1 - \gamma)$ of a finite
design $X_n$ on $X$. -/
noncomputable def weakCoveringRadius {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (γ : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf (coveringCdf X X_n) (1 - γ)

/-- Function-level unfolding of `weakCoveringRadius`. -/
theorem weakCoveringRadius_def {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) :
    weakCoveringRadius X X_n =
      fun γ ↦ ProbabilityTheory.genInvCdf (coveringCdf X X_n) (1 - γ) := by
  rfl

/-- Pointwise evaluation of `weakCoveringRadius`. -/
@[simp, grind =]
theorem weakCoveringRadius_apply {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (X : Set E) (X_n : Finset E) (γ : ℝ) :
    weakCoveringRadius X X_n γ = ProbabilityTheory.genInvCdf (coveringCdf X X_n) (1 - γ) := by
  rfl

/-- For any $\gamma \in (0, 1)$, the weak covering radius lies in $[0, \mathrm{CR}(X_n)]$. -/
theorem weakCoveringRadius_mem_Icc {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {X : Set E} (hX_bd : Bornology.IsBounded X) (hX0 : volume X ≠ 0)
    (hX_top : volume X ≠ ⊤) (X_n : Finset E) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    weakCoveringRadius X X_n γ ∈ Set.Icc 0 (coveringRadius X X_n) := by
  have hF_cdf := isCdf_coveringCdf hX0 hX_top X_n
  have h0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1 : 1 - γ < 1 := sub_lt_self 1 hγ0
  refine ⟨?_, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hr_lt : r < weakCoveringRadius X X_n γ := by
      rw [weakCoveringRadius_apply, hF_cdf.lt_genInvCdf_iff h0 h1, coveringCdf_of_neg X X_n hr]
      exact h0
    exact hr_lt.le
  · rw [weakCoveringRadius_apply, hF_cdf.genInvCdf_le_iff h0 h1,
      coveringCdf_coveringRadius hX_bd hX0 hX_top X_n]
    exact h1.le

/-- For any $\gamma \in (0, 1)$, `weakCoveringRadius X X_n γ ≤ coveringRadius X X_n`. -/
theorem weakCoveringRadius_le_coveringRadius {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {X : Set E} (hX_bd : Bornology.IsBounded X) (hX0 : volume X ≠ 0)
    (hX_top : volume X ≠ ⊤) (X_n : Finset E) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    weakCoveringRadius X X_n γ ≤ coveringRadius X X_n :=
  (weakCoveringRadius_mem_Icc hX_bd hX0 hX_top X_n hγ0 hγ1).2

section HaarWeakCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Attainment of the $(1 - \gamma)$-covering proportion:
`coveringCdf X X_n (weakCoveringRadius X X_n γ) = 1 - γ` for all $\gamma \in (0, 1)$. -/
theorem coveringCdf_weakCoveringRadius [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    coveringCdf X X_n (weakCoveringRadius X X_n γ) = 1 - γ := by
  have hF_cdf := isCdf_coveringCdf hX_pos.ne' hX_comp.measure_lt_top.ne X_n
  exact hF_cdf.apply_genInvCdf (continuous_coveringCdf hX_comp hX_pos hXn)
    (sub_pos.mpr hγ1) (sub_lt_self 1 hγ0)

/-- For $\gamma \in (0, 1)$ in dimension at least $1$, the weak covering radius is strictly
positive. -/
theorem weakCoveringRadius_pos [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < weakCoveringRadius X X_n γ := by
  have hF_cdf := isCdf_coveringCdf hX_pos.ne' hX_comp.measure_lt_top.ne X_n
  rw [weakCoveringRadius_apply, hF_cdf.lt_genInvCdf_iff (sub_pos.mpr hγ1) (sub_lt_self 1 hγ0),
    coveringCdf_zero hX_comp hXn]
  exact sub_pos.mpr hγ1

/-- On a compact convex domain $X$ of positive volume, `weakCoveringRadius X X_n γ` is strictly
less than `coveringRadius X X_n` for every $\gamma \in (0, 1)$. -/
theorem weakCoveringRadius_lt_coveringRadius [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_pos : 0 < volume X) {X_n : Finset E} (hXn : X_n.Nonempty) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    weakCoveringRadius X X_n γ < coveringRadius X X_n := by
  have hle := weakCoveringRadius_le_coveringRadius hX_comp.isBounded hX_pos.ne'
    hX_comp.measure_lt_top.ne X_n hγ0 hγ1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := coveringCdf_weakCoveringRadius hX_comp hX_pos hXn hγ0 hγ1
  rw [heq, coveringCdf_coveringRadius hX_comp.isBounded hX_pos.ne' hX_comp.measure_lt_top.ne X_n]
    at h1
  linarith

/-- Uniqueness of the $(1 - \gamma)$-covering radius on $[0, \mathrm{CR}(X_n)]$: any
$r \in [0, \mathrm{CR}(X_n)]$ satisfying `coveringCdf X X_n r = 1 - γ` equals
`weakCoveringRadius X X_n γ`. -/
theorem weakCoveringRadius_eq_of_coveringCdf_eq [Nontrivial E] {X : Set E}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) {X_n : Finset E}
    (hinter : (X ∩ (X_n : Set E)).Nonempty) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (coveringRadius X X_n)) (hcov : coveringCdf X X_n r = 1 - γ) :
    weakCoveringRadius X X_n γ = r := by
  have hXn : X_n.Nonempty := ⟨hinter.some, Finset.mem_coe.mp hinter.some_mem.2⟩
  have hw_mem := weakCoveringRadius_mem_Icc hX_comp.isBounded hX_pos.ne'
    hX_comp.measure_lt_top.ne X_n hγ0 hγ1
  have hstrict := strictMonoOn_coveringCdf hX_comp hX_conv hX_pos hinter
  exact hstrict.injOn hw_mem hr
    ((coveringCdf_weakCoveringRadius hX_comp hX_pos hXn hγ0 hγ1).trans hcov.symm)

/-- Under strict monotonicity on $[0, \mathrm{CR}(X_n)]$, `weakCoveringRadius` coincides with the
upper generalized inverse `ProbabilityTheory.upperInvCdf (coveringCdf X X_n) (1 - γ)`. -/
theorem weakCoveringRadius_eq_upperInvCdf [Nontrivial E] {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) {X_n : Finset E}
    (hinter : (X ∩ (X_n : Set E)).Nonempty) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    weakCoveringRadius X X_n γ =
      ProbabilityTheory.upperInvCdf (coveringCdf X X_n) (1 - γ) := by
  have hXn : X_n.Nonempty := ⟨hinter.some, Finset.mem_coe.mp hinter.some_mem.2⟩
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have hF_cdf := isCdf_coveringCdf hX_pos.ne' hX_top X_n
  have h0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1 : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hu_mem : ProbabilityTheory.upperInvCdf (coveringCdf X X_n) (1 - γ) ∈
      Set.Icc 0 (coveringRadius X X_n) := by
    refine ⟨?_, ?_⟩
    · exact (weakCoveringRadius_mem_Icc hX_comp.isBounded hX_pos.ne' hX_top X_n hγ0 hγ1).1.trans
        (hF_cdf.genInvCdf_le_upperInvCdf h0 h1)
    · refine hF_cdf.upperInvCdf_le_of_lt h0 ?_
      rw [coveringCdf_coveringRadius hX_comp.isBounded hX_pos.ne' hX_top X_n]
      exact h1
  have hu_eq : coveringCdf X X_n (ProbabilityTheory.upperInvCdf (coveringCdf X X_n) (1 - γ)) =
      1 - γ :=
    hF_cdf.apply_upperInvCdf (continuous_coveringCdf hX_comp hX_pos hXn) h0 h1
  exact weakCoveringRadius_eq_of_coveringCdf_eq hX_comp hX_conv hX_pos hinter hγ0 hγ1 hu_mem
    hu_eq

/-- Convergence of the weak covering radius to the full covering radius as $\gamma \to 0^+$:
`weakCoveringRadius X X_n γ → coveringRadius X X_n` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_weakCoveringRadius_nhdsGT_zero {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_pos : 0 < volume X) (X_n : Finset E) :
    Tendsto (fun γ : ℝ ↦ weakCoveringRadius X X_n γ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (coveringRadius X X_n)) := by
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have hF_cdf := isCdf_coveringCdf hX_pos.ne' hX_top X_n
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcdf_lt : coveringCdf X X_n a < 1 :=
      coveringCdf_lt_one_of_lt_coveringRadius hX_comp hX_conv hX_pos X_n ha
    have hδ : 0 < min (1 - coveringCdf X X_n a) 1 := lt_min (sub_pos.mpr hcdf_lt) zero_lt_one
    filter_upwards [Ioo_mem_nhdsGT hδ] with γ hγ
    have hγ1 : γ < 1 := hγ.2.trans_le (min_le_right _ _)
    have h0 : 0 < 1 - γ := sub_pos.mpr hγ1
    have h1 : 1 - γ < 1 := sub_lt_self 1 hγ.1
    rw [weakCoveringRadius_apply, hF_cdf.lt_genInvCdf_iff h0 h1]
    linarith [hγ.2.trans_le (min_le_left _ _)]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    exact (weakCoveringRadius_le_coveringRadius hX_comp.isBounded hX_pos.ne' hX_top X_n hγ.1
      hγ.2).trans_lt hb

end HaarWeakCovering

/-! ### Explicit 1D benchmark on `[0, 1]` with `oneDimUniformDesign 2` -/

private lemma designBallsUnionOn_Icc_oneDimUniformDesign_two {r : ℝ} (hr1 : r ≤ 1 / 4) :
    designBallsUnionOn (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) r =
      Set.Icc (1 / 4 - r) (1 / 4 + r) ∪ Set.Icc (3 / 4 - r) (3 / 4 + r) := by
  have h_des : oneDimUniformDesign 2 = ({1 / 4, 3 / 4} : Finset ℝ) := by
    ext x
    simp only [mem_oneDimUniformDesign, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by norm_num⟩
      · exact ⟨1, by omega, by norm_num⟩
  ext x
  rw [mem_designBallsUnionOn, h_des]
  simp only [Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨_, y, hy, hdist⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Real.dist_eq, abs_sub_le_iff] at hdist
    rcases hy with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨by linarith [hr1], by linarith [hr1]⟩, 1 / 4, by simp, ?_⟩
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith
    · refine ⟨⟨by linarith [hr1], by linarith [hr1]⟩, 3 / 4, by simp, ?_⟩
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith

/-- Explicit covering CDF of the 2-point uniform midpoint design `{1/4, 3/4}` on `[0, 1]`. -/
theorem coveringCdf_Icc_oneDimUniformDesign_two {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    coveringCdf (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) r = 4 * r := by
  have hX_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hX_vol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp
  have hXn := oneDimUniformDesign_nonempty (n := 2) (by omega)
  rw [coveringCdf_eq_volume_real_div hX_meas hXn r, hX_vol, div_one,
    designBallsUnionOn_Icc_oneDimUniformDesign_two hr.2]
  have h_inter_null :
      volume (Set.Icc (1 / 4 - r) (1 / 4 + r) ∩ Set.Icc (3 / 4 - r) (3 / 4 + r)) = 0 := by
    rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    have h_max : 3 / 4 - r ≤ max (1 / 4 - r) (3 / 4 - r) := le_max_right _ _
    have h_min : min (1 / 4 + r) (3 / 4 + r) ≤ 1 / 4 + r := min_le_left _ _
    linarith [hr.2]
  have h_disj : AEDisjoint volume
      (Set.Icc (1 / 4 - r) (1 / 4 + r)) (Set.Icc (3 / 4 - r) (3 / 4 + r)) := h_inter_null
  have h_fin1 : volume (Set.Icc (1 / 4 - r) (1 / 4 + r)) ≠ ⊤ := by simp [Real.volume_Icc]
  have h_fin2 : volume (Set.Icc (3 / 4 - r) (3 / 4 + r)) ≠ ⊤ := by simp [Real.volume_Icc]
  rw [measureReal_union₀' measurableSet_Icc.nullMeasurableSet h_disj h_fin1 h_fin2,
    Real.volume_real_Icc_of_le (by linarith [hr.1]),
    Real.volume_real_Icc_of_le (by linarith [hr.1])]
  ring

/-- Explicit $p$-th order quantization error of `{1/4, 3/4}` on `[0, 1]` for all $p > 0$. -/
theorem quantizationError_Icc_oneDimUniformDesign_two {p : ℝ} (hp : 0 < p) :
    quantizationError (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) p =
      (1 / 4 : ℝ) ^ p / (p + 1) := by
  have hbd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  have hX0 : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Icc]
  have hX_top : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hCR : coveringRadius (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) = 1 / 4 := by
    rw [coveringRadius_oneDimUniformDesign (n := 2) (by omega)]
    norm_num
  rw [quantizationError_eq_integral_one_sub_coveringCdf hbd hX0 hX_top _ hp, hCR]
  have hcongr :
      ∫ r in Set.Ioc (0 : ℝ) (1 / 4),
          p * r ^ (p - 1) * (1 - coveringCdf (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) r) =
        ∫ r in Set.Ioc (0 : ℝ) (1 / 4), (p * r ^ (p - 1) - 4 * p * r ^ p) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [coveringCdf_Icc_oneDimUniformDesign_two (Set.Ioc_subset_Icc_self hr)]
    have hr_pow : r ^ (p - 1) * r = r ^ p := by
      calc
        r ^ (p - 1) * r = r ^ (p - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (p - 1 + 1) := (Real.rpow_add hr.1 (p - 1) 1).symm
        _ = r ^ p := by rw [sub_add_cancel]
    calc
      p * r ^ (p - 1) * (1 - 4 * r) = p * r ^ (p - 1) - 4 * p * (r ^ (p - 1) * r) := by ring
      _ = p * r ^ (p - 1) - 4 * p * r ^ p := by rw [hr_pow]
  rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ p * r ^ (p - 1)) volume 0 (1 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ 4 * p * r ^ p) volume 0 (1 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p)).const_mul (4 * p)
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)),
    integral_rpow (Or.inl (by linarith : -1 < p)), sub_add_cancel,
    Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, sub_zero,
    mul_div_cancel₀ _ hp.ne']
  have hpow_succ : (1 / 4 : ℝ) ^ (p + 1) = (1 / 4 : ℝ) ^ p * (1 / 4 : ℝ) :=
    Real.rpow_add (by norm_num) p 1 |>.trans (by rw [Real.rpow_one])
  rw [hpow_succ]
  have hp1_ne : p + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Explicit weak covering radius of `{1/4, 3/4}` on `[0, 1]` for all $\gamma \in (0, 1)$. -/
theorem weakCoveringRadius_Icc_oneDimUniformDesign_two {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    weakCoveringRadius (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) γ = (1 - γ) / 4 := by
  have hX_comp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hX_conv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hX_pos : 0 < volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
  have hsub := oneDimUniformDesign_subset_Icc (n := 2) (by omega)
  have hXn := oneDimUniformDesign_nonempty (n := 2) (by omega)
  obtain ⟨x₀, hx₀⟩ := hXn
  have hinter : (Set.Icc (0 : ℝ) 1 ∩ (oneDimUniformDesign 2 : Set ℝ)).Nonempty :=
    ⟨x₀, hsub hx₀, hx₀⟩
  have hCR : coveringRadius (Set.Icc (0 : ℝ) 1) (oneDimUniformDesign 2) = 1 / 4 := by
    rw [coveringRadius_oneDimUniformDesign (n := 2) (by omega)]
    norm_num
  have hr_mem : (1 - γ) / 4 ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  refine weakCoveringRadius_eq_of_coveringCdf_eq hX_comp hX_conv hX_pos hinter hγ0 hγ1
    (hCR ▸ hr_mem) ?_
  rw [coveringCdf_Icc_oneDimUniformDesign_two hr_mem]
  ring

/-- Non-vacuity benchmark on $[0, 1]$ with `oneDimUniformDesign 2`: explicit realization of the
covering radius, linear covering CDF on $[0, 1/4]$, $p$-th order quantization error, and exact
weak covering radius. -/
theorem exists_weakCoveringRadius_unitInterval :
    ∃ (X : Set ℝ) (X_n : Finset ℝ),
      IsCompact X ∧ Convex ℝ X ∧ 0 < volume X ∧ X_n.Nonempty ∧ (X_n : Set ℝ) ⊆ X ∧
      coveringRadius X X_n = 1 / 4 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (1 / 4), coveringCdf X X_n r = 4 * r) ∧
      (∀ p : ℝ, 0 < p → quantizationError X X_n p = (1 / 4 : ℝ) ^ p / (p + 1)) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, weakCoveringRadius X X_n γ = (1 - γ) / 4) := by
  refine ⟨Set.Icc (0 : ℝ) 1, oneDimUniformDesign 2, isCompact_Icc, convex_Icc 0 1,
    by simp [Real.volume_Icc], oneDimUniformDesign_nonempty (by omega),
    oneDimUniformDesign_subset_Icc (by omega), ?_, ?_, ?_, ?_⟩
  · rw [coveringRadius_oneDimUniformDesign (by omega)]
    norm_num
  · intro r hr
    exact coveringCdf_Icc_oneDimUniformDesign_two hr
  · intro p hp
    exact quantizationError_Icc_oneDimUniformDesign_two hp
  · intro γ hγ
    exact weakCoveringRadius_Icc_oneDimUniformDesign_two hγ.1 hγ.2

end WeakCoveringAndUnitInterval

end Papers.arxiv_2211_02312

end
