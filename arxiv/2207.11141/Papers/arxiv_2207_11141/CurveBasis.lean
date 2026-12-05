module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Curve Fourier Sine Basis, Weighted Radial Projection, and Norm-Sum Rescaling

Weighted $\ell^1$ feasible weight sets, radial scaling projections, normalized 1D Fourier sine
basis functions on `[0, 1]`, finite residual vector fields, and unit norm-sum rescaling factors:

* `Papers.arxiv_2207_11141.weightedFeasibleSet`, `Papers.arxiv_2207_11141.weightedProject`:
  general finite-index weighted feasible set $\{w \mid \sum_i |w_i| L_i \le 1 - \varepsilon\}$,
  radial scaling projection $\pi(w)$, feasibility, fixed-point and idempotence properties, and
  $(1 - \varepsilon)$-Lipschitz bounds for projected linear combinations.
* `Papers.arxiv_2207_11141.curveBasisFun`, `Papers.arxiv_2207_11141.curveBasis`,
  `Papers.arxiv_2207_11141.curveResidual`, `Papers.arxiv_2207_11141.curveFeasibleSet`,
  `Papers.arxiv_2207_11141.curveProject`: normalized sine basis $f_n(x) = \sin(n\pi x)/(n\pi)$
  bundled in `LocallyConvex.CompactSmoothMap unitIntervalSet ℝ`, membership in
  `boundaryVanishingSubmodule`, exact first-derivative seminorm `derivNorm 1 (curveBasis n) = 1`
  for `1 ≤ n`, global `1`-Lipschitz property, and projected curve residual derivative bounds.
* `Papers.arxiv_2207_11141.unitNormSumScale`: multilayer unit norm-sum rescaling factor
  $\alpha = \min\{1, (\sum_\ell \|f_\ell\|_{C^k})^{-1}\}$ and scaled sum bounds.

## Main declarations

* `Papers.arxiv_2207_11141.weightedFeasibleSet`, `Papers.arxiv_2207_11141.weightedProject`,
  `Papers.arxiv_2207_11141.weightedProject_mem_feasibleSet`,
  `Papers.arxiv_2207_11141.weightedProject_eq_self_of_mem`,
  `Papers.arxiv_2207_11141.weightedProject_idempotent`,
  `Papers.arxiv_2207_11141.lipschitzOnWith_weightedProject_sum_smul`.
* `Papers.arxiv_2207_11141.curveBasisFun`, `Papers.arxiv_2207_11141.curveBasis`,
  `Papers.arxiv_2207_11141.derivNorm_one_curveBasis`,
  `Papers.arxiv_2207_11141.sSup_abs_deriv_curveBasisFun`,
  `Papers.arxiv_2207_11141.lipschitzWith_curveBasisFun`,
  `Papers.arxiv_2207_11141.curveResidual`, `Papers.arxiv_2207_11141.curveFeasibleSet`,
  `Papers.arxiv_2207_11141.curveProject`,
  `Papers.arxiv_2207_11141.derivNorm_one_curveResidual_curveProject_le`.
* `Papers.arxiv_2207_11141.unitNormSumScale`,
  `Papers.arxiv_2207_11141.unitNormSumScale_pos`,
  `Papers.arxiv_2207_11141.unitNormSumScale_le_one`,
  `Papers.arxiv_2207_11141.unitNormSumScale_eq_inv_sum_of_one_lt`,
  `Papers.arxiv_2207_11141.sum_mul_unitNormSumScale_le_one`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  * Section 5.1 (, ,
    , ,
    , eqs. (5.3)–(5.6), lines 991–1016) and Section 5.2
    (, eq. (5.10), lines 1054–1058).
  * Appendix B (, ,
    eq. (B.4), lines 1407–1417): `unitNormSumScale`.

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. General Weighted Feasible Set and Radial Scaling Projection -/

section WeightedProjection

/-- Weighted $\ell^1$ feasible weight set
$\mathcal{W}^\varepsilon = \{w \mid \sum_i |w_i| L_i \le 1 - \varepsilon\}$. -/
def weightedFeasibleSet {ι : Type*} [Fintype ι] (L : ι → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  {w | ∑ i, |w i| * L i ≤ 1 - ε}

theorem weightedFeasibleSet_def {ι : Type*} [Fintype ι] (L : ι → ℝ) (ε : ℝ) :
    weightedFeasibleSet L ε = {w | ∑ i, |w i| * L i ≤ 1 - ε} := by rfl

@[simp, grind =]
theorem mem_weightedFeasibleSet_iff {ι : Type*} [Fintype ι] {L : ι → ℝ} {ε : ℝ} {w : ι → ℝ} :
    w ∈ weightedFeasibleSet L ε ↔ ∑ i, |w i| * L i ≤ 1 - ε := Iff.rfl

/-- Radial scaling projection onto `weightedFeasibleSet L ε`:
$\pi(w) = \frac{1 - \varepsilon}{\max\{1 - \varepsilon, \sum_i |w_i| L_i\}} \cdot w$. -/
def weightedProject {ι : Type*} [Fintype ι] (L : ι → ℝ) (ε : ℝ) (w : ι → ℝ) : ι → ℝ :=
  ((1 - ε) / max (1 - ε) (∑ i, |w i| * L i)) • w

theorem weightedProject_def {ι : Type*} [Fintype ι] (L : ι → ℝ) (ε : ℝ) (w : ι → ℝ) :
    weightedProject L ε w = ((1 - ε) / max (1 - ε) (∑ i, |w i| * L i)) • w := by rfl

@[simp, grind =]
theorem weightedProject_apply {ι : Type*} [Fintype ι] (L : ι → ℝ) (ε : ℝ) (w : ι → ℝ) (i : ι) :
    weightedProject L ε w i = ((1 - ε) / max (1 - ε) (∑ j, |w j| * L j)) * w i := by rfl

/-- Radial projection maps every weight vector into `weightedFeasibleSet L ε` whenever `ε ≤ 1`. -/
theorem weightedProject_mem_feasibleSet {ι : Type*} [Fintype ι] {L : ι → ℝ} {ε : ℝ}
    (hε : ε ≤ 1) (w : ι → ℝ) :
    weightedProject L ε w ∈ weightedFeasibleSet L ε := by
  rw [mem_weightedFeasibleSet_iff, weightedProject_def]
  set s : ℝ := ∑ i, |w i| * L i
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  set m : ℝ := max (1 - ε) s
  have hc_nonneg : 0 ≤ (1 - ε) / m := div_nonneg h1ε (le_trans h1ε (le_max_left _ _))
  have hsum : ∑ i, |(((1 - ε) / m) • w) i| * L i = ((1 - ε) / m) * s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc_nonneg, mul_assoc]
  rw [hsum]
  by_cases hm0 : m = 0
  · simp [hm0, h1ε]
  · calc ((1 - ε) / m) * s ≤ ((1 - ε) / m) * m :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hc_nonneg
      _ = 1 - ε := div_mul_cancel₀ (1 - ε) hm0

/-- Radial projection fixes every weight vector already belonging to `weightedFeasibleSet L ε`
when `ε < 1`. -/
theorem weightedProject_eq_self_of_mem {ι : Type*} [Fintype ι] {L : ι → ℝ} {ε : ℝ}
    (hε : ε < 1) {w : ι → ℝ} (hw : w ∈ weightedFeasibleSet L ε) :
    weightedProject L ε w = w := by
  rw [weightedProject_def, max_eq_left hw, div_self (sub_ne_zero.mpr (ne_of_gt hε)), one_smul]

/-- Radial projection is idempotent for `ε < 1`. -/
theorem weightedProject_idempotent {ι : Type*} [Fintype ι] {L : ι → ℝ} {ε : ℝ}
    (hε : ε < 1) (w : ι → ℝ) :
    weightedProject L ε (weightedProject L ε w) = weightedProject L ε w :=
  weightedProject_eq_self_of_mem hε (weightedProject_mem_feasibleSet hε.le w)

/-- Triangle-inequality Lipschitz bound for a finite linear combination of Lipschitz maps on `Ω`. -/
theorem dist_sum_smul_le {ι E F : Type*} [Fintype ι] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    {b : ι → E → F} (hb : ∀ i, LipschitzOnWith (Real.toNNReal (L i)) (b i) Ω) (w : ι → ℝ)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist (∑ i, w i • b i x) (∑ i, w i • b i y) ≤ (∑ i, |w i| * L i) * dist x y := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (w i • b i x - w i • b i y)‖
      ≤ ∑ i, ‖w i • b i x - w i • b i y‖ := norm_sum_le _ _
    _ = ∑ i, |w i| * dist (b i x) (b i y) := Finset.sum_congr rfl fun i _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ∑ i, |w i| * (L i * dist x y) := Finset.sum_le_sum fun i _ ↦ by
          have hdist := (hb i).dist_le_mul x hx y hy
          rw [Real.coe_toNNReal (L i) (hL i)] at hdist
          exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    _ = (∑ i, |w i| * L i) * dist x y := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- A finite linear combination `x ↦ ∑ i, w i • b i x` of `L i`-Lipschitz maps on `Ω` is
`(∑ i, |w i| * L i)`-Lipschitz on `Ω`. -/
theorem lipschitzOnWith_sum_smul {ι E F : Type*} [Fintype ι] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    {b : ι → E → F} (hb : ∀ i, LipschitzOnWith (Real.toNNReal (L i)) (b i) Ω) (w : ι → ℝ) :
    LipschitzOnWith (Real.toNNReal (∑ i, |w i| * L i))
      (fun x ↦ ∑ i, w i • b i x) Ω := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hL i))]
  exact dist_sum_smul_le hL hb w hx hy

/-- Projecting weights via `weightedProject` ensures the linear combination of `L i`-Lipschitz
maps on `Ω` is `(1 - ε)`-Lipschitz on `Ω`, with strict contraction constant `1 - ε < 1` when
`0 < ε < 1`. -/
theorem lipschitzOnWith_weightedProject_sum_smul {ι E F : Type*} [Fintype ι]
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) {b : ι → E → F}
    (hb : ∀ i, LipschitzOnWith (Real.toNNReal (L i)) (b i) Ω)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (w : ι → ℝ) :
    LipschitzOnWith (Real.toNNReal (1 - ε))
      (fun x ↦ ∑ i, weightedProject L ε w i • b i x) Ω ∧ 1 - ε < 1 :=
  ⟨(lipschitzOnWith_sum_smul hL hb (weightedProject L ε w)).weaken
    (Real.toNNReal_le_toNNReal (weightedProject_mem_feasibleSet hε₁.le w)),
   sub_lt_self 1 hε₀⟩

/-- Global Lipschitz analogue of `lipschitzOnWith_weightedProject_sum_smul`. -/
theorem lipschitzWith_weightedProject_sum_smul {ι E F : Type*} [Fintype ι]
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) {b : ι → E → F}
    (hb : ∀ i, LipschitzWith (Real.toNNReal (L i)) (b i))
    {ε : ℝ} (hε : ε ≤ 1) (w : ι → ℝ) :
    LipschitzWith (Real.toNNReal (1 - ε))
      (fun x ↦ ∑ i, weightedProject L ε w i • b i x) := by
  rw [← lipschitzOnWith_univ]
  exact (lipschitzOnWith_sum_smul hL (fun i ↦ (hb i).lipschitzOnWith)
    (weightedProject L ε w)).weaken
    (Real.toNNReal_le_toNNReal (weightedProject_mem_feasibleSet hε w))

end WeightedProjection

/-! ### 2. 1D Sine Basis, Curve Residual Maps, and Curve Projection -/

section CurveSineBasis

/-- Normalized 1D Fourier sine basis function $f_n(x) = \sin(n \pi x) / (n \pi)$ on `ℝ`. -/
def curveBasisFun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * π * x) / ((n : ℝ) * π)

theorem curveBasisFun_def (n : ℕ) (x : ℝ) :
    curveBasisFun n x = Real.sin ((n : ℝ) * π * x) / ((n : ℝ) * π) := by rfl

@[simp, grind =]
theorem curveBasisFun_zero_mode (x : ℝ) : curveBasisFun 0 x = 0 := by
  simp [curveBasisFun_def]

@[simp, grind =]
theorem curveBasisFun_zero (n : ℕ) : curveBasisFun n 0 = 0 := by
  simp [curveBasisFun_def]

@[simp, grind =]
theorem curveBasisFun_one (n : ℕ) : curveBasisFun n 1 = 0 := by
  simp [curveBasisFun_def, Real.sin_nat_mul_pi]

/-- Smoothness (`C^∞`) of `curveBasisFun n` on all of `ℝ`. -/
theorem contDiff_curveBasisFun (n : ℕ) : ContDiff ℝ ∞ (curveBasisFun n) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _

/-- Exact ambient derivative `HasDerivAt (curveBasisFun n) (cos (n * π * x)) x` for `1 ≤ n`. -/
theorem hasDerivAt_curveBasisFun {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (curveBasisFun n) (Real.cos ((n : ℝ) * π * x)) x := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hden : (n : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') Real.pi_ne_zero
  have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * t) ((n : ℝ) * π) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * π)
  have hdiv := ((Real.hasDerivAt_sin ((n : ℝ) * π * x)).comp x hlin).div_const ((n : ℝ) * π)
  have hfn : curveBasisFun n = fun t ↦ Real.sin ((n : ℝ) * π * t) / ((n : ℝ) * π) := rfl
  rw [hfn]
  simpa [mul_div_cancel_right₀ _ hden] using hdiv

/-- Pointwise derivative formula `deriv (curveBasisFun n) x = cos (n * π * x)` for `1 ≤ n`. -/
theorem deriv_curveBasisFun {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (curveBasisFun n) x = Real.cos ((n : ℝ) * π * x) :=
  (hasDerivAt_curveBasisFun hn x).deriv

/-- Uniform derivative bound `|deriv (curveBasisFun n) x| ≤ 1` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_deriv_curveBasisFun_le (n : ℕ) (x : ℝ) : |deriv (curveBasisFun n) x| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : curveBasisFun 0 = fun _ ↦ (0 : ℝ) := funext curveBasisFun_zero_mode
    simp [hzero]
  · rw [deriv_curveBasisFun hn]
    exact Real.abs_cos_le_one _

/-- For `1 ≤ n`, the supremum of `|deriv (curveBasisFun n) x|` over `unitIntervalSet` is `1`. -/
theorem sSup_abs_deriv_curveBasisFun {n : ℕ} (hn : 1 ≤ n) :
    sSup ((fun x ↦ |deriv (curveBasisFun n) x|) '' unitIntervalSet) = 1 := by
  have hne : ((fun x ↦ |deriv (curveBasisFun n) x|) '' unitIntervalSet).Nonempty :=
    ⟨|deriv (curveBasisFun n) 0|, 0, zero_mem_unitIntervalSet, rfl⟩
  have hbdd : BddAbove ((fun x ↦ |deriv (curveBasisFun n) x|) '' unitIntervalSet) :=
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact abs_deriv_curveBasisFun_le n x⟩
  refine le_antisymm (csSup_le hne (by rintro _ ⟨x, -, rfl⟩; exact abs_deriv_curveBasisFun_le n x))
    ?_
  have h0 : |deriv (curveBasisFun n) 0| = 1 := by simp [deriv_curveBasisFun hn]
  have hle : |deriv (curveBasisFun n) 0| ≤
      sSup ((fun x ↦ |deriv (curveBasisFun n) x|) '' unitIntervalSet) :=
    le_csSup hbdd ⟨0, zero_mem_unitIntervalSet, rfl⟩
  rwa [h0] at hle

/-- Every 1D Fourier sine basis function `curveBasisFun n` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_curveBasisFun (n : ℕ) : LipschitzWith 1 (curveBasisFun n) :=
  lipschitzWith_of_nnNorm_deriv_le ((contDiff_curveBasisFun n).differentiable (by simp))
    (abs_deriv_curveBasisFun_le n)

/-- Normalized 1D Fourier sine basis function bundled in
`CompactSmoothMap unitIntervalSet ℝ`. -/
def curveBasis (n : ℕ) : CompactSmoothMap unitIntervalSet ℝ :=
  CompactContDiffMap.ofContDiff (curveBasisFun n) (contDiff_curveBasisFun n)

theorem curveBasis_def (n : ℕ) :
    curveBasis n = CompactContDiffMap.ofContDiff (curveBasisFun n) (contDiff_curveBasisFun n) := by
  rfl

@[simp, grind =]
theorem curveBasis_apply (n : ℕ) (t : unitIntervalSet) :
    curveBasis n t = curveBasisFun n t.1 := by rfl

/-- Pointwise evaluation of `(curveBasis n).extend` on `unitIntervalSet`. -/
theorem curveBasis_extend_of_mem (n : ℕ) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    (curveBasis n).extend x = curveBasisFun n x := by
  rw [(curveBasis n).extend_apply_of_mem hx, curveBasis_apply]

/-- Every `curveBasis n` vanishes on `frontier unitIntervalSet = {0, 1}` and hence belongs to
`CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitIntervalSet ℝ`. -/
theorem curveBasis_mem_boundaryVanishingSubmodule (n : ℕ) :
    curveBasis n ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitIntervalSet ℝ := by
  rw [CompactContDiffMap.mem_boundaryVanishingSubmodule_iff]
  intro t ht
  rw [frontier_unitIntervalSet] at ht
  rcases ht with ht0 | ht1
  · simp [curveBasis_apply, ht0]
  · simp [curveBasis_apply, mem_singleton_iff.mp ht1]

/-- Exact within-set derivative `derivWithin (curveBasis n).extend unitIntervalSet x = cos (n π x)`
for `1 ≤ n` and `x ∈ unitIntervalSet`. -/
theorem derivWithin_curveBasis_extend {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ unitIntervalSet) :
    derivWithin (curveBasis n).extend unitIntervalSet x = Real.cos ((n : ℝ) * π * x) := by
  have hEq : EqOn (curveBasis n).extend (curveBasisFun n) unitIntervalSet :=
    fun _ hz ↦ curveBasis_extend_of_mem n hz
  exact (((hasDerivAt_curveBasisFun hn x).hasDerivWithinAt).congr hEq (hEq hx)).derivWithin
    (uniqueDiffOn_unitIntervalSet x hx)

/-- Exact first-derivative seminorm `derivNorm 1 (curveBasis n) = 1` for `1 ≤ n`. -/
theorem derivNorm_one_curveBasis {n : ℕ} (hn : 1 ≤ n) :
    CompactContDiffMap.derivNorm 1 (curveBasis n) = 1 := by
  have hval : ∀ x ∈ unitIntervalSet,
      ‖fderivWithin ℝ (curveBasis n).extend unitIntervalSet x‖ =
        |Real.cos ((n : ℝ) * π * x)| := fun x hx ↦ by
    rw [← norm_derivWithin_eq_norm_fderivWithin, derivWithin_curveBasis_extend hn hx,
      Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine CompactContDiffMap.derivNorm_le_of_forall_le (curveBasis n) zero_le_one fun x hx ↦ ?_
    rw [norm_iteratedFDerivWithin_one (curveBasis n).extend (uniqueDiffOn_unitIntervalSet x hx),
      hval x hx]
    exact Real.abs_cos_le_one _
  · have hle := CompactContDiffMap.norm_fderivWithin_le_derivNorm_one isCompact_unitIntervalSet
      uniqueDiffOn_unitIntervalSet le_top (curveBasis n) zero_mem_unitIntervalSet
    rw [hval 0 zero_mem_unitIntervalSet] at hle
    simpa using hle

/-- Truncated 1D Fourier sine residual map $\sum_{i=0}^{M-1} w_i f_{i+1}$ bundled in
`CompactSmoothMap unitIntervalSet ℝ`. -/
def curveResidual {M : ℕ} (w : Fin M → ℝ) : CompactSmoothMap unitIntervalSet ℝ :=
  ∑ i : Fin M, w i • curveBasis (i.1 + 1)

theorem curveResidual_def {M : ℕ} (w : Fin M → ℝ) :
    curveResidual w = ∑ i : Fin M, w i • curveBasis (i.1 + 1) := by rfl

@[simp, grind =]
theorem curveResidual_apply {M : ℕ} (w : Fin M → ℝ) (t : unitIntervalSet) :
    curveResidual w t = ∑ i : Fin M, w i * curveBasisFun (i.1 + 1) t.1 := by
  rw [curveResidual_def]
  have hsum : ∀ (s : Finset (Fin M)),
      (∑ i ∈ s, w i • curveBasis (i.1 + 1)) t =
        ∑ i ∈ s, w i * curveBasisFun (i.1 + 1) t.1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change w a * curveBasis (a.1 + 1) t + (∑ i ∈ s, w i • curveBasis (i.1 + 1)) t = _
      rw [curveBasis_apply, ih]
  exact hsum Finset.univ

/-- Pointwise evaluation of `(curveResidual w).extend` on `unitIntervalSet`. -/
theorem curveResidual_extend_of_mem {M : ℕ} (w : Fin M → ℝ) {x : ℝ}
    (hx : x ∈ unitIntervalSet) :
    (curveResidual w).extend x = ∑ i : Fin M, w i * curveBasisFun (i.1 + 1) x := by
  rw [(curveResidual w).extend_apply_of_mem hx, curveResidual_apply]

/-- Every `curveResidual w` belongs to
`CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitIntervalSet ℝ`. -/
theorem curveResidual_mem_boundaryVanishingSubmodule {M : ℕ} (w : Fin M → ℝ) :
    curveResidual w ∈
      CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitIntervalSet ℝ := by
  rw [curveResidual_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (w i) (curveBasis_mem_boundaryVanishingSubmodule (i.1 + 1))

/-- Exact within-set derivative of `(curveResidual w).extend` on `unitIntervalSet`. -/
theorem derivWithin_curveResidual_extend {M : ℕ} (w : Fin M → ℝ) {x : ℝ}
    (hx : x ∈ unitIntervalSet) :
    derivWithin (curveResidual w).extend unitIntervalSet x =
      ∑ i : Fin M, w i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * π * x) := by
  have hEq : EqOn (curveResidual w).extend
      (fun y ↦ ∑ i : Fin M, w i * curveBasisFun (i.1 + 1) y) unitIntervalSet :=
    fun _ hz ↦ curveResidual_extend_of_mem w hz
  have hderiv : HasDerivAt (fun y ↦ ∑ i : Fin M, w i * curveBasisFun (i.1 + 1) y)
      (∑ i : Fin M, w i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * π * x)) x :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_curveBasisFun (Nat.le_add_left 1 i.1) x).const_mul (w i)
  exact ((hderiv.hasDerivWithinAt).congr hEq (hEq hx)).derivWithin
    (uniqueDiffOn_unitIntervalSet x hx)

/-- First-derivative seminorm bound `derivNorm 1 (curveResidual w) ≤ ∑ i, |w i|`. -/
theorem derivNorm_one_curveResidual_le {M : ℕ} (w : Fin M → ℝ) :
    CompactContDiffMap.derivNorm 1 (curveResidual w) ≤ ∑ i : Fin M, |w i| := by
  rw [curveResidual_def]
  have hsum : ∀ (s : Finset (Fin M)),
      CompactContDiffMap.derivNorm 1 (∑ i ∈ s, w i • curveBasis (i.1 + 1)) ≤
        ∑ i ∈ s, |w i| := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, CompactContDiffMap.derivNorm_zero_map]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      calc CompactContDiffMap.derivNorm 1
            (w a • curveBasis (a.1 + 1) + ∑ i ∈ s, w i • curveBasis (i.1 + 1))
          ≤ CompactContDiffMap.derivNorm 1 (w a • curveBasis (a.1 + 1)) +
              CompactContDiffMap.derivNorm 1 (∑ i ∈ s, w i • curveBasis (i.1 + 1)) :=
            CompactContDiffMap.derivNorm_add_le isCompact_unitIntervalSet
              uniqueDiffOn_unitIntervalSet le_top _ _
        _ ≤ ‖w a‖ * CompactContDiffMap.derivNorm 1 (curveBasis (a.1 + 1)) + ∑ i ∈ s, |w i| :=
            add_le_add (CompactContDiffMap.derivNorm_smul_le isCompact_unitIntervalSet
              uniqueDiffOn_unitIntervalSet le_top (w a) (curveBasis (a.1 + 1))) ih
        _ = |w a| + ∑ i ∈ s, |w i| := by
            rw [Real.norm_eq_abs, derivNorm_one_curveBasis (Nat.le_add_left 1 a.1), mul_one]
  exact hsum Finset.univ

/-- The 1D $\ell^1$-ball feasible weight set
$\mathcal{W}^\varepsilon = \{w \in \mathbb{R}^M \mid \sum_i |w_i| \le 1 - \varepsilon\}$. -/
def curveFeasibleSet (M : ℕ) (ε : ℝ) : Set (Fin M → ℝ) :=
  weightedFeasibleSet (fun _ : Fin M ↦ (1 : ℝ)) ε

theorem curveFeasibleSet_def (M : ℕ) (ε : ℝ) :
    curveFeasibleSet M ε = weightedFeasibleSet (fun _ : Fin M ↦ (1 : ℝ)) ε := by rfl

@[simp, grind =]
theorem mem_curveFeasibleSet_iff {M : ℕ} {ε : ℝ} {w : Fin M → ℝ} :
    w ∈ curveFeasibleSet M ε ↔ ∑ i : Fin M, |w i| ≤ 1 - ε := by
  simp [curveFeasibleSet_def]

/-- Radial scaling projection onto `curveFeasibleSet M ε`:
$\pi(w) = \frac{1 - \varepsilon}{\max\{1 - \varepsilon, \sum_i |w_i|\}} \cdot w$. -/
def curveProject (M : ℕ) (ε : ℝ) (w : Fin M → ℝ) : Fin M → ℝ :=
  weightedProject (fun _ : Fin M ↦ (1 : ℝ)) ε w

theorem curveProject_def (M : ℕ) (ε : ℝ) (w : Fin M → ℝ) :
    curveProject M ε w = weightedProject (fun _ : Fin M ↦ (1 : ℝ)) ε w := by rfl

@[simp, grind =]
theorem curveProject_apply (M : ℕ) (ε : ℝ) (w : Fin M → ℝ) (i : Fin M) :
    curveProject M ε w i = ((1 - ε) / max (1 - ε) (∑ j : Fin M, |w j|)) * w i := by
  simp [curveProject_def]

/-- `curveProject M ε` maps every weight vector into `curveFeasibleSet M ε` when `ε ≤ 1`. -/
theorem curveProject_mem_feasibleSet {M : ℕ} {ε : ℝ} (hε : ε ≤ 1) (w : Fin M → ℝ) :
    curveProject M ε w ∈ curveFeasibleSet M ε :=
  weightedProject_mem_feasibleSet hε w

/-- `curveProject M ε` fixes every weight vector already in `curveFeasibleSet M ε` when `ε < 1`. -/
theorem curveProject_eq_self_of_mem {M : ℕ} {ε : ℝ} (hε : ε < 1) {w : Fin M → ℝ}
    (hw : w ∈ curveFeasibleSet M ε) :
    curveProject M ε w = w :=
  weightedProject_eq_self_of_mem hε hw

/-- Projecting weights via `curveProject M ε` ensures `derivNorm 1 (curveResidual (π w)) ≤ 1 - ε`,
which is strictly less than `1` whenever `0 < ε < 1`. -/
theorem derivNorm_one_curveResidual_curveProject_le {M : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (w : Fin M → ℝ) :
    CompactContDiffMap.derivNorm 1 (curveResidual (curveProject M ε w)) ≤ 1 - ε ∧
      1 - ε < 1 := by
  refine ⟨le_trans (derivNorm_one_curveResidual_le (curveProject M ε w)) ?_, sub_lt_self 1 hε₀⟩
  exact mem_curveFeasibleSet_iff.mp (curveProject_mem_feasibleSet hε₁.le w)

/-- Lipschitz bound on `unitIntervalSet` for the projected 1D curve residual map. -/
theorem lipschitzOnWith_curveResidual_curveProject {M : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (w : Fin M → ℝ) :
    LipschitzOnWith (Real.toNNReal (1 - ε))
      (curveResidual (curveProject M ε w)).extend unitIntervalSet ∧ 1 - ε < 1 := by
  have hlip := lipschitzOnWith_weightedProject_sum_smul (Ω := unitIntervalSet)
    (L := fun _ : Fin M ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (b := fun i : Fin M ↦ curveBasisFun (i.1 + 1))
    (fun i ↦ by simpa using (lipschitzWith_curveBasisFun (i.1 + 1)).lipschitzOnWith)
    hε₀ hε₁ w
  refine ⟨fun x hx y hy ↦ ?_, hlip.2⟩
  rw [curveResidual_extend_of_mem _ hx, curveResidual_extend_of_mem _ hy]
  exact hlip.1 hx hy

end CurveSineBasis

/-! ### 3. Appendix B Unit Norm-Sum Rescaling -/

section UnitNormSumRescaling

/-- Multilayer unit norm-sum rescaling factor
$\alpha = \min\{1, (\sum_\ell \mathrm{norms}_\ell)^{-1}\}$ ensuring
$\alpha \sum_\ell \|f_\ell\|_{C^k} \le 1$. -/
def unitNormSumScale {L : ℕ} (norms : Fin L → ℝ) : ℝ :=
  min 1 (1 / ∑ ℓ, norms ℓ)

theorem unitNormSumScale_def {L : ℕ} (norms : Fin L → ℝ) :
    unitNormSumScale norms = min 1 (1 / ∑ ℓ, norms ℓ) := by rfl

/-- Nonnegativity of `unitNormSumScale norms` when all layer norms are nonnegative. -/
theorem unitNormSumScale_nonneg {L : ℕ} {norms : Fin L → ℝ} (hnorms : ∀ ℓ, 0 ≤ norms ℓ) :
    0 ≤ unitNormSumScale norms :=
  le_min zero_le_one (one_div_nonneg.mpr (Finset.sum_nonneg fun ℓ _ ↦ hnorms ℓ))

/-- Strict positivity `0 < unitNormSumScale norms` when the total norm sum is positive
(guarding division by zero when all norms vanish). -/
theorem unitNormSumScale_pos {L : ℕ} {norms : Fin L → ℝ} (hpos : 0 < ∑ ℓ, norms ℓ) :
    0 < unitNormSumScale norms :=
  lt_min zero_lt_one (one_div_pos.mpr hpos)

/-- Upper bound `unitNormSumScale norms ≤ 1`. -/
theorem unitNormSumScale_le_one {L : ℕ} (norms : Fin L → ℝ) :
    unitNormSumScale norms ≤ 1 :=
  min_le_left _ _

/-- When the norm sum violates the unit constraint (`1 < ∑ ℓ, norms ℓ`), `unitNormSumScale norms`
equals the reciprocal `(∑ ℓ, norms ℓ)⁻¹`. -/
theorem unitNormSumScale_eq_inv_sum_of_one_lt {L : ℕ} {norms : Fin L → ℝ}
    (hgt : 1 < ∑ ℓ, norms ℓ) :
    unitNormSumScale norms = 1 / ∑ ℓ, norms ℓ :=
  min_eq_right ((div_le_one (lt_trans zero_lt_one hgt)).mpr hgt.le)

/-- Rescaling nonnegative layer norms by `unitNormSumScale norms` enforces the unit norm-sum
constraint `∑ ℓ, unitNormSumScale norms * norms ℓ ≤ 1`. -/
theorem sum_mul_unitNormSumScale_le_one {L : ℕ} {norms : Fin L → ℝ}
    (hnorms : ∀ ℓ, 0 ≤ norms ℓ) :
    ∑ ℓ, unitNormSumScale norms * norms ℓ ≤ 1 := by
  rw [← Finset.mul_sum]
  set s : ℝ := ∑ ℓ, norms ℓ
  have hs : 0 ≤ s := Finset.sum_nonneg fun ℓ _ ↦ hnorms ℓ
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · rw [← hs0, mul_zero]; exact zero_le_one
  · calc unitNormSumScale norms * s ≤ (1 / s) * s :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs_pos.le
      _ = 1 := one_div_mul_cancel hs_pos.ne'

/-- When `1 < ∑ ℓ, norms ℓ`, rescaling by `unitNormSumScale norms` achieves exact unit sum `= 1`. -/
theorem sum_mul_unitNormSumScale_eq_one {L : ℕ} {norms : Fin L → ℝ}
    (hgt : 1 < ∑ ℓ, norms ℓ) :
    ∑ ℓ, unitNormSumScale norms * norms ℓ = 1 := by
  rw [← Finset.mul_sum, unitNormSumScale_eq_inv_sum_of_one_lt hgt]
  exact one_div_mul_cancel (lt_trans zero_lt_one hgt).ne'

end UnitNormSumRescaling

end Papers.arxiv_2207_11141
