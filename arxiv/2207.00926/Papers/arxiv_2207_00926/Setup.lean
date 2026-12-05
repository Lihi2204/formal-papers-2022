module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SzarekWerner
public import PaperLib.Statistics.MultipleTesting.StepUp
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Problem Setup: Normal Functions and Multiple-Testing Counts

Core definitions and finite-sample measurability/integrability identities for two-sided Gaussian
multiple testing (`arXiv:2207.00926v1`):

1. **Standard normal density, CDF, and quantile**: `phiPdf`, `phiCdf`, and `zQuantile`, together
   with positivity, symmetry, strict monotonicity, derivative, and quantile-tail bridge lemmas.
2. **Multiple testing partitions, indicators, counts, and FDP**: `H0`, `H1`, `p0`, `p1`,
   `testInd`, `rejSet`, `VCount`, `SCount`, `RCount`, `VBar`, `SBar`, `RBar`, `fdpVal`,
   measurability/integrability properties, and bridges to
   `PaperLib.Statistics.MultipleTesting.StepUp`
   (`nullFamily`, `Statistics.fdp`, `Statistics.fdr`).

See `Papers.arxiv_2207_00926.Moments` for rejection probabilities, expectations, bivariate
Gaussian covariance integrals, `mTerm`, `rTerm`, `V1`, `V1Exact`, and `V2`, and
`Papers.arxiv_2207_00926.AuxiliaryH` for `Hfun`, `muRoot`, and `Cmax`.

## Main declarations

- `Papers.arxiv_2207_00926.phiPdf`, `phiCdf`, `zQuantile`.
- `Papers.arxiv_2207_00926.H0`, `H1`, `p0`, `p1`, `testInd`, `rejSet`, `VCount`, `SCount`,
  `RCount`, `VBar`, `SBar`, `RBar`, `fdpVal`, `nullFamily`.
- `Papers.arxiv_2207_00926.statistics_fdp_eq_fdpVal`,
  `Papers.arxiv_2207_00926.statistics_fdr_eq_integral_fdpVal`.

## Source correspondence

- `FDP-JASA.tex` Sections 1–2: `H0`, `H1`, `p0`, `p1`, `testInd`, `VCount`, `SCount`, `RCount`,
  and `fdpVal`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal MatrixOrder Finset RealInnerProductSpace

namespace Papers.arxiv_2207_00926

/-! ### Standard normal density, CDF, and quantile -/

section NormalFunctions

/-- The standard normal probability density function $\phi(x) = (2\pi)^{-1/2} e^{-x^2/2}$. -/
def phiPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Definitional equality for `phiPdf`. -/
theorem phiPdf_def (x : ℝ) : phiPdf x = gaussianPDFReal 0 1 x :=
  rfl

/-- The standard normal cumulative distribution function $\Phi(x)$. -/
def phiCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Definitional equality for `phiCdf`. -/
theorem phiCdf_def (x : ℝ) : phiCdf x = cdf (gaussianReal 0 1) x :=
  rfl

/-- The two-sided standard normal lower quantile $z_{t/2} = \Phi^{-1}(t / 2)$. -/
def zQuantile (t : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (t / 2)

/-- Definitional equality for `zQuantile`. -/
theorem zQuantile_def (t : ℝ) : zQuantile t = (gaussianReal 0 1).quantile (t / 2) :=
  rfl

/-- Closed-form exponential formula for `phiPdf`. -/
theorem phiPdf_eq (x : ℝ) :
    phiPdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one x

/-- The standard normal density `phiPdf` is strictly positive everywhere. -/
theorem phiPdf_pos (x : ℝ) : 0 < phiPdf x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density `phiPdf` is an even function. -/
theorem phiPdf_neg (x : ℝ) : phiPdf (-x) = phiPdf x :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 x

/-- Value of `phiPdf` at `0`. -/
@[simp]
theorem phiPdf_zero : phiPdf 0 = (Real.sqrt (2 * Real.pi))⁻¹ :=
  gaussianPDFReal_zero_one_zero

/-- Continuity of `phiPdf`. -/
@[fun_prop]
theorem continuous_phiPdf : Continuous phiPdf :=
  (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous

/-- Measurability of `phiPdf`. -/
@[fun_prop]
theorem measurable_phiPdf : Measurable phiPdf :=
  continuous_phiPdf.measurable

/-- Derivative of `phiPdf` at `x` is `-x * phiPdf x`. -/
theorem hasDerivAt_phiPdf (x : ℝ) : HasDerivAt phiPdf (-x * phiPdf x) x := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  simp only [sub_zero, NNReal.coe_one, div_one] at h
  exact h

/-- The standard normal density `phiPdf` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_phiPdf_Ici : StrictAntiOn phiPdf (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_phiPdf.continuousOn fun x hx => ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_phiPdf x).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (phiPdf_pos x)

/-- The standard normal CDF `phiCdf` is strictly positive everywhere. -/
theorem phiCdf_pos (x : ℝ) : 0 < phiCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF `phiCdf` is strictly less than `1` everywhere. -/
theorem phiCdf_lt_one (x : ℝ) : phiCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem phiCdf_neg (x : ℝ) : phiCdf (-x) = 1 - phiCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Value of `phiCdf` at `0`. -/
@[simp]
theorem phiCdf_zero : phiCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- The standard normal CDF `phiCdf` is strictly increasing on `ℝ`. -/
theorem strictMono_phiCdf : StrictMono phiCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF `phiCdf` has derivative `phiPdf` everywhere. -/
theorem hasDerivAt_phiCdf (x : ℝ) : HasDerivAt phiCdf (phiPdf x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Continuity of `phiCdf`. -/
@[fun_prop]
theorem continuous_phiCdf : Continuous phiCdf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phiCdf x).continuousAt

/-- Measurability of `phiCdf`. -/
@[fun_prop]
theorem measurable_phiCdf : Measurable phiCdf :=
  continuous_phiCdf.measurable

/-- For `t ∈ (0, 1)`, the two-sided quantile `zQuantile t` is strictly negative. -/
theorem zQuantile_lt_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : zQuantile t < 0 := by
  rw [zQuantile_def]
  exact quantile_gaussianReal_zero_one_lt_zero ⟨half_pos ht.1, by linarith [ht.2]⟩

/-- For `t ∈ (0, 1)`, `|zQuantile t| = -zQuantile t`. -/
theorem abs_zQuantile_eq_neg {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    |zQuantile t| = -zQuantile t :=
  abs_of_neg (zQuantile_lt_zero ht)

/-- For `t ∈ (0, 1)`, `zQuantile (2 - t) = -zQuantile t`. -/
theorem zQuantile_two_sub {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    zQuantile (2 - t) = -zQuantile t := by
  have hu : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos ht.1, by linarith [ht.2]⟩
  rw [zQuantile_def, zQuantile_def, show (2 - t) / 2 = 1 - t / 2 by ring]
  exact quantile_gaussianReal_zero_one_one_sub hu

/-- For `t ∈ (0, 1)`, $\Phi(z_{t/2}) = t / 2$. -/
theorem phiCdf_zQuantile {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : phiCdf (zQuantile t) = t / 2 := by
  have hu : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos ht.1, by linarith [ht.2]⟩
  have hQ := gaussianQ_quantile_gaussianReal hu
  rw [gaussianQ_eq_one_sub_cdf] at hQ
  rw [phiCdf_def, zQuantile_def]
  linarith

/-- For `t ∈ (0, 1)`, $\Phi(-z_{t/2}) = 1 - t / 2$. -/
theorem phiCdf_neg_zQuantile {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    phiCdf (-zQuantile t) = 1 - t / 2 := by
  rw [phiCdf_neg, phiCdf_zQuantile ht]

/-- At `t = 1`, `zQuantile 1 = 0`. -/
@[simp]
theorem zQuantile_one : zQuantile 1 = 0 := by
  rw [zQuantile_def]
  exact quantile_gaussianReal_zero_one_half

end NormalFunctions

/-! ### Multiple testing sets, indicators, counts, and FDP -/

section MultipleTestingSetup

/-- The index set $\mathcal{H}_0$ of true null hypotheses ($\mu_j = 0$). -/
def H0 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  Finset.univ.filter fun j => μ j = 0

/-- Definitional equality for `H0`. -/
theorem H0_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) :
    H0 μ = Finset.univ.filter fun j => μ j = 0 :=
  rfl

/-- The index set $\mathcal{H}_1$ of false null hypotheses ($\mu_j \ne 0$). -/
def H1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  Finset.univ.filter fun j => μ j ≠ 0

/-- Definitional equality for `H1`. -/
theorem H1_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) :
    H1 μ = Finset.univ.filter fun j => μ j ≠ 0 :=
  rfl

/-- Membership characterization for `H0`. -/
@[simp, grind =]
theorem mem_H0_iff {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    j ∈ H0 μ ↔ μ j = 0 := by
  simp [H0_def]

/-- Membership characterization for `H1`. -/
@[simp, grind =]
theorem mem_H1_iff {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    j ∈ H1 μ ↔ μ j ≠ 0 := by
  simp [H1_def]

/-- The sets `H0 μ` and `H1 μ` are disjoint. -/
theorem disjoint_H0_H1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) :
    Disjoint (H0 μ) (H1 μ) := by
  rw [Finset.disjoint_left]
  intro j hj0 hj1
  exact (mem_H1_iff μ j).mp hj1 ((mem_H0_iff μ j).mp hj0)

/-- The union of `H0 μ` and `H1 μ` is `Finset.univ`. -/
@[simp]
theorem H0_union_H1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) :
    H0 μ ∪ H1 μ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_H0_iff, mem_H1_iff, Finset.mem_univ, iff_true]
  exact eq_or_ne (μ j) 0

/-- The number $p_0 = |\mathcal{H}_0|$ of true null hypotheses. -/
def p0 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : ℕ :=
  #(H0 μ)

/-- Definitional equality for `p0`. -/
theorem p0_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : p0 μ = #(H0 μ) :=
  rfl

/-- The number $p_1 = |\mathcal{H}_1|$ of false null hypotheses. -/
def p1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : ℕ :=
  #(H1 μ)

/-- Definitional equality for `p1`. -/
theorem p1_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : p1 μ = #(H1 μ) :=
  rfl

/-- The counts of true nulls and true alternatives sum to `p`. -/
theorem p0_add_p1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) : p0 μ + p1 μ = p := by
  rw [p0_def, p1_def, ← Finset.card_union_of_disjoint (disjoint_H0_H1 μ), H0_union_H1,
    Finset.card_univ, Fintype.card_fin]

/-- The indicator $t_j = \mathbf{1}(|Z_j| > |z_{t/2}|)$ of rejecting hypothesis `j`. -/
def testInd {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  if |zQuantile t| < |z j| then 1 else 0

/-- Definitional equality for `testInd`. -/
theorem testInd_def {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    testInd t z j = if |zQuantile t| < |z j| then 1 else 0 :=
  rfl

/-- The rejection indicator `testInd` is nonnegative. -/
theorem testInd_nonneg {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    0 ≤ testInd t z j := by
  rw [testInd_def]
  split_ifs <;> norm_num

/-- The rejection indicator `testInd` is at most `1`. -/
theorem testInd_le_one {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    testInd t z j ≤ 1 := by
  rw [testInd_def]
  split_ifs <;> norm_num

/-- Norm bound `‖testInd t z j‖ ≤ 1`. -/
theorem norm_testInd_le_one {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    ‖testInd t z j‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (testInd_nonneg t z j)]
  exact testInd_le_one t z j

/-- `testInd` is idempotent: `(testInd t z j) ^ 2 = testInd t z j`. -/
@[simp]
theorem testInd_sq {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    testInd t z j ^ 2 = testInd t z j := by
  rw [testInd_def]
  split_ifs <;> norm_num

/-- The rejection set $\{j : |z_j| > |z_{t/2}|\}$. -/
def rejSet {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  Finset.univ.filter fun j => |zQuantile t| < |z j|

/-- Definitional equality for `rejSet`. -/
theorem rejSet_def {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    rejSet t z = Finset.univ.filter fun j => |zQuantile t| < |z j| :=
  rfl

/-- Membership characterization for `rejSet`. -/
@[simp, grind =]
theorem mem_rejSet_iff {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    j ∈ rejSet t z ↔ |zQuantile t| < |z j| := by
  simp [rejSet_def]

/-- The number $V(t) = \sum_{j \in \mathcal{H}_0} t_j$ of false discoveries. -/
def VCount {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j ∈ H0 μ, testInd t z j

/-- Definitional equality for `VCount`. -/
theorem VCount_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    VCount t μ z = ∑ j ∈ H0 μ, testInd t z j :=
  rfl

/-- The number $S(t) = \sum_{j \in \mathcal{H}_1} t_j$ of true discoveries. -/
def SCount {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j ∈ H1 μ, testInd t z j

/-- Definitional equality for `SCount`. -/
theorem SCount_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    SCount t μ z = ∑ j ∈ H1 μ, testInd t z j :=
  rfl

/-- The total number $R(t) = \sum_{j = 1}^p t_j$ of rejections. -/
def RCount {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, testInd t z j

/-- Definitional equality for `RCount`. -/
theorem RCount_def {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    RCount t z = ∑ j : Fin p, testInd t z j :=
  rfl

/-- The scaled false-discovery count $\bar{V}(t) = V(t) / p$. -/
def VBar {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  VCount t μ z / p

/-- Definitional equality for `VBar`. -/
theorem VBar_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    VBar t μ z = VCount t μ z / p :=
  rfl

/-- The scaled true-discovery count $\bar{S}(t) = S(t) / p$. -/
def SBar {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  SCount t μ z / p

/-- Definitional equality for `SBar`. -/
theorem SBar_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    SBar t μ z = SCount t μ z / p :=
  rfl

/-- The scaled total rejection count $\bar{R}(t) = R(t) / p$. -/
def RBar {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  RCount t z / p

/-- Definitional equality for `RBar`. -/
theorem RBar_def {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    RBar t z = RCount t z / p :=
  rfl

/-- The false discovery proportion $\mathrm{FDP}(t) = V(t) / R(t)$ (with $0 / 0 = 0$). -/
def fdpVal {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if RCount t z = 0 then 0 else VCount t μ z / RCount t z

/-- Definitional equality for `fdpVal`. -/
theorem fdpVal_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    fdpVal t μ z = if RCount t z = 0 then 0 else VCount t μ z / RCount t z :=
  rfl

/-- Total rejections decompose as false discoveries plus true discoveries: `R = V + S`. -/
theorem RCount_eq_VCount_add_SCount {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    RCount t z = VCount t μ z + SCount t μ z := by
  rw [RCount_def, VCount_def, SCount_def, ← Finset.sum_union (disjoint_H0_H1 μ), H0_union_H1]

/-- Scaled total rejections decompose as `RBar = VBar + SBar`. -/
theorem RBar_eq_VBar_add_SBar {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    RBar t z = VBar t μ z + SBar t μ z := by
  rw [RBar_def, VBar_def, SBar_def, RCount_eq_VCount_add_SCount t μ z, add_div]

/-- `VCount` is nonnegative. -/
theorem VCount_nonneg {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ VCount t μ z :=
  Finset.sum_nonneg fun j _ => testInd_nonneg t z j

/-- `VCount` is bounded above by `p0 μ`. -/
theorem VCount_le_p0 {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    VCount t μ z ≤ p0 μ := by
  rw [VCount_def, p0_def]
  calc ∑ j ∈ H0 μ, testInd t z j
      ≤ ∑ _j ∈ H0 μ, (1 : ℝ) := Finset.sum_le_sum fun j _ => testInd_le_one t z j
    _ = #(H0 μ) := by simp

/-- `SCount` is nonnegative. -/
theorem SCount_nonneg {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ SCount t μ z :=
  Finset.sum_nonneg fun j _ => testInd_nonneg t z j

/-- `SCount` is bounded above by `p1 μ`. -/
theorem SCount_le_p1 {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    SCount t μ z ≤ p1 μ := by
  rw [SCount_def, p1_def]
  calc ∑ j ∈ H1 μ, testInd t z j
      ≤ ∑ _j ∈ H1 μ, (1 : ℝ) := Finset.sum_le_sum fun j _ => testInd_le_one t z j
    _ = #(H1 μ) := by simp

/-- `RCount` is nonnegative. -/
theorem RCount_nonneg {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ RCount t z :=
  Finset.sum_nonneg fun j _ => testInd_nonneg t z j

/-- `RCount` is bounded above by `p`. -/
theorem RCount_le_card {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    RCount t z ≤ p := by
  rw [RCount_def]
  calc ∑ j : Fin p, testInd t z j
      ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => testInd_le_one t z j
    _ = p := by simp

/-- `VCount` is bounded above by `RCount`. -/
theorem VCount_le_RCount {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    VCount t μ z ≤ RCount t z := by
  rw [RCount_eq_VCount_add_SCount t μ z]
  linarith [SCount_nonneg t μ z]

/-- `fdpVal` is nonnegative. -/
theorem fdpVal_nonneg {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ fdpVal t μ z := by
  rw [fdpVal_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (VCount_nonneg t μ z) (RCount_nonneg t z)

/-- `fdpVal` is bounded above by `1`. -/
theorem fdpVal_le_one {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    fdpVal t μ z ≤ 1 := by
  rw [fdpVal_def]
  split_ifs with h0
  · norm_num
  · have hpos : 0 < RCount t z := lt_of_le_of_ne (RCount_nonneg t z) (Ne.symm h0)
    exact (div_le_one hpos).mpr (VCount_le_RCount t μ z)

/-- `fdpVal` equals `VBar t μ z / RBar t z` whenever `RBar t z ≠ 0` and `0 < p`. -/
theorem fdpVal_eq_VBar_div_RBar {p : ℕ} (hp : 0 < p) {t : ℝ} {μ z : EuclideanSpace ℝ (Fin p)}
    (hR : RBar t z ≠ 0) :
    fdpVal t μ z = VBar t μ z / RBar t z := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [RBar_def] at hR
  have hRc : RCount t z ≠ 0 := fun h => hR (by simp [h])
  rw [fdpVal_def, ite_eq_right (by intro h; exact absurd h hRc), VBar_def, RBar_def,
    div_div_div_cancel_right₀ hp_ne]

/-- The test indicator `z ↦ testInd t z j` is measurable. -/
@[fun_prop]
theorem measurable_testInd {p : ℕ} (t : ℝ) (j : Fin p) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => testInd t z j := by
  have hproj : Measurable fun z : EuclideanSpace ℝ (Fin p) => |z j| :=
    continuous_abs.measurable.comp (by fun_prop)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const hproj

/-- The rejection set `z ↦ rejSet t z` is measurable. -/
@[fun_prop]
theorem measurable_rejSet {p : ℕ} (t : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => rejSet t z := by
  rw [measurable_finset_iff]
  intro j
  have hproj : Measurable fun z : EuclideanSpace ℝ (Fin p) => |z j| :=
    continuous_abs.measurable.comp (by fun_prop)
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin p) | |zQuantile t| < |z j|} :=
    measurableSet_lt measurable_const hproj
  simpa only [mem_rejSet_iff] using measurableSet_setOfPred.mp hset

/-- The false-discovery count `z ↦ VCount t μ z` is measurable. -/
@[fun_prop]
theorem measurable_VCount {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => VCount t μ z := by
  unfold VCount
  exact Finset.measurable_fun_sum _ fun j _ => measurable_testInd t j

/-- The true-discovery count `z ↦ SCount t μ z` is measurable. -/
@[fun_prop]
theorem measurable_SCount {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => SCount t μ z := by
  unfold SCount
  exact Finset.measurable_fun_sum _ fun j _ => measurable_testInd t j

/-- The total rejection count `z ↦ RCount t z` is measurable. -/
@[fun_prop]
theorem measurable_RCount {p : ℕ} (t : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => RCount t z := by
  unfold RCount
  exact Finset.measurable_fun_sum _ fun j _ => measurable_testInd t j

/-- The scaled false-discovery count `z ↦ VBar t μ z` is measurable. -/
@[fun_prop]
theorem measurable_VBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => VBar t μ z :=
  (measurable_VCount t μ).div_const p

/-- The scaled true-discovery count `z ↦ SBar t μ z` is measurable. -/
@[fun_prop]
theorem measurable_SBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => SBar t μ z :=
  (measurable_SCount t μ).div_const p

/-- The scaled total rejection count `z ↦ RBar t z` is measurable. -/
@[fun_prop]
theorem measurable_RBar {p : ℕ} (t : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => RBar t z :=
  (measurable_RCount t).div_const p

/-- The false discovery proportion `z ↦ fdpVal t μ z` is measurable. -/
@[fun_prop]
theorem measurable_fdpVal {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable fun z : EuclideanSpace ℝ (Fin p) => fdpVal t μ z := by
  unfold fdpVal
  exact Measurable.ite (measurableSet_eq_fun (measurable_RCount t) measurable_const)
    measurable_const ((measurable_VCount t μ).div (measurable_RCount t))

/-- Every test indicator belongs to $L^q(P)$ for every $q \in [1, \infty]$ under a finite measure
`P` whenever `Z` is a.e. measurable. -/
theorem memLp_testInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ) (j : Fin p)
    (q : ℝ≥0∞) :
    MemLp (fun ω => testInd t (Z ω) j) q P :=
  MemLp.of_bound ((measurable_testInd t j).comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => norm_testInd_le_one t (Z ω) j)

/-- Under a probability measure `P` and a.e. measurable `Z`, `VBar t μ (Z ·)` belongs to $L^q(P)$.
-/
theorem memLp_VBar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) (q : ℝ≥0∞) :
    MemLp (fun ω => VBar t μ (Z ω)) q P := by
  refine MemLp.of_bound ((measurable_VBar t μ).comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => ?_)
  have hnn : 0 ≤ VBar t μ (Z ω) := div_nonneg (VCount_nonneg t μ (Z ω)) (Nat.cast_nonneg p)
  rw [Real.norm_of_nonneg hnn]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [VBar_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    rw [VBar_def, div_le_one hp_pos]
    exact (VCount_le_p0 t μ (Z ω)).trans (by exact_mod_cast (p0_add_p1 μ ▸ Nat.le_add_right _ _))

/-- Under a probability measure `P` and a.e. measurable `Z`, `SBar t μ (Z ·)` belongs to $L^q(P)$.
-/
theorem memLp_SBar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) (q : ℝ≥0∞) :
    MemLp (fun ω => SBar t μ (Z ω)) q P := by
  refine MemLp.of_bound ((measurable_SBar t μ).comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => ?_)
  have hnn : 0 ≤ SBar t μ (Z ω) := div_nonneg (SCount_nonneg t μ (Z ω)) (Nat.cast_nonneg p)
  rw [Real.norm_of_nonneg hnn]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [SBar_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    rw [SBar_def, div_le_one hp_pos]
    exact (SCount_le_p1 t μ (Z ω)).trans (by exact_mod_cast (p0_add_p1 μ ▸ Nat.le_add_left _ _))

/-- Under a probability measure `P` and a.e. measurable `Z`, `RBar t (Z ·)` belongs to $L^q(P)$. -/
theorem memLp_RBar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ) (q : ℝ≥0∞) :
    MemLp (fun ω => RBar t (Z ω)) q P := by
  refine MemLp.of_bound ((measurable_RBar t).comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => ?_)
  have hnn : 0 ≤ RBar t (Z ω) := div_nonneg (RCount_nonneg t (Z ω)) (Nat.cast_nonneg p)
  rw [Real.norm_of_nonneg hnn]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [RBar_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    rw [RBar_def, div_le_one hp_pos]
    exact RCount_le_card t (Z ω)

/-- Under a finite measure `P`, `fdpVal t μ (Z ·)` belongs to $L^q(P)$ for all $q$. -/
theorem memLp_fdpVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) (q : ℝ≥0∞) :
    MemLp (fun ω => fdpVal t μ (Z ω)) q P := by
  refine MemLp.of_bound ((measurable_fdpVal t μ).comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => ?_)
  rw [Real.norm_of_nonneg (fdpVal_nonneg t μ (Z ω))]
  exact fdpVal_le_one t μ (Z ω)

/-! #### Bridge to `PaperLib.Statistics.MultipleTesting` -/

/-- The coordinatewise zero-mean null hypothesis family on `EuclideanSpace ℝ (Fin p)` matching
$H_{0j} : \mu_j = 0$. -/
def nullFamily (p : ℕ) (j : Fin p) : Set (Measure (EuclideanSpace ℝ (Fin p))) :=
  {ν | ∫ x, x j ∂ν = 0}

/-- Definitional equality for `nullFamily`. -/
theorem nullFamily_def (p : ℕ) (j : Fin p) :
    nullFamily p j = {ν : Measure (EuclideanSpace ℝ (Fin p)) | ∫ x, x j ∂ν = 0} :=
  rfl

/-- For `multivariateGaussian μ Sigma`, `Statistics.trueNulls (nullFamily p)` equals `H0 μ`. -/
@[simp]
theorem trueNulls_nullFamily_multivariateGaussian {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    Statistics.trueNulls (nullFamily p) (multivariateGaussian μ Sigma) = H0 μ := by
  ext j
  simp [nullFamily_def, TauCeti.Probability.integral_eval_multivariateGaussian]

private theorem VCount_eq_card_rejSet_inter_H0 {p : ℕ} (t : ℝ)
    (μ z : EuclideanSpace ℝ (Fin p)) :
    VCount t μ z = (#(rejSet t z ∩ H0 μ) : ℝ) := by
  rw [VCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  have h1 : ∑ j ∈ H0 μ, testInd t z j =
      ∑ j ∈ H0 μ, if j ∈ rejSet t z then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [testInd_def, mem_rejSet_iff]
  rw [h1, ← Finset.sum_filter, Finset.inter_comm]
  refine Finset.sum_congr ?_ fun _ _ => by simp
  ext j
  simp [Finset.mem_inter]

private theorem RCount_eq_card_rejSet {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    RCount t z = (#(rejSet t z) : ℝ) := by
  rw [RCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  have h1 : ∑ j : Fin p, testInd t z j =
      ∑ j : Fin p, if j ∈ rejSet t z then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [testInd_def, mem_rejSet_iff]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => by simp
  ext j
  simp

/-- Pointwise agreement between `Statistics.fdp` on `rejSet t z` and `fdpVal t μ z`. -/
theorem statistics_fdp_eq_fdpVal {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    Statistics.fdp (nullFamily p) (multivariateGaussian μ Sigma) (rejSet t z) = fdpVal t μ z := by
  rw [Statistics.fdp_def, Statistics.falseDiscoveries_def,
    trueNulls_nullFamily_multivariateGaussian, fdpVal_def,
    ← VCount_eq_card_rejSet_inter_H0 t μ z, RCount_eq_card_rejSet t z]
  by_cases hcard : #(rejSet t z) = 0
  · have hR : RCount t z = 0 := by rw [RCount_eq_card_rejSet t z, hcard, Nat.cast_zero]
    have hV : VCount t μ z = 0 := by
      have h0 : VCount t μ z ≤ 0 := hR ▸ VCount_le_RCount t μ z
      exact le_antisymm h0 (VCount_nonneg t μ z)
    simp [hcard, hV]
  · have hpos : (1 : ℝ) ≤ (#(rejSet t z) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
    have hne : (#(rejSet t z) : ℝ) ≠ 0 := by exact_mod_cast hcard
    rw [max_eq_left hpos, ite_eq_right (by intro h; exact absurd h hne)]

/-- Expectation agreement between `Statistics.fdr` on `rejSet t` and the Gaussian integral of
`fdpVal`. -/
theorem statistics_fdr_eq_integral_fdpVal {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    Statistics.fdr (nullFamily p) (multivariateGaussian μ Sigma) (rejSet t) =
      ∫ z, fdpVal t μ z ∂multivariateGaussian μ Sigma := by
  rw [Statistics.fdr_def]
  exact integral_congr_ae (ae_of_all _ fun z => statistics_fdp_eq_fdpVal t μ Sigma z)

end MultipleTestingSetup

end Papers.arxiv_2207_00926

end
