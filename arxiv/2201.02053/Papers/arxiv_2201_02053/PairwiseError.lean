module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v1), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2201_02053.Equalization
public import Papers.arxiv_2201_02053.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Pairwise Error Probability and Active-Tap Spectral Decomposition

Formalizes Section III-A of Li et al. (`arXiv:2201.02053v1`): the maximum-likelihood (ML)
pairwise error metric expansion under imperfect and perfect channel state information (CSI),
exact Gaussian $Q$-function conditional pairwise error probabilities (PEPs) both in quadratic-form
and direct ML-detector formulations, the active-tap column submatrix and Gram matrix, and unitary
spectral diagonalization of $\|(\mathbf{X} - \hat{\mathbf{X}})\mathbf{g}_{eq}\|^2$.

## Main declarations

- `Papers.arxiv_2201_02053.ml_metric_error_iff`: expansion of the ML pairwise metric difference
  $\|\mathbf{y} - \mathbf{X}\hat{\mathbf{g}}_{eq}\|^2 >
  \|\mathbf{y} - \hat{\mathbf{X}}\hat{\mathbf{g}}_{eq}\|^2$.
- `Papers.arxiv_2201_02053.conditional_pep_imperfect_csi`,
  `Papers.arxiv_2201_02053.conditional_pep_imperfect_csi_ml`: exact closed-form conditional PEP
  under imperfect CSI ($\sigma_e^2 \ge 0$).
- `Papers.arxiv_2201_02053.conditional_pep_perfect_csi`,
  `Papers.arxiv_2201_02053.conditional_pep_perfect_csi_ml`: exact closed-form conditional PEP
  under perfect CSI ($\sigma_e^2 = 0$).
- `Papers.arxiv_2201_02053.activeTapSubmatrix`,
  `Papers.arxiv_2201_02053.activeTapSubmatrix_def`,
  `Papers.arxiv_2201_02053.activeTapSubmatrix_apply`,
  `Papers.arxiv_2201_02053.activeTapGram`,
  `Papers.arxiv_2201_02053.activeTapGram_def`,
  `Papers.arxiv_2201_02053.activeTapGram_isHermitian`,
  `Papers.arxiv_2201_02053.activeTapGram_posSemidef`: active-tap column submatrix and its
  Hermitian positive semidefinite Gram matrix.
- `Papers.arxiv_2201_02053.pairwise_distance_eq_spectral_sum`,
  `Papers.arxiv_2201_02053.equivCIR_pairwise_distance_eq_spectral_sum`: unitary spectral
  diagonalization of the active-tap pairwise squared distance for general embeddings and for
  `equivCIR`.

## Source correspondence

- `CPSC-RIS.tex`, Section III (`L207-L248`), equations
  `(18)`–`(24)` (corresponding to –).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2201_02053

/-! ### Pairwise Error Metric Expansion and Conditional PEP (Section III, eqs. `(18)`–`(22)`) -/

private lemma norm_add_sq_re_star (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star b * a).re := by
  have h1 : ‖a + b‖ ^ 2 = Complex.normSq (a + b) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖a‖ ^ 2 = Complex.normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖b‖ ^ 2 = Complex.normSq b := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, Complex.normSq_add]
  have hre : (a * (starRingEnd ℂ) b).re = (star b * a).re := by
    rw [mul_comm]
    rfl
  linarith

/-- **Pairwise ML Metric Error Equivalence** (`CPSC-RIS.tex`, Section III, eqs. `(18)`–`(20)`):
when `y = cir(x) g_hat + w_bar` and `v = (cir(x) - cir(x_hat)) g_hat`, the ML detector prefers
`x_hat` over `x` if and only if `-‖v‖² - 2 Re{w_barᴴ v} > 0`. -/
theorem ml_metric_error_iff {N : ℕ} [NeZero N] (x x_hat g_hat w_bar : ZMod N → ℂ) :
    let y := Matrix.circulant x *ᵥ g_hat + w_bar
    let v := (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_hat
    mlDetectorObj y x g_hat > mlDetectorObj y x_hat g_hat ↔
      -(∑ i : ZMod N, ‖v i‖ ^ 2) - 2 * ∑ i : ZMod N, (star (w_bar i) * v i).re > 0 := by
  intro y v
  have hx : mlDetectorObj y x g_hat = ∑ i : ZMod N, ‖w_bar i‖ ^ 2 := by
    rw [mlDetectorObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [y]
  have hx_hat : mlDetectorObj y x_hat g_hat =
      (∑ i : ZMod N, ‖v i‖ ^ 2) + (∑ i : ZMod N, ‖w_bar i‖ ^ 2) +
        2 * ∑ i : ZMod N, (star (w_bar i) * v i).re := by
    rw [mlDetectorObj_def]
    have hterm : ∀ i : ZMod N,
        ‖y i - (Matrix.circulant x_hat *ᵥ g_hat) i‖ ^ 2 =
          ‖v i‖ ^ 2 + ‖w_bar i‖ ^ 2 + 2 * (star (w_bar i) * v i).re := by
      intro i
      have hdiff : y i - (Matrix.circulant x_hat *ᵥ g_hat) i = v i + w_bar i := by
        simp only [y, v, Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply]
        ring
      rw [hdiff, norm_add_sq_re_star]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hx, hx_hat]
  constructor <;> intro h <;> linarith

private lemma re_dotProduct_star_symm {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∑ i : ι, (star (a i) * b i).re) = (star b ⬝ᵥ a).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (star (b i) * a i) = star (a i) * b i := by
    rw [star_mul, star_star, mul_comm]
  calc (star (a i) * b i).re
      = (star (star (b i) * a i)).re := by rw [hstar]
    _ = (star (b i) * a i).re := Complex.conj_re _

private lemma star_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℂ) (A : Matrix ι κ ℂ) (g : κ → ℂ) :
    star v ⬝ᵥ (A *ᵥ g) = star (Aᴴ *ᵥ v) ⬝ᵥ g := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma star_dotProduct_smul_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (q : ι → ℂ) :
    (star q ⬝ᵥ ((c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re = c * ∑ i : ι, ‖q i‖ ^ 2 := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : star q ⬝ᵥ q = ((∑ i : ι, ‖q i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_re]

open scoped ComplexOrder in
private lemma hasLaw_re_dotProduct_smul_one {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {w : Ω → ι → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((c : ℂ) • 1)) P)
    (q : ι → ℂ) :
    HasLaw (fun ω ↦ (star q ⬝ᵥ w ω).re)
      (gaussianReal 0
        (NNReal.mk (c * (∑ i : ι, ‖q i‖ ^ 2) / 2)
          (div_nonneg (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_two)))
      P := by
  have hC : ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hc)
  have h := hw.re_dotProduct_properComplexGaussianMeasure hC q
  have hm : (star q ⬝ᵥ (0 : ι → ℂ)).re = 0 := by simp
  have hvar :
      ((star q ⬝ᵥ ((c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re / 2).toNNReal =
        NNReal.mk (c * (∑ i : ι, ‖q i‖ ^ 2) / 2)
          (div_nonneg (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_two) := by
    ext
    rw [star_dotProduct_smul_one_mulVec, Real.coe_toNNReal _ (by positivity)]
    rfl
  rwa [hm, hvar] at h

private lemma prob_neg_sub_two_mul_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {S : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hZ : HasLaw Z (gaussianReal 0 v) P) :
    P.real {ω | -S - 2 * Z ω > 0} =
      ProbabilityTheory.gaussianQ (S / Real.sqrt (4 * (v : ℝ))) := by
  let c₂ : ℝ≥0 := NNReal.mk ((-2 : ℝ) ^ 2) (sq_nonneg _)
  let varV : ℝ≥0 := c₂ * v
  let V : Ω → ℝ := fun ω ↦ -S + (-2) * Z ω
  have hV_law : HasLaw V (gaussianReal (-S) varV) P := by
    have hm_aff : Measurable fun z : ℝ ↦ -S + (-2) * z :=
      measurable_const.add (measurable_const.mul measurable_id)
    have hmap : HasLaw (fun ω ↦ -S + (-2) * Z ω)
        ((gaussianReal 0 v).map (fun z : ℝ ↦ -S + (-2) * z)) P :=
      (ProbabilityTheory.hasLaw_map hm_aff.aemeasurable).fun_comp hZ
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero] at hmap
    exact hmap
  have hset : {ω | -S - 2 * Z ω > 0} = V ⁻¹' Set.Ioi 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, gt_iff_lt, V]
    constructor <;> intro h <;> linarith
  have hvarV_val : (varV : ℝ) = 4 * (v : ℝ) := by
    change ((-2 : ℝ) ^ 2) * (v : ℝ) = _
    ring
  have hvarV_ne : varV ≠ 0 := by
    intro h0
    have hval0 : (varV : ℝ) = 0 := congr_arg NNReal.toReal h0
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    linarith [hvarV_val]
  rw [hset, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hV_law.aemeasurable measurableSet_Ioi, hV_law.map_eq]
  change (gaussianReal (-S) varV).real (Set.Ioi 0) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (-S) hvarV_ne 0,
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  rw [sub_zero, neg_div, hvarV_val]

private lemma sum_norm_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : ι, ‖v i‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hle : ‖v i₀‖ ^ 2 ≤ ∑ i : ι, ‖v i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖v i‖)) (Finset.mem_univ i₀)
  have hpos : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  linarith

/-- **Conditional PEP with Imperfect CSI** (`CPSC-RIS.tex`, Section III, eqs. `(20)`–`(21)`):
for independent circularly symmetric complex Gaussian noise `w ~ CN(0, N_0 I)` (`0 < N_0`) and
channel estimation error `g_e ~ CN(0, σ_e² I)` (`0 ≤ σ_e²`), and nonzero codeword difference
`v = (cir(x) - cir(x_hat)) g_hat ≠ 0`, the conditional pairwise error probability is
`Q(‖v‖² / √(2 N_0 ‖v‖² + 2 σ_e² ‖Xᴴ v‖²))`. -/
theorem conditional_pep_imperfect_csi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (x x_hat g_hat : ZMod N → ℂ)
    {w g_e : Ω → ZMod N → ℂ} {N_0 σ_e_sq : ℝ}
    (hN_0 : 0 < N_0) (hσ : 0 ≤ σ_e_sq)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P)
    (hge : HasLaw g_e
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_e_sq : ℂ) • 1)) P)
    (hindep : IndepFun w g_e P)
    (hv : (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_hat ≠ 0) :
    let v := (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_hat
    P.real {ω | -(∑ i : ZMod N, ‖v i‖ ^ 2) -
      2 * ∑ i : ZMod N, (star ((-Matrix.circulant x *ᵥ g_e ω + w ω) i) * v i).re > 0} =
      ProbabilityTheory.gaussianQ
        ((∑ i : ZMod N, ‖v i‖ ^ 2) /
          Real.sqrt (2 * N_0 * (∑ i : ZMod N, ‖v i‖ ^ 2) +
            2 * σ_e_sq * (∑ i : ZMod N, ‖((Matrix.circulant x)ᴴ *ᵥ v) i‖ ^ 2))) := by
  intro v
  let u : ZMod N → ℂ := -((Matrix.circulant x)ᴴ *ᵥ v)
  let Z₁ : Ω → ℝ := fun ω ↦ (star v ⬝ᵥ w ω).re
  let Z₂ : Ω → ℝ := fun ω ↦ (star u ⬝ᵥ g_e ω).re
  let S : ℝ := ∑ i : ZMod N, ‖v i‖ ^ 2
  let var₁ : ℝ≥0 := NNReal.mk (N_0 * S / 2) (by positivity)
  let var₂ : ℝ≥0 := NNReal.mk (σ_e_sq * (∑ i : ZMod N, ‖u i‖ ^ 2) / 2) (by positivity)
  have hZ₁_law : HasLaw Z₁ (gaussianReal 0 var₁) P := hasLaw_re_dotProduct_smul_one hN_0.le hw v
  have hZ₂_law : HasLaw Z₂ (gaussianReal 0 var₂) P := hasLaw_re_dotProduct_smul_one hσ hge u
  have hZ_indep : IndepFun Z₁ Z₂ P :=
    hindep.comp (by fun_prop : Measurable fun z : ZMod N → ℂ ↦ (star v ⬝ᵥ z).re)
      (by fun_prop : Measurable fun z : ZMod N → ℂ ↦ (star u ⬝ᵥ z).re)
  have hsum_law := gaussianReal_add_gaussianReal_of_indepFun hZ_indep hZ₁_law hZ₂_law
  rw [zero_add] at hsum_law
  have hsum_hasLaw : HasLaw (fun ω ↦ Z₁ ω + Z₂ ω) (gaussianReal 0 (var₁ + var₂)) P :=
    { aemeasurable := hZ₁_law.aemeasurable.add hZ₂_law.aemeasurable, map_eq := hsum_law }
  have hS_pos : 0 < S := sum_norm_sq_pos_of_ne_zero hv
  have hnorm_u : (∑ i : ZMod N, ‖u i‖ ^ 2) =
      ∑ i : ZMod N, ‖((Matrix.circulant x)ᴴ *ᵥ v) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [u]
  have hvar_ne : var₁ + var₂ ≠ 0 :=
    ne_of_gt (NNReal.coe_pos.mp (by
      rw [NNReal.coe_add]
      dsimp only [var₁, var₂]
      rw [NNReal.coe_mk, NNReal.coe_mk]
      positivity))
  have hset :
      {ω | -(∑ i : ZMod N, ‖v i‖ ^ 2) -
        2 * ∑ i : ZMod N, (star ((-Matrix.circulant x *ᵥ g_e ω + w ω) i) * v i).re > 0} =
        {ω | -S - 2 * (Z₁ ω + Z₂ ω) > 0} := by
    ext ω
    have hdot :
        (∑ i : ZMod N, (star ((-Matrix.circulant x *ᵥ g_e ω + w ω) i) * v i).re) =
          Z₁ ω + Z₂ ω := by
      rw [re_dotProduct_star_symm, dotProduct_add, Complex.add_re, add_comm]
      congr 1
      have hneg : star v ⬝ᵥ (-Matrix.circulant x *ᵥ g_e ω) = star u ⬝ᵥ g_e ω := by
        rw [star_dotProduct_mulVec]
        congr 1; ext i; simp [u, Matrix.conjTranspose_neg, Matrix.neg_mulVec]
      rw [hneg]
    simp only [Set.mem_ofPred_eq, hdot, S]
  rw [hset, prob_neg_sub_two_mul_pos hvar_ne hsum_hasLaw]
  congr 2
  congr 1
  rw [NNReal.coe_add]
  dsimp only [var₁, var₂, S]
  rw [NNReal.coe_mk, NNReal.coe_mk, hnorm_u]
  ring

/-- **Conditional PEP with Imperfect CSI (ML Detector Event)** (`CPSC-RIS.tex`, eqs. `(18)`–`(21)`):
for independent noise `w ~ CN(0, N_0 I)` and estimation error `g_e ~ CN(0, σ_e² I)` with true CIR
`g_eq = g_hat - g_e`, the probability that the ML detector prefers `x_hat` over `x` equals the
closed-form Gaussian tail probability of `conditional_pep_imperfect_csi`. -/
theorem conditional_pep_imperfect_csi_ml {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (x x_hat g_hat : ZMod N → ℂ)
    {w g_e : Ω → ZMod N → ℂ} {N_0 σ_e_sq : ℝ}
    (hN_0 : 0 < N_0) (hσ : 0 ≤ σ_e_sq)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P)
    (hge : HasLaw g_e
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_e_sq : ℂ) • 1)) P)
    (hindep : IndepFun w g_e P)
    (hv : (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_hat ≠ 0) :
    let v := (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_hat
    P.real {ω |
      mlDetectorObj (Matrix.circulant x *ᵥ (g_hat - g_e ω) + w ω) x g_hat >
      mlDetectorObj (Matrix.circulant x *ᵥ (g_hat - g_e ω) + w ω) x_hat g_hat} =
      ProbabilityTheory.gaussianQ
        ((∑ i : ZMod N, ‖v i‖ ^ 2) /
          Real.sqrt (2 * N_0 * (∑ i : ZMod N, ‖v i‖ ^ 2) +
            2 * σ_e_sq * (∑ i : ZMod N, ‖((Matrix.circulant x)ᴴ *ᵥ v) i‖ ^ 2))) := by
  intro v
  have hset :
      {ω |
        mlDetectorObj (Matrix.circulant x *ᵥ (g_hat - g_e ω) + w ω) x g_hat >
        mlDetectorObj (Matrix.circulant x *ᵥ (g_hat - g_e ω) + w ω) x_hat g_hat} =
      {ω | -(∑ i : ZMod N, ‖v i‖ ^ 2) -
        2 * ∑ i : ZMod N, (star ((-Matrix.circulant x *ᵥ g_e ω + w ω) i) * v i).re > 0} := by
    ext ω
    have hy :
        Matrix.circulant x *ᵥ (g_hat - g_e ω) + w ω =
          Matrix.circulant x *ᵥ g_hat + (-Matrix.circulant x *ᵥ g_e ω + w ω) := by
      rw [Matrix.mulVec_sub, Matrix.neg_mulVec, sub_eq_add_neg, add_assoc]
    simp only [Set.mem_ofPred_eq, hy]
    exact ml_metric_error_iff x x_hat g_hat (-Matrix.circulant x *ᵥ g_e ω + w ω)
  rw [hset]
  exact conditional_pep_imperfect_csi x x_hat g_hat hN_0 hσ hw hge hindep hv

/-- **Conditional PEP with Perfect CSI** (`CPSC-RIS.tex`, Section III, eq. `(22)`):
when channel estimation is error-free (`σ_e² = 0`, `g_hat = g_eq`) and
`v = (cir(x) - cir(x_hat)) g_eq ≠ 0`, the conditional pairwise error probability simplifies to
`Q(√(‖(X - X_hat) g_eq‖² / (2 N_0)))`. -/
theorem conditional_pep_perfect_csi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (x x_hat g_eq : ZMod N → ℂ)
    {w : Ω → ZMod N → ℂ} {N_0 : ℝ}
    (hN_0 : 0 < N_0)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P)
    (hv : (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq ≠ 0) :
    let v := (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq
    P.real {ω | -(∑ i : ZMod N, ‖v i‖ ^ 2) - 2 * ∑ i : ZMod N, (star (w ω i) * v i).re > 0} =
      ProbabilityTheory.gaussianQ (Real.sqrt ((∑ i : ZMod N, ‖v i‖ ^ 2) / (2 * N_0))) := by
  intro v
  let Z : Ω → ℝ := fun ω ↦ (star v ⬝ᵥ w ω).re
  let S : ℝ := ∑ i : ZMod N, ‖v i‖ ^ 2
  have hS_pos : 0 < S := sum_norm_sq_pos_of_ne_zero hv
  have hZ_law := hasLaw_re_dotProduct_smul_one hN_0.le hw v
  have hvar_ne : NNReal.mk (N_0 * S / 2) (by positivity) ≠ 0 :=
    ne_of_gt (NNReal.coe_pos.mp (by rw [NNReal.coe_mk]; positivity))
  have hset :
      {ω | -(∑ i : ZMod N, ‖v i‖ ^ 2) - 2 * ∑ i : ZMod N, (star (w ω i) * v i).re > 0} =
        {ω | -S - 2 * Z ω > 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, re_dotProduct_star_symm, Z, S]
  rw [hset, prob_neg_sub_two_mul_pos hvar_ne hZ_law]
  congr 1
  simp only [NNReal.coe_mk]
  have hnonneg_l : 0 ≤ S / Real.sqrt (4 * (N_0 * S / 2)) := by positivity
  have hnonneg_r : 0 ≤ Real.sqrt (S / (2 * N_0)) := Real.sqrt_nonneg _
  rw [← sq_eq_sq₀ hnonneg_l hnonneg_r, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hN_ne : (2 * N_0) ≠ 0 := by positivity
  field_simp [hS_ne, hN_ne]
  ring

/-- **Conditional PEP with Perfect CSI (ML Detector Event)** (`CPSC-RIS.tex`, eqs. `(18)`, `(22)`):
when `g_hat = g_eq`, the probability that the ML detector selects `x_hat` over `x` equals
`Q(√(‖(X - X_hat) g_eq‖² / (2 N_0)))`. -/
theorem conditional_pep_perfect_csi_ml {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (x x_hat g_eq : ZMod N → ℂ)
    {w : Ω → ZMod N → ℂ} {N_0 : ℝ}
    (hN_0 : 0 < N_0)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P)
    (hv : (Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq ≠ 0) :
    P.real {ω |
      mlDetectorObj (Matrix.circulant x *ᵥ g_eq + w ω) x g_eq >
      mlDetectorObj (Matrix.circulant x *ᵥ g_eq + w ω) x_hat g_eq} =
      ProbabilityTheory.gaussianQ
        (Real.sqrt
          ((∑ i : ZMod N,
            ‖((Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq) i‖ ^ 2) / (2 * N_0))) := by
  have hset :
      {ω |
        mlDetectorObj (Matrix.circulant x *ᵥ g_eq + w ω) x g_eq >
        mlDetectorObj (Matrix.circulant x *ᵥ g_eq + w ω) x_hat g_eq} =
      {ω | -(∑ i : ZMod N,
          ‖((Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq) i‖ ^ 2) -
        2 * ∑ i : ZMod N,
          (star (w ω i) * ((Matrix.circulant x - Matrix.circulant x_hat) *ᵥ g_eq) i).re > 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ml_metric_error_iff x x_hat g_eq (w ω)
  rw [hset]
  exact conditional_pep_perfect_csi x x_hat g_eq hN_0 hw hv

/-! ### Active-Tap Submatrix and Spectral Decomposition (Section III, eqs. `(23)`–`(24)`) -/

/-- Submatrix `E_{[L_s]}` formed by selecting the `L_s` columns indexed by an active-tap embedding
`ι : Fin L_s ↪ ZMod N` (`CPSC-RIS.tex`, eq. `(23)`). -/
def activeTapSubmatrix {N L_s : ℕ} (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) : Matrix (ZMod N) (Fin L_s) ℂ :=
  Matrix.of fun i l ↦ E i (ι l)

theorem activeTapSubmatrix_def {N L_s : ℕ} (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) :
    activeTapSubmatrix E ι = Matrix.of fun i l ↦ E i (ι l) := by rfl

@[simp]
theorem activeTapSubmatrix_apply {N L_s : ℕ} (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) (i : ZMod N) (l : Fin L_s) :
    activeTapSubmatrix E ι i l = E i (ι l) := by rfl

/-- Hermitian positive semidefinite active-tap Gram matrix `A = E_{[L_s]}ᴴ * E_{[L_s]}`
(`CPSC-RIS.tex`, eq. `(23)`). -/
def activeTapGram {N L_s : ℕ} [NeZero N] (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) : Matrix (Fin L_s) (Fin L_s) ℂ :=
  (activeTapSubmatrix E ι)ᴴ * activeTapSubmatrix E ι

theorem activeTapGram_def {N L_s : ℕ} [NeZero N] (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) :
    activeTapGram E ι = (activeTapSubmatrix E ι)ᴴ * activeTapSubmatrix E ι := by rfl

theorem activeTapGram_isHermitian {N L_s : ℕ} [NeZero N] (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) : (activeTapGram E ι).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (activeTapSubmatrix E ι)

section
open scoped ComplexOrder

/-- The active-tap Gram matrix `activeTapGram E ι` is positive semidefinite (`CPSC-RIS.tex`,
eq. `(23)`). -/
theorem activeTapGram_posSemidef {N L_s : ℕ} [NeZero N] (E : Matrix (ZMod N) (ZMod N) ℂ)
    (ι : Fin L_s ↪ ZMod N) : (activeTapGram E ι).PosSemidef := by
  rw [activeTapGram_def]
  exact Matrix.posSemidef_conjTranspose_mul_self (activeTapSubmatrix E ι)

end

/-- **Spectral Diagonalization of the Pairwise Euclidean Distance** (`CPSC-RIS.tex`, eq. `(23)`):
for the active-tap Gram matrix `A = activeTapGram E ι`, there exist a unitary matrix
`U : Matrix (Fin L_s) (Fin L_s) ℂ` and nonnegative eigenvalues `d : Fin L_s → ℝ` (independent of
the channel vector) such that `A = Uᴴ * diag(d) * U` and, for every active tap vector `g_eq'`
with zero-padded support `g_eq` on `ι`,
`∑ i, ‖(E *ᵥ g_eq) i‖² = ∑ l, d l * ‖(U *ᵥ g_eq') l‖²`. -/
theorem pairwise_distance_eq_spectral_sum {N L_s : ℕ} [NeZero N]
    (E : Matrix (ZMod N) (ZMod N) ℂ) (ι : Fin L_s ↪ ZMod N) :
    ∃ (U : Matrix (Fin L_s) (Fin L_s) ℂ) (d : Fin L_s → ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      (∀ l : Fin L_s, 0 ≤ d l) ∧
      activeTapGram E ι = Uᴴ * Matrix.diagonal (fun l ↦ (d l : ℂ)) * U ∧
      ∀ g_eq' : Fin L_s → ℂ,
        let g_eq : ZMod N → ℂ := fun n ↦
          if h : ∃ l : Fin L_s, ι l = n then g_eq' (Classical.choose h) else 0
        ∑ i : ZMod N, ‖(E *ᵥ g_eq) i‖ ^ 2 = ∑ l : Fin L_s, d l * ‖(U *ᵥ g_eq') l‖ ^ 2 := by
  let E_sub := activeTapSubmatrix E ι
  let A := activeTapGram E ι
  have hA : A.IsHermitian := activeTapGram_isHermitian E ι
  let W : Matrix (Fin L_s) (Fin L_s) ℂ := (hA.eigenvectorUnitary : Matrix (Fin L_s) (Fin L_s) ℂ)
  let U : Matrix (Fin L_s) (Fin L_s) ℂ := Wᴴ
  let d : Fin L_s → ℝ := hA.eigenvalues
  have hU_unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [U]; rw [Matrix.conjTranspose_conjTranspose]
      exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
    · dsimp only [U]; rw [Matrix.conjTranspose_conjTranspose]
      exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd_nonneg : ∀ l : Fin L_s, 0 ≤ d l := by
    intro l
    have h_eq : hA = Matrix.isHermitian_conjTranspose_mul_self E_sub := rfl
    dsimp only [d]
    rw [h_eq]
    exact Matrix.eigenvalues_conjTranspose_mul_self_nonneg E_sub l
  have hA_spec : A = Uᴴ * Matrix.diagonal (fun l ↦ (d l : ℂ)) * U := by
    rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change W * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Wᴴ =
      Uᴴ * Matrix.diagonal (fun l ↦ (d l : ℂ)) * U
    have hUW : Uᴴ = W := by dsimp only [U]; rw [Matrix.conjTranspose_conjTranspose]
    rw [hUW]
    rfl
  refine ⟨U, d, hU_unitary, hd_nonneg, hA_spec, ?_⟩
  intro g_eq' g_eq
  have hmul : E *ᵥ g_eq = activeTapSubmatrix E ι *ᵥ g_eq' := by
    ext i
    simp only [Matrix.mulVec, dotProduct, activeTapSubmatrix_apply]
    have hsum_img :
        (∑ n : ZMod N, E i n * g_eq n) =
          ∑ n ∈ Finset.univ.image ι, E i n * g_eq n := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_).symm
      have hnot : ¬ ∃ l : Fin L_s, ι l = n := by
        rintro ⟨l, rfl⟩
        exact hn (Finset.mem_image_of_mem ι (Finset.mem_univ l))
      simp [g_eq, hnot]
    rw [hsum_img, Finset.sum_image (fun a _ b _ hab ↦ ι.injective hab)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hex : ∃ l' : Fin L_s, ι l' = ι l := ⟨l, rfl⟩
    have hchoose : Classical.choose hex = l := ι.injective (Classical.choose_spec hex)
    dsimp only [g_eq]
    rw [dite_eq_left_of_eq_true (eq_true hex), hchoose]
  rw [hmul]
  apply Complex.ofReal_injective
  have hlhs :
      ((∑ i : ZMod N, ‖(E_sub *ᵥ g_eq') i‖ ^ 2 : ℝ) : ℂ) =
        star g_eq' ⬝ᵥ (A *ᵥ g_eq') := by
    have hdot :
        ((∑ i : ZMod N, ‖(E_sub *ᵥ g_eq') i‖ ^ 2 : ℝ) : ℂ) =
          star (E_sub *ᵥ g_eq') ⬝ᵥ (E_sub *ᵥ g_eq') := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdot, star_dotProduct_mulVec]
    have hA_eq : A = E_subᴴ * E_sub := rfl
    rw [hA_eq, Matrix.mulVec_mulVec]
    have hsym : ∀ v u : Fin L_s → ℂ, star (A *ᵥ v) ⬝ᵥ u = star v ⬝ᵥ (A *ᵥ u) := by
      intro v u
      have h := star_dotProduct_mulVec v A u
      rw [hA.eq] at h
      exact h.symm
    exact hsym g_eq' g_eq'
  have hrhs :
      ((∑ l : Fin L_s, d l * ‖(U *ᵥ g_eq') l‖ ^ 2 : ℝ) : ℂ) =
        star (U *ᵥ g_eq') ⬝ᵥ (Matrix.diagonal (fun l ↦ (d l : ℂ)) *ᵥ (U *ᵥ g_eq')) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnorm : ((‖(U *ᵥ g_eq') l‖ ^ 2 : ℝ) : ℂ) =
        star ((U *ᵥ g_eq') l) * (U *ᵥ g_eq') l := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    ring
  rw [hlhs, hrhs, hA_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]

/-- **Spectral Diagonalization for the Equivalent CIR `equivCIR`** (`CPSC-RIS.tex`, eqs. `(8)`,
`(23)`): under the cyclic delay guard constraints `L_tap r ≤ Δ` and `(R + 1) * Δ ≤ N`, there
exist a channel-independent unitary matrix `U` and nonnegative eigenvalues `d` diagonalizing
`activeTapGram E (activeTapEmbed N R Δ hL hN)` such that, for every multipath channel `g`, the
pairwise squared distance `∑ i, ‖(E *ᵥ equivCIR N R Δ g) i‖²` equals
`∑ l, d l * ‖(U *ᵥ packedCIR g) l‖²`. -/
theorem equivCIR_pairwise_distance_eq_spectral_sum {N R Δ : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ}
    (hL : ∀ r : Fin (R + 1), L_tap r ≤ Δ) (hN : (R + 1) * Δ ≤ N)
    (E : Matrix (ZMod N) (ZMod N) ℂ) :
    let L_s := totalChannelTaps L_tap
    ∃ (U : Matrix (Fin L_s) (Fin L_s) ℂ) (d : Fin L_s → ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      (∀ l : Fin L_s, 0 ≤ d l) ∧
      activeTapGram E (activeTapEmbed N R Δ hL hN) =
        Uᴴ * Matrix.diagonal (fun l ↦ (d l : ℂ)) * U ∧
      ∀ g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ,
        ∑ i : ZMod N, ‖(E *ᵥ equivCIR N R Δ g) i‖ ^ 2 =
          ∑ l : Fin L_s, d l * ‖(U *ᵥ packedCIR g) l‖ ^ 2 := by
  intro L_s
  obtain ⟨U, d, hU, hd, hspec, hdist⟩ :=
    pairwise_distance_eq_spectral_sum E (activeTapEmbed N R Δ hL hN)
  refine ⟨U, d, hU, hd, hspec, fun g ↦ ?_⟩
  have heq : equivCIR N R Δ g = fun n ↦
      if h : ∃ k : Fin L_s, activeTapEmbed N R Δ hL hN k = n then
        packedCIR g (Classical.choose h)
      else 0 :=
    funext (equivCIR_eq_packedCIR hL hN g)
  rw [heq]
  exact hdist (packedCIR g)

end Papers.arxiv_2201_02053

end
