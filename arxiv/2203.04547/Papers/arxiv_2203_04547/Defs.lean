module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Cell-Free Distributed Massive MIMO System Definitions and Canonical Carriers

Core definitions, canonical complex Gaussian probability spaces, block-diagonal large-scale
fading covariance matrices, LMMSE variance parameters, and standing system hypotheses for
joint unicast and multigroup multicast transmission in cell-free distributed massive MIMO
systems (`arXiv:2203.04547v1`, Sections II--IV).

## Main declarations

* `Papers.arxiv_2203_04547.PrecodingScheme`: enumeration `{mrt, zf, mmse}` of precoding schemes.
* `Papers.arxiv_2203_04547.sqNorm₂`, `Papers.arxiv_2203_04547.sqNorm₂_def`,
  `Papers.arxiv_2203_04547.sqNorm₂_nonneg`: squared Euclidean `ℓ₂` norm `∑ i, ‖z i‖ ^ 2` on
  `ι → ℂ` and basic API.
* `Papers.arxiv_2203_04547.rauOf`, `Papers.arxiv_2203_04547.antennaCov`,
  `Papers.arxiv_2203_04547.antennaSqrt`: block-diagonal `NL × NL` fading covariance matrices
  `diag(d) ⊗ I_L` and their square roots.
* `Papers.arxiv_2203_04547.UplinkSampleSpace`, `Papers.arxiv_2203_04547.uplinkMeasure`:
  canonical joint product probability space for fast fading and uplink AWGN.
* `Papers.arxiv_2203_04547.lambdaCoeff`, `Papers.arxiv_2203_04547.xiCoeff`,
  `Papers.arxiv_2203_04547.muCoeff`, `Papers.arxiv_2203_04547.kappaCoeff`,
  `Papers.arxiv_2203_04547.thetaSum`, `Papers.arxiv_2203_04547.upsilonSum`,
  `Papers.arxiv_2203_04547.zetaSum`: LMMSE variance parameters from Section II--IV.
* `Papers.arxiv_2203_04547.StandingHypotheses`: joint admissibility assumptions on dimensions,
  positive large-scale fading, positive powers and noise variances, and pilot lengths.

## Source correspondence

* `JUAM.tex` Section II.A--C,
  Section III.A, Section IV.

## Formalization Notes

* In `JUAM.tex:524`, the denominator of `\mu_{n,m}` writes
  `q_{\mathrm{ul},m,k}` as a typographical slip for the summation variable `q_{\mathrm{ul},m,j}`;
  `muCoeff` uses the intended summation index `j`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2203_04547

/-- Linear precoding schemes analyzed in `JUAM.tex` Sections III--IV (`MRT`, `ZF`, `MMSE`). -/
inductive PrecodingScheme : Type
  | mrt
  | zf
  | mmse
  deriving DecidableEq, Repr

/-! ### 1. Euclidean Squared Norm and Block-Diagonal Antenna Covariance -/

/-- Squared complex Euclidean `ℓ₂` norm `∑ i, ‖z i‖ ^ 2` on `ι → ℂ` (distinct from the default
supremum norm on `Pi`). -/
@[expose] noncomputable def sqNorm₂ {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖z i‖ ^ 2

lemma sqNorm₂_def {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    sqNorm₂ z = ∑ i : ι, ‖z i‖ ^ 2 := rfl

@[simp]
lemma sqNorm₂_zero {ι : Type*} [Fintype ι] :
    sqNorm₂ (0 : ι → ℂ) = 0 := by
  simp [sqNorm₂]

theorem sqNorm₂_nonneg {ι : Type*} [Fintype ι] (z : ι → ℂ) : 0 ≤ sqNorm₂ z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sqNorm₂_eq_zero_iff {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    sqNorm₂ z = 0 ↔ z = 0 := by
  rw [sqNorm₂_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

@[simp]
theorem sqNorm₂_smul {ι : Type*} [Fintype ι] (c : ℂ) (z : ι → ℂ) :
    sqNorm₂ (c • z) = ‖c‖ ^ 2 * sqNorm₂ z := by
  simp [sqNorm₂, mul_pow, Finset.mul_sum]

@[simp]
theorem sqNorm₂_star {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    sqNorm₂ (star z) = sqNorm₂ z := by
  simp [sqNorm₂]

theorem sqNorm₂_eq_re_dotProduct {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    sqNorm₂ z = (star z ⬝ᵥ z).re := by
  simp only [sqNorm₂, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
  simp

theorem ofReal_sqNorm₂ {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (sqNorm₂ z : ℂ) = star z ⬝ᵥ z := by
  have him : (star z ⬝ᵥ z).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj]
    simp
  apply Complex.ext
  · exact sqNorm₂_eq_re_dotProduct z
  · exact him.symm

@[fun_prop]
theorem continuous_sqNorm₂ {ι : Type*} [Fintype ι] :
    Continuous (sqNorm₂ (ι := ι)) := by
  unfold sqNorm₂
  fun_prop

@[fun_prop]
theorem measurable_sqNorm₂ {ι : Type*} [Fintype ι] :
    Measurable (sqNorm₂ (ι := ι)) :=
  (continuous_sqNorm₂ (ι := ι)).measurable

/-- Cauchy-Schwarz inequality in `ℓ₂` for `star x ⬝ᵥ y` on `ι → ℂ`. -/
theorem norm_dotProduct_sq_le_sqNorm₂ {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ sqNorm₂ x * sqNorm₂ y := by
  let ex : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let ey : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have hinner : ‖⟪ex, ey⟫_ℂ‖ = ‖star x ⬝ᵥ y‖ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnx : ‖ex‖ ^ 2 = sqNorm₂ x := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hny : ‖ey‖ ^ 2 = sqNorm₂ y := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [← hinner, ← hnx, ← hny, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ex ey) 2

/-- RAU index `n ∈ Fin N` associated with global antenna index `i ∈ Fin (N * L)` under
`finProdFinEquiv : Fin N × Fin L ≃ Fin (N * L)`. -/
@[expose] def rauOf (N L : ℕ) (i : Fin (N * L)) : Fin N :=
  (finProdFinEquiv.symm i).1

lemma rauOf_def (N L : ℕ) (i : Fin (N * L)) :
    rauOf N L i = (finProdFinEquiv.symm i).1 := rfl

@[simp]
lemma rauOf_finProdFinEquiv (N L : ℕ) (n : Fin N) (l : Fin L) :
    rauOf N L (finProdFinEquiv (n, l)) = n := by
  simp [rauOf]

/-- Local antenna index `l ∈ Fin L` associated with global antenna index `i ∈ Fin (N * L)`. -/
@[expose] def antOf (N L : ℕ) (i : Fin (N * L)) : Fin L :=
  (finProdFinEquiv.symm i).2

@[simp]
lemma antOf_finProdFinEquiv (N L : ℕ) (n : Fin N) (l : Fin L) :
    antOf N L (finProdFinEquiv (n, l)) = l := by
  simp [antOf]

/-- Block-diagonal `NL × NL` covariance matrix `diag(d) ⊗ I_L` (`JUAM.tex` Eqs. (1)--(2)). -/
@[expose] noncomputable def antennaCov (N L : ℕ) (d : Fin N → ℝ) :
    Matrix (Fin (N * L)) (Fin (N * L)) ℂ :=
  Matrix.diagonal fun i ↦ (d (rauOf N L i) : ℂ)

lemma antennaCov_def (N L : ℕ) (d : Fin N → ℝ) :
    antennaCov N L d = Matrix.diagonal fun i ↦ (d (rauOf N L i) : ℂ) := rfl

@[simp]
lemma antennaCov_apply_same (N L : ℕ) (d : Fin N → ℝ) (i : Fin (N * L)) :
    antennaCov N L d i i = (d (rauOf N L i) : ℂ) := by
  simp [antennaCov]

@[simp]
lemma antennaCov_apply_ne (N L : ℕ) (d : Fin N → ℝ) {i j : Fin (N * L)} (hij : i ≠ j) :
    antennaCov N L d i j = 0 := by
  simp [antennaCov, hij]

/-- Identification of `antennaCov N L d` with the Kronecker product
`diag(d) ⊗ₖ I_L` via `finProdFinEquiv`. -/
theorem antennaCov_submatrix_finProdFinEquiv (N L : ℕ) (d : Fin N → ℝ) :
    (antennaCov N L d).submatrix finProdFinEquiv finProdFinEquiv =
      (Matrix.diagonal fun n : Fin N ↦ (d n : ℂ)) ⊗ₖ (1 : Matrix (Fin L) (Fin L) ℂ) := by
  ext ⟨n₁, l₁⟩ ⟨n₂, l₂⟩
  by_cases hn : n₁ = n₂ <;> by_cases hl : l₁ = l₂
  · subst hn; subst hl
    simp [antennaCov, Matrix.kroneckerMap_apply]
  · simp [antennaCov, Matrix.kroneckerMap_apply, hn, hl]
  · simp [antennaCov, Matrix.kroneckerMap_apply, hn, hl]
  · simp [antennaCov, Matrix.kroneckerMap_apply, hn, hl]

/-- Hermitian square root `diag(√d) ⊗ I_L` of `antennaCov N L d`. -/
@[expose] noncomputable def antennaSqrt (N L : ℕ) (d : Fin N → ℝ) :
    Matrix (Fin (N * L)) (Fin (N * L)) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (d (rauOf N L i)) : ℂ)

lemma antennaSqrt_def (N L : ℕ) (d : Fin N → ℝ) :
    antennaSqrt N L d = Matrix.diagonal fun i ↦ (Real.sqrt (d (rauOf N L i)) : ℂ) := rfl

@[simp]
theorem antennaSqrt_conjTranspose (N L : ℕ) (d : Fin N → ℝ) :
    (antennaSqrt N L d)ᴴ = antennaSqrt N L d := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [antennaSqrt]
  · simp [antennaSqrt, hij, Ne.symm hij]

@[simp]
theorem antennaSqrt_mul_self (N L : ℕ) {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n) :
    antennaSqrt N L d * antennaSqrt N L d = antennaCov N L d := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [antennaSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, antennaCov]
    exact_mod_cast Real.mul_self_sqrt (hd (rauOf N L i))
  · simp [antennaSqrt, antennaCov, hij]

theorem antennaSqrt_mul_conjTranspose (N L : ℕ) {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n) :
    antennaSqrt N L d * (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) * (antennaSqrt N L d)ᴴ =
      antennaCov N L d := by
  rw [Matrix.mul_one, antennaSqrt_conjTranspose, antennaSqrt_mul_self N L hd]

theorem posSemidef_antennaCov (N L : ℕ) {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n) :
    (antennaCov N L d).PosSemidef := by
  have heq : antennaCov N L d = (antennaSqrt N L d)ᴴ * antennaSqrt N L d := by
    rw [antennaSqrt_conjTranspose, antennaSqrt_mul_self N L hd]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem posDef_antennaCov (N L : ℕ) {d : Fin N → ℝ} (hd : ∀ n, 0 < d n) :
    (antennaCov N L d).PosDef := by
  rw [antennaCov, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast hd (rauOf N L i)

@[simp]
theorem trace_antennaCov (N L : ℕ) (d : Fin N → ℝ) :
    (antennaCov N L d).trace = ((L : ℂ) * ∑ n : Fin N, (d n : ℂ)) := by
  rw [Matrix.trace]
  simp only [antennaCov_apply_same, Matrix.diag_apply]
  have hsum :
      (∑ i : Fin (N * L), (d (rauOf N L i) : ℂ)) =
        ∑ p : Fin N × Fin L, (d p.1 : ℂ) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
    mul_comm]

theorem trace_antennaCov_mul (N L : ℕ) (d₁ d₂ : Fin N → ℝ) :
    (antennaCov N L d₁ * antennaCov N L d₂).trace =
      ((L : ℂ) * ∑ n : Fin N, (d₁ n : ℂ) * (d₂ n : ℂ)) := by
  rw [antennaCov, antennaCov, Matrix.diagonal_mul_diagonal]
  have hdiag :
      (Matrix.diagonal fun i ↦ (d₁ (rauOf N L i) : ℂ) * (d₂ (rauOf N L i) : ℂ)) =
        antennaCov N L (fun n ↦ d₁ n * d₂ n) := by
    ext i j
    by_cases hij : i = j <;> simp [antennaCov, hij]
  rw [hdiag, trace_antennaCov]
  simp

/-! ### 2. Canonical Sample Space and Uplink Product Measure -/

/-- Canonical sample space holding independent small-scale unicast fast fading vectors
`h_u ∈ ℂ^{NL}`, small-scale multicast fast fading vectors `h_{m,k} ∈ ℂ^{NL}`, and the uplink
pilot AWGN matrix `N ∈ ℂ^{NL × τ}`. -/
abbrev UplinkSampleSpace (N L U M : ℕ) (K : Fin M → ℕ) (tau : ℕ) : Type :=
  (Fin U → (Fin (N * L) → ℂ)) ×
    (((m : Fin M) × Fin (K m)) → (Fin (N * L) → ℂ)) ×
      Matrix (Fin (N * L)) (Fin tau) ℂ

/-- Canonical product probability measure on `UplinkSampleSpace N L U M K tau`:
all `h_u` and `h_{m,k}` are i.i.d. `CN(0, I_{NL})`, and `N` has law `CN(0, σ_ul^2 I_{NL×τ})`. -/
@[expose] noncomputable def uplinkMeasure (N L U M tau : ℕ) (K : Fin M → ℕ) (sigmaUlSq : ℝ) :
    Measure (UplinkSampleSpace N L U M K tau) :=
  (Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
    ((Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
      (complexGaussianMatrix (N * L) tau 0 ((sigmaUlSq : ℂ) • 1)))

lemma uplinkMeasure_def (N L U M tau : ℕ) (K : Fin M → ℕ) (sigmaUlSq : ℝ) :
    uplinkMeasure N L U M tau K sigmaUlSq =
      (Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
        ((Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦
            properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
          (complexGaussianMatrix (N * L) tau 0 ((sigmaUlSq : ℂ) • 1))) := rfl

instance isProbabilityMeasure_uplinkMeasure (N L U M tau : ℕ) (K : Fin M → ℕ)
    (sigmaUlSq : ℝ) : IsProbabilityMeasure (uplinkMeasure N L U M tau K sigmaUlSq) := by
  unfold uplinkMeasure
  infer_instance

/-- Unicast small-scale fast fading vector `h_u : Fin (N * L) → ℂ` (`JUAM.tex` Eq. (1)). -/
@[expose] def fastFadingUnicast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (u : Fin U) (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  ω.1 u

@[simp]
lemma fastFadingUnicast_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (u : Fin U) (ω : UplinkSampleSpace N L U M K tau) :
    fastFadingUnicast u ω = ω.1 u := rfl

/-- Multicast small-scale fast fading vector `h_{m,k} : Fin (N * L) → ℂ` (`JUAM.tex` Eq. (2)). -/
@[expose] def fastFadingMulticast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (m : Fin M) (k : Fin (K m)) (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  ω.2.1 ⟨m, k⟩

@[simp]
lemma fastFadingMulticast_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (m : Fin M) (k : Fin (K m)) (ω : UplinkSampleSpace N L U M K tau) :
    fastFadingMulticast m k ω = ω.2.1 ⟨m, k⟩ := rfl

/-- Uplink pilot AWGN matrix `N : Matrix (Fin (N * L)) (Fin tau) ℂ` (`JUAM.tex` Eq. (3)). -/
@[expose] def uplinkNoiseMatrix {N L U M tau : ℕ} {K : Fin M → ℕ}
    (ω : UplinkSampleSpace N L U M K tau) : Matrix (Fin (N * L)) (Fin tau) ℂ :=
  ω.2.2

@[simp]
lemma uplinkNoiseMatrix_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (ω : UplinkSampleSpace N L U M K tau) :
    uplinkNoiseMatrix ω = ω.2.2 := rfl

@[fun_prop]
theorem measurable_fastFadingUnicast {N L U M tau : ℕ} {K : Fin M → ℕ} (u : Fin U) :
    Measurable (fastFadingUnicast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) u) :=
  (measurable_pi_apply u).comp measurable_fst

@[fun_prop]
theorem measurable_fastFadingMulticast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (m : Fin M) (k : Fin (K m)) :
    Measurable (fastFadingMulticast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      m k) :=
  (measurable_pi_apply (⟨m, k⟩ : (m : Fin M) × Fin (K m))).comp (measurable_fst.comp measurable_snd)

@[fun_prop]
theorem measurable_uplinkNoiseMatrix {N L U M tau : ℕ} {K : Fin M → ℕ} :
    Measurable (uplinkNoiseMatrix (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)) :=
  measurable_snd.comp measurable_snd

/-! ### 3. LMMSE Channel Estimation Variance Parameters (Section II.C) -/

/-- Equivalent large-scale fading variance `λ_{n,u}` of unicast LMMSE estimate `\hat{c}_u`
(`JUAM.tex` Eq. (4)). -/
@[expose] noncomputable def lambdaCoeff (tau : ℕ) (pUl sigmaUlSq : ℝ) (beta : ℝ) : ℝ :=
  (tau : ℝ) * pUl * beta ^ 2 / ((tau : ℝ) * pUl * beta + sigmaUlSq)

lemma lambdaCoeff_def (tau : ℕ) (pUl sigmaUlSq beta : ℝ) :
    lambdaCoeff tau pUl sigmaUlSq beta =
      (tau : ℝ) * pUl * beta ^ 2 / ((tau : ℝ) * pUl * beta + sigmaUlSq) := rfl

/-- Equivalent large-scale fading variance `ξ_{n,m,k}` of per-user multicast LMMSE estimate
`\hat{t}_{m,k}` (`JUAM.tex` Eq. (5)). -/
@[expose] noncomputable def xiCoeff (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ)
    (sigmaUlSq : ℝ) (k : Fin Km) : ℝ :=
  (tau : ℝ) * qUl k * (eta k) ^ 2 /
    (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j)

lemma xiCoeff_def (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ)
    (sigmaUlSq : ℝ) (k : Fin Km) :
    xiCoeff tau qUl eta sigmaUlSq k =
      (tau : ℝ) * qUl k * (eta k) ^ 2 /
        (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) := rfl

/-- Equivalent large-scale fading variance `μ_{n,m}` of aggregate multicast group estimate
`\hat{t}_m` (`JUAM.tex` Eq. (6); corrected summation index `j`). -/
@[expose] noncomputable def muCoeff (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ)
    (sigmaUlSq : ℝ) : ℝ :=
  (∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) ^ 2 /
    (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j)

lemma muCoeff_def (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ) (sigmaUlSq : ℝ) :
    muCoeff tau qUl eta sigmaUlSq =
      (∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) ^ 2 /
        (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) := rfl

/-- LMMSE scaling weight `κ_{n,m}` for multicast group `m` (`JUAM.tex` Appendix A, line 1563). -/
@[expose] noncomputable def kappaCoeff (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ)
    (sigmaUlSq : ℝ) : ℝ :=
  (∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) /
    (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j)

lemma kappaCoeff_def (tau : ℕ) {Km : ℕ} (qUl eta : Fin Km → ℝ) (sigmaUlSq : ℝ) :
    kappaCoeff tau qUl eta sigmaUlSq =
      (∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) /
        (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j) := rfl

/-- Sum `θ_u = ∑_{n=1}^N λ_{n,u}` across RAUs (`JUAM.tex` line 700). -/
@[expose] noncomputable def thetaSum {N U : ℕ} (tau : ℕ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (beta : Fin N → Fin U → ℝ) (u : Fin U) : ℝ :=
  ∑ n : Fin N, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)

lemma thetaSum_def {N U : ℕ} (tau : ℕ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (beta : Fin N → Fin U → ℝ) (u : Fin U) :
    thetaSum tau pUl sigmaUlSq beta u =
      ∑ n : Fin N, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := rfl

/-- Sum `υ_m = ∑_{n=1}^N μ_{n,m}` across RAUs (`JUAM.tex` line 616). -/
@[expose] noncomputable def upsilonSum {N M : ℕ} {K : Fin M → ℕ} (tau : ℕ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) : ℝ :=
  ∑ n : Fin N, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq

lemma upsilonSum_def {N M : ℕ} {K : Fin M → ℕ} (tau : ℕ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) :
    upsilonSum tau qUl sigmaUlSq eta m =
      ∑ n : Fin N, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq := rfl

/-- Sum `ζ_{m,k} = ∑_{n=1}^N ξ_{n,m,k}` across RAUs (`JUAM.tex` line 810). -/
@[expose] noncomputable def zetaSum {N M : ℕ} {K : Fin M → ℕ} (tau : ℕ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  ∑ n : Fin N, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k

lemma zetaSum_def {N M : ℕ} {K : Fin M → ℕ} (tau : ℕ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) (k : Fin (K m)) :
    zetaSum tau qUl sigmaUlSq eta m k =
      ∑ n : Fin N, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k := rfl

theorem lambdaCoeff_pos {tau : ℕ} (htau : 0 < tau) {pUl sigmaUlSq beta : ℝ}
    (hp : 0 < pUl) (hσ : 0 < sigmaUlSq) (hβ : 0 < beta) :
    0 < lambdaCoeff tau pUl sigmaUlSq beta := by
  unfold lambdaCoeff
  have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
  positivity

theorem lambdaCoeff_lt_beta {tau : ℕ} (htau : 0 < tau) {pUl sigmaUlSq beta : ℝ}
    (hp : 0 < pUl) (hσ : 0 < sigmaUlSq) (hβ : 0 < beta) :
    lambdaCoeff tau pUl sigmaUlSq beta < beta := by
  unfold lambdaCoeff
  have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
  have hden : 0 < (tau : ℝ) * pUl * beta + sigmaUlSq := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

theorem xiCoeff_pos {tau Km : ℕ} (htau : 0 < tau) {qUl eta : Fin Km → ℝ}
    {sigmaUlSq : ℝ} (hq : ∀ j, 0 < qUl j) (hη : ∀ j, 0 < eta j)
    (hσ : 0 < sigmaUlSq) (k : Fin Km) :
    0 < xiCoeff tau qUl eta sigmaUlSq k := by
  unfold xiCoeff
  have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
  have hsum : 0 ≤ ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j :=
    Finset.sum_nonneg fun j _ ↦ by have := hq j; have := hη j; positivity
  have hq_k := hq k
  have hη_k := hη k
  positivity

theorem muCoeff_pos {tau Km : ℕ} (htau : 0 < tau) (hKm : 0 < Km) {qUl eta : Fin Km → ℝ}
    {sigmaUlSq : ℝ} (hq : ∀ j, 0 < qUl j) (hη : ∀ j, 0 < eta j) (hσ : 0 < sigmaUlSq) :
    0 < muCoeff tau qUl eta sigmaUlSq := by
  unfold muCoeff
  have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
  have : Nonempty (Fin Km) := Fin.pos_iff_nonempty.mp hKm
  have hsum : 0 < ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j :=
    Finset.sum_pos (fun j _ ↦ by have := hq j; have := hη j; positivity) Finset.univ_nonempty
  positivity

theorem kappaCoeff_pos {tau Km : ℕ} (htau : 0 < tau) (hKm : 0 < Km) {qUl eta : Fin Km → ℝ}
    {sigmaUlSq : ℝ} (hq : ∀ j, 0 < qUl j) (hη : ∀ j, 0 < eta j) (hσ : 0 < sigmaUlSq) :
    0 < kappaCoeff tau qUl eta sigmaUlSq := by
  unfold kappaCoeff
  have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
  have : Nonempty (Fin Km) := Fin.pos_iff_nonempty.mp hKm
  have hsum : 0 < ∑ j : Fin Km, (tau : ℝ) * qUl j * eta j :=
    Finset.sum_pos (fun j _ ↦ by have := hq j; have := hη j; positivity) Finset.univ_nonempty
  positivity

theorem thetaSum_pos {N U : ℕ} (hN : 0 < N) {tau : ℕ} (htau : 0 < tau)
    {pUl : Fin U → ℝ} {sigmaUlSq : ℝ} {beta : Fin N → Fin U → ℝ}
    (hp : ∀ u, 0 < pUl u) (hσ : 0 < sigmaUlSq) (hβ : ∀ n u, 0 < beta n u) (u : Fin U) :
    0 < thetaSum tau pUl sigmaUlSq beta u := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact Finset.sum_pos (fun n _ ↦ lambdaCoeff_pos htau (hp u) hσ (hβ n u)) Finset.univ_nonempty

theorem upsilonSum_pos {N M : ℕ} {K : Fin M → ℕ} (hN : 0 < N) {tau : ℕ} (htau : 0 < tau)
    (hK : ∀ m, 0 < K m) {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    (hq : ∀ m k, 0 < qUl m k) (hσ : 0 < sigmaUlSq) (hη : ∀ m k n, 0 < eta m k n)
    (m : Fin M) :
    0 < upsilonSum tau qUl sigmaUlSq eta m := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact Finset.sum_pos
    (fun n _ ↦ muCoeff_pos htau (hK m) (hq m) (fun k ↦ hη m k n) hσ) Finset.univ_nonempty

theorem zetaSum_pos {N M : ℕ} {K : Fin M → ℕ} (hN : 0 < N) {tau : ℕ} (htau : 0 < tau)
    {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    (hq : ∀ m k, 0 < qUl m k) (hσ : 0 < sigmaUlSq) (hη : ∀ m k n, 0 < eta m k n)
    (m : Fin M) (k : Fin (K m)) :
    0 < zetaSum tau qUl sigmaUlSq eta m k := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact Finset.sum_pos
    (fun n _ ↦ xiCoeff_pos htau (hq m) (fun j ↦ hη m j n) hσ k) Finset.univ_nonempty

/-! ### 4. Standing Assumptions of `JUAM.tex` -/

/-- Standing system, fading, power, noise, and pilot-orthogonality hypotheses of
`JUAM.tex` Sections II--IV. -/
@[expose] def StandingHypotheses (N L U M tau T : ℕ) (K : Fin M → ℕ)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) : Prop :=
  0 < N ∧ 0 < L ∧ 0 < U ∧ 0 < M ∧ (∀ m, 0 < K m) ∧
    M + U ≤ tau ∧ tau < T ∧ M + U < N * L ∧
    (∀ n u, 0 < beta n u) ∧ (∀ m k n, 0 < eta m k n) ∧
    (∀ u, 0 < pUl u) ∧ (∀ u, 0 < pDl u) ∧
    (∀ m k, 0 < qUl m k) ∧ (∀ m, 0 < qDl m) ∧
    0 < sigmaUlSq ∧ 0 < sigmaDlSq ∧ Phiᴴ * Phi = 1

theorem standingHypotheses_iff (N L U M tau T : ℕ) (K : Fin M → ℕ)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) :
    StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ↔
      0 < N ∧ 0 < L ∧ 0 < U ∧ 0 < M ∧ (∀ m, 0 < K m) ∧
        M + U ≤ tau ∧ tau < T ∧ M + U < N * L ∧
        (∀ n u, 0 < beta n u) ∧ (∀ m k n, 0 < eta m k n) ∧
        (∀ u, 0 < pUl u) ∧ (∀ u, 0 < pDl u) ∧
        (∀ m k, 0 < qUl m k) ∧ (∀ m, 0 < qDl m) ∧
        0 < sigmaUlSq ∧ 0 < sigmaDlSq ∧ Phiᴴ * Phi = 1 :=
  Iff.rfl

/-- Concrete non-degenerate inhomogeneous cell-free witness (`N = 2` RAUs, `L = 3` antennas/RAU,
`U = 1` unicast user, `M = 1` multicast group of size `K 0 = 2`, `τ = 2 < T = 10`, with
distinct large-scale fading across RAUs and across users) showing that `StandingHypotheses`
is jointly inhabited. -/
theorem standingHypotheses_nonvacuous :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ),
      2 ≤ N ∧ (N - 1) * L > M + U ∧
      (∃ n₁ n₂ : Fin N, ∃ u : Fin U, n₁ ≠ n₂ ∧ beta n₁ u ≠ beta n₂ u) ∧
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi := by
  refine ⟨2, 3, 1, 1, 2, 10, (fun _ ↦ 2),
    (fun n _ ↦ if n = 0 then 1 else 2),
    (fun _ k n ↦ if n = 0 then (if k = 0 then 1 else 3) else (if k = 0 then 4 else 2)),
    (fun _ ↦ 1), (fun _ ↦ 1), (fun _ _ ↦ 1), (fun _ ↦ 1),
    1, 1, (1 : Matrix (Fin 2) (Fin (1 + 1)) ℂ), ?_⟩
  refine ⟨by omega, by omega, ⟨0, 1, 0, by decide, by norm_num⟩, ?_⟩
  rw [standingHypotheses_iff]
  refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega, by omega, by omega,
    by omega, ?_, ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, by norm_num, by norm_num, by simp⟩
  · intro n u
    fin_cases n <;> norm_num
  · intro m k n
    fin_cases n <;> fin_cases k <;> norm_num

end Papers.arxiv_2203_04547
