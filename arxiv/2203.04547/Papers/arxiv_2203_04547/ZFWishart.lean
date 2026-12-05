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

public import Papers.arxiv_2203_04547.Precoding
public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Zero-Forcing Complex Wishart Distribution, Inverse Moments, and Eq. (11)--(12) Disproofs

Exact complex Gaussian matrix law and central complex Wishart Gram matrix law of `\hat{Q}` in the
RAU-homogeneous regime (`λ_{n,u} = θ_u / N`, `μ_{n,m} = υ_m / N` across RAUs `n ∈ Fin N`), exact
ZF inverse Wishart expected squared norms, exact Eq. (8) ZF average-power normalization, and formal
refutations of `JUAM.tex` Eqs. (11) and (12).

## Mathematical findings

In `JUAM.tex:635-658`, the authors evaluate `\mathbb{E}[\|\hat{\mathbf{a}}_m^{\mathrm{ZF}}\|^2]`
using `\upsilon_m = \sum_{n=1}^N \mu_{n,m}` in place of the per-entry column variance
`\mu_{n,m} = \upsilon_m / N`, omitting a factor of `N` in the numerator:
* True expectation under homogeneous RAUs (`μ_{n,m} = υ_m / N`):
  `\mathbb{E}[\|\hat{\mathbf{a}}_m^{\mathrm{ZF}}\|^2] = N / ((NL - M - U) υ_m)`.
* Claimed Eq. (11): `1 / ((NL - M - U) υ_m)`, which matches only when `N = 1` and fails strictly
  for every distributed system with `N ≥ 2`.
* Consequently, literal Eq. (12) gives expected transmit power `N * q_{dl,m} > q_{dl,m}` whenever
  `N ≥ 2`.

## Main declarations

* `Papers.arxiv_2203_04547.homogeneousDiag`,
  `Papers.arxiv_2203_04547.hasLaw_hatQ_of_homogeneous`,
  `Papers.arxiv_2203_04547.hasLaw_hatQ_gram_of_homogeneous`: exact complex Gaussian and central
  complex Wishart laws of `\hat{Q}` and `\hat{Q}^H \hat{Q}` under RAU-homogeneous fading.
* `Papers.arxiv_2203_04547.ae_isUnit_det_hatQ_gram_of_homogeneous`: a.s. invertibility of
  `\hat{Q}^H \hat{Q}` for `U + M ≤ N * L`.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous`: exact ZF
  direction second moments `N / ((NL - M - U) θ_u)` and `N / ((NL - M - U) υ_m)`.
* `Papers.arxiv_2203_04547.disproof_eq11_zfNorm`,
  `Papers.arxiv_2203_04547.disproof_eq12_zfLiteralPower`: formal refutations of `JUAM.tex`
  Eqs. (11) and (12).

## Source correspondence

* `JUAM.tex` Section III.A (ZF precoding, lines 623--658, Eqs. (11)--(12)).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_04547

private noncomputable def matrixEntryCLM_local {a b : Type*} [Fintype a] [Fintype b]
    (i : a) (j : b) : Matrix a b ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-! ### 1. Matrix-Column Gaussian Characterization -/

private lemma map_star_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ))
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) :
      complexToRealEuclidean ι (star z) = D.toEuclideanLin (complexToRealEuclidean ι z) := by
    ext k
    rw [congrArg (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ y k)
      (Matrix.toLpLin_apply (p := 2) (q := 2) D (complexToRealEuclidean ι z))]
    rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b
    have hDtr : D.transpose = Matrix.diagonal d := Matrix.diagonal_transpose d
    rw [hDtr]
    rcases a with i | i <;> rcases b with j | j <;>
      by_cases hij : i = j <;> simp [D, d, hij, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hreal_eq :
      ((properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z)).map
          (complexToRealEuclidean ι) =
        (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (complexToRealEuclidean ι) := by
    rw [Measure.map_map (complexToRealEuclidean ι).continuous.measurable hstar_meas]
    have hcomp : ((complexToRealEuclidean ι : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) ∘
        fun z : ι → ℂ ↦ star z) = D.toEuclideanLin ∘ complexToRealEuclidean ι := funext hDmap
    have hD_meas : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ D.toEuclideanLin x) :=
      D.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    rw [hcomp, ← Measure.map_map hD_meas (complexToRealEuclidean ι).continuous.measurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure]
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
        Matrix.PosDef.one.posSemidef) D 0
    simp only [map_zero, add_zero, hDcov] at haff
    simpa only [map_zero] using haff
  have hback := congrArg (Measure.map (complexToRealEuclidean ι).symm) hreal_eq
  have hid : ((complexToRealEuclidean ι).symm ∘ (complexToRealEuclidean ι :
      (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι))) = id :=
    funext fun z ↦ (complexToRealEuclidean ι).symm_apply_apply z
  rwa [Measure.map_map (complexToRealEuclidean ι).symm.continuous.measurable
      (complexToRealEuclidean ι).continuous.measurable,
    Measure.map_map (complexToRealEuclidean ι).symm.continuous.measurable
      (complexToRealEuclidean ι).continuous.measurable,
    hid, Measure.map_id, Measure.map_id] at hback

private lemma map_colsInv_stdComplexGaussianMatrix (M K : ℕ) :
    (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        (fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i) =
      stdComplexGaussianMatrix M K := by
  let toVec : Matrix (Fin M) (Fin K) ℂ → (Fin M × Fin K → ℂ) := fun X p ↦ X p.1 p.2
  let ofVec : (Fin M × Fin K → ℂ) → Matrix (Fin M) (Fin K) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (i, j)
  have htoVec_meas : Measurable toVec :=
    Measurable.of_eval fun p ↦ Matrix.measurable_apply
  have hofVec_meas : Measurable ofVec :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hstd_vec : (stdComplexGaussianMatrix M K).map toVec =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1 := by
    have hcomp : toVec = (fun z : Fin M × Fin K → ℂ ↦ star z) ∘
        fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec := by
      funext X ⟨i, j⟩
      simp [toVec]
    have hstar_meas : Measurable (fun z : Fin M × Fin K → ℂ ↦ star z) :=
      Measurable.of_eval fun p ↦ continuous_star.measurable.comp (measurable_pi_apply p)
    have hvec_meas : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) :=
      Measurable.of_eval fun ⟨_, _⟩ ↦ continuous_star.measurable.comp Matrix.measurable_apply
    rw [hcomp, ← Measure.map_map hstar_meas hvec_meas,
      map_vec_conjTranspose_stdComplexGaussianMatrix, map_star_properComplexGaussianMeasure_one]
  have hpi_law : HasLaw (fun cols : Fin K → Fin M → ℂ ↦ cols)
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hunc := hasLaw_uncurry_pi_properComplexGaussianMeasure K hpi_law
  have hswap := hunc.comp_properComplexGaussianMeasure
    (Matrix.PosDef.one (n := Fin K × Fin M) (R := ℂ)).posSemidef (Prod.swap :
      Fin M × Fin K → Fin K × Fin M)
  have hsub1 :
      (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ).submatrix Prod.swap Prod.swap = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [Matrix.submatrix, Matrix.one_apply, ha, hb]
  have hzero : ((0 : Fin K × Fin M → ℂ) ∘ Prod.swap) = 0 := rfl
  rw [hzero, hsub1] at hswap
  have hpi_vec : (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
      (fun cols : Fin K → Fin M → ℂ ↦ fun p : Fin M × Fin K ↦ cols p.2 p.1) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1 := hswap.map_eq
  have hback : (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
      (ofVec ∘ fun cols : Fin K → Fin M → ℂ ↦ fun p : Fin M × Fin K ↦ cols p.2 p.1) =
      (stdComplexGaussianMatrix M K).map (ofVec ∘ toVec) := by
    have hfv_meas : Measurable (fun cols : Fin K → Fin M → ℂ ↦
        fun p : Fin M × Fin K ↦ cols p.2 p.1) :=
      Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
    rw [← Measure.map_map hofVec_meas hfv_meas, hpi_vec, ← hstd_vec,
      Measure.map_map hofVec_meas htoVec_meas]
  have hid1 : (ofVec ∘ fun cols : Fin K → Fin M → ℂ ↦ fun p : Fin M × Fin K ↦ cols p.2 p.1) =
      fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i := rfl
  have hid2 : (ofVec ∘ toVec) = (id : Matrix (Fin M) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ) := by
    funext X; ext i j; rfl
  rwa [hid1, hid2, Measure.map_id] at hback

private lemma map_smul_properComplexGaussianMeasure_one_local {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
        (fun z : Fin d → ℂ ↦ (Real.sqrt c : ℂ) • z) =
      properComplexGaussianMeasure (0 : Fin d → ℂ) ((c : ℂ) • 1) := by
  let S : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt c : ℂ) • 1
  have hS_mul : S * 1 * Sᴴ = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.mul_one]
    simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
    Matrix.PosDef.one.posSemidef S 0
  have hfun : (fun z : Fin d → ℂ ↦ S *ᵥ z + 0) = fun z ↦ (Real.sqrt c : ℂ) • z := by
    funext z; simp [S, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hfun, Matrix.mulVec_zero, add_zero, hS_mul] at haff
  exact haff

private lemma map_colsInv_diagonal_complexGaussianMatrix {M K : ℕ} {d : Fin K → ℝ}
    (hd : ∀ j, 0 ≤ d j) :
    (Measure.pi fun j : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) ((d j : ℂ) • 1)).map
        (fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i) =
      complexGaussianMatrix M K 0 (Matrix.diagonal fun j ↦ (d j : ℂ)) := by
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (d j) : ℂ)
  have hright := map_mul_right_complexGaussianMatrix M K K (0 : Matrix (Fin M) (Fin K) ℂ)
    (Matrix.PosDef.one (n := Fin K) (R := ℂ)).posSemidef D
  rw [← stdComplexGaussianMatrix_def, Matrix.zero_mul] at hright
  have hD_adj : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hcov : Dᴴ * 1 * D = Matrix.diagonal fun j ↦ (d j : ℂ) := by
    rw [Matrix.mul_one, hD_adj]
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    exact_mod_cast Real.mul_self_sqrt (hd j)
  rw [hcov] at hright
  have hmulD_meas : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * D) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ Matrix.measurable_apply.mul_const _
  have hcolsInv_meas : Measurable (fun cols : Fin K → Fin M → ℂ ↦
      Matrix.of fun i j ↦ cols j i) :=
    Measurable.of_eval_matrix _ fun i j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hscale_meas : Measurable (fun cols : Fin K → Fin M → ℂ ↦
      fun j ↦ (Real.sqrt (d j) : ℂ) • cols j) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_smul (Real.sqrt (d j) : ℂ)
  have hcomm :
      ((fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * D) ∘
          fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i) =
        (fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i) ∘
          fun cols j ↦ (Real.sqrt (d j) : ℂ) • cols j := by
    funext cols; ext i j
    simp [D, Matrix.mul_diagonal, mul_comm]
  rw [← hright, ← map_colsInv_stdComplexGaussianMatrix M K,
    Measure.map_map hmulD_meas hcolsInv_meas,
    hcomm, ← Measure.map_map hcolsInv_meas hscale_meas,
    Measure.pi_map_pi (f := fun j (z : Fin M → ℂ) ↦ (Real.sqrt (d j) : ℂ) • z)
      fun j ↦ (measurable_id.const_smul (Real.sqrt (d j) : ℂ)).aemeasurable]
  exact congrArg (Measure.map fun cols : Fin K → Fin M → ℂ ↦ Matrix.of fun i j ↦ cols j i)
    (congrArg Measure.pi (funext fun j ↦
      (map_smul_properComplexGaussianMeasure_one_local (hd j)).symm))

/-! ### 2. Homogeneous Law of `\hat{Q}` and Central Complex Wishart Law -/

/-- Column variance profile `d ∈ ℝ^{U + M}` concatenating unicast and multicast homogeneous
estimator variances along `Fin U ⊕ Fin M ≃ Fin (U + M)`. -/
@[expose] def homogeneousDiag {U M : ℕ} (dU : Fin U → ℝ) (dM : Fin M → ℝ)
    (j : Fin (U + M)) : ℝ :=
  (finSumFinEquiv.symm j).elim dU dM

@[simp]
lemma homogeneousDiag_castAdd {U M : ℕ} (dU : Fin U → ℝ) (dM : Fin M → ℝ) (u : Fin U) :
    homogeneousDiag dU dM (Fin.castAdd M u) = dU u := by
  simp [homogeneousDiag, finSumFinEquiv_symm_apply_castAdd]

@[simp]
lemma homogeneousDiag_natAdd {U M : ℕ} (dU : Fin U → ℝ) (dM : Fin M → ℝ) (m : Fin M) :
    homogeneousDiag dU dM (Fin.natAdd U m) = dM m := by
  simp [homogeneousDiag, finSumFinEquiv_symm_apply_natAdd]

private lemma antennaCov_const_eq_smul (N L : ℕ) (c : ℝ) :
    antennaCov N L (fun _ : Fin N ↦ c) = (c : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Under RAU-homogeneous LMMSE variances `λ_{n,u} = dU u` and `μ_{n,m} = dM m`, the composite
channel estimate matrix `\hat{Q} ∈ ℂ^{NL × (U + M)}` has exact complex matrix-Gaussian law
`CN(0, I_{NL} ⊗ diag(d))`. -/
theorem hasLaw_hatQ_of_homogeneous {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hη : ∀ m k n, 0 ≤ eta m k n)
    (hp : ∀ u, 0 ≤ pUl u) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    (hPhi : Phiᴴ * Phi = 1)
    (hdU0 : ∀ u, 0 ≤ dU u) (hdM0 : ∀ m, 0 ≤ dM m)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    HasLaw (hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq Phi)
      (complexGaussianMatrix (N * L) (U + M) 0
        (Matrix.diagonal fun j ↦ (homogeneousDiag dU dM j : ℂ)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  refine ⟨(measurable_hatQ beta eta pUl qUl sigmaUlSq Phi).aemeasurable, ?_⟩
  let dSum : Fin U ⊕ Fin M → ℝ := Sum.elim dU dM
  let colMap : (x : Fin U ⊕ Fin M) → BlockType N L U M K x → Fin (N * L) → ℂ
    | Sum.inl u, p => fun i ↦
        (((Real.sqrt ((tau : ℝ) * pUl u) * beta (rauOf N L i) u /
            ((tau : ℝ) * pUl u * beta (rauOf N L i) u + sigmaUlSq)) : ℝ) : ℂ) *
          ((Real.sqrt ((tau : ℝ) * pUl u) * Real.sqrt (beta (rauOf N L i) u) : ℂ) * p.1 i +
            p.2 i)
    | Sum.inr m, p => fun i ↦
        (kappaCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq : ℂ) *
          ((∑ j : Fin (K m),
              (Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)) : ℂ) *
                p.1 j i) +
            p.2 i)
  have hcolMap_meas : ∀ x : Fin U ⊕ Fin M, Measurable (colMap x) := by
    intro x
    cases x with
    | inl u =>
      refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
      exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
    | inr m =>
      refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp
          ((measurable_pi_apply j).comp measurable_fst))).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hcol_U : ∀ u : Fin U,
      (fun ω : UplinkSampleSpace N L U M K tau ↦
          colMap (Sum.inl u) (blockProjection Phi ω (Sum.inl u))) =
        unicastChannelHat beta pUl sigmaUlSq Phi u := by
    intro u; funext ω; ext i
    rw [unicastChannelHat_apply, unicastMatchedPilot_def, unicastChannel_def, antennaSqrt_def]
    simp [colMap, Matrix.mulVec_diagonal, mul_assoc]
  have hcol_M : ∀ m : Fin M,
      (fun ω : UplinkSampleSpace N L U M K tau ↦
          colMap (Sum.inr m) (blockProjection Phi ω (Sum.inr m))) =
        multicastGroupChannelHat eta qUl sigmaUlSq Phi m := by
    intro m; funext ω; ext i
    rw [multicastGroupChannelHat_apply, multicastMatchedPilot_def]
    simp only [colMap, blockProjection_inr, projectedNoiseMulticast_def, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [multicastChannel_def, antennaSqrt_def]
    simp [Matrix.mulVec_diagonal, mul_assoc]
  have hblock_law : ∀ x : Fin U ⊕ Fin M,
      (blockMeasure N L U M K sigmaUlSq x).map (colMap x) =
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((dSum x : ℂ) • 1) := by
    intro x
    have hev := (hasLaw_blockProjection_eval (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) hσ.le hPhi x).map_eq
    have hfun_meas : Measurable (fun ω : UplinkSampleSpace N L U M K tau ↦
        blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) Phi ω x) :=
      (measurable_pi_apply x).comp (measurable_blockProjection Phi)
    rw [← hev, Measure.map_map (hcolMap_meas x) hfun_meas]
    cases x with
    | inl u =>
      change (uplinkMeasure N L U M tau K sigmaUlSq).map
          (fun ω ↦ colMap (Sum.inl u) (blockProjection Phi ω (Sum.inl u))) = _
      rw [hcol_U u, (hasLaw_unicastChannelHat hβ hp hσ hPhi u).map_eq]
      have hcov : antennaCov N L (fun n ↦ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) =
          ((dU u : ℂ) • 1) := by
        rw [show (fun n ↦ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) = fun _ ↦ dU u from
          funext fun n ↦ hdU n u, antennaCov_const_eq_smul]
      rw [hcov]
      rfl
    | inr m =>
      change (uplinkMeasure N L U M tau K sigmaUlSq).map
          (fun ω ↦ colMap (Sum.inr m) (blockProjection Phi ω (Sum.inr m))) = _
      rw [hcol_M m, (hasLaw_multicastGroupChannelHat hη hq hσ hPhi m).map_eq]
      have hcov : antennaCov N L (fun n ↦ muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq) =
          ((dM m : ℂ) • 1) := by
        rw [show (fun n ↦ muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq) = fun _ ↦ dM m from
          funext fun n ↦ hdM n m, antennaCov_const_eq_smul]
      rw [hcov]
      rfl
  let applyCol : ((x : Fin U ⊕ Fin M) → BlockType N L U M K x) →
      (x : Fin U ⊕ Fin M) → Fin (N * L) → ℂ := fun f x ↦ colMap x (f x)
  have happlyCol_meas : Measurable applyCol :=
    Measurable.of_eval fun x ↦ (hcolMap_meas x).comp (measurable_pi_apply x)
  let reidxCols : ((x : Fin U ⊕ Fin M) → Fin (N * L) → ℂ) → Fin (U + M) → Fin (N * L) → ℂ :=
    fun f j ↦ f (finSumFinEquiv.symm j)
  have hreidx_meas : Measurable reidxCols :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (finSumFinEquiv.symm j)
  let colsToMat : (Fin (U + M) → Fin (N * L) → ℂ) → Matrix (Fin (N * L)) (Fin (U + M)) ℂ :=
    fun cols ↦ Matrix.of fun i j ↦ cols j i
  have hcolsToMat_meas : Measurable colsToMat :=
    Measurable.of_eval_matrix _ fun i j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hcomp_all :
      hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq Phi =
        colsToMat ∘ reidxCols ∘ applyCol ∘ blockProjection Phi := by
    funext ω; ext i j
    cases hj : finSumFinEquiv.symm j with
    | inl u =>
      have hcol : (applyCol (blockProjection Phi ω)) (Sum.inl u) =
          unicastChannelHat beta pUl sigmaUlSq Phi u ω := congrFun (hcol_U u) ω
      have hj' : j = Fin.castAdd M u := by
        simpa [finSumFinEquiv.symm_apply_eq] using hj
      subst hj'
      rw [hatQ_apply_castAdd]
      simp [colsToMat, reidxCols, hj, hcol]
    | inr m =>
      have hcol : (applyCol (blockProjection Phi ω)) (Sum.inr m) =
          multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := congrFun (hcol_M m) ω
      have hj' : j = Fin.natAdd U m := by
        simpa [finSumFinEquiv.symm_apply_eq] using hj
      subst hj'
      rw [hatQ_apply_natAdd]
      simp [colsToMat, reidxCols, hj, hcol]
  have hpi1 : (Measure.pi (blockMeasure N L U M K sigmaUlSq)).map applyCol =
      Measure.pi fun x : Fin U ⊕ Fin M ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((dSum x : ℂ) • 1) := by
    rw [Measure.pi_map_pi (f := colMap) fun x ↦ (hcolMap_meas x).aemeasurable]
    congr 1; funext x
    exact hblock_law x
  have hpi2 :
      (Measure.pi fun x : Fin U ⊕ Fin M ↦
          properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((dSum x : ℂ) • 1)).map reidxCols =
        Measure.pi fun j : Fin (U + M) ↦
          properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
            ((homogeneousDiag dU dM j : ℂ) • 1) := by
    let mp := measurePreserving_piCongrLeft
      (fun j : Fin (U + M) ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        ((homogeneousDiag dU dM j : ℂ) • 1))
      (finSumFinEquiv : Fin U ⊕ Fin M ≃ Fin (U + M))
    have hreidx_eq : reidxCols =
        MeasurableEquiv.piCongrLeft (fun _ : Fin (U + M) ↦ Fin (N * L) → ℂ) finSumFinEquiv := by
      funext f j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp [reidxCols]
    have hsum_eq : (fun x : Fin U ⊕ Fin M ↦
          properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((dSum x : ℂ) • 1)) =
        fun x ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
          ((homogeneousDiag dU dM (finSumFinEquiv x) : ℂ) • 1) := by
      funext x
      simp [dSum, homogeneousDiag]
    rw [hsum_eq, hreidx_eq]
    exact mp.map_eq
  have hd0 : ∀ j : Fin (U + M), 0 ≤ homogeneousDiag dU dM j := fun j ↦ by
    rcases h : finSumFinEquiv.symm j with u | m
    · simp [homogeneousDiag, h, hdU0 u]
    · simp [homogeneousDiag, h, hdM0 m]
  rw [hcomp_all]
  change Measure.map ((colsToMat ∘ reidxCols ∘ applyCol) ∘ blockProjection Phi)
    (uplinkMeasure N L U M tau K sigmaUlSq) = _
  rw [← Measure.map_map (hcolsToMat_meas.comp (hreidx_meas.comp happlyCol_meas))
      (measurable_blockProjection Phi),
    (hasLaw_blockProjection hσ.le hPhi).map_eq,
    ← Measure.map_map hcolsToMat_meas (hreidx_meas.comp happlyCol_meas),
    ← Measure.map_map hreidx_meas happlyCol_meas,
    hpi1, hpi2]
  exact map_colsInv_diagonal_complexGaussianMatrix hd0

theorem hasLaw_hatQ_gram_of_homogeneous {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hη : ∀ m k n, 0 ≤ eta m k n)
    (hp : ∀ u, 0 ≤ pUl u) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    (hPhi : Phiᴴ * Phi = 1)
    (hdU0 : ∀ u, 0 ≤ dU u) (hdM0 : ∀ m, 0 ≤ dM m)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    HasLaw (fun ω ↦ (hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
        hatQ beta eta pUl qUl sigmaUlSq Phi ω)
      (complexCentralWishartMeasure (Fin (N * L))
        (Matrix.diagonal fun j ↦ (homogeneousDiag dU dM j : ℂ)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hQ := hasLaw_hatQ_of_homogeneous (L := L) (K := K) (tau := tau)
    hβ hη hp hq hσ hPhi hdU0 hdM0 hdU hdM
  exact (hasLaw_conjTranspose_mul_complexGaussianMatrix (N * L) (U + M) 0 _).comp hQ

/-! ### 3. Almost-Sure Invertibility and Exact Homogeneous ZF Inverse Moments -/

private lemma posDef_diagonal_homogeneousDiag {U M : ℕ} {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hdU : ∀ u, 0 < dU u) (hdM : ∀ m, 0 < dM m) :
    (Matrix.diagonal fun j : Fin (U + M) ↦ (homogeneousDiag dU dM j : ℂ)).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro j
  rcases h : finSumFinEquiv.symm j with u | m
  · simp [homogeneousDiag, h, hdU u]
  · simp [homogeneousDiag, h, hdM m]

private lemma inv_diagonal_homogeneousDiag {U M : ℕ} {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hdU : ∀ u, 0 < dU u) (hdM : ∀ m, 0 < dM m) :
    (Matrix.diagonal fun j : Fin (U + M) ↦ (homogeneousDiag dU dM j : ℂ))⁻¹ =
      Matrix.diagonal fun j : Fin (U + M) ↦ ((homogeneousDiag dU dM j : ℂ)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  have hne : (homogeneousDiag dU dM j : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    rcases h : finSumFinEquiv.symm j with u | m
    · simp [homogeneousDiag, h, (hdU u).ne']
    · simp [homogeneousDiag, h, (hdM m).ne']
  exact inv_mul_cancel₀ hne

theorem ae_isUnit_det_hatQ_gram_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    ∀ᵐ ω ∂uplinkMeasure N L U M tau K sigmaUlSq,
      IsUnit ((hatQ beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
        hatQ beta eta pUl qUl sigmaUlSq Phi ω).det := by
  rcases hH with ⟨hN, hL, hU, hM, hK, htau_ge, _, hdim, hβ, hη, hpUl, _, hqUl, _, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hn0 : Fin N := ⟨0, hN⟩
  have hdU_pos : ∀ u, 0 < dU u := fun u ↦ by
    rw [← hdU hn0 u]; exact lambdaCoeff_pos htau (hpUl u) hσUl (hβ hn0 u)
  have hdM_pos : ∀ m, 0 < dM m := fun m ↦ by
    rw [← hdM hn0 m]; exact muCoeff_pos htau (hK m) (hqUl m) (fun k ↦ hη m k hn0) hσUl
  have hgram := hasLaw_hatQ_gram_of_homogeneous (L := L) (K := K) (tau := tau)
    (fun n u ↦ (hβ n u).le) (fun m k n ↦ (hη m k n).le)
    (fun u ↦ (hpUl u).le) (fun m k ↦ (hqUl m k).le) hσUl hPhi
    (fun u ↦ (hdU_pos u).le) (fun m ↦ (hdM_pos m).le) hdU hdM
  have hae := ae_isUnit_det_complexCentralWishartMeasure (M := N * L) (K := U + M) (by omega)
    (posDef_diagonal_homogeneousDiag hdU_pos hdM_pos)
  rw [← hgram.map_eq] at hae
  have hmeas_gram : Measurable (fun ω : UplinkSampleSpace N L U M K tau ↦
      (hatQ beta eta pUl qUl sigmaUlSq Phi ω)ᴴ * hatQ beta eta pUl qUl sigmaUlSq Phi ω) := by
    have hQ := measurable_hatQ (K := K) (tau := tau) (L := L) beta eta pUl qUl sigmaUlSq Phi
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp (Matrix.measurable_apply.comp hQ)).mul
        (Matrix.measurable_apply.comp hQ)
  exact ae_of_ae_map hmeas_gram.aemeasurable hae

private lemma integral_sqNorm₂_precodeDirZF_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (j : Fin (U + M)) :
    Integrable (fun ω ↦ sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j))
      (uplinkMeasure N L U M tau K sigmaUlSq) ∧
    ∫ ω, sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j)
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      1 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j) := by
  rcases hH with ⟨hN, hL, hU, hM, hK, htau_ge, hT, hdim, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl,
    hσDl, hPhi⟩
  have hH' : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi :=
    ⟨hN, hL, hU, hM, hK, htau_ge, hT, hdim, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl, hσDl, hPhi⟩
  have htau : 0 < tau := by omega
  have hn0 : Fin N := ⟨0, hN⟩
  have hdU_pos : ∀ u, 0 < dU u := fun u ↦ by
    rw [← hdU hn0 u]; exact lambdaCoeff_pos htau (hpUl u) hσUl (hβ hn0 u)
  have hdM_pos : ∀ m, 0 < dM m := fun m ↦ by
    rw [← hdM hn0 m]; exact muCoeff_pos htau (hK m) (hqUl m) (fun k ↦ hη m k hn0) hσUl
  let Sigma : Matrix (Fin (U + M)) (Fin (U + M)) ℂ :=
    Matrix.diagonal fun r ↦ (homogeneousDiag dU dM r : ℂ)
  have hSigma : Sigma.PosDef := posDef_diagonal_homogeneousDiag hdU_pos hdM_pos
  have hgram := hasLaw_hatQ_gram_of_homogeneous (L := L) (K := K) (tau := tau)
    (fun n u ↦ (hβ n u).le) (fun m k n ↦ (hη m k n).le)
    (fun u ↦ (hpUl u).le) (fun m k ↦ (hqUl m k).le) hσUl hPhi
    (fun u ↦ (hdU_pos u).le) (fun m ↦ (hdM_pos m).le) hdU hdM
  have hint_W_c : Integrable (fun W : Matrix (Fin (U + M)) (Fin (U + M)) ℂ ↦ W⁻¹ j j)
      (complexCentralWishartMeasure (Fin (N * L)) Sigma) :=
    (matrixEntryCLM_local j j).integrable_comp
      (integrable_inv_complexCentralWishartMeasure (by omega : U + M < N * L) hSigma)
  have hint_W : Integrable (fun W : Matrix (Fin (U + M)) (Fin (U + M)) ℂ ↦ (W⁻¹ j j).re)
      (complexCentralWishartMeasure (Fin (N * L)) Sigma) :=
    Complex.reCLM.integrable_comp hint_W_c
  have hmeas_inv : Measurable (fun W : Matrix (Fin (U + M)) (Fin (U + M)) ℂ ↦ W⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hmeas_entry_c :
      Measurable (fun W : Matrix (Fin (U + M)) (Fin (U + M)) ℂ ↦ W⁻¹ j j) :=
    Matrix.measurable_apply.comp hmeas_inv
  have hmeas_entry :
      Measurable (fun W : Matrix (Fin (U + M)) (Fin (U + M)) ℂ ↦ (W⁻¹ j j).re) :=
    Complex.continuous_re.measurable.comp hmeas_entry_c
  have hint_gram_c : Integrable (fun ω ↦ ((hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
      hatQ beta eta pUl qUl sigmaUlSq Phi ω)⁻¹ j j)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    rw [← hgram.map_eq] at hint_W_c
    exact (integrable_map_measure hmeas_entry_c.aestronglyMeasurable hgram.aemeasurable).mp
      hint_W_c
  have hint_gram_re : Integrable (fun ω ↦ (((hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
      hatQ beta eta pUl qUl sigmaUlSq Phi ω)⁻¹ j j).re)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    rw [← hgram.map_eq] at hint_W
    exact (integrable_map_measure hmeas_entry.aestronglyMeasurable hgram.aemeasurable).mp hint_W
  have hae_eq : (fun ω ↦ sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j)) =ᵐ[uplinkMeasure N L U M tau K
      sigmaUlSq] fun ω ↦ (((hatQ beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
        hatQ beta eta pUl qUl sigmaUlSq Phi ω)⁻¹ j j).re := by
    filter_upwards [ae_isUnit_det_hatQ_gram_of_homogeneous hH' hdU hdM] with ω hdet
    exact sqNorm₂_precodeDirZF_eq hdet j
  have hint_zf : Integrable (fun ω ↦ sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    hint_gram_re.congr hae_eq.symm
  have hint_c : ∫ ω, ((hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
      hatQ beta eta pUl qUl sigmaUlSq Phi ω)⁻¹ j j ∂uplinkMeasure N L U M tau K sigmaUlSq =
      ((N * L : ℂ) - (U + M : ℂ))⁻¹ * Sigma⁻¹ j j := by
    rw [← integral_map hgram.aemeasurable hmeas_entry_c.aestronglyMeasurable, hgram.map_eq]
    simpa [Nat.cast_mul, Nat.cast_add] using
      integral_inv_apply_complexCentralWishartMeasure (by omega : U + M < N * L) hSigma j j
  have hint_re : ∫ ω, (((hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq Phi ω)ᴴ *
      hatQ beta eta pUl qUl sigmaUlSq Phi ω)⁻¹ j j).re ∂uplinkMeasure N L U M tau K sigmaUlSq =
      1 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j) := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_gram_c
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hint_c]
    have hinv_s : Sigma⁻¹ j j = ((homogeneousDiag dU dM j : ℂ)⁻¹) := by
      rw [inv_diagonal_homogeneousDiag hdU_pos hdM_pos, Matrix.diagonal_apply_eq]
    have hsub : ((N * L : ℂ) - (U + M : ℂ)) = (((N * L - M - U : ℕ) : ℝ) : ℂ) := by
      have hm : M + U ≤ N * L := by omega
      push_cast [Nat.cast_sub hm, Nat.sub_sub]
      ring
    rw [hinv_s, hsub, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
    ring
  exact ⟨hint_zf, (integral_congr_ae hae_eq).trans hint_re⟩

theorem integrable_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (u : Fin U) :
    Integrable (fun ω ↦ sqNorm₂ (unicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (integral_sqNorm₂_precodeDirZF_of_homogeneous hH hdU hdM (Fin.castAdd M u)).1

theorem integrable_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous {N L U M tau T : ℕ}
    {K : Fin M → ℕ} {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) :
    Integrable (fun ω ↦ sqNorm₂ (multicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (integral_sqNorm₂_precodeDirZF_of_homogeneous hH hdU hdM (Fin.natAdd U m)).1

/-- Exact expected squared ZF norm for unicast user `u` under RAU-homogeneous LMMSE variances:
`𝔼[‖â_u^ZF‖²] = N / ((NL - M - U) θ_u)` (correcting the missing `N` factor in `JUAM.tex` Eq.
(11)). -/
theorem integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (N : ℝ) / (((N * L - M - U : ℕ) : ℝ) * thetaSum tau pUl sigmaUlSq beta u) := by
  have hval := (integral_sqNorm₂_precodeDirZF_of_homogeneous hH hdU hdM (Fin.castAdd M u)).2
  simp only [unicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_castAdd] at hval ⊢
  rw [hval]
  have hθ : thetaSum tau pUl sigmaUlSq beta u = (N : ℝ) * dU u := by
    rw [thetaSum_def]
    simp [hdU]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.1.ne'
  rw [hθ]
  field_simp [hN0]

/-- Exact expected squared ZF norm for multicast group `m` under RAU-homogeneous LMMSE variances:
`𝔼[‖â_m^ZF‖²] = N / ((NL - M - U) υ_m)` (correcting the missing `N` factor in `JUAM.tex` Eq.
(11)). -/
theorem integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (N : ℝ) / (((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) := by
  have hval := (integral_sqNorm₂_precodeDirZF_of_homogeneous hH hdU hdM (Fin.natAdd U m)).2
  simp only [multicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_natAdd] at hval ⊢
  rw [hval]
  have hυ : upsilonSum tau qUl sigmaUlSq eta m = (N : ℝ) * dM m := by
    rw [upsilonSum_def]
    simp [hdM]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.1.ne'
  rw [hυ]
  field_simp [hN0]

theorem integral_sqNorm₂_unicastPrecode_zf_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecode .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq = pDl u := by
  have hval := integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous hH hdU hdM u
  rcases hH with ⟨hN, _, _, _, _, htau_ge, _, hdim, hβ, _, hpUl, hpDl, _, _, hσUl, _, _⟩
  have htau : 0 < tau := by omega
  have hθ : 0 < thetaSum tau pUl sigmaUlSq beta u :=
    thetaSum_pos hN htau hpUl hσUl hβ u
  have hpos : 0 < ∫ ω, sqNorm₂ (unicastPrecodeDir .zf (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq := by
    rw [hval]
    have hA : (0 : ℝ) < (N * L - M - U : ℕ) := Nat.cast_pos.mpr (by omega)
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  exact integral_sqNorm₂_normalizedPrecoder (hpDl u).le hpos

theorem integral_sqNorm₂_multicastPrecode_zf_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecode .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq = qDl m := by
  have hval := integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous hH hdU hdM m
  rcases hH with ⟨hN, _, _, _, hK, htau_ge, _, hdim, _, hη, _, _, hqUl, hqDl, hσUl, _, _⟩
  have htau : 0 < tau := by omega
  have hυ : 0 < upsilonSum tau qUl sigmaUlSq eta m :=
    upsilonSum_pos hN htau hK hqUl hσUl hη m
  have hpos : 0 < ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq := by
    rw [hval]
    have hA : (0 : ℝ) < (N * L - M - U : ℕ) := Nat.cast_pos.mpr (by omega)
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  exact integral_sqNorm₂_normalizedPrecoder (hqDl m).le hpos

/-! ### 4. Formal Refutations of `JUAM.tex` Eqs. (11) and (12) -/

/-- Formal refutation of `JUAM.tex` Eq. (11) (`JUAM.tex:635-650`): on a valid `StandingHypotheses`
system with `N = 2` homogeneous RAUs (`L = 3`, `U = 1`, `M = 1`, `A = 4`, `υ_0 = 1`), the true
expected squared ZF norm is `N / (A υ_0) = 1/2`, strictly exceeding the claimed
`((NL - M - U) υ_0)⁻¹ = 1/4`. -/
theorem disproof_eq11_zfNorm :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      (((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m)⁻¹ <
        ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
          ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 3 1 1 2 10 K beta eta pUl pDl qUl qDl 1 1 Phi := by
    rw [standingHypotheses_iff]
    refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by dsimp [K]; omega, by omega,
      by omega, by omega, fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      by norm_num, by simp [Phi]⟩
  have hdU : ∀ n u, lambdaCoeff 2 (pUl u) 1 (beta n u) = (1 / 4 : ℝ) := fun _ _ ↦ by
    rw [lambdaCoeff_def]
    simp [pUl, beta]; norm_num
  have hdM : ∀ n m, muCoeff 2 (qUl m) (fun k ↦ eta m k n) 1 = (1 / 2 : ℝ) := fun _ _ ↦ by
    rw [muCoeff_def]
    simp [qUl, eta]; norm_num
  have hυ : upsilonSum 2 qUl 1 eta 0 = 1 := by
    rw [upsilonSum_def]
    simp [muCoeff_def, qUl, eta]; norm_num
  have hzf := integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous hH hdU hdM 0
  rw [hυ] at hzf
  refine ⟨2, 3, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 1, Phi, 0, hH, ?_⟩
  rw [hυ, hzf]
  norm_num

/-- Formal disproof of `JUAM.tex` Eq. (12) (`JUAM.tex:653-658`): on the same valid
`StandingHypotheses` system with `N = 2` homogeneous RAUs, the literal Eq. (12) ZF precoder
`w_0^{ZF,lit}` violates the stated average power normalization `𝔼[‖w_0^{ZF,lit}‖²] = q_{dl,0}`,
having expected transmit power `2 * q_{dl,0} > q_{dl,0}`. -/
theorem disproof_eq12_zfLiteralPower :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      qDl m <
        ∫ ω, sqNorm₂ (multicastPrecodeZFLit (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω)
          ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 3 1 1 2 10 K beta eta pUl pDl qUl qDl 1 1 Phi := by
    rw [standingHypotheses_iff]
    refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by dsimp [K]; omega, by omega,
      by omega, by omega, fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      by norm_num, by simp [Phi]⟩
  have hdU : ∀ n u, lambdaCoeff 2 (pUl u) 1 (beta n u) = (1 / 4 : ℝ) := fun _ _ ↦ by
    rw [lambdaCoeff_def]
    simp [pUl, beta]; norm_num
  have hdM : ∀ n m, muCoeff 2 (qUl m) (fun k ↦ eta m k n) 1 = (1 / 2 : ℝ) := fun _ _ ↦ by
    rw [muCoeff_def]
    simp [qUl, eta]; norm_num
  have hυ : upsilonSum 2 qUl 1 eta 0 = 1 := by
    rw [upsilonSum_def]
    simp [muCoeff_def, qUl, eta]; norm_num
  have hzf := integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous hH hdU hdM 0
  rw [hυ] at hzf
  refine ⟨2, 3, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 1, Phi, 0, hH, ?_⟩
  have hlit_eq :
      (fun ω : UplinkSampleSpace 2 3 1 1 K 2 ↦
          sqNorm₂ (multicastPrecodeZFLit beta eta pUl qUl 1 1 qDl Phi 0 ω)) =
        fun ω : UplinkSampleSpace 2 3 1 1 K 2 ↦
          (4 : ℝ) * sqNorm₂ (multicastPrecodeDir .zf beta eta pUl qUl 1 1 Phi 0 ω) := by
    funext ω
    rw [multicastPrecodeZFLit_def, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hυ, Real.sq_sqrt (by norm_num)]
    norm_num [qDl]
  rw [hlit_eq, integral_const_mul, hzf]
  norm_num [qDl]

end Papers.arxiv_2203_04547
