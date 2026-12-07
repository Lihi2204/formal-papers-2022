module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.UnilateralOrbits
public import Papers.arxiv_2203_01301.ModelSpaceToeplitz
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Corona Theorem and Frames in Vector-Valued Model Spaces

This module formalizes Subsection 2.1 Part 2 (lines 513–695 of
`main.tex`) of *Frames of iterations and vector-valued model
spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v3`):
1. **Theorem 2.6 (`matrixcorona`, Fuhrmann–Vasyunin Matrix Corona Theorem)**:
   `hInftyMatrix_corona_iff`, `hInftyMatrix_alg_corona_iff`, `hInftyMatrix_bezout_iff_evalDisk`.
2. **Proposition 2.7 (`manyy`)**: equivalence between lower boundedness of $T_{F^*}$ on $K_\Theta$,
   the uniform Corona lower bound on $\mathbb{D}$, and the matrix Bézout identity.
3. **Theorem 2.8 (`coronaframe`)**: characterization of Bessel sequences and Hilbert frames of
   $S_\Theta$-orbits $\{S_\Theta^n \vec{g}_j\}$ in $K_\Theta$.
4. **Examples 2.9 (`exx1`) and 2.10 (`exx2`)**: scalar model space frames, non-repetition and
   minimality, single-orbit frames for $S$, and $\Theta = \mathrm{diag}(b_1, b_2)$ similarity.
-/
public section
noncomputable section
namespace Papers.arxiv_2203_01301
open MeasureTheory Complex TauCeti InnerProductSpace Filter Topology Matrix
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Disk Evaluation Algebra and Theorem 2.6 (`matrixcorona`) -/
/-- The $\mathbb{C}$-algebra homomorphism evaluating $a \in H^\infty(\mathbb{T})$ at $z \in
\mathbb{D}$. -/
def evalHInftyDiskAlgHom (z : Metric.ball (0 : ℂ) 1) : TauCeti.hardyMultiplierAlgebra →ₐ[ℂ] ℂ where
  toFun a := evalHInftyDisk a z.1
  map_one' := by rw [evalHInftyDisk_mem_ball, map_one]; rfl
  map_mul' a b := by (repeat rw [evalHInftyDisk_mem_ball]); rw [map_mul]; rfl
  map_zero' := by rw [evalHInftyDisk_mem_ball, map_zero]; rfl
  map_add' a b := by (repeat rw [evalHInftyDisk_mem_ball]); rw [map_add]; rfl
  commutes' c := by rw [evalHInftyDisk_mem_ball, AlgEquiv.commutes]; rfl
@[simp] theorem evalHInftyDiskAlgHom_apply (z : Metric.ball (0 : ℂ) 1)
    (a : TauCeti.hardyMultiplierAlgebra) : evalHInftyDiskAlgHom z a = evalHInftyDisk a z.1 := by rfl
theorem evalHInftyDisk_add (a b : TauCeti.hardyMultiplierAlgebra)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (a + b) z = evalHInftyDisk a z + evalHInftyDisk b z :=
  map_add (evalHInftyDiskAlgHom ⟨z, hz⟩) a b
theorem evalHInftyDisk_sub (a b : TauCeti.hardyMultiplierAlgebra)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (a - b) z = evalHInftyDisk a z - evalHInftyDisk b z :=
  map_sub (evalHInftyDiskAlgHom ⟨z, hz⟩) a b
theorem evalHInftyDisk_mul (a b : TauCeti.hardyMultiplierAlgebra)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (a * b) z = evalHInftyDisk a z * evalHInftyDisk b z :=
  map_mul (evalHInftyDiskAlgHom ⟨z, hz⟩) a b
@[simp] theorem evalHInftyDisk_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk 1 z = 1 := map_one (evalHInftyDiskAlgHom ⟨z, hz⟩)
@[simp] theorem evalHInftyDisk_zero (z : ℂ) : evalHInftyDisk 0 z = 0 := by simp [evalHInftyDisk_def]
theorem evalHInftyDisk_smul (c : ℂ) (a : TauCeti.hardyMultiplierAlgebra)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (c • a) z = c * evalHInftyDisk a z := by
  rw [Algebra.smul_def, evalHInftyDisk_mul _ _ hz]; congr 1
  exact (evalHInftyDiskAlgHom ⟨z, hz⟩).commutes c
theorem evalHInftyDisk_algebraMap (c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c) z = c :=
  (evalHInftyDiskAlgHom ⟨z, hz⟩).commutes c
theorem evalHInftyDisk_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.hardyMultiplierAlgebra) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (∑ i ∈ s, f i) z = ∑ i ∈ s, evalHInftyDisk (f i) z :=
  map_sum (evalHInftyDiskAlgHom ⟨z, hz⟩) f s
theorem evalHInftyDisk_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.hardyMultiplierAlgebra) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk (∏ i ∈ s, f i) z = ∏ i ∈ s, evalHInftyDisk (f i) z :=
  map_prod (evalHInftyDiskAlgHom ⟨z, hz⟩) f s
theorem eq_of_forall_evalHInftyDisk_eq {a b : TauCeti.hardyMultiplierAlgebra}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyDisk a z = evalHInftyDisk b z) : a = b := by
  apply hardyMultiplierToHInfty.injective; apply Subtype.ext; ext z
  rw [← evalHInftyDisk_mem_ball, ← evalHInftyDisk_mem_ball]; exact h z.1 z.2
theorem evalHInftyDisk_norm_le (a : TauCeti.hardyMultiplierAlgebra)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖evalHInftyDisk a z‖ ≤ ‖hardyMultiplierToHInfty a‖ := by
  have h1 := evalHInftyDisk_mem_ball a ⟨z, hz⟩; dsimp only at h1; rw [h1]
  exact BoundedContinuousFunction.norm_coe_le_norm (hardyMultiplierToHInfty a).1 ⟨z, hz⟩
theorem evalHInftyMatrixDisk_eq_mapMatrix {m : ℕ} (F : HInftyMatrix m m)
    (z : Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk F z.1 = (evalHInftyDiskAlgHom z).mapMatrix F := by ext i j; simp
theorem evalHInftyMatrixDisk_add {m k : ℕ} (A B : HInftyMatrix m k)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk (A + B) z = evalHInftyMatrixDisk A z + evalHInftyMatrixDisk B z := by
  ext i j; simp only [evalHInftyMatrixDisk_apply, Matrix.add_apply, evalHInftyDisk_add _ _ hz]
theorem evalHInftyMatrixDisk_smul {m k : ℕ} (a : TauCeti.hardyMultiplierAlgebra)
    (A : HInftyMatrix m k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk (a • A) z = evalHInftyDisk a z • evalHInftyMatrixDisk A z := by
  ext i j
  simp only [evalHInftyMatrixDisk_apply, Matrix.smul_apply, smul_eq_mul, evalHInftyDisk_mul _ _ hz]
theorem evalHInftyMatrixDisk_finset_sum {ι : Type*} {m k : ℕ} (s : Finset ι)
    (F : ι → HInftyMatrix m k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk (∑ i ∈ s, F i) z = ∑ i ∈ s, evalHInftyMatrixDisk (F i) z := by
  ext r c
  simp only [evalHInftyMatrixDisk_apply, Matrix.sum_apply, evalHInftyDisk_finset_sum _ _ hz]
theorem evalHInftyMatrixDisk_mul {m k l : ℕ} (A : HInftyMatrix m k) (B : HInftyMatrix k l)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk (A * B) z = evalHInftyMatrixDisk A z * evalHInftyMatrixDisk B z := by
  ext i j; simp only [evalHInftyMatrixDisk_apply, Matrix.mul_apply,
    evalHInftyDisk_finset_sum _ _ hz, evalHInftyDisk_mul _ _ hz]
@[simp] theorem evalHInftyMatrixDisk_one {m : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixDisk (1 : HInftyMatrix m m) z = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hz]
@[simp] theorem evalHInftyMatrixDisk_zero {m k : ℕ} (z : ℂ) :
    evalHInftyMatrixDisk (0 : HInftyMatrix m k) z = 0 := by ext i j; simp
theorem evalHInftyMatrixDisk_det {m : ℕ} (A : HInftyMatrix m m)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk A.det z = (evalHInftyMatrixDisk A z).det := by
  rw [evalHInftyMatrixDisk_eq_mapMatrix A ⟨z, hz⟩,
    ← AlgHom.map_det (evalHInftyDiskAlgHom ⟨z, hz⟩) A, evalHInftyDiskAlgHom_apply]
theorem eq_of_forall_evalHInftyMatrixDisk_eq {m k : ℕ} {A B : HInftyMatrix m k}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyMatrixDisk A z = evalHInftyMatrixDisk B z) :
    A = B :=
  Matrix.ext fun i j ↦ eq_of_forall_evalHInftyDisk_eq fun z hz ↦ by
    simpa only [evalHInftyMatrixDisk_apply] using congrFun (congrFun (h z hz) i) j
/-- Equivalence between the matrix Bézout equation $\sum_{j=1}^q F_j B_j = I_m$ in $(H^\infty)^{m
\times m}$ and its pointwise evaluation $\sum_{j=1}^q F_j(z) B_j(z) = I_{\mathbb{C}^m}$ on
$\mathbb{D}$. -/
theorem hInftyMatrix_bezout_iff_evalDisk {m q : ℕ} (F B : Fin q → HInftyMatrix m m) :
    (∑ j : Fin q, F j * B j = 1) ↔ (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ∑ j : Fin q, evalHInftyMatrixDisk (F j) z * evalHInftyMatrixDisk (B j) z = 1) := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ eq_of_forall_evalHInftyMatrixDisk_eq fun z hz ↦ ?_⟩
  · simpa only [evalHInftyMatrixDisk_finset_sum _ _ hz, evalHInftyMatrixDisk_mul _ _ hz,
      evalHInftyMatrixDisk_one hz] using
      congrArg (fun M : HInftyMatrix m m ↦ evalHInftyMatrixDisk M z) h
  · simpa only [evalHInftyMatrixDisk_finset_sum _ _ hz, evalHInftyMatrixDisk_mul _ _ hz,
      evalHInftyMatrixDisk_one hz] using h z hz
private lemma euclideanSpace_norm_le_sum {m : ℕ} (y : EuclideanSpace ℂ (Fin m)) :
    ‖y‖ ≤ ∑ i : Fin m, ‖y i‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin m, ‖y i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (y i)
  exact (sq_le_sq₀ (norm_nonneg y) (Finset.sum_nonneg fun i _ ↦ norm_nonneg (y i))).mp hsq
private lemma norm_toEuclideanLin_le_sum_norm {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ (∑ i : Fin m, ∑ j : Fin k, ‖A i j‖) * ‖x‖ := by
  calc ‖Matrix.toEuclideanLin A x‖
      ≤ ∑ i : Fin m, ‖(Matrix.toEuclideanLin A x) i‖ :=
        euclideanSpace_norm_le_sum (Matrix.toEuclideanLin A x)
    _ = ∑ i : Fin m, ‖∑ j : Fin k, A i j * x j‖ := Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin m, ∑ j : Fin k, ‖A i j‖ * ‖x‖ :=
        Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
    _ = (∑ i : Fin m, ∑ j : Fin k, ‖A i j‖) * ‖x‖ := by simp only [← Finset.sum_mul]
private lemma norm_toEuclideanLin_conjTranspose_evalHInftyMatrixDisk_le {m k : ℕ}
    (B : HInftyMatrix m k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (c : EuclideanSpace ℂ (Fin m)) : ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk B z)ᴴ c‖ ≤
      (∑ j : Fin k, ∑ i : Fin m, ‖hardyMultiplierToHInfty (B i j)‖) * ‖c‖ := by
  refine (norm_toEuclideanLin_le_sum_norm (evalHInftyMatrixDisk B z)ᴴ c).trans ?_
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
    (norm_nonneg c)
  rw [Matrix.conjTranspose_apply, norm_star, evalHInftyMatrixDisk_apply]
  exact evalHInftyDisk_norm_le (B i j) hz
private lemma sum_sq_ge_of_sum_le {q : ℕ} (u : Fin q → ℝ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ ∑ j : Fin q, u j) : S ^ 2 ≤ ((q : ℝ) + 1) * ∑ j : Fin q, (u j) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q ↦ (1 : ℝ)) u
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have h1 : S ^ 2 ≤ (∑ j : Fin q, u j) ^ 2 := (sq_le_sq₀ hS0 (hS0.trans hS)).mpr hS
  have h2 : (q : ℝ) * ∑ j : Fin q, (u j) ^ 2 ≤ ((q : ℝ) + 1) * ∑ j : Fin q, (u j) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))
  exact h1.trans (hcs.trans h2)
private lemma isHermitian_sum_mul_conjTranspose {m q : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ) : (∑ j : Fin q, A j * (A j)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
private lemma re_inner_sum_mul_conjTranspose {m q : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    RCLike.re ⟪x, Matrix.toEuclideanLin (∑ j : Fin q, A j * (A j)ᴴ) x⟫_ℂ =
      ∑ j : Fin q, ‖Matrix.toEuclideanLin (A j)ᴴ x‖ ^ 2 := by
  have hmap : Matrix.toEuclideanLin (∑ j : Fin q, A j * (A j)ᴴ) x =
      ∑ j : Fin q, Matrix.toEuclideanLin (A j) (Matrix.toEuclideanLin (A j)ᴴ x) := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmap, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
private lemma det_sum_mul_conjTranspose_ge_of_lowerBound {m q : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ) {η : ℝ} (_hη : 0 < η)
    (hlow : ∀ c : EuclideanSpace ℂ (Fin m),
      η ^ 2 * ‖c‖ ^ 2 ≤ ∑ j : Fin q, ‖Matrix.toEuclideanLin (A j)ᴴ c‖ ^ 2) :
    η ^ (2 * m) ≤ ‖(∑ j : Fin q, A j * (A j)ᴴ).det‖ := by
  set H := ∑ j : Fin q, A j * (A j)ᴴ; have hH : H.IsHermitian := isHermitian_sum_mul_conjTranspose A
  have heig (i : Fin m) : η ^ 2 ≤ hH.eigenvalues i := by
    let v := hH.eigenvectorBasis i; have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hre : RCLike.re ⟪v, H.toEuclideanLin v⟫_ℂ = hH.eigenvalues i := by
      rw [hH.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv_norm]; simp
    have h1 := hlow v
    rwa [hv_norm, one_pow, mul_one, ← re_inner_sum_mul_conjTranspose A v, hre] at h1
  rw [hH.det_eq_prod_eigenvalues, norm_prod, pow_mul]
  calc (η ^ 2) ^ m
      = ∏ _ : Fin m, η ^ 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin m, ‖(hH.eigenvalues i : ℂ)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg η) fun i _ ↦ by
          rw [Complex.norm_of_nonneg ((sq_nonneg η).trans (heig i))]; exact heig i
private lemma det_sum_mul_conjTranspose_eq_sum_minors {m q : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ) : (∑ j : Fin q, A j * (A j)ᴴ).det =
      ∑ α : Fin m → Fin q × Fin m, (Matrix.of fun i k : Fin m ↦ A (α k).1 i (α k).2).det *
          ∏ k : Fin m, star (A (α k).1 k (α k).2) := by
  have hentry (r s : Fin m) : (∑ j : Fin q, A j * (A j)ᴴ) r s =
      ∑ p : Fin q × Fin m, A p.1 r p.2 * star (A p.1 s p.2) := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact (Fintype.sum_prod_type fun p : Fin q × Fin m ↦ A p.1 r p.2 * star (A p.1 s p.2)).symm
  rw [Matrix.det_apply]
  simp_rw [hentry, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.det_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Matrix.of_apply, smul_mul_assoc]
private def coronaMinorMatrix {m q : ℕ} (F : Fin q → HInftyMatrix m m)
    (α : Fin m → Fin q × Fin m) : HInftyMatrix m m :=
  Matrix.of fun i k ↦ F (α k).1 i (α k).2
private def coronaCofactorMatrix {m q : ℕ} (F : Fin q → HInftyMatrix m m)
    (α : Fin m → Fin q × Fin m) (j : Fin q) : HInftyMatrix m m :=
  Matrix.of fun r s ↦ ∑ l : Fin m, if α l = (j, r) then (coronaMinorMatrix F α).adjugate l s else 0
private lemma sum_mul_coronaCofactorMatrix {m q : ℕ} (F : Fin q → HInftyMatrix m m)
    (α : Fin m → Fin q × Fin m) : ∑ j : Fin q, F j * coronaCofactorMatrix F α j =
      (coronaMinorMatrix F α).det • (1 : HInftyMatrix m m) := by
  rw [← Matrix.mul_adjugate (coronaMinorMatrix F α)]
  refine Matrix.ext fun i s ↦ ?_
  simp only [Matrix.sum_apply, Matrix.mul_apply, coronaCofactorMatrix, Matrix.of_apply,
    Finset.mul_sum, mul_ite, mul_zero]
  have hswap : (∑ x : Fin q, ∑ x_1 : Fin m, ∑ x_2 : Fin m,
        if α x_2 = (x, x_1) then F x i x_1 * (coronaMinorMatrix F α).adjugate x_2 s else 0) =
      ∑ l : Fin m, ∑ p : Fin q × Fin m,
        if α l = p then F p.1 i p.2 * (coronaMinorMatrix F α).adjugate l s else 0 := by
    rw [Finset.sum_comm]
    calc (∑ x_1 : Fin m, ∑ x : Fin q, ∑ x_2 : Fin m,
          if α x_2 = (x, x_1) then F x i x_1 * (coronaMinorMatrix F α).adjugate x_2 s else 0)
        = ∑ x_1 : Fin m, ∑ l : Fin m, ∑ x : Fin q,
            if α l = (x, x_1) then F x i x_1 * (coronaMinorMatrix F α).adjugate l s else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin m, ∑ x_1 : Fin m, ∑ x : Fin q,
            if α l = (x, x_1) then F x i x_1 * (coronaMinorMatrix F α).adjugate l s else 0 :=
          Finset.sum_comm
      _ = ∑ l : Fin m, ∑ p : Fin q × Fin m,
            if α l = p then F p.1 i p.2 * (coronaMinorMatrix F α).adjugate l s else 0 :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.sum_comm]
            exact (Fintype.sum_prod_type fun p : Fin q × Fin m ↦
              if α l = p then F p.1 i p.2 * (coronaMinorMatrix F α).adjugate l s else 0).symm
  rw [hswap]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Finset.sum_ite_eq, coronaMinorMatrix]
/-- **Theorem 2.6 (`matrixcorona`, Fuhrmann–Vasyunin Matrix Corona Theorem, lines 517–525 of
`arXiv:2203.01301v3`)**: for $F_1, \dots, F_q \in (H^\infty)^{m \times m}$, there exist $B_1, \dots,
B_q \in (H^\infty)^{m \times m}$ such that $\sum_{j=1}^q F_j(z) B_j(z) = I_{\mathbb{C}^m}$ on
$\mathbb{D}$ if and only if there exists $\eta > 0$ such that $\sum_{j=1}^q \|F_j(z)^* c\|^2 \ge
\eta^2 \|c\|^2$ on $\mathbb{D}$. -/
theorem hInftyMatrix_corona_iff {m q : ℕ} (F : Fin q → HInftyMatrix m m) :
    (∃ B : Fin q → HInftyMatrix m m, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ∑ j : Fin q, evalHInftyMatrixDisk (F j) z * evalHInftyMatrixDisk (B j) z = 1) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
          η ^ 2 * ‖c‖ ^ 2 ≤
            ∑ j : Fin q, ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ ^ 2 := by
  constructor
  · rintro ⟨B, hB⟩
    let M : ℝ := 1 + ∑ j : Fin q, ∑ r : Fin m, ∑ s : Fin m, ‖hardyMultiplierToHInfty (B j s r)‖
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hq_pos : 0 < (q : ℝ) + 1 := by positivity
    let η : ℝ := 1 / (Real.sqrt ((q : ℝ) + 1) * M)
    have hη_pos : 0 < η := div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr hq_pos) hM_pos)
    refine ⟨η, hη_pos, fun z hz c ↦ ?_⟩
    have hconj : ∑ j : Fin q,
        (evalHInftyMatrixDisk (B j) z)ᴴ * (evalHInftyMatrixDisk (F j) z)ᴴ = 1 := by
      simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose (hB z hz)
    have hc_eq : c = ∑ j : Fin q, Matrix.toEuclideanLin (evalHInftyMatrixDisk (B j) z)ᴴ
          (Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c) := by
      have h1 := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ ↦ Matrix.toEuclideanLin A c) hconj
      have h1_rhs : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℂ) c = c := by
        simp [Matrix.toEuclideanLin]
      rw [h1_rhs, map_sum, LinearMap.sum_apply] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same])
    have hnorm_c : ‖c‖ ≤ M * ∑ j : Fin q,
        ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ := by
      calc ‖c‖ ≤ ∑ j : Fin q, ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (B j) z)ᴴ
              (Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c)‖ := by
            conv_lhs => rw [hc_eq]
            exact norm_sum_le _ _
        _ ≤ ∑ j : Fin q, M * ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ :=
            Finset.sum_le_sum fun j _ ↦
              (norm_toEuclideanLin_conjTranspose_evalHInftyMatrixDisk_le (B j) hz _).trans <|
                mul_le_mul_of_nonneg_right
                  ((Finset.single_le_sum (f := fun j' : Fin q ↦
                      ∑ r : Fin m, ∑ s : Fin m, ‖hardyMultiplierToHInfty (B j' s r)‖)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
                  (norm_nonneg _)
        _ = M * ∑ j : Fin q, ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ := by
            rw [← Finset.mul_sum]
    have hsum_le : ‖c‖ / M ≤ ∑ j : Fin q,
        ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ := by
      rwa [div_le_iff₀ hM_pos, mul_comm]
    have hsq := sum_sq_ge_of_sum_le
      (fun j ↦ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖)
      (div_nonneg (norm_nonneg c) hM_pos.le) hsum_le
    have hη_sq : η ^ 2 = 1 / (((q : ℝ) + 1) * M ^ 2) := by
      dsimp [η]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hq_pos.le]
    rw [hη_sq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos hq_pos (sq_pos_of_pos hM_pos))]
    rw [div_pow ‖c‖ M 2, div_le_iff₀ (sq_pos_of_pos hM_pos)] at hsq; linarith
  · rintro ⟨η, hη, hlow⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ Subsingleton.elim _ _⟩
    · have hq : 0 < q := by
        by_contra! hq0; have hq_eq : q = 0 := Nat.le_zero.mp hq0; subst hq_eq
        let c₀ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
        have hc₀ : ‖c₀‖ = 1 := by simp [c₀]
        have h0 := hlow 0 (Metric.mem_ball_self zero_lt_one) c₀
        rw [hc₀, one_pow, mul_one, Finset.univ_eq_empty, Finset.sum_empty] at h0
        linarith [sq_pos_of_pos hη]
      let Idx := Fin m → Fin q × Fin m
      have hIdx_nonempty : Nonempty Idx := ⟨fun _ ↦ (⟨0, hq⟩, ⟨0, hm⟩)⟩
      let N : ℕ := Fintype.card Idx; have hN_pos : 0 < N := Fintype.card_pos
      let eIdx : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
      let K : ℝ := 1 + ∑ j : Fin q, ∑ i : Fin m, ∑ r : Fin m, ‖hardyMultiplierToHInfty (F j i r)‖
      have hK_pos : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hentry_le (j : Fin q) (i r : Fin m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
          ‖evalHInftyDisk (F j i r) z‖ ≤ K := by
        refine (evalHInftyDisk_norm_le (F j i r) hz).trans ?_
        have h1 := Finset.single_le_sum (f := fun r' : Fin m ↦ ‖hardyMultiplierToHInfty (F j i r')‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
        have h2 := Finset.single_le_sum
          (f := fun i' : Fin m ↦ ∑ r' : Fin m, ‖hardyMultiplierToHInfty (F j i' r')‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have h3 := Finset.single_le_sum
          (f := fun j' : Fin q ↦ ∑ i' : Fin m, ∑ r' : Fin m, ‖hardyMultiplierToHInfty (F j' i' r')‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ j)
        exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left zero_le_one)
      let δ₀ : ℝ := η ^ (2 * m) / ((N : ℝ) * K ^ m); have hδ₀_pos : 0 < δ₀ := div_pos (pow_pos hη _)
        (mul_pos (Nat.cast_pos.mpr hN_pos) (pow_pos hK_pos m))
      let dTuple : Fin N → Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
        fun idx ↦ hardyMultiplierToHInfty (coronaMinorMatrix F (eIdx idx)).det
      have hCorona_low (z : Metric.ball (0 : ℂ) 1) : ∃ idx : Fin N, δ₀ ≤ ‖(dTuple idx).1 z‖ := by
        by_contra! hlt; have hdet_ge := det_sum_mul_conjTranspose_ge_of_lowerBound
          (fun j ↦ evalHInftyMatrixDisk (F j) z.1) hη (hlow z.1 z.2)
        have hdet_eq := det_sum_mul_conjTranspose_eq_sum_minors
          (fun j ↦ evalHInftyMatrixDisk (F j) z.1)
        simp only [evalHInftyMatrixDisk_apply] at hdet_eq; have hprod_le (α : Idx) :
            ‖∏ k : Fin m, star (evalHInftyDisk (F (α k).1 k (α k).2) z.1)‖ ≤ K ^ m := by
          rw [norm_prod]
          calc (∏ k : Fin m, ‖star (evalHInftyDisk (F (α k).1 k (α k).2) z.1)‖)
              ≤ ∏ _ : Fin m, K := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
                  rw [norm_star]; exact hentry_le (α k).1 k (α k).2 z.2
            _ = K ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hminor_lt (α : Idx) :
            ‖(Matrix.of fun i k : Fin m ↦ evalHInftyDisk (F (α k).1 i (α k).2) z.1).det‖ < δ₀ := by
          have heq : (Matrix.of fun i k : Fin m ↦ evalHInftyDisk (F (α k).1 i (α k).2) z.1).det =
              (dTuple (eIdx.symm α)).1 z := by
            dsimp [dTuple]
            rw [← evalHInftyDisk_mem_ball, eIdx.apply_symm_apply, evalHInftyMatrixDisk_det _ z.2]
            congr 1; exact Matrix.ext fun i k ↦ by simp [coronaMinorMatrix]
          rw [heq]; exact hlt (eIdx.symm α)
        have hsum_lt : ‖(∑ j : Fin q,
              evalHInftyMatrixDisk (F j) z.1 * (evalHInftyMatrixDisk (F j) z.1)ᴴ).det‖ <
              η ^ (2 * m) := by
          rw [hdet_eq]
          calc ‖∑ α : Idx,
                (Matrix.of fun i k : Fin m ↦ evalHInftyDisk (F (α k).1 i (α k).2) z.1).det *
                  ∏ k : Fin m, star (evalHInftyDisk (F (α k).1 k (α k).2) z.1)‖
              ≤ ∑ α : Idx,
                  ‖(Matrix.of fun i k : Fin m ↦ evalHInftyDisk (F (α k).1 i (α k).2) z.1).det‖ *
                    ‖∏ k : Fin m, star (evalHInftyDisk (F (α k).1 k (α k).2) z.1)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ by rw [norm_mul])
            _ < ∑ _ : Idx, δ₀ * K ^ m :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ ↦
                  (mul_le_mul_of_nonneg_left (hprod_le α) (norm_nonneg _)).trans_lt
                    (mul_lt_mul_of_pos_right (hminor_lt α) (pow_pos hK_pos m))
            _ = η ^ (2 * m) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hN_ne : (Fintype.card Idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
                have hK_ne : K ^ m ≠ 0 := (pow_pos hK_pos m).ne'; dsimp [δ₀, N]; field_simp
        exact not_le_of_gt hsum_lt hdet_ge
      obtain ⟨G, hG⟩ := Complex.carleson_corona_HInftyBanachAlg_ball hN_pos hδ₀_pos
        dTuple hCorona_low
      let g : Idx → TauCeti.hardyMultiplierAlgebra :=
        fun α ↦ hardyMultiplierToHInfty.symm (G (eIdx.symm α))
      have hg_sum : ∑ α : Idx, (coronaMinorMatrix F α).det * g α = 1 := by
        apply hardyMultiplierToHInfty.injective; rw [map_sum, map_one, ← hG, ← eIdx.sum_comp]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp [g, dTuple]; rw [map_mul, eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply]
      let B : Fin q → HInftyMatrix m m := fun j ↦ ∑ α : Idx, g α • coronaCofactorMatrix F α j
      refine ⟨B, (hInftyMatrix_bezout_iff_evalDisk F B).mp ?_⟩
      calc (∑ j : Fin q, F j * B j)
          = ∑ j : Fin q, ∑ α : Idx, g α • (F j * coronaCofactorMatrix F α j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp [B]; rw [Matrix.mul_sum]
              exact Finset.sum_congr rfl fun α _ ↦ Matrix.mul_smul (F j) (g α) _
        _ = ∑ α : Idx, g α • ∑ j : Fin q, F j * coronaCofactorMatrix F α j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ (Finset.smul_sum).symm
        _ = ∑ α : Idx, ((coronaMinorMatrix F α).det * g α) • (1 : HInftyMatrix m m) :=
            Finset.sum_congr rfl fun α _ ↦ by rw [sum_mul_coronaCofactorMatrix, smul_smul, mul_comm]
        _ = (∑ α : Idx, (coronaMinorMatrix F α).det * g α) • (1 : HInftyMatrix m m) := by
            rw [← Finset.sum_smul]
        _ = 1 := by rw [hg_sum, one_smul]
/-- Algebraic form of Theorem 2.6 (`matrixcorona`): $\sum_{j=1}^q F_j B_j = 1$ in $(H^\infty)^{m
\times m}$ if and only if $\sum_{j=1}^q F_j(z) F_j(z)^* \ge \eta^2 I_{\mathbb{C}^m}$ uniformly on
$\mathbb{D}$. -/
theorem hInftyMatrix_alg_corona_iff {m q : ℕ} (F : Fin q → HInftyMatrix m m) :
    (∃ B : Fin q → HInftyMatrix m m, ∑ j : Fin q, F j * B j = 1) ↔ ∃ η : ℝ, 0 < η ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m), η ^ 2 * ‖c‖ ^ 2 ≤
            ∑ j : Fin q, ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F j) z)ᴴ c‖ ^ 2 := by
  simp_rw [hInftyMatrix_bezout_iff_evalDisk]; exact hInftyMatrix_corona_iff F
/-! ### Section 2: Proposition 2.7 (`manyy`) -/
/-- The vector $\vec{c}_z = \vec{c} k_z \in (H^2)^m$ formed by scaling the normalized Szegő
reproducing kernel $k_z \in H^2$ at $z \in B(0, 1)$ by $\vec{c} \in \mathbb{C}^m$ (lines 547–555 of
`arXiv:2203.01301v3`). -/
noncomputable def vecNormalizedKernel {m : ℕ}
    (w : Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin m)) : FinHardySpace m :=
  ∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
    (c i • NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w))
@[simp] theorem vecNormalizedKernel_apply {m : ℕ}
    (w : Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    vecNormalizedKernel w c i =
      c i • NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w) := by
  simp only [vecNormalizedKernel, lp.coeFn_sum, Finset.sum_apply,
    lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · exact lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _
  · intro j _ hji; exact lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 j _ hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi
theorem norm_vecNormalizedKernel {m : ℕ}
    (w : Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin m)) :
    ‖vecNormalizedKernel w c‖ = ‖c‖ := by
  have hsq : ‖vecNormalizedKernel w c‖ ^ 2 = ‖c‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (vecNormalizedKernel w c)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at h1
    simp only [Real.rpow_two, vecNormalizedKernel_apply, norm_smul,
      TauCeti.HardySpace.norm_normalize_reproducingKernel, mul_one] at h1
    exact h1.trans (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℂ) c).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- Action of $T_{F^*}$ on $\vec{c}_z = \vec{c} k_z$: $T_{F^*}(\vec{c} k_z) = (F(z)^* \vec{c}) k_z$
(line 549 of `arXiv:2203.01301v3`). -/
theorem matrixToeplitzStar_vecNormalizedKernel {m k : ℕ}
    (F : HInftyMatrix m k) (w : Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin m)) :
    matrixToeplitzStar F (vecNormalizedKernel w c) =
      vecNormalizedKernel w (Matrix.toEuclideanLin (evalHInftyMatrixDisk F w.1)ᴴ c) := by
  ext1; ext1 j; rw [matrixToeplitzStar_apply, vecNormalizedKernel_apply]
  have hcoord : (Matrix.toEuclideanLin (evalHInftyMatrixDisk F w.1)ᴴ c) j =
      ∑ i : Fin m, star (evalHInftyDisk (F i j) w.1) * c i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecNormalizedKernel_apply, TauCeti.HardySpace.normalize_reproducingKernel,
    map_smul, map_smul, ← TauCeti.adjoint_toeplitz (F i j).1,
    TauCeti.adjoint_toeplitz_reproducingKernel (F i j).2 w, ← evalHInftyDisk_def]
  simp only [RCLike.star_def, smul_smul]; congr 1; ring
/-- Norm identity $\|T_{F^*}(\vec{c} k_z)\|_{(H^2)^k} = \|F(z)^* \vec{c}\|_{\mathbb{C}^k}$
(equations `(551)`–`(554)` of `arXiv:2203.01301v3`). -/
theorem norm_matrixToeplitzStar_vecNormalizedKernel {m k : ℕ}
    (F : HInftyMatrix m k) (w : Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin m)) :
    ‖matrixToeplitzStar F (vecNormalizedKernel w c)‖ =
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F w.1)ᴴ c‖ := by
  rw [matrixToeplitzStar_vecNormalizedKernel, norm_vecNormalizedKernel]
private def colSliceHInftyMatrix {m k : ℕ} (F : HInftyMatrix m k) (i₀ : Fin m) (j : Fin k) :
    HInftyMatrix m m := Matrix.of fun r s ↦ if s = i₀ then F r j else 0
private lemma sum_norm_toEuclideanLin_colSliceHInftyMatrix_sq {m k : ℕ}
    (F : HInftyMatrix m k) (i₀ : Fin m) (z : ℂ) (c : EuclideanSpace ℂ (Fin m)) : (∑ j : Fin k,
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (colSliceHInftyMatrix F i₀ j) z)ᴴ c‖ ^ 2) =
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ ℂ)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℂ), Finset.sum_eq_single i₀]
  · congr 1; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      colSliceHInftyMatrix]
  · intro s _ hs
    have h0 : (Matrix.toEuclideanLin (evalHInftyMatrixDisk (colSliceHInftyMatrix F i₀ j) z)ᴴ c) s =
        0 := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        colSliceHInftyMatrix, hs]
    rw [h0, norm_zero, sq, mul_zero]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
private lemma exists_hInftyMatrix_bezout_of_pointwise_lowerBound {m k : ℕ}
    (Θ : HInftyMatrix m m) (F : HInftyMatrix m k)
    (h : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
        η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) :
    ∃ (A : HInftyMatrix k m) (B : HInftyMatrix m m), F * A + Θ * B = 1 := by
  rcases h with ⟨η, hη, hlow⟩; rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  · let i₀ : Fin m := ⟨0, hm⟩; let G : Fin (k + 1) → HInftyMatrix m m :=
      Fin.snoc (fun j : Fin k ↦ colSliceHInftyMatrix F i₀ j) Θ
    have hG_low : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m), η ^ 2 * ‖c‖ ^ 2 ≤
          ∑ idx : Fin (k + 1), ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (G idx) z)ᴴ c‖ ^ 2 :=
      fun z hz c ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [G, Fin.snoc_castSucc, Fin.snoc_last,
          sum_norm_toEuclideanLin_colSliceHInftyMatrix_sq]; exact hlow z hz c
    obtain ⟨B_seq, hB_seq⟩ := (hInftyMatrix_alg_corona_iff G).mpr ⟨η, hη, hG_low⟩
    let A : HInftyMatrix k m := Matrix.of fun j s ↦ B_seq j.castSucc i₀ s
    let B : HInftyMatrix m m := B_seq (Fin.last k); refine ⟨A, B, ?_⟩
    rw [Fin.sum_univ_castSucc] at hB_seq; simp only [G, Fin.snoc_castSucc, Fin.snoc_last] at hB_seq
    have hFA : (∑ j : Fin k, colSliceHInftyMatrix F i₀ j * B_seq j.castSucc) = F * A := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.sum_apply, Matrix.mul_apply, colSliceHInftyMatrix, A,
        Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [hFA] at hB_seq
private lemma toeplitz_lowerBound_of_hInftyMatrix_bezout {m k : ℕ}
    (Θ : HInftyMatrix m m) (F : HInftyMatrix m k)
    {A : HInftyMatrix k m} {B : HInftyMatrix m m} (hbez : F * A + Θ * B = 1) :
    ∃ δ > (0 : ℝ), ∀ h ∈ vecModelSpace Θ, δ * ‖h‖ ≤ ‖matrixToeplitzStar F h‖ := by
  have htoep : (matrixToeplitzStar A).comp (matrixToeplitzStar F) +
      (matrixToeplitzStar B).comp (matrixToeplitzStar Θ) =
      ContinuousLinearMap.id ℂ (FinHardySpace m) := by
    have h1 : matrixToeplitz (F * A + Θ * B) = (matrixToeplitz F).comp (matrixToeplitz A) +
          (matrixToeplitz Θ).comp (matrixToeplitz B) := by
      rw [matrixToeplitz_comp_matrixToeplitz, matrixToeplitz_comp_matrixToeplitz]
      ext1 h; ext1; ext1 i; simp [matrixToeplitz_apply, map_add, Finset.sum_add_distrib]
    have h2 : matrixToeplitz (1 : HInftyMatrix m m) =
        ContinuousLinearMap.id ℂ (FinHardySpace m) := by
      have hone : (1 : HInftyMatrix m m) =
          constHInftyMatrix (1 : Matrix (Fin m) (Fin m) ℂ) := Matrix.ext fun i j ↦ by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      ext1 h; ext1; ext1 i; rw [hone, matrixToeplitz_constHInftyMatrix_apply]
      simp [Matrix.one_apply]
    have h3 := congrArg ContinuousLinearMap.adjoint (h1.symm.trans (hbez ▸ h2))
    simpa only [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id,
      matrixToeplitzStar_def] using h3
  let M : ℝ := ‖matrixToeplitzStar A‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [norm_nonneg (matrixToeplitzStar A)]
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun h hh ↦ ?_⟩
  have hΘh : matrixToeplitzStar Θ h = 0 := by
    rwa [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker] at hh
  have hh_eq : h = matrixToeplitzStar A (matrixToeplitzStar F h) := by
    have h1 := DFunLike.congr_fun htoep h
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hΘh, map_zero, add_zero] using h1.symm
  rw [inv_mul_le_iff₀ hM_pos]
  calc ‖h‖ = ‖matrixToeplitzStar A (matrixToeplitzStar F h)‖ := by rw [← hh_eq]
    _ ≤ ‖matrixToeplitzStar A‖ * ‖matrixToeplitzStar F h‖ := (matrixToeplitzStar A).le_opNorm _
    _ ≤ M * ‖matrixToeplitzStar F h‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
/-- **Proposition 2.7 `(1) ↔ (2)`** (`manyy`, lines 528–560 of `arXiv:2203.01301v3`): for a rigid
matrix $\Theta \in (H^\infty)^{m \times m}$ and $F \in (H^\infty)^{m \times k}$, $T_{F^*}$ is
bounded below on $K_\Theta$ if and only if $\|F(z)^* c\|^2 + \|\Theta(z)^* c\|^2 \ge \eta^2 \|c\|^2$
for some $\eta > 0$ and all $z \in \mathbb{D}$, $c \in \mathbb{C}^m$. -/
theorem toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (F : HInftyMatrix m k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ vecModelSpace Θ, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
          η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
              ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2 := by
  have h1_iff :
      (∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ vecModelSpace Θ, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2) ↔
        (∃ δ > (0 : ℝ), ∀ h ∈ vecModelSpace Θ, δ * ‖h‖ ≤ ‖matrixToeplitzStar F h‖) := by
    refine ⟨fun ⟨δ, hδ, hb⟩ ↦ ⟨δ, hδ, fun h hh ↦ ?_⟩, fun ⟨δ, hδ, hb⟩ ↦ ⟨δ, hδ, fun h hh ↦ ?_⟩⟩
    · have hsq : (δ * ‖h‖) ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2 := by rw [mul_pow]; exact hb h hh
      exact (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg h)) (norm_nonneg _)).mp hsq
    · rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg h)) (norm_nonneg _)).mpr (hb h hh)
  rw [h1_iff]; constructor
  · intro h1; obtain ⟨ε, hε, hbound⟩ := (toeplitz_lowerBound_on_vecModelSpace_iff hΘ F).mp h1
    refine ⟨ε / Real.sqrt 2, div_pos hε (Real.sqrt_pos.mpr zero_lt_two), fun z hz c ↦ ?_⟩
    have htest := hbound (vecNormalizedKernel ⟨z, hz⟩ c)
    rw [norm_vecNormalizedKernel, norm_matrixToeplitzStar_vecNormalizedKernel,
      norm_matrixToeplitzStar_vecNormalizedKernel] at htest
    have hsq : (ε * ‖c‖) ^ 2 ≤ (‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg c)) (by positivity)).mpr htest
    set u := ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖
    set v := ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖
    have huv : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by linarith [sq_nonneg (u - v)]
    rw [div_pow, Real.sq_sqrt zero_le_two, div_mul_eq_mul_div, div_le_iff₀ zero_lt_two]
    rw [mul_pow] at hsq; linarith
  · intro h2; obtain ⟨A, B, hbez⟩ := exists_hInftyMatrix_bezout_of_pointwise_lowerBound Θ F h2
    exact toeplitz_lowerBound_of_hInftyMatrix_bezout Θ F hbez
/-- **Proposition 2.7 `(2) ↔ (3)`** (`manyy`, lines 528–584 of `arXiv:2203.01301v3`): for a rigid
matrix $\Theta \in (H^\infty)^{m \times m}$ and $F \in (H^\infty)^{m \times k}$, $F(z) F(z)^* +
\Theta(z) \Theta(z)^* \ge \eta^2 I_{\mathbb{C}^m}$ uniformly on $\mathbb{D}$ if and only if there
exist $A \in (H^\infty)^{k \times m}$ and $B \in (H^\infty)^{m \times m}$ such that $F(z) A(z) +
\Theta(z) B(z) = I_{\mathbb{C}^m}$ for all $z \in \mathbb{D}$. -/
theorem pointwise_lowerBound_iff_exists_hInftyMatrix_bezout {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (F : HInftyMatrix m k) :
    (∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m), η ^ 2 * ‖c‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) ↔
      ∃ (A : HInftyMatrix k m) (B : HInftyMatrix m m), ∀ z ∈ Metric.ball (0 : ℂ) 1,
          evalHInftyMatrixDisk F z * evalHInftyMatrixDisk A z +
            evalHInftyMatrixDisk Θ z * evalHInftyMatrixDisk B z = 1 := by
  constructor
  · intro h2; obtain ⟨A, B, hbez⟩ := exists_hInftyMatrix_bezout_of_pointwise_lowerBound Θ F h2
    refine ⟨A, B, fun z hz ↦ ?_⟩
    simpa only [evalHInftyMatrixDisk_add _ _ hz, evalHInftyMatrixDisk_mul _ _ hz,
      evalHInftyMatrixDisk_one hz] using
      congrArg (fun M : HInftyMatrix m m ↦ evalHInftyMatrixDisk M z) hbez
  · rintro ⟨A, B, hAB⟩; rw [← toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound hΘ F]
    have hbez : F * A + Θ * B = 1 := eq_of_forall_evalHInftyMatrixDisk_eq fun z hz ↦ by
      simpa only [evalHInftyMatrixDisk_add _ _ hz, evalHInftyMatrixDisk_mul _ _ hz,
        evalHInftyMatrixDisk_one hz] using hAB z hz
    obtain ⟨δ, hδ, hb⟩ := toeplitz_lowerBound_of_hInftyMatrix_bezout Θ F hbez
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩; rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg h)) (norm_nonneg _)).mpr (hb h hh)
/-- **Proposition 2.7 `(1) ↔ (3)`** (`manyy`, lines 528–584 of `arXiv:2203.01301v3`). -/
theorem toeplitz_lowerBound_sq_on_vecModelSpace_iff_exists_hInftyMatrix_bezout {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (F : HInftyMatrix m k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ vecModelSpace Θ, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2) ↔
      ∃ (A : HInftyMatrix k m) (B : HInftyMatrix m m), ∀ z ∈ Metric.ball (0 : ℂ) 1,
          evalHInftyMatrixDisk F z * evalHInftyMatrixDisk A z +
            evalHInftyMatrixDisk Θ z * evalHInftyMatrixDisk B z = 1 :=
  (toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound hΘ F).trans
    (pointwise_lowerBound_iff_exists_hInftyMatrix_bezout hΘ F)

/-! ### Section 3: Theorem 2.8 (`coronaframe`) -/
/-- The $j$-th column $\vec{f}_j \in (H^\infty)^m \subset (H^2)^m$ of an analytic multiplier matrix
$F = [\vec{f}_1, \dots, \vec{f}_k] \in (H^\infty)^{m \times k}$ (Theorem 2.8, line 594 of
`arXiv:2203.01301v3`). -/
noncomputable def hInftyMatrixCol {m k : ℕ} (F : HInftyMatrix m k) (j : Fin k) : FinHardySpace m :=
  ∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
    (TauCeti.toeplitz (F i j).1 (TauCeti.hardyBasis 0))
@[simp] theorem hInftyMatrixCol_apply {m k : ℕ} (F : HInftyMatrix m k) (j : Fin k) (i : Fin m) :
    hInftyMatrixCol F j i = TauCeti.toeplitz (F i j).1 (TauCeti.hardyBasis 0) := by
  simp only [hInftyMatrixCol, lp.coeFn_sum, Finset.sum_apply, lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · exact lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _
  · intro r _ hri
    exact lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 r _ hri.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi
theorem hInftyMatrixCol_eq_matrixToeplitz_vecHardyStdBasis {m k : ℕ}
    (F : HInftyMatrix m k) (j : Fin k) :
    hInftyMatrixCol F j = matrixToeplitz F (vecHardyStdBasis j) := by
  ext1; ext1 i; rw [hInftyMatrixCol_apply, matrixToeplitz_apply, Finset.sum_eq_single j]
  · rw [vecHardyStdBasis_def, lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace)]
  · intro s _ hsj
    rw [vecHardyStdBasis_def,
      lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hsj, map_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj
/-- Shift powers of the $j$-th column of $F$ coincide with the action of $T_F$ on the orthonormal
shift orbit basis `vecHardyOrbitBasis (Fin k)`. -/
theorem finHardyShift_pow_hInftyMatrixCol {m k : ℕ} (F : HInftyMatrix m k) (n : ℕ) (j : Fin k) :
    (finHardyShift m ^ n) (hInftyMatrixCol F j) =
      matrixToeplitz F (vecHardyOrbitBasis (Fin k) (n, j)) := by
  rw [hInftyMatrixCol_eq_matrixToeplitz_vecHardyStdBasis, vecHardyOrbitBasis_apply]
  induction n with
  | zero => simp
  | succ r ih =>
    have h1 : (finHardyShift m ^ (r + 1)) (matrixToeplitz F (vecHardyStdBasis j)) =
        finHardyShift m ((finHardyShift m ^ r) (matrixToeplitz F (vecHardyStdBasis j))) := by
      rw [pow_succ']; rfl
    have h2 : (vecUnilateralShift (Fin k) ^ (r + 1)) (vecHardyStdBasis j) =
        finHardyShift k ((vecUnilateralShift (Fin k) ^ r) (vecHardyStdBasis j)) := by
      rw [pow_succ']; rfl
    rw [h1, ih, finHardyShift_matrixToeplitz_apply, ← h2]
/-- Equation `(2.8)` (lines 606–609 of `arXiv:2203.01301v3`): when $\vec{g}_j = P_{K_\Theta}
\vec{f}_j$ for the columns $\vec{f}_j$ of $F \in (H^\infty)^{m \times k}$, $T_{G^*}|_{K_\Theta} =
T_{F^*}|_{K_\Theta}$ on $(H^\infty)^m \cap K_\Theta$. -/
theorem colMatrixToeplitzStar_eq_matrixToeplitzStar_of_eq_starProjection {m k : ℕ}
    (Θ : HInftyMatrix m m) (F : HInftyMatrix m k) (g : Fin k → vecModelSpace Θ) (hg : ∀ j : Fin k,
      (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j))
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) (hhK : h ∈ vecModelSpace Θ) :
    colMatrixToeplitzStar (fun j ↦ (g j).1) h = matrixToeplitzStar F h := by
  ext1; ext1 j; rw [colMatrixToeplitzStar_apply]
  have horth : hInftyMatrixCol F j - (g j).1 ∈ (vecModelSpace Θ)ᗮ := by
    rw [hg j]; exact Submodule.sub_starProjection_mem_orthogonal (hInftyMatrixCol F j)
  have hzero := vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_orthogonal Θ horth hh hhK
  rw [vecSymbolToeplitzStar_sub_left, sub_eq_zero] at hzero
  let Fj : HInftyMatrix m 1 := Matrix.of fun i _ ↦ F i j
  rw [← hzero, vecSymbolToeplitzStar_eq_matrixToeplitzStar Fj (hInftyMatrixCol F j)
    (fun i ↦ hInftyMatrixCol_apply F j i) hh]
  simp only [matrixToeplitzStar_apply, Fj, Matrix.of_apply]
/-- When $\vec{g}_j = P_{K_\Theta} \vec{f}_j$ for the columns of $F \in (H^\infty)^{m \times k}$,
the inner products $\langle S_\Theta^n \vec{g}_j, x \rangle_{K_\Theta}$ are the expansion
coefficients of $T_{F^*} x$ in `vecHardyOrbitBasis (Fin k)`. -/
theorem inner_unilateralOrbit_vecCompressedShift_eq_repr_matrixToeplitzStar {m k : ℕ}
    (Θ : HInftyMatrix m m) (F : HInftyMatrix m k) (g : Fin k → vecModelSpace Θ) (hg : ∀ j : Fin k,
      (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j))
    (p : ℕ × Fin k) (x : vecModelSpace Θ) : ⟪unilateralOrbit (vecCompressedShift Θ) g p, x⟫_ℂ =
      (vecHardyOrbitBasis (Fin k)).repr (matrixToeplitzStar F x.1) p := by
  rcases p with ⟨n, j⟩
  have hgj : g j = (vecModelSpace Θ).orthogonalProjectionOnto (hInftyMatrixCol F j) :=
    Subtype.ext (hg j)
  rw [unilateralOrbit_apply, hgj, Submodule.coe_inner, vecCompressedShift_def,
    compressedVecShift_pow_starProjection (isVecShiftCoinvariant_vecModelSpace Θ) n
      (hInftyMatrixCol F j)]
  have horth := (Submodule.mem_orthogonal (vecModelSpace Θ) _).mp
    (Submodule.sub_starProjection_mem_orthogonal
      ((finHardyShift m ^ n) (hInftyMatrixCol F j))) x.1 x.2
  rw [inner_sub_right, sub_eq_zero] at horth
  have hproj : ⟪(vecModelSpace Θ).starProjection ((finHardyShift m ^ n) (hInftyMatrixCol F j)),
      x.1⟫_ℂ = ⟪(finHardyShift m ^ n) (hInftyMatrixCol F j), x.1⟫_ℂ :=
    (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) horth).symm.trans
      (inner_conj_symm _ _))
  rw [hproj, finHardyShift_pow_hInftyMatrixCol F n j, ← ContinuousLinearMap.adjoint_inner_right,
    ← matrixToeplitzStar_def, HilbertBasis.repr_apply_apply]
/-- Parseval identity on all of $K_\Theta$: when $\vec{g}_j = P_{K_\Theta} \vec{f}_j$ for the
columns of $F \in (H^\infty)^{m \times k}$, $\sum_{(n, j)} |\langle S_\Theta^n \vec{g}_j, x
\rangle_{K_\Theta}|^2 = \|T_{F^*} x\|_{(H^2)^k}^2$ for every $x \in K_\Theta$. -/
theorem tsum_norm_inner_unilateralOrbit_vecCompressedShift_sq_eq {m k : ℕ}
    (Θ : HInftyMatrix m m) (F : HInftyMatrix m k) (g : Fin k → vecModelSpace Θ) (hg : ∀ j : Fin k,
      (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j))
    (x : vecModelSpace Θ) :
    Summable (fun p : ℕ × Fin k ↦ ‖⟪unilateralOrbit (vecCompressedShift Θ) g p, x⟫_ℂ‖ ^ 2) ∧
      (∑' p : ℕ × Fin k, ‖⟪unilateralOrbit (vecCompressedShift Θ) g p, x⟫_ℂ‖ ^ 2) =
        ‖matrixToeplitzStar F x.1‖ ^ 2 := by
  let c : lp (fun _ : ℕ × Fin k ↦ ℂ) 2 :=
    (vecHardyOrbitBasis (Fin k)).repr (matrixToeplitzStar F x.1)
  have hc_eq (p : ℕ × Fin k) : ⟪unilateralOrbit (vecCompressedShift Θ) g p, x⟫_ℂ = c p :=
    inner_unilateralOrbit_vecCompressedShift_eq_repr_matrixToeplitzStar Θ F g hg p x
  simp_rw [hc_eq]
  have hsum : Summable (fun p : ℕ × Fin k ↦ ‖c p‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htsum : (∑' p : ℕ × Fin k, ‖c p‖ ^ 2) = ‖matrixToeplitzStar F x.1‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    simpa only [Real.rpow_two] using h.symm
  exact ⟨hsum, htsum⟩
private lemma adjoint_finHardyShift_apply_coord {k : ℕ} (y : FinHardySpace k) (j : Fin k) :
    ((finHardyShift k).adjoint y) j = TauCeti.hardyShift.adjoint (y j) := by
  apply ext_inner_left ℂ; intro u; have hsingle : finHardyShift k
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 j u) =
      lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 j
        (TauCeti.hardyShift u) := by
    ext1; ext1 s
    rw [vecUnilateralShift_apply, lp.singleContinuousLinearMap_apply,
      lp.singleContinuousLinearMap_apply]
    by_cases hsj : s = j
    · subst hsj
      rw [lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace),
        lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace)]
    · rw [lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hsj,
        lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hsj, map_zero]
  have hinner (v : TauCeti.HardySpace) (z : FinHardySpace k) :
      ⟪lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 j v, z⟫_ℂ =
        ⟪v, z j⟫_ℂ := by
    rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single j]
    · rw [lp.singleContinuousLinearMap_apply,
        lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace)]
    · intro s _ hsj
      rw [lp.singleContinuousLinearMap_apply,
        lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hsj, inner_zero_left]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hinner u ((finHardyShift k).adjoint y), ContinuousLinearMap.adjoint_inner_right,
    hsingle, hinner (TauCeti.hardyShift u) y, ContinuousLinearMap.adjoint_inner_right]
private lemma inner_vecHardyStdBasis_right {r : ℕ} (z : FinHardySpace r) (s : Fin r) :
    ⟪vecHardyStdBasis s, z⟫_ℂ = ⟪TauCeti.hardyBasis 0, z s⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single s]
  · rw [vecHardyStdBasis_def, lp.single_apply_self (E := fun _ : Fin r ↦ TauCeti.HardySpace)]
  · intro s' _ hs'
    rw [vecHardyStdBasis_def,
      lp.single_apply_ne (E := fun _ : Fin r ↦ TauCeti.HardySpace) 2 s _ hs', inner_zero_left]
  · intro hs; exact absurd (Finset.mem_univ s) hs
private lemma exists_hInftyMatrix_of_intertwining_synthesis {m k : ℕ}
    (Θ : HInftyMatrix m m) (g : Fin k → vecModelSpace Θ) (W : FinHardySpace k →L[ℂ] vecModelSpace Θ)
    (hW_comm : (vecCompressedShift Θ).comp W = W.comp (finHardyShift k))
    (hW_std : ∀ j : Fin k, W (vecHardyStdBasis j) = g j) : ∃ F : HInftyMatrix m k, ∀ j : Fin k,
        (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j) := by
  have hW_adj (x : vecModelSpace Θ) : W.adjoint ⟨(finHardyShift m).adjoint x.1,
        adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
        (finHardyShift k).adjoint (W.adjoint x) := by
    apply ext_inner_left ℂ; intro y; have horth := (Submodule.mem_orthogonal (vecModelSpace Θ) _).mp
      (Submodule.sub_starProjection_mem_orthogonal (finHardyShift m (W y).1)) x.1 x.2
    rw [inner_sub_right, sub_eq_zero] at horth; have hproj : ⟪finHardyShift m (W y).1, x.1⟫_ℂ =
        ⟪(vecModelSpace Θ).starProjection (finHardyShift m (W y).1), x.1⟫_ℂ :=
      (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) horth).trans
        (inner_conj_symm _ _))
    have h1 : ⟪y, W.adjoint ⟨(finHardyShift m).adjoint x.1,
        adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩⟫_ℂ =
        ⟪vecCompressedShift Θ (W y), x⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, Submodule.coe_inner,
        ContinuousLinearMap.adjoint_inner_right, hproj, ← coe_vecCompressedShift_apply,
        ← Submodule.coe_inner]
    have h2 : ⟪y, (finHardyShift k).adjoint (W.adjoint x)⟫_ℂ =
        ⟪vecCompressedShift Θ (W y), x⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, ← hW_comm, ContinuousLinearMap.comp_apply]
    exact h1.trans h2.symm
  have hcol (j : Fin k) : ∃ Fj : HInftyMatrix m 1,
        (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol Fj 0) := by
    let T₀ : vecModelSpace Θ →L[ℂ] TauCeti.HardySpace :=
      (lp.evalCLM ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 j).comp W.adjoint
    have hT₀_comm (x : vecModelSpace Θ) :
        T₀ ⟨(finHardyShift m).adjoint x.1, adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
          TauCeti.hardyShift.adjoint (T₀ x) :=
      (congrArg (fun y : FinHardySpace k ↦ y j) (hW_adj x)).trans
        (adjoint_finHardyShift_apply_coord (W.adjoint x) j)
    obtain ⟨Fj, hFj⟩ := exists_matrixToeplitzStar_eq_on_vecModelSpace Θ T₀ hT₀_comm; refine ⟨Fj, ?_⟩
    have hgj_eq : g j = (vecModelSpace Θ).orthogonalProjectionOnto (hInftyMatrixCol Fj 0) := by
      apply ext_inner_right ℂ; intro x
      have horth := (Submodule.mem_orthogonal (vecModelSpace Θ) _).mp
        (Submodule.sub_starProjection_mem_orthogonal (hInftyMatrixCol Fj 0)) x.1 x.2
      rw [inner_sub_right, sub_eq_zero] at horth
      have hproj : ⟪(vecModelSpace Θ).orthogonalProjectionOnto (hInftyMatrixCol Fj 0), x⟫_ℂ =
          ⟪hInftyMatrixCol Fj 0, x.1⟫_ℂ := by
        rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
        exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) horth).symm.trans
          (inner_conj_symm _ _))
      have h1 : ⟪g j, x⟫_ℂ = ⟪TauCeti.hardyBasis 0, T₀ x⟫_ℂ := by
        rw [← hW_std j, ← ContinuousLinearMap.adjoint_inner_right,
          inner_vecHardyStdBasis_right (W.adjoint x) j]; rfl
      have h2 : ⟪TauCeti.hardyBasis 0, T₀ x⟫_ℂ =
          ⟪(vecModelSpace Θ).orthogonalProjectionOnto (hInftyMatrixCol Fj 0), x⟫_ℂ := by
        rw [← hFj x, ← inner_vecHardyStdBasis_right (matrixToeplitzStar Fj x.1) 0,
          matrixToeplitzStar_def, ContinuousLinearMap.adjoint_inner_right (matrixToeplitz Fj),
          ← hInftyMatrixCol_eq_matrixToeplitz_vecHardyStdBasis Fj 0, ← hproj]
      exact h1.trans h2
    exact congrArg Subtype.val hgj_eq
  choose Fj hFj using hcol
  exact ⟨Matrix.of fun i j ↦ Fj j i 0, fun j ↦ hFj j⟩
/-- **Theorem 2.8 Part 1 (`coronaframe`, Bessel characterization, lines 586–592 and 597–605 of
`arXiv:2203.01301v3`)**: for a rigid matrix $\Theta \in (H^\infty)^{m \times m}$ and $\vec{g}_1,
\dots, \vec{g}_k \in K_\Theta$, the orbit family $\mathcal{F} = \{S_\Theta^n \vec{g}_j : n \in
\mathbb{N}, 1 \le j \le k\}$ is a Bessel sequence in $K_\Theta$ if and only if there exists $F =
[\vec{f}_1, \dots, \vec{f}_k] \in (H^\infty)^{m \times k}$ such that $\vec{g}_j =
P_{K_\Theta}(\vec{f}_j)$ for all $1 \le j \le k$. -/
theorem vecCompressedShift_orbit_isBesselFamily_iff {m k : ℕ}
    {Θ : HInftyMatrix m m} (_hΘ : IsRigidMatrix Θ) (g : Fin k → vecModelSpace Θ) :
    (∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit (vecCompressedShift Θ) g) B) ↔
      ∃ F : HInftyMatrix m k, ∀ j : Fin k,
          (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j) := by
  constructor
  · rintro ⟨B, hB⟩
    exact exists_hInftyMatrix_of_intertwining_synthesis Θ g (unilateralOrbitSynthesisCLM hB)
      (comp_unilateralOrbitSynthesisCLM_eq hB)
      (fun j ↦ by simpa using unilateralOrbitSynthesisCLM_shift_pow_stdBasis hB 0 j)
  · rintro ⟨F, hF⟩
    refine ⟨‖matrixToeplitzStar F‖ ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩⟩
    obtain ⟨hsum, htsum⟩ := tsum_norm_inner_unilateralOrbit_vecCompressedShift_sq_eq Θ F g hF x
    refine ⟨hsum, ?_⟩; rw [htsum, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ((matrixToeplitzStar F).le_opNorm x.1)
/-- For a fixed $F \in (H^\infty)^{m \times k}$ and $\vec{g}_j = P_{K_\Theta} \vec{f}_j$, the orbits
$\{S_\Theta^n \vec{g}_j\}$ form a frame for $K_\Theta$ if and only if $T_{F^*}$ is bounded below on
$K_\Theta$ (condition `(1)` of Proposition 2.7). -/
theorem vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound_of_eq_starProjection
    {m k : ℕ} (Θ : HInftyMatrix m m) (F : HInftyMatrix m k) (g : Fin k → vecModelSpace Θ)
    (hg : ∀ j : Fin k,
      (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j)) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift Θ) g) A B) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ vecModelSpace Θ, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2 := by
  constructor
  · rintro ⟨A, B, hframe⟩
    rw [isHilbertFrame_iff] at hframe; rcases hframe with ⟨hA, _, hbounds⟩
    refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA, fun h hh ↦ ?_⟩
    let x : vecModelSpace Θ := ⟨h, hh⟩
    have htsum := (tsum_norm_inner_unilateralOrbit_vecCompressedShift_sq_eq Θ F g hg x).2
    rw [Real.sq_sqrt hA.le, ← htsum]; exact (hbounds x).2.1
  · rintro ⟨δ, hδ, hlow⟩
    refine ⟨δ ^ 2, max (δ ^ 2) (‖matrixToeplitzStar F‖ ^ 2),
      isHilbertFrame_iff.mpr ⟨sq_pos_of_pos hδ, le_max_left _ _, fun x ↦ ?_⟩⟩
    obtain ⟨hsum, htsum⟩ := tsum_norm_inner_unilateralOrbit_vecCompressedShift_sq_eq Θ F g hg x
    refine ⟨hsum, by rw [htsum]; exact hlow x.1 x.2, ?_⟩
    rw [htsum]
    have h1 : ‖matrixToeplitzStar F x.1‖ ^ 2 ≤ ‖matrixToeplitzStar F‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ((matrixToeplitzStar F).le_opNorm x.1)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖))
/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$, a fixed $F \in (H^\infty)^{m \times
k}$, and $\vec{g}_j = P_{K_\Theta} \vec{f}_j$, the orbits $\{S_\Theta^n \vec{g}_j\}$ form a frame
for $K_\Theta$ if and only if $F$ satisfies the pointwise Corona lower bound `(2)` of Proposition
2.7. -/
theorem vecCompressedShift_orbit_isHilbertFrame_iff_pointwise_lowerBound_of_eq_starProjection
    {m k : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    (F : HInftyMatrix m k) (g : Fin k → vecModelSpace Θ) (hg : ∀ j : Fin k,
      (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j)) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift Θ) g) A B) ↔ ∃ η : ℝ, 0 < η ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m), η ^ 2 * ‖c‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
              ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2 :=
  (vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound_of_eq_starProjection
    Θ F g hg).trans (toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound hΘ F)
/-- **Theorem 2.8 Part 2 (`coronaframe`, Frame characterization via condition `(1)` of Proposition
2.7, lines 586–612 of `arXiv:2203.01301v3`)**. -/
theorem vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (g : Fin k → vecModelSpace Θ) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift Θ) g) A B) ↔
      ∃ F : HInftyMatrix m k, (∀ j : Fin k,
          (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j)) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ h ∈ vecModelSpace Θ, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixToeplitzStar F h‖ ^ 2) := by
  constructor
  · intro hframe
    have hbessel : ∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit (vecCompressedShift Θ) g) B := by
      rcases hframe with ⟨A, B, hf⟩; exact ⟨B, hf.isBesselFamily⟩
    obtain ⟨F, hF⟩ := (vecCompressedShift_orbit_isBesselFamily_iff hΘ g).mp hbessel
    exact ⟨F, hF,
      (vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound_of_eq_starProjection
        Θ F g hF).mp hframe⟩
  · rintro ⟨F, hF, hlow⟩
    exact (vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound_of_eq_starProjection
      Θ F g hF).mpr hlow
/-- **Theorem 2.8 Part 2 (`coronaframe`, Frame characterization via condition `(2)` of Proposition
2.7, lines 586–612 of `arXiv:2203.01301v3`)**: for a rigid matrix $\Theta \in (H^\infty)^{m \times
m}$ and $\vec{g}_1, \dots, \vec{g}_k \in K_\Theta$, the orbit family $\mathcal{F} = \{S_\Theta^n
\vec{g}_j : n \in \mathbb{N}, 1 \le j \le k\}$ is a frame for $K_\Theta$ if and only if there exists
$F = [\vec{f}_1, \dots, \vec{f}_k] \in (H^\infty)^{m \times k}$ such that $\vec{g}_j =
P_{K_\Theta}(\vec{f}_j)$ for all $1 \le j \le k$ and $F(z) F(z)^* + \Theta(z) \Theta(z)^* \ge \eta^2
I_{\mathbb{C}^m}$ on $\mathbb{D}$. -/
theorem vecCompressedShift_orbit_isHilbertFrame_iff {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (g : Fin k → vecModelSpace Θ) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift Θ) g) A B) ↔
      ∃ F : HInftyMatrix m k, (∀ j : Fin k,
          (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j)) ∧
        (∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
            η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
                ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) := by
  rw [vecCompressedShift_orbit_isHilbertFrame_iff_toeplitz_lowerBound hΘ g]
  refine ⟨fun ⟨F, hF, hlow⟩ ↦ ⟨F, hF,
    (toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound hΘ F).mp hlow⟩,
    fun ⟨F, hF, hlow⟩ ↦ ⟨F, hF,
      (toeplitz_lowerBound_sq_on_vecModelSpace_iff_pointwise_lowerBound hΘ F).mpr hlow⟩⟩
/-- **Theorem 2.8 Part 2 (`coronaframe`, Frame characterization via condition `(3)` of Proposition
2.7, lines 586–612 of `arXiv:2203.01301v3`)**. -/
theorem vecCompressedShift_orbit_isHilbertFrame_iff_exists_hInftyMatrix_bezout {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (g : Fin k → vecModelSpace Θ) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift Θ) g) A B) ↔
      ∃ F : HInftyMatrix m k, (∀ j : Fin k,
          (g j : FinHardySpace m) = (vecModelSpace Θ).starProjection (hInftyMatrixCol F j)) ∧
        (∃ (A : HInftyMatrix k m) (B : HInftyMatrix m m), ∀ z ∈ Metric.ball (0 : ℂ) 1,
            evalHInftyMatrixDisk F z * evalHInftyMatrixDisk A z +
              evalHInftyMatrixDisk Θ z * evalHInftyMatrixDisk B z = 1) := by
  rw [vecCompressedShift_orbit_isHilbertFrame_iff hΘ g]
  refine ⟨fun ⟨F, hF, hlow⟩ ↦ ⟨F, hF,
    (pointwise_lowerBound_iff_exists_hInftyMatrix_bezout hΘ F).mp hlow⟩, fun ⟨F, hF, hbez⟩ ↦ ⟨F, hF,
      (pointwise_lowerBound_iff_exists_hInftyMatrix_bezout hΘ F).mpr hbez⟩⟩
/-- Corollary of Theorem 2.8: $S_\Theta$ admits a frame of $k$ unilateral orbits if and only if
there exists $F \in (H^\infty)^{m \times k}$ satisfying the Corona lower bound `(2)` of Proposition
2.7. -/
theorem hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    HasUnilateralOrbitFrameOfCard (vecCompressedShift Θ) k ↔ ∃ F : HInftyMatrix m k,
        ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
            η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
                ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2 := by
  rw [hasUnilateralOrbitFrameOfCard_iff]
  refine ⟨fun ⟨g, hframe⟩ ↦ ?_, fun ⟨F, hlow⟩ ↦ ?_⟩
  · obtain ⟨F, _, hlow⟩ := (vecCompressedShift_orbit_isHilbertFrame_iff hΘ g).mp hframe
    exact ⟨F, hlow⟩
  · let g : Fin k → vecModelSpace Θ :=
      fun j ↦ (vecModelSpace Θ).orthogonalProjectionOnto (hInftyMatrixCol F j)
    exact ⟨g, (vecCompressedShift_orbit_isHilbertFrame_iff hΘ g).mpr ⟨F, fun _ ↦ rfl, hlow⟩⟩

/-! ### Section 4: Examples 2.9 (`exx1`) and 2.10 (`exx2`) -/
/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$, $P_{K_\Theta} x = 0$ if and only if $x
\in T_\Theta (H^2)^m$. -/
theorem IsRigidMatrix.starProjection_vecModelSpace_eq_zero_iff {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (x : FinHardySpace m) :
    (vecModelSpace Θ).starProjection x = 0 ↔
      x ∈ LinearMap.range (matrixToeplitz Θ).toLinearMap := by
  rw [hΘ.starProjection_vecModelSpace_apply, sub_eq_zero]
  refine ⟨fun h ↦ ⟨matrixToeplitzStar Θ x, h.symm⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  rw [← hy]
  exact (DFunLike.congr_fun hΘ.matrixToeplitz_comp_matrixToeplitzStar_comp_matrixToeplitz y).symm
/-- A $1 \times 1$ analytic multiplier matrix $[u] \in (H^\infty)^{1 \times 1}$. -/
def scalarHInftyMatrix (u : TauCeti.hardyMultiplierAlgebra) : HInftyMatrix 1 1 :=
  Matrix.of fun _ _ ↦ u
@[simp] theorem scalarHInftyMatrix_apply (u : TauCeti.hardyMultiplierAlgebra) (i j : Fin 1) :
    scalarHInftyMatrix u i j = u := by rfl
/-- A $1 \times k$ row matrix $[f_1, \dots, f_k] \in (H^\infty)^{1 \times k}$. -/
def rowHInftyMatrix {k : ℕ} (f : Fin k → TauCeti.hardyMultiplierAlgebra) : HInftyMatrix 1 k :=
  Matrix.of fun _ j ↦ f j
@[simp] theorem rowHInftyMatrix_apply {k : ℕ} (f : Fin k → TauCeti.hardyMultiplierAlgebra)
    (i : Fin 1) (j : Fin k) : rowHInftyMatrix f i j = f j := by rfl
/-- If $u \in H^\infty$ is an inner multiplier, then $[u] \in (H^\infty)^{1 \times 1}$ is an inner
matrix. -/
theorem isInnerMatrix_scalarHInftyMatrix {u : TauCeti.hardyMultiplierAlgebra}
    (hu : TauCeti.IsInnerMultiplier u.1) : IsInnerMatrix (scalarHInftyMatrix u) := by
  rw [isInnerMatrix_iff]
  filter_upwards [hu.ae_norm_eq_one] with t ht
  refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalHInftyMatrixCircle_apply,
    scalarHInftyMatrix_apply, Fin.sum_univ_one, Matrix.one_apply_eq, RCLike.star_def]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ht, one_pow, Complex.ofReal_one]
/-- If $u \in H^\infty$ is either $0$ or an inner multiplier (Example 2.9, line 621 of
`arXiv:2203.01301v3`), then $[u] \in (H^\infty)^{1 \times 1}$ is a rigid matrix. -/
theorem isRigidMatrix_scalarHInftyMatrix {u : TauCeti.hardyMultiplierAlgebra}
    (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1) : IsRigidMatrix (scalarHInftyMatrix u) := by
  rcases hu with rfl | hu
  · rw [isRigidMatrix_iff]; refine ⟨0, mul_zero 0, Matrix.conjTranspose_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalHInftyMatrixCircle_apply,
      scalarHInftyMatrix_apply, Subalgebra.coe_zero, Fin.sum_univ_one, Matrix.zero_apply]
    rw [ht, Pi.zero_apply, mul_zero]
  · exact (isInnerMatrix_scalarHInftyMatrix hu).isRigidMatrix
private lemma norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq {k : ℕ}
    (f : Fin k → TauCeti.hardyMultiplierAlgebra) (z : ℂ) (c : EuclideanSpace ℂ (Fin 1)) :
    ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (rowHInftyMatrix f) z)ᴴ c‖ ^ 2 =
      (∑ j : Fin k, ‖evalHInftyDisk (f j) z‖ ^ 2) * ‖c‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ ℂ), PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℂ),
    Fin.sum_univ_one, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_pow]
/-- **Example 2.9 (`exx1`, lines 619–630 of `arXiv:2203.01301v3`)**: for $u \in H^\infty$ inner or
zero and $f_1, \dots, f_k \in H^\infty$, the $S_u$-orbits of $g_j = (I - T_u T_{\bar{u}}) f_j =
P_{K_u}(f_j e_0)$ form a frame for $K_u$ if and only if there exists $\eta > 0$ such that
$\sum_{j=1}^k |f_j(z)|^2 + |u(z)|^2 \ge \eta^2$ for all $z \in \mathbb{D}$. -/
theorem scalarModelSpace_orbit_isHilbertFrame_iff {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1)
    (f : Fin k → TauCeti.hardyMultiplierAlgebra) (g : Fin k → vecModelSpace (scalarHInftyMatrix u))
    (hg : ∀ j : Fin k, (g j : FinHardySpace 1) =
        (vecModelSpace (scalarHInftyMatrix u)).starProjection
          (hInftyMatrixCol (rowHInftyMatrix f) j)) :
    (∃ A B : ℝ,
      IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix u)) g) A B) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
          η ^ 2 ≤ (∑ j : Fin k, ‖evalHInftyDisk (f j) z‖ ^ 2) + ‖evalHInftyDisk u z‖ ^ 2 := by
  rw [vecCompressedShift_orbit_isHilbertFrame_iff_pointwise_lowerBound_of_eq_starProjection
    (isRigidMatrix_scalarHInftyMatrix hu) (rowHInftyMatrix f) g hg]
  have hu_eq (z : ℂ) (c : EuclideanSpace ℂ (Fin 1)) :
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (scalarHInftyMatrix u) z)ᴴ c‖ ^ 2 =
        ‖evalHInftyDisk u z‖ ^ 2 * ‖c‖ ^ 2 := by
    change ‖Matrix.toEuclideanLin
      (evalHInftyMatrixDisk (rowHInftyMatrix (fun _ : Fin 1 ↦ u)) z)ᴴ c‖ ^ 2 = _
    simpa only [Fin.sum_univ_one] using
      norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq (fun _ : Fin 1 ↦ u) z c
  refine ⟨fun ⟨η, hη, hlow⟩ ↦ ⟨η, hη, fun z hz ↦ ?_⟩, fun ⟨η, hη, hlow⟩ ↦ ⟨η, hη, fun z hz c ↦ ?_⟩⟩
  · let c₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    have hc₀ : ‖c₀‖ = 1 := by simp [c₀]
    have h1 := hlow z hz c₀
    rwa [norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq, hu_eq, hc₀, one_pow,
      mul_one, mul_one, mul_one] at h1
  · rw [norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq, hu_eq, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hlow z hz) (sq_nonneg ‖c‖)
/-- **Example 2.9 (`exx1`, Avoiding repetitions, lines 631–632 of `arXiv:2203.01301v3`)**: for an
inner multiplier $u \in H^\infty$ and $f_1, \dots, f_k \in H^\infty$, $P_{K_u}(f_i e_0) =
P_{K_u}(f_j e_0)$ if and only if $f_i - f_j \in u H^\infty$. -/
theorem scalarModelSpace_starProjection_eq_iff_sub_mem_ideal {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : TauCeti.IsInnerMultiplier u.1)
    (f : Fin k → TauCeti.hardyMultiplierAlgebra) (i j : Fin k) :
    (vecModelSpace (scalarHInftyMatrix u)).starProjection (hInftyMatrixCol (rowHInftyMatrix f) i) =
      (vecModelSpace (scalarHInftyMatrix u)).starProjection
        (hInftyMatrixCol (rowHInftyMatrix f) j) ↔
      ∃ q : TauCeti.hardyMultiplierAlgebra, f i - f j = u * q := by
  have hΘ : IsRigidMatrix (scalarHInftyMatrix u) := isRigidMatrix_scalarHInftyMatrix (Or.inr hu)
  rw [← sub_eq_zero, ← map_sub, hΘ.starProjection_vecModelSpace_eq_zero_iff]; constructor
  · rintro ⟨w, hw⟩; have hw0 : TauCeti.toeplitz u.1 (w 0) =
        TauCeti.toeplitz (f i - f j).1 (TauCeti.hardyBasis 0) := by
      have h0 := congrArg (lp.evalCLM ℂ (fun _ : Fin 1 ↦ TauCeti.HardySpace) 2 0) hw
      change (matrixToeplitz (scalarHInftyMatrix u) w) 0 =
        (hInftyMatrixCol (rowHInftyMatrix f) i - hInftyMatrixCol (rowHInftyMatrix f) j) 0 at h0
      rw [matrixToeplitz_apply, Fin.sum_univ_one, scalarHInftyMatrix_apply, lp.coeFn_sub,
        Pi.sub_apply, hInftyMatrixCol_apply, hInftyMatrixCol_apply, rowHInftyMatrix_apply,
        rowHInftyMatrix_apply, ← sub_apply, ← map_sub, ← Subalgebra.coe_sub] at h0
      exact h0
    have hu_unit : star u.1 * u.1 = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul (star u.1) u.1, Lp.coeFn_star u.1, hu.ae_norm_eq_one,
        Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t hmul hst hnorm hone
      rw [hmul, Pi.mul_apply, hst, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, hnorm, one_pow, Complex.ofReal_one, hone, Pi.one_apply]
    have hmul_eq : MeasureTheory.Lp.multiplicationOperator (star u.1 * (f i - f j).1)
        (TauCeti.hardyBasis 0 : CircleL2) = (w 0 : CircleL2) := by
      have hL2 := congrArg (fun x : TauCeti.HardySpace ↦ (x : CircleL2)) hw0.symm
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra u.2,
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (f i - f j).2] at hL2
      have hcomp := congrArg (MeasureTheory.Lp.multiplicationOperator (star u.1)) hL2
      change (MeasureTheory.Lp.multiplicationOperator (star u.1) ∘L
        MeasureTheory.Lp.multiplicationOperator (f i - f j).1) (TauCeti.hardyBasis 0 : CircleL2) =
        (MeasureTheory.Lp.multiplicationOperator (star u.1) ∘L
          MeasureTheory.Lp.multiplicationOperator u.1) (w 0 : CircleL2) at hcomp
      rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, hu_unit,
        ← map_one (algebraMap ℂ CircleLInfty),
        MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul] at hcomp
      exact hcomp
    have hae : ⇑(star u.1 * (f i - f j).1) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        ⇑(w 0 : CircleL2) := by
      rw [← hmul_eq]
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (star u.1 * (f i - f j).1)
        (TauCeti.hardyBasis 0 : CircleL2), coeFn_fourierLp (T := 1) 2 0] with t ht h0
      rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
        smul_eq_mul, mul_one]
    have hq_mem : star u.1 * (f i - f j).1 ∈ TauCeti.hardyMultiplierAlgebra :=
      (TauCeti.mem_hardyMultiplierAlgebra_iff _).mpr fun n hn ↦ by
        rw [fourierCoeff_congr_ae hae]; exact TauCeti.HardySpace.fourierCoeff_eq_zero (w 0) hn
    refine ⟨⟨star u.1 * (f i - f j).1, hq_mem⟩, Subtype.ext ?_⟩
    change (f i - f j).1 = u.1 * (star u.1 * (f i - f j).1)
    rw [← mul_assoc, mul_comm u.1 (star u.1), hu_unit, one_mul]
  · rintro ⟨q, hq⟩; refine ⟨hInftyMatrixCol (scalarHInftyMatrix q) 0, ?_⟩
    change matrixToeplitz (scalarHInftyMatrix u) (hInftyMatrixCol (scalarHInftyMatrix q) 0) = _
    ext1; ext1 r
    rw [matrixToeplitz_apply, Fin.sum_univ_one, scalarHInftyMatrix_apply,
      lp.coeFn_sub, Pi.sub_apply, hInftyMatrixCol_apply, hInftyMatrixCol_apply,
      hInftyMatrixCol_apply, rowHInftyMatrix_apply, rowHInftyMatrix_apply, scalarHInftyMatrix_apply]
    have hmul : TauCeti.toeplitz u.1 (TauCeti.toeplitz q.1 (TauCeti.hardyBasis 0)) =
        TauCeti.toeplitz (u * q).1 (TauCeti.hardyBasis 0) := by
      simpa only [TauCeti.hardyMultiplierHom_apply, mul_apply_eq_comp] using
        (DFunLike.congr_fun (map_mul TauCeti.hardyMultiplierHom u q) (TauCeti.hardyBasis 0)).symm
    rw [hmul, ← hq, Subalgebra.coe_sub, map_sub, sub_apply]
/-- **Example 2.9 (`exx1`, Minimality of orbit frames, lines 633–635 of `arXiv:2203.01301v3`)**: if
removing $f_{j_0}$ from $\{f_j\}$ breaks the uniform positive lower bound with $|u(z)|^2$ on
$\mathbb{D}$, then extracting the $j_0$-th orbit $\{S_u^n g_{j_0}\}$ leaves a family that is no
longer a frame for $K_u$. -/
theorem scalarModelSpace_orbit_minimal_of_corona_minimal {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1)
    (f : Fin (k + 1) → TauCeti.hardyMultiplierAlgebra)
    (g : Fin (k + 1) → vecModelSpace (scalarHInftyMatrix u))
    (hg : ∀ j : Fin (k + 1), (g j : FinHardySpace 1) =
        (vecModelSpace (scalarHInftyMatrix u)).starProjection
          (hInftyMatrixCol (rowHInftyMatrix f) j))
    (j₀ : Fin (k + 1)) (hmin : ¬ ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        η ^ 2 ≤ (∑ s : Fin k, ‖evalHInftyDisk (f (j₀.succAbove s)) z‖ ^ 2) +
          ‖evalHInftyDisk u z‖ ^ 2) :
    ¬ ∃ A B : ℝ, IsHilbertFrame ℂ
        (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix u)) (g ∘ j₀.succAbove)) A B := by
  rw [scalarModelSpace_orbit_isHilbertFrame_iff hu (f ∘ j₀.succAbove) (g ∘ j₀.succAbove)
    (fun s ↦ hg (j₀.succAbove s))]
  exact hmin
/-- **Example 2.9 (`exx1`, Case $u \equiv 0$, lines 637–639 of `arXiv:2203.01301v3`)**: when $u =
0$, a single orbit $\{S^n g\}$ is a frame if and only if $g$ is generated by an invertible analytic
multiplier $f \in (H^\infty)^{-1}$. -/
theorem unilateralShift_single_orbit_isHilbertFrame_iff_isUnit
    (g : Fin 1 → vecModelSpace (scalarHInftyMatrix 0)) : (∃ A B : ℝ,
      IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix 0)) g) A B) ↔
      ∃ f : TauCeti.hardyMultiplierAlgebra, IsUnit f ∧
          (g 0 : FinHardySpace 1) = hInftyMatrixCol (scalarHInftyMatrix f) 0 := by
  have hΘ : IsRigidMatrix (scalarHInftyMatrix 0) := isRigidMatrix_scalarHInftyMatrix (Or.inl rfl)
  have hT0 : matrixToeplitz (scalarHInftyMatrix 0) = 0 := by
    ext1 h; ext1; ext1 i; simp [scalarHInftyMatrix]
  have hproj (x : FinHardySpace 1) :
      (vecModelSpace (scalarHInftyMatrix 0)).starProjection x = x := by
    rw [hΘ.starProjection_vecModelSpace_apply, hT0, zero_apply, sub_zero]
  rw [vecCompressedShift_orbit_isHilbertFrame_iff_exists_hInftyMatrix_bezout hΘ g]; constructor
  · rintro ⟨F, hF, A, B, hAB⟩; refine ⟨F 0 0, isUnit_iff_exists_inv.mpr ⟨A 0 0, ?_⟩, ?_⟩
    · apply eq_of_forall_evalHInftyDisk_eq fun z hz ↦ ?_
      have h1 := congrFun (congrFun (hAB z hz) 0) 0
      simpa only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
        evalHInftyMatrixDisk_apply, scalarHInftyMatrix_apply, evalHInftyDisk_zero, zero_mul,
        add_zero, Matrix.one_apply_eq, evalHInftyDisk_mul _ _ hz, evalHInftyDisk_one hz] using h1
    · rw [hF 0, hproj]; rfl
  · rintro ⟨f, hf, hg0⟩; obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hf
    refine ⟨scalarHInftyMatrix f, fun j ↦ ?_, scalarHInftyMatrix a, 0, fun z hz ↦ ?_⟩
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; rw [hproj, hg0]
    · refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
        evalHInftyMatrixDisk_apply, scalarHInftyMatrix_apply, evalHInftyDisk_zero, zero_mul,
        add_zero, Matrix.one_apply_eq, ← evalHInftyDisk_mul _ _ hz, ha, evalHInftyDisk_one hz]
/-- The $2 \times 2$ diagonal analytic matrix $\Theta = \mathrm{diag}(b_1, b_2) \in (H^\infty)^{2
\times 2}$ of Example 2.10 (lines 649–654 of `arXiv:2203.01301v3`). -/
@[expose] def diagTwoHInftyMatrix (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) : HInftyMatrix 2 2 :=
  Matrix.of ![![b₁, 0], ![0, b₂]]
/-- The $2 \times 1$ column matrix $F = \begin{pmatrix} 1 \\ 1 \end{pmatrix} \in (H^\infty)^{2
\times 1}$ of Example 2.10 (line 657 of `arXiv:2203.01301v3`). -/
@[expose] def onesColTwoHInftyMatrix : HInftyMatrix 2 1 := Matrix.of fun _ _ ↦ 1
/-- If $b_1, b_2 \in H^\infty$ are inner multipliers, then $\mathrm{diag}(b_1, b_2) \in
(H^\infty)^{2 \times 2}$ is an inner matrix. -/
theorem isInnerMatrix_diagTwoHInftyMatrix {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1) :
    IsInnerMatrix (diagTwoHInftyMatrix b₁ b₂) := by
  rw [isInnerMatrix_iff]
  filter_upwards [hb₁.ae_norm_eq_one, hb₂.ae_norm_eq_one,
    Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t h1 h2 h0
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalHInftyMatrixCircle_apply,
      diagTwoHInftyMatrix, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Subalgebra.coe_zero, h0, Pi.zero_apply,
      map_zero, mul_zero, zero_mul, add_zero, zero_add, Matrix.one_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, RCLike.star_def]
  · rw [Complex.conj_mul', ← Complex.ofReal_pow, h1, one_pow, Complex.ofReal_one]
  · rw [Complex.conj_mul', ← Complex.ofReal_pow, h2, one_pow, Complex.ofReal_one]
/-- If $b_1, b_2 \in H^\infty$ are inner multipliers, then $\mathrm{diag}(b_1, b_2) \in
(H^\infty)^{2 \times 2}$ is a rigid matrix. -/
theorem isRigidMatrix_diagTwoHInftyMatrix {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1) :
    IsRigidMatrix (diagTwoHInftyMatrix b₁ b₂) :=
  (isInnerMatrix_diagTwoHInftyMatrix hb₁ hb₂).isRigidMatrix
private lemma sq_sub_add_min_ge_div_sixteen {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ_le : δ ^ 2 ≤ 2) (hba : b ≤ a) :
    (δ / 4) ^ 2 * (a ^ 2 + b ^ 2) ≤ (a - b) ^ 2 + δ ^ 2 * b ^ 2 := by
  have hδ_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
  by_cases h2 : 2 * b ≤ a
  · have hsq1 : (a / 2) ^ 2 ≤ (a - b) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    have hsq2 : b ^ 2 ≤ (a / 2) ^ 2 := (sq_le_sq₀ hb (by linarith)).mpr (by linarith)
    have h1 : (δ / 4) ^ 2 * (a ^ 2 + b ^ 2) ≤ (2 / 16) * (a ^ 2 + b ^ 2) := by
      have : (δ / 4) ^ 2 = δ ^ 2 / 16 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2' : (2 / 16) * (a ^ 2 + b ^ 2) ≤ (a / 2) ^ 2 := by nlinarith
    have h3 : 0 ≤ δ ^ 2 * b ^ 2 := mul_nonneg hδ_nn (sq_nonneg b); linarith
  · have h2lt : a < 2 * b := not_le.mp h2
    have hsq : a ^ 2 ≤ (2 * b) ^ 2 := (sq_le_sq₀ ha (by linarith)).mpr h2lt.le
    have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have h1 : a ^ 2 + b ^ 2 ≤ 16 * b ^ 2 := by nlinarith
    have h2' : (δ / 4) ^ 2 * (a ^ 2 + b ^ 2) ≤ δ ^ 2 * b ^ 2 := by
      have : (δ / 4) ^ 2 = δ ^ 2 / 16 := by ring
      rw [this]; nlinarith
    linarith
/-- **Example 2.10 Corona lower bound (`exx2`, lines 657–665 of `arXiv:2203.01301v3`)**: for inner
multipliers $b_1, b_2 \in H^\infty$ satisfying $|b_1(z)|^2 + |b_2(z)|^2 \ge \delta^2 > 0$ on
$\mathbb{D}$, $\Theta = \mathrm{diag}(b_1, b_2)$, and $F = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$,
$$\|F(z)^* c\|_{\mathbb{C}^1}^2 + \|\Theta(z)^* c\|_{\mathbb{C}^2}^2 \ge \frac{\delta^2}{16}
\|c\|_{\mathbb{C}^2}^2 \qquad \forall z \in \mathbb{D},\ \forall c \in \mathbb{C}^2.$$ -/
theorem diagTwoHInftyMatrix_corona_lowerBound {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    {δ : ℝ} (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (c : EuclideanSpace ℂ (Fin 2)) :
    (δ / 4) ^ 2 * ‖c‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk onesColTwoHInftyMatrix z)ᴴ c‖ ^ 2 +
        ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) z)ᴴ c‖ ^ 2 := by
  have hδ_le : δ ^ 2 ≤ 2 := by
    have hb₁_le : ‖evalHInftyDisk b₁ z‖ ≤ 1 := by
      rw [evalHInftyDisk_def]
      exact (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le b₁.2 hz).trans hb₁.norm_eq_one.le
    have hb₂_le : ‖evalHInftyDisk b₂ z‖ ≤ 1 := by
      rw [evalHInftyDisk_def]
      exact (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le b₂.2 hz).trans hb₂.norm_eq_one.le
    have h1 : ‖evalHInftyDisk b₁ z‖ ^ 2 ≤ 1 ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hb₁_le
    have h2 : ‖evalHInftyDisk b₂ z‖ ^ 2 ≤ 1 ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hb₂_le
    linarith [hlow z hz]
  have hF_norm : ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk onesColTwoHInftyMatrix z)ᴴ c‖ ^ 2 =
        ‖c 0 + c 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℂ), Fin.sum_univ_one]; congr 1
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      onesColTwoHInftyMatrix, Fin.sum_univ_two, hz]
  have hΘ_norm :
      ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) z)ᴴ c‖ ^ 2 =
        ‖evalHInftyDisk b₁ z‖ ^ 2 * ‖c 0‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 * ‖c 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ), Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanLin (evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) z)ᴴ c) 0 =
        star (evalHInftyDisk b₁ z) * c 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        diagTwoHInftyMatrix, Fin.sum_univ_two]
    have h1 : (Matrix.toEuclideanLin (evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) z)ᴴ c) 1 =
        star (evalHInftyDisk b₂ z) * c 1 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        diagTwoHInftyMatrix, Fin.sum_univ_two]
    rw [h0, h1, norm_mul, norm_mul, norm_star, norm_star, mul_pow, mul_pow]
  have hc_norm : ‖c‖ ^ 2 = ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ), Fin.sum_univ_two]
  have htri : (‖c 0‖ - ‖c 1‖) ^ 2 ≤ ‖c 0 + c 1‖ ^ 2 := by
    have h1 : |‖c 0‖ - ‖c 1‖| ≤ ‖c 0 + c 1‖ := by
      simpa only [sub_neg_eq_add, norm_neg] using abs_norm_sub_norm_le (c 0) (-c 1)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
  rw [hc_norm, hF_norm, hΘ_norm]
  rcases le_total ‖c 1‖ ‖c 0‖ with hle | hle
  · have hmin : δ ^ 2 * ‖c 1‖ ^ 2 ≤
        ‖evalHInftyDisk b₁ z‖ ^ 2 * ‖c 0‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 * ‖c 1‖ ^ 2 := by
      have hsq : ‖c 1‖ ^ 2 ≤ ‖c 0‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
      have h1 : (‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) * ‖c 1‖ ^ 2 ≤
          ‖evalHInftyDisk b₁ z‖ ^ 2 * ‖c 0‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 * ‖c 1‖ ^ 2 := by
        nlinarith [sq_nonneg ‖evalHInftyDisk b₁ z‖]
      exact (mul_le_mul_of_nonneg_right (hlow z hz) (sq_nonneg ‖c 1‖)).trans h1
    have hcase := sq_sub_add_min_ge_div_sixteen (norm_nonneg (c 0)) (norm_nonneg (c 1)) hδ_le hle
    linarith
  · have hmin : δ ^ 2 * ‖c 0‖ ^ 2 ≤
        ‖evalHInftyDisk b₁ z‖ ^ 2 * ‖c 0‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 * ‖c 1‖ ^ 2 := by
      have hsq : ‖c 0‖ ^ 2 ≤ ‖c 1‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
      have h1 : (‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) * ‖c 0‖ ^ 2 ≤
          ‖evalHInftyDisk b₁ z‖ ^ 2 * ‖c 0‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 * ‖c 1‖ ^ 2 := by
        nlinarith [sq_nonneg ‖evalHInftyDisk b₂ z‖]
      exact (mul_le_mul_of_nonneg_right (hlow z hz) (sq_nonneg ‖c 0‖)).trans h1
    have hcase := sq_sub_add_min_ge_div_sixteen (norm_nonneg (c 1)) (norm_nonneg (c 0)) hδ_le hle
    have hsub_symm : (‖c 1‖ - ‖c 0‖) ^ 2 = (‖c 0‖ - ‖c 1‖) ^ 2 := by ring
    linarith
/-- The single orbit generator $\vec{g} := P_{K_\Theta} \begin{pmatrix} 1 \\ 1 \end{pmatrix} \in
K_\Theta$ of Example 2.10 (line 669 of `arXiv:2203.01301v3`). -/
@[expose] noncomputable def diagTwoGenerator (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    Fin 1 → vecModelSpace (diagTwoHInftyMatrix b₁ b₂) :=
  fun _ ↦ (vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).orthogonalProjectionOnto
    (hInftyMatrixCol onesColTwoHInftyMatrix 0)
/-- **Example 2.10 (`exx2`, Single orbit frame, lines 666–672 of `arXiv:2203.01301v3`)**: for inner
multipliers $b_1, b_2 \in H^\infty$ with $\inf_{\mathbb{D}} (|b_1|^2 + |b_2|^2) \ge \delta^2 > 0$,
the single $S_\Theta$-orbit of $\vec{g} = P_{K_\Theta} \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ is a
frame for $K_\Theta$. -/
theorem diagTwoHInftyMatrix_single_orbit_isHilbertFrame {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) :
    ∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂))
          (diagTwoGenerator b₁ b₂)) A B := by
  have hΘ := isRigidMatrix_diagTwoHInftyMatrix hb₁ hb₂
  rw [vecCompressedShift_orbit_isHilbertFrame_iff_pointwise_lowerBound_of_eq_starProjection
    hΘ onesColTwoHInftyMatrix (diagTwoGenerator b₁ b₂) (fun j ↦ by fin_cases j; rfl)]
  exact ⟨δ / 4, by linarith, fun z hz c ↦ diagTwoHInftyMatrix_corona_lowerBound hb₁ hb₂ hlow hz c⟩
/-- Corollary in Example 2.10 (line 671 of `arXiv:2203.01301v3`): $K_\Theta$ admits a frame of a
single $S_\Theta$-orbit. -/
theorem hasUnilateralOrbitFrameOfCard_one_diagTwoHInftyMatrix
    {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) :
    HasUnilateralOrbitFrameOfCard (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂)) 1 :=
  hasUnilateralOrbitFrameOfCard_iff.mpr
    ⟨diagTwoGenerator b₁ b₂, diagTwoHInftyMatrix_single_orbit_isHilbertFrame hb₁ hb₂ hδ hlow⟩
/-- The synthesis operator $W : (H^2)^1 \toL[\mathbb{C}] K_\Theta$ of Example 2.10 (lines 674–681 of
`arXiv:2203.01301v3`) defined by $W(h) = P_{K_\Theta} \begin{pmatrix} h_0 \\ h_0 \end{pmatrix}$. -/
noncomputable def diagTwoSynthesisCLM (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    VecHardySpace (Fin 1) →L[ℂ] vecModelSpace (diagTwoHInftyMatrix b₁ b₂) :=
  (vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).orthogonalProjectionOnto.comp
    (matrixToeplitz onesColTwoHInftyMatrix)
private lemma toeplitz_one_hardyMultiplier (x : TauCeti.HardySpace) :
    TauCeti.toeplitz (1 : TauCeti.hardyMultiplierAlgebra).1 x = x := by
  rw [Subalgebra.coe_one, ← map_one (algebraMap ℂ CircleLInfty),
    TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]
private lemma matrixToeplitz_onesColTwoHInftyMatrix_apply (h : FinHardySpace 1) (i : Fin 2) :
    (matrixToeplitz onesColTwoHInftyMatrix h) i = h 0 := by
  rw [matrixToeplitz_apply, Fin.sum_univ_one, onesColTwoHInftyMatrix, Matrix.of_apply,
    toeplitz_one_hardyMultiplier]
private lemma matrixToeplitz_diagTwoHInftyMatrix_zero
    (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) (u : FinHardySpace 2) :
    (matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u) 0 = TauCeti.toeplitz b₁.1 (u 0) := by
  rw [matrixToeplitz_apply, Fin.sum_univ_two]; simp [diagTwoHInftyMatrix]
private lemma matrixToeplitz_diagTwoHInftyMatrix_one
    (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) (u : FinHardySpace 2) :
    (matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u) 1 = TauCeti.toeplitz b₂.1 (u 1) := by
  rw [matrixToeplitz_apply, Fin.sum_univ_two]; simp [diagTwoHInftyMatrix]
/-- **Example 2.10 (`exx2`, Kernel identity $\ker W = b_1 b_2 H^2$, lines 682–686 of
`arXiv:2203.01301v3`)**: for inner multipliers $b_1, b_2 \in H^\infty$ with $\inf_{\mathbb{D}}
(|b_1|^2 + |b_2|^2) \ge \delta^2 > 0$, $\ker W = T_{b_1 b_2} (H^2)^1$ and $(\ker W)^\perp = K_{b_1
b_2}$. -/
theorem ker_diagTwoSynthesisCLM_eq {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) :
    LinearMap.ker (diagTwoSynthesisCLM b₁ b₂).toLinearMap =
      LinearMap.range (matrixToeplitz (scalarHInftyMatrix (b₁ * b₂))).toLinearMap ∧
    (LinearMap.ker (diagTwoSynthesisCLM b₁ b₂).toLinearMap)ᗮ =
      vecModelSpace (scalarHInftyMatrix (b₁ * b₂)) := by
  have hΘ := isRigidMatrix_diagTwoHInftyMatrix hb₁ hb₂
  have hcor : ∃ a₁ a₂ : TauCeti.hardyMultiplierAlgebra, b₁ * a₁ + b₂ * a₂ = 1 := by
    let F_cor : Fin 2 → HInftyMatrix 1 1 := ![scalarHInftyMatrix b₁, scalarHInftyMatrix b₂]
    have hF_low : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin 1), δ ^ 2 * ‖c‖ ^ 2 ≤
          ∑ j : Fin 2, ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk (F_cor j) z)ᴴ c‖ ^ 2 :=
      fun z hz c ↦ by
        rw [Fin.sum_univ_two]
        have h0 := norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq (fun _ : Fin 1 ↦ b₁) z c
        have h1 := norm_toEuclideanLin_conjTranspose_rowHInftyMatrix_sq (fun _ : Fin 1 ↦ b₂) z c
        simp only [Fin.sum_univ_one] at h0 h1; change δ ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin
            (evalHInftyMatrixDisk (rowHInftyMatrix (fun _ : Fin 1 ↦ b₁)) z)ᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin
              (evalHInftyMatrixDisk (rowHInftyMatrix (fun _ : Fin 1 ↦ b₂)) z)ᴴ c‖ ^ 2
        rw [h0, h1, ← add_mul]; exact mul_le_mul_of_nonneg_right (hlow z hz) (sq_nonneg ‖c‖)
    obtain ⟨B_cor, hB_cor⟩ := (hInftyMatrix_alg_corona_iff F_cor).mpr ⟨δ, hδ, hF_low⟩
    refine ⟨B_cor 0 0 0, B_cor 1 0 0, ?_⟩; have h00 := congrFun (congrFun hB_cor 0) 0
    simpa only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      F_cor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      scalarHInftyMatrix_apply, Matrix.one_apply_eq] using h00
  obtain ⟨a₁, a₂, hbez⟩ := hcor
  have hmul_toep (x y : TauCeti.hardyMultiplierAlgebra) (u : TauCeti.HardySpace) :
      TauCeti.toeplitz (x * y).1 u = TauCeti.toeplitz x.1 (TauCeti.toeplitz y.1 u) := by
    simpa only [TauCeti.hardyMultiplierHom_apply, mul_apply_eq_comp] using
      DFunLike.congr_fun (map_mul TauCeti.hardyMultiplierHom x y) u
  have hker : LinearMap.ker (diagTwoSynthesisCLM b₁ b₂).toLinearMap =
      LinearMap.range (matrixToeplitz (scalarHInftyMatrix (b₁ * b₂))).toLinearMap := by
    ext h
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, diagTwoSynthesisCLM,
      ContinuousLinearMap.comp_apply, Subtype.ext_iff,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero,
      hΘ.starProjection_vecModelSpace_eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩
      have hu0 : TauCeti.toeplitz b₁.1 (u 0) = h 0 := by
        have h0 := congrArg (lp.evalCLM ℂ (fun _ : Fin 2 ↦ TauCeti.HardySpace) 2 0) hu
        change (matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u) 0 =
          (matrixToeplitz onesColTwoHInftyMatrix h) 0 at h0
        rwa [matrixToeplitz_diagTwoHInftyMatrix_zero,
          matrixToeplitz_onesColTwoHInftyMatrix_apply] at h0
      have hu1 : TauCeti.toeplitz b₂.1 (u 1) = h 0 := by
        have h1 := congrArg (lp.evalCLM ℂ (fun _ : Fin 2 ↦ TauCeti.HardySpace) 2 1) hu
        change (matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u) 1 =
          (matrixToeplitz onesColTwoHInftyMatrix h) 1 at h1
        rwa [matrixToeplitz_diagTwoHInftyMatrix_one,
          matrixToeplitz_onesColTwoHInftyMatrix_apply] at h1
      let w : FinHardySpace 1 := lp.single 2 0
        (TauCeti.toeplitz a₁.1 (u 1) + TauCeti.toeplitz a₂.1 (u 0))
      refine ⟨w, ?_⟩; change matrixToeplitz (scalarHInftyMatrix (b₁ * b₂)) w = h; ext1; ext1 i
      rw [matrixToeplitz_apply, Fin.sum_univ_one, scalarHInftyMatrix_apply]
      have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      change TauCeti.toeplitz (b₁ * b₂).1 (w 0) = h 0
      simp only [w, lp.single_apply_self (E := fun _ : Fin 1 ↦ TauCeti.HardySpace)]
      have h1 : b₁ * b₂ * a₁ = b₁ * a₁ * b₂ := by ring
      have h2 : b₁ * b₂ * a₂ = b₂ * a₂ * b₁ := by ring
      rw [map_add, ← hmul_toep (b₁ * b₂) a₁, ← hmul_toep (b₁ * b₂) a₂, h1, h2,
        hmul_toep (b₁ * a₁) b₂, hmul_toep (b₂ * a₂) b₁, hu1, hu0, ← add_apply, ← map_add,
        ← Subalgebra.coe_add, hbez, toeplitz_one_hardyMultiplier]
    · rintro ⟨w, rfl⟩; let u : FinHardySpace 2 :=
        lp.singleContinuousLinearMap ℂ (fun _ : Fin 2 ↦ TauCeti.HardySpace) 2 0
          (TauCeti.toeplitz b₂.1 (w 0)) +
        lp.singleContinuousLinearMap ℂ (fun _ : Fin 2 ↦ TauCeti.HardySpace) 2 1
          (TauCeti.toeplitz b₁.1 (w 0))
      have hu_zero : u 0 = TauCeti.toeplitz b₂.1 (w 0) := by simp [u]
      have hu_one : u 1 = TauCeti.toeplitz b₁.1 (w 0) := by simp [u]
      refine ⟨u, ?_⟩; change matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u =
        matrixToeplitz onesColTwoHInftyMatrix (matrixToeplitz (scalarHInftyMatrix (b₁ * b₂)) w)
      ext1; ext1 i; change (matrixToeplitz (diagTwoHInftyMatrix b₁ b₂) u) i =
        (matrixToeplitz onesColTwoHInftyMatrix (matrixToeplitz (scalarHInftyMatrix (b₁ * b₂)) w)) i
      rw [matrixToeplitz_onesColTwoHInftyMatrix_apply]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [matrixToeplitz_diagTwoHInftyMatrix_zero, matrixToeplitz_apply, Fin.sum_univ_one,
          scalarHInftyMatrix_apply, hu_zero, ← hmul_toep b₁ b₂]
      · rw [matrixToeplitz_diagTwoHInftyMatrix_one, matrixToeplitz_apply, Fin.sum_univ_one,
          scalarHInftyMatrix_apply, hu_one, ← hmul_toep b₂ b₁, mul_comm b₂ b₁]
  exact ⟨hker, by rw [hker, vecModelSpace_def]⟩
private lemma unilateralOrbitSynthesisCLM_eq_diagTwoSynthesisCLM
    {b₁ b₂ : TauCeti.hardyMultiplierAlgebra} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂))
        (diagTwoGenerator b₁ b₂)) B) :
    unilateralOrbitSynthesisCLM hv = diagTwoSynthesisCLM b₁ b₂ := by
  apply ContinuousLinearMap.ext; intro x
  refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (vecHardyOrbitBasis (Fin 1)).dense_span).induction (fun y hy ↦ ?_)
    (isClosed_eq (unilateralOrbitSynthesisCLM hv).continuous
      (diagTwoSynthesisCLM b₁ b₂).continuous) x
  induction hy using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨⟨n, j⟩, rfl⟩ := hmem; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    rw [vecHardyOrbitBasis_apply, unilateralOrbitSynthesisCLM_shift_pow_stdBasis,
      diagTwoSynthesisCLM, ContinuousLinearMap.comp_apply]
    apply Subtype.ext
    have h_lhs : ((vecCompressedShift (diagTwoHInftyMatrix b₁ b₂) ^ n)
        (diagTwoGenerator b₁ b₂ 0)).1 = (vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).starProjection
          ((finHardyShift 2 ^ n) (hInftyMatrixCol onesColTwoHInftyMatrix 0)) := by
      rw [vecCompressedShift_def, diagTwoGenerator,
        compressedVecShift_pow_starProjection (isVecShiftCoinvariant_vecModelSpace _) n]
    have h_rhs : ((vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).orthogonalProjectionOnto
        (matrixToeplitz onesColTwoHInftyMatrix
          ((vecUnilateralShift (Fin 1) ^ n) (vecHardyStdBasis 0)))).1 =
        (vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).starProjection
          ((finHardyShift 2 ^ n) (hInftyMatrixCol onesColTwoHInftyMatrix 0)) := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        finHardyShift_pow_hInftyMatrixCol, vecHardyOrbitBasis_apply]
    exact h_lhs.trans h_rhs.symm
  | zero =>
    exact (unilateralOrbitSynthesisCLM hv).map_zero.trans
      (diagTwoSynthesisCLM b₁ b₂).map_zero.symm
  | add u v _ _ hx hy =>
    exact ((unilateralOrbitSynthesisCLM hv).map_add u v).trans
      ((congrArg₂ (· + ·) hx hy).trans ((diagTwoSynthesisCLM b₁ b₂).map_add u v).symm)
  | smul c u _ hx =>
    exact ((unilateralOrbitSynthesisCLM hv).map_smul c u).trans
      ((congrArg (c • ·) hx).trans ((diagTwoSynthesisCLM b₁ b₂).map_smul c u).symm)
private lemma exists_modelEquiv_of_synthesis_eq {b₁ b₂ : TauCeti.hardyMultiplierAlgebra} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂))
        (diagTwoGenerator b₁ b₂)) A B)
    (hK : (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ =
      vecModelSpace (scalarHInftyMatrix (b₁ * b₂))) :
    ∃ V : vecModelSpace (scalarHInftyMatrix (b₁ * b₂)) ≃L[ℂ]
        vecModelSpace (diagTwoHInftyMatrix b₁ b₂),
      V.symm.toContinuousLinearMap ∘L
          vecCompressedShift (diagTwoHInftyMatrix b₁ b₂) ∘L V.toContinuousLinearMap =
        vecCompressedShift (scalarHInftyMatrix (b₁ * b₂)) ∧
      V ((vecModelSpace (scalarHInftyMatrix (b₁ * b₂))).orthogonalProjectionOnto
          (vecHardyStdBasis 0)) =
        diagTwoGenerator b₁ b₂ 0 := by
  have h1 : ∀ (K : Submodule ℂ (VecHardySpace (Fin 1))) [CompleteSpace K],
      (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ = K →
      ∃ V : K ≃L[ℂ] vecModelSpace (diagTwoHInftyMatrix b₁ b₂), V.symm.toContinuousLinearMap ∘L
            vecCompressedShift (diagTwoHInftyMatrix b₁ b₂) ∘L V.toContinuousLinearMap =
          compressedVecShift K ∧
        V (K.orthogonalProjectionOnto (vecHardyStdBasis 0)) = diagTwoGenerator b₁ b₂ 0 := by
    rintro K _ rfl
    exact ⟨unilateralOrbitModelEquiv hf, unilateralOrbitModelEquiv_conj hf,
      unilateralOrbitModelEquiv_proj_stdBasis hf 0⟩
  rw [vecCompressedShift_def (scalarHInftyMatrix (b₁ * b₂))]
  exact h1 (vecModelSpace (scalarHInftyMatrix (b₁ * b₂))) hK
/-- **Example 2.10 (`exx2`, Similarity $V^{-1} S_\Theta V = S_{b_1 b_2}$, lines 686–690 of
`arXiv:2203.01301v3`)**: under the hypotheses of Example 2.10, there exists an invertible bounded
linear operator $V : K_{b_1 b_2} \simeqL[\mathbb{C}] K_\Theta$ such that $V^{-1} S_\Theta V = S_{b_1
b_2}$ and $V(P_{K_{b_1 b_2}} e_0) = \vec{g}$. -/
theorem exists_diagTwoModelEquiv {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) :
    ∃ V : vecModelSpace (scalarHInftyMatrix (b₁ * b₂)) ≃L[ℂ]
        vecModelSpace (diagTwoHInftyMatrix b₁ b₂),
      V.symm.toContinuousLinearMap ∘L
          vecCompressedShift (diagTwoHInftyMatrix b₁ b₂) ∘L V.toContinuousLinearMap =
        vecCompressedShift (scalarHInftyMatrix (b₁ * b₂)) ∧
      V ((vecModelSpace (scalarHInftyMatrix (b₁ * b₂))).orthogonalProjectionOnto
          (vecHardyStdBasis 0)) =
        diagTwoGenerator b₁ b₂ 0 := by
  obtain ⟨A, B, hf⟩ := diagTwoHInftyMatrix_single_orbit_isHilbertFrame hb₁ hb₂ hδ hlow
  refine exists_modelEquiv_of_synthesis_eq hf ?_
  rw [unilateralOrbitSynthesisCLM_eq_diagTwoSynthesisCLM hf.isBesselFamily]
  exact (ker_diagTwoSynthesisCLM_eq hb₁ hb₂ hδ hlow).2

end Papers.arxiv_2203_01301
