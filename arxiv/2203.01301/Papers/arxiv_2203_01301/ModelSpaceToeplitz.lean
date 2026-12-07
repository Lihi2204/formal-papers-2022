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

public import Papers.arxiv_2203_01301.Defs
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Toeplitz Operators on Vector-Valued Model Spaces

This module formalizes Subsection 2.1 Part 1 (lines 333–510 of
`main.tex`) of *Frames of iterations and vector-valued model
spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v3`):
1. **Matrix Toeplitz and Rigid Matrix Algebra** (`matrixToeplitz_comp_finHardyShift`,
   `IsRigidMatrix.matrixToeplitzStar_comp_matrixToeplitz`,
   `IsRigidMatrix.isClosed_range_matrixToeplitz`, `vecModelSpace_eq_ker_matrixToeplitzStar`,
   `IsRigidMatrix.starProjection_vecModelSpace`, `isVecShiftCoinvariant_vecModelSpace`,
   `dense_hInfty_inter_vecModelSpace`).
2. **Densely Defined Toeplitz Operator $T_{\vec{g}^*}$ and Vector-to-Scalar Commutant Lifting**
   (`vecSymbolToeplitzStar`, `exists_matrixToeplitzStar_eq_on_vecModelSpace`).
3. **Lemma 2.4 (`Don`, `sarasony`)** (`vecSymbolToeplitzStar_bounded_on_vecModelSpace_iff`,
   `vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_range`).
4. **Equation `(2.6)` (`bess2-frame`)** (`tsum_norm_inner_vecCompressedShift_pow_sq_eq`,
   `sum_tsum_norm_inner_vecCompressedShift_pow_sq_eq`).
5. **Lemma 2.5 (`tujess`)** (`toeplitz_lowerBound_on_vecModelSpace_iff`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Topology
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Matrix Toeplitz Operators, Rigid Matrices, and Model Spaces $K_\Theta$ -/

private lemma toeplitz_mul_analytic {a b : CircleLInfty}
    (hb : b ∈ TauCeti.hardyMultiplierAlgebra) (f : TauCeti.HardySpace) :
    TauCeti.toeplitz (a * b) f = TauCeti.toeplitz a (TauCeti.toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    TauCeti.toeplitz_comp_of_analytic a b ((TauCeti.mem_hardyMultiplierAlgebra_iff b).mp hb)]
private lemma commute_hardyShift_toeplitz (a : TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) :
    TauCeti.hardyShift (TauCeti.toeplitz a.1 f) =
      TauCeti.toeplitz a.1 (TauCeti.hardyShift f) := by
  have h1 : fourierLp (T := 1) ∞ (1 : ℤ) ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  rw [TauCeti.hardyShift_def, ← toeplitz_mul_analytic a.2, mul_comm, toeplitz_mul_analytic h1]
private lemma commute_hardyShift_pow_toeplitz (a : TauCeti.hardyMultiplierAlgebra)
    (n : ℕ) (f : TauCeti.HardySpace) :
    (TauCeti.hardyShift ^ n) (TauCeti.toeplitz a.1 f) =
      TauCeti.toeplitz a.1 ((TauCeti.hardyShift ^ n) f) := by
  have hn : fourierLp (T := 1) ∞ (n : ℤ) ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n)
  rw [TauCeti.hardyShift_pow, ← toeplitz_mul_analytic a.2, mul_comm, toeplitz_mul_analytic hn]

/-- For any analytic matrix $\Theta \in (H^\infty)^{m \times k}$, $T_\Theta$ intertwines the
unilateral shifts: $S_m \circ T_\Theta = T_\Theta \circ S_k$. -/
theorem matrixToeplitz_comp_finHardyShift {m k : ℕ} (Θ : HInftyMatrix m k) :
    (finHardyShift m).comp (matrixToeplitz Θ) = (matrixToeplitz Θ).comp (finHardyShift k) := by
  ext1 h; ext1; ext1 i
  simp only [ContinuousLinearMap.comp_apply, vecUnilateralShift_apply, matrixToeplitz_apply,
    map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ commute_hardyShift_toeplitz (Θ i j) (h j)

/-- Pointwise evaluation of `matrixToeplitz_comp_finHardyShift`. -/
theorem finHardyShift_matrixToeplitz_apply {m k : ℕ} (Θ : HInftyMatrix m k)
    (h : FinHardySpace k) :
    finHardyShift m (matrixToeplitz Θ h) = matrixToeplitz Θ (finHardyShift k h) :=
  DFunLike.congr_fun (matrixToeplitz_comp_finHardyShift Θ) h

/-- The conjugate transpose $G^* \in (L^\infty)^{k \times m}$ of $G \in (L^\infty)^{m \times k}$. -/
def lInftyMatrixConjTranspose {m k : ℕ} (G : LInftyMatrix m k) : LInftyMatrix k m :=
  Matrix.of fun j i ↦ star (G i j)

@[simp]
theorem lInftyMatrixConjTranspose_apply {m k : ℕ} (G : LInftyMatrix m k) (j : Fin k) (i : Fin m) :
    lInftyMatrixConjTranspose G j i = star (G i j) := by rfl

/-- The adjoint of $T_G : (H^2)^k \toL[\mathbb{C}] (H^2)^m$ is $T_{G^*}$. -/
theorem adjoint_lInftyMatrixToeplitz {m k : ℕ} (G : LInftyMatrix m k) :
    (lInftyMatrixToeplitz G).adjoint = lInftyMatrixToeplitz (lInftyMatrixConjTranspose G) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_fintype, tsum_fintype]
  simp only [lInftyMatrixToeplitz_apply, lInftyMatrixConjTranspose_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right (TauCeti.toeplitz (G i j)),
    TauCeti.adjoint_toeplitz (G i j)]

/-- Coordinate formula $(T_{F^*} h)_j = \sum_{i=1}^m T_{\overline{F_{i,j}}} h_i$. -/
@[simp]
theorem matrixToeplitzStar_apply {m k : ℕ} (F : HInftyMatrix m k)
    (h : FinHardySpace m) (j : Fin k) :
    matrixToeplitzStar F h j = ∑ i : Fin m, TauCeti.toeplitz (star (F i j).1) (h i) := by
  have heq : matrixToeplitzStar F =
      lInftyMatrixToeplitz (lInftyMatrixConjTranspose (hInftyMatrixToLInfty F)) := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [matrixToeplitzStar_def, ContinuousLinearMap.adjoint_inner_right,
      ← adjoint_lInftyMatrixToeplitz, ContinuousLinearMap.adjoint_inner_right, matrixToeplitz_def]
  rw [heq, lInftyMatrixToeplitz_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [lInftyMatrixConjTranspose_apply, hInftyMatrixToLInfty_apply]

/-- Intertwining $S_k^* \circ T_{F^*} = T_{F^*} \circ S_m^*$. -/
theorem adjoint_finHardyShift_comp_matrixToeplitzStar {m k : ℕ} (F : HInftyMatrix m k) :
    (finHardyShift k).adjoint.comp (matrixToeplitzStar F) =
      (matrixToeplitzStar F).comp (finHardyShift m).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (matrixToeplitz_comp_finHardyShift F)
  simpa only [ContinuousLinearMap.adjoint_comp, matrixToeplitzStar_def] using h.symm

/-- Embedding a constant matrix $P \in \mathbb{C}^{m \times k}$ into $(H^\infty)^{m \times k}$. -/
def constHInftyMatrix {m k : ℕ} (P : Matrix (Fin m) (Fin k) ℂ) : HInftyMatrix m k :=
  Matrix.of fun i j ↦ algebraMap ℂ TauCeti.hardyMultiplierAlgebra (P i j)

@[simp]
theorem constHInftyMatrix_apply {m k : ℕ} (P : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (j : Fin k) :
    constHInftyMatrix P i j = algebraMap ℂ TauCeti.hardyMultiplierAlgebra (P i j) := by rfl

theorem matrixToeplitz_constHInftyMatrix_apply {m k : ℕ} (P : Matrix (Fin m) (Fin k) ℂ)
    (h : FinHardySpace k) (i : Fin m) :
    matrixToeplitz (constHInftyMatrix P) h i = ∑ j : Fin k, P i j • h j := by
  rw [matrixToeplitz_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change TauCeti.toeplitz (algebraMap ℂ CircleLInfty (P i j)) (h j) = P i j • h j
  rw [TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply]

/-- Composition of analytic matrix Toeplitz operators: $T_A \circ T_B = T_{A B}$. -/
theorem matrixToeplitz_comp_matrixToeplitz {m k l : ℕ}
    (A : HInftyMatrix m k) (B : HInftyMatrix k l) :
    (matrixToeplitz A).comp (matrixToeplitz B) = matrixToeplitz (A * B) := by
  ext1 h; ext1; ext1 i
  simp only [ContinuousLinearMap.comp_apply, matrixToeplitz_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoe : (∑ j : Fin k, A i j * B j r).1 = ∑ j : Fin k, (A i j).1 * (B j r).1 := by simp
  rw [hcoe, map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (toeplitz_mul_analytic (B j r).2 (h r)).symm

/-- Adjoint of a constant matrix Toeplitz operator: $(T_P)^* = T_{P^{\mathrm{H}}}$. -/
theorem adjoint_matrixToeplitz_constHInftyMatrix {m k : ℕ} (P : Matrix (Fin m) (Fin k) ℂ) :
    (matrixToeplitz (constHInftyMatrix P)).adjoint = matrixToeplitz (constHInftyMatrix Pᴴ) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_fintype, tsum_fintype]
  simp only [matrixToeplitz_constHInftyMatrix_apply, Matrix.conjTranspose_apply,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- For an idempotent matrix $P \in \mathbb{C}^{m \times m}$ ($P^2 = P$), $T_P^2 = T_P$. -/
theorem matrixToeplitz_constHInftyMatrix_comp_self {m : ℕ}
    {P : Matrix (Fin m) (Fin m) ℂ} (hP2 : P * P = P) :
    (matrixToeplitz (constHInftyMatrix P)).comp (matrixToeplitz (constHInftyMatrix P)) =
      matrixToeplitz (constHInftyMatrix P) := by
  rw [matrixToeplitz_comp_matrixToeplitz]; congr 1; ext i j
  simp only [constHInftyMatrix_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  rw [← Matrix.mul_apply, hP2]

private lemma coeFn_finset_sum_circleLInfty {ι : Type*} (s : Finset ι) (f : ι → CircleLInfty) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (∑ k ∈ s, f k : CircleLInfty) t = ∑ k ∈ s, (f k : CircleLInfty) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with t hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-- If $\Theta(t)^* \Theta(t) = P$ a.e. on $\mathbb{T}$, then $T_{\Theta^*} T_\Theta = T_P$. -/
theorem matrixToeplitzStar_comp_matrixToeplitz_of_ae_eq {m : ℕ}
    {Θ : HInftyMatrix m m} {P : Matrix (Fin m) (Fin m) ℂ}
    (hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = P) :
    (matrixToeplitzStar Θ).comp (matrixToeplitz Θ) = matrixToeplitz (constHInftyMatrix P) := by
  ext1 h; ext1; ext1 i
  simp only [ContinuousLinearMap.comp_apply, matrixToeplitzStar_apply, matrixToeplitz_apply]
  have hterm (k j : Fin m) :
      TauCeti.toeplitz (star (Θ k i).1) (TauCeti.toeplitz (Θ k j).1 (h j)) =
        TauCeti.toeplitz (star (Θ k i).1 * (Θ k j).1) (h j) :=
    (toeplitz_mul_analytic (Θ k j).2 (h j)).symm
  simp_rw [map_sum, hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_apply, ← map_sum]
  have hsum_eq : (∑ k : Fin m, star (Θ k i).1 * (Θ k j).1) =
      Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (P i j) := by
    apply Lp.ext
    have h1 := coeFn_finset_sum_circleLInfty Finset.univ fun k : Fin m ↦ star (Θ k i).1 * (Θ k j).1
    have h2 : ∀ k : Fin m, ⇑(star (Θ k i).1 * (Θ k j).1) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ star ((Θ k i).1 t) * (Θ k j).1 t := fun k ↦ by
      filter_upwards [Lp.coeFn_mul (star (Θ k i).1) (Θ k j).1,
        Lp.coeFn_star (Θ k i).1] with t hmul hst
      rw [hmul, Pi.mul_apply, hst, Pi.star_apply]
    filter_upwards [h1, eventually_all.mpr h2, hae,
      Lp.coeFn_const ∞ (AddCircle.haarAddCircle (T := 1)) (P i j)] with t hsum hpt hmat hconst
    have hmat_ij := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) hmat
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      evalHInftyMatrixCircle_apply] at hmat_ij
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ hpt k, hmat_ij, hconst, Function.const_apply]
  rw [hsum_eq, TauCeti.toeplitz_const, constHInftyMatrix_apply]
  change (P i j • ContinuousLinearMap.id ℂ TauCeti.HardySpace) (h j) =
    TauCeti.toeplitz (algebraMap ℂ CircleLInfty (P i j)) (h j)
  rw [TauCeti.toeplitz_algebraMap]

private lemma matrixToeplitz_comp_constHInftyMatrix_eq_of_ae_eq {m : ℕ}
    {Θ : HInftyMatrix m m} {P : Matrix (Fin m) (Fin m) ℂ} (hP2 : P * P = P) (hPH : Pᴴ = P)
    (hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = P) :
    (matrixToeplitz Θ).comp (matrixToeplitz (constHInftyMatrix P)) = matrixToeplitz Θ := by
  have hcomp := matrixToeplitzStar_comp_matrixToeplitz_of_ae_eq hae
  have hTP_adj : (matrixToeplitz (constHInftyMatrix P)).adjoint =
      matrixToeplitz (constHInftyMatrix P) := by
    rw [adjoint_matrixToeplitz_constHInftyMatrix, hPH]
  have hTP_idem := matrixToeplitz_constHInftyMatrix_comp_self hP2
  refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  set TP := matrixToeplitz (constHInftyMatrix P); set TΘ := matrixToeplitz Θ
  have hTP_apply (z : FinHardySpace m) : TP (TP z) = TP z := DFunLike.congr_fun hTP_idem z
  have h1 : ⟪TΘ (TP x), TΘ (TP x)⟫_ℂ = ⟪TP x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← matrixToeplitzStar_def, hcomp, ← ContinuousLinearMap.adjoint_inner_left, hTP_adj,
      hTP_apply, hTP_apply]
  have h2 : ⟪TΘ (TP x), TΘ x⟫_ℂ = ⟪TP x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← matrixToeplitzStar_def, hcomp, hTP_apply]
  have h3 : ⟪TΘ x, TΘ (TP x)⟫_ℂ = ⟪TP x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← matrixToeplitzStar_def, hcomp, ← ContinuousLinearMap.adjoint_inner_left, hTP_adj, hTP_apply]
  have h4 : ⟪TΘ x, TΘ x⟫_ℂ = ⟪TP x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← matrixToeplitzStar_def, hcomp]
  change ⟪TΘ (TP x) - TΘ x, TΘ (TP x) - TΘ x⟫_ℂ = 0
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4, sub_self]

/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$, there is an orthogonal projection
matrix $P \in \mathbb{C}^{m \times m}$ such that $T_{\Theta^*} T_\Theta = T_P$,
$T_\Theta T_P = T_\Theta$, and $T_\Theta T_{\Theta^*}$ is a self-adjoint idempotent projection. -/
theorem IsRigidMatrix.matrixToeplitzStar_comp_matrixToeplitz {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    (∃ P : Matrix (Fin m) (Fin m) ℂ,
      P * P = P ∧ Pᴴ = P ∧
        (matrixToeplitzStar Θ).comp (matrixToeplitz Θ) = matrixToeplitz (constHInftyMatrix P) ∧
        (matrixToeplitz Θ).comp (matrixToeplitz (constHInftyMatrix P)) = matrixToeplitz Θ) ∧
      ((matrixToeplitz Θ).comp (matrixToeplitzStar Θ)).comp
        ((matrixToeplitz Θ).comp (matrixToeplitzStar Θ)) =
          (matrixToeplitz Θ).comp (matrixToeplitzStar Θ) ∧
      IsSelfAdjoint ((matrixToeplitz Θ).comp (matrixToeplitzStar Θ)) := by
  obtain ⟨P, hP2, hPH, hae⟩ := isRigidMatrix_iff.mp hΘ
  have hcomp := matrixToeplitzStar_comp_matrixToeplitz_of_ae_eq hae
  have hΘP := matrixToeplitz_comp_constHInftyMatrix_eq_of_ae_eq hP2 hPH hae
  refine ⟨⟨P, hP2, hPH, hcomp, hΘP⟩, ?_, ?_⟩
  · ext1 x
    change matrixToeplitz Θ (((matrixToeplitzStar Θ).comp (matrixToeplitz Θ))
      (matrixToeplitzStar Θ x)) = matrixToeplitz Θ (matrixToeplitzStar Θ x)
    rw [hcomp, ← ContinuousLinearMap.comp_apply (matrixToeplitz Θ), hΘP]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      matrixToeplitzStar_def, ContinuousLinearMap.adjoint_adjoint]

/-- For a rigid matrix $\Theta$, $T_{\Theta^*} T_\Theta T_{\Theta^*} = T_{\Theta^*}$. -/
theorem IsRigidMatrix.matrixToeplitzStar_comp_matrixToeplitz_comp_matrixToeplitzStar {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    (matrixToeplitzStar Θ).comp ((matrixToeplitz Θ).comp (matrixToeplitzStar Θ)) =
      matrixToeplitzStar Θ := by
  rcases hΘ.matrixToeplitzStar_comp_matrixToeplitz with ⟨⟨P, _, hPH, hcomp, hΘP⟩, _, _⟩
  have hadj := congrArg ContinuousLinearMap.adjoint hΘP
  rw [ContinuousLinearMap.adjoint_comp, adjoint_matrixToeplitz_constHInftyMatrix, hPH,
    ← matrixToeplitzStar_def] at hadj
  rw [← ContinuousLinearMap.comp_assoc, hcomp, hadj]

/-- For a rigid matrix $\Theta$, $T_\Theta T_{\Theta^*} T_\Theta = T_\Theta$. -/
theorem IsRigidMatrix.matrixToeplitz_comp_matrixToeplitzStar_comp_matrixToeplitz {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    (matrixToeplitz Θ).comp ((matrixToeplitzStar Θ).comp (matrixToeplitz Θ)) =
      matrixToeplitz Θ := by
  rcases hΘ.matrixToeplitzStar_comp_matrixToeplitz with ⟨⟨_, _, _, hcomp, hΘP⟩, _, _⟩
  rw [hcomp, hΘP]

/-- For a rigid matrix $\Theta$, $\|T_\Theta\| \le 1$. -/
theorem IsRigidMatrix.norm_matrixToeplitz_le_one {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) : ‖matrixToeplitz Θ‖ ≤ 1 := by
  rcases hΘ.matrixToeplitzStar_comp_matrixToeplitz with ⟨⟨P, hP2, hPH, hcomp, _⟩, _, _⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
  have hTP_adj : (matrixToeplitz (constHInftyMatrix P)).adjoint =
      matrixToeplitz (constHInftyMatrix P) := by
    rw [adjoint_matrixToeplitz_constHInftyMatrix, hPH]
  set TP := matrixToeplitz (constHInftyMatrix P)
  have hTP_apply (z : FinHardySpace m) : TP (TP z) = TP z :=
    DFunLike.congr_fun (matrixToeplitz_constHInftyMatrix_comp_self hP2) z
  have hnorm_eq : ‖matrixToeplitz Θ x‖ ^ 2 = ‖TP x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ⟪matrixToeplitz Θ x, matrixToeplitz Θ x⟫_ℂ = ⟪TP x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        ← matrixToeplitzStar_def, hcomp]
    have h2 : ⟪TP x, TP x⟫_ℂ = ⟪TP x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hTP_adj, hTP_apply]
    exact congrArg RCLike.re (h1.trans h2.symm)
  have hpyth : ‖x‖ ^ 2 = ‖TP x‖ ^ 2 + ‖x - TP x‖ ^ 2 := by
    have horth : ⟪TP x, x - TP x⟫_ℂ = 0 := by
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hTP_adj, hTP_apply, sub_self]
    conv_lhs => rw [(add_sub_cancel (TP x) x).symm]
    rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
  have hsq : ‖matrixToeplitz Θ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hnorm_eq, hpyth]; linarith [sq_nonneg ‖x - TP x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a rigid matrix $\Theta$, $\|T_{\Theta^*}\| \le 1$. -/
theorem IsRigidMatrix.norm_matrixToeplitzStar_le_one {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) : ‖matrixToeplitzStar Θ‖ ≤ 1 := by
  rw [matrixToeplitzStar_def, LinearIsometryEquiv.norm_map]; exact hΘ.norm_matrixToeplitz_le_one

/-- For a rigid matrix $\Theta$, $\|T_\Theta T_{\Theta^*} x\| = \|T_{\Theta^*} x\|$. -/
theorem IsRigidMatrix.norm_matrixToeplitz_matrixToeplitzStar_apply {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (x : FinHardySpace m) :
    ‖matrixToeplitz Θ (matrixToeplitzStar Θ x)‖ = ‖matrixToeplitzStar Θ x‖ := by
  have hsq : ‖matrixToeplitz Θ (matrixToeplitzStar Θ x)‖ ^ 2 = ‖matrixToeplitzStar Θ x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ⟪matrixToeplitz Θ (matrixToeplitzStar Θ x),
        matrixToeplitz Θ (matrixToeplitzStar Θ x)⟫_ℂ =
        ⟪matrixToeplitzStar Θ x, matrixToeplitzStar Θ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← matrixToeplitzStar_def]
      have h2 := DFunLike.congr_fun
        hΘ.matrixToeplitzStar_comp_matrixToeplitz_comp_matrixToeplitzStar x
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun y ↦ ⟪y, matrixToeplitzStar Θ x⟫_ℂ) h2
    exact congrArg RCLike.re h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a rigid matrix $\Theta$, $T_\Theta (H^2)^m$ is closed in $(H^2)^m$. -/
theorem IsRigidMatrix.isClosed_range_matrixToeplitz {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    IsClosed (LinearMap.range (matrixToeplitz Θ).toLinearMap : Set (FinHardySpace m)) := by
  have hrange : (LinearMap.range (matrixToeplitz Θ).toLinearMap : Set (FinHardySpace m)) =
      {y : FinHardySpace m | matrixToeplitz Θ (matrixToeplitzStar Θ y) = y} := by
    ext y; change (∃ x, matrixToeplitz Θ x = y) ↔ matrixToeplitz Θ (matrixToeplitzStar Θ y) = y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ DFunLike.congr_fun
      hΘ.matrixToeplitz_comp_matrixToeplitzStar_comp_matrixToeplitz x,
      fun hy ↦ ⟨matrixToeplitzStar Θ y, hy⟩⟩
  rw [hrange]
  exact isClosed_eq
    ((matrixToeplitz Θ).continuous.comp (matrixToeplitzStar Θ).continuous) continuous_id

/-- The model space $K_\Theta = (T_\Theta (H^2)^m)^\perp$ equals $\ker T_{\Theta^*}$. -/
theorem vecModelSpace_eq_ker_matrixToeplitzStar {m : ℕ} (Θ : HInftyMatrix m m) :
    vecModelSpace Θ = LinearMap.ker (matrixToeplitzStar Θ).toLinearMap := by
  ext x
  rw [vecModelSpace_def, Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hx ↦ ext_inner_left ℂ fun y ↦ ?_, fun hx _ ⟨y, hy⟩ ↦ ?_⟩
  · rw [inner_zero_right, matrixToeplitzStar_def, ContinuousLinearMap.adjoint_inner_right]
    exact hx (matrixToeplitz Θ y) ⟨y, rfl⟩
  · rw [← hy]; change ⟪matrixToeplitz Θ y, x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← matrixToeplitzStar_def, hx, inner_zero_right]

/-- Namespace alias `IsRigidMatrix.vecModelSpace_eq_ker_matrixToeplitzStar`. -/
theorem IsRigidMatrix.vecModelSpace_eq_ker_matrixToeplitzStar {m : ℕ}
    {Θ : HInftyMatrix m m} (_hΘ : IsRigidMatrix Θ) :
    vecModelSpace Θ = LinearMap.ker (matrixToeplitzStar Θ).toLinearMap :=
  Papers.arxiv_2203_01301.vecModelSpace_eq_ker_matrixToeplitzStar Θ

/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$,
$P_{K_\Theta} = I - T_\Theta T_{\Theta^*}$. -/
theorem IsRigidMatrix.starProjection_vecModelSpace {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    (vecModelSpace Θ).starProjection =
      ContinuousLinearMap.id ℂ (FinHardySpace m) -
        (matrixToeplitz Θ).comp (matrixToeplitzStar Θ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hmem : x - matrixToeplitz Θ (matrixToeplitzStar Θ x) ∈ vecModelSpace Θ := by
    rw [hΘ.vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub]
    simpa only [ContinuousLinearMap.comp_apply, sub_eq_zero] using
      (DFunLike.congr_fun
        hΘ.matrixToeplitzStar_comp_matrixToeplitz_comp_matrixToeplitzStar x).symm
  have horth : matrixToeplitz Θ (matrixToeplitzStar Θ x) ∈ (vecModelSpace Θ)ᗮ := by
    rw [vecModelSpace_def]; exact Submodule.le_orthogonal_orthogonal _ ⟨matrixToeplitzStar Θ x, rfl⟩
  have hsplit : x = (x - matrixToeplitz Θ (matrixToeplitzStar Θ x)) +
      matrixToeplitz Θ (matrixToeplitzStar Θ x) := (sub_add_cancel x _).symm
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
    (Submodule.starProjection_apply_eq_zero_iff (vecModelSpace Θ)).mpr horth, add_zero]; rfl

/-- Pointwise evaluation of `IsRigidMatrix.starProjection_vecModelSpace`. -/
theorem IsRigidMatrix.starProjection_vecModelSpace_apply {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (x : FinHardySpace m) :
    (vecModelSpace Θ).starProjection x = x - matrixToeplitz Θ (matrixToeplitzStar Θ x) := by
  rw [hΘ.starProjection_vecModelSpace]; rfl

/-- For any $\Theta \in (H^\infty)^{m \times m}$, $K_\Theta$ is $S_m^*$-invariant. -/
theorem adjoint_finHardyShift_mem_vecModelSpace {m : ℕ} (Θ : HInftyMatrix m m)
    {x : FinHardySpace m} (hx : x ∈ vecModelSpace Θ) :
    (finHardyShift m).adjoint x ∈ vecModelSpace Θ := by
  rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hx ⊢
  have hcomm := DFunLike.congr_fun (adjoint_finHardyShift_comp_matrixToeplitzStar Θ) x
  simp only [ContinuousLinearMap.comp_apply] at hcomm; rw [← hcomm, hx, map_zero]

/-- For any $\Theta \in (H^\infty)^{m \times m}$, $K_\Theta$ is $S$-coinvariant. -/
theorem isVecShiftCoinvariant_vecModelSpace {m : ℕ} (Θ : HInftyMatrix m m) :
    IsVecShiftCoinvariant (vecModelSpace Θ) := by
  rw [isVecShiftCoinvariant_iff]; refine ⟨instIsClosedVecModelSpace Θ, fun x hx ↦ ?_⟩
  rw [Submodule.mem_orthogonal] at hx ⊢; intro y hy; rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (adjoint_finHardyShift_mem_vecModelSpace Θ hy)

/-- Namespace alias `IsRigidMatrix.isVecShiftCoinvariant_vecModelSpace`. -/
theorem IsRigidMatrix.isVecShiftCoinvariant_vecModelSpace {m : ℕ}
    {Θ : HInftyMatrix m m} (_hΘ : IsRigidMatrix Θ) :
    IsVecShiftCoinvariant (vecModelSpace Θ) :=
  Papers.arxiv_2203_01301.isVecShiftCoinvariant_vecModelSpace Θ

/-- The subspace $(H^\infty)^m \subset (H^2)^m$ of bounded analytic vector functions. -/
def finHInftySubmodule (m : ℕ) : Submodule ℂ (FinHardySpace m) where
  carrier := {h : FinHardySpace m | ∀ i : Fin m,
    ∃ a : TauCeti.hardyMultiplierAlgebra, h i = TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)}
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; refine ⟨a + b, ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, ha, hb, Subalgebra.coe_add, map_add, add_apply]
  zero_mem' i := ⟨0, by simp⟩
  smul_mem' c {x} hx i := by
    obtain ⟨a, ha⟩ := hx i; refine ⟨c • a, ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, ha, Subalgebra.coe_smul, map_smul, smul_apply]

/-- The polynomial subspace $\mathcal{P}^m \subset (H^2)^m$ spanned by monomial vectors. -/
def finPolynomialSubmodule (m : ℕ) : Submodule ℂ (FinHardySpace m) :=
  Submodule.span ℂ (Set.range fun p : Fin m × ℕ ↦
    lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 p.1
      (TauCeti.hardyBasis p.2))

/-- Every analytic polynomial vector in $\mathcal{P}^m$ lies in $(H^\infty)^m$. -/
theorem finPolynomialSubmodule_le_finHInftySubmodule (m : ℕ) :
    finPolynomialSubmodule m ≤ finHInftySubmodule m := by
  rw [finPolynomialSubmodule, Submodule.span_le]; rintro _ ⟨⟨i₀, n⟩, rfl⟩ i
  change ∃ a : TauCeti.hardyMultiplierAlgebra,
    lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀
      (TauCeti.hardyBasis n) i = TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)
  rw [lp.singleContinuousLinearMap_apply]
  by_cases hi : i = i₀
  · subst hi; rw [lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)]
    refine ⟨⟨fourierLp (T := 1) ∞ (n : ℤ),
      (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n)⟩, ?_⟩
    simpa only [add_zero] using (TauCeti.toeplitz_fourierLp_natCast_hardyBasis n 0).symm
  · rw [lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀ _ hi]; exact ⟨0, by simp⟩

/-- The polynomial subspace $\mathcal{P}^m$ is dense in $(H^2)^m$. -/
theorem dense_finPolynomialSubmodule (m : ℕ) :
    Dense (finPolynomialSubmodule m : Set (FinHardySpace m)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]; intro x _
  set P := (finPolynomialSubmodule m).topologicalClosure
  have hP_comp : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsplit := P.starProjection_add_starProjection_orthogonal x
  have horth : Pᗮ.starProjection x = 0 := by
    set y := Pᗮ.starProjection x; have hy : y ∈ Pᗮ := Pᗮ.starProjection_apply_mem x
    ext1; ext1 i; apply TauCeti.hardyBasis.repr.injective; ext n
    rw [lp.coeFn_zero, Pi.zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply,
      HilbertBasis.repr_apply_apply]
    have hgen_mem : lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
        (TauCeti.hardyBasis n) ∈ P :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, n), rfl⟩)
    have h0 := (Submodule.mem_orthogonal P y).mp hy _ hgen_mem
    rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single i] at h0
    · simpa [lp.singleContinuousLinearMap_apply,
        lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)] using h0
    · intro j _ hj; rw [lp.singleContinuousLinearMap_apply,
        lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hj, inner_zero_left]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [horth, add_zero] at hsplit; exact hsplit ▸ P.starProjection_apply_mem x

private lemma toeplitz_star_hardyBasis_mem_hardyMultiplierAlgebra
    (a : TauCeti.hardyMultiplierAlgebra) (n : ℕ) :
    ∃ b : TauCeti.hardyMultiplierAlgebra,
      TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis n) =
        TauCeti.toeplitz b.1 (TauCeti.hardyBasis 0) := by
  induction n with
  | zero =>
    refine ⟨algebraMap ℂ TauCeti.hardyMultiplierAlgebra
      (TauCeti.hardyBasis.repr (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis 0)) 0), ?_⟩
    apply TauCeti.hardyBasis.repr.injective; ext k
    change TauCeti.hardyBasis.repr (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis 0)) k =
      TauCeti.hardyBasis.repr (TauCeti.toeplitz (algebraMap ℂ CircleLInfty _)
        (TauCeti.hardyBasis 0)) k
    rw [TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Pi.single_eq_of_ne (Nat.succ_ne_zero r), mul_zero]
      have hbasis : TauCeti.hardyBasis (r + 1) =
          (TauCeti.hardyShift ^ (r + 1)) (TauCeti.hardyBasis 0) := by
        rw [TauCeti.hardyShift_pow_hardyBasis, add_zero]
      rw [HilbertBasis.repr_apply_apply, hbasis, ← TauCeti.adjoint_toeplitz a.1,
        ContinuousLinearMap.adjoint_inner_right, ← commute_hardyShift_pow_toeplitz a (r + 1)]
      apply inner_eq_zero_symm.mp
      rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyShift_pow,
        TauCeti.hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
      exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by omega)
  | succ k ih =>
    obtain ⟨bk, hbk⟩ := ih
    let c₀ : ℂ :=
      TauCeti.hardyBasis.repr (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis (k + 1))) 0
    let e₁ : TauCeti.hardyMultiplierAlgebra := ⟨fourierLp (T := 1) ∞ (1 : ℤ),
      (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one⟩
    refine ⟨algebraMap ℂ TauCeti.hardyMultiplierAlgebra c₀ + e₁ * bk, ?_⟩
    apply TauCeti.hardyBasis.repr.injective; ext r
    have hsplit : TauCeti.toeplitz (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c₀ + e₁ * bk).1
        (TauCeti.hardyBasis 0) = c₀ • TauCeti.hardyBasis 0 +
          TauCeti.hardyShift (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis k)) := by
      change TauCeti.toeplitz (algebraMap ℂ CircleLInfty c₀ +
        fourierLp (T := 1) ∞ (1 : ℤ) * bk.1) (TauCeti.hardyBasis 0) = _
      rw [map_add, add_apply, TauCeti.toeplitz_algebraMap, smul_apply,
        ContinuousLinearMap.id_apply, toeplitz_mul_analytic bk.2, ← hbk, ← TauCeti.hardyShift_def]
    have h_rhs : TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c₀ + e₁ * bk).1
          (TauCeti.hardyBasis 0)) r =
        c₀ * (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) r +
          TauCeti.hardyBasis.repr
            (TauCeti.hardyShift (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis k))) r := by
      rw [hsplit, map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self]
    rw [h_rhs, lp.single_apply]
    cases r with
    | zero =>
      simp only [Pi.single_eq_same, mul_one]
      have h0 : TauCeti.hardyBasis.repr
          (TauCeti.hardyShift (TauCeti.toeplitz (star a.1) (TauCeti.hardyBasis k))) 0 = 0 := by
        rw [TauCeti.hardyShift_def, TauCeti.hardyBasis_repr_toeplitz_apply,
          fourierCoeff_fourierLp_smul]
        exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by norm_num)
      rw [h0, add_zero]
    | succ s =>
      simp only [Pi.single_eq_of_ne (Nat.succ_ne_zero s), mul_zero, zero_add]
      have hinner (u v : TauCeti.HardySpace) :
          ⟪TauCeti.hardyShift u, TauCeti.hardyShift v⟫_ℂ = ⟪u, v⟫_ℂ :=
        (LinearMap.norm_map_iff_inner_map_map TauCeti.hardyShift.toLinearMap).mp
          TauCeti.norm_hardyShift_apply u v
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ← TauCeti.hardyShift_hardyBasis s, hinner, ← TauCeti.adjoint_toeplitz a.1,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        ← commute_hardyShift_toeplitz a, ← TauCeti.hardyShift_hardyBasis k, hinner]
private lemma matrixToeplitz_mem_finHInftySubmodule {m k : ℕ} (F : HInftyMatrix m k)
    {h : FinHardySpace k} (hh : h ∈ finHInftySubmodule k) :
    matrixToeplitz F h ∈ finHInftySubmodule m := fun i ↦ by
  choose a ha using hh; refine ⟨∑ j : Fin k, F i j * a j, ?_⟩
  have hcoe : (∑ j : Fin k, F i j * a j).1 = ∑ j : Fin k, (F i j).1 * (a j).1 := by simp
  rw [matrixToeplitz_apply, hcoe, map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j, toeplitz_mul_analytic (a j).2]
private lemma matrixToeplitzStar_finPolynomialSubmodule_le_finHInftySubmodule {m k : ℕ}
    (F : HInftyMatrix m k) :
    (finPolynomialSubmodule m).map (matrixToeplitzStar F).toLinearMap ≤
      finHInftySubmodule k := by
  rw [Submodule.map_le_iff_le_comap, finPolynomialSubmodule, Submodule.span_le]
  rintro _ ⟨⟨i₀, n⟩, rfl⟩ j
  change ∃ b : TauCeti.hardyMultiplierAlgebra,
    matrixToeplitzStar F (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀
      (TauCeti.hardyBasis n)) j = TauCeti.toeplitz b.1 (TauCeti.hardyBasis 0)
  rw [matrixToeplitzStar_apply, Finset.sum_eq_single i₀]
  · rw [lp.singleContinuousLinearMap_apply,
      lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)]
    exact toeplitz_star_hardyBasis_mem_hardyMultiplierAlgebra (F i₀ j) n
  · intro i _ hi; rw [lp.singleContinuousLinearMap_apply,
      lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀ _ hi, map_zero]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$, $P_{K_\Theta}(\mathcal{P}^m) \subset
(H^\infty)^m \cap K_\Theta$ (lines 392–396 of `arXiv:2203.01301v3`). -/
theorem IsRigidMatrix.starProjection_finPolynomialSubmodule_mem_finHInftySubmodule {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    {p : FinHardySpace m} (hp : p ∈ finPolynomialSubmodule m) :
    (vecModelSpace Θ).starProjection p ∈ finHInftySubmodule m := by
  rw [hΘ.starProjection_vecModelSpace_apply]
  refine (finHInftySubmodule m).sub_mem (finPolynomialSubmodule_le_finHInftySubmodule m hp) ?_
  exact matrixToeplitz_mem_finHInftySubmodule Θ
    (matrixToeplitzStar_finPolynomialSubmodule_le_finHInftySubmodule Θ ⟨p, hp, rfl⟩)

/-- For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$,
$(I - T_\Theta T_{\Theta^*})(\mathcal{P}^m) \subset (H^\infty)^m \cap K_\Theta$ is dense in
$K_\Theta$ (lines 392–398 of `arXiv:2203.01301v3`). -/
theorem dense_hInfty_inter_vecModelSpace {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    Dense (((finHInftySubmodule m ⊓ vecModelSpace Θ).comap
      (vecModelSpace Θ).subtype : Submodule ℂ (vecModelSpace Θ)) :
        Set (vecModelSpace Θ)) := by
  have hsurj : Function.Surjective (vecModelSpace Θ).orthogonalProjectionOnto := fun y ↦
    ⟨y.1, Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr y.2⟩
  have hproj_dense : Dense ((vecModelSpace Θ).orthogonalProjectionOnto ''
      (finPolynomialSubmodule m : Set (FinHardySpace m))) :=
    hsurj.denseRange.dense_image (vecModelSpace Θ).orthogonalProjectionOnto.continuous
      (dense_finPolynomialSubmodule m)
  refine hproj_dense.mono ?_; rintro _ ⟨p, hp, rfl⟩
  exact ⟨hΘ.starProjection_finPolynomialSubmodule_mem_finHInftySubmodule hp,
    (vecModelSpace Θ).starProjection_apply_mem p⟩

/-! ### Section 2: Densely Defined Toeplitz Operator $T_{\vec{g}^*}$ and Commutant Lifting -/

private lemma finHardyShift_pow_apply {m : ℕ} (n : ℕ) (x : FinHardySpace m) (i : Fin m) :
    ((finHardyShift m ^ n) x) i = (TauCeti.hardyShift ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (finHardyShift m ^ (k + 1)) x = finHardyShift m ((finHardyShift m ^ k) x) := by
      rw [pow_succ']; rfl
    have h2 : (TauCeti.hardyShift ^ (k + 1)) (x i) =
        TauCeti.hardyShift ((TauCeti.hardyShift ^ k) (x i)) := by rw [pow_succ']; rfl
    rw [h1, h2, vecUnilateralShift_apply, ih]
private lemma memℓp_inner_finHardyShift_pow {m : ℕ}
    (g : FinHardySpace m) {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    Memℓp (fun n : ℕ ↦ ⟪(finHardyShift m ^ n) g, h⟫_ℂ) 2 := by
  choose a ha using hh
  let ψ : CircleL2 :=
    ∑ i : Fin m, MeasureTheory.Lp.multiplicationOperator (a i).1 (star (g i : CircleL2))
  let φ : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto ψ
  have hcoeff : (fun n : ℕ ↦ ⟪(finHardyShift m ^ n) g, h⟫_ℂ) = ⇑(TauCeti.hardyBasis.repr φ) := by
    ext n; rw [lp.inner_eq_tsum, tsum_fintype, HilbertBasis.repr_apply_apply]
    change (∑ i : Fin m, ⟪((finHardyShift m ^ n) g) i, h i⟫_ℂ) =
      ⟪(TauCeti.hardyBasis n : CircleL2), TauCeti.hardySubmodule.starProjection ψ⟫_ℂ
    have hproj : ⟪(TauCeti.hardyBasis n : CircleL2), TauCeti.hardySubmodule.starProjection ψ⟫_ℂ =
        ⟪(TauCeti.hardyBasis n : CircleL2), ψ⟫_ℂ := by
      have horth := (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp
        (Submodule.sub_starProjection_mem_orthogonal ψ)
        (TauCeti.hardyBasis n : CircleL2) (TauCeti.hardyBasis n).2
      rwa [inner_sub_right, sub_eq_zero, eq_comm] at horth
    rw [hproj]; simp only [ψ, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finHardyShift_pow_apply, ha i, TauCeti.inner_toeplitz_apply, TauCeti.hardyShift_pow,
      TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.coe_hardyBasis, TauCeti.coe_hardyBasis,
      Nat.cast_zero, ← MeasureTheory.Lp.multiplicationOperator_apply,
      ← MeasureTheory.Lp.multiplicationOperator_apply, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [
      MeasureTheory.Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ)) (g i : CircleL2),
      MeasureTheory.Lp.multiplicationOperator_ae (a i).1 (fourierBasis (T := 1) 0),
      MeasureTheory.Lp.multiplicationOperator_ae (a i).1 (star (g i : CircleL2)),
      Lp.coeFn_star (g i : CircleL2), coeFn_fourierLp (T := 1) 2 0,
      coeFn_fourierLp (T := 1) 2 (n : ℤ),
      coeFn_fourierLp (T := 1) ∞ (n : ℤ)] with t h1 h2 h3 hst h0 hn2 hninf
    rw [h1, h2, h3, hst, coe_fourierBasis, h0, hn2, hninf, Pi.star_apply, fourier_zero]
    simp only [RCLike.inner_apply, smul_eq_mul, map_mul, RCLike.star_def]; ring
  rw [hcoeff]; exact lp.memℓp (TauCeti.hardyBasis.repr φ)

/-- The densely defined Toeplitz operator $T_{\vec{g}^*} \vec{h} \in H^2(\mathbb{T})$ for
$\vec{g} \in (H^2)^m$ and $\vec{h} \in (H^\infty)^m \subset (H^2)^m$ (lines 361–363 and 450–455 of
`arXiv:2203.01301v3`), totalized to `0` when $\vec{h} \notin (H^\infty)^m$. -/
noncomputable def vecSymbolToeplitzStar {m : ℕ} (g h : FinHardySpace m) :
    TauCeti.HardySpace := by
  classical
  exact if hh : h ∈ finHInftySubmodule m then
    TauCeti.hardyBasis.repr.symm ⟨fun n : ℕ ↦ ⟪(finHardyShift m ^ n) g, h⟫_ℂ,
      memℓp_inner_finHardyShift_pow g hh⟩
  else 0

/-- For $\vec{g} \in (H^2)^m$ and $\vec{h} \in (H^\infty)^m$, the $n$-th Taylor coefficient of
$T_{\vec{g}^*} \vec{h}$ is $\langle S_m^n \vec{g}, \vec{h} \rangle_{(H^2)^m}$. -/
@[simp]
theorem hardyBasis_repr_vecSymbolToeplitzStar {m : ℕ} (g : FinHardySpace m)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) (n : ℕ) :
    TauCeti.hardyBasis.repr (vecSymbolToeplitzStar g h) n = ⟪(finHardyShift m ^ n) g, h⟫_ℂ := by
  simp only [vecSymbolToeplitzStar, hh, ↓reduceDIte, LinearIsometryEquiv.apply_symm_apply]

/-- Inner product formula $\langle e_n, T_{\vec{g}^*} \vec{h} \rangle_{H^2} =
\langle S_m^n \vec{g}, \vec{h} \rangle_{(H^2)^m}$ for $\vec{h} \in (H^\infty)^m$. -/
theorem inner_hardyBasis_vecSymbolToeplitzStar {m : ℕ} (g : FinHardySpace m)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) (n : ℕ) :
    ⟪TauCeti.hardyBasis n, vecSymbolToeplitzStar g h⟫_ℂ = ⟪(finHardyShift m ^ n) g, h⟫_ℂ := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr_vecSymbolToeplitzStar g hh n]

/-- Parseval identity $\|T_{\vec{g}^*} \vec{h}\|_{H^2}^2 =
\sum_{n \ge 0} |\langle S_m^n \vec{g}, \vec{h} \rangle|^2$ for $\vec{h} \in (H^\infty)^m$. -/
theorem norm_vecSymbolToeplitzStar_sq {m : ℕ} (g : FinHardySpace m)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    Summable (fun n : ℕ ↦ ‖⟪(finHardyShift m ^ n) g, h⟫_ℂ‖ ^ 2) ∧
      ‖vecSymbolToeplitzStar g h‖ ^ 2 = ∑' n : ℕ, ‖⟪(finHardyShift m ^ n) g, h⟫_ℂ‖ ^ 2 := by
  let c : lp (fun _ : ℕ ↦ ℂ) 2 := TauCeti.hardyBasis.repr (vecSymbolToeplitzStar g h)
  have hc_eq : ∀ n : ℕ, c n = ⟪(finHardyShift m ^ n) g, h⟫_ℂ :=
    hardyBasis_repr_vecSymbolToeplitzStar g hh
  have hsum : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htsum : ‖vecSymbolToeplitzStar g h‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    simpa only [Real.rpow_two] using h
  simp_rw [hc_eq] at hsum htsum; exact ⟨hsum, htsum⟩

/-- Additivity of $T_{\vec{g}^*} \vec{h}$ in the symbol $\vec{g}$. -/
theorem vecSymbolToeplitzStar_add_left {m : ℕ} (g₁ g₂ h : FinHardySpace m) :
    vecSymbolToeplitzStar (g₁ + g₂) h =
      vecSymbolToeplitzStar g₁ h + vecSymbolToeplitzStar g₂ h := by
  by_cases hh : h ∈ finHInftySubmodule m
  · apply TauCeti.hardyBasis.repr.injective; ext n
    rw [map_add, lp.coeFn_add, Pi.add_apply, hardyBasis_repr_vecSymbolToeplitzStar (g₁ + g₂) hh n,
      hardyBasis_repr_vecSymbolToeplitzStar g₁ hh n,
      hardyBasis_repr_vecSymbolToeplitzStar g₂ hh n, map_add, inner_add_left]
  · simp [vecSymbolToeplitzStar, hh]

/-- Subtraction in the symbol $\vec{g}$ for $T_{\vec{g}^*} \vec{h}$. -/
theorem vecSymbolToeplitzStar_sub_left {m : ℕ} (g₁ g₂ h : FinHardySpace m) :
    vecSymbolToeplitzStar (g₁ - g₂) h =
      vecSymbolToeplitzStar g₁ h - vecSymbolToeplitzStar g₂ h := by
  by_cases hh : h ∈ finHInftySubmodule m
  · apply TauCeti.hardyBasis.repr.injective; ext n
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hardyBasis_repr_vecSymbolToeplitzStar (g₁ - g₂) hh n,
      hardyBasis_repr_vecSymbolToeplitzStar g₁ hh n,
      hardyBasis_repr_vecSymbolToeplitzStar g₂ hh n, map_sub, inner_sub_left]
  · simp [vecSymbolToeplitzStar, hh]

/-- Additivity of $T_{\vec{g}^*} \vec{h}$ in $\vec{h} \in (H^\infty)^m$. -/
theorem vecSymbolToeplitzStar_add_right {m : ℕ} (g : FinHardySpace m)
    {h₁ h₂ : FinHardySpace m} (hh₁ : h₁ ∈ finHInftySubmodule m)
    (hh₂ : h₂ ∈ finHInftySubmodule m) :
    vecSymbolToeplitzStar g (h₁ + h₂) =
      vecSymbolToeplitzStar g h₁ + vecSymbolToeplitzStar g h₂ := by
  have hh : h₁ + h₂ ∈ finHInftySubmodule m := (finHInftySubmodule m).add_mem hh₁ hh₂
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [map_add, lp.coeFn_add, Pi.add_apply, hardyBasis_repr_vecSymbolToeplitzStar g hh n,
    hardyBasis_repr_vecSymbolToeplitzStar g hh₁ n,
    hardyBasis_repr_vecSymbolToeplitzStar g hh₂ n, inner_add_right]

/-- Scalar linearity of $T_{\vec{g}^*} \vec{h}$ in $\vec{h} \in (H^\infty)^m$. -/
theorem vecSymbolToeplitzStar_smul_right {m : ℕ} (g : FinHardySpace m) (c : ℂ)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    vecSymbolToeplitzStar g (c • h) = c • vecSymbolToeplitzStar g h := by
  have hch : c • h ∈ finHInftySubmodule m := (finHInftySubmodule m).smul_mem c hh
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hardyBasis_repr_vecSymbolToeplitzStar g hch n,
    hardyBasis_repr_vecSymbolToeplitzStar g hh n, inner_smul_right]

/-- When $\vec{g} \in (H^\infty)^m$ is given by an analytic column $F \in (H^\infty)^{m \times 1}$
with $g_i = T_{F_{i, 0}} e_0$, $T_{\vec{g}^*} \vec{h}$ coincides with $(T_{F^*} \vec{h})_0$ for all
$\vec{h} \in (H^\infty)^m$. -/
theorem vecSymbolToeplitzStar_eq_matrixToeplitzStar {m : ℕ}
    (F : HInftyMatrix m 1) (g : FinHardySpace m)
    (hg : ∀ i : Fin m, g i = TauCeti.toeplitz (F i 0).1 (TauCeti.hardyBasis 0))
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    vecSymbolToeplitzStar g h = matrixToeplitzStar F h 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [hardyBasis_repr_vecSymbolToeplitzStar g hh n, HilbertBasis.repr_apply_apply,
    matrixToeplitzStar_apply, inner_sum, lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbasis : TauCeti.hardyBasis n = (TauCeti.hardyShift ^ n) (TauCeti.hardyBasis 0) := by
    rw [TauCeti.hardyShift_pow_hardyBasis, add_zero]
  rw [finHardyShift_pow_apply, hg i, ← TauCeti.adjoint_toeplitz (F i 0).1,
    ContinuousLinearMap.adjoint_inner_right, hbasis, ← commute_hardyShift_pow_toeplitz (F i 0) n]

private lemma adjoint_finHardyShift_apply {m : ℕ} (x : FinHardySpace m) (i : Fin m) :
    ((finHardyShift m).adjoint x) i = TauCeti.hardyShift.adjoint (x i) := by
  apply ext_inner_left ℂ; intro u
  have hsingle : finHardyShift m
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i u) =
      lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
        (TauCeti.hardyShift u) := by
    ext1; ext1 j
    rw [vecUnilateralShift_apply, lp.singleContinuousLinearMap_apply,
      lp.singleContinuousLinearMap_apply]
    by_cases hji : j = i
    · subst hji; rw [lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace),
        lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)]
    · rw [lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hji,
        lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hji, map_zero]
  have h1 := ContinuousLinearMap.adjoint_inner_right (finHardyShift m)
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i u) x
  rw [hsingle, lp.singleContinuousLinearMap_apply, lp.singleContinuousLinearMap_apply,
    lp.inner_single_left, lp.inner_single_left, ← ContinuousLinearMap.adjoint_inner_right] at h1
  exact h1
private lemma adjoint_finHardyShift_pow_apply {m : ℕ} (n : ℕ) (x : FinHardySpace m) (i : Fin m) :
    (((finHardyShift m).adjoint ^ n) x) i = (TauCeti.hardyShift.adjoint ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, adjoint_finHardyShift_apply, ih, pow_succ', mul_apply_eq_comp]
private lemma adjoint_hardyShift_toeplitz_hardyBasis_zero (a : TauCeti.hardyMultiplierAlgebra) :
    ∃ b : TauCeti.hardyMultiplierAlgebra,
      TauCeti.hardyShift.adjoint (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)) =
        TauCeti.toeplitz b.1 (TauCeti.hardyBasis 0) := by
  let c₀ : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)) 0
  let a₀ : TauCeti.hardyMultiplierAlgebra := a - algebraMap ℂ TauCeti.hardyMultiplierAlgebra c₀
  have ha₀_apply (u : TauCeti.HardySpace) :
      TauCeti.toeplitz a₀.1 u = TauCeti.toeplitz a.1 u - c₀ • u := by
    change TauCeti.toeplitz (a.1 - algebraMap ℂ CircleLInfty c₀) u = _
    rw [map_sub, sub_apply, TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply]
  have ha₀_zero : TauCeti.hardyBasis.repr (TauCeti.toeplitz a₀.1 (TauCeti.hardyBasis 0)) 0 = 0 := by
    rw [ha₀_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply_self, mul_one, sub_self]
  have hstar_zero : TauCeti.toeplitz (star a₀.1) (TauCeti.hardyBasis 0) = 0 := by
    apply TauCeti.hardyBasis.repr.injective; ext k
    change TauCeti.hardyBasis.repr (TauCeti.toeplitz (star a₀.1) (TauCeti.hardyBasis 0)) k =
      TauCeti.hardyBasis.repr (0 : TauCeti.HardySpace) k
    rw [LinearIsometryEquiv.map_zero, lp.coeFn_zero, Pi.zero_apply]
    cases k with
    | zero =>
      rw [HilbertBasis.repr_apply_apply, ← TauCeti.adjoint_toeplitz a₀.1,
        ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
        ← HilbertBasis.repr_apply_apply, ha₀_zero, map_zero]
    | succ r =>
      have hbasis : TauCeti.hardyBasis (r + 1) =
          (TauCeti.hardyShift ^ (r + 1)) (TauCeti.hardyBasis 0) := by
        rw [TauCeti.hardyShift_pow_hardyBasis, add_zero]
      rw [HilbertBasis.repr_apply_apply, hbasis, ← TauCeti.adjoint_toeplitz a₀.1,
        ContinuousLinearMap.adjoint_inner_right, ← commute_hardyShift_pow_toeplitz a₀ (r + 1)]
      apply inner_eq_zero_symm.mp
      rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyShift_pow,
        TauCeti.hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
      exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by omega)
  have ha₀_repr_zero (u : TauCeti.HardySpace) :
      TauCeti.hardyBasis.repr (TauCeti.toeplitz a₀.1 u) 0 = 0 := by
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      TauCeti.adjoint_toeplitz, hstar_zero, inner_zero_left]
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    TauCeti.hardyShift.adjoint.comp (TauCeti.toeplitz a₀.1)
  have hcomm : Commute T (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) := by
    rw [commute_iff_eq, ← TauCeti.hardyShift_def]; ext1 u
    change TauCeti.hardyShift.adjoint (TauCeti.toeplitz a₀.1 (TauCeti.hardyShift u)) =
      TauCeti.hardyShift (TauCeti.hardyShift.adjoint (TauCeti.toeplitz a₀.1 u))
    rw [← commute_hardyShift_toeplitz a₀, HardyModelSpace.adjoint_hardyShift_hardyShift,
      HardyModelSpace.hardyShift_adjoint_hardyShift, ha₀_repr_zero u, zero_smul, sub_zero]
  obtain ⟨b, hb, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute T).mpr hcomm
  refine ⟨b, ?_⟩; rw [hb]
  change TauCeti.hardyShift.adjoint (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)) =
    TauCeti.hardyShift.adjoint (TauCeti.toeplitz a₀.1 (TauCeti.hardyBasis 0))
  rw [ha₀_apply, map_sub, map_smul, HardyModelSpace.adjoint_hardyShift_hardyBasis_zero,
    smul_zero, sub_zero]

/-- For any $\vec{h} \in (H^\infty)^m$, $S_m^* \vec{h} \in (H^\infty)^m$. -/
theorem adjoint_finHardyShift_mem_finHInftySubmodule {m : ℕ}
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    (finHardyShift m).adjoint h ∈ finHInftySubmodule m := fun i ↦ by
  obtain ⟨a, ha⟩ := hh i; rw [adjoint_finHardyShift_apply, ha]
  exact adjoint_hardyShift_toeplitz_hardyBasis_zero a

/-- Intertwining relation $T_{\vec{g}^*}(S_m^* \vec{h}) = S_1^*(T_{\vec{g}^*} \vec{h})$ for
$\vec{g} \in (H^2)^m$ and $\vec{h} \in (H^\infty)^m$ (line 413 of `arXiv:2203.01301v3`). -/
theorem vecSymbolToeplitzStar_adjoint_finHardyShift {m : ℕ}
    (g : FinHardySpace m) {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    vecSymbolToeplitzStar g ((finHardyShift m).adjoint h) =
      TauCeti.hardyShift.adjoint (vecSymbolToeplitzStar g h) := by
  have hh' := adjoint_finHardyShift_mem_finHInftySubmodule hh
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [hardyBasis_repr_vecSymbolToeplitzStar g hh' n,
    HardyModelSpace.hardyBasis_repr_adjoint_hardyShift,
    hardyBasis_repr_vecSymbolToeplitzStar g hh (n + 1),
    ContinuousLinearMap.adjoint_inner_right (finHardyShift m), pow_succ', mul_apply_eq_comp]

private lemma norm_finHardyShift_apply {m : ℕ} (x : FinHardySpace m) :
    ‖finHardyShift m x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← Real.rpow_left_injOn h2.ne' (norm_nonneg (finHardyShift m x)) (norm_nonneg x)]
  dsimp only; rw [lp.norm_rpow_eq_tsum h2 (finHardyShift m x), lp.norm_rpow_eq_tsum h2 x]
  refine tsum_congr fun i ↦ by rw [vecUnilateralShift_apply, TauCeti.norm_hardyShift_apply]
private lemma norm_adjoint_finHardyShift_le_one (m : ℕ) : ‖(finHardyShift m).adjoint‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_finHardyShift_apply]
private lemma norm_adjoint_finHardyShift_apply_le {m : ℕ} (x : FinHardySpace m) :
    ‖(finHardyShift m).adjoint x‖ ≤ ‖x‖ := by
  calc ‖(finHardyShift m).adjoint x‖
      ≤ ‖(finHardyShift m).adjoint‖ * ‖x‖ := (finHardyShift m).adjoint.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_adjoint_finHardyShift_le_one m) (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖
private lemma norm_smul_hardyBasis_zero_add_hardyShift_sq (c : ℂ) (u : TauCeti.HardySpace) :
    ‖c • TauCeti.hardyBasis 0 + TauCeti.hardyShift u‖ ^ 2 = ‖c‖ ^ 2 + ‖u‖ ^ 2 := by
  have horth : ⟪c • TauCeti.hardyBasis 0, TauCeti.hardyShift u⟫_ℂ = 0 := by
    rw [inner_smul_left, ← HilbertBasis.repr_apply_apply, TauCeti.hardyShift_def,
      TauCeti.hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul,
      TauCeti.HardySpace.fourierCoeff_eq_zero _ (by norm_num), mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero,
    norm_smul, TauCeti.hardyBasis.orthonormal.1 0, mul_one, TauCeti.norm_hardyShift_apply]

private lemma exists_hilbert_step_lift
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ι : H₁ →L[ℂ] H₂) (hι : ∀ x : H₁, ‖ι x‖ = ‖x‖) (σ : H₂ →L[ℂ] H₁) (hσ : ∀ x : H₂, ‖σ x‖ ≤ ‖x‖)
    (T : H₁ →L[ℂ] TauCeti.HardySpace) (hT_norm : ∀ x : H₁, ‖T x‖ ≤ ‖x‖)
    (hT_comm : ∀ x : H₁, T (σ (ι x)) = TauCeti.hardyShift.adjoint (T x)) :
    ∃ T' : H₂ →L[ℂ] TauCeti.HardySpace,
      (∀ x : H₁, T' (ι x) = T x) ∧ (∀ x : H₂, ‖T' x‖ ≤ ‖x‖) ∧
      (∀ x : H₂, T' (ι (σ x)) = TauCeti.hardyShift.adjoint (T' x)) := by
  set A : H₂ →L[ℂ] TauCeti.HardySpace := T.comp σ
  have hA_norm (x : H₂) : ‖A x‖ ≤ ‖x‖ := (hT_norm (σ x)).trans (hσ x)
  let B : H₂ →L[ℂ] H₂ := ContinuousLinearMap.id ℂ H₂ - A.adjoint.comp A
  have hB_re (x : H₂) : RCLike.re ⟪B x, x⟫_ℂ = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
    simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hB_nonneg : 0 ≤ B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    · change 0 ≤ RCLike.re ⟪B x, x⟫_ℂ; rw [hB_re]
      exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA_norm x))
  set D := B.posSqrt
  have hD_sq (x : H₂) : ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_posSqrt_apply_sq hB_nonneg, hB_re]
  let c₀ : H₁ →L[ℂ] ℂ := (scalarHardyCoeffCLM 0).comp T
  have hT_decomp (x : H₁) :
      T x = c₀ x • TauCeti.hardyBasis 0 + TauCeti.hardyShift (A (ι x)) := by
    have h1 := HardyModelSpace.hardyShift_adjoint_hardyShift (T x)
    have h2 : TauCeti.hardyShift.adjoint (T x) = A (ι x) := (hT_comm x).symm
    have hc₀_def : c₀ x = TauCeti.hardyBasis.repr (T x) 0 := scalarHardyCoeffCLM_apply 0 (T x)
    rw [h2, ← hc₀_def] at h1; exact eq_add_of_sub_eq' h1.symm
  have hc₀_le (x : H₁) : ‖c₀ x‖ ≤ ‖(D.comp ι) x‖ := by
    have hsq : ‖c₀ x‖ ^ 2 + ‖A (ι x)‖ ^ 2 ≤ ‖ι x‖ ^ 2 := by
      rw [hι x, ← norm_smul_hardyBasis_zero_add_hardyShift_sq, ← hT_decomp]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hT_norm x)
    have hsq2 : ‖c₀ x‖ ^ 2 ≤ ‖(D.comp ι) x‖ ^ 2 := by
      change ‖c₀ x‖ ^ 2 ≤ ‖D (ι x)‖ ^ 2; rw [hD_sq (ι x)]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq2
  set M := D.comp ι; set W : Submodule ℂ H₂ := LinearMap.range M.toLinearMap
  have hW_eq (x : H₁) (y : W) (hy : M x = y.1) : c₀ (Classical.choose y.2) = c₀ x := by
    have hspec : M (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
    have hzero : M (Classical.choose y.2 - x) = 0 := by rw [map_sub, hspec, hy, sub_self]
    have hnorm0 : ‖c₀ (Classical.choose y.2 - x)‖ ≤ 0 := by
      simpa [hzero] using hc₀_le (Classical.choose y.2 - x)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rwa [← map_sub]))
  let gLin : W →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ c₀ (Classical.choose y.2)
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨x₁, hx₁⟩ := y₁.2; obtain ⟨x₂, hx₂⟩ := y₂.2
        change M x₁ = y₁.1 at hx₁; change M x₂ = y₂.1 at hx₂
        rw [hW_eq x₁ y₁ hx₁, hW_eq x₂ y₂ hx₂,
          hW_eq (x₁ + x₂) (y₁ + y₂) (by rw [map_add, hx₁, hx₂]; rfl), map_add]
      map_smul' := fun c y ↦ by
        obtain ⟨x, hx⟩ := y.2; change M x = y.1 at hx
        rw [hW_eq x y hx, hW_eq (c • x) (c • y) (by rw [map_smul, hx]; rfl),
          map_smul, RingHom.id_apply] }
  let gCLM : W →L[ℂ] ℂ := gLin.mkContinuous 1 fun y ↦ by
    rw [one_mul]; have hspec : M (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
    exact (hc₀_le (Classical.choose y.2)).trans (by rw [hspec]; rfl)
  obtain ⟨Λ, hΛ_eq, hΛ_norm⟩ := exists_extension_norm_eq W gCLM
  have hΛ_le_one : ‖Λ‖ ≤ 1 := hΛ_norm.symm ▸ gLin.mkContinuous_norm_le zero_le_one _
  let c₁ : H₂ →L[ℂ] ℂ := Λ.comp D
  have hc₁_ext (x : H₁) : c₁ (ι x) = c₀ x := by
    change Λ (M x) = c₀ x; have hmem : M x ∈ W := ⟨x, rfl⟩
    rw [hΛ_eq ⟨M x, hmem⟩]; exact hW_eq x ⟨M x, hmem⟩ rfl
  have hc₁_le (x : H₂) : ‖c₁ x‖ ≤ ‖D x‖ := by
    calc ‖Λ (D x)‖ ≤ ‖Λ‖ * ‖D x‖ := Λ.le_opNorm (D x)
      _ ≤ 1 * ‖D x‖ := mul_le_mul_of_nonneg_right hΛ_le_one (norm_nonneg _)
      _ = ‖D x‖ := one_mul _
  let T' : H₂ →L[ℂ] TauCeti.HardySpace :=
    c₁.smulRight (TauCeti.hardyBasis 0) + TauCeti.hardyShift.comp A
  refine ⟨T', fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change c₁ (ι x) • TauCeti.hardyBasis 0 + TauCeti.hardyShift (A (ι x)) = T x
    rw [hc₁_ext x, ← hT_decomp x]
  · have hsq : ‖T' x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      change ‖c₁ x • TauCeti.hardyBasis 0 + TauCeti.hardyShift (A x)‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [norm_smul_hardyBasis_zero_add_hardyShift_sq]
      have h1 : ‖c₁ x‖ ^ 2 ≤ ‖D x‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc₁_le x)
      linarith [hD_sq x]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hstep_eq : T' (ι (σ x)) = T (σ x) := by
      change c₁ (ι (σ x)) • TauCeti.hardyBasis 0 + TauCeti.hardyShift (A (ι (σ x))) = T (σ x)
      rw [hc₁_ext (σ x), ← hT_decomp (σ x)]
    rw [hstep_eq]
    change T (σ x) =
      TauCeti.hardyShift.adjoint (c₁ x • TauCeti.hardyBasis 0 + TauCeti.hardyShift (A x))
    rw [map_add, map_smul, HardyModelSpace.adjoint_hardyShift_hardyBasis_zero,
      smul_zero, zero_add, HardyModelSpace.adjoint_hardyShift_hardyShift]; rfl

private def backShiftPreimageSubmodule {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ) :
    Submodule ℂ (FinHardySpace m) :=
  (vecModelSpace Θ).comap (((finHardyShift m).adjoint ^ n).toLinearMap)
private lemma mem_backShiftPreimageSubmodule_iff {m : ℕ} (Θ : HInftyMatrix m m)
    (n : ℕ) {x : FinHardySpace m} :
    x ∈ backShiftPreimageSubmodule Θ n ↔
      ((finHardyShift m).adjoint ^ n) x ∈ vecModelSpace Θ := Iff.rfl
private lemma isClosed_backShiftPreimageSubmodule {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ) :
    IsClosed (backShiftPreimageSubmodule Θ n : Set (FinHardySpace m)) :=
  (instIsClosedVecModelSpace Θ).preimage ((finHardyShift m).adjoint ^ n).continuous
private instance instCompleteSpaceBackShiftPreimageSubmodule {m : ℕ}
    (Θ : HInftyMatrix m m) (n : ℕ) : CompleteSpace (backShiftPreimageSubmodule Θ n) :=
  (isClosed_backShiftPreimageSubmodule Θ n).completeSpace_coe
private lemma backShiftPreimageSubmodule_le_succ {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ) :
    backShiftPreimageSubmodule Θ n ≤ backShiftPreimageSubmodule Θ (n + 1) := by
  intro x hx; rw [mem_backShiftPreimageSubmodule_iff] at hx ⊢
  rw [pow_succ', mul_apply_eq_comp]; exact adjoint_finHardyShift_mem_vecModelSpace Θ hx
private lemma backShiftPreimageSubmodule_mono {m : ℕ} (Θ : HInftyMatrix m m) :
    Monotone (backShiftPreimageSubmodule Θ) :=
  monotone_nat_of_le_succ (backShiftPreimageSubmodule_le_succ Θ)
private lemma adjoint_finHardyShift_mem_backShiftPreimageSubmodule_of_succ {m : ℕ}
    (Θ : HInftyMatrix m m) (n : ℕ) {x : FinHardySpace m}
    (hx : x ∈ backShiftPreimageSubmodule Θ (n + 1)) :
    (finHardyShift m).adjoint x ∈ backShiftPreimageSubmodule Θ n := by
  rw [mem_backShiftPreimageSubmodule_iff] at hx ⊢; rwa [pow_succ, mul_apply_eq_comp] at hx
private lemma adjoint_finHardyShift_mem_backShiftPreimageSubmodule {m : ℕ}
    (Θ : HInftyMatrix m m) (n : ℕ) {x : FinHardySpace m}
    (hx : x ∈ backShiftPreimageSubmodule Θ n) :
    (finHardyShift m).adjoint x ∈ backShiftPreimageSubmodule Θ n :=
  adjoint_finHardyShift_mem_backShiftPreimageSubmodule_of_succ Θ n
    (backShiftPreimageSubmodule_le_succ Θ n hx)
private noncomputable def backShiftPreimageInclusionCLM {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ) :
    backShiftPreimageSubmodule Θ n →L[ℂ] backShiftPreimageSubmodule Θ (n + 1) :=
  (LinearIsometry.mk (Submodule.inclusion (backShiftPreimageSubmodule_le_succ Θ n))
    (fun _ ↦ rfl)).toContinuousLinearMap
private noncomputable def backShiftPreimageStepCLM {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ) :
    backShiftPreimageSubmodule Θ (n + 1) →L[ℂ] backShiftPreimageSubmodule Θ n :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨(finHardyShift m).adjoint x.1,
        adjoint_finHardyShift_mem_backShiftPreimageSubmodule_of_succ Θ n x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
    1 (fun x ↦ by rw [one_mul]; exact norm_adjoint_finHardyShift_apply_le x.1)
private lemma exists_backShiftPreimage_step_lift {m : ℕ} (Θ : HInftyMatrix m m) (n : ℕ)
    (T : backShiftPreimageSubmodule Θ n →L[ℂ] TauCeti.HardySpace)
    (hT_norm : ∀ x : backShiftPreimageSubmodule Θ n, ‖T x‖ ≤ ‖x‖)
    (hT_comm : ∀ x : backShiftPreimageSubmodule Θ n,
      T ((backShiftPreimageStepCLM Θ n) ((backShiftPreimageInclusionCLM Θ n) x)) =
        TauCeti.hardyShift.adjoint (T x)) :
    ∃ T' : backShiftPreimageSubmodule Θ (n + 1) →L[ℂ] TauCeti.HardySpace,
      (∀ x : backShiftPreimageSubmodule Θ n, T' (backShiftPreimageInclusionCLM Θ n x) = T x) ∧
      (∀ x : backShiftPreimageSubmodule Θ (n + 1), ‖T' x‖ ≤ ‖x‖) ∧
      (∀ x : backShiftPreimageSubmodule Θ (n + 1),
        T' ((backShiftPreimageStepCLM Θ (n + 1)) ((backShiftPreimageInclusionCLM Θ (n + 1)) x)) =
          TauCeti.hardyShift.adjoint (T' x)) :=
  exists_hilbert_step_lift (backShiftPreimageInclusionCLM Θ n) (fun _ ↦ rfl)
    (backShiftPreimageStepCLM Θ n) (fun x ↦ norm_adjoint_finHardyShift_apply_le x.1)
    T hT_norm hT_comm
private def backShiftUnionSubmodule {m : ℕ} (Θ : HInftyMatrix m m) :
    Submodule ℂ (FinHardySpace m) where
  carrier := {x : FinHardySpace m | ∃ n : ℕ, x ∈ backShiftPreimageSubmodule Θ n}
  add_mem' {x y} hx hy := by
    obtain ⟨n₁, hn₁⟩ := hx; obtain ⟨n₂, hn₂⟩ := hy
    exact ⟨max n₁ n₂, (backShiftPreimageSubmodule Θ (max n₁ n₂)).add_mem
      (backShiftPreimageSubmodule_mono Θ (le_max_left n₁ n₂) hn₁)
      (backShiftPreimageSubmodule_mono Θ (le_max_right n₁ n₂) hn₂)⟩
  zero_mem' := ⟨0, (backShiftPreimageSubmodule Θ 0).zero_mem⟩
  smul_mem' c {x} hx := by
    obtain ⟨n, hn⟩ := hx; exact ⟨n, (backShiftPreimageSubmodule Θ n).smul_mem c hn⟩
private lemma adjoint_hardyShift_pow_succ_hardyBasis (k : ℕ) :
    (TauCeti.hardyShift.adjoint ^ (k + 1)) (TauCeti.hardyBasis k) = 0 := by
  induction k with
  | zero => rw [zero_add, pow_one]; exact HardyModelSpace.adjoint_hardyShift_hardyBasis_zero
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, HardyModelSpace.adjoint_hardyShift_hardyBasis_succ, ih]
private lemma finPolynomialSubmodule_le_backShiftUnionSubmodule {m : ℕ} (Θ : HInftyMatrix m m) :
    finPolynomialSubmodule m ≤ backShiftUnionSubmodule Θ := by
  rw [finPolynomialSubmodule, Submodule.span_le]; rintro _ ⟨⟨i₀, k⟩, rfl⟩
  refine ⟨k + 1, ?_⟩; rw [mem_backShiftPreimageSubmodule_iff]
  suffices hzero : ((finHardyShift m).adjoint ^ (k + 1))
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀
        (TauCeti.hardyBasis k)) = 0 by rw [hzero]; exact (vecModelSpace Θ).zero_mem
  ext1; ext1 i
  rw [adjoint_finHardyShift_pow_apply, lp.singleContinuousLinearMap_apply,
    lp.coeFn_zero, Pi.zero_apply]
  by_cases hi : i = i₀
  · subst hi; rw [lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace),
      adjoint_hardyShift_pow_succ_hardyBasis]
  · rw [lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i₀ _ hi, map_zero]
private lemma dense_backShiftUnionSubmodule {m : ℕ} (Θ : HInftyMatrix m m) :
    Dense (backShiftUnionSubmodule Θ : Set (FinHardySpace m)) :=
  (dense_finPolynomialSubmodule m).mono (finPolynomialSubmodule_le_backShiftUnionSubmodule Θ)
private lemma exists_backShiftPreimage_lift_seq {m : ℕ} (Θ : HInftyMatrix m m)
    (T₀ : vecModelSpace Θ →L[ℂ] TauCeti.HardySpace) (hT₀_norm : ∀ x : vecModelSpace Θ, ‖T₀ x‖ ≤ ‖x‖)
    (hT₀_comm : ∀ x : vecModelSpace Θ,
      T₀ ⟨(finHardyShift m).adjoint x.1, adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
        TauCeti.hardyShift.adjoint (T₀ x)) :
    ∃ T_seq : ∀ n : ℕ, backShiftPreimageSubmodule Θ n →L[ℂ] TauCeti.HardySpace,
      T_seq 0 = T₀ ∧ (∀ (n : ℕ) (x : backShiftPreimageSubmodule Θ n), ‖T_seq n x‖ ≤ ‖x‖) ∧
      (∀ (n : ℕ) (x : backShiftPreimageSubmodule Θ n),
        T_seq n ((backShiftPreimageStepCLM Θ n) ((backShiftPreimageInclusionCLM Θ n) x)) =
          TauCeti.hardyShift.adjoint (T_seq n x)) ∧
      (∀ (n : ℕ) (x : backShiftPreimageSubmodule Θ n),
        T_seq (n + 1) (backShiftPreimageInclusionCLM Θ n x) = T_seq n x) := by
  let StepType (n : ℕ) :=
    {T : backShiftPreimageSubmodule Θ n →L[ℂ] TauCeti.HardySpace //
      (∀ x : backShiftPreimageSubmodule Θ n, ‖T x‖ ≤ ‖x‖) ∧
      (∀ x : backShiftPreimageSubmodule Θ n,
        T ((backShiftPreimageStepCLM Θ n) ((backShiftPreimageInclusionCLM Θ n) x)) =
          TauCeti.hardyShift.adjoint (T x))}
  let seq : ∀ n : ℕ, StepType n := Nat.rec ⟨T₀, hT₀_norm, hT₀_comm⟩ fun n ih ↦
    ⟨Classical.choose (exists_backShiftPreimage_step_lift Θ n ih.1 ih.2.1 ih.2.2),
      (Classical.choose_spec (exists_backShiftPreimage_step_lift Θ n ih.1 ih.2.1 ih.2.2)).2⟩
  refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, fun n x ↦ ?_⟩
  exact (Classical.choose_spec
    (exists_backShiftPreimage_step_lift Θ n (seq n).1 (seq n).2.1 (seq n).2.2)).1 x
private lemma exists_directed_submodule_lift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (K : ℕ → Submodule ℂ E) (hK_le : ∀ n, K n ≤ K (n + 1))
    (U : Submodule ℂ E) (hU_mem : ∀ x : E, x ∈ U ↔ ∃ n, x ∈ K n) (hU_dense : Dense (U : Set E))
    (S_E : E →L[ℂ] E) (hS_K : ∀ n x, x ∈ K n → S_E x ∈ K n) (S_F : F →L[ℂ] F)
    (T_seq : ∀ n : ℕ, K n →L[ℂ] F) (hT_norm : ∀ (n : ℕ) (x : K n), ‖T_seq n x‖ ≤ ‖x‖)
    (hT_comm : ∀ (n : ℕ) (x : K n), T_seq n ⟨S_E x.1, hS_K n x.1 x.2⟩ = S_F (T_seq n x))
    (hT_succ : ∀ (n : ℕ) (x : K n), T_seq (n + 1) ⟨x.1, hK_le n x.2⟩ = T_seq n x) :
    ∃ L : E →L[ℂ] F, (∀ x : K 0, L x.1 = T_seq 0 x) ∧ L.comp S_E = S_F.comp L := by
  have hK_mono : Monotone K := monotone_nat_of_le_succ hK_le
  have hT_add (n k : ℕ) (x : E) (hx : x ∈ K n) :
      T_seq (n + k) ⟨x, hK_mono (Nat.le_add_right n k) hx⟩ = T_seq n ⟨x, hx⟩ := by
    induction k with
    | zero => rfl
    | succ r ih => exact (hT_succ (n + r) ⟨x, hK_mono (Nat.le_add_right n r) hx⟩).trans ih
  have hT_le {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (x : E) (h₁ : x ∈ K n₁) (h₂ : x ∈ K n₂) :
      T_seq n₁ ⟨x, h₁⟩ = T_seq n₂ ⟨x, h₂⟩ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; exact (hT_add n₁ k x h₁).symm
  have hT_indep (n₁ n₂ : ℕ) (x : E) (h₁ : x ∈ K n₁) (h₂ : x ∈ K n₂) :
      T_seq n₁ ⟨x, h₁⟩ = T_seq n₂ ⟨x, h₂⟩ := by
    rcases le_total n₁ n₂ with hle | hle
    · exact hT_le hle x h₁ h₂
    · exact (hT_le hle x h₂ h₁).symm
  have hU_ex (x : U) : ∃ n : ℕ, x.1 ∈ K n := (hU_mem x.1).mp x.2
  let uLin : U →ₗ[ℂ] F :=
    { toFun := fun x ↦ T_seq (Classical.choose (hU_ex x)) ⟨x.1, Classical.choose_spec (hU_ex x)⟩
      map_add' := fun x y ↦ by
        obtain ⟨n₁, h₁⟩ := hU_ex x; obtain ⟨n₂, h₂⟩ := hU_ex y
        have hx : x.1 ∈ K (max n₁ n₂) := hK_mono (le_max_left n₁ n₂) h₁
        have hy : y.1 ∈ K (max n₁ n₂) := hK_mono (le_max_right n₁ n₂) h₂
        have hxy : (x + y).1 ∈ K (max n₁ n₂) := (K (max n₁ n₂)).add_mem hx hy
        rw [hT_indep _ (max n₁ n₂) x.1 _ hx, hT_indep _ (max n₁ n₂) y.1 _ hy,
          hT_indep _ (max n₁ n₂) (x + y).1 _ hxy]
        exact map_add (T_seq (max n₁ n₂)) ⟨x.1, hx⟩ ⟨y.1, hy⟩
      map_smul' := fun c x ↦ by
        obtain ⟨n, hn⟩ := hU_ex x; have hcx : (c • x).1 ∈ K n := (K n).smul_mem c hn
        rw [hT_indep _ n x.1 _ hn, hT_indep _ n (c • x).1 _ hcx, RingHom.id_apply]
        exact map_smul (T_seq n) c ⟨x.1, hn⟩ }
  let uCLM : U →L[ℂ] F := uLin.mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact hT_norm (Classical.choose (hU_ex x)) ⟨x.1, Classical.choose_spec (hU_ex x)⟩
  have hu_apply (x : U) (n : ℕ) (hx : x.1 ∈ K n) : uCLM x = T_seq n ⟨x.1, hx⟩ :=
    hT_indep (Classical.choose (hU_ex x)) n x.1 (Classical.choose_spec (hU_ex x)) hx
  let L : E →L[ℂ] F := uCLM.extend U.subtypeL
  have hU_denseRange : DenseRange U.subtypeL := by
    change Dense (Set.range Subtype.val); rw [Subtype.range_coe]; exact hU_dense
  have hL_on_U (x : U) : L x.1 = uCLM x :=
    uCLM.extend_eq hU_denseRange isometry_subtype_coe.isUniformInducing x
  refine ⟨L, fun x ↦ ?_, ?_⟩
  · have hxU : x.1 ∈ U := (hU_mem x.1).mpr ⟨0, x.2⟩
    rw [hL_on_U ⟨x.1, hxU⟩, hu_apply ⟨x.1, hxU⟩ 0 x.2]
  · have hEqOn : Set.EqOn (L.comp S_E) (S_F.comp L) (U : Set E) := fun x hxU ↦ by
      obtain ⟨n, hn⟩ := (hU_mem x).mp hxU; have hSx_n : S_E x ∈ K n := hS_K n x hn
      have hSx_U : S_E x ∈ U := (hU_mem (S_E x)).mpr ⟨n, hSx_n⟩
      change L (S_E x) = S_F (L x)
      rw [hL_on_U ⟨S_E x, hSx_U⟩, hu_apply ⟨S_E x, hSx_U⟩ n hSx_n,
        hL_on_U ⟨x, hxU⟩, hu_apply ⟨x, hxU⟩ n hn, hT_comm n ⟨x, hn⟩]
    have hEq := hEqOn.closure (L.comp S_E).continuous (S_F.comp L).continuous
    rw [hU_dense.closure_eq] at hEq; exact ContinuousLinearMap.ext fun x ↦ hEq (Set.mem_univ x)
private lemma exists_intertwining_lift_of_norm_le_one {m : ℕ} (Θ : HInftyMatrix m m)
    (T₀ : vecModelSpace Θ →L[ℂ] TauCeti.HardySpace) (hT₀_norm : ∀ x : vecModelSpace Θ, ‖T₀ x‖ ≤ ‖x‖)
    (hT₀_comm : ∀ x : vecModelSpace Θ,
      T₀ ⟨(finHardyShift m).adjoint x.1, adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
        TauCeti.hardyShift.adjoint (T₀ x)) :
    ∃ L : FinHardySpace m →L[ℂ] TauCeti.HardySpace,
      (∀ x : vecModelSpace Θ, L x.1 = T₀ x) ∧
      L.comp (finHardyShift m).adjoint = TauCeti.hardyShift.adjoint.comp L := by
  obtain ⟨T_seq, hT_zero, hT_norm, hT_comm, hT_succ⟩ :=
    exists_backShiftPreimage_lift_seq Θ T₀ hT₀_norm hT₀_comm
  obtain ⟨L, hL0, hL_comm⟩ := exists_directed_submodule_lift
    (backShiftPreimageSubmodule Θ) (backShiftPreimageSubmodule_le_succ Θ)
    (backShiftUnionSubmodule Θ) (fun _ ↦ Iff.rfl) (dense_backShiftUnionSubmodule Θ)
    (finHardyShift m).adjoint
    (fun n _ hx ↦ adjoint_finHardyShift_mem_backShiftPreimageSubmodule Θ n hx)
    TauCeti.hardyShift.adjoint T_seq hT_norm hT_comm hT_succ
  exact ⟨L, fun x ↦ by rw [hL0 x, hT_zero]; rfl, hL_comm⟩

/-- **Vector-to-Scalar Commutant Lifting Theorem on $K_\Theta$** (used in the proof of Lemma 2.4,
lines 416–425 of `arXiv:2203.01301v3`): every bounded operator $T_0 : K_\Theta \toL[\mathbb{C}] H^2$
intertwining $S_m^*|_{K_\Theta}$ and $S_1^*$ is the restriction to $K_\Theta$ of an analytic column
Toeplitz operator $T_{F^*} : (H^2)^m \toL[\mathbb{C}] (H^2)^1$ for some
$F \in (H^\infty)^{m \times 1}$. -/
theorem exists_matrixToeplitzStar_eq_on_vecModelSpace {m : ℕ} (Θ : HInftyMatrix m m)
    (T₀ : vecModelSpace Θ →L[ℂ] TauCeti.HardySpace)
    (hT₀_comm : ∀ x : vecModelSpace Θ,
      T₀ ⟨(finHardyShift m).adjoint x.1, adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
        TauCeti.hardyShift.adjoint (T₀ x)) :
    ∃ F : HInftyMatrix m 1, ∀ x : vecModelSpace Θ, matrixToeplitzStar F x.1 0 = T₀ x := by
  let C : ℝ := ‖T₀‖ + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [norm_nonneg T₀]
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  let T₁ : vecModelSpace Θ →L[ℂ] TauCeti.HardySpace := (C : ℂ)⁻¹ • T₀
  have hT₁_norm (x : vecModelSpace Θ) : ‖T₁ x‖ ≤ ‖x‖ := by
    change ‖(C : ℂ)⁻¹ • T₀ x‖ ≤ ‖x‖
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hC_pos.le, inv_mul_le_iff₀ hC_pos]
    calc ‖T₀ x‖ ≤ ‖T₀‖ * ‖x‖ := T₀.le_opNorm x
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg x)
  have hT₁_comm (x : vecModelSpace Θ) :
      T₁ ⟨(finHardyShift m).adjoint x.1, adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩ =
        TauCeti.hardyShift.adjoint (T₁ x) := by
    change (C : ℂ)⁻¹ • T₀ _ = TauCeti.hardyShift.adjoint ((C : ℂ)⁻¹ • T₀ x)
    rw [hT₀_comm x, map_smul]
  obtain ⟨L₁, hL₁_ext, hL₁_comm⟩ := exists_intertwining_lift_of_norm_le_one Θ T₁ hT₁_norm hT₁_comm
  let L : FinHardySpace m →L[ℂ] TauCeti.HardySpace := (C : ℂ) • L₁
  have hL_ext (x : vecModelSpace Θ) : L x.1 = T₀ x := by
    change (C : ℂ) • L₁ x.1 = T₀ x; rw [hL₁_ext x]
    change (C : ℂ) • ((C : ℂ)⁻¹ • T₀ x) = T₀ x; rw [smul_smul, mul_inv_cancel₀ hC_ne, one_smul]
  have hL_comm : L.comp (finHardyShift m).adjoint = TauCeti.hardyShift.adjoint.comp L := by
    ext1 y; change (C : ℂ) • (L₁.comp (finHardyShift m).adjoint) y =
      TauCeti.hardyShift.adjoint ((C : ℂ) • L₁ y)
    rw [hL₁_comm, map_smul]; rfl
  have hentry (i : Fin m) : ∃ a : TauCeti.hardyMultiplierAlgebra, ∀ u : TauCeti.HardySpace,
      L (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i u) =
        TauCeti.toeplitz (star a.1) u := by
    let Li : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
      L.comp (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i)
    have hLi_comm : Li.comp TauCeti.hardyShift.adjoint = TauCeti.hardyShift.adjoint.comp Li := by
      ext1 u
      have hsingle : (finHardyShift m).adjoint
          (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i u) =
          lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
            (TauCeti.hardyShift.adjoint u) := by
        ext1; ext1 j; rw [adjoint_finHardyShift_apply, lp.singleContinuousLinearMap_apply,
          lp.singleContinuousLinearMap_apply]
        by_cases hji : j = i
        · subst hji; rw [lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace),
            lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)]
        · rw [lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hji,
            lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hji, map_zero]
      have h1 := DFunLike.congr_fun hL_comm
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i u)
      simpa only [Li, ContinuousLinearMap.comp_apply, hsingle] using h1
    have hadj_comm : Commute Li.adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) := by
      rw [commute_iff_eq, ← TauCeti.hardyShift_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def]
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
        (congrArg ContinuousLinearMap.adjoint hLi_comm).symm
    obtain ⟨a, ha, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute Li.adjoint).mpr hadj_comm
    refine ⟨a, fun u ↦ ?_⟩
    have hLi_eq : Li = TauCeti.toeplitz (star a.1) := by
      rw [← TauCeti.adjoint_toeplitz a.1, ha, ContinuousLinearMap.adjoint_adjoint]
    exact DFunLike.congr_fun hLi_eq u
  choose a ha using hentry; let F : HInftyMatrix m 1 := Matrix.of fun i _ ↦ a i
  refine ⟨F, fun x ↦ ?_⟩; rw [← hL_ext x, matrixToeplitzStar_apply]
  have hsum_x : x.1 = ∑ i : Fin m,
      lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i (x.1 i) := by
    ext1; ext1 j; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [lp.singleContinuousLinearMap_apply,
        lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace)]
    · intro i _ hij; rw [lp.singleContinuousLinearMap_apply,
        lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _ hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  (conv_rhs => rw [hsum_x, map_sum]); exact Finset.sum_congr rfl fun i _ ↦ (ha i (x.1 i)).symm

/-! ### Section 3: Lemma 2.4 (`Don`, `sarasony`) -/

/-- If $\vec{w} \in K_\Theta^\perp$, then $T_{\vec{w}^*} \vec{h} = 0$ for all
$\vec{h} \in (H^\infty)^m \cap K_\Theta$ (Lemma 2.4, lines 408 and 436–446 of
`arXiv:2203.01301v3`). -/
theorem vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_orthogonal {m : ℕ}
    (Θ : HInftyMatrix m m) {w : FinHardySpace m} (hw : w ∈ (vecModelSpace Θ)ᗮ)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) (hhK : h ∈ vecModelSpace Θ) :
    vecSymbolToeplitzStar w h = 0 := by
  have hpow (n : ℕ) : (finHardyShift m ^ n) w ∈ (vecModelSpace Θ)ᗮ := by
    induction n with
    | zero => simpa using hw
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (isVecShiftCoinvariant_iff.mp (isVecShiftCoinvariant_vecModelSpace Θ)).2 _ ih
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [hardyBasis_repr_vecSymbolToeplitzStar w hh n, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (vecModelSpace Θ) _).mp (hpow n) h hhK)

/-- If $\vec{w} \in T_\Theta (H^2)^m$, then $T_{\vec{w}^*} \vec{h} = 0$ for all
$\vec{h} \in (H^\infty)^m \cap K_\Theta$ (Lemma 2.4, line 408 of `arXiv:2203.01301v3`). -/
theorem vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_range {m : ℕ}
    (Θ : HInftyMatrix m m) {w : FinHardySpace m}
    (hw : w ∈ LinearMap.range (matrixToeplitz Θ).toLinearMap)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) (hhK : h ∈ vecModelSpace Θ) :
    vecSymbolToeplitzStar w h = 0 := by
  refine vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_orthogonal Θ ?_ hh hhK
  rw [vecModelSpace_def]; exact Submodule.le_orthogonal_orthogonal _ hw

private lemma exists_dense_submodule_intertwining_lift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (D : Submodule ℂ E) (hD_dense : Dense (D : Set E))
    (S_E : E →L[ℂ] E) (hS_D : ∀ x : E, x ∈ D → S_E x ∈ D) (S_F : F →L[ℂ] F) (f : E → F)
    (hf_add : ∀ x y : E, x ∈ D → y ∈ D → f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℂ) (x : E), x ∈ D → f (c • x) = c • f x)
    (C : ℝ) (hf_bound : ∀ x : E, x ∈ D → ‖f x‖ ≤ C * ‖x‖)
    (hf_comm : ∀ x : E, x ∈ D → f (S_E x) = S_F (f x)) :
    ∃ T₀ : E →L[ℂ] F, (∀ x : E, x ∈ D → T₀ x = f x) ∧ (∀ x : E, T₀ (S_E x) = S_F (T₀ x)) := by
  let dLin : D →ₗ[ℂ] F :=
    { toFun := fun x ↦ f x.1
      map_add' := fun x y ↦ hf_add x.1 y.1 x.2 y.2
      map_smul' := fun c x ↦ by rw [RingHom.id_apply]; exact hf_smul c x.1 x.2 }
  let dCLM : D →L[ℂ] F := dLin.mkContinuous C fun x ↦ hf_bound x.1 x.2
  let T₀ : E →L[ℂ] F := dCLM.extend D.subtypeL
  have hD_range : DenseRange D.subtypeL := by
    change Dense (Set.range Subtype.val); rw [Subtype.range_coe]; exact hD_dense
  have hT₀_on_D (x : E) (hx : x ∈ D) : T₀ x = f x :=
    dCLM.extend_eq hD_range isometry_subtype_coe.isUniformInducing ⟨x, hx⟩
  refine ⟨T₀, hT₀_on_D, fun x ↦ ?_⟩
  have hEqOn : Set.EqOn (T₀.comp S_E) (S_F.comp T₀) (D : Set E) := fun y hy ↦ by
    change T₀ (S_E y) = S_F (T₀ y)
    rw [hT₀_on_D (S_E y) (hS_D y hy), hT₀_on_D y hy, hf_comm y hy]
  have hEq := hEqOn.closure (T₀.comp S_E).continuous (S_F.comp T₀).continuous
  rw [hD_dense.closure_eq] at hEq; exact hEq (Set.mem_univ x)

/-- **Lemma 2.4** (`Don`, `sarasony`, lines 403–446 of `arXiv:2203.01301v3`): for a rigid matrix
$\Theta \in (H^\infty)^{m \times m}$ and $\vec{g} \in (H^2)^m$, $T_{\vec{g}^*}$ is bounded on
$(H^\infty)^m \cap K_\Theta$ if and only if $\vec{g} \in (H^\infty)^m + T_\Theta (H^2)^m$. -/
theorem vecSymbolToeplitzStar_bounded_on_vecModelSpace_iff {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (g : FinHardySpace m) :
    (∃ C ≥ (0 : ℝ), ∀ h ∈ finHInftySubmodule m, h ∈ vecModelSpace Θ →
      ‖vecSymbolToeplitzStar g h‖ ≤ C * ‖h‖) ↔
      g ∈ finHInftySubmodule m ⊔ LinearMap.range (matrixToeplitz Θ).toLinearMap := by
  constructor
  · rintro ⟨C, _, hbound⟩
    let D : Submodule ℂ (vecModelSpace Θ) :=
      (finHInftySubmodule m ⊓ vecModelSpace Θ).comap (vecModelSpace Θ).subtype
    let S_K : vecModelSpace Θ →L[ℂ] vecModelSpace Θ := LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨(finHardyShift m).adjoint x.1,
          adjoint_finHardyShift_mem_vecModelSpace Θ x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      1 (fun x ↦ by rw [one_mul]; exact norm_adjoint_finHardyShift_apply_le x.1)
    obtain ⟨T₀, hT₀_on_D, hT₀_comm⟩ := exists_dense_submodule_intertwining_lift D
      (dense_hInfty_inter_vecModelSpace hΘ) S_K
      (fun x hx ↦ ⟨adjoint_finHardyShift_mem_finHInftySubmodule hx.1,
        adjoint_finHardyShift_mem_vecModelSpace Θ hx.2⟩)
      TauCeti.hardyShift.adjoint (fun x ↦ vecSymbolToeplitzStar g x.1)
      (fun x y hx hy ↦ vecSymbolToeplitzStar_add_right g hx.1 hy.1)
      (fun c x hx ↦ vecSymbolToeplitzStar_smul_right g c hx.1)
      C (fun x hx ↦ hbound x.1 hx.1 hx.2)
      (fun x hx ↦ vecSymbolToeplitzStar_adjoint_finHardyShift g hx.1)
    obtain ⟨F, hF⟩ := exists_matrixToeplitzStar_eq_on_vecModelSpace Θ T₀ hT₀_comm
    let f : FinHardySpace m := ∑ i : Fin m,
      lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
        (TauCeti.toeplitz (F i 0).1 (TauCeti.hardyBasis 0))
    have hf_apply (i : Fin m) : f i = TauCeti.toeplitz (F i 0).1 (TauCeti.hardyBasis 0) := by
      simp only [f, lp.coeFn_sum, Finset.sum_apply, lp.singleContinuousLinearMap_apply]
      rw [Finset.sum_eq_single i]
      · exact lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _
      · intro j _ hji
        exact lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 j _ hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hf_mem : f ∈ finHInftySubmodule m := fun i ↦ ⟨F i 0, hf_apply i⟩
    have horth_D : ∀ x : vecModelSpace Θ, x ∈ D → ⟪g - f, x.1⟫_ℂ = 0 := fun x hx ↦ by
      have hxH : x.1 ∈ finHInftySubmodule m := hx.1
      have h1 : vecSymbolToeplitzStar (g - f) x.1 = 0 := by
        rw [vecSymbolToeplitzStar_sub_left, ← hT₀_on_D x hx,
          vecSymbolToeplitzStar_eq_matrixToeplitzStar F f hf_apply hxH, hF x, sub_self]
      have h0 := hardyBasis_repr_vecSymbolToeplitzStar (g - f) hxH 0
      rw [h1, map_zero, lp.coeFn_zero, Pi.zero_apply, pow_zero, one_apply_eq_self] at h0
      exact h0.symm
    let φ : vecModelSpace Θ →L[ℂ] ℂ := (innerSL ℂ (g - f)).comp (vecModelSpace Θ).subtypeL
    have hEqOn : Set.EqOn φ 0 (D : Set (vecModelSpace Θ)) := fun x hx ↦ horth_D x hx
    have hEq := hEqOn.closure φ.continuous continuous_const
    rw [(dense_hInfty_inter_vecModelSpace hΘ).closure_eq] at hEq
    let p : FinHardySpace m := (g - f) - matrixToeplitz Θ (matrixToeplitzStar Θ (g - f))
    have hp_ker : matrixToeplitzStar Θ p = 0 := by
      dsimp only [p]; rw [map_sub]
      simpa only [ContinuousLinearMap.comp_apply, sub_eq_zero] using (DFunLike.congr_fun
        hΘ.matrixToeplitzStar_comp_matrixToeplitz_comp_matrixToeplitzStar (g - f)).symm
    have hp_mem : p ∈ vecModelSpace Θ := by
      rwa [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    have hp_orth : ⟪g - f, p⟫_ℂ = 0 := hEq (Set.mem_univ (⟨p, hp_mem⟩ : vecModelSpace Θ))
    have hp_self : ⟪p, p⟫_ℂ = 0 := by
      change ⟪(g - f) - matrixToeplitz Θ (matrixToeplitzStar Θ (g - f)), p⟫_ℂ = 0
      rw [inner_sub_left, hp_orth, ← ContinuousLinearMap.adjoint_inner_right,
        ← matrixToeplitzStar_def, hp_ker, inner_zero_right, sub_zero]
    have hp_zero : p = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hp_self
    have hgf : g = f + matrixToeplitz Θ (matrixToeplitzStar Θ (g - f)) := by
      rw [← sub_eq_zero.mp hp_zero]; abel
    rw [hgf]; exact Submodule.add_mem_sup hf_mem ⟨matrixToeplitzStar Θ (g - f), rfl⟩
  · intro hg
    obtain ⟨f, hf, w, hw, rfl⟩ := Submodule.mem_sup.mp hg; choose a ha using hf
    let F : HInftyMatrix m 1 := Matrix.of fun i _ ↦ a i
    refine ⟨‖matrixToeplitzStar F‖, norm_nonneg _, fun h hh hhK ↦ ?_⟩
    rw [vecSymbolToeplitzStar_add_left,
      vecSymbolToeplitzStar_eq_zero_on_vecModelSpace_of_mem_range Θ hw hh hhK, add_zero,
      vecSymbolToeplitzStar_eq_matrixToeplitzStar F f ha hh]
    exact (lp.norm_apply_le_norm (by norm_num) (matrixToeplitzStar F h) 0).trans
      ((matrixToeplitzStar F).le_opNorm h)

/-! ### Section 4: Equation `(2.6)` (`bess2-frame`) -/

/-- For column vectors $\vec{g}_1, \dots, \vec{g}_k \in (H^2)^m$ and $\vec{h} \in (H^\infty)^m$,
$T_{G^*} \vec{h} = (T_{\vec{g}_1^*} \vec{h}, \dots, T_{\vec{g}_k^*} \vec{h})^\top \in (H^2)^k$
(lines 458–470 of `arXiv:2203.01301v3`). -/
noncomputable def colMatrixToeplitzStar {m k : ℕ}
    (g : Fin k → FinHardySpace m) (h : FinHardySpace m) : FinHardySpace k :=
  ∑ s : Fin k, lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 s
    (vecSymbolToeplitzStar (g s) h)

@[simp]
theorem colMatrixToeplitzStar_apply {m k : ℕ}
    (g : Fin k → FinHardySpace m) (h : FinHardySpace m) (s : Fin k) :
    colMatrixToeplitzStar g h s = vecSymbolToeplitzStar (g s) h := by
  simp only [colMatrixToeplitzStar, lp.coeFn_sum, Finset.sum_apply,
    lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single s]
  · exact lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 s _
  · intro j _ hjs
    exact lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hjs.symm
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Parseval identity $\sum_{n \ge 0} |\langle S_\Theta^n \vec{g}, \vec{h} \rangle_{K_\Theta}|^2 =
\|T_{\vec{g}^*} \vec{h}\|_{H^2}^2$ for $\vec{g} \in K_\Theta$ and
$\vec{h} \in (H^\infty)^m \cap K_\Theta$ (lines 450–457 of `arXiv:2203.01301v3`). -/
theorem tsum_norm_inner_vecCompressedShift_pow_sq_eq {m : ℕ}
    (Θ : HInftyMatrix m m) (g : vecModelSpace Θ)
    {h : vecModelSpace Θ} (hh : h.1 ∈ finHInftySubmodule m) :
    Summable (fun n : ℕ ↦ ‖⟪(vecCompressedShift Θ ^ n) g, h⟫_ℂ‖ ^ 2) ∧
      (∑' n : ℕ, ‖⟪(vecCompressedShift Θ ^ n) g, h⟫_ℂ‖ ^ 2) =
        ‖vecSymbolToeplitzStar g.1 h.1‖ ^ 2 := by
  have hstep (x y : vecModelSpace Θ) :
      ⟪vecCompressedShift Θ x, y⟫_ℂ =
        ⟪x, ⟨(finHardyShift m).adjoint y.1, adjoint_finHardyShift_mem_vecModelSpace Θ y.2⟩⟫_ℂ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, coe_vecCompressedShift_apply]
    have horth := (Submodule.mem_orthogonal (vecModelSpace Θ) _).mp
      (Submodule.sub_starProjection_mem_orthogonal (finHardyShift m x.1)) y.1 y.2
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [← inner_conj_symm, ← horth, inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]
  have hinner (n : ℕ) (y : vecModelSpace Θ) :
      ⟪(vecCompressedShift Θ ^ n) g, y⟫_ℂ = ⟪(finHardyShift m ^ n) g.1, y.1⟫_ℂ := by
    induction n generalizing y with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, hstep, ih,
        ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp, ← pow_succ']
  simp_rw [hinner _ h]
  obtain ⟨hsum, htsum⟩ := norm_vecSymbolToeplitzStar_sq g.1 hh; exact ⟨hsum, htsum.symm⟩

/-- Equation `(2.6)` (`bess2-frame`, lines 472–475 of `arXiv:2203.01301v3`): for
$\vec{g}_1, \dots, \vec{g}_k \in K_\Theta$ and $\vec{h} \in (H^\infty)^m \cap K_\Theta$,
$\sum_{s=1}^k \sum_{n \ge 0} |\langle S_\Theta^n \vec{g}_s, \vec{h} \rangle_{K_\Theta}|^2 =
\|T_{G^*} \vec{h}\|_{(H^2)^k}^2$. -/
theorem sum_tsum_norm_inner_vecCompressedShift_pow_sq_eq {m k : ℕ}
    (Θ : HInftyMatrix m m) (g : Fin k → vecModelSpace Θ)
    {h : vecModelSpace Θ} (hh : h.1 ∈ finHInftySubmodule m) :
    (∑ s : Fin k, ∑' n : ℕ, ‖⟪(vecCompressedShift Θ ^ n) (g s), h⟫_ℂ‖ ^ 2) =
      ‖colMatrixToeplitzStar (fun s ↦ (g s).1) h.1‖ ^ 2 := by
  have hnorm : ‖colMatrixToeplitzStar (fun s ↦ (g s).1) h.1‖ ^ 2 =
      ∑ s : Fin k, ‖vecSymbolToeplitzStar (g s).1 h.1‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (colMatrixToeplitzStar (fun s ↦ (g s).1) h.1)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at h
    simpa only [Real.rpow_two, colMatrixToeplitzStar_apply] using h
  rw [hnorm]
  exact Finset.sum_congr rfl fun s _ ↦ (tsum_norm_inner_vecCompressedShift_pow_sq_eq Θ (g s) hh).2

/-! ### Section 5: Lemma 2.5 (`tujess`) -/

/-- **Lemma 2.5** (`tujess`, lines 483–509 of `arXiv:2203.01301v3`): for a rigid matrix
$\Theta \in (H^\infty)^{m \times m}$ and $F \in (H^\infty)^{m \times k}$, $T_{F^*}$ is bounded
below on $K_\Theta$ if and only if $\|T_{F^*} h\| + \|T_{\Theta^*} h\| \ge \varepsilon \|h\|$ for
all $h \in (H^2)^m$ and some $\varepsilon > 0$. -/
theorem toeplitz_lowerBound_on_vecModelSpace_iff {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) (F : HInftyMatrix m k) :
    (∃ δ > (0 : ℝ), ∀ h ∈ vecModelSpace Θ, δ * ‖h‖ ≤ ‖matrixToeplitzStar F h‖) ↔
      (∃ ε > (0 : ℝ), ∀ h : FinHardySpace m,
        ε * ‖h‖ ≤ ‖matrixToeplitzStar F h‖ + ‖matrixToeplitzStar Θ h‖) := by
  constructor
  · rintro ⟨δ, hδ, hbound⟩
    let K : ℝ := ‖matrixToeplitzStar F‖ + δ + 1
    have hK_pos : 0 < K := by dsimp [K]; linarith [norm_nonneg (matrixToeplitzStar F)]
    refine ⟨δ / K, div_pos hδ hK_pos, fun h ↦ ?_⟩
    set p := (vecModelSpace Θ).starProjection h
    have hp_mem : p ∈ vecModelSpace Θ := (vecModelSpace Θ).starProjection_apply_mem h
    have hp_eq : p = h - matrixToeplitz Θ (matrixToeplitzStar Θ h) :=
      hΘ.starProjection_vecModelSpace_apply h
    have h1 : ‖h‖ ≤ ‖p‖ + ‖matrixToeplitzStar Θ h‖ := by
      calc ‖h‖ = ‖p + matrixToeplitz Θ (matrixToeplitzStar Θ h)‖ := by rw [hp_eq, sub_add_cancel]
        _ ≤ ‖p‖ + ‖matrixToeplitz Θ (matrixToeplitzStar Θ h)‖ := norm_add_le _ _
        _ = ‖p‖ + ‖matrixToeplitzStar Θ h‖ := by
            rw [hΘ.norm_matrixToeplitz_matrixToeplitzStar_apply]
    have h2 : δ * ‖p‖ ≤ ‖matrixToeplitzStar F p‖ := hbound p hp_mem
    have h3 : ‖matrixToeplitzStar F p‖ ≤
        ‖matrixToeplitzStar F h‖ + ‖matrixToeplitzStar F‖ * ‖matrixToeplitzStar Θ h‖ := by
      calc ‖matrixToeplitzStar F p‖ = ‖matrixToeplitzStar F h -
              matrixToeplitzStar F (matrixToeplitz Θ (matrixToeplitzStar Θ h))‖ := by
            rw [hp_eq, map_sub]
        _ ≤ ‖matrixToeplitzStar F h‖ +
              ‖matrixToeplitzStar F (matrixToeplitz Θ (matrixToeplitzStar Θ h))‖ := norm_sub_le _ _
        _ ≤ ‖matrixToeplitzStar F h‖ +
              ‖matrixToeplitzStar F‖ * ‖matrixToeplitz Θ (matrixToeplitzStar Θ h)‖ :=
            add_le_add_right ((matrixToeplitzStar F).le_opNorm _) _
        _ = ‖matrixToeplitzStar F h‖ + ‖matrixToeplitzStar F‖ * ‖matrixToeplitzStar Θ h‖ := by
            rw [hΘ.norm_matrixToeplitz_matrixToeplitzStar_apply]
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
    have h4 : δ * ‖h‖ ≤ δ * ‖p‖ + δ * ‖matrixToeplitzStar Θ h‖ := by nlinarith
    have h5 : 0 ≤ (‖matrixToeplitzStar F‖ + δ) * ‖matrixToeplitzStar F h‖ :=
      mul_nonneg (by linarith [norm_nonneg (matrixToeplitzStar F)]) (norm_nonneg _)
    have h6 : 0 ≤ ‖matrixToeplitzStar Θ h‖ := norm_nonneg _
    dsimp [K]; linarith
  · rintro ⟨ε, hε, hbound⟩
    refine ⟨ε, hε, fun h hh ↦ ?_⟩
    have hzero : matrixToeplitzStar Θ h = 0 := by
      rwa [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at hh
    simpa only [hzero, norm_zero, add_zero] using hbound h

end Papers.arxiv_2203_01301
