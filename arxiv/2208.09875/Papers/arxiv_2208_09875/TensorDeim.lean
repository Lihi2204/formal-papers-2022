module

public import Papers.arxiv_2208_09875.VectorDeim

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farazmand, Arvind K. Saibaba,
   "Tensor-based flow reconstruction from optimally located sensor measurements",
   arXiv:2208.09875 (v2), https://arxiv.org/abs/2208.09875, DOI:
   https://doi.org/10.1017/jfm.2023.269. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Tensor-Based POD-DEIM Reconstruction, Test Error, and Cost Analysis

Formalization of Section 2.3 (Eqs. (2.5)–(2.6), Eq. (2.8), Section 2.3.1 Eq. (2.10), and
Section 2.3.2) of `arXiv:2208.09875v2`:
- Cartesian sensor selection `cartesianSensorEmbed`, compressed measurement tensor
  `tensorDeimCompressed`, and tensor-DEIM reconstruction `tensorDeimRecon` (Eq. (2.5)).
- Bridge to sequential mode products `Matrix.seqModeProd`, reduction to `vectorDeimRecon` at
  `d = 1`, and exact sensor interpolation (Eq. (2.6)).
- Kronecker projector operator-norm bounds (`spectralNorm_one_sub_modeKronOp_deimProj_le` and
  Szyld equality `spectralNorm_one_sub_modeKronOp_deimProj_eq`) and test-sample Frobenius error
  bound Eq. (2.8) (Kirsten 2022, Proposition 1) proved under standard Lean axioms.
- Storage compression ratio Eq. (2.10) (with uniform rank/grid closed form and the 3D `1024^3`,
  `r = 25` illustration) and SVD / index-selection flop inequalities (Section 2.3.2).
-/

public section

namespace Papers.arxiv_2208_09875

open Matrix
open scoped Kronecker

/-! ### 1. Tensor-DEIM Reconstruction and Interpolation (Eqs. 2.5 and 2.6) -/

section TensorDeimOps

/-- Cartesian product sensor embedding `i ↦ (fun n ↦ σ n (i n))` from a family of per-mode
injective sensor selections `σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)`. -/
def cartesianSensorEmbed {d : ℕ} {N r : Fin d → ℕ}
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    ((n : Fin d) → Fin (r n)) ↪ ((n : Fin d) → Fin (N n)) where
  toFun i n := σ n (i n)
  inj' _ _ hab := funext fun n ↦ (σ n).injective (congrFun hab n)

/-- Definitional unfolding of `cartesianSensorEmbed`. -/
theorem cartesianSensorEmbed_def {d : ℕ} {N r : Fin d → ℕ}
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    ⇑(cartesianSensorEmbed σ) = fun i n ↦ σ n (i n) := by rfl

/-- Coordinate evaluation of `cartesianSensorEmbed`. -/
@[simp] theorem cartesianSensorEmbed_apply {d : ℕ} {N r : Fin d → ℕ}
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) (i : (n : Fin d) → Fin (r n)) (n : Fin d) :
    cartesianSensorEmbed σ i n = σ n (i n) := by rfl

/-- Compressed sensor measurements `F(I₁, …, I_d)` sampled on the Cartesian sensor grid. -/
def tensorDeimCompressed {d : ℕ} {N r : Fin d → ℕ}
    (F : ((n : Fin d) → Fin (N n)) → ℝ) (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    ((n : Fin d) → Fin (r n)) → ℝ :=
  fun i ↦ F (cartesianSensorEmbed σ i)

/-- Definitional unfolding of `tensorDeimCompressed`. -/
theorem tensorDeimCompressed_def {d : ℕ} {N r : Fin d → ℕ}
    (F : ((n : Fin d) → Fin (N n)) → ℝ) (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    tensorDeimCompressed F σ = fun i ↦ F (cartesianSensorEmbed σ i) := by rfl

/-- Entrywise evaluation of `tensorDeimCompressed`. -/
@[simp] theorem tensorDeimCompressed_apply {d : ℕ} {N r : Fin d → ℕ}
    (F : ((n : Fin d) → Fin (N n)) → ℝ) (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n))
    (i : (n : Fin d) → Fin (r n)) :
    tensorDeimCompressed F σ i = F (cartesianSensorEmbed σ i) := by rfl

/-- Expressing `F(I₁, …, I_d)` as the multilinear contraction `F ×_{n=1}^d S_nᵀ`. -/
theorem tensorDeimCompressed_eq_multilinearContract {d : ℕ} {N r : Fin d → ℕ}
    (F : ((n : Fin d) → Fin (N n)) → ℝ) (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    tensorDeimCompressed F σ =
      Matrix.multilinearContract
        (fun n ↦ (Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ) F := by
  ext i
  rw [tensorDeimCompressed_apply, Matrix.multilinearContract_apply,
    Finset.sum_eq_single (cartesianSensorEmbed σ i)]
  · have hprod : (∏ k : Fin d,
        ((Matrix.colSelectMatrix (Fin (N k)) (σ k))ᵀ) (i k) (cartesianSensorEmbed σ i k)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [Matrix.transpose_apply, colSelectMatrix_eq_deimSelectionMatrix,
          Matrix.deimSelectionMatrix_apply, cartesianSensorEmbed_apply]
        simp
    rw [hprod, one_mul]
  · intro x _ hx
    have hne : ∃ n : Fin d, x n ≠ σ n (i n) := by
      by_contra hall
      push Not at hall
      exact hx (funext fun n ↦ hall n)
    rcases hne with ⟨n, hn⟩
    have hprod : (∏ k : Fin d,
        ((Matrix.colSelectMatrix (Fin (N k)) (σ k))ᵀ) (i k) (x k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
      rw [Matrix.transpose_apply, colSelectMatrix_eq_deimSelectionMatrix,
        Matrix.deimSelectionMatrix_apply]
      simp [hn]
    rw [hprod, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- **Tensor-DEIM reconstruction** (Section 2.3, Eq. 2.5):
`Y ×_{n=1}^d Φ_n (S_nᵀ Φ_n)⁻¹` reconstructing an order-`d` flow tensor from Cartesian sensor
measurements `Y`. -/
noncomputable def tensorDeimRecon {d : ℕ} {N r : Fin d → ℕ}
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n))
    (Y : ((n : Fin d) → Fin (r n)) → ℝ) : ((n : Fin d) → Fin (N n)) → ℝ :=
  Matrix.multilinearContract
    (fun n ↦ Φ n * ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) Y

/-- Definitional unfolding of `tensorDeimRecon`. -/
theorem tensorDeimRecon_def {d : ℕ} {N r : Fin d → ℕ}
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n))
    (Y : ((n : Fin d) → Fin (r n)) → ℝ) :
    tensorDeimRecon Φ σ Y =
      Matrix.multilinearContract
        (fun n ↦ Φ n * ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) Y := by
  rfl

/-- Second equality in Eq. (2.5):
`F(I₁, …, I_d) ×_{n=1}^d Φ_n (S_nᵀ Φ_n)⁻¹ = F ×_{n=1}^d Π_n` where
`Π_n = Φ_n (S_nᵀ Φ_n)⁻¹ S_nᵀ`. -/
theorem tensorDeim_compressed_eq_proj {d : ℕ} {N r : Fin d → ℕ}
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n))
    (F : ((n : Fin d) → Fin (N n)) → ℝ) :
    tensorDeimRecon Φ σ (tensorDeimCompressed F σ) =
      Matrix.multilinearContract
        (fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) F := by
  rw [tensorDeimRecon_def, tensorDeimCompressed_eq_multilinearContract,
    Matrix.multilinearContract_multilinearContract]
  simp only [Matrix.deimProj_def]

/-- Equivalence between `tensorDeimRecon` / `tensorDeim_compressed_eq_proj` and the sequential
mode-`n` product formulation `×_{n=1}^d` in Eq. (2.5). -/
theorem tensorDeim_seqModeProd_eq {d : ℕ} {N r : Fin d → ℕ}
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n))
    (F : ((n : Fin d) → Fin (N n)) → ℝ) :
    let M : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ :=
      fun n ↦ Φ n * ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    Matrix.castDimTensor (Matrix.seqModeProdDim_self r N)
        (Matrix.seqModeProd M (tensorDeimCompressed F σ) d le_rfl) =
      tensorDeimRecon Φ σ (tensorDeimCompressed F σ) ∧
    Matrix.castDimTensor (Matrix.seqModeProdDim_self N N)
        (Matrix.seqModeProd P F d le_rfl) =
      tensorDeimRecon Φ σ (tensorDeimCompressed F σ) := by
  refine ⟨Matrix.seqModeProd_eq_multilinearContract _ _, ?_⟩
  rw [Matrix.seqModeProd_eq_multilinearContract, ← tensorDeim_compressed_eq_proj]

/-- Reduction to vector-DEIM when `d = 1` (Section 2.3): on a 1D spatial grid (`N : Fin 1 → ℕ`),
`tensorDeimRecon` coincides entrywise with `vectorDeimRecon`. -/
theorem tensorDeim_d_one_eq_vectorDeim {N₀ r₀ : ℕ} (Φ₀ : Matrix (Fin N₀) (Fin r₀) ℝ)
    (σ₀ : Fin r₀ ↪ Fin N₀) (y : Fin r₀ → ℝ) (i : Fin N₀) :
    tensorDeimRecon (N := fun _ : Fin 1 ↦ N₀) (r := fun _ : Fin 1 ↦ r₀)
        (fun _ ↦ Φ₀) (fun _ ↦ σ₀) (fun j ↦ y (j 0)) (fun _ ↦ i) =
      vectorDeimRecon Φ₀ σ₀ y i := by
  let eθ : Fin r₀ ≃ ((k : Fin 1) → Fin r₀) :=
    ⟨fun k _ ↦ k, fun g ↦ g 0, fun _ ↦ rfl, fun g ↦ funext fun k ↦ by fin_cases k; rfl⟩
  rw [tensorDeimRecon_def, Matrix.multilinearContract_apply, vectorDeimRecon_def,
    Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv eθ _ _ fun j ↦ ?_).symm
  simp [eθ]

/-- Specialization of `tensorDeim_d_one_eq_vectorDeim` to sampled measurements `f : Fin N₀ → ℝ`. -/
theorem tensorDeim_d_one_compressed_eq_vectorDeim {N₀ r₀ : ℕ} (Φ₀ : Matrix (Fin N₀) (Fin r₀) ℝ)
    (σ₀ : Fin r₀ ↪ Fin N₀) (f : Fin N₀ → ℝ) (i : Fin N₀) :
    tensorDeimRecon (N := fun _ : Fin 1 ↦ N₀) (r := fun _ : Fin 1 ↦ r₀)
        (fun _ ↦ Φ₀) (fun _ ↦ σ₀)
        (tensorDeimCompressed (fun x ↦ f (x 0)) (fun _ ↦ σ₀)) (fun _ ↦ i) =
      vectorDeimRecon Φ₀ σ₀ (f ∘ σ₀) i :=
  tensorDeim_d_one_eq_vectorDeim Φ₀ σ₀ (f ∘ σ₀) i

/-- **Exact sensor interpolation of tensor-DEIM** (Section 2.3, Eq. 2.6): when each mode block
`S_nᵀ * Φ_n` is invertible, `F_TDEIM(I₁, …, I_d) = F(I₁, …, I_d)`. -/
theorem tensorDeim_interp_eq {d : ℕ} {N r : Fin d → ℕ}
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n))
    (F : ((n : Fin d) → Fin (N n)) → ℝ) :
    tensorDeimCompressed (tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) σ =
      tensorDeimCompressed F σ := by
  let S : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ :=
    fun n ↦ Matrix.colSelectMatrix (Fin (N n)) (σ n)
  let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
    fun n ↦ Matrix.deimProj (Φ n) (S n)
  calc tensorDeimCompressed (tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) σ
      = Matrix.multilinearContract (fun n ↦ (S n)ᵀ)
          (Matrix.multilinearContract P F) := by
          rw [tensorDeim_compressed_eq_proj, tensorDeimCompressed_eq_multilinearContract]
    _ = Matrix.multilinearContract (fun n ↦ (S n)ᵀ * P n) F :=
          Matrix.multilinearContract_multilinearContract _ _ _
    _ = Matrix.multilinearContract (fun n ↦ (S n)ᵀ) F := by
          congr 1
          funext n
          exact Matrix.transpose_mul_deimProj (hInv n)
    _ = tensorDeimCompressed F σ :=
          (tensorDeimCompressed_eq_multilinearContract F σ).symm

end TensorDeimOps

/-! ### 2. Kronecker Oblique Projectors and Test-Sample Error Bound (Eq. 2.8) -/

section TensorDeimTestError

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_deimProj_eq_inv {N r : ℕ} {Φ : Matrix (Fin N) (Fin r) ℝ}
    (hΦ : Φ.IsOrthonormalCols) {σ : Fin r ↪ Fin N} :
    ‖Matrix.deimProj Φ (Matrix.colSelectMatrix (Fin N) σ)‖ =
      ‖((Matrix.colSelectMatrix (Fin N) σ)ᵀ * Φ)⁻¹‖ := by
  rw [← qOpNorm_one_eq_l2_opNorm, ← qOpNorm_one_eq_l2_opNorm,
    colSelectMatrix_eq_deimSelectionMatrix]
  exact Matrix.qOpNorm_deimProj_eq_qOpNorm_inv ((isQOrthonormal_one_iff Φ).mpr hΦ) σ.injective

/-- Idempotence of the Kronecker product of modewise DEIM oblique projectors. -/
theorem modeKronOp_deimProj_mul_self {d : ℕ} {N r : Fin d → ℕ}
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    Matrix.modeKronOp P * Matrix.modeKronOp P = Matrix.modeKronOp P := by
  intro P
  rw [Matrix.modeKronOp_mul]
  exact congrArg Matrix.modeKronOp (funext fun n ↦ Matrix.deimProj_mul_self (hInv n))

/-- The Kronecker product `⨂_{n=1}^d Π_n` is nonzero whenever `1 ≤ r n` for every mode `n`. -/
theorem modeKronOp_deimProj_ne_zero {d : ℕ} {N r : Fin d → ℕ} (hr_pos : ∀ n : Fin d, 1 ≤ r n)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    Matrix.modeKronOp (fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) ≠
      0 := by
  refine modeKronOp_ne_zero _ fun n ↦ ?_
  have _ : Nonempty (Fin (r n)) := ⟨⟨0, hr_pos n⟩⟩
  exact Matrix.deimProj_ne_zero (hInv n)

private lemma exists_ker_deimProj_of_lt {N r : ℕ} (hr_lt : r < N)
    (Φ : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r ↪ Fin N) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧ Matrix.deimProj Φ (Matrix.colSelectMatrix (Fin N) σ) *ᵥ v = 0 := by
  let E := Matrix.colSelectMatrix (Fin N) σ
  have hlt : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (Fin N → ℝ) := by
    simpa [Module.finrank_fin_fun] using hr_lt
  have hninj : ¬ Function.Injective (Eᵀ).mulVecLin := fun hinj ↦
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : LinearMap.ker (Eᵀ).mulVecLin ≠ ⊥ := by
    intro hbot
    exact hninj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v, hv0, ?_⟩
  have hEv : Eᵀ *ᵥ v = 0 := hv_mem
  rw [Matrix.deimProj_def, ← Matrix.mulVec_mulVec, hEv, Matrix.mulVec_zero]

/-- When `1 ≤ d` and `r n < N n` for every mode `n`, the Kronecker oblique projector
`⨂_{n=1}^d Π_n` is not the identity matrix. -/
theorem modeKronOp_deimProj_ne_one {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ}
    (hr_lt : ∀ n : Fin d, r n < N n)
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)) :
    Matrix.modeKronOp (fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) ≠
      1 := by
  let k₀ : Fin d := ⟨0, hd⟩
  refine modeKronOp_ne_one_of_exists_ker
    ⟨k₀, exists_ker_deimProj_of_lt (hr_lt k₀) (Φ k₀) (σ k₀)⟩ fun k ↦ ?_
  have hk_pos : 0 < N k := lt_of_le_of_lt (Nat.zero_le _) (hr_lt k)
  refine ⟨fun _ ↦ 1, fun h0 ↦ ?_⟩
  have h := congrFun h0 ⟨0, hk_pos⟩
  simp at h

/-- Projector absorption identity `(I - ⨂ Π_n)(I - ⨂ Φ_n Φ_nᵀ) = I - ⨂ Π_n` (Appendix A). -/
theorem one_sub_modeKronOp_deimProj_mul_one_sub_orth {d : ℕ} {N r : Fin d → ℕ}
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    (1 - Matrix.modeKronOp P) * (1 - Matrix.modeKronOp (fun n ↦ Φ n * (Φ n)ᵀ)) =
      1 - Matrix.modeKronOp P := by
  intro P
  have hmul : Matrix.modeKronOp P * Matrix.modeKronOp (fun n ↦ Φ n * (Φ n)ᵀ) =
      Matrix.modeKronOp (fun n ↦ Φ n * (Φ n)ᵀ) := by
    rw [Matrix.modeKronOp_mul]
    congr 1
    funext n
    rw [← Matrix.mul_assoc, Matrix.deimProj_mul_left (hInv n)]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hmul]
  abel

/-- Kronecker spectral-norm upper bound `‖I - ⨂ Π_n‖_2 ≤ ∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2` whenever
`1 ≤ r n` and `Φ_n` has orthonormal columns for each `n`. -/
theorem spectralNorm_one_sub_modeKronOp_deimProj_le {d : ℕ} {N r : Fin d → ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (Φ n).IsOrthonormalCols) {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    Matrix.spectralNorm (1 - Matrix.modeKronOp P) ≤
      ∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ := by
  intro P
  have hidem := modeKronOp_deimProj_mul_self hInv
  have hne0 := modeKronOp_deimProj_ne_zero hr_pos hInv
  have hszyld : Matrix.qOpNorm (1 : Matrix ((n : Fin d) → Fin (N n)) _ ℝ)
        (1 - Matrix.modeKronOp P) ≤
      Matrix.qOpNorm (1 : Matrix ((n : Fin d) → Fin (N n)) _ ℝ) (Matrix.modeKronOp P) :=
    Matrix.qOpNorm_one_sub_le_of_isIdempotentElem
      (Matrix.PosDef.one (n := (n : Fin d) → Fin (N n)) (R := ℝ)) hidem hne0
  rw [qOpNorm_one_eq_l2_opNorm, qOpNorm_one_eq_l2_opNorm, l2_opNorm_modeKronOp] at hszyld
  rw [spectralNorm_eq_l2OpNorm]
  refine hszyld.trans_eq ?_
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [spectralNorm_eq_l2OpNorm]
  exact l2_opNorm_deimProj_eq_inv (hΦ n)

/-- **Szyld (2006, Theorem 2.1) equality for Kronecker DEIM projectors** (Appendix A):
when `1 ≤ d` and `1 ≤ r n < N n` for every mode `n`, `⨂ Π_n` is an idempotent distinct from `0` and
`I`, so `‖I - ⨂ Π_n‖_2 = ∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2`. -/
theorem spectralNorm_one_sub_modeKronOp_deimProj_eq {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (Φ n).IsOrthonormalCols) {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    Matrix.spectralNorm (1 - Matrix.modeKronOp P) =
      ∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ := by
  intro P
  have hidem := modeKronOp_deimProj_mul_self hInv
  have hne0 := modeKronOp_deimProj_ne_zero hr_pos hInv
  have hne1 := modeKronOp_deimProj_ne_one hd hr_lt Φ σ
  have hszyld : Matrix.qOpNorm (1 : Matrix ((n : Fin d) → Fin (N n)) _ ℝ)
        (1 - Matrix.modeKronOp P) =
      Matrix.qOpNorm (1 : Matrix ((n : Fin d) → Fin (N n)) _ ℝ) (Matrix.modeKronOp P) :=
    Matrix.qOpNorm_one_sub_eq_of_isIdempotentElem
      (Matrix.PosDef.one (n := (n : Fin d) → Fin (N n)) (R := ℝ)) hidem hne0 hne1
  rw [qOpNorm_one_eq_l2_opNorm, qOpNorm_one_eq_l2_opNorm, l2_opNorm_modeKronOp] at hszyld
  rw [spectralNorm_eq_l2OpNorm, hszyld]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [spectralNorm_eq_l2OpNorm]
  exact l2_opNorm_deimProj_eq_inv (hΦ n)

/-- Tensor Frobenius norm equals the Euclidean `ℓ₂` norm of the underlying array. -/
theorem frobeniusNorm_tensor_eq_norm_toLp {d : ℕ} {N : Fin d → ℕ}
    (F : ((n : Fin d) → Fin (N n)) → ℝ) :
    Matrix.frobeniusNorm F = ‖WithLp.toLp 2 F‖ := by
  rw [Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- **Tensor-DEIM test-sample Frobenius error bound** (Section 2.3, Eq. 2.8 /
Kirsten 2022, Proposition 1): for any spatial test tensor `F`, orthonormal mode bases `Φ n`, and
sensor selections `σ n` (`1 ≤ r n`, `IsUnit (S_nᵀ * Φ_n)`),
`‖F - F_TDEIM‖_F ≤ (∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2) * ‖F - F ×_{n=1}^d Φ_n Φ_nᵀ‖_F`. -/
theorem tensorDeim_test_frobenius_error_le {d : ℕ} {N r : Fin d → ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (Φ n).IsOrthonormalCols) {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n))
    (F : ((n : Fin d) → Fin (N n)) → ℝ) :
    Matrix.frobeniusNorm (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) ≤
      (∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
        Matrix.frobeniusNorm (F - Matrix.multilinearContract (fun n ↦ Φ n * (Φ n)ᵀ) F) := by
  let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
    fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
  let Φproj : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ := fun n ↦ Φ n * (Φ n)ᵀ
  have hres_lhs : F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ) =
      (1 - Matrix.modeKronOp P) *ᵥ ((1 - Matrix.modeKronOp Φproj) *ᵥ F) := by
    rw [tensorDeim_compressed_eq_proj, ← Matrix.modeKronOp_mulVec, Matrix.mulVec_mulVec,
      one_sub_modeKronOp_deimProj_mul_one_sub_orth hInv, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hres_rhs : F - Matrix.multilinearContract Φproj F =
      (1 - Matrix.modeKronOp Φproj) *ᵥ F := by
    rw [← Matrix.modeKronOp_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hres_lhs, hres_rhs, frobeniusNorm_tensor_eq_norm_toLp, frobeniusNorm_tensor_eq_norm_toLp]
  have hmul : ‖WithLp.toLp 2 ((1 - Matrix.modeKronOp P) *ᵥ ((1 - Matrix.modeKronOp Φproj) *ᵥ F))‖ ≤
      Matrix.spectralNorm (1 - Matrix.modeKronOp P) *
        ‖WithLp.toLp 2 ((1 - Matrix.modeKronOp Φproj) *ᵥ F)‖ := by
    rw [spectralNorm_eq_l2OpNorm]
    simpa [Matrix.toEuclideanLin] using
      Matrix.l2_opNorm_mulVec (1 - Matrix.modeKronOp P)
        (WithLp.toLp 2 ((1 - Matrix.modeKronOp Φproj) *ᵥ F))
  exact hmul.trans (mul_le_mul_of_nonneg_right
    (spectralNorm_one_sub_modeKronOp_deimProj_le hr_pos hΦ hInv) (norm_nonneg _))

end TensorDeimTestError

/-! ### 3. Storage Cost (Section 2.3.1, Eq. 2.10) and Computational Cost (Section 2.3.2) -/

section CostAnalysis

/-- Number of entries `∑_{n=1}^d r_n * N_n` needed to store the tensor-DEIM spatial bases. -/
def tensorDeimStorage {d : ℕ} (r N : Fin d → ℕ) : ℕ := ∑ n : Fin d, r n * N n

/-- Definitional unfolding of `tensorDeimStorage`. -/
theorem tensorDeimStorage_def {d : ℕ} (r N : Fin d → ℕ) :
    tensorDeimStorage r N = ∑ n : Fin d, r n * N n := by rfl

/-- Number of entries `(∏ r_n) * (∏ N_n) = r * N` needed to store the vector-DEIM basis. -/
def vectorDeimStorage {d : ℕ} (r N : Fin d → ℕ) : ℕ :=
  (∏ n : Fin d, r n) * (∏ n : Fin d, N n)

/-- Definitional unfolding of `vectorDeimStorage`. -/
theorem vectorDeimStorage_def {d : ℕ} (r N : Fin d → ℕ) :
    vectorDeimStorage r N = (∏ n : Fin d, r n) * (∏ n : Fin d, N n) := by rfl

/-- Ratio of tensor-DEIM basis storage to vector-DEIM basis storage (Eq. 2.10). -/
def storageRatio {d : ℕ} (r N : Fin d → ℕ) : ℚ :=
  (tensorDeimStorage r N : ℚ) / (vectorDeimStorage r N : ℚ)

/-- Definitional unfolding of `storageRatio`. -/
theorem storageRatio_def {d : ℕ} (r N : Fin d → ℕ) :
    storageRatio r N = (tensorDeimStorage r N : ℚ) / (vectorDeimStorage r N : ℚ) := by rfl

private lemma sum_le_prod_of_two_le :
    ∀ (d : ℕ) (a : Fin d → ℕ), (∀ n : Fin d, 2 ≤ a n) → ∑ n : Fin d, a n ≤ ∏ n : Fin d, a n
  | 0, _, _ => by simp
  | 1, a, _ => by simp
  | d + 2, a, ha => by
    have hprev : ∑ k : Fin (d + 1), a k.succ ≤ ∏ k : Fin (d + 1), a k.succ :=
      sum_le_prod_of_two_le (d + 1) (fun k ↦ a k.succ) fun k ↦ ha k.succ
    have hprod_ge : 2 ≤ ∏ k : Fin (d + 1), a k.succ := by
      rw [Fin.prod_univ_succ]
      have hpos : 1 ≤ ∏ k : Fin d, a k.succ.succ :=
        Nat.succ_le_of_lt (Finset.prod_pos fun k _ ↦ lt_of_lt_of_le (by omega) (ha k.succ.succ))
      exact Nat.le_trans (ha (Fin.succ 0)) (Nat.le_mul_of_pos_right _ hpos)
    have ha0 : 2 ≤ a 0 := ha 0
    have hmul : a 0 + ∏ k : Fin (d + 1), a k.succ ≤ a 0 * ∏ k : Fin (d + 1), a k.succ := by
      nlinarith
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    omega

/-- Tensor-DEIM requires no more storage than vector-DEIM whenever each mode satisfies
`2 ≤ r n * N n` (in particular whenever `1 ≤ r n < N n`). -/
theorem tensorDeimStorage_le_vectorDeimStorage {d : ℕ} {r N : Fin d → ℕ}
    (h2 : ∀ n : Fin d, 2 ≤ r n * N n) :
    tensorDeimStorage r N ≤ vectorDeimStorage r N := by
  rw [tensorDeimStorage_def, vectorDeimStorage_def, ← Finset.prod_mul_distrib]
  exact sum_le_prod_of_two_le d (fun n ↦ r n * N n) h2

/-- Under `2 ≤ r n * N n`, the storage ratio is at most `1`. -/
theorem storageRatio_le_one {d : ℕ} {r N : Fin d → ℕ} (h2 : ∀ n : Fin d, 2 ≤ r n * N n) :
    storageRatio r N ≤ 1 := by
  rw [storageRatio_def]
  have hpos_nat : 0 < vectorDeimStorage r N := by
    rw [vectorDeimStorage_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun n _ ↦ lt_of_lt_of_le (by omega) (h2 n)
  have hpos : (0 : ℚ) < vectorDeimStorage r N := by exact_mod_cast hpos_nat
  rw [div_le_one hpos]
  exact_mod_cast tensorDeimStorage_le_vectorDeimStorage h2

/-- **Uniform-mode storage ratio formula** (Section 2.3.1, Eq. 2.10):
for `1 ≤ d`, `0 < r₁`, `0 < N₁`,
`storageRatio (fun _ ↦ r₁) (fun _ ↦ N₁) = d / (r₁^(d-1) * N₁^(d-1))`. -/
theorem storageRatio_uniform_eq {d : ℕ} (hd : 1 ≤ d) {r₁ N₁ : ℕ} (hr : 0 < r₁) (hN : 0 < N₁) :
    storageRatio (fun _ : Fin d ↦ r₁) (fun _ : Fin d ↦ N₁) =
      (d : ℚ) / ((r₁ : ℚ) ^ (d - 1) * (N₁ : ℚ) ^ (d - 1)) := by
  rw [storageRatio_def, tensorDeimStorage_def, vectorDeimStorage_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.prod_const, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hrq : (r₁ : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hNq : (N₁ : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp [hrq, hNq]

/-- **3D storage compression illustration** (Section 2.3.1): for `d = 3`, `N₁ = 1024`, `r₁ = 25`,
the storage ratio equals `3 / (25^2 * 1024^2)`, giving between `4.5e-7%` and `4.6e-7%`. -/
theorem storageRatio_3d_illustration :
    let ratio := storageRatio (fun _ : Fin 3 ↦ 25) (fun _ : Fin 3 ↦ 1024)
    ratio = (3 : ℚ) / (25 ^ 2 * 1024 ^ 2) ∧
      (45 : ℚ) / 10 ^ 8 ≤ ratio * 100 ∧ ratio * 100 ≤ (46 : ℚ) / 10 ^ 8 := by
  have hr : storageRatio (fun _ : Fin 3 ↦ 25) (fun _ : Fin 3 ↦ 1024) =
      (3 : ℚ) / (25 ^ 2 * 1024 ^ 2) := by
    exact_mod_cast storageRatio_uniform_eq (d := 3) (r₁ := 25) (N₁ := 1024)
      (by decide) (by decide) (by decide)
  refine ⟨hr, ?_, ?_⟩ <;> [rw [hr]; rw [hr]] <;> norm_num

/-- Vector-DEIM truncated SVD asymptotic operation count `N * T^2` (Section 2.3.2). -/
def vectorDeimSvdCost {d : ℕ} (N : Fin d → ℕ) (T : ℕ) : ℕ := (∏ j : Fin d, N j) * T ^ 2

/-- Definitional unfolding of `vectorDeimSvdCost`. -/
theorem vectorDeimSvdCost_def {d : ℕ} (N : Fin d → ℕ) (T : ℕ) :
    vectorDeimSvdCost N T = (∏ j : Fin d, N j) * T ^ 2 := by rfl

/-- Tensor-DEIM HOSVD asymptotic operation count `T * N * ∑ N_n` (Section 2.3.2). -/
def tensorDeimSvdCost {d : ℕ} (N : Fin d → ℕ) (T : ℕ) : ℕ :=
  T * (∏ j : Fin d, N j) * (∑ n : Fin d, N n)

/-- Definitional unfolding of `tensorDeimSvdCost`. -/
theorem tensorDeimSvdCost_def {d : ℕ} (N : Fin d → ℕ) (T : ℕ) :
    tensorDeimSvdCost N T = T * (∏ j : Fin d, N j) * (∑ n : Fin d, N n) := by rfl

/-- Randomized HOSVD asymptotic operation count `T * N * ∑ r_n` (Section 2.3.2). -/
def randHosvdCost {d : ℕ} (r N : Fin d → ℕ) (T : ℕ) : ℕ :=
  T * (∏ j : Fin d, N j) * (∑ n : Fin d, r n)

/-- Definitional unfolding of `randHosvdCost`. -/
theorem randHosvdCost_def {d : ℕ} (r N : Fin d → ℕ) (T : ℕ) :
    randHosvdCost r N T = T * (∏ j : Fin d, N j) * (∑ n : Fin d, r n) := by rfl

/-- Vector-DEIM sensor index selection operation count `N * r^2` (Section 2.3.2). -/
def vectorDeimIndexCost {d : ℕ} (r N : Fin d → ℕ) : ℕ :=
  (∏ j : Fin d, N j) * (∏ j : Fin d, r j) ^ 2

/-- Definitional unfolding of `vectorDeimIndexCost`. -/
theorem vectorDeimIndexCost_def {d : ℕ} (r N : Fin d → ℕ) :
    vectorDeimIndexCost r N = (∏ j : Fin d, N j) * (∏ j : Fin d, r j) ^ 2 := by rfl

/-- Tensor-DEIM sensor index selection operation count `∑ N_n * r_n^2` (Section 2.3.2). -/
def tensorDeimIndexCost {d : ℕ} (r N : Fin d → ℕ) : ℕ := ∑ n : Fin d, N n * r n ^ 2

/-- Definitional unfolding of `tensorDeimIndexCost`. -/
theorem tensorDeimIndexCost_def {d : ℕ} (r N : Fin d → ℕ) :
    tensorDeimIndexCost r N = ∑ n : Fin d, N n * r n ^ 2 := by rfl

/-- Tensor-DEIM SVD computation is at least as costly as vector-DEIM SVD computation when
`1 ≤ d` and `T ≤ N n` for every mode `n` (Section 2.3.2). -/
theorem vectorDeimSvdCost_le_tensorDeimSvdCost {d : ℕ} (hd : 1 ≤ d) {N : Fin d → ℕ} {T : ℕ}
    (hT : ∀ n : Fin d, T ≤ N n) :
    vectorDeimSvdCost N T ≤ tensorDeimSvdCost N T := by
  have hle : T ≤ ∑ n : Fin d, N n :=
    (hT ⟨0, hd⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  calc vectorDeimSvdCost N T = T * (∏ j : Fin d, N j) * T := by
        rw [vectorDeimSvdCost_def, sq]; ring
    _ ≤ T * (∏ j : Fin d, N j) * (∑ n : Fin d, N n) :=
        Nat.mul_le_mul_left _ hle

/-- Tensor-DEIM sensor-index computation is cheaper than vector-DEIM sensor-index computation
whenever `2 ≤ N n * r n ^ 2` (for instance, whenever `1 ≤ r n < N n`) (Section 2.3.2). -/
theorem tensorDeimIndexCost_le_vectorDeimIndexCost {d : ℕ} {r N : Fin d → ℕ}
    (h2 : ∀ n : Fin d, 2 ≤ N n * r n ^ 2) :
    tensorDeimIndexCost r N ≤ vectorDeimIndexCost r N := by
  rw [tensorDeimIndexCost_def, vectorDeimIndexCost_def, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact sum_le_prod_of_two_le d (fun n ↦ N n * r n ^ 2) h2

/-- Randomized HOSVD is cheaper than deterministic tensor-DEIM HOSVD when `r n ≤ N n` for all
modes `n` (Section 2.3.2). -/
theorem randHosvdCost_le_tensorDeimSvdCost {d : ℕ} {r N : Fin d → ℕ} (hr : ∀ n : Fin d, r n ≤ N n)
    (T : ℕ) :
    randHosvdCost r N T ≤ tensorDeimSvdCost N T :=
  Nat.mul_le_mul_left _ (Finset.sum_le_sum fun n _ ↦ hr n)

/-- Randomized HOSVD is cheaper than vector-DEIM SVD when `∑ n, r n ≤ T` (Section 2.3.2). -/
theorem randHosvdCost_le_vectorDeimSvdCost {d : ℕ} {r N : Fin d → ℕ} {T : ℕ}
    (hsum : ∑ n : Fin d, r n ≤ T) :
    randHosvdCost r N T ≤ vectorDeimSvdCost N T := by
  calc randHosvdCost r N T = T * (∏ j : Fin d, N j) * (∑ n : Fin d, r n) := rfl
    _ ≤ T * (∏ j : Fin d, N j) * T := Nat.mul_le_mul_left _ hsum
    _ = vectorDeimSvdCost N T := by rw [vectorDeimSvdCost_def, sq]; ring

end CostAnalysis

end Papers.arxiv_2208_09875
