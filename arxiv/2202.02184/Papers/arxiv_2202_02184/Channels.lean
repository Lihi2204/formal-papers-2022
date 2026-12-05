module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2202_02184.QuantumEntropy

/-!
# Quantum channels, Choi–Kraus representation, and data processing

This module defines finite-dimensional quantum channels (completely positive trace-preserving
linear maps), proves the Choi–Kraus representation theorem, and establishes quantum data processing
for trace distance, coherent information, and mutual information, together with the diamond norm
(`arXiv:2202.02184`, Sections 2, 4, and 5).

## Main definitions

* `tensorIdMap`: amplification `id_κ ⊗ Φ` of a linear map on matrices.
* `IsCompletelyPositive`, `IsTracePreserving`, `QuantumChannel`: CPTP linear maps.
* `diamondNorm`: diamond norm `‖Φ‖_◇ = sup_ρ ‖(id ⊗ Φ)(ρ)‖₁` on linear maps.

## Main results

* `QuantumChannel.exists_kraus`: Choi–Kraus representation of every CPTP map.
* `QuantumChannel.traceDistance_le`, `QuantumChannel.coherentInfo_dataProcessing`,
  `QuantumChannel.mutualInfo_dataProcessing`: quantum data processing inequalities.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

universe u v w

/-! ### Amplification, complete positivity, and Choi–Kraus representation -/

section BasicMaps

variable {ιA : Type u} {ιB : Type v} {ιC : Type w}

/-- Block extraction `(k₁, k₂)` from a bipartite matrix on `κ × ιA`. -/
def matrixBlock {κ : Type*} (X : Matrix (κ × ιA) (κ × ιA) ℂ) (k₁ k₂ : κ) : Matrix ιA ιA ℂ :=
  Matrix.of fun a₁ a₂ => X (k₁, a₁) (k₂, a₂)

@[simp]
theorem matrixBlock_apply {κ : Type*} (X : Matrix (κ × ιA) (κ × ιA) ℂ)
    (k₁ k₂ : κ) (a₁ a₂ : ιA) :
    matrixBlock X k₁ k₂ a₁ a₂ = X (k₁, a₁) (k₂, a₂) := by
  simp [matrixBlock]

/-- Amplification `id_κ ⊗ Φ` of a linear map `Φ : L(A) → L(B)` acting on `κ × ιA`. -/
def tensorIdMap (κ : Type*)
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    Matrix (κ × ιA) (κ × ιA) ℂ →ₗ[ℂ] Matrix (κ × ιB) (κ × ιB) ℂ where
  toFun X := Matrix.of fun p q => Φ (matrixBlock X p.1 q.1) p.2 q.2
  map_add' X Y := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    have hblk : matrixBlock (X + Y) k₁ k₂ = matrixBlock X k₁ k₂ + matrixBlock Y k₁ k₂ := by
      ext a₁ a₂; simp
    simp [hblk, map_add]
  map_smul' c X := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    have hblk : matrixBlock (c • X) k₁ k₂ = c • matrixBlock X k₁ k₂ := by
      ext a₁ a₂; simp
    simp [hblk, map_smul]

@[simp]
theorem tensorIdMap_apply {κ : Type*}
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (X : Matrix (κ × ιA) (κ × ιA) ℂ) (k₁ k₂ : κ) (b₁ b₂ : ιB) :
    tensorIdMap κ Φ X (k₁, b₁) (k₂, b₂) = Φ (matrixBlock X k₁ k₂) b₁ b₂ := by
  simp [tensorIdMap]

theorem tensorIdMap_kronecker {κ : Type*}
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (Y : Matrix κ κ ℂ) (Z : Matrix ιA ιA ℂ) :
    tensorIdMap κ Φ (Y ⊗ₖ Z) = Y ⊗ₖ Φ Z := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  have hblk : matrixBlock (Y ⊗ₖ Z) k₁ k₂ = Y k₁ k₂ • Z := by
    ext a₁ a₂; simp [kroneckerMap_apply]
  simp [hblk, map_smul, kroneckerMap_apply]

theorem tensorIdMap_comp {κ : Type*}
    (Ψ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιC ιC ℂ) (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    tensorIdMap κ (Ψ.comp Φ) = (tensorIdMap κ Ψ).comp (tensorIdMap κ Φ) := by
  ext X ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
  have hblk : matrixBlock (tensorIdMap κ Φ X) k₁ k₂ = Φ (matrixBlock X k₁ k₂) := by
    ext b₁ b₂; simp
  simp [hblk]

theorem tensorIdMap_id (κ : Type*) :
    tensorIdMap κ (LinearMap.id : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) = LinearMap.id := by
  ext X ⟨k₁, a₁⟩ ⟨k₂, a₂⟩; simp

/-- Choi matrix `J(Φ) = ∑_{i,j} |i⟩⟨j| ⊗ Φ(|i⟩⟨j|)` of a linear map `Φ`. -/
def choiMatrix [DecidableEq ιA] (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

@[simp]
theorem choiMatrix_apply [DecidableEq ιA] (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (a₁ a₂ : ιA) (b₁ b₂ : ιB) :
    choiMatrix Φ (a₁, b₁) (a₂, b₂) = Φ (Matrix.single a₁ a₂ 1) b₁ b₂ := by
  simp [choiMatrix]

/-- Complete positivity of a linear map `Φ : L(A) → L(B)`: for every finite ancilla `κ`,
`id_κ ⊗ Φ` preserves positive semidefiniteness. -/
@[expose]
def IsCompletelyPositive (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (X : Matrix (κ × ιA) (κ × ιA) ℂ),
    X.PosSemidef → (tensorIdMap κ Φ X).PosSemidef

/-- Linear map induced by a finite Kraus family `K : α → Matrix ιB ιA ℂ`. -/
def krausLinearMap [Fintype ιA] {α : Type*} (s : Finset α) (K : α → Matrix ιB ιA ℂ) :
    Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ where
  toFun X := ∑ a ∈ s, K a * X * (K a)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem krausLinearMap_apply [Fintype ιA] {α : Type*} (s : Finset α) (K : α → Matrix ιB ιA ℂ)
    (X : Matrix ιA ιA ℂ) :
    krausLinearMap s K X = ∑ a ∈ s, K a * X * (K a)ᴴ := by
  simp [krausLinearMap]

/-- Trace preservation of a linear map `Φ : L(A) → L(B)`. -/
@[expose]
def IsTracePreserving [Fintype ιA] [Fintype ιB]
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ X : Matrix ιA ιA ℂ, (Φ X).trace = X.trace

theorem IsCompletelyPositive.choiMatrix_posSemidef [Finite ιA] [DecidableEq ιA]
    {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hΦ : IsCompletelyPositive Φ) :
    (choiMatrix Φ).PosSemidef := by
  let _ : Fintype ιA := Fintype.ofFinite ιA
  let ψ : EuclideanSpace ℂ (ιA × ιA) := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
  have hchoi : choiMatrix Φ = tensorIdMap ιA Φ (pureState ψ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hblk : matrixBlock (pureState ψ) a₁ a₂ = Matrix.single a₁ a₂ (1 : ℂ) := by
      ext i j
      simp only [matrixBlock_apply, pureState_apply, ψ, Matrix.single_apply]
      by_cases h1 : a₁ = i <;> by_cases h2 : a₂ = j <;> simp [h1, h2]
    simp [hblk]
  rw [hchoi]
  exact hΦ ιA (pureState ψ) (posSemidef_pureState ψ)

theorem tensorIdMap_krausLinearMap [Fintype ιA] {κ α : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset α) (K : α → Matrix ιB ιA ℂ) (X : Matrix (κ × ιA) (κ × ιA) ℂ) :
    tensorIdMap κ (krausLinearMap s K) X =
      ∑ a ∈ s, ((1 : Matrix κ κ ℂ) ⊗ₖ K a) * X * ((1 : Matrix κ κ ℂ) ⊗ₖ K a)ᴴ := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  rw [tensorIdMap_apply, krausLinearMap_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k₂]
  · refine sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single k₁]
    · simp only [ite_true, one_mul, matrixBlock_apply]
    · intro k' _ hk'; simp [Ne.symm hk']
    · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    simp [Ne.symm hk']
  · simp

theorem isCompletelyPositive_krausLinearMap [Fintype ιA] {α : Type*} (s : Finset α)
    (K : α → Matrix ιB ιA ℂ) : IsCompletelyPositive (krausLinearMap s K) := by
  intro κ _ _ X hX
  rw [tensorIdMap_krausLinearMap]
  exact posSemidef_sum s fun a _ => hX.mul_mul_conjTranspose_same ((1 : Matrix κ κ ℂ) ⊗ₖ K a)

theorem isTracePreserving_krausLinearMap [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {α : Type*} (s : Finset α) (K : α → Matrix ιB ιA ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) : IsTracePreserving (krausLinearMap s K) := by
  intro X
  rw [krausLinearMap_apply, Matrix.trace_sum]
  calc
    ∑ a ∈ s, (K a * X * (K a)ᴴ).trace
        = ∑ a ∈ s, ((K a)ᴴ * K a * X).trace :=
          sum_congr rfl fun a _ => by rw [Matrix.trace_mul_comm (K a * X) (K a)ᴴ, Matrix.mul_assoc]
    _ = ((∑ a ∈ s, (K a)ᴴ * K a) * X).trace := by rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = X.trace := by rw [hK, Matrix.one_mul]

/-- **Choi–Kraus theorem**: every completely positive linear map admits a Kraus representation
indexed by `ιA × ιB`. -/
theorem IsCompletelyPositive.exists_kraus [Fintype ιA] [Fintype ιB]
    {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hΦ : IsCompletelyPositive Φ) :
    ∃ K : (ιA × ιB) → Matrix ιB ιA ℂ, Φ = krausLinearMap Finset.univ K := by
  classical
  have hC : (choiMatrix Φ).PosSemidef := hΦ.choiMatrix_posSemidef
  let U : Matrix (ιA × ιB) (ιA × ιB) ℂ := hC.isHermitian.eigenvectorUnitary
  let ev : ιA × ιB → ℝ := hC.isHermitian.eigenvalues
  let K (k : ιA × ιB) : Matrix ιB ιA ℂ :=
    Matrix.of fun b a => (Real.sqrt (ev k) : ℂ) * U (a, b) k
  refine ⟨K, ?_⟩
  ext X b₁ b₂
  have hX : X = ∑ a₁ : ιA, ∑ a₂ : ιA, X a₁ a₂ • Matrix.single a₁ a₂ (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [Matrix.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro k _ hk
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun l _ => by simp [hk]
    · simp
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => ?_
  congr 1
  rw [krausLinearMap_apply, Matrix.sum_apply]
  have hspec := congrFun (congrFun hC.isHermitian.spectral_theorem (a₁, b₁)) (a₂, b₂)
  rw [choiMatrix_apply, Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Matrix.single_apply, K, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single a₁]
    · simp only [and_self, ite_true, mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ) = (ev k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hC.eigenvalues_nonneg k)]
      change U (a₁, b₁) k * (ev k : ℂ) * (starRingEnd ℂ) (U (a₂, b₂) k) =
        (Real.sqrt (ev k) : ℂ) * U (a₁, b₁) k *
          ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U (a₂, b₂) k))
      calc
        U (a₁, b₁) k * (ev k : ℂ) * (starRingEnd ℂ) (U (a₂, b₂) k)
            = U (a₁, b₁) k * ((Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ)) *
                (starRingEnd ℂ) (U (a₂, b₂) k) := by rw [hsq]
        _ = (Real.sqrt (ev k) : ℂ) * U (a₁, b₁) k *
              ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U (a₂, b₂) k)) := by ring
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · intro j _ hj
    simp only [Ne.symm hj, and_false, ite_false, mul_zero, Finset.sum_const_zero, zero_mul]
  · simp

theorem IsTracePreserving.kraus_completeness [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {α : Type*} {s : Finset α} {K : α → Matrix ιB ιA ℂ}
    (hTP : IsTracePreserving (krausLinearMap s K)) :
    ∑ a ∈ s, (K a)ᴴ * K a = 1 := by
  ext i j
  have h1 := hTP (Matrix.single j i (1 : ℂ))
  rw [krausLinearMap_apply, Matrix.trace_sum] at h1
  have hL : ∑ a ∈ s, (K a * Matrix.single j i (1 : ℂ) * (K a)ᴴ).trace =
      (∑ a ∈ s, (K a)ᴴ * K a) i j := by
    calc
      ∑ a ∈ s, (K a * Matrix.single j i (1 : ℂ) * (K a)ᴴ).trace
          = ∑ a ∈ s, ((K a)ᴴ * K a * Matrix.single j i (1 : ℂ)).trace :=
            sum_congr rfl fun a _ => by
              rw [Matrix.trace_mul_comm (K a * _) (K a)ᴴ, Matrix.mul_assoc]
      _ = ((∑ a ∈ s, (K a)ᴴ * K a) * Matrix.single j i (1 : ℂ)).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = (∑ a ∈ s, (K a)ᴴ * K a) i j := by
            rw [Matrix.trace, Finset.sum_eq_single i]
            · rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · simp
            · intro k _ hk
              simp [Matrix.mul_apply, Ne.symm hk]
            · simp
  have hR : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix ιA ιA ℂ) i j := by
    rw [Matrix.trace, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · simp only [hij, ite_false]
      exact Finset.sum_eq_zero fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Ne.symm hkj]
  rw [← hL, h1, hR]

theorem IsCompletelyPositive.tensorIdMap_posSemidef_any [Finite ιA] [Finite ιB]
    {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hΦ : IsCompletelyPositive Φ)
    (κ : Type*) [Finite κ] {X : Matrix (κ × ιA) (κ × ιA) ℂ}
    (hX : X.PosSemidef) : (tensorIdMap κ Φ X).PosSemidef := by
  classical
  let _ : Fintype ιA := Fintype.ofFinite ιA
  let _ : Fintype ιB := Fintype.ofFinite ιB
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨K, rfl⟩ := hΦ.exists_kraus
  rw [tensorIdMap_krausLinearMap]
  exact posSemidef_sum _ fun a _ => hX.mul_mul_conjTranspose_same ((1 : Matrix κ κ ℂ) ⊗ₖ K a)

end BasicMaps

section CPTP

/-- A finite-dimensional quantum channel (completely positive trace-preserving linear map). -/
@[ext]
structure QuantumChannel (ιA : Type u) (ιB : Type v)
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] where
  /-- The underlying `ℂ`-linear map on matrices. -/
  toLinearMap : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ
  /-- Complete positivity. -/
  isCP : IsCompletelyPositive toLinearMap
  /-- Trace preservation. -/
  isTP : IsTracePreserving toLinearMap

instance {ιA : Type u} {ιB : Type v} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    CoeFun (QuantumChannel ιA ιB) (fun _ => Matrix ιA ιA ℂ → Matrix ιB ιB ℂ) where
  coe N X := N.toLinearMap X

namespace QuantumChannel

/-- Identity quantum channel. -/
def id (ιA : Type u) [Fintype ιA] [DecidableEq ιA] : QuantumChannel ιA ιA where
  toLinearMap := LinearMap.id
  isCP := fun κ _ _ X hX => by rwa [tensorIdMap_id]
  isTP := fun _ => rfl

variable {ιA : Type u} {ιB : Type v} {ιC : Type w}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]

theorem apply_def (N : QuantumChannel ιA ιB) (X : Matrix ιA ιA ℂ) :
    N X = N.toLinearMap X := rfl

theorem map_add (N : QuantumChannel ιA ιB) (X Y : Matrix ιA ιA ℂ) :
    N (X + Y) = N X + N Y := N.toLinearMap.map_add X Y

theorem map_smul (N : QuantumChannel ιA ιB) (c : ℂ) (X : Matrix ιA ιA ℂ) :
    N (c • X) = c • N X := N.toLinearMap.map_smul c X

theorem map_real_smul (N : QuantumChannel ιA ιB) (r : ℝ) (X : Matrix ιA ιA ℂ) :
    N (r • X) = r • N X := by
  change N ((r : ℂ) • X) = (r : ℂ) • N X
  exact N.map_smul (r : ℂ) X

theorem map_sum {α : Type*} (N : QuantumChannel ιA ιB) (s : Finset α)
    (f : α → Matrix ιA ιA ℂ) : N (∑ a ∈ s, f a) = ∑ a ∈ s, N (f a) :=
  _root_.map_sum N.toLinearMap f s

/-- Construct a quantum channel from any trace-preserving Kraus family. -/
def ofKraus {α : Type*} (s : Finset α) (K : α → Matrix ιB ιA ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) : QuantumChannel ιA ιB where
  toLinearMap := krausLinearMap s K
  isCP := isCompletelyPositive_krausLinearMap s K
  isTP := isTracePreserving_krausLinearMap s K hK

@[simp]
theorem ofKraus_apply {α : Type*} (s : Finset α) (K : α → Matrix ιB ιA ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) (X : Matrix ιA ιA ℂ) :
    ofKraus s K hK X = ∑ a ∈ s, K a * X * (K a)ᴴ := by
  simp [ofKraus]

/-- Choi–Kraus representation of a quantum channel. -/
theorem exists_kraus (N : QuantumChannel ιA ιB) :
    ∃ K : (ιA × ιB) → Matrix ιB ιA ℂ,
      (∑ k : ιA × ιB, (K k)ᴴ * K k = 1) ∧ ∀ X, N X = ∑ k, K k * X * (K k)ᴴ := by
  obtain ⟨K, hK⟩ := N.isCP.exists_kraus
  have hTP : IsTracePreserving (krausLinearMap Finset.univ K) := hK ▸ N.isTP
  refine ⟨K, hTP.kraus_completeness, fun X => ?_⟩
  change N.toLinearMap X = krausLinearMap Finset.univ K X
  rw [hK]

@[simp]
theorem id_apply (X : Matrix ιA ιA ℂ) : QuantumChannel.id ιA X = X := by
  simp [QuantumChannel.id]

/-- Composition of quantum channels. -/
def comp (N₂ : QuantumChannel ιB ιC) (N₁ : QuantumChannel ιA ιB) : QuantumChannel ιA ιC where
  toLinearMap := N₂.toLinearMap.comp N₁.toLinearMap
  isCP := fun κ _ _ X hX => by
    rw [tensorIdMap_comp, LinearMap.comp_apply]
    exact N₂.isCP.tensorIdMap_posSemidef_any κ (N₁.isCP κ X hX)
  isTP := fun X => by
    simp only [LinearMap.comp_apply]
    rw [N₂.isTP, N₁.isTP]

@[simp]
theorem comp_apply (N₂ : QuantumChannel ιB ιC) (N₁ : QuantumChannel ιA ιB) (X : Matrix ιA ιA ℂ) :
    (N₂.comp N₁) X = N₂ (N₁ X) := by
  simp [comp, apply_def]

/-- Convex mixture of quantum channels. -/
def mix {α : Type*} (s : Finset α) (p : α → ℝ) (hp0 : ∀ a ∈ s, 0 ≤ p a)
    (hp1 : ∑ a ∈ s, p a = 1) (N : α → QuantumChannel ιA ιB) : QuantumChannel ιA ιB where
  toLinearMap := ∑ a ∈ s, (p a : ℂ) • (N a).toLinearMap
  isCP := fun κ _ _ X hX => by
    have heq : tensorIdMap κ (∑ a ∈ s, (p a : ℂ) • (N a).toLinearMap) X =
        ∑ a ∈ s, (p a : ℝ) • tensorIdMap κ (N a).toLinearMap X := by
      ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
      simp [Matrix.sum_apply, Complex.real_smul]
    rw [heq]
    exact posSemidef_sum s fun a ha => ((N a).isCP κ X hX).smul (hp0 a ha)
  isTP := fun X => by
    simp only [LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    simp_rw [fun a => (N a).isTP X, ← Finset.sum_mul, ← Complex.ofReal_sum, hp1,
      Complex.ofReal_one, one_mul]

@[simp]
theorem mix_apply {α : Type*} (s : Finset α) (p : α → ℝ) (hp0 : ∀ a ∈ s, 0 ≤ p a)
    (hp1 : ∑ a ∈ s, p a = 1) (N : α → QuantumChannel ιA ιB) (X : Matrix ιA ιA ℂ) :
    mix s p hp0 hp1 N X = ∑ a ∈ s, p a • N a X := by
  change (∑ a ∈ s, (p a : ℂ) • (N a).toLinearMap) X = _
  simp [apply_def]

/-- Left amplification `id_κ ⊗ N` of a quantum channel `N`. -/
def tensorIdLeft (κ : Type*) [Fintype κ] [DecidableEq κ] (N : QuantumChannel ιA ιB) :
    QuantumChannel (κ × ιA) (κ × ιB) where
  toLinearMap := tensorIdMap κ N.toLinearMap
  isCP := by
    obtain ⟨K, _, hK⟩ := N.exists_kraus
    have heq : tensorIdMap κ N.toLinearMap =
        krausLinearMap Finset.univ (fun k => (1 : Matrix κ κ ℂ) ⊗ₖ K k) := by
      ext X p q
      have hN : N.toLinearMap = krausLinearMap Finset.univ K := by
        ext Y b₁ b₂; exact congrFun (congrFun (hK Y) b₁) b₂
      rw [hN, tensorIdMap_krausLinearMap]
      simp
    rw [heq]
    exact isCompletelyPositive_krausLinearMap _ _
  isTP := fun X => by
    rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simpa [diag_apply, Matrix.trace] using N.isTP (matrixBlock X k k)

@[simp]
theorem tensorIdLeft_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : QuantumChannel ιA ιB) (X : Matrix (κ × ιA) (κ × ιA) ℂ) (k₁ k₂ : κ) (b₁ b₂ : ιB) :
    N.tensorIdLeft κ X (k₁, b₁) (k₂, b₂) = N (matrixBlock X k₁ k₂) b₁ b₂ := by
  simp [tensorIdLeft]

theorem tensorIdLeft_kronecker {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : QuantumChannel ιA ιB) (Y : Matrix κ κ ℂ) (Z : Matrix ιA ιA ℂ) :
    N.tensorIdLeft κ (Y ⊗ₖ Z) = Y ⊗ₖ N Z :=
  tensorIdMap_kronecker N.toLinearMap Y Z

theorem partialTraceRight_tensorIdLeft {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : QuantumChannel ιA ιB) (X : Matrix (κ × ιA) (κ × ιA) ℂ) :
    Cslib.Quantum.partialTraceRight (N.tensorIdLeft κ X) = Cslib.Quantum.partialTraceRight X := by
  ext k₁ k₂
  rw [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceRight_apply]
  simpa [Matrix.trace] using N.isTP (matrixBlock X k₁ k₂)

theorem apply_posSemidef (N : QuantumChannel ιA ιB) {ρ : Matrix ιA ιA ℂ} (hρ : ρ.PosSemidef) :
    (N ρ).PosSemidef := by
  obtain ⟨K, _, hK⟩ := N.exists_kraus
  rw [hK]
  exact posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (K k)

theorem apply_isDensityMatrix (N : QuantumChannel ιA ιB) {ρ : Matrix ιA ιA ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (N ρ) :=
  ⟨N.apply_posSemidef hρ.posSemidef, (N.isTP ρ).trans hρ.trace_eq_one⟩

/-- Contractivity of trace norm under quantum channels. -/
theorem traceNorm_le (N : QuantumChannel ιA ιB) (Δ : Matrix ιA ιA ℂ) :
    (N Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨K, hK, hN⟩ := N.exists_kraus
  rw [hN]
  exact traceNorm_kraus_le Finset.univ K hK Δ

/-- Contractivity of trace distance under quantum channels. -/
theorem traceDistance_le (N : QuantumChannel ιA ιB) (ρ σ : Matrix ιA ιA ℂ) :
    traceDistance (N ρ) (N σ) ≤ traceDistance ρ σ := by
  obtain ⟨K, hK, hN⟩ := N.exists_kraus
  rw [hN, hN]
  exact traceDistance_kraus_le Finset.univ K hK ρ σ

/-- **Quantum data processing inequality for coherent information**:
`I(A ⟩ N(B)) ≤ I(A ⟩ B)` for every quantum channel `N` acting on `B`. -/
theorem coherentInfo_dataProcessing {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : QuantumChannel ιA ιB) {ρ : Matrix (κ × ιA) (κ × ιA) ℂ} (hρ : IsDensityMatrix ρ) :
    coherentInfo (N.tensorIdLeft κ ρ) ≤ coherentInfo ρ := by
  obtain ⟨K, hK, hN⟩ := N.exists_kraus
  let E := ιA × ιB
  let V : Matrix (ιB × E) ιA ℂ := Matrix.of fun p a => K p.2 p.1 a
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    calc
      ∑ k : E, ∑ b : ιB, Vᴴ i (b, k) * V (b, k) j
          = ∑ k : E, ((K k)ᴴ * K k) i j :=
            sum_congr rfl fun k _ => by simp [Matrix.mul_apply, conjTranspose_apply, V]
      _ = (∑ k : E, (K k)ᴴ * K k) i j := (Matrix.sum_apply _ _ _ _).symm
      _ = (1 : Matrix ιA ιA ℂ) i j := by rw [hK]
  let IV : Matrix (κ × (ιB × E)) (κ × ιA) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ V
  have hIV : IVᴴ * IV = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hV,
      one_kronecker_one]
  let τ : Matrix (κ × (ιB × E)) (κ × (ιB × E)) ℂ := IV * ρ * IVᴴ
  have hτ : IsDensityMatrix τ := hρ.conj_isometry hIV
  have hS_τ : vonNeumannEntropy τ = vonNeumannEntropy ρ :=
    vonNeumannEntropy_conj_isometry hIV hρ.posSemidef.isHermitian
  have hL_τ : Cslib.Quantum.partialTraceLeft τ = V * Cslib.Quantum.partialTraceLeft ρ * Vᴴ := by
    ext p₁ p₂
    rw [Cslib.Quantum.partialTraceLeft_apply]
    simp only [τ, IV, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hinner (k : κ) :
        ∑ k' : κ, ∑ a' : ιA, (∑ k'' : κ, ∑ a'' : ιA,
          (if k = k'' then (1 : ℂ) else 0) * V p₁ a'' * ρ (k'', a'') (k', a')) *
          star ((if k = k' then (1 : ℂ) else 0) * V p₂ a') =
        ∑ a' : ιA, (∑ a'' : ιA, V p₁ a'' * ρ (k, a'') (k, a')) * star (V p₂ a') := by
      rw [Finset.sum_eq_single k]
      · refine sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro k'' _ hk''; simp [Ne.symm hk'']
        · simp
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun a' _ => by simp [Ne.symm hk']
      · simp
    calc
      ∑ k : κ, ∑ k' : κ, ∑ a' : ιA, (∑ k'' : κ, ∑ a'' : ιA,
          (if k = k'' then (1 : ℂ) else 0) * V p₁ a'' * ρ (k'', a'') (k', a')) *
          star ((if k = k' then (1 : ℂ) else 0) * V p₂ a')
          = ∑ k : κ, ∑ a' : ιA, (∑ a'' : ιA, V p₁ a'' * ρ (k, a'') (k, a')) * star (V p₂ a') :=
            sum_congr rfl fun k _ => hinner k
      _ = ∑ a' : ιA, (∑ a'' : ιA, V p₁ a'' * Cslib.Quantum.partialTraceLeft ρ a'' a') *
            star (V p₂ a') := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun a' _ => ?_
            rw [← Finset.sum_mul, Finset.sum_comm]
            congr 1
            refine sum_congr rfl fun a'' _ => ?_
            rw [← Finset.mul_sum, Cslib.Quantum.partialTraceLeft_apply]
  have hSL_τ : vonNeumannEntropy (Cslib.Quantum.partialTraceLeft τ) =
      vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
    rw [hL_τ, vonNeumannEntropy_conj_isometry hV hρ.partialTraceLeft.posSemidef.isHermitian]
  have hcoh_τ : coherentInfo τ = coherentInfo ρ := by
    rw [coherentInfo_eq_sub, coherentInfo_eq_sub, hSL_τ, hS_τ]
  have htr_τ : Cslib.Quantum.partialTraceRight
      (Matrix.reindex (Equiv.prodAssoc κ ιB E).symm (Equiv.prodAssoc κ ιB E).symm τ) =
      N.tensorIdLeft κ ρ := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    rw [Cslib.Quantum.partialTraceRight_apply, tensorIdLeft_apply, hN, Matrix.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, τ, IV, Matrix.mul_apply,
      conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k₂]
    · refine sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single k₁]
      · simp [V, matrixBlock_apply]
      · intro k' _ hk'; simp [Ne.symm hk']
      · simp
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun a₂ _ => by simp [Ne.symm hk']
    · simp
  rw [← hcoh_τ, ← htr_τ]
  exact coherentInfo_partialTraceRight_le hτ.posSemidef

/-- **Quantum data processing inequality for quantum mutual information**:
`I(A : N(B)) ≤ I(A : B)` for every quantum channel `N` acting on `B`. -/
theorem mutualInfo_dataProcessing {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : QuantumChannel ιA ιB) {ρ : Matrix (κ × ιA) (κ × ιA) ℂ} (hρ : IsDensityMatrix ρ) :
    mutualInfo (N.tensorIdLeft κ ρ) ≤ mutualInfo ρ := by
  have h1 := N.coherentInfo_dataProcessing hρ
  have h2 := N.partialTraceRight_tensorIdLeft ρ
  rw [mutualInfo_eq, mutualInfo_eq, h2]
  rw [coherentInfo_eq_sub, coherentInfo_eq_sub] at h1
  linarith

/-- The diamond norm `‖Φ‖_◇ = sup_{ρ ∈ D(A ⊗ A)} ‖(id_A ⊗ Φ)(ρ)‖₁` of a linear map. -/
def diamondNorm (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix (ιA × ιA) (ιA × ιA) ℂ,
    IsDensityMatrix ρ ∧ r = (tensorIdMap ιA Φ ρ).traceNorm }

theorem diamondNorm_le_of_forall {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ ρ : Matrix (ιA × ιA) (ιA × ιA) ℂ, IsDensityMatrix ρ →
      (tensorIdMap ιA Φ ρ).traceNorm ≤ c) :
    diamondNorm Φ ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro r ⟨ρ, hρ, rfl⟩
  exact h ρ hρ

theorem half_diamondNorm_sub_le_of_mix {N₁ N₂ : QuantumChannel ιA ιB} {η : ℝ}
    (hη : 0 ≤ η)
    (h : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (ρ : Matrix (κ × ιA) (κ × ιA) ℂ),
      IsDensityMatrix ρ → traceDistance (N₁.tensorIdLeft κ ρ) (N₂.tensorIdLeft κ ρ) ≤ η) :
    (1 / 2 : ℝ) * diamondNorm (N₁.toLinearMap - N₂.toLinearMap) ≤ η := by
  have hle : diamondNorm (N₁.toLinearMap - N₂.toLinearMap) ≤ 2 * η := by
    refine diamondNorm_le_of_forall (by linarith) fun ρ hρ => ?_
    have hsub : tensorIdMap ιA (N₁.toLinearMap - N₂.toLinearMap) ρ =
        N₁.tensorIdLeft ιA ρ - N₂.tensorIdLeft ιA ρ := by
      ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩; simp [apply_def]
    rw [hsub]
    have htd := h ιA ρ hρ
    rw [traceDistance] at htd
    linarith
  linarith

end QuantumChannel

end CPTP

end Papers.arxiv_2202_02184
