module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions for Generic Subrank and Tensor Space Decompositions

Core definitions for Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
(LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`).

## Main definitions

- `Papers.«lipics-ccc-2022-9».BilinearReducesTo`, `diagBilinear`, `bilinearSubrank`:
  bilinear-map reduction preorder and subrank (§1.1).
- `Papers.«lipics-ccc-2022-9».IsOffDiagSub`, `SupportCoord`, `tangentSupportSpace`, `ParamIdx`,
  `paramOpenPoly`, `subrankMapPoly`, `matPiAction`, `dPsi`, `dPsiId`:
  the parametrization `ψ_r : ∏ GL_{n_i} × X_r → K^{n_1,...,n_k}`, its tangent space `Y_r`,
  and its differential `dψ_r` (§2–§3).
- `Papers.«lipics-ccc-2022-9».sliceAt`, `sliceLift`, `matEquivCompl`, `matSliceLift`,
  `diagSupportSubspace`:
  tensor slices, slice-lifted subspaces `W[i]`, and the subspace `W_r` (§3–§4).
- `Papers.«lipics-ccc-2022-9».IsDecompParam`, `DecompTupleIdx`, `HasGenericTensorDecomp`:
  the parameter set `𝒞` and generic decomposition locus `𝒮` (§4).
- `Papers.«lipics-ccc-2022-9».coordDirectSum`:
  direct sum `T ⊕ S` of coordinate tensors (§5).
-/

public section

namespace Papers.lipics_ccc_2022_9

open PiTensorProduct

/-! ### Dimension shorthands -/

/-- The 3-tensor dimension tuple `![n₁, n₂, n₃]`. -/
abbrev threeDims (n₁ n₂ n₃ : ℕ) : Fin 3 → ℕ := ![n₁, n₂, n₃]

/-- Dependent 3-index tuple `(i, j, k)` for format `threeDims n₁ n₂ n₃`. -/
def threeIdx {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    ∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx) :=
  Fin.cons (α := fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx)) i
    (Fin.cons (α := fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx.succ)) j
      (Fin.cons (α := fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx.succ.succ)) k finZeroElim))

@[simp]
theorem threeIdx_zero {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    threeIdx i j k 0 = i := by rfl

@[simp]
theorem threeIdx_one {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    threeIdx i j k 1 = j := by rfl

@[simp]
theorem threeIdx_two {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    threeIdx i j k 2 = k := by rfl

/-- The order-`k` cubic dimension tuple `fun _ : Fin k ↦ n`. -/
abbrev cubeDims (k n : ℕ) : Fin k → ℕ := fun _ ↦ n

/-! ### Bilinear map reduction and subrank (§1.1) -/

section Bilinear

variable (K : Type*) [Field K]

/-- Reduction preorder on bilinear maps: `S ≤ T` iff `S(v₁, v₂) = L₃ (T (L₁ v₁) (L₂ v₂))`
for linear maps `L₁, L₂, L₃`. -/
def BilinearReducesTo {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    (S : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) : Prop :=
  ∃ (L₁ : V₁ →ₗ[K] W₁) (L₂ : V₂ →ₗ[K] W₂) (L₃ : W₃ →ₗ[K] V₃),
    ∀ v₁ v₂, S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂))

theorem bilinearReducesTo_iff {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    {S : V₁ →ₗ[K] V₂ →ₗ[K] V₃} {T : W₁ →ₗ[K] W₂ →ₗ[K] W₃} :
    BilinearReducesTo K S T ↔
      ∃ (L₁ : V₁ →ₗ[K] W₁) (L₂ : V₂ →ₗ[K] W₂) (L₃ : W₃ →ₗ[K] V₃),
        ∀ v₁ v₂, S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂)) := by
  rfl

/-- The bilinear map `I_r : K^r × K^r → K^r` computing `r` independent scalar multiplications. -/
def diagBilinear (r : ℕ) : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K) :=
  LinearMap.mk₂ K (fun u v i ↦ u i * v i)
    (fun u₁ u₂ v ↦ by ext i; simp [add_mul])
    (fun c u v ↦ by ext i; simp [mul_assoc])
    (fun u v₁ v₂ ↦ by ext i; simp [mul_add])
    (fun c u v ↦ by ext i; simp [mul_left_comm])

@[simp]
theorem diagBilinear_apply (r : ℕ) (u v : Fin r → K) (i : Fin r) :
    diagBilinear K r u v i = u i * v i := by rfl

/-- The subrank of a bilinear map `T`: largest `r` such that `I_r` reduces to `T`. -/
noncomputable def bilinearSubrank {W₁ W₂ W₃ : Type*}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup W₃] [Module K W₃] (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) : ℕ :=
  sSup {r : ℕ | BilinearReducesTo K (diagBilinear K r) T}

theorem bilinearSubrank_eq_sSup {W₁ W₂ W₃ : Type*}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup W₃] [Module K W₃] (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) :
    bilinearSubrank K T = sSup {r : ℕ | BilinearReducesTo K (diagBilinear K r) T} := by
  rfl

/-- The bilinear map `(K^{n₁}) × (K^{n₂}) → K^{n₃}` associated to a coordinate 3-tensor `T`. -/
def coordTensorToBilinear {n₁ n₂ n₃ : ℕ}
    (T : (∀ i : Fin 3, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    (Fin n₁ → K) →ₗ[K] (Fin n₂ → K) →ₗ[K] (Fin n₃ → K) :=
  LinearMap.mk₂ K
    (fun u v k ↦ ∑ i : Fin n₁, ∑ j : Fin n₂, u i * v j * T (threeIdx i j k))
    (fun u₁ u₂ v ↦ by
      ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u v₁ v₂ ↦ by
      ext k
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

@[simp]
theorem coordTensorToBilinear_apply {n₁ n₂ n₃ : ℕ}
    (T : (∀ i : Fin 3, Fin (threeDims n₁ n₂ n₃ i)) → K)
    (u : Fin n₁ → K) (v : Fin n₂ → K) (k : Fin n₃) :
    coordTensorToBilinear K T u v k =
      ∑ i : Fin n₁, ∑ j : Fin n₂, u i * v j * T (threeIdx i j k) := by
  rfl

end Bilinear

/-! ### Support coordinates, tangent space `Y_r`, and polynomial parametrization `ψ_r` -/

section Parametrization

variable {ι : Type*}

/-- Predicate for off-diagonal positions inside the top-left `[r]^ι` subtensor. -/
@[expose] def IsOffDiagSub (n : ι → ℕ) (r : ℕ) (x : ∀ i, Fin (n i)) : Prop :=
  (∀ i, (x i).val < r) ∧ ¬ (∀ i j, (x i).val = (x j).val)

instance instDecidablePredIsOffDiagSub [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    DecidablePred (IsOffDiagSub n r) := by
  intro x
  unfold IsOffDiagSub
  infer_instance

/-- Coordinates outside the off-diagonal `[r]^ι` subtensor (free coordinates of `Y_r`). -/
abbrev SupportCoord (n : ι → ℕ) (r : ℕ) : Type _ :=
  {x : ∀ i, Fin (n i) // ¬ IsOffDiagSub n r x}

/-- A diagonal entry `(a, ..., a)` lies in `SupportCoord n r`. -/
def diagSupportCoord (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (a : Fin r) :
    SupportCoord n r :=
  ⟨fun i ↦ Fin.castLE (hr i) a, fun h ↦ h.2 fun _ _ ↦ rfl⟩

@[simp]
theorem diagSupportCoord_val (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (a : Fin r) (i : ι) :
    (diagSupportCoord n r hr a).1 i = Fin.castLE (hr i) a := by rfl

/-- Cardinality identity for `SupportCoord n r` avoiding natural-number subtraction underflow:
`|SupportCoord n r| + r^|ι| = (∏ i, n i) + r`. -/
theorem card_supportCoord_add [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    Fintype.card (SupportCoord n r) + r ^ Fintype.card ι = (∏ i, n i) + r := by
  classical
  have hpart : Fintype.card {x : ∀ i, Fin (n i) // IsOffDiagSub n r x} +
      Fintype.card (SupportCoord n r) = Fintype.card (∀ i, Fin (n i)) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (IsOffDiagSub n r))
  have hfull : Fintype.card (∀ i, Fin (n i)) = ∏ i, n i := by
    simp [Fintype.card_pi, Fintype.card_fin]
  let e : {x : ∀ i, Fin (n i) // IsOffDiagSub n r x} ≃
      {y : ι → Fin r // ¬ ∀ i j, y i = y j} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨fun i ↦ ⟨(x i).val, hx.1 i⟩, fun h ↦
        hx.2 fun i j ↦ congrArg Fin.val (h i j)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨fun i ↦ Fin.castLE (hr i) (y i),
        ⟨fun i ↦ (y i).isLt, fun h ↦ hy fun i j ↦ Fin.ext (h i j)⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext i; rfl
      right_inv := fun ⟨y, _⟩ ↦ by ext i; rfl }
  have hoff : Fintype.card {x : ∀ i, Fin (n i) // IsOffDiagSub n r x} + r =
      r ^ Fintype.card ι := by
    rw [Fintype.card_congr e]
    have hdiag : Fintype.card {y : ι → Fin r // ∀ i j, y i = y j} = r := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      let dEquiv : Fin r ≃ {y : ι → Fin r // ∀ i j, y i = y j} :=
        { toFun := fun a ↦ ⟨fun _ ↦ a, fun _ _ ↦ rfl⟩
          invFun := fun y ↦ y.1 i₀
          left_inv := fun _ ↦ rfl
          right_inv := fun y ↦ Subtype.ext (funext fun i ↦ y.2 i₀ i) }
      simpa [Fintype.card_fin] using (Fintype.card_congr dEquiv).symm
    have hsum : Fintype.card {y : ι → Fin r // ∀ i j, y i = y j} +
        Fintype.card {y : ι → Fin r // ¬ ∀ i j, y i = y j} = Fintype.card (ι → Fin r) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl fun y : ι → Fin r ↦ ∀ i j, y i = y j)
    rw [hdiag, Fintype.card_fun, Fintype.card_fin] at hsum
    omega
  omega

/-- Index type for the affine domain of the polynomial parametrization `ψ_r`:
`k` matrices of sizes `n_i × n_i` together with the free coordinates `SupportCoord n r` of `Y_r`. -/
abbrev ParamIdx (n : ι → ℕ) (r : ℕ) : Type _ :=
  ((i : ι) × (Fin (n i) × Fin (n i))) ⊕ SupportCoord n r

/-- Cardinality identity for `ParamIdx n r`. -/
theorem card_paramIdx_add [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    Fintype.card (ParamIdx n r) + r ^ Fintype.card ι =
      (∑ i, n i ^ 2) + (∏ i, n i) + r := by
  have h1 : Fintype.card (ParamIdx n r) =
      (∑ i, n i ^ 2) + Fintype.card (SupportCoord n r) := by
    simp [Fintype.card_sum, Fintype.card_sigma, sq]
  have h2 := card_supportCoord_add n r hr
  omega

section RawParam

variable (K : Type*)

/-- Extract the `i`-th matrix from a parameter vector `v : ParamIdx n r → K`. -/
def paramMat {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) (i : ι) :
    Matrix (Fin (n i)) (Fin (n i)) K :=
  Matrix.of fun a b ↦ v (Sum.inl ⟨i, (a, b)⟩)

@[simp]
theorem paramMat_apply {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) (i : ι) (a b : Fin (n i)) :
    paramMat K v i a b = v (Sum.inl ⟨i, (a, b)⟩) := by rfl

/-- Pack a tuple of matrices and a tensor into a parameter vector `ParamIdx n r → K`. -/
def mkParam {n : ι → ℕ} (r : ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) : ParamIdx n r → K
  | Sum.inl ⟨i, (a, b)⟩ => A i a b
  | Sum.inr y => T y.1

@[simp]
theorem mkParam_inl {n : ι → ℕ} (r : ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) (i : ι) (a b : Fin (n i)) :
    mkParam K r A T (Sum.inl ⟨i, (a, b)⟩) = A i a b := by rfl

@[simp]
theorem mkParam_inr {n : ι → ℕ} (r : ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) (y : SupportCoord n r) :
    mkParam K r A T (Sum.inr y) = T y.1 := by rfl

@[simp]
theorem paramMat_mkParam {n : ι → ℕ} (r : ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) (i : ι) :
    paramMat K (mkParam K r A T) i = A i := by
  ext a b; rfl

end RawParam

variable (K : Type*) [Field K]

/-- The tangent space `Y_r ⊆ K^{n_1,...,n_k}` of `X_r`: tensors vanishing on off-diagonal entries
of the top-left `[r]^ι` subtensor (§3, line 467). -/
def tangentSupportSpace (n : ι → ℕ) (r : ℕ) : Submodule K ((∀ i, Fin (n i)) → K) where
  carrier := {T | ∀ x, IsOffDiagSub n r x → T x = 0}
  add_mem' {T₁ T₂} h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c {T} hT x hx := by simp [hT x hx]

@[simp]
theorem mem_tangentSupportSpace_iff {n : ι → ℕ} {r : ℕ} {T : (∀ i, Fin (n i)) → K} :
    T ∈ tangentSupportSpace K n r ↔ ∀ x, IsOffDiagSub n r x → T x = 0 := by rfl

/-- Inclusion of `SupportCoord n r → K` into `((∀ i, Fin (n i)) → K)` extending by `0` on
off-diagonal `[r]^ι` entries. -/
def supportCoordEmbed [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    (SupportCoord n r → K) →ₗ[K] ((∀ i, Fin (n i)) → K) where
  toFun f x := if h : IsOffDiagSub n r x then 0 else f ⟨x, h⟩
  map_add' f g := by ext x; by_cases h : IsOffDiagSub n r x <;> simp [h]
  map_smul' c f := by ext x; by_cases h : IsOffDiagSub n r x <;> simp [h]

@[simp]
theorem supportCoordEmbed_apply [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (f : SupportCoord n r → K) (x : ∀ i, Fin (n i)) :
    supportCoordEmbed K n r f x = if h : IsOffDiagSub n r x then 0 else f ⟨x, h⟩ := by rfl

theorem supportCoordEmbed_mem_tangentSupportSpace [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (f : SupportCoord n r → K) :
    supportCoordEmbed K n r f ∈ tangentSupportSpace K n r := by
  intro x hx; simp [hx]

/-- Extract the tensor `T ∈ Y_r` from a parameter vector `v : ParamIdx n r → K`. -/
def paramTensor [Fintype ι] {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) :
    (∀ i, Fin (n i)) → K :=
  supportCoordEmbed K n r (fun y ↦ v (Sum.inr y))

@[simp]
theorem paramTensor_apply [Fintype ι] {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K)
    (x : ∀ i, Fin (n i)) :
    paramTensor K v x = if h : IsOffDiagSub n r x then 0 else v (Sum.inr ⟨x, h⟩) := by
  rfl

theorem paramTensor_mem_tangentSupportSpace [Fintype ι] {n : ι → ℕ} {r : ℕ}
    (v : ParamIdx n r → K) :
    paramTensor K v ∈ tangentSupportSpace K n r :=
  supportCoordEmbed_mem_tangentSupportSpace K n r _

/-- Extract `⟨paramTensor K v, ...⟩ : tangentSupportSpace K n r`. -/
def paramTangent [Fintype ι] {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) :
    tangentSupportSpace K n r :=
  ⟨paramTensor K v, paramTensor_mem_tangentSupportSpace K v⟩

@[simp]
theorem paramTangent_val [Fintype ι] {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) :
    (paramTangent K v).1 = paramTensor K v := by rfl

@[simp]
theorem paramTensor_mkParam [Fintype ι] {n : ι → ℕ} (r : ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    {T : (∀ i, Fin (n i)) → K} (hT : T ∈ tangentSupportSpace K n r) :
    paramTensor K (mkParam K r A T) = T := by
  ext x
  simp only [paramTensor, supportCoordEmbed_apply, mkParam_inr]
  split_ifs with hx
  · exact (hT x hx).symm
  · rfl

/-- The nonvanishing polynomial defining the basic open `∏ GL_{n_i} × X_r ⊆ A^{ParamIdx n r}`. -/
noncomputable def paramOpenPoly [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : MvPolynomial (ParamIdx n r) K :=
  (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦
      (MvPolynomial.X (Sum.inl ⟨i, (a, b)⟩) : MvPolynomial (ParamIdx n r) K)).det) *
    (∏ a : Fin r, MvPolynomial.X (Sum.inr (diagSupportCoord n r hr a)))

theorem paramOpenPoly_eq [Fintype ι] (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    paramOpenPoly K n r hr =
      (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦
          (MvPolynomial.X (Sum.inl ⟨i, (a, b)⟩) : MvPolynomial (ParamIdx n r) K)).det) *
        (∏ a : Fin r, MvPolynomial.X (Sum.inr (diagSupportCoord n r hr a))) := by
  rfl

/-- Evaluating `paramOpenPoly` at `v` equals `(∏ i, det (paramMat v i)) * (∏ a, T_{a,...,a})`. -/
theorem aeval_paramOpenPoly [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (v : ParamIdx n r → K) :
    MvPolynomial.aeval v (paramOpenPoly K n r hr) =
      (∏ i : ι, (paramMat K v i).det) *
        (∏ a : Fin r, v (Sum.inr (diagSupportCoord n r hr a))) := by
  simp only [paramOpenPoly, map_mul, map_prod, MvPolynomial.aeval_X]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext a b
  simp [paramMat]

/-- `paramOpenPoly` is nonzero (it evaluates to `1` at `(I, ..., I, I_r)`). -/
theorem paramOpenPoly_ne_zero [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : paramOpenPoly K n r hr ≠ 0 := by
  classical
  intro h0
  let T₀ : (∀ i, Fin (n i)) → K := fun x ↦
    if ∃ a : Fin r, x = fun i ↦ Fin.castLE (hr i) a then 1 else 0
  let v₀ : ParamIdx n r → K := mkParam K r (fun _ ↦ 1) T₀
  have hv₀ := congrArg (MvPolynomial.aeval v₀) h0
  rw [map_zero, aeval_paramOpenPoly] at hv₀
  have h1 : (∏ i : ι, (paramMat K v₀ i).det) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [v₀]
  have h2 : (∏ a : Fin r, v₀ (Sum.inr (diagSupportCoord n r hr a))) = 1 := by
    refine Finset.prod_eq_one fun a _ ↦ ?_
    have hex : ∃ a₁ : Fin r, (diagSupportCoord n r hr a).1 = fun i ↦ Fin.castLE (hr i) a₁ :=
      ⟨a, rfl⟩
    simp [v₀, T₀, hex]
  rw [h1, h2, mul_one] at hv₀
  exact one_ne_zero hv₀

/-- Membership in the basic open `D(paramOpenPoly)` characterizes `GL × X_r`. -/
theorem aeval_paramOpenPoly_ne_zero_iff [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (v : ParamIdx n r → K) :
    MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0 ↔
      (∀ i, (paramMat K v i).det ≠ 0) ∧ paramTensor K v ∈ subrankSupportSpace K n r hr := by
  rw [aeval_paramOpenPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
    mem_subrankSupportSpace_iff]
  constructor
  · rintro ⟨hdet, hdiag⟩
    refine ⟨fun i ↦ hdet i (Finset.mem_univ i), ?_, ?_⟩
    · intro x hx
      have hoff : IsOffDiagSub n r (fun i ↦ Fin.castLE (hr i) (x i)) :=
        ⟨fun i ↦ (x i).isLt, fun h ↦ hx fun i j ↦ Fin.ext (h i j)⟩
      exact paramTensor_mem_tangentSupportSpace K v _ hoff
    · intro a
      have hnot : ¬ IsOffDiagSub n r (fun i ↦ Fin.castLE (hr i) a) :=
        (diagSupportCoord n r hr a).2
      simpa [paramTensor, supportCoordEmbed_apply, hnot, diagSupportCoord] using
        hdiag a (Finset.mem_univ a)
  · rintro ⟨hdet, _, hdiag⟩
    refine ⟨fun i _ ↦ hdet i, fun a _ ↦ ?_⟩
    have hnot : ¬ IsOffDiagSub n r (fun i ↦ Fin.castLE (hr i) a) :=
      (diagSupportCoord n r hr a).2
    have ha := hdiag a
    simpa [paramTensor, supportCoordEmbed_apply, hnot, diagSupportCoord] using ha

/-- The multilinear action `(M_1 ⊗ ... ⊗ M_k) · T` of arbitrary matrices `M_i` on a coordinate
tensor `T`. -/
def matPiAction [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) :
    ((∀ i, Fin (n i)) → K) →ₗ[K] ((∀ i, Fin (n i)) → K) where
  toFun T x := ∑ y : ∀ i, Fin (n i), (∏ i, M i (x i) (y i)) * T y
  map_add' T₁ T₂ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; ring

@[simp]
theorem matPiAction_apply [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) (x : ∀ i, Fin (n i)) :
    matPiAction K M T x = ∑ y : ∀ i, Fin (n i), (∏ i, M i (x i) (y i)) * T y := by rfl

theorem matPiAction_gl [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (A : ∀ i, GL (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) :
    matPiAction K (fun i ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K)) T = glPiAction K A T := by
  ext x; simp [glPiAction_apply]

theorem matPiAction_one [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (T : (∀ i, Fin (n i)) → K) :
    matPiAction K (fun _ ↦ (1 : Matrix (Fin (n _)) (Fin (n _)) K)) T = T := by
  have h := matPiAction_gl K (1 : ∀ i, GL (Fin (n i)) K) T
  simpa [glPiAction_one] using h

theorem matPiAction_mul [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (A B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    matPiAction K A (matPiAction K B T) = matPiAction K (fun i ↦ A i * B i) T := by
  ext x
  simp only [matPiAction_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  calc ∑ y : ∀ i, Fin (n i), (∏ i, A i (x i) (y i)) * ((∏ i, B i (y i) (z i)) * T z)
      = (∑ y : ∀ i, Fin (n i), ∏ i, A i (x i) (y i) * B i (y i) (z i)) * T z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
    _ = (∏ i, ∑ b : Fin (n i), A i (x i) b * B i b (z i)) * T z := by
        congr 1
        exact (Fintype.prod_sum (fun i b ↦ A i (x i) b * B i b (z i))).symm
    _ = (∏ i, (A i * B i) (x i) (z i)) * T z := by
        simp [Matrix.mul_apply]

/-- The polynomial map `ψ_r : A^{ParamIdx n r} → K^{n_1,...,n_k}` whose restriction to
`D(paramOpenPoly)` is `(g, T) ↦ (g_1 ⊗ ... ⊗ g_k) · T`. -/
noncomputable def subrankMapPoly [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ℕ) :
    (∀ i, Fin (n i)) → MvPolynomial (ParamIdx n r) K :=
  fun x ↦ ∑ y : SupportCoord n r,
    (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩)) * MvPolynomial.X (Sum.inr y)

theorem subrankMapPoly_apply [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ℕ)
    (x : ∀ i, Fin (n i)) :
    subrankMapPoly K n r x =
      ∑ y : SupportCoord n r,
        (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩)) * MvPolynomial.X (Sum.inr y) := by
  rfl

/-- Evaluating `subrankMapPoly` at `v` equals `matPiAction (paramMat v) (paramTensor v)`. -/
theorem aeval_subrankMapPoly [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ℕ)
    (v : ParamIdx n r → K) (x : ∀ i, Fin (n i)) :
    MvPolynomial.aeval v (subrankMapPoly K n r x) =
      matPiAction K (paramMat K v) (paramTensor K v) x := by
  simp only [subrankMapPoly, map_sum, map_mul, map_prod, MvPolynomial.aeval_X,
    matPiAction_apply, paramMat_apply, paramTensor, supportCoordEmbed_apply]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ ¬ IsOffDiagSub n r y)]
  have hzero : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ¬ IsOffDiagSub n r y),
      (∏ i, v (Sum.inl ⟨i, (x i, y i)⟩)) *
        (if h : IsOffDiagSub n r y then 0 else v (Sum.inr ⟨y, h⟩)) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hnot : IsOffDiagSub n r y := by simpa using (Finset.mem_filter.mp hy).2
    simp [hnot]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (z : SupportCoord n r) _ ↦ z.1)
    (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    (fun z _ ↦ by simp [z.2])

/-- The differential `(dψ_r)_{(g, T)}` as a `K`-linear map
`(∏ Mat_{n_i, n_i}) × Y_r → K^{n_1,...,n_k}` (§3, line 472). -/
def dPsi [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (g : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × tangentSupportSpace K n r) →ₗ[K]
      ((∀ i, Fin (n i)) → K) where
  toFun p :=
    (∑ j : ι, matPiAction K (Function.update g j (p.1 j)) T) + matPiAction K g p.2.1
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, Pi.add_apply,
      Finset.sum_apply, matPiAction_apply]
    have hsum : ∀ j : ι,
        ∑ y : ∀ i, Fin (n i),
          (∏ i, Function.update g j (p.1 j + q.1 j) i (x i) (y i)) * T y =
        (∑ y : ∀ i, Fin (n i), (∏ i, Function.update g j (p.1 j) i (x i) (y i)) * T y) +
        (∑ y : ∀ i, Fin (n i), (∏ i, Function.update g j (q.1 j) i (x i) (y i)) * T y) := by
      intro j
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← add_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self, Matrix.add_apply]
      have herase (M : Matrix (Fin (n j)) (Fin (n j)) K) :
          ∏ i ∈ Finset.univ.erase j, Function.update g j M i (x i) (y i) =
          ∏ i ∈ Finset.univ.erase j, g i (x i) (y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase, herase, herase, add_mul]
    simp_rw [hsum, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, matPiAction_apply,
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
    have herase (M : Matrix (Fin (n j)) (Fin (n j)) K) :
        ∏ i ∈ Finset.univ.erase j, Function.update g j M i (x i) (y i) =
        ∏ i ∈ Finset.univ.erase j, g i (x i) (y i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase, herase]
    ring

@[simp]
theorem dPsi_apply [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (g : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (S : tangentSupportSpace K n r) :
    dPsi K g T (A, S) =
      (∑ j : ι, matPiAction K (Function.update g j (A j)) T) + matPiAction K g S.1 := by rfl

/-- The differential `(dψ_r)_{(I, ..., I, T)}` at the identity matrices (§3, line 508). -/
abbrev dPsiId [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (T : (∀ i, Fin (n i)) → K) :
    ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × tangentSupportSpace K n r) →ₗ[K]
      ((∀ i, Fin (n i)) → K) :=
  dPsi K (fun _ ↦ 1) T

end Parametrization

/-! ### Slices, slice-lifted subspaces `W[i]`, and `W_r` (§3–§4) -/

section Slices

variable (K : Type*) [Field K] {ι : Type*} [DecidableEq ι]

/-- The `a`-th slice of a coordinate tensor `T` in mode `i`. -/
def sliceAt {n : ι → ℕ} (i : ι) (a : Fin (n i)) :
    ((∀ j, Fin (n j)) → K) →ₗ[K] ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K) where
  toFun T y := T (Function.subtypeNeLift i y a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sliceAt_apply {n : ι → ℕ} (i : ι) (a : Fin (n i)) (T : (∀ j, Fin (n j)) → K)
    (y : ∀ j : ({i}ᶜ : Set ι), Fin (n j)) :
    sliceAt K i a T y = T (Function.subtypeNeLift i y a) := by rfl

/-- The slice-lifted subspace `W[i] ⊆ K^{n_1,...,n_k}` consisting of tensors whose mode-`i`
slices all lie in `W` (§3, line 435; §4, line 648). -/
def sliceLift {n : ι → ℕ} (i : ι)
    (W : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)) :
    Submodule K ((∀ j, Fin (n j)) → K) where
  carrier := {T | ∀ a : Fin (n i), sliceAt K i a T ∈ W}
  add_mem' {T₁ T₂} h₁ h₂ a := by rw [map_add]; exact W.add_mem (h₁ a) (h₂ a)
  zero_mem' a := by rw [map_zero]; exact W.zero_mem
  smul_mem' c {T} hT a := by rw [map_smul]; exact W.smul_mem c (hT a)

@[simp]
theorem mem_sliceLift_iff {n : ι → ℕ} {i : ι}
    {W : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)}
    {T : (∀ j, Fin (n j)) → K} :
    T ∈ sliceLift K i W ↔ ∀ a : Fin (n i), sliceAt K i a T ∈ W := by rfl

theorem sliceLift_mono {n : ι → ℕ} (i : ι)
    {W₁ W₂ : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)} (h : W₁ ≤ W₂) :
    sliceLift K i W₁ ≤ sliceLift K i W₂ :=
  fun _ hT a ↦ h (hT a)

theorem sliceLift_sup {n : ι → ℕ} (i : ι)
    (W₁ W₂ : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)) :
    sliceLift K i (W₁ ⊔ W₂) = sliceLift K i W₁ ⊔ sliceLift K i W₂ := by
  refine le_antisymm ?_ (sup_le (sliceLift_mono K i le_sup_left) (sliceLift_mono K i le_sup_right))
  intro T hT
  have hdecomp : ∀ a : Fin (n i), ∃ u ∈ W₁, ∃ v ∈ W₂, u + v = sliceAt K i a T :=
    fun a ↦ Submodule.mem_sup.mp (hT a)
  choose u hu v hv huv using hdecomp
  let T₁ : (∀ j, Fin (n j)) → K := fun x ↦ u (x i) (fun j ↦ x j.1)
  let T₂ : (∀ j, Fin (n j)) → K := fun x ↦ v (x i) (fun j ↦ x j.1)
  refine Submodule.mem_sup.mpr ⟨T₁, ?_, T₂, ?_, ?_⟩
  · intro a
    have : sliceAt K i a T₁ = u a := by
      ext y; simp [T₁, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]
    rw [this]; exact hu a
  · intro a
    have : sliceAt K i a T₂ = v a := by
      ext y; simp [T₂, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]
    rw [this]; exact hv a
  · ext x
    have hpt := congrFun (huv (x i)) (fun j : ({i}ᶜ : Set ι) ↦ x j.1)
    have hlift : Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ x j.1) (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst hj; exact Function.subtypeNeLift_compl_self j _ _
      · exact Function.subtypeNeLift_compl_of_ne i _ _ j hj
    simpa [T₁, T₂, hlift] using hpt

/-- Linear equivalence `sliceLift K i W ≃ₗ[K] (Fin (n i) → W)`. -/
def sliceLiftEquiv {n : ι → ℕ} (i : ι)
    (W : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)) :
    sliceLift K i W ≃ₗ[K] (Fin (n i) → W) where
  toFun T a := ⟨sliceAt K i a T.1, T.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun x ↦ (f (x i)).1 (fun j ↦ x j.1), fun a ↦ by
      have : sliceAt K i a (fun x ↦ (f (x i)).1 (fun j ↦ x j.1)) = (f a).1 := by
        ext y; simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]
      rw [this]; exact (f a).2⟩
  left_inv T := by
    ext x
    have hlift : Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ x j.1) (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst hj; exact Function.subtypeNeLift_compl_self j _ _
      · exact Function.subtypeNeLift_compl_of_ne i _ _ j hj
    change T.1 (Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ x j.1) (x i)) = T.1 x
    rw [hlift]
  right_inv f := by
    ext a y
    simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]

theorem finrank_sliceLift [Finite ι] {n : ι → ℕ} (i : ι)
    (W : Submodule K ((∀ j : ({i}ᶜ : Set ι), Fin (n j)) → K)) :
    Module.finrank K (sliceLift K i W) = n i * Module.finrank K W := by
  rw [(sliceLiftEquiv K i W).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Ordered pair of the two indices complementary to `i : Fin 3`. -/
def fin3ComplPair : (i : Fin 3) → ({i}ᶜ : Set (Fin 3)) × ({i}ᶜ : Set (Fin 3))
  | 0 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨1, by decide⟩)

@[simp]
theorem fin3ComplPair_zero :
    fin3ComplPair 0 = (⟨1, by decide⟩, ⟨2, by decide⟩) := by rfl

@[simp]
theorem fin3ComplPair_one :
    fin3ComplPair 1 = (⟨0, by decide⟩, ⟨2, by decide⟩) := by rfl

@[simp]
theorem fin3ComplPair_two :
    fin3ComplPair 2 = (⟨0, by decide⟩, ⟨1, by decide⟩) := by rfl

/-- Linear equivalence identifying `Matrix (Fin r) (Fin r) K` with the slice space
`(∀ j : ({i}ᶜ : Set (Fin 3)), Fin r) → K`. -/
def matEquivCompl (i : Fin 3) (r : ℕ) :
    Matrix (Fin r) (Fin r) K ≃ₗ[K] ((∀ _ : ({i}ᶜ : Set (Fin 3)), Fin r) → K) where
  toFun M y := M (y (fin3ComplPair i).1) (y (fin3ComplPair i).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f a b := f fun j ↦ if j = (fin3ComplPair i).1 then a else b
  left_inv M := by
    ext a b
    fin_cases i <;> simp [fin3ComplPair]
  right_inv f := by
    funext y
    dsimp only
    congr 1
    funext ⟨j, hj⟩
    rw [Set.mem_compl_singleton_iff] at hj
    fin_cases i <;> fin_cases j <;> simp_all [fin3ComplPair]

@[simp]
theorem matEquivCompl_apply (i : Fin 3) (r : ℕ) (M : Matrix (Fin r) (Fin r) K)
    (y : ({i}ᶜ : Set (Fin 3)) → Fin r) :
    matEquivCompl K i r M y = M (y (fin3ComplPair i).1) (y (fin3ComplPair i).2) := by
  rfl

@[simp]
theorem matEquivCompl_symm_apply (i : Fin 3) (r : ℕ)
    (f : (({i}ᶜ : Set (Fin 3)) → Fin r) → K) (a b : Fin r) :
    (matEquivCompl K i r).symm f a b = f fun j ↦ if j = (fin3ComplPair i).1 then a else b := by
  rfl

/-- Slice-lift of a matrix subspace `X ⊆ Mat_{r, r}(K)` in direction `i : Fin 3`. -/
def matSliceLift (i : Fin 3) {r : ℕ} (X : Submodule K (Matrix (Fin r) (Fin r) K)) :
    Submodule K ((∀ _ : Fin 3, Fin r) → K) :=
  sliceLift K i (X.map (matEquivCompl K i r).toLinearMap)

theorem matSliceLift_eq (i : Fin 3) {r : ℕ} (X : Submodule K (Matrix (Fin r) (Fin r) K)) :
    matSliceLift K i X = sliceLift K i (X.map (matEquivCompl K i r).toLinearMap) := by
  rfl

/-- The linear subspace `W_r ⊆ K^{r, r, r}` of tensors vanishing whenever all three indices
are pairwise distinct (§3, line 592). -/
def diagSupportSubspace (r : ℕ) : Submodule K ((∀ _ : Fin 3, Fin r) → K) where
  carrier := {T | ∀ x : Fin 3 → Fin r, x 0 ≠ x 1 → x 0 ≠ x 2 → x 1 ≠ x 2 → T x = 0}
  add_mem' {T₁ T₂} h₁ h₂ x h01 h02 h12 := by simp [h₁ x h01 h02 h12, h₂ x h01 h02 h12]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {T} hT x h01 h02 h12 := by simp [hT x h01 h02 h12]

@[simp]
theorem mem_diagSupportSubspace_iff {r : ℕ} {T : (∀ _ : Fin 3, Fin r) → K} :
    T ∈ diagSupportSubspace K r ↔
      ∀ x : Fin 3 → Fin r, x 0 ≠ x 1 → x 0 ≠ x 2 → x 1 ≠ x 2 → T x = 0 := by rfl

end Slices

/-! ### Tensor space decomposition parameters `𝒞` and `𝒮` (§4) -/

section Decomposition

/-- Parameter set `𝒞` of `2 × d` nonnegative integer matrices with positive `n_i` and
`∑ a_i n_i = ∏ n_i` (§4, line 648). -/
def IsDecompParam {d : ℕ} (n a : Fin d → ℕ) : Prop :=
  (∀ i, 0 < n i) ∧ ∑ i, a i * n i = ∏ i, n i

theorem isDecompParam_iff {d : ℕ} {n a : Fin d → ℕ} :
    IsDecompParam n a ↔ (∀ i, 0 < n i) ∧ ∑ i, a i * n i = ∏ i, n i := by
  rfl

/-- Index type for the affine space of spanning tuples `(B_1, ..., B_d)` where `B_i` is an
`a_i`-tuple of `(d - 1)`-tensors in mode `i`'s complementary space. -/
abbrev DecompTupleIdx {d : ℕ} (n a : Fin d → ℕ) : Type :=
  (i : Fin d) × Fin (a i) × (∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j))

/-- Extract the `t`-th generator in direction `i` from a tuple vector
`B : DecompTupleIdx n a → K`. -/
def decompTupleGen {K : Type*} {d : ℕ} {n a : Fin d → ℕ}
    (B : DecompTupleIdx n a → K) (i : Fin d) (t : Fin (a i)) :
    (∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K :=
  fun y ↦ B ⟨i, (t, y)⟩

@[simp]
theorem decompTupleGen_apply {K : Type*} {d : ℕ} {n a : Fin d → ℕ}
    (B : DecompTupleIdx n a → K) (i : Fin d) (t : Fin (a i))
    (y : ∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) :
    decompTupleGen B i t y = B ⟨i, (t, y)⟩ := by
  rfl

/-- Subspace spanned by the `a_i` generators in direction `i`. -/
def decompTupleSubmodule (K : Type*) [Field K] {d : ℕ} {n a : Fin d → ℕ}
    (B : DecompTupleIdx n a → K) (i : Fin d) :
    Submodule K ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (n j)) → K) :=
  Submodule.span K (Set.range (decompTupleGen B i))

theorem decompTupleSubmodule_eq_span (K : Type*) [Field K] {d : ℕ} {n a : Fin d → ℕ}
    (B : DecompTupleIdx n a → K) (i : Fin d) :
    decompTupleSubmodule K B i = Submodule.span K (Set.range (decompTupleGen B i)) := by
  rfl

/-- Generic subspace spanning predicate for arbitrary dimensions `a_i` in mode `i`:
there exists a nonempty Zariski-open subset of spanning tuples `(B_1, ..., B_d)` whose spans
all have exact dimension `a_i` and whose slice-lifts cover `K^{n_1,...,n_d}`. -/
def HasGenericSliceCover (K : Type*) [Field K] {d : ℕ} (n a : Fin d → ℕ) : Prop :=
  ∃ U : Set (DecompTupleIdx n a → K),
    @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx n a)) U ∧
    U.Nonempty ∧
    ∀ B ∈ U, (∀ i, LinearIndependent K (decompTupleGen B i)) ∧
      ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤

theorem hasGenericSliceCover_iff {K : Type*} [Field K] {d : ℕ} {n a : Fin d → ℕ} :
    HasGenericSliceCover K n a ↔
      ∃ U : Set (DecompTupleIdx n a → K),
        @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx n a)) U ∧
        U.Nonempty ∧
        ∀ B ∈ U, (∀ i, LinearIndependent K (decompTupleGen B i)) ∧
          ⨆ i, sliceLift K i (decompTupleSubmodule K B i) = ⊤ := by
  rfl

/-- The set `𝒮 ⊆ 𝒞` of parameter matrices `(n, a)` admitting a generic direct-sum tensor space
decomposition `K^{n_1,...,n_d} = ∑_i W_i[i]` with `dim W_i = a_i` (§4, line 648). -/
def HasGenericTensorDecomp (K : Type*) [Field K] {d : ℕ} (n a : Fin d → ℕ) : Prop :=
  IsDecompParam n a ∧ HasGenericSliceCover K n a

theorem hasGenericTensorDecomp_iff {K : Type*} [Field K] {d : ℕ} {n a : Fin d → ℕ} :
    HasGenericTensorDecomp K n a ↔ IsDecompParam n a ∧ HasGenericSliceCover K n a := by
  rfl

/-- Generic 3-tensor covering with `W_r` for Theorem 21 (§3, line 595). -/
def HasGenericSliceCoverWithW (K : Type*) [Field K] (r : ℕ) (a : Fin 3 → ℕ) : Prop :=
  ∃ U : Set (DecompTupleIdx (cubeDims 3 r) a → K),
    @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K
      (DecompTupleIdx (cubeDims 3 r) a)) U ∧
    U.Nonempty ∧
    ∀ B ∈ U, (∀ i, LinearIndependent K (decompTupleGen B i)) ∧
      (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ diagSupportSubspace K r = ⊤

theorem hasGenericSliceCoverWithW_iff {K : Type*} [Field K] {r : ℕ} {a : Fin 3 → ℕ} :
    HasGenericSliceCoverWithW K r a ↔
      ∃ U : Set (DecompTupleIdx (cubeDims 3 r) a → K),
        @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K
          (DecompTupleIdx (cubeDims 3 r) a)) U ∧
        U.Nonempty ∧
        ∀ B ∈ U, (∀ i, LinearIndependent K (decompTupleGen B i)) ∧
          (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔
            diagSupportSubspace K r = ⊤ := by
  rfl

end Decomposition

/-! ### Coordinate tensor direct sum (§5) -/

section DirectSum

variable {K : Type*} [Field K] {ι : Type*}

/-- Direct sum `T ⊕ S` of coordinate tensors `T ∈ K^{n_1,...,n_k}` and `S ∈ K^{m_1,...,m_k}`
living in `K^{n_1+m_1,...,n_k+m_k}` (§5, line 838). -/
def coordDirectSum [Fintype ι] {n m : ι → ℕ} (T : (∀ i, Fin (n i)) → K)
    (S : (∀ i, Fin (m i)) → K) : (∀ i, Fin (n i + m i)) → K :=
  fun x ↦
    if h₁ : ∀ i, (x i).val < n i then
      T fun i ↦ ⟨(x i).val, h₁ i⟩
    else if h₂ : ∀ i, n i ≤ (x i).val then
      S fun i ↦ ⟨(x i).val - n i, by have := (x i).isLt; have := h₂ i; omega⟩
    else 0

theorem coordDirectSum_apply_left [Fintype ι] {n m : ι → ℕ} (T : (∀ i, Fin (n i)) → K)
    (S : (∀ i, Fin (m i)) → K) (x : ∀ i, Fin (n i)) :
    coordDirectSum T S (fun i ↦ Fin.castAdd (m i) (x i)) = T x := by
  have h₁ : ∀ i, (Fin.castAdd (m i) (x i)).val < n i := fun i ↦ (x i).isLt
  unfold coordDirectSum
  split_ifs with h₁'
  · rfl
  · exact (h₁' h₁).elim

theorem coordDirectSum_apply_right [Fintype ι] [Nonempty ι] {n m : ι → ℕ}
    (T : (∀ i, Fin (n i)) → K) (S : (∀ i, Fin (m i)) → K) (y : ∀ i, Fin (m i)) :
    coordDirectSum T S (fun i ↦ Fin.natAdd (n i) (y i)) = S y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h₁ : ¬ ∀ i, (Fin.natAdd (n i) (y i)).val < n i := fun h ↦ by
    have := h i₀; simp at this
  have h₂ : ∀ i, n i ≤ (Fin.natAdd (n i) (y i)).val := fun i ↦ by simp
  unfold coordDirectSum
  split_ifs with h₁'
  · exact (h₁ h₁').elim
  · congr 1; funext i; ext; simp

/-- Coordinatewise sum `T + S` restricts from the direct sum `T ⊕ S` (§5, line 840). -/
theorem coordAdd_restrictsTo_coordDirectSum [Fintype ι] [Nonempty ι] {n : ι → ℕ}
    (T S : (∀ i, Fin (n i)) → K) :
    RestrictsTo K
      ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm (T + S))
      ((piFunEquiv (R := K) (fun i ↦ Fin (n i + n i))).symm (coordDirectSum T S)) := by
  classical
  let φ : ∀ i, (Fin (n i + n i) → K) →ₗ[K] (Fin (n i) → K) := fun i ↦
    { toFun := fun v a ↦ v (Fin.castAdd (n i) a) + v (Fin.natAdd (n i) a)
      map_add' := fun _ _ ↦ by ext a; simp; ring
      map_smul' := fun c _ ↦ by ext a; simp [mul_add] }
  refine ⟨φ, ?_⟩
  apply (piFunEquiv (R := K) (fun i ↦ Fin (n i))).injective
  have hfun (U : (∀ i, Fin (n i + n i)) → K) (x : ∀ i, Fin (n i)) :
      piFunEquiv (R := K) (fun i ↦ Fin (n i))
        (PiTensorProduct.map φ
          ((piFunEquiv (R := K) (fun i ↦ Fin (n i + n i))).symm U)) x =
      ∑ y : ∀ i, Fin (n i + n i),
        (∏ i, ((if y i = Fin.castAdd (n i) (x i) then (1 : K) else 0) +
               (if y i = Fin.natAdd (n i) (x i) then (1 : K) else 0))) * U y := by
    rw [piFunEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [map_smul, map_tprod, Pi.smul_apply, smul_eq_mul, piFunEquiv_tprod_apply]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [φ, Pi.single_apply, eq_comm]
  ext x
  rw [hfun, LinearEquiv.apply_symm_apply, Pi.add_apply]
  let cL : ∀ i, Fin (n i + n i) := fun i ↦ Fin.castAdd (n i) (x i)
  let cR : ∀ i, Fin (n i + n i) := fun i ↦ Fin.natAdd (n i) (x i)
  have hne_coord : ∀ i, cL i ≠ cR i := fun i h ↦ by
    have hv := congrArg Fin.val h
    simp only [cL, cR, Fin.val_castAdd, Fin.val_natAdd] at hv
    have := (x i).isLt
    omega
  have hne_pts : cL ≠ cR := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact fun h ↦ hne_coord i₀ (congrFun h i₀)
  have hsplit : ∀ y : ∀ i, Fin (n i + n i),
      (∏ i, ((if y i = cL i then (1 : K) else 0) +
             (if y i = cR i then (1 : K) else 0))) * coordDirectSum T S y =
      (if y = cL then T x else 0) + (if y = cR then S x else 0) := by
    intro y
    by_cases hy1 : y = cL
    · subst hy1
      have hprod : (∏ i, ((if cL i = cL i then (1 : K) else 0) +
          (if cL i = cR i then (1 : K) else 0))) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp only [↓reduceIte, hne_coord i, add_zero]
      rw [hprod, one_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hne_pts h).elim), add_zero]
      exact coordDirectSum_apply_left T S x
    · by_cases hy2 : y = cR
      · subst hy2
        have hprod : (∏ i, ((if cR i = cL i then (1 : K) else 0) +
            (if cR i = cR i then (1 : K) else 0))) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by
            simp only [↓reduceIte, (hne_coord i).symm, zero_add]
        rw [hprod, one_mul, ite_eq_right_iff.mpr (fun h ↦ (hy1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
        exact coordDirectSum_apply_right T S x
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hy1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hy2 h).elim), add_zero]
        by_cases hlt : ∀ i, (y i).val < n i
        · obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ cL i := by
            by_contra h; push Not at h; exact hy1 (funext h)
          have hne2 : y i₀ ≠ cR i₀ := fun h ↦ by
            have := hlt i₀
            rw [h] at this
            simp only [cR, Fin.val_natAdd] at this
            omega
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp only [hi₀, hne2, ↓reduceIte, add_zero]), zero_mul]
        · by_cases hge : ∀ i, n i ≤ (y i).val
          · obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ cR i := by
              by_contra h; push Not at h; exact hy2 (funext h)
            have hne1 : y i₀ ≠ cL i₀ := fun h ↦ by
              have := hge i₀
              rw [h] at this
              simp only [cL, Fin.val_castAdd] at this
              have := (x i₀).isLt
              omega
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by simp only [hne1, hi₀, ↓reduceIte, add_zero]), zero_mul]
          · have hcd : coordDirectSum T S y = 0 := by
              unfold coordDirectSum
              split_ifs
              rfl
            rw [hcd, mul_zero]
  change (∑ y : ∀ i, Fin (n i + n i),
      (∏ i, ((if y i = cL i then (1 : K) else 0) +
             (if y i = cR i then (1 : K) else 0))) * coordDirectSum T S y) = T x + S x
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

/-- Monotonicity of coordinate subrank for direct sum: `Q(T + S) ≤ Q(T ⊕ S)`. -/
theorem coordSubrank_add_le_coordDirectSum [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {n : ι → ℕ} (T S : (∀ i, Fin (n i)) → K) :
    coordSubrank K (T + S) ≤ coordSubrank K (coordDirectSum T S) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact subrank_mono_of_restrictsTo hι (coordAdd_restrictsTo_coordDirectSum T S)

end DirectSum

end Papers.lipics_ccc_2022_9
