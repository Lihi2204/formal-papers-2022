module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Wang, "Levi-type Schur-Sergeev duality
   for general linear super groups", arXiv:2206.15213, https://arxiv.org/abs/2206.15213, DOI:
   https://doi.org/10.1142/s0219498823502328. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SchurSuperalgebra.SchurSergeevDuality
public import Mathlib.Algebra.Algebra.Pi
public import Papers.arxiv_2206_15213.EnhancedSupergroup

/-!
# Enhanced Schur Superalgebras and Tensor-Space Representation

Formalization of the standard Schur--Sergeev duality instantiations on `StdIdx m n`, the enhanced
supercoalgebra `A'(m|n, r)` and enhanced Schur superalgebra `S'(m|n, r)`, the canonical algebra
embedding of `S'(m|n, r)` into the ambient Schur superalgebra on `EnhIdx m n`, signed enhanced
matrix units, faithfulness and explicit basis action of the enhanced tensor-space representation,
and its commutation with the signed symmetric-group action, under standard Lean axioms.

## Main declarations

- `stdTensorBasis_eq_tensorBasis`, `enhTensorBasis_eq_tensorBasis`: identification of the standard
  and enhanced tensor bases with `SchurSuperalgebra.tensorBasis`.
- `stdTensorRep_injective`, `stdTensorRep_xi`, `stdXi_mul_xi`,
  `stdSchurEquivSymGroupCentralizer`, `stdSymGroupEquivSchurCentralizer`: faithful tensor
  representation, structure constants, and Schur--Sergeev duality on `StdIdx m n`.
- `EnhancedCoalgebra`, `enhCoalgebraChi`, `enhCoalgebraS0`, `EnhancedSchurSuperalgebra`,
  `enhancedSchurDualEquiv`, `embedLevel`, `xiEnh`, `xiZero`, `xiEnhOrbitBasis`: the enhanced
  coalgebra, enhanced Schur superalgebra, level embeddings, and orbit basis.
- `coalgebraProj`, `embedAmbient`: canonical supercoalgebra projection and unital algebra
  embedding of `EnhancedSchurSuperalgebra` into the ambient Schur superalgebra on `EnhIdx m n`.
- `enhTensorRep`, `enhMatrixUnit`, `enhMatrixUnitZero`, `enhMatrixUnit_apply_enhBasisVec`,
  `enhMatrixUnit_mul`, `enhTensorRep_xiEnh_apply_enhBasisVec`, `enhTensorRep_xiEnh_apply_prefix`,
  `enhTensorRep_embedLevel_apply_prefix`, `enhTensorRep_embedLevel_mem_enhSubspaceI`,
  `enhTensorRep_embedLevel_eq_zero_of_mem_enhSubspaceL_ne`, `enhTensorRep_embedLevel_one`,
  `enhTensorRep_injective`, `enhTensorRep_xiEnh`, `enhTensorRep_xiZero`, `xiEnh_mul_xiEnh`,
  `enhTensorRep_commute_permOp`: enhanced tensor representation, signed matrix units, level
  compatibility, faithfulness, product formula, and symmetric-group commutation.
-/

namespace Papers.arxiv_2206_15213

open SchurSuperalgebra

public section

/-! ### Tensor-basis bridge and standard Schur--Sergeev duality -/

section StandardSchur

/-- Identification of `stdTensorBasis` with `SchurSuperalgebra.tensorBasis` on `StdIdx m n`. -/
theorem stdTensorBasis_eq_tensorBasis (R : Type*) [CommSemiring R] (m n r : ℕ) :
    stdTensorBasis R m n r = tensorBasis R (StdIdx m n) r := by
  rw [stdTensorBasis_def, tensorBasis_def]

/-- Identification of `enhTensorBasis` with `SchurSuperalgebra.tensorBasis` on `EnhIdx m n`. -/
theorem enhTensorBasis_eq_tensorBasis (R : Type*) [CommSemiring R] (m n r : ℕ) :
    enhTensorBasis R m n r = tensorBasis R (EnhIdx m n) r := by
  rw [enhTensorBasis_def, tensorBasis_def]

/-- Identification of `enhBasisVec` with `SchurSuperalgebra.tensorBasis` at `enhIndexOf`. -/
theorem enhBasisVec_eq_tensorBasis (R : Type*) [CommSemiring R] (m n : ℕ) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i : Fin l → StdIdx m n) :
    enhBasisVec R m n I hI i = tensorBasis R (EnhIdx m n) r (enhIndexOf m n I hI i) := by
  rw [enhBasisVec_def, enhTensorBasis_eq_tensorBasis]

/-- Faithfulness of the standard tensor-space representation of `S(m|n, r)` over any commutative
ring `R`. -/
theorem stdTensorRep_injective (R : Type*) [CommRing R] (m n r : ℕ) :
    Function.Injective (tensorRep R (stdIsOdd m n) r) :=
  tensorRep_injective R (stdIsOdd m n) r

/-- Matrix-unit expansion of the standard tensor representation on a basis element `ξ_{i, j}`. -/
theorem stdTensorRep_xi (R : Type*) [CommRing R] (m n : ℕ) {r : ℕ} (i j : Fin r → StdIdx m n) :
    tensorRep R (stdIsOdd m n) r (xi R (stdIsOdd m n) i j) =
      ∑ k : Fin r → StdIdx m n, ∑ l : Fin r → StdIdx m n,
        (orbitSign (stdIsOdd m n) i j k l : R) • tensorMatrixUnit R (stdIsOdd m n) k l :=
  tensorRep_xi R (stdIsOdd m n) i j

/-- Multiplication formula for standard basis elements `ξ_{i, j}` in `S(m|n, r)`. -/
theorem stdXi_mul_xi (R : Type*) [CommRing R] (m n : ℕ) {r : ℕ}
    [Fintype (OddSquareFreeOrbit r (stdIsOdd m n))]
    (rep : OddSquareFreeOrbit r (stdIsOdd m n) → (Fin r → StdIdx m n) × (Fin r → StdIdx m n))
    (hrep : ∀ o, bimultiindexOrbitMk (rep o).1 (rep o).2 = o.1) (i j k l : Fin r → StdIdx m n) :
    xi R (stdIsOdd m n) i j * xi R (stdIsOdd m n) k l =
      ∑ o : OddSquareFreeOrbit r (stdIsOdd m n),
        (xiMulCoeff (stdIsOdd m n) i j k l (rep o).1 (rep o).2 : R) •
          xi R (stdIsOdd m n) (rep o).1 (rep o).2 :=
  xi_mul_xi R (stdIsOdd m n) rep hrep i j k l

/-- First half of standard Schur--Sergeev duality: when `2` is invertible in `R`, `S(m|n, r)` is
isomorphic to the centralizer of the signed symmetric-group action on `V^{\otimes r}`. -/
noncomputable def stdSchurEquivSymGroupCentralizer (R : Type*) [CommRing R] [Invertible (2 : R)]
    (m n r : ℕ) :
    SchurSuperalgebra R (stdIsOdd m n) r ≃ₐ[R]
      Subalgebra.centralizer R
        (symGroupImage R (stdIsOdd m n) r :
          Set (Module.End R (TensorPower R r (StdIdx m n → R)))) :=
  schurEquivSymGroupCentralizer R (stdIsOdd m n) r

/-- Underlying endomorphism of `stdSchurEquivSymGroupCentralizer`. -/
@[simp] theorem stdSchurEquivSymGroupCentralizer_apply (R : Type*) [CommRing R]
    [Invertible (2 : R)] (m n r : ℕ) (φ : SchurSuperalgebra R (stdIsOdd m n) r) :
    ((stdSchurEquivSymGroupCentralizer R m n r φ :
        Subalgebra.centralizer R
          (symGroupImage R (stdIsOdd m n) r :
            Set (Module.End R (TensorPower R r (StdIdx m n → R))))) :
        Module.End R (TensorPower R r (StdIdx m n → R))) =
      tensorRep R (stdIsOdd m n) r φ :=
  schurEquivSymGroupCentralizer_apply R (stdIsOdd m n) r φ

/-- Second half of standard Schur--Sergeev duality: when `r ≤ m + n`, the opposite group algebra
`(R[S_r])ᵐᵒᵖ` is isomorphic to the centralizer of `S(m|n, r)` on `V^{\otimes r}`. -/
noncomputable def stdSymGroupEquivSchurCentralizer (R : Type*) [CommRing R] (m n r : ℕ)
    (hr : r ≤ m + n) :
    (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ ≃ₐ[R]
      Subalgebra.centralizer R
        ((tensorRep R (stdIsOdd m n) r).range :
          Set (Module.End R (TensorPower R r (StdIdx m n → R)))) :=
  symGroupEquivSchurCentralizer R (stdIsOdd m n) (by simpa [Fintype.card_fin] using hr)

/-- Underlying endomorphism of `stdSymGroupEquivSchurCentralizer`. -/
@[simp] theorem stdSymGroupEquivSchurCentralizer_apply (R : Type*) [CommRing R] (m n r : ℕ)
    (hr : r ≤ m + n) (x : (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ) :
    ((stdSymGroupEquivSchurCentralizer R m n r hr x :
        Subalgebra.centralizer R
          ((tensorRep R (stdIsOdd m n) r).range :
            Set (Module.End R (TensorPower R r (StdIdx m n → R))))) :
        Module.End R (TensorPower R r (StdIdx m n → R))) =
      symGroupRep R (stdIsOdd m n) r x :=
  symGroupEquivSchurCentralizer_apply R (stdIsOdd m n) _ x

end StandardSchur

/-! ### Enhanced coalgebra and enhanced Schur superalgebra -/

section EnhancedAlgebra

variable (R : Type*) [CommRing R]

/-- The enhanced supercoalgebra `A'(m|n, r) = ⨁_{l = 0}^r A(m|n, l)` over `R`. -/
abbrev EnhancedCoalgebra (m n r : ℕ) : Type _ :=
  ∀ l : Fin (r + 1), SuperCoalgebra R (stdIsOdd m n) l.1

/-- Monomial generator `χ_{i, j} S^{r - l}` in level `l` of `EnhancedCoalgebra R m n r`. -/
noncomputable def enhCoalgebraChi (m n r : ℕ) (l : Fin (r + 1)) (i j : Fin l.1 → StdIdx m n) :
    EnhancedCoalgebra R m n r :=
  Pi.single l (chi R (stdIsOdd m n) i j)

/-- Definitional equation for `enhCoalgebraChi`. -/
theorem enhCoalgebraChi_def (m n r : ℕ) (l : Fin (r + 1)) (i j : Fin l.1 → StdIdx m n) :
    enhCoalgebraChi R m n r l i j = Pi.single l (chi R (stdIsOdd m n) i j) := by rfl

/-- Evaluation of `enhCoalgebraChi` at its own level `l`. -/
@[simp] theorem enhCoalgebraChi_apply_self (m n r : ℕ) (l : Fin (r + 1))
    (i j : Fin l.1 → StdIdx m n) :
    enhCoalgebraChi R m n r l i j l = chi R (stdIsOdd m n) i j := by
  rw [enhCoalgebraChi_def, Pi.single_eq_same]

/-- Evaluation of `enhCoalgebraChi` at a level `k ≠ l` vanishes. -/
@[simp] theorem enhCoalgebraChi_apply_of_ne (m n r : ℕ) {l k : Fin (r + 1)} (hkl : k ≠ l)
    (i j : Fin l.1 → StdIdx m n) : enhCoalgebraChi R m n r l i j k = 0 := by
  rw [enhCoalgebraChi_def, Pi.single_eq_of_ne hkl]

/-- The degree-zero generator `S^r` in `EnhancedCoalgebra R m n r`. -/
noncomputable def enhCoalgebraS0 (m n r : ℕ) : EnhancedCoalgebra R m n r :=
  enhCoalgebraChi R m n r ⟨0, Nat.zero_lt_succ r⟩ Fin.elim0 Fin.elim0

/-- Definitional equation for `enhCoalgebraS0`. -/
theorem enhCoalgebraS0_def (m n r : ℕ) :
    enhCoalgebraS0 R m n r =
      enhCoalgebraChi R m n r ⟨0, Nat.zero_lt_succ r⟩ Fin.elim0 Fin.elim0 := by rfl

/-- The enhanced Schur superalgebra `S'(m|n, r) = ∏_{l = 0}^r S(m|n, l)` over `R`. -/
abbrev EnhancedSchurSuperalgebra (m n r : ℕ) : Type _ :=
  ∀ l : Fin (r + 1), SchurSuperalgebra R (stdIsOdd m n) l.1

/-- Canonical `R`-linear equivalence identifying `EnhancedSchurSuperalgebra R m n r` with the
linear dual `EnhancedCoalgebra R m n r →ₗ[R] R`. -/
noncomputable def enhancedSchurDualEquiv (m n r : ℕ) :
    EnhancedSchurSuperalgebra R m n r ≃ₗ[R] (EnhancedCoalgebra R m n r →ₗ[R] R) where
  toFun φ :=
    { toFun := fun f ↦ ∑ l : Fin (r + 1), (φ l).ofConv (f l)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  invFun F l :=
    WithConv.toConv
      (F.comp (LinearMap.single R (fun k : Fin (r + 1) ↦ SuperCoalgebra R (stdIsOdd m n) k.1) l))
  map_add' φ ψ := by
    apply LinearMap.ext; intro f
    change ∑ l : Fin (r + 1), ((φ + ψ) l).ofConv (f l) =
      (∑ l : Fin (r + 1), (φ l).ofConv (f l)) + ∑ l : Fin (r + 1), (ψ l).ofConv (f l)
    simp only [Pi.add_apply, WithConv.ofConv_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    apply LinearMap.ext; intro f
    change ∑ l : Fin (r + 1), ((c • φ) l).ofConv (f l) = c * ∑ l : Fin (r + 1), (φ l).ofConv (f l)
    simp only [Pi.smul_apply, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  left_inv φ := by
    funext l; apply WithConv.ext; apply LinearMap.ext; intro x
    change ∑ k : Fin (r + 1),
      (φ k).ofConv (Pi.single
        (M := fun j : Fin (r + 1) ↦ SuperCoalgebra R (stdIsOdd m n) j.1) l x k) = (φ l).ofConv x
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]
    · intro _ _ hkl; rw [Pi.single_eq_of_ne hkl, map_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  right_inv F := by
    apply LinearMap.ext; intro f
    change ∑ l : Fin (r + 1),
      F (Pi.single (M := fun j : Fin (r + 1) ↦ SuperCoalgebra R (stdIsOdd m n) j.1) l (f l)) = F f
    rw [← map_sum]; congr 1; funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro _ _ hlk; rw [Pi.single_eq_of_ne hlk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Evaluation formula for `enhancedSchurDualEquiv`. -/
theorem enhancedSchurDualEquiv_apply (m n r : ℕ) (φ : EnhancedSchurSuperalgebra R m n r)
    (f : EnhancedCoalgebra R m n r) :
    enhancedSchurDualEquiv R m n r φ f = ∑ l : Fin (r + 1), (φ l).ofConv (f l) := by rfl

/-- Evaluation of `enhancedSchurDualEquiv` on `enhCoalgebraChi`. -/
@[simp] theorem enhancedSchurDualEquiv_apply_enhCoalgebraChi (m n r : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) (l : Fin (r + 1)) (i j : Fin l.1 → StdIdx m n) :
    enhancedSchurDualEquiv R m n r φ (enhCoalgebraChi R m n r l i j) =
      (φ l).ofConv (chi R (stdIsOdd m n) i j) := by
  rw [enhancedSchurDualEquiv_apply, Finset.sum_eq_single l]
  · rw [enhCoalgebraChi_apply_self]
  · intro _ _ hkl; rw [enhCoalgebraChi_apply_of_ne R m n r hkl, map_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Evaluation of `enhancedSchurDualEquiv` on `enhCoalgebraS0`. -/
@[simp] theorem enhancedSchurDualEquiv_apply_enhCoalgebraS0 (m n r : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) :
    enhancedSchurDualEquiv R m n r φ (enhCoalgebraS0 R m n r) =
      (φ ⟨0, Nat.zero_lt_succ r⟩).ofConv (chi R (stdIsOdd m n) Fin.elim0 Fin.elim0) := by
  rw [enhCoalgebraS0_def, enhancedSchurDualEquiv_apply_enhCoalgebraChi]

/-- Level embedding `α_l : S(m|n, l) →ₙₐ[R] S'(m|n, r)` placing an element in component `l`. -/
noncomputable def embedLevel (m n r l : ℕ) (hl : l ≤ r) :
    SchurSuperalgebra R (stdIsOdd m n) l →ₙₐ[R] EnhancedSchurSuperalgebra R m n r where
  toFun φ := Pi.single (M := fun k : Fin (r + 1) ↦ SchurSuperalgebra R (stdIsOdd m n) k.1)
    ⟨l, Nat.lt_succ_of_le hl⟩ φ
  map_smul' _ _ := by
    funext k; by_cases hk : k = ⟨l, Nat.lt_succ_of_le hl⟩
    · subst hk; simp
    · simp [hk]
  map_zero' := Pi.single_zero _
  map_add' _ _ := by
    funext k; by_cases hk : k = ⟨l, Nat.lt_succ_of_le hl⟩
    · subst hk; simp
    · simp [hk]
  map_mul' _ _ := by
    funext k; by_cases hk : k = ⟨l, Nat.lt_succ_of_le hl⟩
    · subst hk; simp
    · simp [hk]

/-- Pointwise formula for `embedLevel`. -/
theorem embedLevel_apply (m n r l : ℕ) (hl : l ≤ r) (φ : SchurSuperalgebra R (stdIsOdd m n) l) :
    embedLevel R m n r l hl φ =
      Pi.single (M := fun k : Fin (r + 1) ↦ SchurSuperalgebra R (stdIsOdd m n) k.1)
        ⟨l, Nat.lt_succ_of_le hl⟩ φ := by rfl

/-- Evaluation of `embedLevel` at its target level `l`. -/
@[simp] theorem embedLevel_apply_self (m n r l : ℕ) (hl : l ≤ r)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) :
    embedLevel R m n r l hl φ ⟨l, Nat.lt_succ_of_le hl⟩ = φ := by
  rw [embedLevel_apply, Pi.single_eq_same]

/-- Evaluation of `embedLevel` at a level `k ≠ l` vanishes. -/
@[simp] theorem embedLevel_apply_of_ne (m n r l : ℕ) (hl : l ≤ r)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) {k : Fin (r + 1)} (hkl : k.1 ≠ l) :
    embedLevel R m n r l hl φ k = 0 := by
  rw [embedLevel_apply, Pi.single_eq_of_ne (fun h ↦ hkl (congr_arg Fin.val h))]

/-- The level embedding `embedLevel` is injective. -/
theorem embedLevel_injective (m n r l : ℕ) (hl : l ≤ r) :
    Function.Injective (embedLevel R m n r l hl) :=
  Pi.single_injective
    (M := fun k : Fin (r + 1) ↦ SchurSuperalgebra R (stdIsOdd m n) k.1)
    ⟨l, Nat.lt_succ_of_le hl⟩

/-- Products of elements embedded at distinct levels vanish. -/
theorem embedLevel_mul_of_ne (m n r : ℕ) {l₁ l₂ : ℕ} (hl₁ : l₁ ≤ r) (hl₂ : l₂ ≤ r)
    (hne : l₁ ≠ l₂) (φ : SchurSuperalgebra R (stdIsOdd m n) l₁)
    (ψ : SchurSuperalgebra R (stdIsOdd m n) l₂) :
    embedLevel R m n r l₁ hl₁ φ * embedLevel R m n r l₂ hl₂ ψ = 0 := by
  funext k; rw [Pi.mul_apply, Pi.zero_apply]
  by_cases hk : k.1 = l₁
  · rw [embedLevel_apply_of_ne R m n r l₂ hl₂ ψ (hk ▸ hne), mul_zero]
  · rw [embedLevel_apply_of_ne R m n r l₁ hl₁ φ hk, zero_mul]

/-- The level idempotents `embedLevel R m n r l hl 1` sum to `1`. -/
theorem sum_embedLevel_one (m n r : ℕ) :
    ∑ l : Fin (r + 1), embedLevel R m n r l.1 (Nat.lt_succ_iff.mp l.2) 1 = 1 := by
  funext k; rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single k]
  · exact embedLevel_apply_self R m n r k.1 (Nat.lt_succ_iff.mp k.2) 1
  · intro l _ hlk
    exact embedLevel_apply_of_ne R m n r l.1 (Nat.lt_succ_iff.mp l.2) 1
      (fun h ↦ hlk (Fin.ext h.symm))
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Decomposition of any element of `EnhancedSchurSuperalgebra R m n r` into its level components.
-/
theorem eq_sum_embedLevel (m n r : ℕ) (φ : EnhancedSchurSuperalgebra R m n r) :
    φ = ∑ l : Fin (r + 1), embedLevel R m n r l.1 (Nat.lt_succ_iff.mp l.2) (φ l) := by
  funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
  · exact (embedLevel_apply_self R m n r k.1 (Nat.lt_succ_iff.mp k.2) (φ k)).symm
  · intro l _ hlk
    exact embedLevel_apply_of_ne R m n r l.1 (Nat.lt_succ_iff.mp l.2) (φ l)
      (fun h ↦ hlk (Fin.ext h.symm))
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Enhanced basis element `ξ_{i, j, l}` embedded in level `l` of `EnhancedSchurSuperalgebra`. -/
noncomputable def xiEnh (m n r l : ℕ) (hl : l ≤ r) (i j : Fin l → StdIdx m n) :
    EnhancedSchurSuperalgebra R m n r :=
  embedLevel R m n r l hl (xi R (stdIsOdd m n) i j)

/-- Definitional equation for `xiEnh`. -/
theorem xiEnh_def (m n r l : ℕ) (hl : l ≤ r) (i j : Fin l → StdIdx m n) :
    xiEnh R m n r l hl i j = embedLevel R m n r l hl (xi R (stdIsOdd m n) i j) := by rfl

/-- Degree-zero basis element `ξ_0` in `EnhancedSchurSuperalgebra R m n r`. -/
noncomputable def xiZero (m n r : ℕ) : EnhancedSchurSuperalgebra R m n r :=
  xiEnh R m n r 0 (Nat.zero_le r) Fin.elim0 Fin.elim0

/-- Definitional equation for `xiZero`. -/
theorem xiZero_def (m n r : ℕ) :
    xiZero R m n r = xiEnh R m n r 0 (Nat.zero_le r) Fin.elim0 Fin.elim0 := by rfl

/-- `xiZero` equals the degree-zero level unit `embedLevel R m n r 0 (Nat.zero_le r) 1`. -/
theorem xiZero_eq_embedLevel_one (m n r : ℕ) :
    xiZero R m n r = embedLevel R m n r 0 (Nat.zero_le r) 1 := by
  rw [xiZero_def, xiEnh_def]; congr 1
  apply WithConv.ext; apply SuperCoalgebra.linearMap_ext_chi; intro i j
  have hi : i = Fin.elim0 := Subsingleton.elim _ _
  have hj : j = Fin.elim0 := Subsingleton.elim _ _
  subst hi; subst hj
  rw [xi_eval_chi_self R (isOddSquareFree_self _ _), schurOne_chi]; simp

/-- Evaluation of `xiEnh` at a different level vanishes. -/
theorem enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_of_ne (m n r l : ℕ) (hl : l ≤ r)
    (i j : Fin l → StdIdx m n) {d : Fin (r + 1)} (hdl : d.1 ≠ l) (k t : Fin d.1 → StdIdx m n) :
    enhancedSchurDualEquiv R m n r (xiEnh R m n r l hl i j)
      (enhCoalgebraChi R m n r d k t) = 0 := by
  rw [enhancedSchurDualEquiv_apply_enhCoalgebraChi, xiEnh_def,
    embedLevel_apply_of_ne R m n r l hl _ hdl]; rfl

/-- Evaluation of `xiEnh` for `l ≠ 0` on `enhCoalgebraS0` vanishes. -/
theorem enhancedSchurDualEquiv_xiEnh_enhCoalgebraS0 (m n r l : ℕ) (hl : l ≤ r) (hl0 : l ≠ 0)
    (i j : Fin l → StdIdx m n) :
    enhancedSchurDualEquiv R m n r (xiEnh R m n r l hl i j) (enhCoalgebraS0 R m n r) = 0 := by
  rw [enhancedSchurDualEquiv_apply_enhCoalgebraS0, xiEnh_def,
    embedLevel_apply_of_ne R m n r l hl _ hl0.symm]; rfl

/-- Evaluation of `xiEnh` on `enhCoalgebraChi` at the same level `l` yields `orbitSign`. -/
theorem enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_same (m n r l : ℕ) (hl : l ≤ r)
    (i j k t : Fin l → StdIdx m n) :
    enhancedSchurDualEquiv R m n r (xiEnh R m n r l hl i j)
        (enhCoalgebraChi R m n r ⟨l, Nat.lt_succ_of_le hl⟩ k t) =
      (orbitSign (stdIsOdd m n) i j k t : R) := by
  rw [enhancedSchurDualEquiv_apply_enhCoalgebraChi, xiEnh_def, embedLevel_apply_self, xi_eval_chi]

/-- Evaluation of `xiEnh` on an inequivalent bimultiindex at the same level vanishes. -/
theorem enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_of_not_equiv (m n r l : ℕ) (hl : l ≤ r)
    {i j k t : Fin l → StdIdx m n} (hne : ¬ BimultiindexEquiv i j k t) :
    enhancedSchurDualEquiv R m n r (xiEnh R m n r l hl i j)
      (enhCoalgebraChi R m n r ⟨l, Nat.lt_succ_of_le hl⟩ k t) = 0 := by
  rw [enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_same, orbitSign_eq_zero_of_not_equiv hne,
    Int.cast_zero]

/-- Evaluation of `xiEnh` on its own `enhCoalgebraChi` equals `1` when `(i, j)` is
odd-square-free. -/
theorem enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_self (m n r l : ℕ) (hl : l ≤ r)
    {i j : Fin l → StdIdx m n} (hosf : IsOddSquareFree (stdIsOdd m n) i j) :
    enhancedSchurDualEquiv R m n r (xiEnh R m n r l hl i j)
      (enhCoalgebraChi R m n r ⟨l, Nat.lt_succ_of_le hl⟩ i j) = 1 := by
  rw [enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_same, orbitSign_self hosf, Int.cast_one]

/-- Evaluation of `xiZero` on `enhCoalgebraS0` equals `1`. -/
theorem enhancedSchurDualEquiv_xiZero_enhCoalgebraS0 (m n r : ℕ) :
    enhancedSchurDualEquiv R m n r (xiZero R m n r) (enhCoalgebraS0 R m n r) = 1 := by
  rw [enhancedSchurDualEquiv_apply_enhCoalgebraS0, xiZero_def, xiEnh_def, embedLevel_apply_self,
    xi_eval_chi_self R (isOddSquareFree_self _ _)]

/-- Evaluation of `xiZero` on `enhCoalgebraChi` at any positive level `d.1 ≠ 0` vanishes. -/
theorem enhancedSchurDualEquiv_xiZero_enhCoalgebraChi_of_ne_zero (m n r : ℕ)
    {d : Fin (r + 1)} (hd : d.1 ≠ 0) (i j : Fin d.1 → StdIdx m n) :
    enhancedSchurDualEquiv R m n r (xiZero R m n r) (enhCoalgebraChi R m n r d i j) = 0 := by
  rw [enhancedSchurDualEquiv_apply_enhCoalgebraChi, xiZero_def, xiEnh_def,
    embedLevel_apply_of_ne R m n r 0 (Nat.zero_le r) _ hd]; rfl

/-- Orbit-indexed `R`-basis of `EnhancedSchurSuperalgebra R m n r`. -/
noncomputable def xiEnhOrbitBasis (m n r : ℕ) :
    Module.Basis ((l : Fin (r + 1)) × OddSquareFreeOrbit l.1 (stdIsOdd m n)) R
      (EnhancedSchurSuperalgebra R m n r) :=
  let ι := (l : Fin (r + 1)) × OddSquareFreeOrbit l.1 (stdIsOdd m n)
  let eFun : (ι → R) ≃ₗ[R] EnhancedSchurSuperalgebra R m n r :=
    { toFun := fun f l ↦ schurOrbitFnEquiv R (stdIsOdd m n) (fun o ↦ f ⟨l, o⟩)
      invFun := fun φ p ↦ (schurOrbitFnEquiv R (stdIsOdd m n)).symm (φ p.1) p.2
      map_add' := fun _ _ ↦ funext fun _ ↦ (schurOrbitFnEquiv R (stdIsOdd m n)).map_add _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ (schurOrbitFnEquiv R (stdIsOdd m n)).map_smul _ _
      left_inv := fun _ ↦ funext fun ⟨_, o⟩ ↦
        congr_fun ((schurOrbitFnEquiv R (stdIsOdd m n)).symm_apply_apply _) o
      right_inv := fun φ ↦ funext fun l ↦
        (schurOrbitFnEquiv R (stdIsOdd m n)).apply_symm_apply (φ l) }
  (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).map
    ((Finsupp.linearEquivFunOnFinite R R ι).trans eFun)

/-- Evaluation of `xiEnhOrbitBasis` on a level-orbit pair `⟨l, o⟩`. -/
theorem xiEnhOrbitBasis_apply (m n r : ℕ) (l : Fin (r + 1))
    (o : OddSquareFreeOrbit l.1 (stdIsOdd m n)) :
    xiEnhOrbitBasis R m n r ⟨l, o⟩ =
      embedLevel R m n r l.1 (Nat.lt_succ_iff.mp l.2) (xiOrbit R (stdIsOdd m n) o) := by
  classical
  funext k
  change schurOrbitFnEquiv R (stdIsOdd m n)
      (fun o' ↦ Finsupp.single (⟨l, o⟩ :
        (l : Fin (r + 1)) × OddSquareFreeOrbit l.1 (stdIsOdd m n)) (1 : R) ⟨k, o'⟩) =
    embedLevel R m n r l.1 (Nat.lt_succ_iff.mp l.2) (xiOrbit R (stdIsOdd m n) o) k
  by_cases hk : k = l
  · subst hk; rw [embedLevel_apply_self]
    apply WithConv.ext; apply (SuperCoalgebra.basis R k.1 (stdIsOdd m n)).ext; intro o'
    rw [schurOrbitFnEquiv_apply, schurOfOrbitFn_basis, xiOrbit_eval_basis, Finsupp.single_apply]
    by_cases ho : o' = o
    · subst ho; simp
    · have hne : (⟨k, o⟩ : (l : Fin (r + 1)) × OddSquareFreeOrbit l.1 (stdIsOdd m n)) ≠ ⟨k, o'⟩ :=
        fun h ↦ ho (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ite_eq_right_iff.mpr (fun h ↦ (ho h).elim)]
  · rw [embedLevel_apply_of_ne R m n r l.1 (Nat.lt_succ_iff.mp l.2) _ (fun h ↦ hk (Fin.ext h))]
    have hzero : (fun o' : OddSquareFreeOrbit k.1 (stdIsOdd m n) ↦
        Finsupp.single (⟨l, o⟩ :
          (l : Fin (r + 1)) × OddSquareFreeOrbit l.1 (stdIsOdd m n)) (1 : R) ⟨k, o'⟩) = 0 := by
      funext o'; rw [Pi.zero_apply, Finsupp.single_eq_of_ne]
      intro h; exact hk (Sigma.mk.inj_iff.mp h).1
    rw [hzero, map_zero]

end EnhancedAlgebra

/-! ### Support combinatorics, supercoalgebra projection, and ambient embedding -/

section SupportCombinatorics

private theorem orderIsoOfFin_symm_mk_val {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (q : Fin l) (hmem : (I.orderIsoOfFin hI q).1 ∈ I) :
    (I.orderIsoOfFin hI).symm ⟨(I.orderIsoOfFin hI q).1, hmem⟩ = q := by
  have hsub : (⟨(I.orderIsoOfFin hI q).1, hmem⟩ : I) = I.orderIsoOfFin hI q := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

private theorem orderIsoOfFin_apply_symm_val {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    {p : Fin r} (hp : p ∈ I) :
    (I.orderIsoOfFin hI ((I.orderIsoOfFin hI).symm ⟨p, hp⟩)).1 = p := by
  rw [OrderIso.apply_symm_apply]

private theorem card_filter_upperTriPairs_orderIso {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (P : Fin r × Fin r → Prop) [DecidablePred P]
    (Q : Fin l × Fin l → Prop) [DecidablePred Q]
    (hmem : ∀ p : Fin r × Fin r, p.1 < p.2 → P p → p.1 ∈ I ∧ p.2 ∈ I)
    (hiff : ∀ q₁ q₂ : Fin l, q₁ < q₂ →
      (P ((I.orderIsoOfFin hI q₁).1, (I.orderIsoOfFin hI q₂).1) ↔ Q (q₁, q₂))) :
    ((upperTriPairs r).filter P).card = ((upperTriPairs l).filter Q).card := by
  symm
  refine Finset.card_bij
    (fun (q : Fin l × Fin l) _ ↦ ((I.orderIsoOfFin hI q.1).1, (I.orderIsoOfFin hI q.2).1))
    ?_ ?_ ?_
  · rintro ⟨q₁, q₂⟩ hq
    rw [Finset.mem_filter, mem_upperTriPairs] at hq ⊢
    exact ⟨(I.orderIsoOfFin hI).lt_iff_lt.mpr hq.1, (hiff q₁ q₂ hq.1).mpr hq.2⟩
  · rintro ⟨q₁, q₂⟩ _ ⟨q₁', q₂'⟩ _ heq
    exact Prod.ext
      ((I.orderIsoOfFin hI).injective (Subtype.ext (congr_arg Prod.fst heq)))
      ((I.orderIsoOfFin hI).injective (Subtype.ext (congr_arg Prod.snd heq)))
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_filter, mem_upperTriPairs] at hp
    obtain ⟨hp1, hp2⟩ := hmem (p₁, p₂) hp.1 hp.2
    let q₁ := (I.orderIsoOfFin hI).symm ⟨p₁, hp1⟩
    let q₂ := (I.orderIsoOfFin hI).symm ⟨p₂, hp2⟩
    have hq1 := orderIsoOfFin_apply_symm_val I hI hp1
    have hq2 := orderIsoOfFin_apply_symm_val I hI hp2
    have hqlt : q₁ < q₂ := by
      rw [← (I.orderIsoOfFin hI).lt_iff_lt, Subtype.mk_lt_mk, hq1, hq2]; exact hp.1
    refine ⟨(q₁, q₂), ?_, Prod.ext hq1 hq2⟩
    rw [Finset.mem_filter, mem_upperTriPairs]
    exact ⟨hqlt, (hiff q₁ q₂ hqlt).mp (by rw [hq1, hq2]; exact hp.2)⟩

private theorem eq_enhIndexOf_of_support_eq (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) {a : Fin r → EnhIdx m n} (ha : enhSupport m n a = I) :
    ∃ i : Fin l → StdIdx m n, a = enhIndexOf m n I hI i := by
  subst hI; subst ha; exact ⟨enhRestrict m n a, (enhIndexOf_enhSupport_enhRestrict m n a).symm⟩

private theorem sum_enhTuple_of_support_eq {M : Type*} [AddCommMonoid M] (m n : ℕ) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (f : (Fin r → EnhIdx m n) → M)
    (hzero : ∀ a : Fin r → EnhIdx m n, enhSupport m n a ≠ I → f a = 0) :
    ∑ a : Fin r → EnhIdx m n, f a = ∑ i : Fin l → StdIdx m n, f (enhIndexOf m n I hI i) := by
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun a : Fin r → EnhIdx m n ↦ enhSupport m n a = I))]
  · symm
    refine Finset.sum_nbij (enhIndexOf m n I hI)
      (fun _ _ ↦ by simp [enhSupport_enhIndexOf])
      (fun _ _ _ _ h ↦ enhIndexOf_injective m n I hI h)
      (fun a ha ↦ by
        obtain ⟨i, hi⟩ := eq_enhIndexOf_of_support_eq m n I hI (Finset.mem_filter.mp ha).2
        exact ⟨i, Finset.mem_univ i, hi.symm⟩)
      (fun _ _ ↦ rfl)
  · intro a _ hnot; exact hzero a (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))

private theorem pairIsOdd_enhIndexOf_of_mem (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) {p : Fin r} (hp : p ∈ I) :
    pairIsOdd (enhIsOdd m n vOdd) (enhIndexOf m n I hI i p, enhIndexOf m n I hI j p) =
      pairIsOdd (stdIsOdd m n)
        (i ((I.orderIsoOfFin hI).symm ⟨p, hp⟩), j ((I.orderIsoOfFin hI).symm ⟨p, hp⟩)) := by
  simp [pairIsOdd_mk, hp]

private theorem pairIsOdd_enhIndexOf_of_notMem (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) {p : Fin r} (hp : p ∉ I) :
    pairIsOdd (enhIsOdd m n vOdd) (enhIndexOf m n I hI i p, enhIndexOf m n I hI j p) = false := by
  simp [pairIsOdd_mk, hp]

private theorem alphaSign_enhIndexOf_eq_enhParityTuple (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    alphaSign
        (fun p ↦ pairIsOdd (enhIsOdd m n vOdd) (enhIndexOf m n I hI i p, enhIndexOf m n I hI j p))
        (fun p ↦ enhIsOdd m n vOdd (enhIndexOf m n I hI j p)) =
      alphaSign
        (fun p ↦ Bool.xor (enhParityTuple m n vOdd I hI i p) (enhParityTuple m n vOdd I hI j p))
        (enhParityTuple m n vOdd I hI j) := by
  congr 1
  · funext p; rw [pairIsOdd_mk, enhParityTuple_apply, enhParityTuple_apply]
  · funext p; rw [enhParityTuple_apply]

private theorem enhIndexOf_eq_enhIndexOf_iff (m n : ℕ) {r l : ℕ} (I J : Finset (Fin r))
    (hI : I.card = l) (hJ : J.card = l) (i j : Fin l → StdIdx m n) :
    enhIndexOf m n I hI i = enhIndexOf m n J hJ j ↔ I = J ∧ i = j := by
  constructor
  · intro h
    have hIJ : I = J := by simpa [enhSupport_enhIndexOf] using congr_arg (enhSupport m n) h
    subst hIJ; exact ⟨rfl, enhIndexOf_injective m n I hI h⟩
  · rintro ⟨rfl, rfl⟩; exact enhIndexOf_eq_of_eq m n rfl hI hJ i

private theorem isOddSquareFree_enhIndexOf_iff (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    IsOddSquareFree (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) ↔
      IsOddSquareFree (stdIsOdd m n) i j := by
  rw [isOddSquareFree_iff, isOddSquareFree_iff]
  constructor
  · intro h q₁ q₂ hne hi hj
    let p₁ := I.orderIsoOfFin hI q₁; let p₂ := I.orderIsoOfFin hI q₂
    have hq1 := orderIsoOfFin_symm_mk_val I hI q₁ p₁.2
    have hq2 := orderIsoOfFin_symm_mk_val I hI q₂ p₂.2
    have hres := h p₁.1 p₂.1
      (fun heq ↦ hne ((I.orderIsoOfFin hI).injective (Subtype.ext heq)))
      (by rw [enhIndexOf_apply_of_mem m n I hI i p₁.2, enhIndexOf_apply_of_mem m n I hI i p₂.2,
        hq1, hq2, hi])
      (by rw [enhIndexOf_apply_of_mem m n I hI j p₁.2, enhIndexOf_apply_of_mem m n I hI j p₂.2,
        hq1, hq2, hj])
    rwa [enhIndexOf_apply_of_mem m n I hI i p₁.2, enhIndexOf_apply_of_mem m n I hI j p₁.2,
      hq1, enhIsOdd_inclStdIdx, enhIsOdd_inclStdIdx] at hres
  · intro h p₁ p₂ hne hai hbj
    by_cases hp₁ : p₁ ∈ I
    · have hp₂ : p₂ ∈ I := by
        by_contra hnot
        rw [enhIndexOf_apply_of_mem m n I hI i hp₁,
          enhIndexOf_apply_of_notMem m n I hI i hnot] at hai
        exact inclStdIdx_ne_enhVecIdx m n _ hai
      rw [enhIndexOf_apply_of_mem m n I hI i hp₁, enhIndexOf_apply_of_mem m n I hI i hp₂] at hai
      rw [enhIndexOf_apply_of_mem m n I hI j hp₁, enhIndexOf_apply_of_mem m n I hI j hp₂] at hbj
      rw [enhIndexOf_apply_of_mem m n I hI i hp₁, enhIndexOf_apply_of_mem m n I hI j hp₁,
        enhIsOdd_inclStdIdx, enhIsOdd_inclStdIdx]
      have hqne : (I.orderIsoOfFin hI).symm ⟨p₁, hp₁⟩ ≠ (I.orderIsoOfFin hI).symm ⟨p₂, hp₂⟩ :=
        fun heq ↦ hne (congr_arg Subtype.val ((I.orderIsoOfFin hI).symm.injective heq))
      exact h _ _ hqne ((inclStdIdx m n).injective hai) ((inclStdIdx m n).injective hbj)
    · simp [hp₁]

private theorem mem_enhSupport_comp_perm_iff (m n : ℕ) {r : ℕ} (a : Fin r → EnhIdx m n)
    (π : Equiv.Perm (Fin r)) (p : Fin r) :
    p ∈ enhSupport m n (a ∘ π) ↔ π p ∈ enhSupport m n a := by simp [mem_enhSupport_iff]

private theorem enhSupport_comp_perm_eq_iff (m n : ℕ) {r : ℕ} (a b : Fin r → EnhIdx m n)
    (π : Equiv.Perm (Fin r)) :
    enhSupport m n (a ∘ π) = enhSupport m n (b ∘ π) ↔ enhSupport m n a = enhSupport m n b := by
  constructor
  · intro h; ext p; simpa [mem_enhSupport_comp_perm_iff] using Finset.ext_iff.mp h (π.symm p)
  · intro h; ext p; rw [mem_enhSupport_comp_perm_iff, mem_enhSupport_comp_perm_iff, h]

private theorem card_enhSupport_comp_perm (m n : ℕ) {r : ℕ} (a : Fin r → EnhIdx m n)
    (π : Equiv.Perm (Fin r)) :
    (enhSupport m n (a ∘ π)).card = (enhSupport m n a).card :=
  Finset.card_bij (fun p _ ↦ π p)
    (fun p hp ↦ (mem_enhSupport_comp_perm_iff m n a π p).mp hp)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun p hp ↦ ⟨π.symm p, (mem_enhSupport_comp_perm_iff m n a π _).mpr (by simpa using hp),
      by simp⟩)

private def supportPerm {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (I' : Finset (Fin r)) (hI' : I'.card = l) (π : Equiv.Perm (Fin r))
    (hπ : ∀ p : Fin r, p ∈ I' ↔ π p ∈ I) : Equiv.Perm (Fin l) where
  toFun q := (I.orderIsoOfFin hI).symm ⟨π (I'.orderIsoOfFin hI' q).1,
    (hπ _).mp (I'.orderIsoOfFin hI' q).2⟩
  invFun q := (I'.orderIsoOfFin hI').symm ⟨π.symm (I.orderIsoOfFin hI q).1,
    (hπ _).mpr (by simp)⟩
  left_inv _ := by apply (I'.orderIsoOfFin hI').injective; apply Subtype.ext; simp
  right_inv _ := by apply (I.orderIsoOfFin hI).injective; apply Subtype.ext; simp

private theorem orderIsoOfFin_supportPerm_val {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (I' : Finset (Fin r)) (hI' : I'.card = l) (π : Equiv.Perm (Fin r))
    (hπ : ∀ p : Fin r, p ∈ I' ↔ π p ∈ I) (q : Fin l) :
    (I.orderIsoOfFin hI (supportPerm I hI I' hI' π hπ q)).1 = π (I'.orderIsoOfFin hI' q).1 := by
  change ((I.orderIsoOfFin hI) ((I.orderIsoOfFin hI).symm
    ⟨π (I'.orderIsoOfFin hI' q).1, (hπ _).mp (I'.orderIsoOfFin hI' q).2⟩)).1 = _
  rw [OrderIso.apply_symm_apply]

private theorem enhIndexOf_comp_perm (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (I' : Finset (Fin r)) (hI' : I'.card = l) (π : Equiv.Perm (Fin r))
    (hπ : ∀ p : Fin r, p ∈ I' ↔ π p ∈ I) (i : Fin l → StdIdx m n) :
    enhIndexOf m n I hI i ∘ π = enhIndexOf m n I' hI' (i ∘ supportPerm I hI I' hI' π hπ) := by
  funext p
  by_cases hp : p ∈ I'
  · simp only [Function.comp_apply, enhIndexOf_apply_of_mem m n I hI i ((hπ p).mp hp),
      enhIndexOf_apply_of_mem m n I' hI' _ hp]
    congr 2; apply (I.orderIsoOfFin hI).injective; apply Subtype.ext
    rw [OrderIso.apply_symm_apply, orderIsoOfFin_supportPerm_val,
      orderIsoOfFin_apply_symm_val I' hI' hp]
  · have hπp : π p ∉ I := fun h ↦ hp ((hπ p).mpr h)
    simp [Function.comp_apply, hp, hπp]

private theorem superInvSign_enhIndexOf_comp_perm (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (I' : Finset (Fin r)) (hI' : I'.card = l)
    (π : Equiv.Perm (Fin r)) (hπ : ∀ p : Fin r, p ∈ I' ↔ π p ∈ I) (i j : Fin l → StdIdx m n) :
    superInvSign (pairIsOdd (enhIsOdd m n vOdd))
        (fun p ↦ (enhIndexOf m n I hI i p, enhIndexOf m n I hI j p)) π =
      superInvSign (pairIsOdd (stdIsOdd m n))
        (fun q ↦ (i q, j q)) (supportPerm I hI I' hI' π hπ) := by
  let σ := supportPerm I hI I' hI' π hπ
  rw [superInvSign_def, superInvSign_def, superInvCount_def, superInvCount_def,
    superInvSet_def, superInvSet_def]
  congr 1; refine card_filter_upperTriPairs_orderIso I' hI' _ _ ?_ ?_
  · rintro ⟨p₁, p₂⟩ _ hbit
    obtain ⟨_, hodd1, hodd2⟩ := superInvPairBit_eq_true.mp hbit
    refine ⟨(hπ p₁).mpr ?_, (hπ p₂).mpr ?_⟩
    · by_contra hnot
      rw [pairIsOdd_enhIndexOf_of_notMem m n vOdd I hI i j hnot] at hodd1
      exact Bool.false_ne_true hodd1
    · by_contra hnot
      rw [pairIsOdd_enhIndexOf_of_notMem m n vOdd I hI i j hnot] at hodd2
      exact Bool.false_ne_true hodd2
  · intro q₁ q₂ _
    rw [superInvPairBit_eq_true, superInvPairBit_eq_true]
    have hp1 : π (I'.orderIsoOfFin hI' q₁).1 ∈ I := (hπ _).mp (I'.orderIsoOfFin hI' q₁).2
    have hp2 : π (I'.orderIsoOfFin hI' q₂).1 ∈ I := (hπ _).mp (I'.orderIsoOfFin hI' q₂).2
    have hlt : π (I'.orderIsoOfFin hI' q₂).1 < π (I'.orderIsoOfFin hI' q₁).1 ↔ σ q₂ < σ q₁ := by
      rw [← orderIsoOfFin_supportPerm_val I hI I' hI' π hπ q₁,
        ← orderIsoOfFin_supportPerm_val I hI I' hI' π hπ q₂]
      exact (I.orderIsoOfFin hI).lt_iff_lt
    have h1 : (I.orderIsoOfFin hI).symm ⟨π (I'.orderIsoOfFin hI' q₁).1, hp1⟩ = σ q₁ := rfl
    have h2 : (I.orderIsoOfFin hI).symm ⟨π (I'.orderIsoOfFin hI' q₂).1, hp2⟩ = σ q₂ := rfl
    rw [hlt, pairIsOdd_enhIndexOf_of_mem m n vOdd I hI i j hp1,
      pairIsOdd_enhIndexOf_of_mem m n vOdd I hI i j hp2, h1, h2]

private theorem exists_perm_enhIndexOf {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (J : Finset (Fin r)) (hJ : J.card = l) (σ : Equiv.Perm (Fin l)) :
    ∃ π : Equiv.Perm (Fin r),
      (∀ p : Fin r, p ∈ J ↔ π p ∈ I) ∧
      ∀ q : Fin l, π (J.orderIsoOfFin hJ q).1 = (I.orderIsoOfFin hI (σ q)).1 := by
  let e₁ : {p : Fin r // p ∈ J} ≃ {p : Fin r // p ∈ I} :=
    ((J.orderIsoOfFin hJ).symm.toEquiv.trans σ).trans (I.orderIsoOfFin hI).toEquiv
  have hcard_compl : Fintype.card {p : Fin r // p ∉ J} = Fintype.card {p : Fin r // p ∉ I} := by
    have hJ' : Fintype.card {p : Fin r // p ∉ J} = r - J.card := by simp [Fintype.card_fin]
    have hI' : Fintype.card {p : Fin r // p ∉ I} = r - I.card := by simp [Fintype.card_fin]
    rw [hJ', hI', hJ, hI]
  obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq hcard_compl
  let π : Equiv.Perm (Fin r) :=
    ((Equiv.sumCompl (· ∈ J)).symm.trans (Equiv.sumCongr e₁ e₂)).trans (Equiv.sumCompl (· ∈ I))
  refine ⟨π, fun p ↦ ?_, fun q ↦ ?_⟩
  · by_cases hp : p ∈ J
    · have hval : π p = (e₁ ⟨p, hp⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos hp]
      rw [hval]; exact ⟨fun _ ↦ (e₁ ⟨p, hp⟩).2, fun _ ↦ hp⟩
    · have hval : π p = (e₂ ⟨p, hp⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_neg hp]
      rw [hval]; exact ⟨fun h ↦ (hp h).elim, fun h ↦ ((e₂ ⟨p, hp⟩).2 h).elim⟩
  · have hmem := (J.orderIsoOfFin hJ q).2
    have hval : π (J.orderIsoOfFin hJ q).1 = (e₁ ⟨(J.orderIsoOfFin hJ q).1, hmem⟩).1 := by
      simp [π]
    have hsub : (⟨(J.orderIsoOfFin hJ q).1, hmem⟩ : {p : Fin r // p ∈ J}) =
        J.orderIsoOfFin hJ q := Subtype.ext rfl
    rw [hval, hsub]; simp [e₁]

private theorem koszulComulSign_enhIndexOf (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i k j : Fin l → StdIdx m n) :
    koszulComulSign (enhIsOdd m n vOdd)
        (enhIndexOf m n I hI i) (enhIndexOf m n I hI k) (enhIndexOf m n I hI j) =
      koszulComulSign (stdIsOdd m n) i k j := by
  rw [koszulComulSign_def, koszulComulSign_def, koszulComulCount_def, koszulComulCount_def]
  congr 1; refine card_filter_upperTriPairs_orderIso I hI _ _ ?_ ?_
  · rintro ⟨p₁, p₂⟩ _ hbits
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hbits
    refine ⟨?_, ?_⟩
    · by_contra hnot
      rw [pairIsOdd_enhIndexOf_of_notMem m n vOdd I hI k j hnot] at h1
      exact Bool.false_ne_true h1
    · by_contra hnot
      rw [pairIsOdd_enhIndexOf_of_notMem m n vOdd I hI i k hnot] at h2
      exact Bool.false_ne_true h2
  · intro q₁ q₂ _
    rw [pairIsOdd_enhIndexOf_of_mem m n vOdd I hI k j (I.orderIsoOfFin hI q₁).2,
      pairIsOdd_enhIndexOf_of_mem m n vOdd I hI i k (I.orderIsoOfFin hI q₂).2,
      orderIsoOfFin_symm_mk_val I hI q₁ _, orderIsoOfFin_symm_mk_val I hI q₂ _]

private theorem orbitSign_enhIndexOf (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) (i j k t : Fin l → StdIdx m n) :
    orbitSign (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)
        (enhIndexOf m n J hJ k) (enhIndexOf m n J hJ t) =
      orbitSign (stdIsOdd m n) i j k t := by
  by_cases hosf : IsOddSquareFree (stdIsOdd m n) i j
  · have hosf_enh := (isOddSquareFree_enhIndexOf_iff m n vOdd I hI i j).mpr hosf
    by_cases heq : BimultiindexEquiv i j k t
    · rcases heq with ⟨σ, rfl, rfl⟩
      obtain ⟨π, hπ, hπval⟩ := exists_perm_enhIndexOf I hI J hJ σ
      have hσ_eq : supportPerm I hI J hJ π hπ = σ := by
        apply Equiv.ext; intro q; apply (I.orderIsoOfFin hI).injective; apply Subtype.ext
        rw [orderIsoOfFin_supportPerm_val, hπval]
      have ha : enhIndexOf m n I hI i ∘ π = enhIndexOf m n J hJ (i ∘ σ) := by
        rw [enhIndexOf_comp_perm m n I hI J hJ π hπ i, hσ_eq]
      have hb : enhIndexOf m n I hI j ∘ π = enhIndexOf m n J hJ (j ∘ σ) := by
        rw [enhIndexOf_comp_perm m n I hI J hJ π hπ j, hσ_eq]
      rw [← ha, ← hb, orbitSign_comp_perm hosf_enh π, orbitSign_comp_perm hosf σ,
        superInvSign_enhIndexOf_comp_perm m n vOdd I hI J hJ π hπ i j, hσ_eq]
    · have hnot : ¬ BimultiindexEquiv (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)
          (enhIndexOf m n J hJ k) (enhIndexOf m n J hJ t) := by
        rintro ⟨π, hπa, hπb⟩
        have hπ : ∀ p : Fin r, p ∈ J ↔ π p ∈ I := fun p ↦ by
          simpa [hπa, enhSupport_enhIndexOf] using
            mem_enhSupport_comp_perm_iff m n (enhIndexOf m n I hI i) π p
        refine heq ⟨supportPerm I hI J hJ π hπ, ?_, ?_⟩
        · exact enhIndexOf_injective m n J hJ (by rw [← enhIndexOf_comp_perm m n I hI J hJ π hπ i,
            hπa])
        · exact enhIndexOf_injective m n J hJ (by rw [← enhIndexOf_comp_perm m n I hI J hJ π hπ j,
            hπb])
      rw [orbitSign_eq_zero_of_not_equiv hnot, orbitSign_eq_zero_of_not_equiv heq]
  · have hosf_enh : ¬ IsOddSquareFree (enhIsOdd m n vOdd)
        (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) :=
      fun h ↦ hosf ((isOddSquareFree_enhIndexOf_iff m n vOdd I hI i j).mp h)
    rw [orbitSign_eq_zero_of_not_isOddSquareFree hosf_enh,
      orbitSign_eq_zero_of_not_isOddSquareFree hosf]

private theorem alphaSign_enhParityTuple_prefixFinset (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (s t : Fin l → StdIdx m n) :
    alphaSign
        (fun p ↦ Bool.xor
          (enhParityTuple m n vOdd (prefixFinset r l) (card_prefixFinset hl) s p)
          (enhParityTuple m n vOdd (prefixFinset r l) (card_prefixFinset hl) t p))
        (enhParityTuple m n vOdd (prefixFinset r l) (card_prefixFinset hl) t) =
      alphaSign (fun q ↦ pairIsOdd (stdIsOdd m n) (s q, t q)) (fun q ↦ stdIsOdd m n (t q)) := by
  let I := prefixFinset r l; let hI := card_prefixFinset hl
  rw [alphaSign_def, alphaSign_def, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1; refine card_filter_upperTriPairs_orderIso I hI _ _ ?_ ?_
  · rintro ⟨p₁, p₂⟩ hplt hbits
    have hbit2 := ((Bool.and_eq_true _ _).mp hbits).1
    have hp2 : p₂ ∈ I := by
      by_contra hnot
      rw [enhParityTuple_apply_of_notMem m n vOdd I hI s hnot,
        enhParityTuple_apply_of_notMem m n vOdd I hI t hnot, Bool.xor_self] at hbit2
      exact Bool.false_ne_true hbit2
    have hp1 : p₁ ∈ I :=
      (mem_prefixFinset_iff r l p₁).mpr (lt_trans hplt ((mem_prefixFinset_iff r l p₂).mp hp2))
    exact ⟨hp1, hp2⟩
  · intro q₁ q₂ _
    rw [enhParityTuple_apply_of_mem m n vOdd I hI s (I.orderIsoOfFin hI q₂).2,
      enhParityTuple_apply_of_mem m n vOdd I hI t (I.orderIsoOfFin hI q₂).2,
      enhParityTuple_apply_of_mem m n vOdd I hI t (I.orderIsoOfFin hI q₁).2,
      orderIsoOfFin_symm_mk_val I hI q₁ _, orderIsoOfFin_symm_mk_val I hI q₂ _, pairIsOdd_mk]

end SupportCombinatorics

section AmbientEmbedding

variable (R : Type*) [CommRing R]

private noncomputable def coalgebraProjPair (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (ab : (Fin r → EnhIdx m n) × (Fin r → EnhIdx m n)) : EnhancedCoalgebra R m n r :=
  if h : enhSupport m n ab.1 = enhSupport m n ab.2 then
    normalOrderSign (enhIsOdd m n vOdd) ab.1 ab.2 •
      enhCoalgebraChi R m n r
        ⟨(enhSupport m n ab.1).card, Nat.lt_succ_of_le (card_enhSupport_le m n ab.1)⟩
        (enhRestrict m n ab.1)
        (fun k ↦ enhRestrict m n ab.2 (Fin.cast (congr_arg Finset.card h) k))
  else 0

private theorem coalgebraProjPair_enhIndexOf (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    coalgebraProjPair R m n vOdd (enhIndexOf m n I hI i, enhIndexOf m n I hI j) =
      normalOrderSign (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) •
        enhCoalgebraChi R m n r
          ⟨l, Nat.lt_succ_of_le (hI ▸ I.card_le_univ.trans_eq (Fintype.card_fin r))⟩ i j := by
  have hsupp : enhSupport m n (enhIndexOf m n I hI i) = enhSupport m n (enhIndexOf m n I hI j) :=
    by rw [enhSupport_enhIndexOf, enhSupport_enhIndexOf]
  rw [coalgebraProjPair, dite_eq_left_of_eq_true (eq_true hsupp)]
  congr 1
  have hl : (enhSupport m n (enhIndexOf m n I hI i)).card = l := by rw [enhSupport_enhIndexOf, hI]
  have hgen : ∀ (d : ℕ) (hd : d = l) (hdle : d ≤ r) (u v : Fin d → StdIdx m n)
      (hu : ∀ k, u k = i (Fin.cast hd k)) (hv : ∀ k, v k = j (Fin.cast hd k)),
      enhCoalgebraChi R m n r ⟨d, Nat.lt_succ_of_le hdle⟩ u v =
        enhCoalgebraChi R m n r
          ⟨l, Nat.lt_succ_of_le (hI ▸ I.card_le_univ.trans_eq (Fintype.card_fin r))⟩ i j := by
    intro d hd _ u v hu hv; subst hd
    have hu' : u = i := funext fun k ↦ by simpa using hu k
    have hv' : v = j := funext fun k ↦ by simpa using hv k
    subst hu'; subst hv'; rfl
  exact hgen _ hl (card_enhSupport_le m n _) _ _
    (fun k ↦ enhRestrict_enhIndexOf m n I hI i k) (fun k ↦ by rw [enhRestrict_enhIndexOf]; rfl)

private theorem coalgebraProjPair_comp_perm (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (a b : Fin r → EnhIdx m n) (π : Equiv.Perm (Fin r)) :
    coalgebraProjPair R m n vOdd (a ∘ π, b ∘ π) = coalgebraProjPair R m n vOdd (a, b) := by
  by_cases hsupp : enhSupport m n a = enhSupport m n b
  · let I := enhSupport m n a; let I' := enhSupport m n (a ∘ π)
    have hI' : I'.card = I.card := card_enhSupport_comp_perm m n a π
    have hπ : ∀ p : Fin r, p ∈ I' ↔ π p ∈ I := mem_enhSupport_comp_perm_iff m n a π
    obtain ⟨i, ha⟩ := eq_enhIndexOf_of_support_eq m n I rfl rfl
    obtain ⟨j, hb⟩ := eq_enhIndexOf_of_support_eq m n I rfl hsupp.symm
    let σ := supportPerm I rfl I' hI' π hπ
    have haπ : a ∘ π = enhIndexOf m n I' hI' (i ∘ σ) := by
      rw [ha, enhIndexOf_comp_perm m n I rfl I' hI' π hπ i]
    have hbπ : b ∘ π = enhIndexOf m n I' hI' (j ∘ σ) := by
      rw [hb, enhIndexOf_comp_perm m n I rfl I' hI' π hπ j]
    rw [haπ, hbπ, coalgebraProjPair_enhIndexOf, ha, hb, coalgebraProjPair_enhIndexOf]
    by_cases hosf : IsOddSquareFree (stdIsOdd m n) i j
    · have hosf_enh := (isOddSquareFree_enhIndexOf_iff m n vOdd I rfl i j).mpr hosf
      rw [← enhIndexOf_comp_perm m n I rfl I' hI' π hπ i,
        ← enhIndexOf_comp_perm m n I rfl I' hI' π hπ j,
        normalOrderSign_comp_perm hosf_enh π,
        superInvSign_enhIndexOf_comp_perm m n vOdd I rfl I' hI' π hπ i j]
      have hchi : enhCoalgebraChi R m n r
            ⟨I.card, Nat.lt_succ_of_le (hI' ▸ I'.card_le_univ.trans_eq (Fintype.card_fin r))⟩
            (i ∘ σ) (j ∘ σ) =
          superInvSign (pairIsOdd (stdIsOdd m n)) (fun q ↦ (i q, j q)) σ •
            enhCoalgebraChi R m n r
              ⟨I.card, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin r))⟩ i j := by
        rw [enhCoalgebraChi_def, enhCoalgebraChi_def, chi_comp_perm]
        funext k
        by_cases hk : k =
            ⟨I.card, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin r))⟩
        · subst hk; simp
        · simp [hk]
      rw [hchi, smul_smul, mul_assoc, mul_comm (normalOrderSign _ _ _),
        ← mul_assoc, superInvSign_mul_self, one_mul]
    · have hosfσ : ¬ IsOddSquareFree (stdIsOdd m n) (i ∘ σ) (j ∘ σ) :=
        fun h ↦ hosf ((isOddSquareFree_comp_perm σ).mp h)
      rw [enhCoalgebraChi_def, enhCoalgebraChi_def,
        chi_eq_zero_of_not_isOddSquareFree R hosfσ, chi_eq_zero_of_not_isOddSquareFree R hosf,
        Pi.single_zero, smul_zero, smul_zero]
  · have hsupp' : enhSupport m n (a ∘ π) ≠ enhSupport m n (b ∘ π) :=
      fun h ↦ hsupp ((enhSupport_comp_perm_eq_iff m n a b π).mp h)
    rw [coalgebraProjPair, coalgebraProjPair,
      dite_eq_right_iff.mpr (fun h ↦ (hsupp' h).elim),
      dite_eq_right_iff.mpr (fun h ↦ (hsupp h).elim)]

/-- Canonical `R`-linear supercoalgebra projection from the ambient supercoalgebra on `EnhIdx m n`
onto `EnhancedCoalgebra R m n r`. -/
noncomputable def coalgebraProj (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    SuperCoalgebra R (enhIsOdd m n vOdd) r →ₗ[R] EnhancedCoalgebra R m n r :=
  SuperCoalgebra.liftOrbit R (enhIsOdd m n vOdd) fun o ↦
    Quotient.lift (coalgebraProjPair R m n vOdd)
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨π, h₁, h₂⟩ ↦ by
        dsimp only at h₁ h₂ ⊢; subst h₁; subst h₂
        exact (coalgebraProjPair_comp_perm R m n vOdd a₁ b₁ π).symm) o.1

/-- `coalgebraProj` sends `chi` on matching-support enhanced tuples to `enhCoalgebraChi`. -/
@[simp] theorem coalgebraProj_chi_enhIndexOf (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    coalgebraProj R m n vOdd r
        (chi R (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)) =
      enhCoalgebraChi R m n r
        ⟨l, Nat.lt_succ_of_le (hI ▸ I.card_le_univ.trans_eq (Fintype.card_fin r))⟩ i j := by
  by_cases hosf : IsOddSquareFree (stdIsOdd m n) i j
  · have hosf_enh := (isOddSquareFree_enhIndexOf_iff m n vOdd I hI i j).mpr hosf
    rw [chi_def, map_zsmul, barChi_of_isOddSquareFree R hosf_enh]
    change normalOrderSign (enhIsOdd m n vOdd) _ _ •
      SuperCoalgebra.liftOrbit R (enhIsOdd m n vOdd) _
        ⟨Finsupp.single (oddSquareFreeOrbitMk _ _ hosf_enh) 1⟩ = _
    rw [SuperCoalgebra.liftOrbit_single, one_smul]
    change normalOrderSign (enhIsOdd m n vOdd) _ _ • coalgebraProjPair R m n vOdd _ = _
    rw [coalgebraProjPair_enhIndexOf, smul_smul, normalOrderSign_mul_self, one_smul]
  · have hosf_enh : ¬ IsOddSquareFree (enhIsOdd m n vOdd)
        (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) :=
      fun h ↦ hosf ((isOddSquareFree_enhIndexOf_iff m n vOdd I hI i j).mp h)
    rw [chi_eq_zero_of_not_isOddSquareFree R hosf_enh, map_zero, enhCoalgebraChi_def,
      chi_eq_zero_of_not_isOddSquareFree R hosf, Pi.single_zero]

/-- `coalgebraProj` annihilates `chi a b` whenever `a` and `b` have distinct supports. -/
theorem coalgebraProj_chi_of_ne_support (m n : ℕ) (vOdd : Bool) {r : ℕ}
    {a b : Fin r → EnhIdx m n} (hne : enhSupport m n a ≠ enhSupport m n b) :
    coalgebraProj R m n vOdd r (chi R (enhIsOdd m n vOdd) a b) = 0 := by
  by_cases hosf : IsOddSquareFree (enhIsOdd m n vOdd) a b
  · rw [chi_def, map_zsmul, barChi_of_isOddSquareFree R hosf]
    change normalOrderSign (enhIsOdd m n vOdd) a b •
      SuperCoalgebra.liftOrbit R (enhIsOdd m n vOdd) _
        ⟨Finsupp.single (oddSquareFreeOrbitMk _ _ hosf) 1⟩ = 0
    rw [SuperCoalgebra.liftOrbit_single, one_smul]
    change normalOrderSign (enhIsOdd m n vOdd) a b • coalgebraProjPair R m n vOdd (a, b) = 0
    rw [coalgebraProjPair, dite_eq_right_iff.mpr (fun h ↦ (hne h).elim), smul_zero]
  · rw [chi_eq_zero_of_not_isOddSquareFree R hosf, map_zero]

private noncomputable def embedAmbientFun (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) : SchurSuperalgebra R (enhIsOdd m n vOdd) r :=
  WithConv.toConv ((enhancedSchurDualEquiv R m n r φ).comp (coalgebraProj R m n vOdd r))

private theorem embedAmbientFun_one (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    embedAmbientFun R m n vOdd r 1 = 1 := by
  apply WithConv.ext; apply SuperCoalgebra.linearMap_ext_chi; intro a b
  rw [schurOne_chi]
  change enhancedSchurDualEquiv R m n r 1 (coalgebraProj R m n vOdd r _) = _
  by_cases hsupp : enhSupport m n a = enhSupport m n b
  · let I := enhSupport m n a
    obtain ⟨i, ha⟩ := eq_enhIndexOf_of_support_eq m n I rfl rfl
    obtain ⟨j, hb⟩ := eq_enhIndexOf_of_support_eq m n I rfl hsupp.symm
    rw [ha, hb, coalgebraProj_chi_enhIndexOf, enhancedSchurDualEquiv_apply_enhCoalgebraChi,
      Pi.one_apply, schurOne_chi]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : enhIndexOf m n I rfl i ≠ enhIndexOf m n I rfl j :=
        fun h ↦ hij (enhIndexOf_injective m n I rfl h)
      simp [hij, hne]
  · rw [coalgebraProj_chi_of_ne_support R m n vOdd hsupp, map_zero]
    have hab : a ≠ b := fun h ↦ hsupp (congr_arg (enhSupport m n) h)
    simp [hab]

/-- Canonical unital `R`-algebra embedding of `EnhancedSchurSuperalgebra R m n r` into the ambient
Schur superalgebra `SchurSuperalgebra R (enhIsOdd m n vOdd) r`, dual to `coalgebraProj`. -/
noncomputable def embedAmbient (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    EnhancedSchurSuperalgebra R m n r →ₐ[R] SchurSuperalgebra R (enhIsOdd m n vOdd) r where
  toFun := embedAmbientFun R m n vOdd r
  map_one' := embedAmbientFun_one R m n vOdd r
  map_mul' φ ψ := by
    apply WithConv.ext; apply SuperCoalgebra.linearMap_ext_chi; intro a b
    rw [schurMul_chi]
    change enhancedSchurDualEquiv R m n r (φ * ψ) (coalgebraProj R m n vOdd r _) =
      ∑ c, _ • (enhancedSchurDualEquiv R m n r φ (coalgebraProj R m n vOdd r _) *
        enhancedSchurDualEquiv R m n r ψ (coalgebraProj R m n vOdd r _))
    by_cases hsupp : enhSupport m n a = enhSupport m n b
    · let I := enhSupport m n a
      obtain ⟨i, ha⟩ := eq_enhIndexOf_of_support_eq m n I rfl rfl
      obtain ⟨j, hb⟩ := eq_enhIndexOf_of_support_eq m n I rfl hsupp.symm
      rw [ha, hb, coalgebraProj_chi_enhIndexOf, enhancedSchurDualEquiv_apply_enhCoalgebraChi,
        Pi.mul_apply, schurMul_chi]
      symm
      rw [sum_enhTuple_of_support_eq m n I rfl _ (fun c hc ↦ by
        rw [coalgebraProj_chi_of_ne_support R m n vOdd
          (by rw [enhSupport_enhIndexOf]; exact hc.symm), map_zero, zero_mul, smul_zero])]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [koszulComulSign_enhIndexOf, coalgebraProj_chi_enhIndexOf, coalgebraProj_chi_enhIndexOf,
        enhancedSchurDualEquiv_apply_enhCoalgebraChi,
        enhancedSchurDualEquiv_apply_enhCoalgebraChi]
    · rw [coalgebraProj_chi_of_ne_support R m n vOdd hsupp, map_zero]
      symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : enhSupport m n a = enhSupport m n c
      · rw [coalgebraProj_chi_of_ne_support R m n vOdd (fun h ↦ hsupp (hac.trans h)),
          map_zero, mul_zero, smul_zero]
      · rw [coalgebraProj_chi_of_ne_support R m n vOdd hac, map_zero, zero_mul, smul_zero]
  map_zero' := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    change enhancedSchurDualEquiv R m n r 0 (coalgebraProj R m n vOdd r x) = 0; simp
  map_add' φ ψ := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    change enhancedSchurDualEquiv R m n r (φ + ψ) (coalgebraProj R m n vOdd r x) =
      enhancedSchurDualEquiv R m n r φ (coalgebraProj R m n vOdd r x) +
      enhancedSchurDualEquiv R m n r ψ (coalgebraProj R m n vOdd r x); simp
  commutes' c := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    change enhancedSchurDualEquiv R m n r (algebraMap R _ c) (coalgebraProj R m n vOdd r x) =
      (algebraMap R _ c : SchurSuperalgebra R (enhIsOdd m n vOdd) r).ofConv x
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      WithConv.ofConv_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    exact LinearMap.congr_fun (congr_arg WithConv.ofConv (embedAmbientFun_one R m n vOdd r)) x

/-- Evaluation of `embedAmbient` on `chi` of matching-support enhanced tuples. -/
@[simp] theorem embedAmbient_eval_chi_enhIndexOf (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) (I : Finset (Fin r)) (hI : I.card = l)
    (i j : Fin l → StdIdx m n) :
    (embedAmbient R m n vOdd r φ).ofConv
        (chi R (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)) =
      (φ ⟨l, Nat.lt_succ_of_le (hI ▸ I.card_le_univ.trans_eq (Fintype.card_fin r))⟩).ofConv
        (chi R (stdIsOdd m n) i j) := by
  change enhancedSchurDualEquiv R m n r φ (coalgebraProj R m n vOdd r _) = _
  rw [coalgebraProj_chi_enhIndexOf, enhancedSchurDualEquiv_apply_enhCoalgebraChi]

/-- Evaluation of `embedAmbient` on `chi a b` with distinct supports vanishes. -/
theorem embedAmbient_eval_chi_of_ne_support (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) {a b : Fin r → EnhIdx m n}
    (hne : enhSupport m n a ≠ enhSupport m n b) :
    (embedAmbient R m n vOdd r φ).ofConv (chi R (enhIsOdd m n vOdd) a b) = 0 := by
  change enhancedSchurDualEquiv R m n r φ (coalgebraProj R m n vOdd r _) = 0
  rw [coalgebraProj_chi_of_ne_support R m n vOdd hne, map_zero]

/-- The ambient embedding `embedAmbient` is injective. -/
theorem embedAmbient_injective (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    Function.Injective (embedAmbient R m n vOdd r) := by
  intro φ ψ h; funext l
  apply WithConv.ext; apply SuperCoalgebra.linearMap_ext_chi; intro i j
  have hl : l.1 ≤ r := Nat.lt_succ_iff.mp l.2
  have hev := LinearMap.congr_fun (congr_arg WithConv.ofConv h)
    (chi R (enhIsOdd m n vOdd)
      (enhIndexOf m n (prefixFinset r l.1) (card_prefixFinset hl) i)
      (enhIndexOf m n (prefixFinset r l.1) (card_prefixFinset hl) j))
  simpa only [embedAmbient_eval_chi_enhIndexOf] using hev

/-- Image of `xiEnh` under `embedAmbient` via any support subset `I` of cardinality `l`. -/
theorem embedAmbient_xiEnh_of_card (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    embedAmbient R m n vOdd r (xiEnh R m n r l hl i j) =
      xi R (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) := by
  apply WithConv.ext; apply SuperCoalgebra.linearMap_ext_chi; intro a b
  rw [xi_eval_chi]
  by_cases hsupp : enhSupport m n a = enhSupport m n b
  · let J := enhSupport m n a
    by_cases hJ : J.card = l
    · obtain ⟨k, ha⟩ := eq_enhIndexOf_of_support_eq m n J hJ rfl
      obtain ⟨t, hb⟩ := eq_enhIndexOf_of_support_eq m n J hJ hsupp.symm
      rw [ha, hb, embedAmbient_eval_chi_enhIndexOf, xiEnh_def, embedLevel_apply_self,
        xi_eval_chi, orbitSign_enhIndexOf]
    · obtain ⟨k, ha⟩ := eq_enhIndexOf_of_support_eq m n J rfl rfl
      obtain ⟨t, hb⟩ := eq_enhIndexOf_of_support_eq m n J rfl hsupp.symm
      rw [ha, hb, embedAmbient_eval_chi_enhIndexOf, xiEnh_def,
        embedLevel_apply_of_ne R m n r l hl _ hJ]
      have hnot : ¬ BimultiindexEquiv (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)
          (enhIndexOf m n J rfl k) (enhIndexOf m n J rfl t) := by
        rintro ⟨π, hπa, _⟩
        have hcard := card_enhSupport_comp_perm m n (enhIndexOf m n I hI i) π
        rw [hπa, enhSupport_enhIndexOf, enhSupport_enhIndexOf, hI] at hcard
        exact hJ hcard
      rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero]; rfl
  · rw [embedAmbient_eval_chi_of_ne_support R m n vOdd _ hsupp]
    have hnot : ¬ BimultiindexEquiv (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) a b := by
      rintro ⟨π, rfl, rfl⟩
      exact hsupp ((enhSupport_comp_perm_eq_iff m n _ _ π).mpr (by simp [enhSupport_enhIndexOf]))
    rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero]

/-- Image of `xiEnh` under `embedAmbient` at the canonical prefix support `prefixFinset r l`. -/
theorem embedAmbient_xiEnh (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i j : Fin l → StdIdx m n) :
    embedAmbient R m n vOdd r (xiEnh R m n r l hl i j) =
      xi R (enhIsOdd m n vOdd)
        (enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) i)
        (enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) j) :=
  embedAmbient_xiEnh_of_card R m n vOdd hl (prefixFinset r l) (card_prefixFinset hl) i j

/-- Image of `xiZero` under `embedAmbient` is the ambient basis element on the constant `v`-tuple.
-/
theorem embedAmbient_xiZero (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    embedAmbient R m n vOdd r (xiZero R m n r) =
      xi R (enhIsOdd m n vOdd) (fun _ : Fin r ↦ enhVecIdx m n) (fun _ ↦ enhVecIdx m n) := by
  have hempty : enhIndexOf m n (∅ : Finset (Fin r)) Finset.card_empty Fin.elim0 =
      fun _ : Fin r ↦ enhVecIdx m n := funext fun _ ↦ by simp
  rw [xiZero_def,
    embedAmbient_xiEnh_of_card R m n vOdd (Nat.zero_le r) ∅ Finset.card_empty, hempty]

end AmbientEmbedding

/-! ### Enhanced tensor representation, signed matrix units, and level compatibility -/

section EnhancedTensorRep

variable (R : Type*) [CommRing R]

/-- Enhanced tensor-space representation `ρ_r : S'(m|n, r) →ₐ[R] End_R(\underline{V}^{\otimes r})`
obtained by restricting the ambient tensor representation along `embedAmbient`. -/
noncomputable def enhTensorRep (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    EnhancedSchurSuperalgebra R m n r →ₐ[R] Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  (tensorRep R (enhIsOdd m n vOdd) r).comp (embedAmbient R m n vOdd r)

/-- Evaluation formula for `enhTensorRep`. -/
theorem enhTensorRep_apply (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) :
    enhTensorRep R m n vOdd r φ =
      tensorRep R (enhIsOdd m n vOdd) r (embedAmbient R m n vOdd r φ) := by rfl

/-- Signed enhanced matrix unit `e_{i, j, I}` on `\underline{V}^{\otimes r}`. -/
noncomputable def enhMatrixUnit (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i j : Fin l → StdIdx m n) :
    Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  tensorMatrixUnit R (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j)

/-- Definitional equation for `enhMatrixUnit`. -/
theorem enhMatrixUnit_def (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i j : Fin l → StdIdx m n) :
    enhMatrixUnit R m n vOdd I hI i j =
      tensorMatrixUnit R (enhIsOdd m n vOdd) (enhIndexOf m n I hI i) (enhIndexOf m n I hI j) := by
  rfl

/-- Signed degree-zero enhanced matrix unit `(e')^{\otimes r}` on `\underline{V}^{\otimes r}`. -/
noncomputable def enhMatrixUnitZero (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  tensorMatrixUnit R (enhIsOdd m n vOdd) (fun _ : Fin r ↦ enhVecIdx m n) (fun _ ↦ enhVecIdx m n)

/-- Definitional equation for `enhMatrixUnitZero`. -/
theorem enhMatrixUnitZero_def (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    enhMatrixUnitZero R m n vOdd r =
      tensorMatrixUnit R (enhIsOdd m n vOdd)
        (fun _ : Fin r ↦ enhVecIdx m n) (fun _ ↦ enhVecIdx m n) := by rfl

/-- Action of `enhMatrixUnit` on an enhanced basis vector of the same support cardinality. -/
theorem enhMatrixUnit_apply_enhBasisVec (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) (i j k : Fin l → StdIdx m n) :
    enhMatrixUnit R m n vOdd I hI i j (enhBasisVec R m n J hJ k) =
      if I = J ∧ j = k then
        (alphaSign
          (fun p ↦ Bool.xor (enhParityTuple m n vOdd I hI i p)
            (enhParityTuple m n vOdd I hI j p))
          (enhParityTuple m n vOdd I hI j) : R) •
          enhBasisVec R m n I hI i
      else 0 := by
  rw [enhMatrixUnit_def, enhBasisVec_eq_tensorBasis, tensorMatrixUnit_apply_basis,
    enhBasisVec_eq_tensorBasis]
  have hiff := enhIndexOf_eq_enhIndexOf_iff m n I J hI hJ j k
  by_cases h : I = J ∧ j = k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), alphaSign_enhIndexOf_eq_enhParityTuple]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- `enhMatrixUnit` annihilates enhanced basis vectors of a different support cardinality. -/
theorem enhMatrixUnit_apply_enhBasisVec_of_ne_card (m n : ℕ) (vOdd : Bool) {r l d : ℕ}
    (hld : l ≠ d) (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = d)
    (i j : Fin l → StdIdx m n) (k : Fin d → StdIdx m n) :
    enhMatrixUnit R m n vOdd I hI i j (enhBasisVec R m n J hJ k) = 0 := by
  rw [enhMatrixUnit_def, enhBasisVec_eq_tensorBasis, tensorMatrixUnit_apply_basis]
  have hne : enhIndexOf m n I hI j ≠ enhIndexOf m n J hJ k := fun h ↦ by
    have hIJ : I = J := by simpa [enhSupport_enhIndexOf] using congr_arg (enhSupport m n) h
    exact hld (hI.symm.trans (hIJ ▸ hJ))
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- Signed composition formula for enhanced matrix units of the same support cardinality. -/
theorem enhMatrixUnit_mul (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I J : Finset (Fin r))
    (hI : I.card = l) (hJ : J.card = l) (i j k t : Fin l → StdIdx m n) :
    enhMatrixUnit R m n vOdd I hI i j * enhMatrixUnit R m n vOdd J hJ k t =
      if I = J ∧ j = k then
        (alphaSign
          (fun q ↦ pairIsOdd (stdIsOdd m n) (i q, j q))
          (fun q ↦ pairIsOdd (stdIsOdd m n) (k q, t q)) : R) •
          enhMatrixUnit R m n vOdd I hI i t
      else 0 := by
  rw [enhMatrixUnit_def, enhMatrixUnit_def, tensorMatrixUnit_mul]
  have hiff := enhIndexOf_eq_enhIndexOf_iff m n I J hI hJ j k
  by_cases h : I = J ∧ j = k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    rcases h with ⟨rfl, rfl⟩
    rw [enhIndexOf_eq_of_eq m n rfl hJ hI j, enhIndexOf_eq_of_eq m n rfl hJ hI t,
      alphaSign_eq_koszulComulSign, koszulComulSign_enhIndexOf,
      ← alphaSign_eq_koszulComulSign, enhMatrixUnit_def]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Action of an embedded level-`l` element on an enhanced basis vector of support size `l`. -/
theorem enhTensorRep_embedLevel_apply_enhBasisVec_same (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (I : Finset (Fin r)) (hI : I.card = l)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) (t : Fin l → StdIdx m n) :
    enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) (enhBasisVec R m n I hI t) =
      ∑ s : Fin l → StdIdx m n,
        (φ.ofConv (chi R (stdIsOdd m n) s t) *
          (alphaSign
            (fun p ↦ Bool.xor (enhParityTuple m n vOdd I hI s p)
              (enhParityTuple m n vOdd I hI t p))
            (enhParityTuple m n vOdd I hI t) : R)) •
          enhBasisVec R m n I hI s := by
  rw [enhTensorRep_apply, enhBasisVec_eq_tensorBasis, tensorRep_apply_basis,
    sum_enhTuple_of_support_eq m n I hI _ (fun a ha ↦ by
      rw [embedAmbient_eval_chi_of_ne_support R m n vOdd _
        (by rw [enhSupport_enhIndexOf]; exact ha), zero_mul, zero_smul])]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [embedAmbient_eval_chi_enhIndexOf, embedLevel_apply_self, enhBasisVec_eq_tensorBasis,
    alphaSign_enhIndexOf_eq_enhParityTuple]

/-- An embedded level-`k` element annihilates enhanced basis vectors of support size `l ≠ k`. -/
theorem enhTensorRep_embedLevel_apply_enhBasisVec_of_ne (m n : ℕ) (vOdd : Bool) {r k l : ℕ}
    (hk : k ≤ r) (hkl : k ≠ l) (I : Finset (Fin r)) (hI : I.card = l)
    (φ : SchurSuperalgebra R (stdIsOdd m n) k) (t : Fin l → StdIdx m n) :
    enhTensorRep R m n vOdd r (embedLevel R m n r k hk φ) (enhBasisVec R m n I hI t) = 0 := by
  rw [enhTensorRep_apply, enhBasisVec_eq_tensorBasis, tensorRep_apply_basis]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : enhSupport m n a = I
  · obtain ⟨s, rfl⟩ := eq_enhIndexOf_of_support_eq m n I hI ha
    rw [embedAmbient_eval_chi_enhIndexOf, embedLevel_apply_of_ne R m n r k hk φ hkl.symm]
    change (0 * _) • _ = 0; rw [zero_mul, zero_smul]
  · rw [embedAmbient_eval_chi_of_ne_support R m n vOdd _
      (by rw [enhSupport_enhIndexOf]; exact ha), zero_mul, zero_smul]

/-- Explicit action of `enhTensorRep` on `xiEnh` applied to any enhanced basis vector `v_{t, I}`.
-/
theorem enhTensorRep_xiEnh_apply_enhBasisVec (m n : ℕ) (vOdd : Bool) {r k l : ℕ} (hk : k ≤ r)
    (I : Finset (Fin r)) (hI : I.card = l) (i j : Fin k → StdIdx m n) (t : Fin l → StdIdx m n) :
    enhTensorRep R m n vOdd r (xiEnh R m n r k hk i j) (enhBasisVec R m n I hI t) =
      if hkl : k = l then
        ∑ s : Fin l → StdIdx m n,
          ((orbitSign (stdIsOdd m n) (i ∘ Fin.cast hkl.symm) (j ∘ Fin.cast hkl.symm) s t : R) *
            (alphaSign
              (fun p ↦ Bool.xor (enhParityTuple m n vOdd I hI s p)
                (enhParityTuple m n vOdd I hI t p))
              (enhParityTuple m n vOdd I hI t) : R)) •
            enhBasisVec R m n I hI s
      else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [dite_eq_left_of_eq_true (eq_true rfl), xiEnh_def,
      enhTensorRep_embedLevel_apply_enhBasisVec_same]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [xi_eval_chi]; rfl
  · rw [dite_eq_right_iff.mpr (fun h ↦ (hkl h).elim), xiEnh_def]
    exact enhTensorRep_embedLevel_apply_enhBasisVec_of_ne R m n vOdd hk hkl I hI _ t

/-- On the prefix subspace `enhSubspaceI R m n r (prefixFinset r l)`, the embedded level-`l`
action agrees with the standard `S(m|n, l)` action via `enhSubspacePrefixEquiv`. -/
theorem enhTensorRep_embedLevel_apply_prefix (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) (x : TensorPower R l (StdIdx m n → R)) :
    enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) (enhSubspacePrefixEquiv R m n hl x) =
      enhSubspacePrefixEquiv R m n hl (tensorRep R (stdIsOdd m n) l φ x) := by
  let emb : TensorPower R l (StdIdx m n → R) →ₗ[R] TensorPower R r (EnhIdx m n → R) :=
    (enhSubspaceI R m n r (prefixFinset r l)).subtype.comp
      (enhSubspacePrefixEquiv R m n hl).toLinearMap
  have hlin : (enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ)).comp emb =
      emb.comp (tensorRep R (stdIsOdd m n) l φ) := by
    apply (stdTensorBasis R m n l).ext; intro t
    change enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ)
        (enhSubspacePrefixEquiv R m n hl (stdTensorBasis R m n l t)) =
      emb (tensorRep R (stdIsOdd m n) l φ (stdTensorBasis R m n l t))
    rw [enhSubspacePrefixEquiv_stdTensorBasis, enhTensorRep_embedLevel_apply_enhBasisVec_same,
      stdTensorBasis_eq_tensorBasis, tensorRep_apply_basis, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, ← stdTensorBasis_eq_tensorBasis,
      alphaSign_enhParityTuple_prefixFinset m n vOdd hl s t]
    change _ = _ • (enhSubspacePrefixEquiv R m n hl (stdTensorBasis R m n l s) :
      TensorPower R r (EnhIdx m n → R))
    rw [enhSubspacePrefixEquiv_stdTensorBasis]
  exact LinearMap.congr_fun hlin x

/-- Action of `enhTensorRep` on `xiEnh` at a prefix enhanced basis vector agrees with the standard
`S(m|n, l)` action transported by `enhSubspacePrefixEquiv`. -/
theorem enhTensorRep_xiEnh_apply_prefix (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i j t : Fin l → StdIdx m n) :
    enhTensorRep R m n vOdd r (xiEnh R m n r l hl i j)
        (enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) t) =
      enhSubspacePrefixEquiv R m n hl
        (tensorRep R (stdIsOdd m n) l (xi R (stdIsOdd m n) i j) (stdTensorBasis R m n l t)) := by
  rw [← enhSubspacePrefixEquiv_stdTensorBasis R m n hl t, xiEnh_def]
  exact enhTensorRep_embedLevel_apply_prefix R m n vOdd hl (xi R (stdIsOdd m n) i j)
    (stdTensorBasis R m n l t)

/-- Every element of `EnhancedSchurSuperalgebra R m n r` preserves every support subspace
`enhSubspaceI R m n r I`. -/
theorem enhTensorRep_mem_enhSubspaceI (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) (I : Finset (Fin r))
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r I) :
    enhTensorRep R m n vOdd r φ x ∈ enhSubspaceI R m n r I := by
  rw [enhSubspaceI_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    rw [enhTensorRep_apply, enhTensorBasis_eq_tensorBasis, tensorRep_apply_basis]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases ha : enhSupport m n a = I
    · rw [← enhTensorBasis_eq_tensorBasis]
      exact Submodule.smul_mem _ _ (enhTensorBasis_mem_enhSubspaceI R m n r ha)
    · rw [embedAmbient_eval_chi_of_ne_support R m n vOdd φ
        (by rwa [show enhSupport m n j = I from hj]), zero_mul, zero_smul]
      exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c _ _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- An embedded level-`l` element preserves every support subspace `enhSubspaceI R m n r I`. -/
theorem enhTensorRep_embedLevel_mem_enhSubspaceI (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) (I : Finset (Fin r))
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r I) :
    enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) x ∈ enhSubspaceI R m n r I :=
  enhTensorRep_mem_enhSubspaceI R m n vOdd (embedLevel R m n r l hl φ) I hx

/-- An embedded level-`l` element annihilates `enhSubspaceL R m n r k` whenever `k ≠ l`. -/
theorem enhTensorRep_embedLevel_eq_zero_of_mem_enhSubspaceL_ne (m n : ℕ) (vOdd : Bool)
    {r l k : ℕ} (hl : l ≤ r) (hkl : k ≠ l) (φ : SchurSuperalgebra R (stdIsOdd m n) l)
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceL R m n r k) :
    enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) x = 0 := by
  rw [enhSubspaceL_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨t, ht⟩ := eq_enhIndexOf_of_support_eq m n (enhSupport m n j) hj rfl
    rw [ht, ← enhBasisVec_def]
    exact enhTensorRep_embedLevel_apply_enhBasisVec_of_ne R m n vOdd hl hkl.symm
      (enhSupport m n j) hj φ t
  · exact map_zero _
  · intro _ _ _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro _ _ _ hu; rw [map_smul, hu, smul_zero]

/-- The image of the level-`l` idempotent `embedLevel R m n r l hl 1` under `enhTensorRep` is the
cardinality projection `enhSubspaceLProj R m n r l`. -/
theorem enhTensorRep_embedLevel_one (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    enhTensorRep R m n vOdd r (embedLevel R m n r l hl 1) = enhSubspaceLProj R m n r l := by
  apply (enhTensorBasis R m n r).ext; intro j
  rw [enhSubspaceLProj_enhTensorBasis]
  by_cases hI : (enhSupport m n j).card = l
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hI).elim)]
    obtain ⟨t, ht⟩ := eq_enhIndexOf_of_support_eq m n (enhSupport m n j) hI rfl
    rw [ht, ← enhBasisVec_def, enhTensorRep_embedLevel_apply_enhBasisVec_same,
      Finset.sum_eq_single t]
    · rw [schurOne_chi, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hfalse : (fun p ↦ Bool.xor (enhParityTuple m n vOdd (enhSupport m n j) hI t p)
          (enhParityTuple m n vOdd (enhSupport m n j) hI t p)) = fun _ ↦ false :=
        funext fun _ ↦ Bool.xor_self _
      rw [hfalse, alphaSign_false_left, Int.cast_one, mul_one, one_smul]
    · intro _ _ hst
      rw [schurOne_chi, ite_eq_right_iff.mpr (fun h ↦ (hst h).elim), zero_mul, zero_smul]
    · intro ht'; exact absurd (Finset.mem_univ t) ht'
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hI h).elim)]
    exact enhTensorRep_embedLevel_eq_zero_of_mem_enhSubspaceL_ne R m n vOdd hl hI 1
      (enhTensorBasis_mem_enhSubspaceL R m n r (enhSupport m n j).card rfl)

/-- Faithfulness of the enhanced tensor-space representation `enhTensorRep`. -/
theorem enhTensorRep_injective (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    Function.Injective (enhTensorRep R m n vOdd r) :=
  (tensorRep_injective R (enhIsOdd m n vOdd) r).comp (embedAmbient_injective R m n vOdd r)

/-- Signed matrix-unit expansion of `enhTensorRep` on a basis element `xiEnh`. -/
theorem enhTensorRep_xiEnh (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i j : Fin l → StdIdx m n) :
    enhTensorRep R m n vOdd r (xiEnh R m n r l hl i j) =
      ∑ I : {I : Finset (Fin r) // I.card = l},
        ∑ k : Fin l → StdIdx m n, ∑ t : Fin l → StdIdx m n,
          (orbitSign (stdIsOdd m n) i j k t : R) • enhMatrixUnit R m n vOdd I.1 I.2 k t := by
  apply (enhTensorBasis R m n r).ext; intro a
  obtain ⟨u, ha⟩ := eq_enhIndexOf_of_support_eq m n (enhSupport m n a) rfl rfl
  let J := enhSupport m n a
  have ha' : a = enhIndexOf m n J rfl u := ha
  rw [ha', ← enhBasisVec_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  by_cases hJ : J.card = l
  · obtain ⟨u', hu'⟩ := eq_enhIndexOf_of_support_eq m n J hJ (enhSupport_enhIndexOf m n J rfl u)
    have hvec : enhBasisVec R m n J rfl u = enhBasisVec R m n J hJ u' := by
      rw [enhBasisVec_def, enhBasisVec_def, hu']
    rw [hvec, enhTensorRep_xiEnh_apply_enhBasisVec, dite_eq_left_of_eq_true (eq_true rfl)]
    symm; rw [Finset.sum_eq_single (⟨J, hJ⟩ : {I : Finset (Fin r) // I.card = l})]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single u']
      · rw [enhMatrixUnit_apply_enhBasisVec,
          ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl⟩).elim), smul_smul]; rfl
      · intro _ _ htu
        rw [enhMatrixUnit_apply_enhBasisVec,
          ite_eq_right_iff.mpr (fun h ↦ (htu h.2).elim), smul_zero]
      · intro hu; exact absurd (Finset.mem_univ u') hu
    · intro I _ hIJ
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [enhMatrixUnit_apply_enhBasisVec,
        ite_eq_right_iff.mpr (fun h ↦ (hIJ (Subtype.ext h.1)).elim), smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [enhTensorRep_xiEnh_apply_enhBasisVec, dite_eq_right_iff.mpr (fun h ↦ (hJ h.symm).elim)]
    symm
    refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [enhMatrixUnit_apply_enhBasisVec_of_ne_card R m n vOdd (Ne.symm hJ) I.1 J I.2 rfl k t u,
      smul_zero]

/-- `enhTensorRep` maps `xiZero` to the degree-zero matrix unit `enhMatrixUnitZero`. -/
theorem enhTensorRep_xiZero (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    enhTensorRep R m n vOdd r (xiZero R m n r) = enhMatrixUnitZero R m n vOdd r := by
  rw [xiZero_eq_embedLevel_one, enhTensorRep_embedLevel_one]
  apply (enhTensorBasis R m n r).ext; intro j
  rw [enhSubspaceLProj_enhTensorBasis, enhMatrixUnitZero_def, enhTensorBasis_eq_tensorBasis,
    tensorMatrixUnit_apply_basis, ← enhTensorBasis_eq_tensorBasis]
  have hiff : (enhSupport m n j).card = 0 ↔ (fun _ : Fin r ↦ enhVecIdx m n) = j := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h; funext p; by_contra hne
      exact h p ((mem_enhSupport_iff m n j p).mpr (Ne.symm hne))
    · rintro rfl p hp; exact ((mem_enhSupport_iff m n _ p).mp hp) rfl
  by_cases h : (fun _ : Fin r ↦ enhVecIdx m n) = j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    subst h
    have hfalse : (fun _ : Fin r ↦ pairIsOdd (enhIsOdd m n vOdd)
        (enhVecIdx m n, enhVecIdx m n)) = fun _ ↦ false :=
      funext fun _ ↦ pairIsOdd_self _ _
    rw [hfalse, alphaSign_false_left, Int.cast_one, one_smul]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Exact product formula for enhanced basis elements `xiEnh` in `EnhancedSchurSuperalgebra`. -/
theorem xiEnh_mul_xiEnh (m n r : ℕ) {k l : ℕ} (hk : k ≤ r) (hl : l ≤ r)
    [Fintype (OddSquareFreeOrbit l (stdIsOdd m n))]
    (rep : OddSquareFreeOrbit l (stdIsOdd m n) → (Fin l → StdIdx m n) × (Fin l → StdIdx m n))
    (hrep : ∀ o, bimultiindexOrbitMk (rep o).1 (rep o).2 = o.1)
    (i j : Fin k → StdIdx m n) (u v : Fin l → StdIdx m n) :
    xiEnh R m n r k hk i j * xiEnh R m n r l hl u v =
      if hkl : k = l then
        ∑ o : OddSquareFreeOrbit l (stdIsOdd m n),
          (xiMulCoeff (stdIsOdd m n)
            (i ∘ Fin.cast hkl.symm) (j ∘ Fin.cast hkl.symm) u v (rep o).1 (rep o).2 : R) •
            xiEnh R m n r l hl (rep o).1 (rep o).2
      else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [dite_eq_left_of_eq_true (eq_true rfl), xiEnh_def, xiEnh_def,
      ← (embedLevel R m n r k hl).map_mul, xi_mul_xi R (stdIsOdd m n) rep hrep, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [map_smul]; rfl
  · rw [dite_eq_right_iff.mpr (fun h ↦ (hkl h).elim), xiEnh_def, xiEnh_def]
    exact embedLevel_mul_of_ne R m n r hk hl hkl _ _

/-- Every element of `EnhancedSchurSuperalgebra R m n r` commutes with every signed permutation
operator `permOp R (enhIsOdd m n vOdd) w` on `\underline{V}^{\otimes r}`. -/
theorem enhTensorRep_commute_permOp (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) (w : Equiv.Perm (Fin r)) :
    permOp R (enhIsOdd m n vOdd) w * enhTensorRep R m n vOdd r φ =
      enhTensorRep R m n vOdd r φ * permOp R (enhIsOdd m n vOdd) w :=
  tensorRep_commute_permOp R (enhIsOdd m n vOdd) (embedAmbient R m n vOdd r φ) w

end EnhancedTensorRep

end

end Papers.arxiv_2206_15213
