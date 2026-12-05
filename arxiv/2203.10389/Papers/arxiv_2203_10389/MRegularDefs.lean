module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "On m-quasi-ideals in
   m-regular ordered semigroups", arXiv:2203.10389v1, https://arxiv.org/abs/2203.10389. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10389.MBiAndMQuasiIdeals

/-!
# Section 4 (Part 2a): `m`-Regularity, Lemma 4.14, and the Semigroup `(Q_A, ∘)`

Formalization of Definition 4.13, Lemma 4.14, and the ordered semigroup `(Q_A, ∘)`
of `m`-quasi-ideals used in Theorem 4.15 of Susmita Mallick, *"On m-quasi-ideals in m-regular
ordered semigroups"* (`arXiv:2203.10389v1`):
- `m`-regular elements, `m`-regular ordered semigroups, and plain `m`-regular semigroups
  (`IsMRegularElem`, `IsMRegularOrderedSemigroup`, `IsMRegularSemigroup`), bridged to canonical
  `_root_.IsOrderedRegular`, `_root_.IsRegularOrderedSemigroup`, `Semigroup.IsRegular`, and
  `Semigroup.IsRegularSemigroup` (`isMRegularOrderedSemigroup_iff_forall_isOrderedRegular`,
  `isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup`, `isMRegularSemigroup_iff_isRegular`,
  `isMRegularSemigroup_iff_isRegularSemigroup`, correcting the remark after Definition 4.13).
- Absorption of subsets in `m`-regular ordered semigroups (Lemma 4.14 :
  `IsMRegularOrderedSemigroup.subset_downClosure_mul_setPow` and
  `IsMRegularOrderedSemigroup.subset_downClosure_setPow_mul`).
- The ordered semigroup `(Q_A, ∘)` of `m`-quasi-ideals (`MQuasiIdealSet`, `IsClosedUnderLowerMul`,
  `MQuasiIdealMul`, `toLowerMulSetHom`, `coe_elemPow`, `setPow_univ_coe_subset`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`, Section 4):
  - Definition 4.13 & remark: `IsMRegularElem`, `isMRegularElem_iff_mem_downClosure`,
    `IsMRegularOrderedSemigroup`, `IsMRegularSemigroup`,
    `IsMRegularOrderedSemigroup.forall_isOrderedRegular`,
    `forall_isOrderedRegular_imp_isMRegularOrderedSemigroup`,
    `isMRegularOrderedSemigroup_iff_forall_isOrderedRegular`,
    `IsMRegularOrderedSemigroup.toIsRegularOrderedSemigroup`,
    `isMRegularOrderedSemigroup_of_isRegularOrderedSemigroup`,
    `isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup`,
    `IsMRegularSemigroup.isRegular`, `Semigroup.isRegular_imp_isMRegularSemigroup`,
    `isMRegularSemigroup_iff_isRegular`, `isMRegularSemigroup_of_isRegularSemigroup`,
    `isMRegularSemigroup_iff_isRegularSemigroup`.
  - Lemma 4.14: `IsMRegularOrderedSemigroup.subset_downClosure_mul_setPow`,
    `IsMRegularOrderedSemigroup.subset_downClosure_setPow_mul`.
  - Semigroup `(Q_A, ∘)` in Theorem 4.15: `MQuasiIdealSet`,
    `IsClosedUnderLowerMul`, `MQuasiIdealMul`, `MQuasiIdealMul.toLowerMulSetHom`,
    `MQuasiIdealMul.coe_elemPow`, `MQuasiIdealMul.setPow_univ_coe_subset`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise

/-! ### Definition 4.13: `m`-Regularity and Equivalence with `1`-Regularity -/

section MRegularElemDefs

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Definition 4.13(1): an element `a : A` is `m`-regular if `a ≤ a * x * a` for some
`x ∈ A^m`. -/
@[expose] def IsMRegularElem (m : ℕ) (a : A) : Prop :=
  ∃ x ∈ setPow (Set.univ : Set A) m, a ≤ a * x * a

/-- Definitional formula for `IsMRegularElem`. -/
theorem isMRegularElem_def (m : ℕ) (a : A) :
    IsMRegularElem m a = ∃ x ∈ setPow (Set.univ : Set A) m, a ≤ a * x * a := rfl

@[simp, grind =] theorem isMRegularElem_iff {m : ℕ} {a : A} :
    IsMRegularElem m a ↔ ∃ x ∈ setPow (Set.univ : Set A) m, a ≤ a * x * a := Iff.rfl

/-- Characterization of `IsMRegularElem m a` as `a ∈ downClosure ({a} * A^m * {a})`. -/
theorem isMRegularElem_iff_mem_downClosure {m : ℕ} {a : A} :
    IsMRegularElem m a ↔ a ∈ downClosure ({a} * setPow (Set.univ : Set A) m * {a}) := by
  constructor
  · rintro ⟨x, hx, hax⟩
    exact ⟨a * x * a,
      Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton a) hx) (Set.mem_singleton a), hax⟩
  · rintro ⟨z, hz, haz⟩
    obtain ⟨w, hw, _, rfl, rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨_, rfl, x, hx, rfl⟩ := Set.mem_mul.mp hw
    exact ⟨x, hx, haz⟩

end MRegularElemDefs

section MRegularGlobalDefs

/-- Definition 4.13(2): an ordered semigroup `A` is `m`-regular if every element of `A` is
`m`-regular. -/
@[expose] def IsMRegularOrderedSemigroup (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ a : A, IsMRegularElem m a

/-- Definitional formula for `IsMRegularOrderedSemigroup`. -/
theorem isMRegularOrderedSemigroup_def (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] :
    IsMRegularOrderedSemigroup m A = ∀ a : A, IsMRegularElem m a := rfl

@[simp, grind =] theorem isMRegularOrderedSemigroup_iff {m : ℕ} {A : Type*}
    [Semigroup A] [Preorder A] :
    IsMRegularOrderedSemigroup m A ↔ ∀ a : A, ∃ x ∈ setPow (Set.univ : Set A) m, a ≤ a * x * a :=
  Iff.rfl

/-- Plain (order-free) `m`-regularity of a semigroup `S`: `∀ a : S, ∃ x ∈ S^m, a = a * x * a`. -/
@[expose] def IsMRegularSemigroup (m : ℕ) (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ x ∈ setPow (Set.univ : Set S) m, a = a * x * a

/-- Definitional formula for `IsMRegularSemigroup`. -/
theorem isMRegularSemigroup_def (m : ℕ) (S : Type*) [Semigroup S] :
    IsMRegularSemigroup m S = ∀ a : S, ∃ x ∈ setPow (Set.univ : Set S) m, a = a * x * a := rfl

@[simp, grind =] theorem isMRegularSemigroup_iff {m : ℕ} {S : Type*} [Semigroup S] :
    IsMRegularSemigroup m S ↔ ∀ a : S, ∃ x ∈ setPow (Set.univ : Set S) m, a = a * x * a :=
  Iff.rfl

/-- Every plain `m`-regular semigroup is an `m`-regular ordered semigroup under any preorder. -/
theorem IsMRegularSemigroup.isMRegularOrderedSemigroup {m : ℕ} {A : Type*}
    [Semigroup A] [Preorder A] (h : IsMRegularSemigroup m A) : IsMRegularOrderedSemigroup m A :=
  fun a ↦ let ⟨x, hx, hax⟩ := h a; ⟨x, hx, hax.le⟩

/-- Monotonicity downward in the index: every `m`-regular ordered semigroup (`1 ≤ n ≤ m`) is
`n`-regular. -/
theorem IsMRegularOrderedSemigroup.of_ge {A : Type*} [Semigroup A] [Preorder A] {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (h : IsMRegularOrderedSemigroup m A) :
    IsMRegularOrderedSemigroup n A := fun a ↦
  let ⟨x, hx, hax⟩ := h a; ⟨x, setPow_univ_anti hn hnm hx, hax⟩

/-- In any ordered semigroup, `m`-regularity implies classical elementwise regularity
(`_root_.IsOrderedRegular`, refuting the remark after Definition 4.13). -/
theorem IsMRegularOrderedSemigroup.forall_isOrderedRegular {A : Type*} [Semigroup A] [Preorder A]
    {m : ℕ} (h : IsMRegularOrderedSemigroup m A) : ∀ a : A, IsOrderedRegular a :=
  fun a ↦ let ⟨x, _, hax⟩ := h a; ⟨x, hax⟩

/-- Plain `m`-regularity implies `Semigroup.IsRegular S`. -/
theorem IsMRegularSemigroup.isRegular {S : Type*} [Semigroup S] {m : ℕ}
    (h : IsMRegularSemigroup m S) : Semigroup.IsRegular S :=
  Semigroup.isRegular_iff.mpr fun a ↦
    let ⟨x, _, hax⟩ := h a; isVonNeumannRegularElem_iff.mpr ⟨x, isInnerInverse_iff.mpr hax.symm⟩

/-- In any plain semigroup, `Semigroup.IsRegular S` implies `IsMRegularSemigroup m S` for all
`1 ≤ m`. -/
theorem Semigroup.isRegular_imp_isMRegularSemigroup {S : Type*} [Semigroup S] {m : ℕ}
    (hm : 1 ≤ m) (h : Semigroup.IsRegular S) : IsMRegularSemigroup m S := by
  intro a
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp ((Semigroup.isRegular_iff.mp h) a)
  have hax : a = a * x * a := hx.eq.symm
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ y ∈ setPow (Set.univ : Set S) (2 * k - 1), a = a * y * a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x, Set.mem_univ x, hax⟩
    | succ r hr ih =>
      obtain ⟨y, hy, hay⟩ := ih
      refine ⟨y * (a * x), ?_, ?_⟩
      · have h2r : 2 * (r + 1) - 1 = (2 * r - 1) + 2 := by omega
        rw [h2r, setPow_add Set.univ (by omega) (by decide)]
        exact Set.mul_mem_mul hy (Set.mul_mem_mul (Set.mem_univ a) (Set.mem_univ x))
      · calc a = a * y * a := hay
          _ = a * y * (a * x * a) := by nth_rw 2 [hax]
          _ = a * (y * (a * x)) * a := by simp only [mul_assoc]
  obtain ⟨y, hy, hay⟩ := hiter m hm
  exact ⟨y, setPow_univ_anti hm (by omega) hy, hay⟩

/-- Equivalence of plain `m`-regularity (`1 ≤ m`) with `Semigroup.IsRegular`. -/
theorem isMRegularSemigroup_iff_isRegular {S : Type*} [Semigroup S] {m : ℕ}
    (hm : 1 ≤ m) : IsMRegularSemigroup m S ↔ Semigroup.IsRegular S :=
  ⟨fun h ↦ h.isRegular, fun h ↦ Semigroup.isRegular_imp_isMRegularSemigroup hm h⟩

/-- Every `Semigroup.IsRegularSemigroup S` is a plain `m`-regular semigroup for all `1 ≤ m`. -/
theorem isMRegularSemigroup_of_isRegularSemigroup {S : Type*} [Semigroup S] {m : ℕ}
    (hm : 1 ≤ m) [h : Semigroup.IsRegularSemigroup S] : IsMRegularSemigroup m S :=
  Semigroup.isRegular_imp_isMRegularSemigroup hm h.isRegular

/-- Equivalence of plain `m`-regularity (`1 ≤ m`) with `Semigroup.IsRegularSemigroup`. -/
theorem isMRegularSemigroup_iff_isRegularSemigroup {S : Type*} [Semigroup S] {m : ℕ}
    (hm : 1 ≤ m) : IsMRegularSemigroup m S ↔ Semigroup.IsRegularSemigroup S :=
  (isMRegularSemigroup_iff_isRegular hm).trans Semigroup.isRegularSemigroup_iff.symm

end MRegularGlobalDefs

section MRegularEquivalence

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A]

/-- Every elementwise regular preordered semigroup is `m`-regular for every `1 ≤ m`. -/
theorem forall_isOrderedRegular_imp_isMRegularOrderedSemigroup {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ a : A, IsOrderedRegular a) : IsMRegularOrderedSemigroup m A := by
  intro a
  obtain ⟨x, hax⟩ := h a
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ y ∈ setPow (Set.univ : Set A) (2 * k - 1), a ≤ a * y * a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x, Set.mem_univ x, hax⟩
    | succ r hr ih =>
      obtain ⟨y, hy, hay⟩ := ih
      refine ⟨y * (a * x), ?_, ?_⟩
      · have h2r : 2 * (r + 1) - 1 = (2 * r - 1) + 2 := by omega
        rw [h2r, setPow_add Set.univ (by omega) (by decide)]
        exact Set.mul_mem_mul hy (Set.mul_mem_mul (Set.mem_univ a) (Set.mem_univ x))
      · calc a ≤ a * y * a := hay
          _ ≤ a * y * (a * x * a) := mul_le_mul_right hax (a * y)
          _ = a * (y * (a * x)) * a := by simp only [mul_assoc]
  obtain ⟨y, hy, hay⟩ := hiter m hm
  exact ⟨y, setPow_univ_anti hm (by omega) hy, hay⟩

/-- Equivalence of `m`-regularity (`1 ≤ m`) with classical `1`-regularity
(`∀ a, IsOrderedRegular a`) in any left-monotone ordered semigroup, refuting the remark after
Definition 4.13 (`main.tex:711-712`). -/
theorem isMRegularOrderedSemigroup_iff_forall_isOrderedRegular {m : ℕ} (hm : 1 ≤ m) :
    IsMRegularOrderedSemigroup m A ↔ ∀ a : A, IsOrderedRegular a :=
  ⟨fun h ↦ h.forall_isOrderedRegular,
   fun h ↦ forall_isOrderedRegular_imp_isMRegularOrderedSemigroup hm h⟩

end MRegularEquivalence

section MRegularPartialOrderEquiv

variable {A : Type*} [Semigroup A] [PartialOrder A] [MulLeftMono A] [MulRightMono A]

/-- Bridge to canonical `_root_.IsRegularOrderedSemigroup A`. -/
theorem IsMRegularOrderedSemigroup.toIsRegularOrderedSemigroup {m : ℕ}
    (h : IsMRegularOrderedSemigroup m A) : IsRegularOrderedSemigroup A :=
  ⟨h.forall_isOrderedRegular⟩

/-- Every `_root_.IsRegularOrderedSemigroup A` is `m`-regular for all `1 ≤ m`. -/
theorem isMRegularOrderedSemigroup_of_isRegularOrderedSemigroup {m : ℕ} (hm : 1 ≤ m)
    [h : IsRegularOrderedSemigroup A] : IsMRegularOrderedSemigroup m A :=
  forall_isOrderedRegular_imp_isMRegularOrderedSemigroup hm h.orderedRegular

/-- Equivalence of `IsMRegularOrderedSemigroup m A` (`1 ≤ m`) with canonical
`_root_.IsRegularOrderedSemigroup A`. -/
theorem isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup {m : ℕ} (hm : 1 ≤ m) :
    IsMRegularOrderedSemigroup m A ↔ IsRegularOrderedSemigroup A :=
  (isMRegularOrderedSemigroup_iff_forall_isOrderedRegular hm).trans
    isRegularOrderedSemigroup_iff_forall_isOrderedRegular.symm

end MRegularPartialOrderEquiv

/-! ### Lemma 4.14 -/

section Lemma414

variable {A : Type*} [Semigroup A] [Preorder A]

/-- Lemma 4.14(1): in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every subset
`T ⊆ A` satisfies `T ⊆ downClosure (T * A^m)`. -/
theorem IsMRegularOrderedSemigroup.subset_downClosure_mul_setPow {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) (T : Set A) :
    T ⊆ downClosure (T * setPow (Set.univ : Set A) m) := by
  intro a ha
  obtain ⟨x, hx, hax⟩ := hreg a
  have hxa : x * a ∈ setPow (Set.univ : Set A) (m + 1) := by
    rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hx (Set.mem_univ a)
  refine ⟨a * (x * a), Set.mul_mem_mul ha (setPow_univ_anti hm (Nat.le_succ m) hxa), ?_⟩
  rw [← mul_assoc]; exact hax

/-- Lemma 4.14(2): in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every subset
`T ⊆ A` satisfies `T ⊆ downClosure (A^m * T)`. -/
theorem IsMRegularOrderedSemigroup.subset_downClosure_setPow_mul {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) (T : Set A) :
    T ⊆ downClosure (setPow (Set.univ : Set A) m * T) := by
  intro a ha
  obtain ⟨x, hx, hax⟩ := hreg a
  have hax' : a * x ∈ setPow (Set.univ : Set A) (1 + m) := by
    rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ a) hx
  exact ⟨(a * x) * a, Set.mul_mem_mul (setPow_univ_anti hm (by omega) hax') ha, hax⟩

end Lemma414

/-! ### The Semigroup `(Q_A, ∘)` of `m`-Quasi-Ideals -/

/-- The type `Q_A` of all `m`-quasi-ideals of an ordered semigroup `A`. -/
@[ext] structure MQuasiIdealSet (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Witness that `carrier` is an `m`-quasi-ideal of `A`. -/
  isMQuasiIdeal' : IsMQuasiIdeal m carrier

namespace MQuasiIdealSet

section Basic

variable {m : ℕ} {A : Type*} [Semigroup A] [Preorder A]

instance : SetLike (MQuasiIdealSet m A) A where
  coe := MQuasiIdealSet.carrier
  coe_injective P Q h := by cases P; cases Q; congr

@[simp] theorem mem_mk {S : Set A} (hS : IsMQuasiIdeal m S) (x : A) :
    x ∈ (⟨S, hS⟩ : MQuasiIdealSet m A) ↔ x ∈ S := Iff.rfl

@[simp] theorem coe_mk {S : Set A} (hS : IsMQuasiIdeal m S) :
    ((⟨S, hS⟩ : MQuasiIdealSet m A) : Set A) = S := rfl

/-- Every element `Q : MQuasiIdealSet m A` is an `m`-quasi-ideal of `A`. -/
theorem isMQuasiIdeal (Q : MQuasiIdealSet m A) : IsMQuasiIdeal m (Q : Set A) := Q.isMQuasiIdeal'

instance : PartialOrder (MQuasiIdealSet m A) := .ofSetLike (MQuasiIdealSet m A)

/-- Order relation on `MQuasiIdealSet m A` is inclusion of underlying subsets. -/
@[grind =] theorem le_iff_subset {P Q : MQuasiIdealSet m A} :
    P ≤ Q ↔ (P : Set A) ⊆ (Q : Set A) := Iff.rfl

/-- In a nonempty ordered semigroup `A`, `Set.univ` is the top `m`-quasi-ideal. -/
@[expose] def univ [Nonempty A] : MQuasiIdealSet m A :=
  ⟨Set.univ, isMQuasiIdeal_univ m⟩

@[simp] theorem coe_univ [Nonempty A] : ((univ : MQuasiIdealSet m A) : Set A) = Set.univ := rfl

end Basic

end MQuasiIdealSet

/-- Closure predicate stating that `lowerMul Q₁ Q₂ = downClosure (Q₁ * Q₂)` is an `m`-quasi-ideal
for all `m`-quasi-ideals `Q₁, Q₂` of `A`. -/
@[expose] def IsClosedUnderLowerMul (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ Q₁ Q₂ : MQuasiIdealSet m A, IsMQuasiIdeal m (lowerMul (Q₁ : Set A) (Q₂ : Set A))

/-- The ordered semigroup `(Q_A, ∘, ⊆)` of all `m`-quasi-ideals of `A` under
`Q₁ ∘ Q₂ = downClosure (Q₁ * Q₂)`, available whenever `IsClosedUnderLowerMul m A` holds. -/
@[ext] structure MQuasiIdealMul {m : ℕ} {A : Type*} [Semigroup A] [Preorder A]
    (hclosed : IsClosedUnderLowerMul m A) where
  /-- Underlying `m`-quasi-ideal. -/
  val : MQuasiIdealSet m A

namespace MQuasiIdealMul

section Ops

variable {m : ℕ} {A : Type*} [Semigroup A] [Preorder A]
  {hclosed : IsClosedUnderLowerMul m A}

instance : PartialOrder (MQuasiIdealMul hclosed) :=
  PartialOrder.lift MQuasiIdealMul.val fun _ _ h ↦ MQuasiIdealMul.ext h

@[simp] theorem le_iff_subset {P Q : MQuasiIdealMul hclosed} :
    P ≤ Q ↔ (P.val : Set A) ⊆ (Q.val : Set A) := Iff.rfl

end Ops

section SemigroupInst

variable {m : ℕ} {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]
  {hclosed : IsClosedUnderLowerMul m A}

instance : Semigroup (MQuasiIdealMul hclosed) where
  mul P Q := ⟨⟨lowerMul (P.val : Set A) (Q.val : Set A), hclosed P.val Q.val⟩⟩
  mul_assoc P Q R := MQuasiIdealMul.ext (MQuasiIdealSet.ext
    (lowerMul_assoc (P.val : Set A) (Q.val : Set A) (R.val : Set A)))

@[simp, grind =] theorem coe_mul (P Q : MQuasiIdealMul hclosed) :
    ((P * Q).val : Set A) = downClosure ((P.val : Set A) * (Q.val : Set A)) := rfl

instance : MulLeftMono (MQuasiIdealMul hclosed) where
  elim _ _ _ hT := lowerMul_mono Set.Subset.rfl hT

instance : MulRightMono (MQuasiIdealMul hclosed) where
  elim _ _ _ hS := lowerMul_mono hS Set.Subset.rfl

/-- Forgetful injective semigroup homomorphism `MQuasiIdealMul hclosed →ₙ* LowerMulSet A`. -/
@[expose] def toLowerMulSetHom : MQuasiIdealMul hclosed →ₙ* LowerMulSet A where
  toFun P := ⟨(P.val : Set A)⟩
  map_mul' _ _ := rfl

@[simp] theorem coe_toLowerMulSetHom (P : MQuasiIdealMul hclosed) :
    ((toLowerMulSetHom P : LowerMulSet A) : Set A) = (P.val : Set A) := rfl

theorem toLowerMulSetHom_elemPow (P : MQuasiIdealMul hclosed) (k : ℕ) :
    toLowerMulSetHom (elemPow P k) = elemPow (toLowerMulSetHom P) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ r =>
      rw [elemPow_succ P (Nat.le_add_left 1 r), elemPow_succ _ (Nat.le_add_left 1 r),
        map_mul, ih]

/-- For `1 ≤ k`, `((elemPow P k).val : Set A) = downClosure (setPow (P.val : Set A) k)`. -/
theorem coe_elemPow (P : MQuasiIdealMul hclosed) {k : ℕ} (hk : 1 ≤ k) :
    ((elemPow P k).val : Set A) = downClosure (setPow (P.val : Set A) k) := by
  have h1 : ((elemPow P k).val : Set A) =
      ((elemPow (toLowerMulSetHom P) k : LowerMulSet A) : Set A) :=
    congrArg (fun S : LowerMulSet A ↦ (S : Set A)) (toLowerMulSetHom_elemPow P k)
  rw [h1, LowerMulSet.coe_elemPow P.val.isMQuasiIdeal.isLowerSet hk]
  rfl

/-- Every `X ∈ setPow (Set.univ : Set (MQuasiIdealMul hclosed)) k` (`1 ≤ k`) satisfies
`(X.val : Set A) ⊆ downClosure (setPow (Set.univ : Set A) k)`. -/
theorem setPow_univ_coe_subset {k : ℕ} (hk : 1 ≤ k) :
    ∀ X ∈ setPow (Set.univ : Set (MQuasiIdealMul hclosed)) k,
      (X.val : Set A) ⊆ downClosure (setPow (Set.univ : Set A) k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro X _
    exact (Set.subset_univ _).trans (subset_downClosure _)
  | succ n hn ih =>
    intro X hX
    rw [setPow_succ Set.univ hn] at hX
    obtain ⟨Y, hY, Z, -, rfl⟩ := Set.mem_mul.mp hX
    have hYZ : (Y.val : Set A) * (Z.val : Set A) ⊆
        downClosure (setPow (Set.univ : Set A) n) * Set.univ :=
      Set.mul_subset_mul (ih Y hY) (Set.subset_univ _)
    calc ((Y * Z).val : Set A) = downClosure ((Y.val : Set A) * (Z.val : Set A)) := rfl
      _ ⊆ downClosure (downClosure (setPow (Set.univ : Set A) n) * Set.univ) :=
        downClosure_mono hYZ
      _ = downClosure (setPow (Set.univ : Set A) (n + 1)) := by
        rw [downClosure_downClosure_mul, setPow_succ Set.univ hn]

end SemigroupInst

end MQuasiIdealMul

end Papers.arxiv_2203_10389
