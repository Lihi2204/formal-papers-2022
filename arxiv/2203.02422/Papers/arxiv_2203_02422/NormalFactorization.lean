module

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_02422.Factorization
public import Papers.arxiv_2203_02422.SemidirectProduct

import Mathlib.Tactic.TFAE

/-!
# Normal Monoid Factorizations, Semidirect Products, and Split Homomorphisms

This module formalizes the characterization of left normal monoid factorizations via semidirect
products and split monoid homomorphisms from Section 3 of Zsolt Adam Balogh and Tamar
Mesablishvili, *Some Results on Factorization of Monoids* (`arXiv:2203.02422v1`).

## Main declarations

- `Papers.arxiv_2203_02422.IsLeftNormalIn`, `Papers.arxiv_2203_02422.IsRightNormalIn`,
  `Papers.arxiv_2203_02422.IsNormalIn`, `Papers.arxiv_2203_02422.IsLeftNormalFactorization`,
  `Papers.arxiv_2203_02422.IsRightNormalFactorization`,
  `Papers.arxiv_2203_02422.isLeftNormalIn_univ_iff_of_isFactorization`.
- `Papers.arxiv_2203_02422.isFactorization_inlRange_inrRange`,
  `Papers.arxiv_2203_02422.isLeftNormalFactorization_inlRange_inrRange`,
  `Papers.arxiv_2203_02422.leftFactor_inlRange_inrRange`,
  `Papers.arxiv_2203_02422.rightFactor_inlRange_inrRange`.
- `Papers.arxiv_2203_02422.inducedAction`,
  `Papers.arxiv_2203_02422.semidirectMulEquivOfIsLeftNormal`,
  `Papers.arxiv_2203_02422.rightFactorHom`,
  `Papers.arxiv_2203_02422.isLeftNormalFactorization_tfae`,
  `Papers.arxiv_2203_02422.exists_mulEquiv_monoidSemidirect_iff`.
- `Papers.arxiv_2203_02422.IsSubgroupSubmonoid`,
  `Papers.arxiv_2203_02422.splitHom_factorization_iff_existsUnique_ker`,
  `Papers.arxiv_2203_02422.isLeftNormalIn_mker_univ_of_existsUnique_ker`,
  `Papers.arxiv_2203_02422.isLeftNormalFactorization_mker_mrange_of_splitHom`.
- `Papers.arxiv_2203_02422.LeftDescentCocycle.IsLeftNormal`,
  `Papers.arxiv_2203_02422.LeftDescentCocycle.daggerHom`,
  `Papers.arxiv_2203_02422.LeftNormalGroupFactorization`,
  `Papers.arxiv_2203_02422.LeftNormalGroupDescentCocycle`,
  `Papers.arxiv_2203_02422.SplitSubmonoidRetraction`,
  `Papers.arxiv_2203_02422.SplitMonoidEpi`, `Papers.arxiv_2203_02422.SplitEpiQuotient`,
  `Papers.arxiv_2203_02422.leftNormalGroupFactorizationEquivCocycle`,
  `Papers.arxiv_2203_02422.leftNormalGroupDescentCocycleEquivSubmonoidRetraction`,
  `Papers.arxiv_2203_02422.splitEpiQuotientEquivSubmonoidRetraction`,
  `Papers.arxiv_2203_02422.leftNormalGroupDescentCocycleEquivSplitEpiQuotient`,
  `Papers.arxiv_2203_02422.not_injective_unquotiented_splitEpi_zmodThree`.

## Source correspondence

- Section 3, canonical semidirect product factorization:
  `isFactorization_inlRange_inrRange`, `isLeftNormalFactorization_inlRange_inrRange`,
  `leftFactor_inlRange_inrRange`, `rightFactor_inlRange_inrRange`,
  `coe_leftFactor_inlRange_inrRange`, `coe_rightFactor_inlRange_inrRange`.
- Section 3, definitions and Lemma 3.2:
  `IsLeftNormalIn`, `IsRightNormalIn`, `IsNormalIn`, `IsLeftNormalFactorization`,
  `IsRightNormalFactorization`, `isLeftNormalIn_univ_iff_of_isFactorization`.
- Section 3, Theorem 3.3 and Corollary 3.4:
  `inducedAction`, `semidirectMulEquivOfIsLeftNormal`, `rightFactorHom`,
  `isLeftNormalFactorization_tfae`, `exists_mulEquiv_monoidSemidirect_iff`.
- Section 3, Lemma 3.5:
  `IsSubgroupSubmonoid`, `splitHom_factorization_iff_existsUnique_ker`,
  `isLeftNormalIn_mker_univ_of_existsUnique_ker`,
  `isLeftNormalIn_mker_mrange_of_splitHom_factorization`,
  `isLeftNormalFactorization_mker_mrange_of_splitHom`.
- Section 3, Theorem 3.6:
  `LeftDescentCocycle.IsLeftNormal`, `LeftDescentCocycle.daggerHom`,
  `leftNormalGroupFactorizationEquivCocycle`,
  `leftNormalGroupDescentCocycleEquivSubmonoidRetraction`,
  `splitEpiQuotientEquivSubmonoidRetraction`,
  `leftNormalGroupDescentCocycleEquivSplitEpiQuotient`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2203_02422

/-! ### Left and right `X`-normality and normal factorizations -/

section Normality

variable {M : Type*} [Monoid M]

/-- A submonoid `N` of `M` is left `X`-normal in `M` if `x * N ⊆ N * x` for every `x ∈ X`. -/
def IsLeftNormalIn (N : Submonoid M) (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ n ∈ N, ∃ n' ∈ N, x * n = n' * x

theorem isLeftNormalIn_iff {N : Submonoid M} {X : Set M} :
    IsLeftNormalIn N X ↔ ∀ x ∈ X, ∀ n ∈ N, ∃ n' ∈ N, x * n = n' * x := Iff.rfl

theorem isLeftNormalIn_iff_subset {N : Submonoid M} {X : Set M} :
    IsLeftNormalIn N X ↔
      ∀ x ∈ X, (fun n ↦ x * n) '' (N : Set M) ⊆ (fun n ↦ n * x) '' (N : Set M) :=
  ⟨fun h x hx _ ⟨n, hn, hy⟩ ↦ let ⟨n', hn', hEq⟩ := h x hx n hn; ⟨n', hn', hEq.symm.trans hy⟩,
    fun h x hx n hn ↦ let ⟨n', hn', hEq⟩ := h x hx ⟨n, hn, rfl⟩; ⟨n', hn', hEq.symm⟩⟩

theorem isLeftNormalIn_iff_mul_subset {N : Submonoid M} {X : Set M} :
    IsLeftNormalIn N X ↔ ∀ x ∈ X, ({x} : Set M) * (N : Set M) ⊆ (N : Set M) * {x} := by
  simp_rw [Set.singleton_mul, Set.mul_singleton, ← isLeftNormalIn_iff_subset]

/-- Left `X`-normality is antitone in `X`. -/
theorem IsLeftNormalIn.mono {N : Submonoid M} {X Y : Set M} (h : IsLeftNormalIn N Y)
    (hXY : X ⊆ Y) : IsLeftNormalIn N X := fun x hx ↦ h x (hXY hx)

/-- A submonoid `N` of `M` is right `X`-normal in `M` if `N * x ⊆ x * N` for every `x ∈ X`. -/
def IsRightNormalIn (N : Submonoid M) (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ n ∈ N, ∃ n' ∈ N, n * x = x * n'

theorem isRightNormalIn_iff {N : Submonoid M} {X : Set M} :
    IsRightNormalIn N X ↔ ∀ x ∈ X, ∀ n ∈ N, ∃ n' ∈ N, n * x = x * n' := Iff.rfl

theorem isRightNormalIn_iff_subset {N : Submonoid M} {X : Set M} :
    IsRightNormalIn N X ↔
      ∀ x ∈ X, (fun n ↦ n * x) '' (N : Set M) ⊆ (fun n ↦ x * n) '' (N : Set M) :=
  ⟨fun h x hx _ ⟨n, hn, hy⟩ ↦ let ⟨n', hn', hEq⟩ := h x hx n hn; ⟨n', hn', hEq.symm.trans hy⟩,
    fun h x hx n hn ↦ let ⟨n', hn', hEq⟩ := h x hx ⟨n, hn, rfl⟩; ⟨n', hn', hEq.symm⟩⟩

theorem isRightNormalIn_iff_mul_subset {N : Submonoid M} {X : Set M} :
    IsRightNormalIn N X ↔ ∀ x ∈ X, (N : Set M) * {x} ⊆ ({x} : Set M) * (N : Set M) := by
  simp_rw [Set.mul_singleton, Set.singleton_mul, ← isRightNormalIn_iff_subset]

/-- Right `X`-normality is antitone in `X`. -/
theorem IsRightNormalIn.mono {N : Submonoid M} {X Y : Set M} (h : IsRightNormalIn N Y)
    (hXY : X ⊆ Y) : IsRightNormalIn N X := fun x hx ↦ h x (hXY hx)

/-- A submonoid `N` of `M` is `X`-normal if it is both left and right `X`-normal. -/
def IsNormalIn (N : Submonoid M) (X : Set M) : Prop :=
  IsLeftNormalIn N X ∧ IsRightNormalIn N X

theorem isNormalIn_iff {N : Submonoid M} {X : Set M} :
    IsNormalIn N X ↔ IsLeftNormalIn N X ∧ IsRightNormalIn N X := Iff.rfl

theorem isNormalIn_iff_mul_eq {N : Submonoid M} {X : Set M} :
    IsNormalIn N X ↔ ∀ x ∈ X, ({x} : Set M) * (N : Set M) = (N : Set M) * {x} := by
  rw [isNormalIn_iff, isLeftNormalIn_iff_mul_subset, isRightNormalIn_iff_mul_subset]
  exact ⟨fun ⟨hl, hr⟩ x hx ↦ Set.Subset.antisymm (hl x hx) (hr x hx),
    fun h ↦ ⟨fun x hx ↦ (h x hx).subset, fun x hx ↦ (h x hx).symm.subset⟩⟩

/-- A factorization `(A, B)` of `M` is left normal if `A` is left `B`-normal in `M`. -/
def IsLeftNormalFactorization (A B : Submonoid M) : Prop :=
  IsFactorization A B ∧ IsLeftNormalIn A (B : Set M)

theorem isLeftNormalFactorization_iff {A B : Submonoid M} :
    IsLeftNormalFactorization A B ↔ IsFactorization A B ∧ IsLeftNormalIn A (B : Set M) := Iff.rfl

/-- A factorization `(A, B)` of `M` is right normal if `B` is right `A`-normal in `M`. -/
def IsRightNormalFactorization (A B : Submonoid M) : Prop :=
  IsFactorization A B ∧ IsRightNormalIn B (A : Set M)

theorem isRightNormalFactorization_iff {A B : Submonoid M} :
    IsRightNormalFactorization A B ↔ IsFactorization A B ∧ IsRightNormalIn B (A : Set M) := Iff.rfl

/-- If `(L.ofUnits, B)` is a monoid factorization of `M` with `L ≤ Mˣ`, then `L.ofUnits` is left
`B`-normal in `M` if and only if it is left `M`-normal in `M`. -/
theorem isLeftNormalIn_univ_iff_of_isFactorization {L : Subgroup Mˣ} {B : Submonoid M}
    (hLB : IsFactorization L.ofUnits B) :
    IsLeftNormalIn L.ofUnits (B : Set M) ↔ IsLeftNormalIn L.ofUnits Set.univ := by
  refine ⟨fun hB m _ a ha ↦ ?_, fun hU ↦ hU.mono (Set.subset_univ _)⟩
  let l := leftFactor hLB m; let r := rightFactor hLB m
  have hlr : (l : M) * (r : M) = m := leftFactor_mul_rightFactor hLB m
  obtain ⟨a₁, ha₁, hcomm⟩ := hB (r : M) r.2 a ha
  let u : Mˣ := L.unit_of_mem_ofUnits l.2
  have hu_val : (u : M) = (l : M) := L.unit_of_mem_ofUnits_spec_val_eq_of_mem l.2
  have huinv : ((u⁻¹ : Mˣ) : M) ∈ L.ofUnits :=
    L.mem_ofUnits (L.inv_mem L.unit_of_mem_ofUnits_spec_mem) rfl
  refine ⟨(l : M) * a₁ * ((u⁻¹ : Mˣ) : M), L.ofUnits.mul_mem (L.ofUnits.mul_mem l.2 ha₁) huinv,
    ?_⟩
  calc
    m * a = (l : M) * ((r : M) * a) := by rw [← hlr, mul_assoc]
    _ = (l : M) * a₁ * (r : M) := by rw [hcomm, ← mul_assoc]
    _ = (l : M) * a₁ * (((u⁻¹ : Mˣ) : M) * (u : M)) * (r : M) := by rw [u.inv_mul, mul_one]
    _ = (l : M) * a₁ * ((u⁻¹ : Mˣ) : M) * m := by simp only [hu_val, ← hlr, mul_assoc]

end Normality

section Transfer

variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]

/-- Monoid factorizations transfer along a monoid isomorphism `e : M₁ ≃* M₂`. -/
theorem IsFactorization.map_mulEquiv {A B : Submonoid M₁} (h : IsFactorization A B)
    (e : M₁ ≃* M₂) : IsFactorization (A.map e.toMonoidHom) (B.map e.toMonoidHom) := by
  constructor
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    change (a₁ : M₂) * (b₁ : M₂) = (a₂ : M₂) * (b₂ : M₂) at hEq
    rcases a₁.2 with ⟨x₁, hx₁, hax₁⟩; rcases b₁.2 with ⟨y₁, hy₁, hby₁⟩
    rcases a₂.2 with ⟨x₂, hx₂, hax₂⟩; rcases b₂.2 with ⟨y₂, hy₂, hby₂⟩
    have hmul : e (x₁ * y₁) = e (x₂ * y₂) := by
      rw [map_mul, map_mul]
      exact (congrArg₂ (· * ·) hax₁ hby₁).trans (hEq.trans (congrArg₂ (· * ·) hax₂.symm hby₂.symm))
    have hpair : ((⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩) : A × B) = (⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩) := h.1 (e.injective hmul)
    have hx : x₁ = x₂ := congrArg (fun p : A × B ↦ (p.1 : M₁)) hpair
    have hy : y₁ = y₂ := congrArg (fun p : A × B ↦ (p.2 : M₁)) hpair
    exact Prod.ext (Subtype.ext (by rw [← hax₁, ← hax₂, hx]))
      (Subtype.ext (by rw [← hby₁, ← hby₂, hy]))
  · intro y
    obtain ⟨⟨a, b⟩, hab⟩ := h.2 (e.symm y)
    change (a : M₁) * (b : M₁) = e.symm y at hab
    refine ⟨(⟨e a, a, a.2, rfl⟩, ⟨e b, b, b.2, rfl⟩), ?_⟩
    change e (a : M₁) * e (b : M₁) = y
    rw [← map_mul, hab, e.apply_symm_apply]

/-- Left `X`-normality transfers along a monoid isomorphism `e : M₁ ≃* M₂`. -/
theorem IsLeftNormalIn.map_mulEquiv {N : Submonoid M₁} {X : Set M₁} (h : IsLeftNormalIn N X)
    (e : M₁ ≃* M₂) : IsLeftNormalIn (N.map e.toMonoidHom) (e '' X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨n, hn, rfl⟩
  obtain ⟨n', hn', hcomm⟩ := h x hx n hn
  refine ⟨e n', ⟨n', hn', rfl⟩, ?_⟩
  change e x * e n = e n' * e x
  rw [← map_mul, hcomm, map_mul]

/-- Right `X`-normality transfers along a monoid isomorphism `e : M₁ ≃* M₂`. -/
theorem IsRightNormalIn.map_mulEquiv {N : Submonoid M₁} {X : Set M₁} (h : IsRightNormalIn N X)
    (e : M₁ ≃* M₂) : IsRightNormalIn (N.map e.toMonoidHom) (e '' X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨n, hn, rfl⟩
  obtain ⟨n', hn', hcomm⟩ := h x hx n hn
  refine ⟨e n', ⟨n', hn', rfl⟩, ?_⟩
  change e n * e x = e x * e n'
  rw [← map_mul, hcomm, map_mul]

/-- Left normal factorizations transfer along a monoid isomorphism `e : M₁ ≃* M₂`. -/
theorem IsLeftNormalFactorization.map_mulEquiv {A B : Submonoid M₁}
    (h : IsLeftNormalFactorization A B) (e : M₁ ≃* M₂) :
    IsLeftNormalFactorization (A.map e.toMonoidHom) (B.map e.toMonoidHom) :=
  ⟨h.1.map_mulEquiv e, by simpa [Submonoid.coe_map] using h.2.map_mulEquiv e⟩

end Transfer

/-! ### Canonical left normal factorization of a semidirect product -/

section SemidirectFactorization

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The image submonoids `inlRange φ` and `inrRange φ` form a factorization of
`MonoidSemidirect φ`. -/
theorem isFactorization_inlRange_inrRange (φ : B →* Monoid.End A) :
    IsFactorization (MonoidSemidirect.inlRange φ) (MonoidSemidirect.inrRange φ) := by
  constructor
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
    have hx₁ : x₁.1.right = 1 := (MonoidSemidirect.mem_inlRange_iff x₁.1).mp x₁.2
    have hy₁ : y₁.1.left = 1 := (MonoidSemidirect.mem_inrRange_iff y₁.1).mp y₁.2
    have hx₂ : x₂.1.right = 1 := (MonoidSemidirect.mem_inlRange_iff x₂.1).mp x₂.2
    have hy₂ : y₂.1.left = 1 := (MonoidSemidirect.mem_inrRange_iff y₂.1).mp y₂.2
    have hl : x₁.1.left = x₂.1.left := by simpa [hx₁, hy₁, hx₂, hy₂] using congrArg (·.left) hEq
    have hr : y₁.1.right = y₂.1.right := by simpa [hx₁, hy₁, hx₂, hy₂] using congrArg (·.right) hEq
    exact Prod.ext (Subtype.ext (MonoidSemidirect.ext hl (hx₁.trans hx₂.symm)))
      (Subtype.ext (MonoidSemidirect.ext (hy₁.trans hy₂.symm) hr))
  · intro x
    exact ⟨(MonoidSemidirect.inlEquivRange φ x.left, MonoidSemidirect.inrEquivRange φ x.right),
      MonoidSemidirect.inl_left_mul_inr_right x⟩

@[simp]
theorem leftFactor_inlRange_inrRange (φ : B →* Monoid.End A) (x : MonoidSemidirect φ) :
    leftFactor (isFactorization_inlRange_inrRange φ) x =
      MonoidSemidirect.inlEquivRange φ x.left := by
  simpa using leftFactor_mul_apply (isFactorization_inlRange_inrRange φ)
    (MonoidSemidirect.inlEquivRange φ x.left) (MonoidSemidirect.inrEquivRange φ x.right)

@[simp]
theorem rightFactor_inlRange_inrRange (φ : B →* Monoid.End A) (x : MonoidSemidirect φ) :
    rightFactor (isFactorization_inlRange_inrRange φ) x =
      MonoidSemidirect.inrEquivRange φ x.right := by
  simpa using rightFactor_mul_apply (isFactorization_inlRange_inrRange φ)
    (MonoidSemidirect.inlEquivRange φ x.left) (MonoidSemidirect.inrEquivRange φ x.right)

/-- Underlying element of `leftFactor` on `MonoidSemidirect φ`. -/
theorem coe_leftFactor_inlRange_inrRange (φ : B →* Monoid.End A) (x : MonoidSemidirect φ) :
    (leftFactor (isFactorization_inlRange_inrRange φ) x : MonoidSemidirect φ) =
      MonoidSemidirect.inl x.left := by simp

/-- Underlying element of `rightFactor` on `MonoidSemidirect φ`. -/
theorem coe_rightFactor_inlRange_inrRange (φ : B →* Monoid.End A) (x : MonoidSemidirect φ) :
    (rightFactor (isFactorization_inlRange_inrRange φ) x : MonoidSemidirect φ) =
      MonoidSemidirect.inr x.right := by simp

/-- The canonical factorization `(inlRange φ, inrRange φ)` of `MonoidSemidirect φ` is left
normal. -/
theorem isLeftNormalFactorization_inlRange_inrRange (φ : B →* Monoid.End A) :
    IsLeftNormalFactorization (MonoidSemidirect.inlRange φ) (MonoidSemidirect.inrRange φ) := by
  refine ⟨isFactorization_inlRange_inrRange φ, ?_⟩
  rintro _ ⟨b, rfl⟩ _ ⟨a, rfl⟩
  exact ⟨MonoidSemidirect.inl (φ b a), ⟨φ b a, rfl⟩, MonoidSemidirect.inr_mul_inl b a⟩

end SemidirectFactorization

/-! ### Equivalence of left normal factorizations and semidirect products -/

section SemidirectCharacterization

variable {M : Type*} [Monoid M] {A B : Submonoid M}

/-- In a left normal factorization `(A, B)`, `b * a = leftFactor (b * a) * b` for `b : B`,
`a : A`. -/
theorem mul_eq_leftFactor_mul_of_isLeftNormalIn (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) (b : B) (a : A) :
    (b : M) * (a : M) = (leftFactor hAB ((b : M) * (a : M)) : M) * (b : M) := by
  obtain ⟨a', ha', hcomm⟩ := hNorm b.1 b.2 a.1 a.2
  have hl : leftFactor hAB ((b : M) * (a : M)) = ⟨a', ha'⟩ := by
    rw [hcomm]; exact leftFactor_mul_apply hAB ⟨a', ha'⟩ b
  rw [hl]; exact hcomm

/-- In a left normal factorization `(A, B)`, `rightFactor (b * a) = b` for `b : B`, `a : A`. -/
theorem rightFactor_mul_of_isLeftNormalIn (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) (b : B) (a : A) :
    rightFactor hAB ((b : M) * (a : M)) = b := by
  rw [mul_eq_leftFactor_mul_of_isLeftNormalIn hAB hNorm b a]
  exact rightFactor_mul_apply hAB _ b

private lemma mul_mul_eq_of_comm {a₁ b₁ a₂ b₂ c : M} (h : b₁ * a₂ = c * b₁) :
    (a₁ * c) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by
  calc
    (a₁ * c) * (b₁ * b₂) = a₁ * (c * b₁) * b₂ := by simp only [mul_assoc]
    _ = a₁ * (b₁ * a₂) * b₂ := by rw [← h]
    _ = (a₁ * b₁) * (a₂ * b₂) := by rw [← mul_assoc a₁, mul_assoc (a₁ * b₁)]

/-- In a left normal factorization `(A, B)`, `rightFactor hAB` is multiplicative. -/
theorem rightFactor_map_mul_of_isLeftNormalIn (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) (m₁ m₂ : M) :
    rightFactor hAB (m₁ * m₂) = rightFactor hAB m₁ * rightFactor hAB m₂ := by
  have hprod :
      ((leftFactor hAB m₁ *
          leftFactor hAB ((rightFactor hAB m₁ : M) * (leftFactor hAB m₂ : M)) : A) : M) *
        ((rightFactor hAB m₁ * rightFactor hAB m₂ : B) : M) = m₁ * m₂ := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul,
      mul_mul_eq_of_comm (mul_eq_leftFactor_mul_of_isLeftNormalIn hAB hNorm _ _),
      leftFactor_mul_rightFactor, leftFactor_mul_rightFactor]
  rw [← hprod, rightFactor_mul_apply]

/-- For a left normal factorization `(A, B)`, the right projection bundled as `M →* B`. -/
noncomputable def rightFactorHom (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) : M →* B where
  toFun := rightFactor hAB
  map_one' := rightFactor_one hAB
  map_mul' := rightFactor_map_mul_of_isLeftNormalIn hAB hNorm

@[simp]
theorem rightFactorHom_apply (hAB : IsFactorization A B) (hNorm : IsLeftNormalIn A (B : Set M))
    (m : M) : rightFactorHom hAB hNorm m = rightFactor hAB m := rfl

/-- The left monoid action `B →* Monoid.End A` induced by a left normal factorization `(A, B)`,
defined by `b ↦ (a ↦ leftFactor hAB (b * a))`. -/
noncomputable def inducedAction (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) : B →* Monoid.End A where
  toFun b :=
    { toFun := fun a ↦ leftFactor hAB ((b : M) * (a : M))
      map_one' := by simpa using leftFactor_mul_apply hAB (1 : A) b
      map_mul' := fun a₁ a₂ ↦ by
        have hcomm := mul_eq_leftFactor_mul_of_isLeftNormalIn hAB hNorm b a₁
        have hstep : (b : M) * ((a₁ : M) * (a₂ : M)) =
            (leftFactor hAB ((b : M) * (a₁ : M)) : M) * ((b : M) * (a₂ : M)) := by
          rw [← mul_assoc]; conv_lhs => rw [hcomm]
          rw [mul_assoc]
        change leftFactor hAB ((b : M) * ((a₁ : M) * (a₂ : M))) = _
        rw [hstep, leftFactor_mul_left] }
  map_one' := MonoidHom.ext fun a ↦ by
    change leftFactor hAB ((1 : M) * (a : M)) = a
    rw [one_mul, leftFactor_self]
  map_mul' b₁ b₂ := MonoidHom.ext fun a ↦ by
    change leftFactor hAB (((b₁ : M) * (b₂ : M)) * (a : M)) =
      leftFactor hAB ((b₁ : M) * (leftFactor hAB ((b₂ : M) * (a : M)) : M))
    rw [mul_assoc, leftFactor_mul_right]

@[simp]
theorem inducedAction_apply (hAB : IsFactorization A B) (hNorm : IsLeftNormalIn A (B : Set M))
    (b : B) (a : A) : inducedAction hAB hNorm b a = leftFactor hAB ((b : M) * (a : M)) := rfl

/-- The monoid isomorphism `MonoidSemidirect (inducedAction hAB hNorm) ≃* M` induced by a left
normal factorization `(A, B)`, sending `⟨a, b⟩` to `a * b`. -/
noncomputable def semidirectMulEquivOfIsLeftNormal (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) :
    MonoidSemidirect (inducedAction hAB hNorm) ≃* M where
  toFun p := (p.left : M) * (p.right : M)
  invFun m := ⟨leftFactor hAB m, rightFactor hAB m⟩
  left_inv p := MonoidSemidirect.ext
    (leftFactor_mul_apply hAB p.left p.right) (rightFactor_mul_apply hAB p.left p.right)
  right_inv m := leftFactor_mul_rightFactor hAB m
  map_mul' p q := by
    change ((p.left * leftFactor hAB ((p.right : M) * (q.left : M)) : A) : M) *
        ((p.right * q.right : B) : M) =
      ((p.left : M) * (p.right : M)) * ((q.left : M) * (q.right : M))
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact mul_mul_eq_of_comm (mul_eq_leftFactor_mul_of_isLeftNormalIn hAB hNorm p.right q.left)

@[simp]
theorem semidirectMulEquivOfIsLeftNormal_apply (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) (p : MonoidSemidirect (inducedAction hAB hNorm)) :
    semidirectMulEquivOfIsLeftNormal hAB hNorm p = (p.left : M) * (p.right : M) := rfl

@[simp]
theorem semidirectMulEquivOfIsLeftNormal_symm_apply (hAB : IsFactorization A B)
    (hNorm : IsLeftNormalIn A (B : Set M)) (m : M) :
    (semidirectMulEquivOfIsLeftNormal hAB hNorm).symm m =
      ⟨leftFactor hAB m, rightFactor hAB m⟩ := rfl

/-- Three-way characterization of left normal monoid factorizations: for a factorization `(A, B)`,
multiplicativity of `rightFactor hAB`, left normality of `(A, B)`, and isomorphism with
`MonoidSemidirect φ` via `⟨a, b⟩ ↦ a * b` for `φ b a = leftFactor hAB (b * a)` are equivalent. -/
theorem isLeftNormalFactorization_tfae (hAB : IsFactorization A B) :
    List.TFAE
      [ ∀ m₁ m₂ : M, rightFactor hAB (m₁ * m₂) = rightFactor hAB m₁ * rightFactor hAB m₂,
        IsLeftNormalFactorization A B,
        ∃ (φ : B →* Monoid.End A),
          (∀ (b : B) (a : A), φ b a = leftFactor hAB ((b : M) * (a : M))) ∧
          ∃ e : MonoidSemidirect φ ≃* M,
            ∀ p : MonoidSemidirect φ, e p = (p.left : M) * (p.right : M) ] := by
  tfae_have 1 → 2 := fun hmul ↦ ⟨hAB, fun b hb a ha ↦ by
    have hrA : rightFactor hAB a = 1 := (Set.ext_iff.mp (mapKer_rightFactor hAB) a).mpr ha
    have hr : rightFactor hAB (b * a) = ⟨b, hb⟩ := by
      rw [hmul b a, rightFactor_self hAB ⟨b, hb⟩, hrA, mul_one]
    have hlr := leftFactor_mul_rightFactor hAB (b * a)
    rw [hr] at hlr
    exact ⟨(leftFactor hAB (b * a) : M), (leftFactor hAB (b * a)).2, hlr.symm⟩⟩
  tfae_have 2 → 3 := fun h ↦
    ⟨inducedAction hAB h.2, fun _ _ ↦ rfl,
      semidirectMulEquivOfIsLeftNormal hAB h.2, fun _ ↦ rfl⟩
  tfae_have 3 → 1 := by
    rintro ⟨φ, _, e, he⟩ m₁ m₂
    have hr : ∀ m : M, rightFactor hAB m = (e.symm m).right := fun m ↦ by
      have hm : ((e.symm m).left : M) * ((e.symm m).right : M) = m := by
        rw [← he (e.symm m), e.apply_symm_apply]
      have hrf := rightFactor_mul_apply hAB (e.symm m).left (e.symm m).right
      rwa [hm] at hrf
    rw [hr (m₁ * m₂), hr m₁, hr m₂, map_mul, MonoidSemidirect.mul_right]
  tfae_finish

/-- For a factorization `(A, B)`, `rightFactor hAB` is multiplicative iff `(A, B)` is left
normal. -/
theorem rightFactor_map_mul_iff_isLeftNormalFactorization (hAB : IsFactorization A B) :
    (∀ m₁ m₂ : M, rightFactor hAB (m₁ * m₂) = rightFactor hAB m₁ * rightFactor hAB m₂) ↔
      IsLeftNormalFactorization A B :=
  (isLeftNormalFactorization_tfae hAB).out 1 2

/-- For a factorization `(A, B)`, `rightFactor hAB` underlies a monoid homomorphism `M →* B` iff
`(A, B)` is left normal. -/
theorem exists_rightFactorHom_iff_isLeftNormalFactorization (hAB : IsFactorization A B) :
    (∃ r : M →* B, (r : M → B) = rightFactor hAB) ↔ IsLeftNormalFactorization A B := by
  rw [← rightFactor_map_mul_iff_isLeftNormalFactorization hAB]
  exact ⟨fun ⟨r, hr⟩ m₁ m₂ ↦ by rw [← hr, map_mul],
    fun hmul ↦ ⟨{ toFun := rightFactor hAB, map_one' := rightFactor_one hAB, map_mul' := hmul },
      rfl⟩⟩

/-- For a factorization `(A, B)`, `(A, B)` is left normal iff `M` is isomorphic to
`MonoidSemidirect φ` via `⟨a, b⟩ ↦ a * b` for an action `φ b a = leftFactor hAB (b * a)`. -/
theorem isLeftNormalFactorization_iff_exists_semidirectMulEquiv (hAB : IsFactorization A B) :
    IsLeftNormalFactorization A B ↔
      ∃ (φ : B →* Monoid.End A),
        (∀ (b : B) (a : A), φ b a = leftFactor hAB ((b : M) * (a : M))) ∧
        ∃ e : MonoidSemidirect φ ≃* M,
          ∀ p : MonoidSemidirect φ, e p = (p.left : M) * (p.right : M) :=
  (isLeftNormalFactorization_tfae hAB).out 2 3

/-- For a factorization `(A, B)`, `rightFactor hAB` is multiplicative iff `M` is isomorphic to
`MonoidSemidirect φ` via `⟨a, b⟩ ↦ a * b` for an action `φ b a = leftFactor hAB (b * a)`. -/
theorem rightFactor_map_mul_iff_exists_semidirectMulEquiv (hAB : IsFactorization A B) :
    (∀ m₁ m₂ : M, rightFactor hAB (m₁ * m₂) = rightFactor hAB m₁ * rightFactor hAB m₂) ↔
      ∃ (φ : B →* Monoid.End A),
        (∀ (b : B) (a : A), φ b a = leftFactor hAB ((b : M) * (a : M))) ∧
        ∃ e : MonoidSemidirect φ ≃* M,
          ∀ p : MonoidSemidirect φ, e p = (p.left : M) * (p.right : M) :=
  (isLeftNormalFactorization_tfae hAB).out 1 3

end SemidirectCharacterization

section SemidirectCorollary

universe u

/-- A monoid `M` is isomorphic to a semidirect product of monoids if and only if `M` admits a left
normal factorization. -/
theorem exists_mulEquiv_monoidSemidirect_iff (M : Type u) [Monoid M] :
    (∃ (A B : Type u) (_ : Monoid A) (_ : Monoid B) (φ : B →* Monoid.End A),
        Nonempty (M ≃* MonoidSemidirect φ)) ↔
      ∃ A B : Submonoid M, IsLeftNormalFactorization A B := by
  constructor
  · rintro ⟨A, B, _, _, φ, ⟨e⟩⟩
    exact ⟨(MonoidSemidirect.inlRange φ).map e.symm.toMonoidHom,
      (MonoidSemidirect.inrRange φ).map e.symm.toMonoidHom,
      (isLeftNormalFactorization_inlRange_inrRange φ).map_mulEquiv e.symm⟩
  · rintro ⟨A, B, h⟩
    exact ⟨A, B, inferInstance, inferInstance, inducedAction h.1 h.2,
      ⟨(semidirectMulEquivOfIsLeftNormal h.1 h.2).symm⟩⟩

end SemidirectCorollary

/-! ### Subgroup submonoids and split monoid homomorphisms -/

section SplitHomomorphisms

variable {M : Type*} [Monoid M]

/-- A submonoid `S` of `M` is a subgroup of `M` if every element of `S` is a unit in `S`. -/
def IsSubgroupSubmonoid (S : Submonoid M) : Prop :=
  ∀ x : S, IsUnit x

theorem isSubgroupSubmonoid_iff_exists_inv {S : Submonoid M} :
    IsSubgroupSubmonoid S ↔ ∀ x ∈ S, ∃ y ∈ S, x * y = 1 ∧ y * x = 1 := by
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h ⟨x, hx⟩
    refine ⟨((u⁻¹ : Sˣ) : M), (u⁻¹ : Sˣ).1.2, ?_, ?_⟩
    · simpa [hu] using congrArg (fun z : S ↦ (z : M)) u.mul_inv
    · simpa [hu] using congrArg (fun z : S ↦ (z : M)) u.inv_mul
  · obtain ⟨y, hy, hxy, hyx⟩ := h x.1 x.2
    exact ⟨⟨x, ⟨y, hy⟩, Subtype.ext hxy, Subtype.ext hyx⟩, rfl⟩

theorem isSubgroupSubmonoid_iff_units_ofUnits {S : Submonoid M} :
    IsSubgroupSubmonoid S ↔ S.units.ofUnits = S := by
  constructor
  · intro h
    refine le_antisymm S.ofUnits_units_le fun x hx ↦ ?_
    obtain ⟨u, hu⟩ := h ⟨x, hx⟩
    exact Subgroup.mem_ofUnits S.units
      (y := Units.map S.subtype u) ⟨(u : S).2, (u⁻¹ : Sˣ).1.2⟩ (congrArg Subtype.val hu)
  · intro h x
    have hx : (x : M) ∈ S.units.ofUnits := h.symm ▸ x.2
    obtain ⟨u, hu, hux⟩ := Subgroup.exists_mem_ofUnits_val_eq S.units hx
    refine ⟨⟨x, ⟨((u⁻¹ : Mˣ) : M), hu.2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change (x : M) * ((u⁻¹ : Mˣ) : M) = 1; rw [← hux, u.mul_inv]
    · change ((u⁻¹ : Mˣ) : M) * (x : M) = 1; rw [← hux, u.inv_mul]

theorem isSubgroupSubmonoid_iff_exists_subgroup {S : Submonoid M} :
    IsSubgroupSubmonoid S ↔ ∃ L : Subgroup Mˣ, L.ofUnits = S :=
  ⟨fun h ↦ ⟨S.units, isSubgroupSubmonoid_iff_units_ofUnits.mp h⟩,
    fun ⟨L, hL⟩ ↦ hL ▸ isSubgroupSubmonoid_iff_units_ofUnits.mpr
      (by rw [Subgroup.units_ofUnits_eq])⟩

/-- For every subgroup `L ≤ Mˣ`, `L.ofUnits` satisfies `IsSubgroupSubmonoid`. -/
theorem isSubgroupSubmonoid_ofUnits (L : Subgroup Mˣ) : IsSubgroupSubmonoid L.ofUnits :=
  isSubgroupSubmonoid_iff_exists_subgroup.mpr ⟨L, rfl⟩

/-- When `A` is a group, `MonoidSemidirect.inlRange φ` is a subgroup submonoid of
`MonoidSemidirect φ`. -/
theorem isSubgroupSubmonoid_inlRange {A B : Type*} [Group A] [Monoid B]
    (φ : B →* Monoid.End A) : IsSubgroupSubmonoid (MonoidSemidirect.inlRange φ) := by
  rw [isSubgroupSubmonoid_iff_exists_inv]
  rintro _ ⟨a, rfl⟩
  exact ⟨MonoidSemidirect.inl a⁻¹, ⟨a⁻¹, rfl⟩,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩

/-- Characterization of split monoid homomorphisms `p : M →* B`, `s : B →* M` (`p ∘ s = id_B`):
`MonoidHom.mker p` is a subgroup and `(MonoidHom.mker p, MonoidHom.mrange s)` is a factorization
of `M` iff elements with equal image under `p` differ on the left by a unique kernel element. -/
theorem splitHom_factorization_iff_existsUnique_ker {B : Type*} [Monoid B]
    {p : M →* B} {s : B →* M} (hps : p.comp s = MonoidHom.id B) :
    (IsSubgroupSubmonoid (MonoidHom.mker p) ∧
        IsFactorization (MonoidHom.mker p) (MonoidHom.mrange s)) ↔
      ∀ m₁ m₂ : M, p m₁ = p m₂ → ∃! k : MonoidHom.mker p, m₂ = (k : M) * m₁ := by
  set K := MonoidHom.mker p
  have hps_apply : ∀ b : B, p (s b) = b := fun b ↦ DFunLike.congr_fun hps b
  constructor
  · rintro ⟨hgrp, hfac⟩ m₁ m₂ hp
    obtain ⟨⟨k₁, b₁⟩, hm₁⟩ := hfac.2 m₁; obtain ⟨⟨k₂, b₂⟩, hm₂⟩ := hfac.2 m₂
    change (k₁ : M) * (b₁ : M) = m₁ at hm₁; change (k₂ : M) * (b₂ : M) = m₂ at hm₂
    rcases b₁.2 with ⟨x₁, hx₁⟩; rcases b₂.2 with ⟨x₂, hx₂⟩
    have hx₁_eq : x₁ = p m₁ := by rw [← hm₁, map_mul, k₁.2, one_mul, ← hx₁, hps_apply]
    have hx₂_eq : x₂ = p m₂ := by rw [← hm₂, map_mul, k₂.2, one_mul, ← hx₂, hps_apply]
    have hb_eq : b₁ = b₂ := Subtype.ext (by rw [← hx₁, ← hx₂, hx₁_eq, hx₂_eq, hp])
    subst hb_eq
    obtain ⟨u₁, hu₁⟩ := hgrp k₁
    let k : K := k₂ * ((u₁⁻¹ : Kˣ) : K)
    refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
    · have hinv : ((u₁⁻¹ : Kˣ) : M) * (k₁ : M) = 1 := by
        simpa [hu₁] using congrArg (fun z : K ↦ (z : M)) u₁.inv_mul
      change m₂ = ((k₂ * ((u₁⁻¹ : Kˣ) : K) : K) : M) * m₁
      rw [← hm₂, ← hm₁, Submonoid.coe_mul, mul_assoc, ← mul_assoc ((u₁⁻¹ : Kˣ) : M), hinv, one_mul]
    · have hEq : ((k' * k₁ : K) : M) * (b₁ : M) = (k₂ : M) * (b₁ : M) := by
        rw [Submonoid.coe_mul, mul_assoc, hm₁, ← hk', hm₂]
      have hk_prod : k' * k₁ = k₂ :=
        congrArg Prod.fst (hfac.1 (a₁ := (k' * k₁, b₁)) (a₂ := (k₂, b₁)) hEq)
      calc
        k' = k' * (u₁ : K) * ((u₁⁻¹ : Kˣ) : K) := by rw [mul_assoc, u₁.mul_inv, mul_one]
        _ = (k' * k₁) * ((u₁⁻¹ : Kˣ) : K) := by rw [hu₁]
        _ = k := by rw [hk_prod]
  · intro huniq
    have hgrp : IsSubgroupSubmonoid K := fun k ↦ by
      obtain ⟨k', hk', _⟩ := huniq (k : M) 1 (by rw [k.2, map_one])
      obtain ⟨c, _, hc_uniq⟩ := huniq (k : M) (k : M) rfl
      have hc2 : k * k' = c := hc_uniq (k * k') (by
        change (k : M) = ((k * k' : K) : M) * (k : M)
        rw [Submonoid.coe_mul, mul_assoc, hk'.symm, mul_one])
      exact ⟨⟨k, k', hc2.trans (hc_uniq 1 (one_mul _).symm).symm, Subtype.ext hk'.symm⟩, rfl⟩
    refine ⟨hgrp, ?_, ?_⟩
    · rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
      change (k₁ : M) * (b₁ : M) = (k₂ : M) * (b₂ : M) at hEq
      rcases b₁.2 with ⟨x₁, hx₁⟩; rcases b₂.2 with ⟨x₂, hx₂⟩
      have hx : x₁ = x₂ := by
        have hp_eq := congrArg p hEq
        rwa [map_mul, map_mul, k₁.2, k₂.2, one_mul, one_mul, ← hx₁, ← hx₂,
          hps_apply, hps_apply] at hp_eq
      have hb : b₁ = b₂ := Subtype.ext (by rw [← hx₁, ← hx₂, hx])
      subst hb
      have hpb : p (b₁ : M) = p ((k₁ : M) * (b₁ : M)) := by rw [map_mul, k₁.2, one_mul]
      obtain ⟨k, _, hk_uniq⟩ := huniq (b₁ : M) ((k₁ : M) * (b₁ : M)) hpb
      exact Prod.ext ((hk_uniq k₁ rfl).trans (hk_uniq k₂ hEq).symm) rfl
    · intro m
      obtain ⟨k, hk, _⟩ := huniq (s (p m)) m (hps_apply (p m))
      exact ⟨(k, ⟨s (p m), p m, rfl⟩), hk.symm⟩

/-- If `p : M →* B` satisfies the unique-kernel fiber condition, then `MonoidHom.mker p` is left
`M`-normal in `M`. -/
theorem isLeftNormalIn_mker_univ_of_existsUnique_ker {B : Type*} [Monoid B] {p : M →* B}
    (h : ∀ m₁ m₂ : M, p m₁ = p m₂ → ∃! k : MonoidHom.mker p, m₂ = (k : M) * m₁) :
    IsLeftNormalIn (MonoidHom.mker p) Set.univ := by
  intro m _ k hk
  obtain ⟨k', hk', _⟩ := h m (m * k) (by rw [map_mul, hk, mul_one])
  exact ⟨(k' : M), k'.2, hk'⟩

/-- If `p : M →* B` satisfies the unique-kernel fiber condition, then `MonoidHom.mker p` is left
`MonoidHom.mrange s`-normal in `M` for any `s : B →* M`. -/
theorem isLeftNormalIn_mker_mrange_of_existsUnique_ker {B : Type*} [Monoid B] {p : M →* B}
    (s : B →* M) (h : ∀ m₁ m₂ : M, p m₁ = p m₂ → ∃! k : MonoidHom.mker p, m₂ = (k : M) * m₁) :
    IsLeftNormalIn (MonoidHom.mker p) (MonoidHom.mrange s : Set M) :=
  (isLeftNormalIn_mker_univ_of_existsUnique_ker h).mono (Set.subset_univ _)

/-- For a split homomorphism `p : M →* B`, `s : B →* M` (`p ∘ s = id_B`), if `MonoidHom.mker p` is
a subgroup and `(MonoidHom.mker p, MonoidHom.mrange s)` is a factorization, then `MonoidHom.mker p`
is left `MonoidHom.mrange s`-normal in `M`. -/
theorem isLeftNormalIn_mker_mrange_of_splitHom_factorization {B : Type*} [Monoid B]
    {p : M →* B} {s : B →* M} (hps : p.comp s = MonoidHom.id B)
    (h : IsSubgroupSubmonoid (MonoidHom.mker p) ∧
      IsFactorization (MonoidHom.mker p) (MonoidHom.mrange s)) :
    IsLeftNormalIn (MonoidHom.mker p) (MonoidHom.mrange s : Set M) :=
  isLeftNormalIn_mker_mrange_of_existsUnique_ker s
    ((splitHom_factorization_iff_existsUnique_ker hps).mp h)

/-- For a split homomorphism `p : M →* B`, `s : B →* M` (`p ∘ s = id_B`) satisfying the
unique-kernel fiber condition, `(MonoidHom.mker p, MonoidHom.mrange s)` is a left normal
factorization of `M`. -/
theorem isLeftNormalFactorization_mker_mrange_of_splitHom {B : Type*} [Monoid B]
    {p : M →* B} {s : B →* M} (hps : p.comp s = MonoidHom.id B)
    (h : ∀ m₁ m₂ : M, p m₁ = p m₂ → ∃! k : MonoidHom.mker p, m₂ = (k : M) * m₁) :
    IsLeftNormalFactorization (MonoidHom.mker p) (MonoidHom.mrange s) :=
  ⟨((splitHom_factorization_iff_existsUnique_ker hps).mpr h).2,
    isLeftNormalIn_mker_mrange_of_existsUnique_ker s h⟩

end SplitHomomorphisms

/-! ### Left normal descent 1-cocycles and bijective correspondences -/

section LeftNormalCocycles

variable {M : Type*} [Monoid M]

/-- A left descent 1-cocycle `q : LeftDescentCocycle A` is left normal if `A` is left
`q.kerSubmonoid`-normal in `M`. -/
def LeftDescentCocycle.IsLeftNormal {A : Submonoid M} (q : LeftDescentCocycle A) : Prop :=
  IsLeftNormalIn A (q.kerSubmonoid : Set M)

theorem LeftDescentCocycle.isLeftNormal_iff {A : Submonoid M} (q : LeftDescentCocycle A) :
    q.IsLeftNormal ↔ IsLeftNormalIn A (q.kerSubmonoid : Set M) := Iff.rfl

theorem isLeftNormal_leftDescentCocycle_iff {A B : Submonoid M} (hAB : IsFactorization A B) :
    (leftDescentCocycle hAB).IsLeftNormal ↔ IsLeftNormalIn A (B : Set M) := by
  have hker : ((leftDescentCocycle hAB).kerSubmonoid : Set M) = (B : Set M) := by
    rw [LeftDescentCocycle.coe_kerSubmonoid]; exact mapKer_leftFactor hAB
  rw [LeftDescentCocycle.isLeftNormal_iff, hker]

/-- For a subgroup `L ≤ Mˣ` and a left normal `q : LeftDescentCocycle L.ofUnits`, `q.dagger`
bundled as a monoid homomorphism `M →* q.kerSubmonoid`. -/
noncomputable def LeftDescentCocycle.daggerHom {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) (hq : q.IsLeftNormal) : M →* q.kerSubmonoid where
  toFun := q.dagger
  map_one' := by rw [q.dagger_eq_rightFactor]; exact rightFactor_one _
  map_mul' m₁ m₂ := by
    rw [q.dagger_eq_rightFactor]
    exact rightFactor_map_mul_of_isLeftNormalIn
      (isFactorization_ofUnits_of_leftDescentCocycle L q) hq m₁ m₂

@[simp]
theorem LeftDescentCocycle.daggerHom_apply {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) (hq : q.IsLeftNormal) (m : M) :
    q.daggerHom hq m = q.dagger m := rfl

/-- The inclusion `q.kerSubmonoid.subtype` is a section of `q.daggerHom hq`. -/
theorem LeftDescentCocycle.daggerHom_comp_subtype {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) (hq : q.IsLeftNormal) :
    (q.daggerHom hq).comp q.kerSubmonoid.subtype = MonoidHom.id q.kerSubmonoid := by
  ext k
  change (q.dagger (k : M) : M) = (k : M)
  rw [q.dagger_eq_rightFactor, rightFactor_self]

/-- The kernel of `q.daggerHom hq` is `L.ofUnits`. -/
theorem LeftDescentCocycle.mker_daggerHom {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) (hq : q.IsLeftNormal) :
    MonoidHom.mker (q.daggerHom hq) = L.ofUnits := by
  ext m
  simp only [MonoidHom.mem_mker, LeftDescentCocycle.daggerHom_apply, q.dagger_eq_rightFactor]
  exact Set.ext_iff.mp (mapKer_rightFactor (isFactorization_ofUnits_of_leftDescentCocycle L q)) m

/-- `q.daggerHom hq` satisfies the unique-kernel fiber condition. -/
theorem LeftDescentCocycle.existsUnique_ker_daggerHom {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) (hq : q.IsLeftNormal) :
    ∀ m₁ m₂ : M, q.daggerHom hq m₁ = q.daggerHom hq m₂ →
      ∃! k : MonoidHom.mker (q.daggerHom hq), m₂ = (k : M) * m₁ := by
  refine (splitHom_factorization_iff_existsUnique_ker (q.daggerHom_comp_subtype hq)).mp ?_
  rw [q.mker_daggerHom hq, Submonoid.mrange_subtype]
  exact ⟨isSubgroupSubmonoid_ofUnits L, isFactorization_ofUnits_of_leftDescentCocycle L q⟩

end LeftNormalCocycles

section Bijection

universe u

variable (M : Type u) [Monoid M]

/-- A left normal factorization `(L.ofUnits, B)` of `M` whose first factor is a subgroup
`L ≤ Mˣ`. -/
@[ext]
structure LeftNormalGroupFactorization where
  /-- The subgroup `L ≤ Mˣ` determining the first factor `L.ofUnits`. -/
  leftSubgroup : Subgroup Mˣ
  /-- The second factor submonoid `B ≤ M`. -/
  rightSubmonoid : Submonoid M
  /-- Proof that `(L.ofUnits, B)` is a left normal factorization of `M`. -/
  is_left_normal_fac : IsLeftNormalFactorization leftSubgroup.ofUnits rightSubmonoid

/-- A left normal descent 1-cocycle `q : M → L.ofUnits` with codomain a subgroup `L ≤ Mˣ`. -/
structure LeftNormalGroupDescentCocycle where
  /-- The subgroup `L ≤ Mˣ` determining the codomain `L.ofUnits`. -/
  subgroup : Subgroup Mˣ
  /-- The left descent 1-cocycle `q : M → L.ofUnits`. -/
  cocycle : LeftDescentCocycle subgroup.ofUnits
  /-- Proof that `q` is left normal. -/
  is_left_normal : cocycle.IsLeftNormal

variable {M} in
@[ext]
theorem LeftNormalGroupDescentCocycle.ext {x y : LeftNormalGroupDescentCocycle M}
    (hL : x.subgroup = y.subgroup) (hq : ∀ m : M, (x.cocycle m : M) = (y.cocycle m : M)) :
    x = y := by
  rcases x with ⟨L₁, q₁, h₁⟩; rcases y with ⟨L₂, q₂, h₂⟩
  dsimp only at hL hq; subst hL; congr; exact LeftDescentCocycle.ext fun m ↦ Subtype.ext (hq m)

/-- Bijection between left normal factorizations of `M` with a group first factor and left normal
descent 1-cocycles on `M` with subgroup codomain. -/
noncomputable def leftNormalGroupFactorizationEquivCocycle :
    LeftNormalGroupFactorization M ≃ LeftNormalGroupDescentCocycle M where
  toFun x :=
    { subgroup := x.leftSubgroup
      cocycle := leftDescentCocycle x.is_left_normal_fac.1
      is_left_normal :=
        (isLeftNormal_leftDescentCocycle_iff x.is_left_normal_fac.1).mpr x.is_left_normal_fac.2 }
  invFun y :=
    { leftSubgroup := y.subgroup
      rightSubmonoid := y.cocycle.kerSubmonoid
      is_left_normal_fac :=
        ⟨isFactorization_ofUnits_of_leftDescentCocycle y.subgroup y.cocycle, y.is_left_normal⟩ }
  left_inv x := by
    ext
    · rfl
    · exact Set.ext_iff.mp (mapKer_leftFactor x.is_left_normal_fac.1) _
  right_inv y := by
    refine LeftNormalGroupDescentCocycle.ext rfl fun m ↦ ?_
    have h := leftFactor_mul_apply (isFactorization_ofUnits_of_leftDescentCocycle y.subgroup
      y.cocycle) (y.cocycle m) (y.cocycle.dagger m)
    rw [y.cocycle.mul_dagger] at h
    exact congrArg Subtype.val h

variable {M} in
@[simp]
theorem leftNormalGroupFactorizationEquivCocycle_apply_subgroup
    (x : LeftNormalGroupFactorization M) :
    (leftNormalGroupFactorizationEquivCocycle M x).subgroup = x.leftSubgroup := rfl

variable {M} in
/-- Underlying cocycle value of `leftNormalGroupFactorizationEquivCocycle M x`. -/
theorem leftNormalGroupFactorizationEquivCocycle_apply_cocycle
    (x : LeftNormalGroupFactorization M) (m : M) :
    ((leftNormalGroupFactorizationEquivCocycle M x).cocycle m : M) =
      (leftFactor x.is_left_normal_fac.1 m : M) := rfl

variable {M} in
@[simp]
theorem leftNormalGroupFactorizationEquivCocycle_symm_apply_leftSubgroup
    (y : LeftNormalGroupDescentCocycle M) :
    ((leftNormalGroupFactorizationEquivCocycle M).symm y).leftSubgroup = y.subgroup := rfl

variable {M} in
@[simp]
theorem leftNormalGroupFactorizationEquivCocycle_symm_apply_rightSubmonoid
    (y : LeftNormalGroupDescentCocycle M) :
    ((leftNormalGroupFactorizationEquivCocycle M).symm y).rightSubmonoid =
      y.cocycle.kerSubmonoid := rfl

/-- A split monoid retraction `p : M →* B` onto a submonoid `B ≤ M` (with section `B.subtype`)
satisfying the unique-kernel fiber condition. -/
structure SplitSubmonoidRetraction where
  /-- The image submonoid `B ≤ M`. -/
  submonoid : Submonoid M
  /-- The retraction homomorphism `p : M →* B`. -/
  retract : M →* submonoid
  /-- Section-retraction identity `p ∘ B.subtype = id_B`. -/
  retract_comp_subtype : retract.comp submonoid.subtype = MonoidHom.id submonoid
  /-- Unique-kernel fiber condition for `p`. -/
  exists_unique_ker : ∀ m₁ m₂ : M, retract m₁ = retract m₂ →
    ∃! k : MonoidHom.mker retract, m₂ = (k : M) * m₁

variable {M} in
@[ext]
theorem SplitSubmonoidRetraction.ext {x y : SplitSubmonoidRetraction M}
    (hB : x.submonoid = y.submonoid) (hp : ∀ m : M, (x.retract m : M) = (y.retract m : M)) :
    x = y := by
  rcases x with ⟨B₁, p₁, hc₁, hu₁⟩; rcases y with ⟨B₂, p₂, hc₂, hu₂⟩
  dsimp only at hB hp; subst hB; congr; exact MonoidHom.ext fun m ↦ Subtype.ext (hp m)

variable {M} in
/-- The left normal factorization `((MonoidHom.mker z.retract).units.ofUnits, z.submonoid)`
induced by a split submonoid retraction `z`. -/
theorem SplitSubmonoidRetraction.isLeftNormalFactorization (z : SplitSubmonoidRetraction M) :
    IsLeftNormalFactorization (MonoidHom.mker z.retract).units.ofUnits z.submonoid := by
  have hsplit := (splitHom_factorization_iff_existsUnique_ker z.retract_comp_subtype).mpr
    z.exists_unique_ker
  have hfac := hsplit.2; rw [Submonoid.mrange_subtype] at hfac
  have hnorm := isLeftNormalIn_mker_mrange_of_existsUnique_ker z.submonoid.subtype
    z.exists_unique_ker
  rw [Submonoid.mrange_subtype] at hnorm
  rw [isSubgroupSubmonoid_iff_units_ofUnits.mp hsplit.1]
  exact ⟨hfac, hnorm⟩

/-- Bijection between left normal descent 1-cocycles with subgroup codomain and split submonoid
retractions satisfying the unique-kernel fiber condition. -/
noncomputable def leftNormalGroupDescentCocycleEquivSubmonoidRetraction :
    LeftNormalGroupDescentCocycle M ≃ SplitSubmonoidRetraction M where
  toFun y := ⟨y.cocycle.kerSubmonoid, y.cocycle.daggerHom y.is_left_normal,
    y.cocycle.daggerHom_comp_subtype y.is_left_normal,
    y.cocycle.existsUnique_ker_daggerHom y.is_left_normal⟩
  invFun z := ⟨(MonoidHom.mker z.retract).units, leftDescentCocycle z.isLeftNormalFactorization.1,
    (isLeftNormal_leftDescentCocycle_iff z.isLeftNormalFactorization.1).mpr
      z.isLeftNormalFactorization.2⟩
  left_inv y := by
    have hL : (MonoidHom.mker (y.cocycle.daggerHom y.is_left_normal)).units = y.subgroup := by
      rw [y.cocycle.mker_daggerHom y.is_left_normal, Subgroup.units_ofUnits_eq]
    refine LeftNormalGroupDescentCocycle.ext hL fun m ↦ ?_
    set z : SplitSubmonoidRetraction M := ⟨y.cocycle.kerSubmonoid,
      y.cocycle.daggerHom y.is_left_normal, y.cocycle.daggerHom_comp_subtype y.is_left_normal,
      y.cocycle.existsUnique_ker_daggerHom y.is_left_normal⟩
    have ha : (y.cocycle m : M) ∈ (MonoidHom.mker z.retract).units.ofUnits := by
      change (y.cocycle m : M) ∈
        (MonoidHom.mker (y.cocycle.daggerHom y.is_left_normal)).units.ofUnits
      rw [hL]; exact (y.cocycle m).2
    have hmul := leftFactor_mul_apply z.isLeftNormalFactorization.1 ⟨_, ha⟩ (y.cocycle.dagger m)
    rw [y.cocycle.mul_dagger] at hmul
    exact congrArg Subtype.val hmul
  right_inv z := by
    refine SplitSubmonoidRetraction.ext
      (SetLike.coe_injective (mapKer_leftFactor z.isLeftNormalFactorization.1)) fun m ↦ ?_
    set hfac := z.isLeftNormalFactorization.1
    set l := leftFactor hfac m; set r := rightFactor hfac m
    have hlr : (l : M) * (r : M) = m := leftFactor_mul_rightFactor hfac m
    have hdag : ((leftDescentCocycle hfac).dagger m : M) = (r : M) :=
      (Subgroup.isUnit_of_mem_ofUnits (MonoidHom.mker z.retract).units l.2).mul_left_cancel
        (((leftDescentCocycle hfac).mul_dagger m).trans hlr.symm)
    have hr_fix : z.retract (r : M) = r := DFunLike.congr_fun z.retract_comp_subtype r
    have hrm : z.retract m = r := by
      rw [← hlr, map_mul, (MonoidHom.mker z.retract).ofUnits_units_le l.2, hr_fix, one_mul]
    change ((leftDescentCocycle hfac).dagger m : M) = (z.retract m : M)
    rw [hdag, hrm]

variable {M} in
@[simp]
theorem leftNormalGroupDescentCocycleEquivSubmonoidRetraction_apply_submonoid
    (y : LeftNormalGroupDescentCocycle M) :
    (leftNormalGroupDescentCocycleEquivSubmonoidRetraction M y).submonoid =
      y.cocycle.kerSubmonoid := rfl

variable {M} in
/-- Underlying retraction value of `leftNormalGroupDescentCocycleEquivSubmonoidRetraction M y`. -/
theorem leftNormalGroupDescentCocycleEquivSubmonoidRetraction_apply_retract
    (y : LeftNormalGroupDescentCocycle M) (m : M) :
    ((leftNormalGroupDescentCocycleEquivSubmonoidRetraction M y).retract m : M) =
      (y.cocycle.dagger m : M) := rfl

/-- Bijection between left normal group factorizations and split submonoid retractions satisfying
the unique-kernel fiber condition. -/
noncomputable def leftNormalGroupFactorizationEquivSubmonoidRetraction :
    LeftNormalGroupFactorization M ≃ SplitSubmonoidRetraction M :=
  (leftNormalGroupFactorizationEquivCocycle M).trans
    (leftNormalGroupDescentCocycleEquivSubmonoidRetraction M)

/-- A split epimorphism of monoids `B →s M →p B` (`p ∘ s = id_B`, with `B` in the same universe as
`M`) satisfying the unique-kernel fiber condition. -/
structure SplitMonoidEpi where
  /-- The codomain monoid `B`. -/
  codomain : Type u
  /-- The monoid structure on `codomain`. -/
  [instMonoid : Monoid codomain]
  /-- The epimorphism `p : M →* codomain`. -/
  proj : M →* codomain
  /-- The section `s : codomain →* M`. -/
  sect : codomain →* M
  /-- Section-projection identity `p ∘ s = id`. -/
  proj_comp_sect : proj.comp sect = MonoidHom.id codomain
  /-- Unique-kernel fiber condition for `proj`. -/
  exists_unique_ker : ∀ m₁ m₂ : M, proj m₁ = proj m₂ →
    ∃! k : MonoidHom.mker proj, m₂ = (k : M) * m₁

attribute [local instance] SplitMonoidEpi.instMonoid

variable {M} in
/-- The section of a `SplitMonoidEpi M` is injective. -/
theorem SplitMonoidEpi.sect_injective (e : SplitMonoidEpi M) : Function.Injective e.sect :=
  Function.LeftInverse.injective fun b ↦ DFunLike.congr_fun e.proj_comp_sect b

variable {M} in
/-- Two split epimorphisms `e₁, e₂ : SplitMonoidEpi M` are isomorphic if there is a monoid
isomorphism `φ : e₁.codomain ≃* e₂.codomain` commuting with projections and sections. -/
def SplitMonoidEpi.IsIso (e₁ e₂ : SplitMonoidEpi M) : Prop :=
  ∃ φ : e₁.codomain ≃* e₂.codomain,
    φ.toMonoidHom.comp e₁.proj = e₂.proj ∧ e₂.sect.comp φ.toMonoidHom = e₁.sect

/-- Isomorphism of split epimorphisms is an equivalence relation on `SplitMonoidEpi M`. -/
theorem splitMonoidEpi_isIso_equivalence :
    Equivalence (SplitMonoidEpi.IsIso (M := M)) where
  refl _ := ⟨MulEquiv.refl _, MonoidHom.ext fun _ ↦ rfl, MonoidHom.ext fun _ ↦ rfl⟩
  symm := by
    rintro e₁ e₂ ⟨φ, hp, hs⟩
    simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hp hs
    exact ⟨φ.symm, MonoidHom.ext fun m ↦ by simp [← hp m],
      MonoidHom.ext fun b ↦ by simp [← hs (φ.symm b)]⟩
  trans := by
    rintro e₁ e₂ e₃ ⟨φ, hp₁, hs₁⟩ ⟨ψ, hp₂, hs₂⟩
    simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hp₁ hs₁ hp₂ hs₂
    exact ⟨φ.trans ψ, MonoidHom.ext fun m ↦ by simp [hp₁ m, hp₂ m],
      MonoidHom.ext fun b ↦ by simp [hs₂ (φ b), hs₁ b]⟩

/-- Setoid on `SplitMonoidEpi M` given by isomorphism of split epimorphisms. -/
def splitMonoidEpiSetoid : Setoid (SplitMonoidEpi M) where
  r := SplitMonoidEpi.IsIso
  iseqv := splitMonoidEpi_isIso_equivalence M

/-- Isomorphism classes of split epimorphisms of monoids over `M` satisfying the unique-kernel
fiber condition. -/
def SplitEpiQuotient : Type (u + 1) :=
  Quotient (splitMonoidEpiSetoid M)

variable {M} in
/-- The canonical split submonoid retraction associated to a split epimorphism `e`. -/
def SplitMonoidEpi.toSubmonoidRetraction (e : SplitMonoidEpi M) : SplitSubmonoidRetraction M where
  submonoid := MonoidHom.mrange e.sect
  retract := e.sect.mrangeRestrict.comp e.proj
  retract_comp_subtype := by
    ext x; rcases x.2 with ⟨b, hb⟩
    have hps : e.proj (e.sect b) = b := DFunLike.congr_fun e.proj_comp_sect b
    change e.sect (e.proj x.1) = x.1; rw [← hb, hps]
  exists_unique_ker := fun m₁ m₂ hEq ↦ by
    have hp : e.proj m₁ = e.proj m₂ := e.sect_injective (congrArg Subtype.val hEq)
    have hmker : MonoidHom.mker (e.sect.mrangeRestrict.comp e.proj) = MonoidHom.mker e.proj := by
      ext k; simp only [MonoidHom.mem_mker, MonoidHom.comp_apply]
      exact ⟨fun hk ↦ e.sect_injective (by simpa using congrArg Subtype.val hk),
        fun hk ↦ Subtype.ext (by change e.sect (e.proj k) = 1; rw [hk, map_one])⟩
    obtain ⟨k, hk, hk_uniq⟩ := e.exists_unique_ker m₁ m₂ hp
    refine ⟨⟨k.1, hmker.symm ▸ k.2⟩, hk, fun k' hk' ↦ Subtype.ext ?_⟩
    exact congrArg (fun z : MonoidHom.mker e.proj ↦ (z : M)) (hk_uniq ⟨k'.1, hmker ▸ k'.2⟩ hk')

variable {M} in
@[simp]
theorem SplitMonoidEpi.toSubmonoidRetraction_submonoid (e : SplitMonoidEpi M) :
    e.toSubmonoidRetraction.submonoid = MonoidHom.mrange e.sect := rfl

variable {M} in
/-- Underlying value of `e.toSubmonoidRetraction.retract m` in `M`. -/
theorem SplitMonoidEpi.toSubmonoidRetraction_retract (e : SplitMonoidEpi M) (m : M) :
    (e.toSubmonoidRetraction.retract m : M) = e.sect (e.proj m) := rfl

variable {M} in
/-- View a split submonoid retraction `z : SplitSubmonoidRetraction M` as a `SplitMonoidEpi M`. -/
def SplitSubmonoidRetraction.toSplitMonoidEpi (z : SplitSubmonoidRetraction M) :
    SplitMonoidEpi M :=
  ⟨z.submonoid, z.retract, z.submonoid.subtype, z.retract_comp_subtype, z.exists_unique_ker⟩

variable {M} in
/-- Isomorphic split epimorphisms induce the same split submonoid retraction. -/
theorem SplitMonoidEpi.toSubmonoidRetraction_eq_of_isIso {e₁ e₂ : SplitMonoidEpi M}
    (h : e₁.IsIso e₂) : e₁.toSubmonoidRetraction = e₂.toSubmonoidRetraction := by
  rcases h with ⟨φ, hp, hs⟩
  simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hp hs
  refine SplitSubmonoidRetraction.ext ?_ fun m ↦ by
    change e₁.sect (e₁.proj m) = e₂.sect (e₂.proj m); rw [← hp m, hs]
  ext x; simp only [SplitMonoidEpi.toSubmonoidRetraction_submonoid, MonoidHom.mem_mrange]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨φ b, (hs b).trans hb⟩, fun ⟨b, hb⟩ ↦ ⟨φ.symm b, by simp [← hs, hb]⟩⟩

/-- Bijection between isomorphism classes of split epimorphisms over `M` satisfying the
unique-kernel fiber condition and split submonoid retractions of `M`. -/
noncomputable def splitEpiQuotientEquivSubmonoidRetraction :
    SplitEpiQuotient M ≃ SplitSubmonoidRetraction M where
  toFun := Quotient.lift SplitMonoidEpi.toSubmonoidRetraction
    fun _ _ h ↦ SplitMonoidEpi.toSubmonoidRetraction_eq_of_isIso h
  invFun z := Quotient.mk (splitMonoidEpiSetoid M) z.toSplitMonoidEpi
  left_inv q := Quotient.inductionOn q fun e ↦ Quotient.sound <| by
    change SplitMonoidEpi.IsIso e.toSubmonoidRetraction.toSplitMonoidEpi e
    let φ : e.codomain ≃* MonoidHom.mrange e.sect := MulEquiv.ofBijective e.sect.mrangeRestrict
      ⟨fun _ _ h ↦ e.sect_injective (congrArg Subtype.val h), e.sect.mrangeRestrict_surjective⟩
    exact ⟨φ.symm,
      MonoidHom.ext fun m ↦ by change φ.symm (φ (e.proj m)) = e.proj m; exact φ.symm_apply_apply _,
      MonoidHom.ext fun x ↦ by
        let x' : MonoidHom.mrange e.sect := x
        exact congrArg Subtype.val (φ.apply_symm_apply x')⟩
  right_inv z :=
    SplitSubmonoidRetraction.ext (Submonoid.mrange_subtype z.submonoid) fun _ ↦ rfl

variable {M} in
@[simp]
theorem splitEpiQuotientEquivSubmonoidRetraction_mk (e : SplitMonoidEpi M) :
    splitEpiQuotientEquivSubmonoidRetraction M (Quotient.mk (splitMonoidEpiSetoid M) e) =
      e.toSubmonoidRetraction := rfl

variable {M} in
@[simp]
theorem splitEpiQuotientEquivSubmonoidRetraction_symm_apply (z : SplitSubmonoidRetraction M) :
    (splitEpiQuotientEquivSubmonoidRetraction M).symm z =
      Quotient.mk (splitMonoidEpiSetoid M) z.toSplitMonoidEpi := rfl

/-- Bijection between left normal descent 1-cocycles with subgroup codomain and isomorphism classes
of split epimorphisms satisfying the unique-kernel fiber condition. -/
noncomputable def leftNormalGroupDescentCocycleEquivSplitEpiQuotient :
    LeftNormalGroupDescentCocycle M ≃ SplitEpiQuotient M :=
  (leftNormalGroupDescentCocycleEquivSubmonoidRetraction M).trans
    (splitEpiQuotientEquivSubmonoidRetraction M).symm

/-- Bijection between left normal group factorizations and isomorphism classes of split
epimorphisms satisfying the unique-kernel fiber condition. -/
noncomputable def leftNormalGroupFactorizationEquivSplitEpiQuotient :
    LeftNormalGroupFactorization M ≃ SplitEpiQuotient M :=
  (leftNormalGroupFactorizationEquivCocycle M).trans
    (leftNormalGroupDescentCocycleEquivSplitEpiQuotient M)

end Bijection

/-! ### Non-vacuity witness and counterexample for unquotiented split epimorphisms -/

section Examples

attribute [local instance] SplitMonoidEpi.instMonoid

/-- Every semidirect product `MonoidSemidirect φ` with `A` a group canonically inhabits
`LeftNormalGroupFactorization (MonoidSemidirect φ)`. -/
def semidirectLeftNormalGroupFactorization {A B : Type*} [Group A] [Monoid B]
    (φ : B →* Monoid.End A) : LeftNormalGroupFactorization (MonoidSemidirect φ) where
  leftSubgroup := (MonoidSemidirect.inlRange φ).units
  rightSubmonoid := MonoidSemidirect.inrRange φ
  is_left_normal_fac := by
    rw [isSubgroupSubmonoid_iff_units_ofUnits.mp (isSubgroupSubmonoid_inlRange φ)]
    exact isLeftNormalFactorization_inlRange_inrRange φ

/-- Counterexample showing that unquotiented split epimorphisms `B →s M →p B` satisfying the
unique-kernel fiber condition are not in literal bijection with left normal factorizations or left
normal descent 1-cocycles: on `M = Multiplicative (ZMod 3)`, both `(id, id)` and `(inv, inv)` have
codomain `M`, satisfy the unique-kernel fiber condition, are distinct as split epimorphisms, and
induce the same retraction, left normal descent 1-cocycle, and factorization `(⊥, ⊤)`. -/
theorem not_injective_unquotiented_splitEpi_zmodThree :
    ∃ e₁ e₂ : SplitMonoidEpi (Multiplicative (ZMod 3)),
      e₁.codomain = Multiplicative (ZMod 3) ∧
      e₂.codomain = Multiplicative (ZMod 3) ∧
      e₁ ≠ e₂ ∧
      e₁.IsIso e₂ ∧
      e₁.toSubmonoidRetraction = e₂.toSubmonoidRetraction ∧
      (leftNormalGroupDescentCocycleEquivSubmonoidRetraction _).symm e₁.toSubmonoidRetraction =
        (leftNormalGroupDescentCocycleEquivSubmonoidRetraction _).symm e₂.toSubmonoidRetraction ∧
      (leftNormalGroupFactorizationEquivSubmonoidRetraction _).symm e₁.toSubmonoidRetraction =
        (leftNormalGroupFactorizationEquivSubmonoidRetraction _).symm
          e₂.toSubmonoidRetraction := by
  let M := Multiplicative (ZMod 3)
  let invHom : M →* M :=
    { toFun := Inv.inv, map_one' := inv_one, map_mul' := fun x y ↦ mul_inv x y }
  let e₁ : SplitMonoidEpi M :=
    { codomain := M
      proj := MonoidHom.id M
      sect := MonoidHom.id M
      proj_comp_sect := rfl
      exists_unique_ker := fun m₁ m₂ hp ↦ by
        have hm : m₁ = m₂ := hp; subst hm
        exact ⟨1, (one_mul m₁).symm, fun k _ ↦ Subtype.ext k.2⟩ }
  let e₂ : SplitMonoidEpi M :=
    { codomain := M
      proj := invHom
      sect := invHom
      proj_comp_sect := MonoidHom.ext inv_inv
      exists_unique_ker := fun m₁ m₂ hp ↦ by
        have hm : m₁ = m₂ := inv_injective hp; subst hm
        exact ⟨1, (one_mul m₁).symm, fun k _ ↦ Subtype.ext (inv_eq_one.mp k.2)⟩ }
  have hne : e₁ ≠ e₂ := by
    intro h
    have hproj_heq : ∀ x y : SplitMonoidEpi M, x = y → HEq x.proj y.proj :=
      fun _ _ hxy ↦ hxy ▸ HEq.rfl
    have hproj : e₁.proj = e₂.proj := eq_of_heq (hproj_heq e₁ e₂ h)
    have h1 : Multiplicative.ofAdd (1 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ :=
      DFunLike.congr_fun hproj (Multiplicative.ofAdd (1 : ZMod 3))
    rw [← ofAdd_neg] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  have hiso : e₁.IsIso e₂ :=
    ⟨{ toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv,
       map_mul' := mul_inv },
      MonoidHom.ext fun _ ↦ rfl, MonoidHom.ext inv_inv⟩
  have hret : e₁.toSubmonoidRetraction = e₂.toSubmonoidRetraction :=
    SplitMonoidEpi.toSubmonoidRetraction_eq_of_isIso hiso
  exact ⟨e₁, e₂, rfl, rfl, hne, hiso, hret, congrArg _ hret, congrArg _ hret⟩

end Examples

end Papers.arxiv_2203_02422
