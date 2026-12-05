module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankan Shaw, Sanjit Bhowmick, Satya Bagchi,
   "Classification and count of binary linear complementary dual group codes", arXiv:2201.08548
   (v1), https://arxiv.org/abs/2201.08548. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.LCD

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Binary Group Algebras and Characterization of LCD Group Codes

This module formalizes Sections 1 and 2 of Ankan Shaw, Sanjit Bhowmick, and Satya Bagchi,
*Classification and count of binary linear complementary dual group codes* (`arXiv:2201.08548v1`),
under standard Lean axioms.

Given a finite group `G`, binary group codes are modeled as right ideals of the group algebra
`MonoidAlgebra (ZMod 2) G` equipped with the standard coefficient-wise inner product and the
anti-involution `adjoint` sending `∑ g, a_g g` to `∑ g, a_g g⁻¹`. Ordering the elements of `G` via
a bijection `σ : Fin n ≃ G` yields a linear isometry `coordEquiv σ` onto `Fin n → ZMod 2` that
identifies Hamming weight with support size and group duality with Euclidean code duality.

## Main declarations

* `IsGroupCode`, `rightIdealGen`, `indicator`, `adjoint`, `IsSelfAdjoint`, `groupInner`,
  `groupDual`, `IsLCDGroupCode`: foundational definitions and algebraic API for binary group
  codes over a finite group `G`.
* `coordEquiv`: the coordinate-ordering isomorphism `MonoidAlgebra (ZMod 2) G ≃ₗ[ZMod 2] (Fin n →
  ZMod 2)` preserving Hamming weight and Euclidean duality.
* `isLCDGroupCode_iff_map_coordEquiv_isLCD` (Lemma 2.1), `isLCD_iff_gram_isUnit` (Theorem 2.1),
  `isLCDGroupCode_iff_gramMatrix_isUnit` (Theorem 2.2): Gram-matrix characterizations of LCD codes
  and LCD group codes.
* `isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint`, `groupDual_rightIdealGen_eq`,
  `isLCDGroupCode_iff_exists_selfAdjoint_idempotent`,
  `rightIdealGen_eq_iff_of_isIdempotent_isSelfAdjoint` (Theorem 2.3): De la Cruz–Willems
  classification of LCD group codes by unique self-adjoint idempotent generators.
* `not_mem_support_of_orderOf_eq_two` (Theorem 2.4): the support of the generating self-adjoint
  idempotent of an LCD group code contains no element of order `2`.
* `isLCDGroupCode_of_subgroup_odd_card` (Theorem 2.5) and
  `odd_card_of_isLCDGroupCode_subgroup` (Theorem 2.6): a subgroup indicator generates an LCD group
  code if and only if the subgroup has odd cardinality.
-/

@[expose] public section

namespace Papers.arxiv_2201_08548

open scoped Matrix

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem finsupp_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx => simp [Finset.sum_insert hx]

/-! ### Indicators, right ideals, and adjoints -/

section IndicatorBasic

variable {G : Type*}

/-- The group-algebra indicator `∑ g ∈ S, g` of a finite subset `S : Finset G`. -/
noncomputable def indicator (S : Finset G) : MonoidAlgebra (ZMod 2) G :=
  ∑ g ∈ S, MonoidAlgebra.single g 1

/-- The `g`-coefficient of `indicator S` is `1` when `g ∈ S` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_indicator [DecidableEq G] (S : Finset G) (g : G) :
    (indicator S).coeff g = if g ∈ S then 1 else 0 := by
  rw [indicator, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g ∈ S
  · simp [hg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg, Finset.sum_eq_zero]
    intro x hx
    exact ite_eq_right_iff.mpr fun hxe ↦ absurd (hxe ▸ hx) hg

/-- The support of `indicator S` is `S`. -/
@[simp]
theorem support_coeff_indicator (S : Finset G) :
    (indicator S).coeff.support = S := by
  classical
  ext g
  simp [Finsupp.mem_support_iff, coeff_indicator]

/-- Reconstructing a binary group algebra element from the indicator of its support. -/
theorem indicator_support_coeff (a : MonoidAlgebra (ZMod 2) G) :
    indicator a.coeff.support = a := by
  ext g
  classical
  simp only [coeff_indicator, Finsupp.mem_support_iff]
  rcases zmod2_cases (a.coeff g) with h | h <;> simp [h]

end IndicatorBasic

section GroupAlgebraBasic

variable {G : Type*} [Group G]

/-- A binary group code in `MonoidAlgebra (ZMod 2) G` is a `ZMod 2`-submodule closed under right
multiplication by arbitrary elements of the group algebra (i.e. a right ideal). -/
def IsGroupCode (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) : Prop :=
  ∀ x ∈ C, ∀ r : MonoidAlgebra (ZMod 2) G, x * r ∈ C

/-- Definitional characterization of `IsGroupCode`. -/
@[simp]
theorem isGroupCode_iff {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)} :
    IsGroupCode C ↔ ∀ x ∈ C, ∀ r : MonoidAlgebra (ZMod 2) G, x * r ∈ C :=
  Iff.rfl

/-- The zero group code is a right ideal. -/
theorem isGroupCode_bot : IsGroupCode (⊥ : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) := by
  intro x hx r
  rw [Submodule.mem_bot] at hx ⊢
  simp [hx]

/-- The ambient group algebra is a right ideal. -/
theorem isGroupCode_top : IsGroupCode (⊤ : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The principal right ideal `e * F_2[G]` generated by `e : MonoidAlgebra (ZMod 2) G`. -/
noncomputable def rightIdealGen (e : MonoidAlgebra (ZMod 2) G) :
    Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) :=
  LinearMap.range (LinearMap.mulLeft (ZMod 2) e)

/-- Membership in `rightIdealGen e` means being a right multiple `e * r`. -/
@[simp, grind =]
theorem mem_rightIdealGen {e x : MonoidAlgebra (ZMod 2) G} :
    x ∈ rightIdealGen e ↔ ∃ r, e * r = x :=
  Iff.rfl

/-- Every principal right ideal `rightIdealGen e` is a group code. -/
theorem isGroupCode_rightIdealGen (e : MonoidAlgebra (ZMod 2) G) :
    IsGroupCode (rightIdealGen e) := by
  rintro x ⟨s, hs⟩ r
  dsimp at hs
  exact ⟨s * r, by simp only [LinearMap.mulLeft_apply, ← hs, mul_assoc]⟩

/-- The generator `e` belongs to `rightIdealGen e`. -/
theorem self_mem_rightIdealGen (e : MonoidAlgebra (ZMod 2) G) : e ∈ rightIdealGen e :=
  ⟨1, mul_one e⟩

/-- The group-algebra adjoint (anti-involution) sending `∑ g, a_g g` to `∑ g, a_g g⁻¹`. -/
noncomputable def adjoint (a : MonoidAlgebra (ZMod 2) G) : MonoidAlgebra (ZMod 2) G :=
  ∑ g ∈ a.coeff.support, MonoidAlgebra.single g⁻¹ (a.coeff g)

/-- The `g`-coefficient of `adjoint a` is `a.coeff g⁻¹`. -/
@[simp, grind =]
theorem coeff_adjoint (a : MonoidAlgebra (ZMod 2) G) (g : G) :
    (adjoint a).coeff g = a.coeff g⁻¹ := by
  classical
  rw [adjoint, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : a.coeff g⁻¹ = 0
  · rw [hg, Finset.sum_eq_zero]
    intro h hh
    split_ifs with hinv
    · subst hinv
      rw [inv_inv] at hg
      exact absurd hg (Finsupp.mem_support_iff.mp hh)
    · rfl
  · rw [Finset.sum_eq_single g⁻¹]
    · simp
    · intro h _ hne
      split_ifs with hinv
      · exact absurd (inv_injective (hinv.trans (inv_inv g).symm)) hne
      · rfl
    · intro hnot
      exact absurd (Finsupp.mem_support_iff.mpr hg) hnot

/-- An element `a : MonoidAlgebra (ZMod 2) G` is self-adjoint when `adjoint a = a`. -/
def IsSelfAdjoint (a : MonoidAlgebra (ZMod 2) G) : Prop :=
  adjoint a = a

/-- Definitional characterization of `IsSelfAdjoint`. -/
@[simp, grind =]
theorem isSelfAdjoint_iff {a : MonoidAlgebra (ZMod 2) G} :
    IsSelfAdjoint a ↔ adjoint a = a :=
  Iff.rfl

/-- Applying `adjoint` twice returns the original element. -/
@[simp]
theorem adjoint_adjoint (a : MonoidAlgebra (ZMod 2) G) : adjoint (adjoint a) = a := by
  ext g
  simp

/-- The adjoint of `0` is `0`. -/
@[simp]
theorem adjoint_zero : adjoint (0 : MonoidAlgebra (ZMod 2) G) = 0 := by
  ext g
  simp

/-- The adjoint of `1` is `1`. -/
@[simp]
theorem adjoint_one : adjoint (1 : MonoidAlgebra (ZMod 2) G) = 1 := by
  ext g
  classical
  simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]

/-- The adjoint of a single term `single g r` is `single g⁻¹ r`. -/
@[simp]
theorem adjoint_single (g : G) (r : ZMod 2) :
    adjoint (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  ext h
  classical
  simp only [coeff_adjoint, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g = h⁻¹
  · subst hg
    simp
  · have hg' : g⁻¹ ≠ h := fun h' ↦ hg (inv_eq_iff_eq_inv.mp h')
    simp [hg, hg']

/-- `adjoint` distributes over addition. -/
@[simp]
theorem adjoint_add (a b : MonoidAlgebra (ZMod 2) G) :
    adjoint (a + b) = adjoint a + adjoint b := by
  ext g
  simp

/-- `adjoint` distributes over subtraction. -/
@[simp]
theorem adjoint_sub (a b : MonoidAlgebra (ZMod 2) G) :
    adjoint (a - b) = adjoint a - adjoint b := by
  ext g
  simp

/-- `adjoint` is an anti-homomorphism with respect to multiplication: `adjoint (a * b) =
adjoint b * adjoint a`. -/
@[simp]
theorem adjoint_mul (a b : MonoidAlgebra (ZMod 2) G) :
    adjoint (a * b) = adjoint b * adjoint a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [add_mul, mul_add, ha₁, ha₂]
  | single g₁ r₁ =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp [mul_add, add_mul, hb₁, hb₂]
    | single g₂ r₂ =>
      simp only [MonoidAlgebra.single_mul_single, adjoint_single, mul_inv_rev,
        mul_comm r₁ r₂]

/-- The indicator of `S` is self-adjoint if and only if `S` is closed under group inversion. -/
theorem isSelfAdjoint_indicator_iff (S : Finset G) :
    IsSelfAdjoint (indicator S) ↔ ∀ g ∈ S, g⁻¹ ∈ S := by
  classical
  rw [isSelfAdjoint_iff, MonoidAlgebra.ext_iff, Finsupp.ext_iff]
  constructor
  · intro h g hg
    have h1 := h g⁻¹
    rw [coeff_adjoint, inv_inv, coeff_indicator, coeff_indicator,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot] at h1
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot] at h1
    exact one_ne_zero h1
  · intro h g
    rw [coeff_adjoint, coeff_indicator, coeff_indicator]
    by_cases hg : g ∈ S
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (h g hg) hnot]
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hg,
        ite_eq_right_iff.mpr fun hinv ↦ absurd (inv_inv g ▸ h g⁻¹ hinv) hg]

/-- Uniqueness of the generating self-adjoint idempotent of an LCD group code: two self-adjoint
idempotents generate the same right ideal if and only if they are equal. -/
theorem rightIdealGen_eq_iff_of_isIdempotent_isSelfAdjoint
    {e₁ e₂ : MonoidAlgebra (ZMod 2) G}
    (h1 : IsIdempotentElem e₁) (ha1 : IsSelfAdjoint e₁)
    (h2 : IsIdempotentElem e₂) (ha2 : IsSelfAdjoint e₂) :
    rightIdealGen e₁ = rightIdealGen e₂ ↔ e₁ = e₂ := by
  constructor
  · intro heq
    have hm1 : e₁ ∈ rightIdealGen e₂ := heq ▸ self_mem_rightIdealGen e₁
    have hm2 : e₂ ∈ rightIdealGen e₁ := heq.symm ▸ self_mem_rightIdealGen e₂
    obtain ⟨r₁, hr₁⟩ := hm1
    obtain ⟨r₂, hr₂⟩ := hm2
    dsimp at hr₁ hr₂
    have he21 : e₂ * e₁ = e₁ := by
      rw [← hr₁, ← mul_assoc, h2]
    have he12 : e₁ * e₂ = e₂ := by
      rw [← hr₂, ← mul_assoc, h1]
    have hadj := congr_arg adjoint he21
    rw [adjoint_mul, ha1, ha2, he12] at hadj
    exact hadj.symm
  · rintro rfl
    rfl

/-- If `e` is a self-adjoint idempotent in `MonoidAlgebra (ZMod 2) G`, then the support of `e`
contains no element `g` of order `2`. -/
theorem not_mem_support_of_orderOf_eq_two {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) (hadj : IsSelfAdjoint e) {g : G} (hg : orderOf g = 2) :
    g ∉ e.coeff.support := by
  classical
  intro hg_mem
  have hg_ne_one : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  have hg_sq : g * g = 1 := by
    rw [← sq, ← hg, pow_orderOf_eq_one]
  have hg_inv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg_sq
  have hcoeff_g : e.coeff g = 1 := by
    have hne : e.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg_mem
    rcases zmod2_cases (e.coeff g) with h | h
    · exact absurd h hne
    · exact h
  let f : G → ZMod 2 := fun h ↦ e.coeff h * e.coeff (h⁻¹ * g)
  have hf_inv : ∀ h : G, f (g * h) = f h := by
    intro h
    have h1 : e.coeff (g * h) = e.coeff (h⁻¹ * g) := by
      have h_adj := congr_arg (fun a ↦ a.coeff (g * h)) hadj
      simp only [coeff_adjoint, mul_inv_rev, hg_inv] at h_adj
      exact h_adj.symm
    have h2 : e.coeff ((g * h)⁻¹ * g) = e.coeff h := by
      have h_adj := congr_arg (fun a ↦ a.coeff h) hadj
      simp only [coeff_adjoint] at h_adj
      have heq : (g * h)⁻¹ * g = h⁻¹ := by
        rw [mul_inv_rev, hg_inv, mul_assoc, hg_sq, mul_one]
      rw [heq]
      exact h_adj
    simp only [f, h1, h2, mul_comm]
  let S : Finset G := e.coeff.support ∪ e.coeff.support.image (g * ·)
  have hsum_zero : ∑ h ∈ S, f h = 0 := by
    let R : Finset (Finset G) := S.image fun h : G ↦ ({h, g * h} : Finset G)
    have hS_closed : ∀ h ∈ S, g * h ∈ S := by
      intro h hh
      rcases Finset.mem_union.mp hh with hh1 | hh2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh1)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh2
        rw [← mul_assoc, hg_sq, one_mul]
        exact Finset.mem_union_left _ hk
    have hS_eq : S = R.biUnion id := by
      ext h
      simp only [R, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hh
        exact ⟨{h, g * h}, ⟨h, hh, rfl⟩, Finset.mem_insert_self h _⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, hh⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact hk
        · exact hS_closed k hk
    rw [hS_eq, Finset.sum_biUnion]
    · apply Finset.sum_eq_zero
      intro P hP
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hP
      have hneq : h ≠ g * h := fun heq ↦ hg_ne_one (mul_right_cancel ((one_mul h).trans heq)).symm
      rw [id_eq, Finset.sum_pair hneq, hf_inv h]
      exact CharTwo.add_self_eq_zero (f h)
    · intro P₁ hP₁ P₂ hP₂ hne
      obtain ⟨h₁, _, rfl⟩ := Finset.mem_image.mp hP₁
      obtain ⟨h₂, _, rfl⟩ := Finset.mem_image.mp hP₂
      have hpair : ∀ a b : G, a = g * b → ({a, g * a} : Finset G) = {b, g * b} := by
        rintro a b rfl
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [← mul_assoc, hg_sq, one_mul, or_comm]
      simp only [Function.onFun, id_eq, Finset.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx₂ | hx₂
      · rw [hx₂]
      · exact hpair x h₂ hx₂
      · exact (hpair h₂ h₁ hx₂.symm).symm
      · obtain rfl := mul_left_cancel hx₂
        rfl
  have he_sq : (e * e).coeff g = 0 := by
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
    have hrow : ∀ h₁ ∈ e.coeff.support,
        (e.coeff.sum fun h₂ r₂ ↦ if h₁ * h₂ = g then e.coeff h₁ * r₂ else 0) = f h₁ := by
      intro h₁ _
      rw [Finsupp.sum]
      by_cases hh₂ : h₁⁻¹ * g ∈ e.coeff.support
      · rw [Finset.sum_eq_single (h₁⁻¹ * g)]
        · simp [f]
        · intro h₂ _ hne
          exact ite_eq_right_iff.mpr fun hmul ↦
            absurd (eq_inv_mul_of_mul_eq hmul) hne
        · intro hnot
          exact absurd hh₂ hnot
      · have h0 : e.coeff (h₁⁻¹ * g) = 0 := Finsupp.notMem_support_iff.mp hh₂
        simp only [f, h0, mul_zero]
        apply Finset.sum_eq_zero
        intro h₂ hh₂'
        exact ite_eq_right_iff.mpr fun hmul ↦
          absurd (eq_inv_mul_of_mul_eq hmul ▸ hh₂') hh₂
    rw [Finset.sum_congr rfl hrow, Finset.sum_subset Finset.subset_union_left]
    · exact hsum_zero
    · intro h _ hnot
      simp only [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  rw [hidem, hcoeff_g] at he_sq
  exact one_ne_zero he_sq

end GroupAlgebraBasic

/-! ### Coordinate ordering isomorphism `Φ` (Section 1 & Lemma 2.1) -/

section CoordEquivBasic

variable {G : Type*}

/-- The coordinate-ordering linear isomorphism `Φ : F_2[G] ≃ₗ[ZMod 2] (Fin n → ZMod 2)` induced by
a bijection `σ : Fin n ≃ G`. -/
noncomputable def coordEquiv {n : ℕ} (σ : Fin n ≃ G) :
    MonoidAlgebra (ZMod 2) G ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun a i := a.coeff (σ i)
  invFun v := ∑ i : Fin n, MonoidAlgebra.single (σ i) (v i)
  left_inv a := by
    ext g
    classical
    change (∑ i : Fin n, MonoidAlgebra.single (σ i) (a.coeff (σ i))).coeff g = a.coeff g
    rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single (σ.symm g)]
    · simp
    · intro i _ hi
      split_ifs with h
      · exact absurd ((σ.symm_apply_eq.mpr h.symm).symm) hi
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  right_inv v := by
    ext j
    classical
    change (∑ i : Fin n, MonoidAlgebra.single (σ i) (v i)).coeff (σ j) = v j
    rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      split_ifs with h
      · exact absurd (σ.injective h) hi
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `coordEquiv σ a` at index `i` gives `a.coeff (σ i)`. -/
@[simp, grind =]
theorem coordEquiv_apply {n : ℕ} (σ : Fin n ≃ G) (a : MonoidAlgebra (ZMod 2) G) (i : Fin n) :
    coordEquiv σ a i = a.coeff (σ i) :=
  rfl

/-- Evaluating the inverse `(coordEquiv σ).symm v` at `g : G` gives `v (σ.symm g)`. -/
@[simp, grind =]
theorem coeff_coordEquiv_symm {n : ℕ} (σ : Fin n ≃ G) (v : Fin n → ZMod 2) (g : G) :
    ((coordEquiv σ).symm v).coeff g = v (σ.symm g) := by
  have h := congr_fun ((coordEquiv σ).apply_symm_apply v) (σ.symm g)
  rw [coordEquiv_apply, σ.apply_symm_apply] at h
  exact h

/-- `coordEquiv σ` transports Hamming weight to support cardinality. -/
theorem hammingNorm_coordEquiv {n : ℕ} (σ : Fin n ≃ G) (a : MonoidAlgebra (ZMod 2) G) :
    hammingNorm (coordEquiv σ a) = a.coeff.support.card := by
  classical
  change (Finset.univ.filter fun i : Fin n ↦ a.coeff (σ i) ≠ 0).card = a.coeff.support.card
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro g hg
    refine ⟨σ.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply g⟩
    simpa using Finsupp.mem_support_iff.mp hg

/-- In `ZMod 2`, every coefficient is idempotent under multiplication. -/
theorem groupInner_self_apply (a : MonoidAlgebra (ZMod 2) G) (g : G) :
    a.coeff g * a.coeff g = a.coeff g := by
  rcases zmod2_cases (a.coeff g) with h | h <;> simp [h]

end CoordEquivBasic

/-! ### Inner product, duality, Gram matrices, and subgroup criteria (Section 2) -/

section FiniteInner

variable {G : Type*} [Fintype G]

/-- The standard inner product on `MonoidAlgebra (ZMod 2) G` given by `∑ g, a_g * b_g`. -/
def groupInner (a b : MonoidAlgebra (ZMod 2) G) : ZMod 2 :=
  ∑ g : G, a.coeff g * b.coeff g

/-- `groupInner` is symmetric. -/
theorem groupInner_comm (a b : MonoidAlgebra (ZMod 2) G) :
    groupInner a b = groupInner b a := by
  simp only [groupInner, mul_comm]

/-- `groupInner` vanishes when the left argument is `0`. -/
@[simp]
theorem groupInner_zero_left (b : MonoidAlgebra (ZMod 2) G) : groupInner 0 b = 0 := by
  simp [groupInner]

/-- `groupInner` vanishes when the right argument is `0`. -/
@[simp]
theorem groupInner_zero_right (a : MonoidAlgebra (ZMod 2) G) : groupInner a 0 = 0 := by
  simp [groupInner]

/-- `groupInner` is additive in its right argument. -/
theorem groupInner_add_right (a b c : MonoidAlgebra (ZMod 2) G) :
    groupInner a (b + c) = groupInner a b + groupInner a c := by
  simp [groupInner, mul_add, Finset.sum_add_distrib]

/-- `groupInner` is `ZMod 2`-linear in its right argument. -/
theorem groupInner_smul_right (r : ZMod 2) (a b : MonoidAlgebra (ZMod 2) G) :
    groupInner a (r • b) = r * groupInner a b := by
  simp only [groupInner, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  ring

/-- Nondegeneracy of `groupInner`: if `⟪a, b⟫ = 0` for all `b`, then `a = 0`. -/
theorem eq_zero_of_forall_groupInner_eq_zero {a : MonoidAlgebra (ZMod 2) G}
    (h : ∀ b : MonoidAlgebra (ZMod 2) G, groupInner a b = 0) : a = 0 := by
  ext g
  classical
  have hg := h (MonoidAlgebra.single g 1)
  simp only [groupInner, MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero] at hg
  simpa using hg

/-- The orthogonal complement of a subspace `C` with respect to `groupInner`. -/
def groupDual (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) :
    Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) where
  carrier := {y | ∀ x ∈ C, groupInner x y = 0}
  zero_mem' x _ := groupInner_zero_right x
  add_mem' hy hz x hx := by
    rw [groupInner_add_right, hy x hx, hz x hx, add_zero]
  smul_mem' r _ hy x hx := by
    rw [groupInner_smul_right, hy x hx, mul_zero]

/-- Membership in `groupDual C` means orthogonality to every element of `C`. -/
@[simp, grind =]
theorem mem_groupDual {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)}
    {y : MonoidAlgebra (ZMod 2) G} :
    y ∈ groupDual C ↔ ∀ x ∈ C, groupInner x y = 0 :=
  Iff.rfl

/-- `coordEquiv σ` is an isometry from `groupInner` to the standard Euclidean dot product. -/
theorem dotProduct_coordEquiv {n : ℕ} (σ : Fin n ≃ G) (a b : MonoidAlgebra (ZMod 2) G) :
    coordEquiv σ a ⬝ᵥ coordEquiv σ b = groupInner a b := by
  simp only [dotProduct, coordEquiv_apply, groupInner]
  exact Equiv.sum_comp σ fun g ↦ a.coeff g * b.coeff g

/-- `coordEquiv σ` transports `groupDual C` to the Euclidean dual of `C.map (coordEquiv σ)`. -/
theorem euclideanDual_map_coordEquiv {n : ℕ} (σ : Fin n ≃ G)
    (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) :
    (C.map (coordEquiv σ).toLinearMap).euclideanDual =
      (groupDual C).map (coordEquiv σ).toLinearMap := by
  ext v
  simp only [Submodule.mem_euclideanDual, Submodule.mem_map, LinearEquiv.coe_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_groupDual]
  constructor
  · intro hv
    refine ⟨(coordEquiv σ).symm v, ?_, (coordEquiv σ).apply_symm_apply v⟩
    intro x hx
    rw [← dotProduct_coordEquiv σ, (coordEquiv σ).apply_symm_apply]
    exact hv x hx
  · rintro ⟨y, hy, rfl⟩ x hx
    rw [dotProduct_coordEquiv]
    exact hy x hx

/-- Dimension complementarity for `groupDual`: `finrank C + finrank (groupDual C) = card G`. -/
theorem finrank_add_finrank_groupDual (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (groupDual C) = Fintype.card G := by
  let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let Φ := coordEquiv σ
  have h1 : Module.finrank (ZMod 2) (C.map Φ.toLinearMap) = Module.finrank (ZMod 2) C :=
    LinearEquiv.finrank_map_eq Φ C
  have h2 : Module.finrank (ZMod 2) ((groupDual C).map Φ.toLinearMap) =
      Module.finrank (ZMod 2) (groupDual C) :=
    LinearEquiv.finrank_map_eq Φ (groupDual C)
  have h3 := Submodule.finrank_add_finrank_euclideanDual (C.map Φ.toLinearMap)
  rw [euclideanDual_map_coordEquiv, h1, h2, Fintype.card_fin] at h3
  exact h3

/-- Double dual involution: `groupDual (groupDual C) = C`. -/
theorem groupDual_groupDual (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) :
    groupDual (groupDual C) = C := by
  let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let Φ := coordEquiv σ
  apply Submodule.map_injective_of_injective Φ.injective
  rw [← euclideanDual_map_coordEquiv σ, ← euclideanDual_map_coordEquiv σ,
    Submodule.euclideanDual_euclideanDual]

end FiniteInner

section FiniteGroup

variable {G : Type*} [Group G] [Fintype G]

/-- Coefficient formula for multiplication in `MonoidAlgebra (ZMod 2) G`. -/
theorem coeff_mul_eq_sum (a b : MonoidAlgebra (ZMod 2) G) (g : G) :
    (a * b).coeff g = ∑ h : G, a.coeff h * b.coeff (h⁻¹ * g) := by
  classical
  let s : Finset (G × G) := Finset.univ.image fun h : G ↦ (h, h⁻¹ * g)
  have hs : ∀ {p : G × G}, p ∈ s ↔ p.1 * p.2 = g := by
    intro p
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩
      simp
    · intro hp
      exact ⟨p.1, Prod.ext rfl (eq_inv_mul_of_mul_eq hp).symm⟩
  rw [MonoidAlgebra.coeff_mul_antidiag a b g s hs, Finset.sum_image]
  intro h₁ _ h₂ _ h12
  exact (Prod.mk.inj h12).1

/-- Left-multiplication adjunction: `⟪a * b, c⟫ = ⟪b, adjoint a * c⟫`. -/
theorem groupInner_mul_left (a b c : MonoidAlgebra (ZMod 2) G) :
    groupInner (a * b) c = groupInner b (adjoint a * c) := by
  simp only [groupInner, coeff_mul_eq_sum, coeff_adjoint, Finset.sum_mul, Finset.mul_sum]
  have h1 : (∑ g : G, ∑ h : G, a.coeff h * b.coeff (h⁻¹ * g) * c.coeff g) =
      ∑ h : G, ∑ k : G, a.coeff h * b.coeff k * c.coeff (h * k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have h2 : (∑ k : G, ∑ u : G, b.coeff k * (a.coeff u⁻¹ * c.coeff (u⁻¹ * k))) =
      ∑ h : G, ∑ k : G, a.coeff h * b.coeff k * c.coeff (h * k) := by
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.inv_apply, inv_inv]
    ring
  rw [h1, h2]

/-- Right-multiplication adjunction: `⟪a * b, c⟫ = ⟪a, c * adjoint b⟫`. -/
theorem groupInner_mul_right (a b c : MonoidAlgebra (ZMod 2) G) :
    groupInner (a * b) c = groupInner a (c * adjoint b) := by
  simp only [groupInner, coeff_mul_eq_sum, coeff_adjoint, Finset.sum_mul, Finset.mul_sum,
    mul_inv_rev, inv_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- The dual of a binary group code is again a binary group code. -/
theorem isGroupCode_groupDual {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)}
    (hC : IsGroupCode C) : IsGroupCode (groupDual C) := by
  intro y hy r x hx
  rw [groupInner_comm, groupInner_mul_right, groupInner_comm]
  exact hy (x * adjoint r) (hC x hx (adjoint r))

/-- A binary group code `C` is linear complementary dual (LCD) when it is a right ideal
disjoint from its orthogonal complement `groupDual C`. -/
def IsLCDGroupCode (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) : Prop :=
  IsGroupCode C ∧ Disjoint C (groupDual C)

/-- Definitional characterization of `IsLCDGroupCode`. -/
@[simp, grind =]
theorem isLCDGroupCode_iff {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)} :
    IsLCDGroupCode C ↔ IsGroupCode C ∧ Disjoint C (groupDual C) :=
  Iff.rfl

/-- **Lemma 2.1**: A binary group code `C` is LCD if and only if its coordinate image
`C.map (coordEquiv σ)` is an LCD linear code in `Fin n → ZMod 2`. -/
theorem isLCDGroupCode_iff_map_coordEquiv_isLCD {n : ℕ} (σ : Fin n ≃ G)
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)} (hC : IsGroupCode C) :
    IsLCDGroupCode C ↔ (C.map (coordEquiv σ).toLinearMap).IsLCD := by
  rw [isLCDGroupCode_iff, and_iff_right hC, Submodule.isLCD_def, euclideanDual_map_coordEquiv]
  constructor
  · intro hdisj
    rw [Submodule.disjoint_def] at hdisj ⊢
    rintro _ ⟨x, hx, hxeq⟩ ⟨y, hy, hyeq⟩
    obtain rfl := (coordEquiv σ).injective (hyeq.trans hxeq.symm)
    rw [← hyeq, hdisj y hx hy, map_zero]
  · intro hdisj
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro x hx hy
    have h0 := hdisj (coordEquiv σ x) ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩
    exact (coordEquiv σ).injective (h0.trans (map_zero _).symm)

/-- **Theorem 2.1** (Massey's criterion): A binary linear code `C` with full-row-rank generator
matrix `M` is LCD if and only if `M * Mᵀ` is invertible. -/
theorem isLCD_iff_gram_isUnit {n k : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {M : Matrix (Fin k) (Fin n) (ZMod 2)} (hM : C.IsGeneratorMatrix M)
    (hli : LinearIndependent (ZMod 2) M.row) :
    C.IsLCD ↔ IsUnit (M * Mᵀ) :=
  TauCeti.LinearCode.isLCD_iff_isUnit_mul_transpose hM hli

/-- **Theorem 2.2**: A binary group code `C` with basis `b_1, ..., b_k` is LCD if and only if the
Gram matrix `(groupInner (b i) (b j))` is invertible. -/
theorem isLCDGroupCode_iff_gramMatrix_isUnit {k : ℕ}
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)} (hC : IsGroupCode C)
    {b : Fin k → MonoidAlgebra (ZMod 2) G} (hb : Module.Basis (Fin k) (ZMod 2) C)
    (hb_eq : ∀ i, (hb i : MonoidAlgebra (ZMod 2) G) = b i) :
    IsLCDGroupCode C ↔ IsUnit (Matrix.of fun i j : Fin k ↦ groupInner (b i) (b j)) := by
  let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let Φ := coordEquiv σ
  let C' : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G)) := C.map Φ.toLinearMap
  let e : C ≃ₗ[ZMod 2] C' := Φ.submoduleMap C
  let hb' : Module.Basis (Fin k) (ZMod 2) C' := hb.map e
  let M : Matrix (Fin k) (Fin (Fintype.card G)) (ZMod 2) :=
    Matrix.of fun i j ↦ (hb' i : Fin (Fintype.card G) → ZMod 2) j
  have hM : C'.IsGeneratorMatrix M := TauCeti.LinearCode.isGeneratorMatrix_of_basis hb'
  have hrow : M.row = fun i ↦ (hb' i : Fin (Fintype.card G) → ZMod 2) := by
    ext i j
    rfl
  have hli : LinearIndependent (ZMod 2) M.row := by
    rw [hrow]
    exact hb'.linearIndependent.map' C'.subtype (Submodule.ker_subtype C')
  have hgram : M * Mᵀ = Matrix.of fun i j : Fin k ↦ groupInner (b i) (b j) := by
    ext i j
    have hbi : (hb' i : Fin (Fintype.card G) → ZMod 2) = Φ (b i) := by
      change Φ (hb i).1 = Φ (b i)
      rw [hb_eq]
    have hbj : (hb' j : Fin (Fintype.card G) → ZMod 2) = Φ (b j) := by
      change Φ (hb j).1 = Φ (b j)
      rw [hb_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, hbi, hbj]
    exact dotProduct_coordEquiv σ (b i) (b j)
  rw [isLCDGroupCode_iff_map_coordEquiv_isLCD σ hC, isLCD_iff_gram_isUnit hM hli, hgram]

/-- Sufficiency of self-adjoint idempotents: if `e` is a self-adjoint idempotent in
`MonoidAlgebra (ZMod 2) G`, then `rightIdealGen e` is an LCD group code. -/
theorem isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint
    {e : MonoidAlgebra (ZMod 2) G} (hidem : IsIdempotentElem e) (hadj : IsSelfAdjoint e) :
    IsLCDGroupCode (rightIdealGen e) := by
  refine ⟨isGroupCode_rightIdealGen e, ?_⟩
  rw [Submodule.disjoint_def]
  rintro x ⟨r, hr⟩ hxdual
  dsimp at hr
  subst hr
  have he : e * (e * r) = e * r := by
    rw [← mul_assoc, hidem]
  apply eq_zero_of_forall_groupInner_eq_zero
  intro b
  rw [← he, groupInner_mul_left, hadj, groupInner_comm]
  exact hxdual (e * b) ⟨b, rfl⟩

/-- Dual ideal formula: when `e` is a self-adjoint idempotent, the orthogonal dual of
`rightIdealGen e` is `rightIdealGen (1 - e)`. -/
theorem groupDual_rightIdealGen_eq {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) (hadj : IsSelfAdjoint e) :
    groupDual (rightIdealGen e) = rightIdealGen (1 - e) := by
  ext y
  rw [mem_groupDual, mem_rightIdealGen]
  constructor
  · intro hy
    refine ⟨y, ?_⟩
    have hey : e * y = 0 := by
      apply eq_zero_of_forall_groupInner_eq_zero
      intro b
      rw [groupInner_mul_left, hadj, groupInner_comm]
      exact hy (e * b) ⟨b, rfl⟩
    calc
      (1 - e) * y = y - e * y := by rw [sub_mul, one_mul]
      _ = y := by rw [hey, sub_zero]
  · rintro ⟨s, hs⟩ _ ⟨r, hr⟩
    dsimp at hs hr
    rw [← hr, ← hs, groupInner_mul_left, hadj, ← mul_assoc, mul_sub, mul_one,
      hidem, sub_self, zero_mul, groupInner_zero_right]

/-- De la Cruz–Willems classification: a binary group code `C` is LCD if and only if
`C = rightIdealGen e` for some self-adjoint idempotent `e`. -/
theorem isLCDGroupCode_iff_exists_selfAdjoint_idempotent
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)} (hC : IsGroupCode C) :
    IsLCDGroupCode C ↔ ∃ e : MonoidAlgebra (ZMod 2) G,
      IsIdempotentElem e ∧ IsSelfAdjoint e ∧ C = rightIdealGen e := by
  constructor
  · intro hLCD
    let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
    let Φ := coordEquiv σ
    have hsup' := ((isLCDGroupCode_iff_map_coordEquiv_isLCD σ hC).mp hLCD).sup_euclideanDual_eq_top
    rw [euclideanDual_map_coordEquiv, ← Submodule.map_sup] at hsup'
    have htop : Submodule.map Φ.toLinearMap (C ⊔ groupDual C) = Submodule.map Φ.toLinearMap ⊤ :=
      hsup'.trans ((Submodule.map_top Φ.toLinearMap).trans (LinearEquiv.range Φ)).symm
    have h1 : (1 : MonoidAlgebra (ZMod 2) G) ∈ C ⊔ groupDual C := by
      rw [Submodule.map_injective_of_injective Φ.injective htop]
      exact Submodule.mem_top
    obtain ⟨e, heC, f, hfD, hef⟩ := Submodule.mem_sup.mp h1
    have hf_eq : f = 1 - e := eq_sub_of_add_eq' hef
    have hadj_e_mul : adjoint e = adjoint e * e := by
      have h0 : adjoint e * (1 - e) = 0 := by
        rw [← hf_eq]
        apply eq_zero_of_forall_groupInner_eq_zero
        intro r
        rw [groupInner_comm, ← groupInner_mul_left]
        exact hfD (e * r) (hC e heC r)
      rwa [mul_sub, mul_one, sub_eq_zero] at h0
    have h_conj := congr_arg adjoint hadj_e_mul
    rw [adjoint_adjoint, adjoint_mul, adjoint_adjoint] at h_conj
    have hadj_e : IsSelfAdjoint e := hadj_e_mul.trans h_conj.symm
    have hidem_e : IsIdempotentElem e := by
      rw [hadj_e] at h_conj
      exact h_conj.symm
    have hadj_f : adjoint f = f := by
      rw [hf_eq, adjoint_sub, adjoint_one, hadj_e]
    have hC_eq : C = rightIdealGen e := by
      ext x
      constructor
      · intro hx
        have hfx : f * x = 0 := by
          rw [← hadj_f]
          apply eq_zero_of_forall_groupInner_eq_zero
          intro r
          rw [groupInner_comm, ← groupInner_mul_left, groupInner_comm]
          exact isGroupCode_groupDual hC f hfD r x hx
        exact ⟨x, by dsimp; rw [← sub_sub_cancel 1 e, ← hf_eq, sub_mul, one_mul, hfx, sub_zero]⟩
      · rintro ⟨r, hr⟩
        dsimp at hr
        rw [← hr]
        exact hC e heC r
    exact ⟨e, hidem_e, hadj_e, hC_eq⟩
  · rintro ⟨e, hidem, hadj, rfl⟩
    exact isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj

/-- Helper formula for the square of the indicator of a subgroup `H ≤ G`. -/
theorem indicator_subgroup_mul_self (H : Subgroup G) [DecidablePred (· ∈ H)] :
    let e := indicator (Finset.univ.filter (· ∈ H))
    e * e = (Fintype.card H : ZMod 2) • e := by
  classical
  intro e
  ext g
  rw [coeff_mul_eq_sum, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [e, coeff_indicator, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hg : g ∈ H
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot, mul_one]
    have hterm : ∀ x : G,
        (if x ∈ H then (1 : ZMod 2) else 0) * (if x⁻¹ * g ∈ H then 1 else 0) =
          if x ∈ H then 1 else 0 := by
      intro x
      by_cases hx : x ∈ H
      · have hxg : x⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hx) hg
        simp [hx, hxg]
      · simp [hx]
    simp_rw [hterm]
    simp [Finset.sum_boole, Fintype.card_subtype]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hg, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ H
    · have hxg : x⁻¹ * g ∉ H := by
        intro hmem
        have : g ∈ H := by simpa using H.mul_mem hx hmem
        exact hg this
      simp [hx, hxg]
    · simp [hx]

/-- If `H` is a subgroup of `G` of odd order, then `rightIdealGen (indicator H)` is an LCD group
code. -/
theorem isLCDGroupCode_of_subgroup_odd_card (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hodd : Odd (Fintype.card H)) :
    IsLCDGroupCode (rightIdealGen (indicator (Finset.univ.filter (· ∈ H)))) := by
  classical
  let S : Finset G := Finset.univ.filter (· ∈ H)
  let e : MonoidAlgebra (ZMod 2) G := indicator S
  have hadj : IsSelfAdjoint e := by
    rw [isSelfAdjoint_indicator_iff]
    intro g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact H.inv_mem hg
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hcard : (Fintype.card H : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, htwo, zero_mul, zero_add]
  have hidem : IsIdempotentElem e := by
    change e * e = e
    rw [indicator_subgroup_mul_self H, hcard, one_smul]
  exact isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj

/-- If `H` is a subgroup of `G` and `rightIdealGen (indicator H)` is an LCD group code, then `H`
has odd cardinality. -/
theorem odd_card_of_isLCDGroupCode_subgroup (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hlcd : IsLCDGroupCode (rightIdealGen (indicator (Finset.univ.filter (· ∈ H))))) :
    Odd (Fintype.card H) := by
  classical
  by_contra hnot
  have heven : Even (Fintype.card H) := Nat.not_odd_iff_even.mp hnot
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hcard : (Fintype.card H : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, Nat.cast_add, ← two_mul, htwo, zero_mul]
  let S : Finset G := Finset.univ.filter (· ∈ H)
  let e : MonoidAlgebra (ZMod 2) G := indicator S
  have hadj : IsSelfAdjoint e := by
    rw [isSelfAdjoint_indicator_iff]
    intro g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact H.inv_mem hg
  have he_sq : e * e = 0 := by
    rw [indicator_subgroup_mul_self H, hcard, zero_smul]
  have he_mem : e ∈ rightIdealGen e := self_mem_rightIdealGen e
  have he_dual : e ∈ groupDual (rightIdealGen e) := by
    rintro _ ⟨r, hr⟩
    dsimp at hr
    rw [← hr, groupInner_mul_left, hadj, he_sq, groupInner_zero_right]
  have he_zero : e = 0 := by
    rw [isLCDGroupCode_iff, Submodule.disjoint_def] at hlcd
    exact hlcd.2 e he_mem he_dual
  have h1 := congr_arg (fun a ↦ a.coeff 1) he_zero
  simp only [e, coeff_indicator, S, Finset.mem_filter, Finset.mem_univ, true_and,
    ite_eq_left_iff.mpr fun hnot' ↦ absurd H.one_mem hnot', MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h1
  exact one_ne_zero h1

end FiniteGroup

end Papers.arxiv_2201_08548
