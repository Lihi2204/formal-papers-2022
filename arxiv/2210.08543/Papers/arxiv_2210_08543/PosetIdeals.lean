module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Order.UpperLower.Covering
public import Mathlib.Order.Birkhoff

/-!
# Poset Ideals, Birkhoff Representation, Numberings, and Graded Paths (`arXiv:2210.08543`)

Formalization of Section 1.1 and the minimal / one-dimensional ideal definitions from Section 1.2
of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`):

1. **Finite ideals distributive lattice (`FinLowerSet`)**: `SetLike`, `PartialOrder`,
   `DistribLattice`, `OrderBot`, `toFinset`, `card`, `covBy_iff`, and `card_add_one_eq_of_covBy`.
2. **Birkhoff representation bridge**: `finLowerSetEquivLowerSetFinite`,
   `distribLatticeOrderIsoFinLowerSet`, and `exists_finLowerSet_orderIso_of_finite_distribLattice`.
3. **Minimal and one-dimensional ideals**: `IsMinimalInfiniteIdeal`, `MinIdealPoset`,
   `IsOneDimIdeal`, `MinOneIdealPoset`, and `MinOneIdealPoset.toMinIdealPosetOrderEmbedding`.
4. **Numberings and graded paths**: `IdealNumbering`, `GradedIdealPath`, and
   `IdealNumbering.equivGradedIdealPath`.

## Source correspondence

`arXiv:2210.08543v1` (`main.tex`, before `\end{document}`):
- Section 1.1 (`main.tex`, lines 40–57): `FinLowerSet`, Birkhoff bridge, `IsMinimalInfiniteIdeal`,
  `IdealNumbering`, `GradedIdealPath`, `IdealNumbering.equivGradedIdealPath`.
- Section 1.2 (`main.tex`, lines 59–67): `MinIdealPoset`, `IsOneDimIdeal`, `MinOneIdealPoset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_08543

/-! ### 1. Finite Ideals Distributive Lattice -/

/-- A finite lower set (finite order ideal) in a partially ordered set `P`. -/
@[ext]
structure FinLowerSet (P : Type*) [PartialOrder P] where
  /-- The underlying lower set. -/
  toLowerSet : LowerSet P
  /-- Finiteness of the underlying carrier set. -/
  finite' : (toLowerSet : Set P).Finite

namespace FinLowerSet

variable {P : Type*} [PartialOrder P]

/-- `FinLowerSet.toLowerSet` is injective. -/
theorem toLowerSet_injective : Function.Injective (toLowerSet : FinLowerSet P → LowerSet P) :=
  fun _ _ h ↦ FinLowerSet.ext h

/-- Coercion from `FinLowerSet P` to subsets `Set P`. -/
instance instSetLike : SetLike (FinLowerSet P) P where
  coe I := (I.toLowerSet : Set P)
  coe_injective _ _ h := toLowerSet_injective (SetLike.coe_injective h)

/-- Coercion of `I.toLowerSet` to `Set P` equals coercion of `I`. -/
@[simp] lemma coe_toLowerSet (I : FinLowerSet P) : (I.toLowerSet : Set P) = I := rfl
/-- Membership in `I.toLowerSet` agrees with membership in `I`. -/
@[simp, grind =] lemma mem_toLowerSet {I : FinLowerSet P} {x : P} :
    x ∈ I.toLowerSet ↔ x ∈ I := Iff.rfl
/-- Equality of underlying lower sets characterizes equality in `FinLowerSet P`. -/
@[simp] lemma toLowerSet_inj {I J : FinLowerSet P} : I.toLowerSet = J.toLowerSet ↔ I = J :=
  toLowerSet_injective.eq_iff
/-- Coercion of `FinLowerSet.mk L hL` to `Set P` is `L`. -/
@[simp] lemma coe_mk (L : LowerSet P) (hL : (L : Set P).Finite) :
    ((⟨L, hL⟩ : FinLowerSet P) : Set P) = L := rfl
/-- Membership in `FinLowerSet.mk L hL` agrees with membership in `L`. -/
@[simp, grind =] lemma mem_mk (L : LowerSet P) (hL : (L : Set P).Finite) {x : P} :
    x ∈ (⟨L, hL⟩ : FinLowerSet P) ↔ x ∈ L := Iff.rfl

/-- Every `FinLowerSet P` has a finite underlying carrier set. -/
protected theorem finite (I : FinLowerSet P) : (I : Set P).Finite := I.finite'
/-- Every `FinLowerSet P` has a downward-closed underlying carrier set. -/
protected theorem isLowerSet (I : FinLowerSet P) : IsLowerSet (I : Set P) := I.toLowerSet.lower
/-- Downward closure of membership in `FinLowerSet P`. -/
theorem mem_of_le {I : FinLowerSet P} {x y : P} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.isLowerSet hxy hy

/-- Inclusion partial order on `FinLowerSet P` inherited from `Set P`. -/
instance instPartialOrder : PartialOrder (FinLowerSet P) := .ofSetLike (FinLowerSet P)

/-- Order comparison of underlying lower sets matches `FinLowerSet P`. -/
@[simp, grind =] lemma toLowerSet_le_iff {I J : FinLowerSet P} :
    I.toLowerSet ≤ J.toLowerSet ↔ I ≤ J := Iff.rfl
/-- Strict order comparison of underlying lower sets matches `FinLowerSet P`. -/
@[simp, grind =] lemma toLowerSet_lt_iff {I J : FinLowerSet P} :
    I.toLowerSet < J.toLowerSet ↔ I < J := Iff.rfl

/-- Binary union on `FinLowerSet P`. -/
instance instMax : Max (FinLowerSet P) where
  max I J := ⟨I.toLowerSet ⊔ J.toLowerSet, I.finite'.union J.finite'⟩

/-- Coercion of `I ⊔ J` to `Set P` is the union of `I` and `J`. -/
@[simp, norm_cast, grind =] lemma coe_sup (I J : FinLowerSet P) :
    (↑(I ⊔ J) : Set P) = (I : Set P) ∪ J := rfl
/-- Membership in `I ⊔ J` is membership in `I` or `J`. -/
@[simp, grind =] lemma mem_sup_iff {I J : FinLowerSet P} {x : P} :
    x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := Iff.rfl
/-- Underlying lower set of `I ⊔ J`. -/
@[simp] lemma toLowerSet_sup (I J : FinLowerSet P) :
    (I ⊔ J).toLowerSet = I.toLowerSet ⊔ J.toLowerSet := rfl

/-- Binary intersection on `FinLowerSet P`. -/
instance instMin : Min (FinLowerSet P) where
  min I J := ⟨I.toLowerSet ⊓ J.toLowerSet, I.finite'.subset Set.inter_subset_left⟩

/-- Coercion of `I ⊓ J` to `Set P` is the intersection of `I` and `J`. -/
@[simp, norm_cast, grind =] lemma coe_inf (I J : FinLowerSet P) :
    (↑(I ⊓ J) : Set P) = (I : Set P) ∩ J := rfl
/-- Membership in `I ⊓ J` is membership in both `I` and `J`. -/
@[simp, grind =] lemma mem_inf_iff {I J : FinLowerSet P} {x : P} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
/-- Underlying lower set of `I ⊓ J`. -/
@[simp] lemma toLowerSet_inf (I J : FinLowerSet P) :
    (I ⊓ J).toLowerSet = I.toLowerSet ⊓ J.toLowerSet := rfl

/-- Distributive lattice structure on `FinLowerSet P` pulled back from `LowerSet P`. -/
instance instDistribLattice : DistribLattice (FinLowerSet P) :=
  toLowerSet_injective.distribLattice toLowerSet .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The empty lower set is the least element `⊥` of `FinLowerSet P`. -/
instance instOrderBot : OrderBot (FinLowerSet P) where
  bot := ⟨⊥, Set.finite_empty⟩
  bot_le _ _ hx := False.elim hx

/-- The empty lower set is the default `Inhabited` element of `FinLowerSet P`. -/
instance instInhabited : Inhabited (FinLowerSet P) := ⟨⊥⟩

/-- Coercion of `⊥ : FinLowerSet P` to `Set P` is `∅`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : FinLowerSet P) : Set P) = ∅ := rfl
/-- No element belongs to `⊥ : FinLowerSet P`. -/
@[simp] lemma notMem_bot (x : P) : x ∉ (⊥ : FinLowerSet P) := id
/-- Underlying lower set of `⊥ : FinLowerSet P`. -/
@[simp] lemma toLowerSet_bot : (⊥ : FinLowerSet P).toLowerSet = ⊥ := rfl

/-- The finite carrier of `I : FinLowerSet P` as a `Finset P`. -/
noncomputable def toFinset (I : FinLowerSet P) : Finset P := I.finite'.toFinset

/-- Definitional unfolding of `FinLowerSet.toFinset`. -/
lemma toFinset_def (I : FinLowerSet P) : I.toFinset = I.finite'.toFinset := by rfl
/-- Membership in `I.toFinset` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_toFinset {I : FinLowerSet P} {x : P} : x ∈ I.toFinset ↔ x ∈ I := by
  rw [toFinset_def]; exact Set.Finite.mem_toFinset _
/-- Coercion of `I.toFinset` to `Set P` recovers `(I : Set P)`. -/
@[simp] lemma coe_toFinset (I : FinLowerSet P) : (I.toFinset : Set P) = I := by
  rw [toFinset_def]; exact Set.Finite.coe_toFinset _
/-- `toFinset` maps `⊥` to `∅`. -/
@[simp] lemma toFinset_bot : (⊥ : FinLowerSet P).toFinset = ∅ := by ext x; simp
/-- `toFinset` commutes with binary supremum `⊔`. -/
@[simp] lemma toFinset_sup [DecidableEq P] (I J : FinLowerSet P) :
    (I ⊔ J).toFinset = I.toFinset ∪ J.toFinset := by ext x; simp
/-- `toFinset` commutes with binary infimum `⊓`. -/
@[simp] lemma toFinset_inf [DecidableEq P] (I J : FinLowerSet P) :
    (I ⊓ J).toFinset = I.toFinset ∩ J.toFinset := by ext x; simp
/-- Subset inclusion on `toFinset` matches `≤` on `FinLowerSet P`. -/
@[simp] lemma toFinset_subset_iff {I J : FinLowerSet P} :
    I.toFinset ⊆ J.toFinset ↔ I ≤ J := by simp [IsConcreteLE.le_iff]
/-- Strict subset inclusion on `toFinset` matches `<` on `FinLowerSet P`. -/
@[simp] lemma toFinset_ssubset_iff {I J : FinLowerSet P} : I.toFinset ⊂ J.toFinset ↔ I < J := by
  rw [← Finset.coe_ssubset, coe_toFinset, coe_toFinset]; rfl

/-- The cardinality of a finite lower set `I : FinLowerSet P`. -/
noncomputable def card (I : FinLowerSet P) : ℕ := I.toFinset.card

/-- Definitional unfolding of `FinLowerSet.card`. -/
lemma card_def (I : FinLowerSet P) : I.card = I.toFinset.card := by rfl
/-- The empty lower set `⊥` has cardinality `0`. -/
@[simp] lemma card_bot : (⊥ : FinLowerSet P).card = 0 := by simp [card_def]
/-- Cardinality of `FinLowerSet P` is monotone with respect to inclusion. -/
lemma card_le_card_of_le {I J : FinLowerSet P} (h : I ≤ J) : I.card ≤ J.card := by
  rw [card_def, card_def]; exact Finset.card_le_card (toFinset_subset_iff.mpr h)
/-- Cardinality of `FinLowerSet P` is strictly monotone with respect to strict inclusion. -/
lemma card_lt_card_of_lt {I J : FinLowerSet P} (h : I < J) : I.card < J.card := by
  rw [card_def, card_def]; exact Finset.card_lt_card (toFinset_ssubset_iff.mpr h)

/-- Covering characterization in `FinLowerSet P`: `I₁ ⋖ I₂` if and only if `I₁` is
obtained from `I₂` by erasing a maximal element of `I₂`. -/
theorem covBy_iff {I₁ I₂ : FinLowerSet P} :
    I₁ ⋖ I₂ ↔ ∃ (t : P) (ht : Maximal (· ∈ I₂) t),
      I₁.toLowerSet = LowerSet.eraseMax I₂.toLowerSet ht := by
  refine ⟨fun hcov ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩
  · have hne : ((I₂ : Set P) \ (I₁ : Set P)).Nonempty :=
      Set.sdiff_nonempty.mpr (not_le_of_gt hcov.lt)
    obtain ⟨t, ht_diff⟩ := (I₂.finite'.subset Set.sdiff_subset).exists_maximal hne
    have ht_max : Maximal (· ∈ I₂) t :=
      ⟨ht_diff.prop.1, fun u hu htu ↦
        ht_diff.le_of_ge ⟨hu, fun hu₁ ↦ ht_diff.prop.2 (I₁.mem_of_le htu hu₁)⟩ htu⟩
    let J : FinLowerSet P := ⟨LowerSet.eraseMax I₂.toLowerSet ht_max, by
      rw [LowerSet.coe_eraseMax]; exact I₂.finite'.subset Set.sdiff_subset⟩
    have hle : I₁ ≤ J := fun x hx₁ ↦ by
      change x ∈ LowerSet.eraseMax I₂.toLowerSet ht_max
      rw [LowerSet.mem_eraseMax_iff]
      exact ⟨hcov.lt.le hx₁, fun hxt ↦ ht_diff.prop.2 (hxt ▸ hx₁)⟩
    have hlt : J < I₂ := LowerSet.eraseMax_lt I₂.toLowerSet ht_max
    exact ⟨t, ht_max, congrArg toLowerSet ((hcov.eq_or_eq hle hlt.le).resolve_right hlt.ne).symm⟩
  · have hcov_lower : I₁.toLowerSet ⋖ I₂.toLowerSet := by
      rw [h]; exact LowerSet.eraseMax_covBy I₂.toLowerSet ht
    exact ⟨hcov_lower.lt, fun J h₁ h₂ ↦ hcov_lower.2 h₁ h₂⟩

/-- A covering step `I₁ ⋖ I₂` in `FinLowerSet P` increases cardinality by `1`. -/
theorem card_add_one_eq_of_covBy {I₁ I₂ : FinLowerSet P} (h : I₁ ⋖ I₂) :
    I₁.card + 1 = I₂.card := by
  classical
  obtain ⟨t, ht, heq⟩ := covBy_iff.mp h
  have hfin : I₁.toFinset = I₂.toFinset.erase t := by
    ext x
    simp only [mem_toFinset, Finset.mem_erase]
    rw [← mem_toLowerSet, heq, LowerSet.mem_eraseMax_iff]
    exact ⟨fun ⟨hx₂, hne⟩ ↦ ⟨hne, hx₂⟩, fun ⟨hne, hx₂⟩ ↦ ⟨hx₂, hne⟩⟩
  rw [card_def, card_def, hfin]
  exact Finset.card_erase_add_one (mem_toFinset.mpr ht.prop)

end FinLowerSet

/-! ### 2. Birkhoff Representation Bridge -/

section Birkhoff

/-- For a finite partial order `P`, `FinLowerSet P` is order-isomorphic to `LowerSet P`. -/
def finLowerSetEquivLowerSetFinite (P : Type*) [PartialOrder P] [Finite P] :
    FinLowerSet P ≃o LowerSet P where
  toFun := FinLowerSet.toLowerSet
  invFun I := ⟨I, Set.toFinite (I : Set P)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Applying `finLowerSetEquivLowerSetFinite P` returns the underlying `LowerSet P`. -/
@[simp, grind =] lemma finLowerSetEquivLowerSetFinite_apply {P : Type*} [PartialOrder P]
    [Finite P] (I : FinLowerSet P) :
    finLowerSetEquivLowerSetFinite P I = I.toLowerSet := by rfl

/-- Membership in `(finLowerSetEquivLowerSetFinite P).symm I` agrees with membership in `I`. -/
@[simp, grind =] lemma mem_finLowerSetEquivLowerSetFinite_symm {P : Type*} [PartialOrder P]
    [Finite P] (I : LowerSet P) (x : P) :
    x ∈ (finLowerSetEquivLowerSetFinite P).symm I ↔ x ∈ I := by rfl

/-- Underlying `LowerSet P` of `(finLowerSetEquivLowerSetFinite P).symm I`. -/
@[simp] lemma toLowerSet_finLowerSetEquivLowerSetFinite_symm {P : Type*} [PartialOrder P]
    [Finite P] (I : LowerSet P) :
    ((finLowerSetEquivLowerSetFinite P).symm I).toLowerSet = I := by rfl

/-- Birkhoff's representation theorem for finite distributive lattices with `⊥`: `L` is
order-isomorphic to `FinLowerSet {a : L // SupIrred a}`. -/
noncomputable def distribLatticeOrderIsoFinLowerSet (L : Type*) [DistribLattice L] [OrderBot L]
    [Fintype L] : L ≃o FinLowerSet {a : L // SupIrred a} :=
  let _ := Classical.decPred (SupIrred (α := L))
  OrderIso.lowerSetSupIrred.trans (finLowerSetEquivLowerSetFinite {a : L // SupIrred a}).symm

/-- Definitional unfolding of `distribLatticeOrderIsoFinLowerSet`. -/
lemma distribLatticeOrderIsoFinLowerSet_def (L : Type*) [DistribLattice L] [OrderBot L]
    [Fintype L] :
    distribLatticeOrderIsoFinLowerSet L =
      let _ := Classical.decPred (SupIrred (α := L))
      OrderIso.lowerSetSupIrred.trans
        (finLowerSetEquivLowerSetFinite {a : L // SupIrred a}).symm := by rfl

/-- Membership characterization of `distribLatticeOrderIsoFinLowerSet L x`. -/
@[simp, grind =] lemma mem_distribLatticeOrderIsoFinLowerSet {L : Type*} [DistribLattice L]
    [OrderBot L] [Fintype L] (x : L) (b : {a : L // SupIrred a}) :
    b ∈ distribLatticeOrderIsoFinLowerSet L x ↔ (b : L) ≤ x := by rfl

/-- The inverse of `distribLatticeOrderIsoFinLowerSet L` maps a finite lower set of
sup-irreducible elements to its supremum in `L`. -/
@[simp] lemma distribLatticeOrderIsoFinLowerSet_symm_apply {L : Type*} [DistribLattice L]
    [OrderBot L] [Fintype L] (I : FinLowerSet {a : L // SupIrred a}) :
    (distribLatticeOrderIsoFinLowerSet L).symm I = I.toFinset.sup Subtype.val := by
  rw [OrderIso.symm_apply_eq]
  refine SetLike.ext fun b ↦ ?_
  rw [mem_distribLatticeOrderIsoFinLowerSet]
  refine ⟨fun hb ↦ Finset.le_sup (f := Subtype.val) (FinLowerSet.mem_toFinset.mpr hb), fun h ↦ ?_⟩
  obtain ⟨c, hc, hbc⟩ := b.2.supPrime.le_finset_sup.mp h
  exact I.mem_of_le hbc (FinLowerSet.mem_toFinset.mp hc)

/-- Existential Birkhoff representation theorem: every nonempty finite distributive lattice `L` is
order-isomorphic to `FinLowerSet P` for some finite partial order `P`. -/
theorem exists_finLowerSet_orderIso_of_finite_distribLattice.{u} (L : Type u)
    [DistribLattice L] [Finite L] [Nonempty L] :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), Nonempty (L ≃o FinLowerSet P) := by
  classical
  cases nonempty_fintype L
  let _ : OrderBot L := Fintype.toOrderBot L
  exact ⟨{a : L // SupIrred a}, inferInstance, inferInstance, ⟨distribLatticeOrderIsoFinLowerSet L⟩⟩

end Birkhoff

/-! ### 3. Minimal Infinite Ideals and One-Dimensional Minimal Ideals -/

section MinimalAndOneDim

variable {P : Type*} [PartialOrder P]

/-- A lower set `I` in a partial order `P` is a *minimal infinite ideal* if it is nonempty and
stops being a lower set whenever any single element is removed from it. -/
def IsMinimalInfiniteIdeal (I : LowerSet P) : Prop :=
  (I : Set P).Nonempty ∧ ∀ x ∈ I, ¬ IsLowerSet ((I : Set P) \ {x})

/-- Definitional characterization of `IsMinimalInfiniteIdeal`. -/
theorem isMinimalInfiniteIdeal_def (I : LowerSet P) :
    IsMinimalInfiniteIdeal I ↔ (I : Set P).Nonempty ∧ ∀ x ∈ I, ¬ IsLowerSet ((I : Set P) \ {x}) :=
  by rfl

/-- Characterization of minimal infinite ideals: `I` is a minimal infinite ideal if and only if
`I` is nonempty and has no maximal element (every `x ∈ I` lies strictly below some `y ∈ I`). -/
theorem isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt {I : LowerSet P} :
    IsMinimalInfiniteIdeal I ↔ (I : Set P).Nonempty ∧ ∀ x ∈ I, ∃ y ∈ I, x < y := by
  rw [isMinimalInfiniteIdeal_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra! hno
    refine hnot fun a b hba ha ↦ ⟨I.lower hba ha.1, fun hbx ↦ ?_⟩
    subst hbx
    exact absurd (lt_of_le_of_ne hba (ne_of_mem_of_not_mem rfl ha.2)) (hno a ha.1)
  · rintro ⟨y, hy, hxy⟩ hlow
    exact (hlow hxy.le ⟨hy, hxy.ne'⟩).2 rfl

/-- Every minimal infinite ideal is nonempty. -/
lemma IsMinimalInfiniteIdeal.nonempty {I : LowerSet P} (hI : IsMinimalInfiniteIdeal I) :
    (I : Set P).Nonempty := (isMinimalInfiniteIdeal_def I).mp hI |>.1

/-- Every minimal infinite ideal has an infinite underlying set. -/
theorem IsMinimalInfiniteIdeal.infinite {I : LowerSet P} (hI : IsMinimalInfiniteIdeal I) :
    (I : Set P).Infinite := by
  intro hfin
  obtain ⟨hne, hlt⟩ := isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp hI
  obtain ⟨x, hx_max⟩ := hfin.exists_maximal hne
  obtain ⟨y, hy, hxy⟩ := hlt x hx_max.prop
  exact hxy.not_ge (hx_max.le_of_ge hy hxy.le)

/-- A lower set `I` in `P` is a *one-dimensional minimal ideal* if it is a minimal infinite ideal
and can be written as a union of finitely many chains in `P`. -/
def IsOneDimIdeal (I : LowerSet P) : Prop :=
  IsMinimalInfiniteIdeal I ∧
    ∃ (n : ℕ) (C : Fin n → Set P), (∀ i, IsChain (· ≤ ·) (C i)) ∧ (I : Set P) = ⋃ i, C i

/-- Definitional characterization of `IsOneDimIdeal`. -/
theorem isOneDimIdeal_def (I : LowerSet P) :
    IsOneDimIdeal I ↔
      IsMinimalInfiniteIdeal I ∧
        ∃ (n : ℕ) (C : Fin n → Set P), (∀ i, IsChain (· ≤ ·) (C i)) ∧ (I : Set P) = ⋃ i, C i :=
  by rfl

/-- Every one-dimensional minimal ideal is a minimal infinite ideal. -/
theorem IsOneDimIdeal.isMinimalInfiniteIdeal {I : LowerSet P} (hI : IsOneDimIdeal I) :
    IsMinimalInfiniteIdeal I := ((isOneDimIdeal_def I).mp hI).1

/-- Every one-dimensional minimal ideal is infinite. -/
theorem IsOneDimIdeal.infinite {I : LowerSet P} (hI : IsOneDimIdeal I) :
    (I : Set P).Infinite := hI.isMinimalInfiniteIdeal.infinite

end MinimalAndOneDim

/-- The poset `Min(P)` of minimal infinite ideals of `P`, ordered by inclusion. -/
abbrev MinIdealPoset (P : Type*) [PartialOrder P] : Type _ :=
  { I : LowerSet P // IsMinimalInfiniteIdeal I }

/-- The poset `min₁(P)` of one-dimensional minimal ideals of `P`, ordered by inclusion. -/
abbrev MinOneIdealPoset (P : Type*) [PartialOrder P] : Type _ :=
  { I : LowerSet P // IsOneDimIdeal I }

/-- Canonical order embedding from `MinOneIdealPoset P` into `MinIdealPoset P`. -/
def MinOneIdealPoset.toMinIdealPosetOrderEmbedding (P : Type*) [PartialOrder P] :
    MinOneIdealPoset P ↪o MinIdealPoset P where
  toFun I := ⟨I.1, I.2.isMinimalInfiniteIdeal⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : MinIdealPoset P → LowerSet P) h)
  map_rel_iff' := Iff.rfl

/-- Evaluating `MinOneIdealPoset.toMinIdealPosetOrderEmbedding` preserves the underlying ideal. -/
@[simp, grind =] lemma MinOneIdealPoset.toMinIdealPosetOrderEmbedding_apply
    {P : Type*} [PartialOrder P] (I : MinOneIdealPoset P) :
    MinOneIdealPoset.toMinIdealPosetOrderEmbedding P I = ⟨I.1, I.2.isMinimalInfiniteIdeal⟩ := by
  rfl

/-! ### 4. Numberings, Direct Successors, and Graded Paths -/

section Numberings

/-- A numbering (tableau) of an infinite lower set `I : LowerSet P` is a bijection `ℕ ≃ I` whose
inverse strictly preserves the partial order: `x < y → toEquiv.symm x < toEquiv.symm y`. -/
@[ext]
structure IdealNumbering {P : Type*} [PartialOrder P] (I : LowerSet P) where
  /-- The underlying bijection between `ℕ` and `I`. -/
  toEquiv : ℕ ≃ I
  /-- Strict monotonicity of the inverse numbering map. -/
  strictMono_symm : ∀ ⦃x y : I⦄, x < y → toEquiv.symm x < toEquiv.symm y

namespace IdealNumbering

variable {P : Type*} [PartialOrder P] {I : LowerSet P}

/-- Coercion of `IdealNumbering I` to a function `ℕ → I`. -/
instance instFunLike : FunLike (IdealNumbering I) ℕ I where
  coe ψ := ψ.toEquiv
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; congr; exact Equiv.coe_fn_injective h

/-- Right-inverse cancellation for `IdealNumbering`. -/
@[simp] lemma apply_symm (ψ : IdealNumbering I) (x : I) : ψ (ψ.toEquiv.symm x) = x :=
  ψ.toEquiv.apply_symm_apply x
/-- Left-inverse cancellation for `IdealNumbering`. -/
@[simp] lemma symm_apply (ψ : IdealNumbering I) (n : ℕ) : ψ.toEquiv.symm (ψ n) = n :=
  ψ.toEquiv.symm_apply_apply n

/-- The `P`-valued element at index `n` under the numbering `ψ`. -/
def val (ψ : IdealNumbering I) (n : ℕ) : P := (ψ n : P)

/-- Definitional unfolding of `IdealNumbering.val`. -/
lemma val_def (ψ : IdealNumbering I) (n : ℕ) : ψ.val n = (ψ n : P) := by rfl
/-- Every value `ψ.val n` of a numbering of `I` belongs to `I`. -/
lemma val_mem (ψ : IdealNumbering I) (n : ℕ) : ψ.val n ∈ I := by rw [val_def]; exact (ψ n).2
/-- The ambient map `ψ.val : ℕ → P` of a numbering is injective. -/
lemma val_injective (ψ : IdealNumbering I) : Function.Injective ψ.val :=
  fun _ _ h ↦ ψ.toEquiv.injective (Subtype.ext (by rwa [val_def, val_def] at h))

/-- The range of `ψ.val` equals the underlying set of `I`. -/
@[simp] lemma range_val (ψ : IdealNumbering I) : Set.range ψ.val = (I : Set P) := by
  ext x
  refine ⟨fun ⟨n, h⟩ ↦ h ▸ ψ.val_mem n, fun hx ↦ ⟨ψ.toEquiv.symm ⟨x, hx⟩, by simp [val_def]⟩⟩

/-- The image of `ℕ` under a numbering `ψ : IdealNumbering I` is a lower set in `P`. -/
theorem isIdeal_range (ψ : IdealNumbering I) : IsLowerSet (Set.range ψ.val) := by
  rw [ψ.range_val]; exact I.lower

/-- The finite lower set consisting of the first `n` elements `{ψ 0, ..., ψ (n - 1)}`. -/
def prefixFinLowerSet (ψ : IdealNumbering I) (n : ℕ) : FinLowerSet P where
  toLowerSet :=
    { carrier := { x : P | ∃ k < n, ψ.val k = x }
      lower' := by
        rintro x y hyx ⟨k, hk, rfl⟩
        have hyI : y ∈ I := I.lower hyx (ψ.val_mem k)
        rcases eq_or_lt_of_le hyx with hxy | hxy
        · exact ⟨k, hk, by rw [hxy, val_def]⟩
        · exact ⟨ψ.toEquiv.symm ⟨y, hyI⟩,
            ((ψ.strictMono_symm hxy).trans_eq (ψ.symm_apply k)).trans hk, by simp [val_def]⟩ }
  finite' := by
    have hset : { x : P | ∃ k < n, ψ.val k = x } = ψ.val '' { k : ℕ | k < n } := by ext x; simp
    simpa [hset] using (Set.finite_lt_nat n).image ψ.val

/-- Membership characterization for `ψ.prefixFinLowerSet n`. -/
@[simp, grind =] lemma mem_prefixFinLowerSet (ψ : IdealNumbering I) (n : ℕ) (x : P) :
    x ∈ ψ.prefixFinLowerSet n ↔ ∃ k < n, ψ.val k = x := by rfl

/-- The `0`-th prefix finite ideal of a numbering is `⊥`. -/
@[simp] lemma prefixFinLowerSet_zero (ψ : IdealNumbering I) : ψ.prefixFinLowerSet 0 = ⊥ := by
  ext x; simp

/-- Every prefix `ψ.prefixFinLowerSet n` is contained in `I`. -/
lemma prefixFinLowerSet_le_ideal (ψ : IdealNumbering I) (n : ℕ) :
    (ψ.prefixFinLowerSet n).toLowerSet ≤ I := by
  rintro x hmem
  obtain ⟨k, _, rfl⟩ := (mem_prefixFinLowerSet ψ n x).mp hmem
  exact ψ.val_mem k

/-- The `n`-th prefix finite ideal `ψ.prefixFinLowerSet n` has cardinality `n`. -/
@[simp] lemma card_prefixFinLowerSet (ψ : IdealNumbering I) (n : ℕ) :
    (ψ.prefixFinLowerSet n).card = n := by
  classical
  have hfin : (ψ.prefixFinLowerSet n).toFinset = (Finset.range n).image ψ.val := by ext x; simp
  rw [FinLowerSet.card_def, hfin, Finset.card_image_of_injective _ ψ.val_injective,
    Finset.card_range]

/-- The union of all prefix finite ideals `ψ.prefixFinLowerSet n` recovers `I`. -/
lemma iUnion_prefixFinLowerSet (ψ : IdealNumbering I) :
    ⋃ n : ℕ, (ψ.prefixFinLowerSet n : Set P) = (I : Set P) := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_prefixFinLowerSet]
  refine ⟨fun ⟨_, k, _, h⟩ ↦ h ▸ ψ.val_mem k, fun hx ↦ ?_⟩
  let k := ψ.toEquiv.symm ⟨x, hx⟩
  exact ⟨k + 1, k, Nat.lt_succ_self k, by simp [k, val_def]⟩

/-- The element `ψ.val n` is maximal in `ψ.prefixFinLowerSet (n + 1)`. -/
lemma maximal_val_mem_prefixFinLowerSet_succ (ψ : IdealNumbering I) (n : ℕ) :
    Maximal (· ∈ ψ.prefixFinLowerSet (n + 1)) (ψ.val n) := by
  refine ⟨(mem_prefixFinLowerSet ψ (n + 1) (ψ.val n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩,
    fun y hy hny ↦ ?_⟩
  rcases (mem_prefixFinLowerSet ψ (n + 1) y).mp hy with ⟨k, hk, rfl⟩
  rcases eq_or_lt_of_le hny with heq | hlt
  · exact heq.ge
  · have h1 : ψ n < ψ k := by rw [val_def, val_def] at hlt; exact hlt
    have hn_lt_k : n < k := by simpa using ψ.strictMono_symm h1
    omega

/-- Successive prefix finite ideals of a numbering form a covering step in `FinLowerSet P`. -/
theorem prefixFinLowerSet_covBy (ψ : IdealNumbering I) (n : ℕ) :
    ψ.prefixFinLowerSet n ⋖ ψ.prefixFinLowerSet (n + 1) := by
  refine FinLowerSet.covBy_iff.mpr ⟨ψ.val n, ψ.maximal_val_mem_prefixFinLowerSet_succ n, ?_⟩
  ext x
  change x ∈ ψ.prefixFinLowerSet n ↔
    x ∈ LowerSet.eraseMax (ψ.prefixFinLowerSet (n + 1)).toLowerSet _
  rw [mem_prefixFinLowerSet, LowerSet.mem_eraseMax_iff, FinLowerSet.mem_toLowerSet,
    mem_prefixFinLowerSet]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, Nat.lt_succ_of_lt hk, hkx⟩, fun hxeq ↦ ?_⟩,
    fun ⟨⟨k, hk, hkx⟩, hne⟩ ↦ ⟨k, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun hkn ↦ ?_, hkx⟩⟩
  · have := ψ.val_injective (hkx.trans hxeq); omega
  · exact hne (hkx.symm.trans (congrArg ψ.val hkn))

/-- Direct-successor lemma: if `ψ.val n < ψ.val (n + 1)`, then `ψ.val (n + 1)` covers `ψ.val n`
in `P` (the open interval between them is empty). -/
theorem covBy_of_succ_lt (ψ : IdealNumbering I) {n : ℕ} (h : ψ.val n < ψ.val (n + 1)) :
    ψ.val n ⋖ ψ.val (n + 1) := by
  refine ⟨h, fun z hnz hzs ↦ ?_⟩
  have hzI : z ∈ I := I.lower hzs.le (ψ.val_mem (n + 1))
  let k := ψ.toEquiv.symm ⟨z, hzI⟩
  have h1 : ψ n < ⟨z, hzI⟩ := by rw [val_def] at hnz; exact hnz
  have h2 : ⟨z, hzI⟩ < ψ (n + 1) := by rw [val_def] at hzs; exact hzs
  have hnk : n < k := by simpa [k] using ψ.strictMono_symm h1
  have hks : k < n + 1 := by simpa [k] using ψ.strictMono_symm h2
  omega

end IdealNumbering

/-- A saturated infinite graded path in `FinLowerSet P` exhausting a lower set `I`. -/
@[ext]
structure GradedIdealPath {P : Type*} [PartialOrder P] (I : LowerSet P) where
  /-- The sequence of finite lower sets along the path. -/
  toFun : ℕ → FinLowerSet P
  /-- The path starts at `⊥`. -/
  zero_eq_bot : toFun 0 = ⊥
  /-- Adjacent entries form covering steps in `FinLowerSet P`. -/
  step_covBy : ∀ n : ℕ, toFun n ⋖ toFun (n + 1)
  /-- Every entry is contained in `I`. -/
  le_ideal : ∀ n : ℕ, (toFun n).toLowerSet ≤ I
  /-- The path exhausts `I`. -/
  iUnion_eq : ⋃ n : ℕ, (toFun n : Set P) = (I : Set P)

namespace GradedIdealPath

variable {P : Type*} [PartialOrder P] {I : LowerSet P}

/-- Coercion of `GradedIdealPath I` to a sequence `ℕ → FinLowerSet P`. -/
instance instFunLike : FunLike (GradedIdealPath I) ℕ (FinLowerSet P) where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

/-- Every graded ideal path is monotone with respect to `ℕ`. -/
lemma monotone (p : GradedIdealPath I) : Monotone p :=
  monotone_nat_of_le_succ fun n ↦ (p.step_covBy n).le

/-- The unique element adjoined at step `n` along a graded path `p`. -/
noncomputable def stepElem (p : GradedIdealPath I) (n : ℕ) : P :=
  Classical.choose (FinLowerSet.covBy_iff.mp (p.step_covBy n))

/-- Specification of `p.stepElem n` as the maximal element of `p (n + 1)` erased at step `n`. -/
lemma stepElem_spec (p : GradedIdealPath I) (n : ℕ) :
    ∃ ht : Maximal (· ∈ p (n + 1)) (p.stepElem n),
      (p n).toLowerSet = LowerSet.eraseMax (p (n + 1)).toLowerSet ht :=
  Classical.choose_spec (FinLowerSet.covBy_iff.mp (p.step_covBy n))

/-- The step element `p.stepElem n` belongs to `p (n + 1)`. -/
lemma stepElem_mem_succ (p : GradedIdealPath I) (n : ℕ) : p.stepElem n ∈ p (n + 1) :=
  (p.stepElem_spec n).1.prop

/-- The step element `p.stepElem n` does not belong to `p n`. -/
lemma stepElem_notMem (p : GradedIdealPath I) (n : ℕ) : p.stepElem n ∉ p n := by
  obtain ⟨ht, heq⟩ := p.stepElem_spec n
  intro hmem
  exact ((LowerSet.mem_eraseMax_iff _ _ _).mp
    (heq ▸ FinLowerSet.mem_toLowerSet.mpr hmem)).2 rfl

/-- Membership at step `n + 1` splits into step `n` and `p.stepElem n`. -/
lemma mem_succ_iff (p : GradedIdealPath I) (n : ℕ) (x : P) :
    x ∈ p (n + 1) ↔ x ∈ p n ∨ x = p.stepElem n := by
  obtain ⟨ht, heq⟩ := p.stepElem_spec n
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hx ↦ (p.step_covBy n).le hx) fun hxe ↦ hxe ▸ ht.prop⟩
  by_cases hxt : x = p.stepElem n
  · exact Or.inr hxt
  · left; change x ∈ (p n).toLowerSet; rw [heq, LowerSet.mem_eraseMax_iff]; exact ⟨hx, hxt⟩

/-- Membership in `p n` consists precisely of the first `n` step elements. -/
lemma mem_iff_exists_lt (p : GradedIdealPath I) (n : ℕ) (x : P) :
    x ∈ p n ↔ ∃ k < n, p.stepElem k = x := by
  induction n with
  | zero => change x ∈ p.toFun 0 ↔ _; rw [p.zero_eq_bot]; simp
  | succ n ih =>
    rw [p.mem_succ_iff n x, ih]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun hlt ↦ Or.inl ⟨k, hlt, hkx⟩) fun heq ↦ Or.inr (hkx ▸ heq ▸ rfl)⟩
    rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩

/-- Any element belonging to `p (n + 1)` and not to `p n` equals `p.stepElem n`. -/
lemma stepElem_eq_of_mem_succ_of_notMem (p : GradedIdealPath I) {n : ℕ} {t : P}
    (ht₁ : t ∈ p (n + 1)) (ht₂ : t ∉ p n) : t = p.stepElem n :=
  ((p.mem_succ_iff n t).mp ht₁).resolve_left ht₂

/-- Every step element `p.stepElem n` lies in the target lower set `I`. -/
lemma stepElem_mem_ideal (p : GradedIdealPath I) (n : ℕ) : p.stepElem n ∈ I :=
  p.le_ideal (n + 1) (p.stepElem_mem_succ n)

/-- The step-element map `p.stepElem : ℕ → P` is injective. -/
lemma stepElem_injective (p : GradedIdealPath I) : Function.Injective p.stepElem := by
  intro m n hmn
  wlog hlt : m < n
  · exact (lt_or_eq_of_le (not_lt.mp hlt)).elim (fun h ↦ (this p hmn.symm h).symm) Eq.symm
  exact False.elim (p.stepElem_notMem n
    (hmn ▸ p.monotone (Nat.succ_le_of_lt hlt) (p.stepElem_mem_succ m)))

/-- The step-element map of a graded ideal path surjects onto `I`. -/
lemma stepElem_surjective_ideal (p : GradedIdealPath I) :
    Function.Surjective fun n ↦ (⟨p.stepElem n, p.stepElem_mem_ideal n⟩ : I) := by
  rintro ⟨x, hx⟩
  rcases Set.mem_iUnion.mp (p.iUnion_eq ▸ hx : x ∈ ⋃ n : ℕ, (p n : Set P)) with ⟨n, hn⟩
  rcases (p.mem_iff_exists_lt n x).mp hn with ⟨k, _, hkx⟩
  exact ⟨k, Subtype.ext hkx⟩

end GradedIdealPath

namespace IdealNumbering

variable {P : Type*} [PartialOrder P] {I : LowerSet P}

private noncomputable def stepEquiv (p : GradedIdealPath I) : ℕ ≃ I :=
  Equiv.ofBijective (fun n ↦ ⟨p.stepElem n, p.stepElem_mem_ideal n⟩)
    ⟨fun _ _ h ↦ p.stepElem_injective (congrArg Subtype.val h), p.stepElem_surjective_ideal⟩

/-- Explicit bijection between numberings of an ideal `I` and saturated graded paths in
`FinLowerSet P` exhausting `I`. -/
noncomputable def equivGradedIdealPath : IdealNumbering I ≃ GradedIdealPath I where
  toFun ψ :=
    { toFun := ψ.prefixFinLowerSet
      zero_eq_bot := ψ.prefixFinLowerSet_zero
      step_covBy := ψ.prefixFinLowerSet_covBy
      le_ideal := ψ.prefixFinLowerSet_le_ideal
      iUnion_eq := ψ.iUnion_prefixFinLowerSet }
  invFun p :=
    { toEquiv := stepEquiv p
      strictMono_symm := by
        intro x y hxy
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hxy.ne ((stepEquiv p).symm.injective heq.symm)
        · have hy_eq : p.stepElem ((stepEquiv p).symm y) = y :=
            congrArg Subtype.val ((stepEquiv p).apply_symm_apply y)
          have hx_eq : p.stepElem ((stepEquiv p).symm x) = x :=
            congrArg Subtype.val ((stepEquiv p).apply_symm_apply x)
          have hx_m : (x : P) ∈ p ((stepEquiv p).symm x) := (p _).mem_of_le hxy.le
            (p.monotone (Nat.succ_le_of_lt hlt) (hy_eq ▸ p.stepElem_mem_succ _))
          exact p.stepElem_notMem ((stepEquiv p).symm x) (hx_eq.symm ▸ hx_m) }
  left_inv ψ := by
    ext n
    refine (GradedIdealPath.stepElem_eq_of_mem_succ_of_notMem _
      ((mem_prefixFinLowerSet ψ (n + 1) (ψ.val n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩)
      fun hmem ↦ ?_).symm
    obtain ⟨k, hk, hkn⟩ := (mem_prefixFinLowerSet ψ n (ψ.val n)).mp hmem
    exact hk.ne (ψ.val_injective hkn)
  right_inv p := by
    ext n x
    change x ∈ prefixFinLowerSet _ n ↔ x ∈ p n
    rw [mem_prefixFinLowerSet, p.mem_iff_exists_lt n x]; rfl

/-- Evaluating `equivGradedIdealPath ψ` at step `n` yields `ψ.prefixFinLowerSet n`. -/
@[simp, grind =] lemma equivGradedIdealPath_apply (ψ : IdealNumbering I) (n : ℕ) :
    (equivGradedIdealPath ψ) n = ψ.prefixFinLowerSet n := by rfl

/-- The `P`-valued sequence of `equivGradedIdealPath.symm p` equals `p.stepElem`. -/
@[simp, grind =] lemma equivGradedIdealPath_symm_val (p : GradedIdealPath I) (n : ℕ) :
    (equivGradedIdealPath.symm p).val n = p.stepElem n := by rfl

end IdealNumbering

end Numberings

end Papers.arxiv_2210_08543
