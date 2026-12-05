module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Young.MultidimDiagram
public import Papers.arxiv_2210_08543.PosetIdeals

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Multidimensional Young Diagrams, Irreducible 1D Ideals, and Component Isolation

Formalization of Section 1.2(b) and the finite-overlap component reduction from Section 1.3
of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`):
- **Multidimensional Young diagrams bridge**: `multidimYoungDiagramOrderIsoFinLowerSet`.
- **Coordinate operations & irreducible 1D ideals**: `dropCoord`, `insertCoord`,
  `irredOneDimIdeal`, `isMinimalInfiniteIdeal_irredOneDimIdeal`,
  `isOneDimIdeal_irredOneDimIdeal`, `finite_inter_irredOneDimIdeal`.
- **Canonical decomposition & uniqueness**: `raySet`, `irredSlice`, `irredSupport`,
  `eq_iSup_irredOneDimIdeal_irredSlice`, `irredSupport_nonempty`,
  `exists_eq_iSup_irredOneDimIdeal_of_isOneDimIdeal`, `irredSupport_unique_of_eq_iSup`.
- **Ray index, overlap isolation & prefix lengths**: `RayIndex`, `rayChain`, `overlapLowerSet`,
  `existsUnique_rayChain_of_mem_sdiff_overlap`, `rayProj`,
  `not_le_of_mem_diff_irred_sdiff_overlap`, `rayPrefixLen`.

## Source correspondence
- Section 1.2(b) (`main.tex`, lines 78–84): irreducible and
  general one-dimensional minimal ideals in `Fin d → ℕ`.
- Section 1.3 (`main.tex`, lines 124–128): finite-overlap
  component separation in `Fin d → ℕ`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_08543

/-! ### 1. Canonical Bridge to `MultidimYoungDiagram d` -/

section MultidimBridge

/-- Canonical order isomorphism between `MultidimYoungDiagram d` and `FinLowerSet (Fin d → ℕ)`. -/
noncomputable def multidimYoungDiagramOrderIsoFinLowerSet (d : ℕ) :
    MultidimYoungDiagram d ≃o FinLowerSet (Fin d → ℕ) where
  toFun D := ⟨⟨(D.cells : Set (Fin d → ℕ)), D.isLowerSet⟩, D.cells.finite_toSet⟩
  invFun I := ⟨I.toFinset, by rw [FinLowerSet.coe_toFinset]; exact I.isLowerSet⟩
  left_inv D := by ext x; simp
  right_inv I := by ext x; simp
  map_rel_iff' := by intro _ _; rfl

/-- Membership characterization for `multidimYoungDiagramOrderIsoFinLowerSet d D`. -/
@[simp, grind =] lemma mem_multidimYoungDiagramOrderIsoFinLowerSet {d : ℕ}
    {D : MultidimYoungDiagram d} {x : Fin d → ℕ} :
    x ∈ multidimYoungDiagramOrderIsoFinLowerSet d D ↔ x ∈ D := by rfl

/-- Membership characterization for `(multidimYoungDiagramOrderIsoFinLowerSet d).symm I`. -/
@[simp, grind =] lemma mem_multidimYoungDiagramOrderIsoFinLowerSet_symm {d : ℕ}
    {I : FinLowerSet (Fin d → ℕ)} {x : Fin d → ℕ} :
    x ∈ (multidimYoungDiagramOrderIsoFinLowerSet d).symm I ↔ x ∈ I := FinLowerSet.mem_toFinset

/-- `multidimYoungDiagramOrderIsoFinLowerSet` maps diagram volume to ideal cardinality. -/
@[simp] lemma card_multidimYoungDiagramOrderIsoFinLowerSet {d : ℕ} (D : MultidimYoungDiagram d) :
    (multidimYoungDiagramOrderIsoFinLowerSet d D).card = D.volume := by
  rw [FinLowerSet.card_def, MultidimYoungDiagram.volume_def]; congr 1; ext x; simp

/-- `(multidimYoungDiagramOrderIsoFinLowerSet d).symm` maps ideal cardinality to volume. -/
@[simp] lemma volume_multidimYoungDiagramOrderIsoFinLowerSet_symm {d : ℕ}
    (I : FinLowerSet (Fin d → ℕ)) :
    ((multidimYoungDiagramOrderIsoFinLowerSet d).symm I).volume = I.card := by
  rw [MultidimYoungDiagram.volume_def, FinLowerSet.card_def]; congr 1

end MultidimBridge

/-! ### 2. Coordinate Projection/Insertion and Irreducible 1D Ideals -/

section CoordAndIrred

/-- Deletion of coordinate `i : Fin d` from a vector `x : Fin d → ℕ`. -/
def dropCoord {d : ℕ} (i : Fin d) (x : Fin d → ℕ) : { j : Fin d // j ≠ i } → ℕ := fun j ↦ x j.1

/-- Definitional unfolding of `dropCoord`. -/
lemma dropCoord_def {d : ℕ} (i : Fin d) (x : Fin d → ℕ) : dropCoord i x = fun j ↦ x j.1 := by rfl

/-- Evaluating `dropCoord i x` at `j`. -/
@[simp] lemma dropCoord_apply {d : ℕ} (i : Fin d) (x : Fin d → ℕ) (j : { j : Fin d // j ≠ i }) :
    dropCoord i x j = x j.1 := by rfl

/-- Insertion of value `k : ℕ` at coordinate `i : Fin d` into `y : { j : Fin d // j ≠ i } → ℕ`. -/
def insertCoord {d : ℕ} (i : Fin d) (k : ℕ) (y : { j : Fin d // j ≠ i } → ℕ) : Fin d → ℕ :=
  fun j ↦ if hj : j = i then k else y ⟨j, hj⟩

/-- Definitional unfolding of `insertCoord`. -/
lemma insertCoord_def {d : ℕ} (i : Fin d) (k : ℕ) (y : { j : Fin d // j ≠ i } → ℕ) :
    insertCoord i k y = fun j ↦ if hj : j = i then k else y ⟨j, hj⟩ := by rfl

/-- Evaluating `insertCoord i k y` at coordinate `i` yields `k`. -/
@[simp] lemma insertCoord_apply_self {d : ℕ} (i : Fin d) (k : ℕ)
    (y : { j : Fin d // j ≠ i } → ℕ) : insertCoord i k y i = k := by simp [insertCoord_def]

/-- Evaluating `insertCoord i k y` at a coordinate `j ≠ i` recovers `y ⟨j, hj⟩`. -/
@[simp] lemma insertCoord_apply_ne {d : ℕ} (i : Fin d) (k : ℕ)
    (y : { j : Fin d // j ≠ i } → ℕ) {j : Fin d} (hj : j ≠ i) :
    insertCoord i k y j = y ⟨j, hj⟩ := by simp [insertCoord_def, hj]

/-- Dropping coordinate `i` after inserting at `i` recovers `y`. -/
@[simp] lemma dropCoord_insertCoord {d : ℕ} (i : Fin d) (k : ℕ)
    (y : { j : Fin d // j ≠ i } → ℕ) : dropCoord i (insertCoord i k y) = y := by
  ext ⟨j, hj⟩; exact insertCoord_apply_ne i k y hj

/-- Reinserting `x i` into `dropCoord i x` at `i` recovers `x`. -/
@[simp] lemma insertCoord_dropCoord {d : ℕ} (i : Fin d) (x : Fin d → ℕ) :
    insertCoord i (x i) (dropCoord i x) = x := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- Deleting a coordinate is monotone. -/
lemma dropCoord_monotone {d : ℕ} (i : Fin d) : Monotone (dropCoord i) := fun _ _ h j ↦ h j.1

/-- Inserting coordinates is monotone in both the inserted value and the remaining tuple. -/
lemma insertCoord_monotone {d : ℕ} (i : Fin d) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {y₁ y₂ : { j : Fin d // j ≠ i } → ℕ} (hy : y₁ ≤ y₂) :
    insertCoord i k₁ y₁ ≤ insertCoord i k₂ y₂ := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simpa using hk
  · simpa [hj] using hy ⟨j, hj⟩

/-- Inserting coordinate values at `i` is strictly monotone in the inserted value. -/
lemma insertCoord_strictMono_left {d : ℕ} (i : Fin d) (y : { j : Fin d // j ≠ i } → ℕ) :
    StrictMono (fun k ↦ insertCoord i k y) := fun _ _ hk ↦
  lt_of_le_of_ne (insertCoord_monotone i hk.le le_rfl) fun heq ↦
    hk.ne (by simpa using congrFun heq i)

/-- Equality characterization for `insertCoord i`. -/
@[simp] lemma insertCoord_eq_iff {d : ℕ} (i : Fin d) {k₁ k₂ : ℕ}
    {y₁ y₂ : { j : Fin d // j ≠ i } → ℕ} :
    insertCoord i k₁ y₁ = insertCoord i k₂ y₂ ↔ k₁ = k₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h i, by simpa using congrArg (dropCoord i) h⟩,
    fun ⟨hk, hy⟩ ↦ hk ▸ hy ▸ rfl⟩

/-- Order characterization for `insertCoord i`. -/
@[simp] lemma insertCoord_le_iff {d : ℕ} (i : Fin d) {k₁ k₂ : ℕ}
    {y₁ y₂ : { j : Fin d // j ≠ i } → ℕ} :
    insertCoord i k₁ y₁ ≤ insertCoord i k₂ y₂ ↔ k₁ ≤ k₂ ∧ y₁ ≤ y₂ :=
  ⟨fun h ↦ ⟨by simpa using h i, by simpa using dropCoord_monotone i h⟩,
    fun ⟨hk, hy⟩ ↦ insertCoord_monotone i hk hy⟩

/-- Irreducible one-dimensional minimal ideal in `Fin d → ℕ` associated with coordinate
`i : Fin d` and a finite lower set `ν` in the remaining `d - 1` coordinates. -/
def irredOneDimIdeal {d : ℕ} (i : Fin d) (ν : FinLowerSet ({ j : Fin d // j ≠ i } → ℕ)) :
    LowerSet (Fin d → ℕ) where
  carrier := { x : Fin d → ℕ | dropCoord i x ∈ ν }
  lower' _ _ hxy hx := ν.mem_of_le (dropCoord_monotone i hxy) hx

/-- Definitional unfolding of `irredOneDimIdeal`. -/
lemma irredOneDimIdeal_def {d : ℕ} (i : Fin d) (ν : FinLowerSet ({ j : Fin d // j ≠ i } → ℕ)) :
    irredOneDimIdeal i ν =
      ⟨{ x : Fin d → ℕ | dropCoord i x ∈ ν },
        fun _ _ hxy hx ↦ ν.mem_of_le (dropCoord_monotone i hxy) hx⟩ := by rfl

/-- Membership characterization for `irredOneDimIdeal`. -/
@[simp, grind =] lemma mem_irredOneDimIdeal {d : ℕ} (i : Fin d)
    (ν : FinLowerSet ({ j : Fin d // j ≠ i } → ℕ)) (x : Fin d → ℕ) :
    x ∈ irredOneDimIdeal i ν ↔ dropCoord i x ∈ ν := by rfl

/-- Every irreducible ideal `irredOneDimIdeal i ν` with nonempty `ν` is a minimal infinite
ideal. -/
theorem isMinimalInfiniteIdeal_irredOneDimIdeal {d : ℕ} (i : Fin d)
    (ν : FinLowerSet ({ j : Fin d // j ≠ i } → ℕ))
    (hν : (ν : Set ({ j : Fin d // j ≠ i } → ℕ)).Nonempty) :
    IsMinimalInfiniteIdeal (irredOneDimIdeal i ν) := by
  rw [isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hν
    exact ⟨insertCoord i 0 y, by
      rw [SetLike.mem_coe, mem_irredOneDimIdeal, dropCoord_insertCoord]; exact hy⟩
  · refine ⟨insertCoord i (x i + 1) (dropCoord i x), ?_, ?_⟩
    · rw [mem_irredOneDimIdeal, dropCoord_insertCoord]; exact hx
    · simpa using insertCoord_strictMono_left i (dropCoord i x) (Nat.lt_succ_self (x i))

/-- Every irreducible ideal `irredOneDimIdeal i ν` with nonempty `ν` is a one-dimensional
minimal ideal. -/
theorem isOneDimIdeal_irredOneDimIdeal {d : ℕ} (i : Fin d)
    (ν : FinLowerSet ({ j : Fin d // j ≠ i } → ℕ))
    (hν : (ν : Set ({ j : Fin d // j ≠ i } → ℕ)).Nonempty) :
    IsOneDimIdeal (irredOneDimIdeal i ν) := by
  classical
  rw [isOneDimIdeal_def]
  refine ⟨isMinimalInfiniteIdeal_irredOneDimIdeal i ν hν, ?_⟩
  let e := ν.toFinset.equivFin
  refine ⟨ν.toFinset.card, fun k ↦ { x : Fin d → ℕ | dropCoord i x = (e.symm k).1 },
    fun k x₁ hx₁ x₂ hx₂ _ ↦ ?_, ?_⟩
  · change dropCoord i x₁ = (e.symm k).1 at hx₁; change dropCoord i x₂ = (e.symm k).1 at hx₂
    rcases le_total (x₁ i) (x₂ i) with hle | hle
    · left; rw [← insertCoord_dropCoord i x₁, ← insertCoord_dropCoord i x₂, hx₁, hx₂]
      exact insertCoord_monotone i hle le_rfl
    · right; rw [← insertCoord_dropCoord i x₁, ← insertCoord_dropCoord i x₂, hx₁, hx₂]
      exact insertCoord_monotone i hle le_rfl
  · ext x
    simp only [SetLike.mem_coe, mem_irredOneDimIdeal, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨e ⟨dropCoord i x, FinLowerSet.mem_toFinset.mpr hx⟩, by simp⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    have hmem := (e.symm k).2
    rw [FinLowerSet.mem_toFinset] at hmem; exact hk ▸ hmem

/-- The intersection of two irreducible ideals along distinct coordinates `i₁ ≠ i₂` is finite. -/
theorem finite_inter_irredOneDimIdeal {d : ℕ} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂)
    (ν₁ : FinLowerSet ({ j : Fin d // j ≠ i₁ } → ℕ))
    (ν₂ : FinLowerSet ({ j : Fin d // j ≠ i₂ } → ℕ)) :
    ((irredOneDimIdeal i₁ ν₁ : Set (Fin d → ℕ)) ∩
      (irredOneDimIdeal i₂ ν₂ : Set (Fin d → ℕ))).Finite := by
  let φ : (Fin d → ℕ) → ℕ × ({ j : Fin d // j ≠ i₁ } → ℕ) := fun x ↦ (x i₁, dropCoord i₁ x)
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
    have h1 : x₁ i₁ = x₂ i₁ := congrArg Prod.fst h
    have h2 : dropCoord i₁ x₁ = dropCoord i₁ x₂ := congrArg Prod.snd h
    rw [← insertCoord_dropCoord i₁ x₁, ← insertCoord_dropCoord i₁ x₂, h1, h2]
  let S₁ : Set ℕ := (fun y : { j : Fin d // j ≠ i₂ } → ℕ ↦ y ⟨i₁, hne⟩) '' (ν₂ : Set _)
  have himg : φ '' ((irredOneDimIdeal i₁ ν₁ : Set (Fin d → ℕ)) ∩
      (irredOneDimIdeal i₂ ν₂ : Set (Fin d → ℕ))) ⊆ S₁ ×ˢ (ν₁ : Set _) := by
    rintro p ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨⟨dropCoord i₂ x, hx₂, rfl⟩, hx₁⟩
  exact Set.Finite.of_finite_image (((ν₂.finite.image _).prod ν₁.finite).subset himg) hφ_inj.injOn

end CoordAndIrred

/-! ### 3. Canonical Component Decomposition and Uniqueness -/

section Decomposition

/-- The set of `(d - 1)`-dimensional cross-sections whose full `i`-coordinate rays lie in `I`. -/
def raySet {d : ℕ} (I : LowerSet (Fin d → ℕ)) (i : Fin d) :
    Set ({ j : Fin d // j ≠ i } → ℕ) := { y | ∀ k : ℕ, insertCoord i k y ∈ I }

/-- Definitional unfolding of `raySet`. -/
lemma raySet_def {d : ℕ} (I : LowerSet (Fin d → ℕ)) (i : Fin d) :
    raySet I i = { y | ∀ k : ℕ, insertCoord i k y ∈ I } := by rfl

/-- Membership characterization for `raySet`. -/
lemma mem_raySet {d : ℕ} (I : LowerSet (Fin d → ℕ)) (i : Fin d)
    (y : { j : Fin d // j ≠ i } → ℕ) : y ∈ raySet I i ↔ ∀ k : ℕ, insertCoord i k y ∈ I := by rfl

/-- Every `raySet I i` is a lower set in `{ j : Fin d // j ≠ i } → ℕ`. -/
theorem raySet_isLowerSet {d : ℕ} (I : LowerSet (Fin d → ℕ)) (i : Fin d) :
    IsLowerSet (raySet I i) :=
  fun _ _ hy hy₂ k ↦ I.lower (insertCoord_monotone i le_rfl hy) (hy₂ k)

private lemma l1Sum_lt_of_lt {d : ℕ} {x y : Fin d → ℕ} (h : x < y) :
    (∑ j : Fin d, x j) < ∑ j : Fin d, y j := by
  obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp h
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin d)), x j < y j := by
    by_contra! hge; exact hnot fun j ↦ hge j (Finset.mem_univ j)
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) hex

private lemma l1Sum_insertCoord {d : ℕ} (i : Fin d) (k : ℕ)
    (y : { j : Fin d // j ≠ i } → ℕ) :
    (∑ j : Fin d, insertCoord i k y j) = k + ∑ j : { j : Fin d // j ≠ i }, y j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (insertCoord i k y) (Finset.mem_univ i),
    insertCoord_apply_self]
  congr 1
  exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    (fun j hj ↦ insertCoord_apply_ne i k y (Finset.mem_erase.mp hj).1)

private lemma card_slice_le_of_isOneDimIdeal {d : ℕ} {I : LowerSet (Fin d → ℕ)}
    {m : ℕ} {C : Fin m → Set (Fin d → ℕ)} (hC : ∀ r, IsChain (· ≤ ·) (C r))
    (hI : (I : Set (Fin d → ℕ)) = ⋃ r, C r)
    (k : ℕ) {s : Finset (Fin d → ℕ)} (hs : ∀ x ∈ s, x ∈ I ∧ ∑ j : Fin d, x j = k) :
    s.card ≤ m := by
  have hr : ∀ x : s, ∃ r : Fin m, x.1 ∈ C r := fun x ↦ by
    have hx : x.1 ∈ (I : Set (Fin d → ℕ)) := (hs x.1 x.2).1; rwa [hI, Set.mem_iUnion] at hx
  choose r hr using hr
  have hinj : Function.Injective r := fun x y hxy ↦ by
    rcases (hC (r x)).total (hr x) (hxy ▸ hr y) with h | h
    · refine Subtype.ext (eq_of_le_of_not_lt h fun hlt ↦ (l1Sum_lt_of_lt hlt).ne ?_)
      exact (hs x.1 x.2).2.trans (hs y.1 y.2).2.symm
    · refine Subtype.ext (eq_of_le_of_not_lt h fun hlt ↦ (l1Sum_lt_of_lt hlt).ne ?_).symm
      exact (hs y.1 y.2).2.trans (hs x.1 x.2).2.symm
  simpa using Fintype.card_le_of_injective r hinj

private lemma lt_of_two_coords_ge {d : ℕ} {I : LowerSet (Fin d → ℕ)}
    {m : ℕ} {C : Fin m → Set (Fin d → ℕ)} (hC : ∀ r, IsChain (· ≤ ·) (C r))
    (hI : (I : Set (Fin d → ℕ)) = ⋃ r, C r)
    {x : Fin d → ℕ} (hx : x ∈ I) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂)
    (hi₁ : m ≤ x i₁) (hi₂ : m ≤ x i₂) : False := by
  classical
  let g : Fin (m + 1) → Fin d → ℕ :=
    fun k j ↦ (if j = i₁ then k.1 else 0) + if j = i₂ then m - k.1 else 0
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have hval := congrFun h i₁; simp only [g, ↓reduceIte, hne, add_zero] at hval; exact Fin.ext hval
  have hg_le : ∀ k, g k ≤ x := fun k j ↦ by
    dsimp only [g]
    split_ifs with hj₁ hj₂ h3
    · exact False.elim (hne (hj₁.symm.trans hj₂))
    · subst hj₁; rw [add_zero]; exact (Nat.le_of_lt_succ k.isLt).trans hi₁
    · subst h3; rw [zero_add]; exact (Nat.sub_le m k.1).trans hi₂
    · exact Nat.zero_le _
  have hcard := card_slice_le_of_isOneDimIdeal hC hI m (s := Finset.univ.image g) fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    refine ⟨I.lower (hg_le k) hx, ?_⟩
    simp only [g, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hcard; omega

/-- For any one-dimensional minimal ideal `I` in `Fin d → ℕ`, the cross-section `raySet I i` is
finite. -/
theorem raySet_finite {d : ℕ} {I : LowerSet (Fin d → ℕ)} (hI : IsOneDimIdeal I) (i : Fin d) :
    (raySet I i).Finite := by
  classical
  obtain ⟨_, m, C, hC, hCov⟩ := (isOneDimIdeal_def I).mp hI
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
  let M : ℕ := s.sup fun y ↦ ∑ j : { j : Fin d // j ≠ i }, y j
  let h : ({ j : Fin d // j ≠ i } → ℕ) → (Fin d → ℕ) :=
    fun y ↦ insertCoord i (M - ∑ j : { j : Fin d // j ≠ i }, y j) y
  have hh_inj : Function.Injective h := fun y₁ y₂ heq ↦ by
    simpa [h] using congrArg (dropCoord i) heq
  have hle : (s.image h).card ≤ m := card_slice_le_of_isOneDimIdeal hC hCov M fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    refine ⟨hs_sub hy _, ?_⟩
    dsimp only [h]; rw [l1Sum_insertCoord]
    exact Nat.sub_add_cancel (Finset.le_sup (f := fun y ↦ ∑ j : { j : Fin d // j ≠ i }, y j) hy)
  rw [Finset.card_image_of_injective _ hh_inj, hs_card] at hle; omega

/-- The canonical `(d - 1)`-dimensional cross-section slice of `I : MinOneIdealPoset (Fin d → ℕ)`
along coordinate `i : Fin d`. -/
noncomputable def irredSlice {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (i : Fin d) :
    FinLowerSet ({ j : Fin d // j ≠ i } → ℕ) :=
  ⟨⟨raySet I.1 i, raySet_isLowerSet I.1 i⟩, raySet_finite I.2 i⟩

/-- Membership characterization for `irredSlice I i`. -/
lemma mem_irredSlice {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (i : Fin d)
    (y : { j : Fin d // j ≠ i } → ℕ) :
    y ∈ irredSlice I i ↔ ∀ k : ℕ, insertCoord i k y ∈ I.1 := by rfl

/-- Each canonical irreducible component `irredOneDimIdeal i (irredSlice I i)` lies inside
`I.1`. -/
lemma irredOneDimIdeal_irredSlice_le {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (i : Fin d) :
    irredOneDimIdeal i (irredSlice I i) ≤ I.1 := fun x hx ↦ by
  have hx' : dropCoord i x ∈ irredSlice I i := hx
  simpa using (mem_irredSlice I i (dropCoord i x)).mp hx' (x i)

/-- The canonical support of `I : MinOneIdealPoset (Fin d → ℕ)`, consisting of all coordinates
`i : Fin d` with a nonempty irreducible slice. -/
noncomputable def irredSupport {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) : Finset (Fin d) :=
  let _ := Classical.decPred fun i : Fin d ↦
    (irredSlice I i : Set ({ j : Fin d // j ≠ i } → ℕ)).Nonempty
  Finset.univ.filter fun i ↦ (irredSlice I i : Set ({ j : Fin d // j ≠ i } → ℕ)).Nonempty

/-- Membership characterization for `irredSupport I`. -/
lemma mem_irredSupport {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {i : Fin d} :
    i ∈ irredSupport I ↔ (irredSlice I i : Set ({ j : Fin d // j ≠ i } → ℕ)).Nonempty := by
  rw [irredSupport]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical decomposition of any one-dimensional minimal ideal `I` in `Fin d → ℕ` as the
supremum of its irreducible components over `irredSupport I`. -/
theorem eq_iSup_irredOneDimIdeal_irredSlice {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    I.1 = ⨆ i : irredSupport I, irredOneDimIdeal i.1 (irredSlice I i.1) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | _
  · exfalso; exact I.2.infinite (Set.toFinite (I.1 : Set (Fin 0 → ℕ)))
  · obtain ⟨hmin, m, C, hC, hCov⟩ := (isOneDimIdeal_def I.1).mp I.2
    let I' : LowerSet (Fin d → ℕ) :=
      ⨆ i : irredSupport I, irredOneDimIdeal i.1 (irredSlice I i.1)
    refine le_antisymm ?_ (iSup_le fun i ↦ irredOneDimIdeal_irredSlice_le I i.1)
    by_contra hnot
    have hnot' : ¬ ((I.1 : Set (Fin d → ℕ)) ⊆ (I' : Set (Fin d → ℕ))) := fun hsub ↦ hnot hsub
    rw [Set.not_subset] at hnot'
    obtain ⟨x₀, hx₀I, hx₀I'⟩ := hnot'
    have hstep : ∀ x : Fin d → ℕ, x ∈ I.1 ∧ x ∉ I' →
        ∃ y : Fin d → ℕ, (y ∈ I.1 ∧ y ∉ I') ∧ x < y := fun x ⟨hxI, hxI'⟩ ↦ by
      obtain ⟨y, hyI, hxy⟩ :=
        (isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp hmin).2 x hxI
      exact ⟨y, ⟨hyI, fun hyI' ↦ hxI' (I'.lower hxy.le hyI')⟩, hxy⟩
    choose next hnext_mem hnext_lt using fun x (hx : x ∈ I.1 ∧ x ∉ I') ↦ hstep x hx
    let seq : ℕ → { x : Fin d → ℕ // x ∈ I.1 ∧ x ∉ I' } :=
      Nat.rec ⟨x₀, hx₀I, hx₀I'⟩ fun _ cur ↦ ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩
    let f : ℕ → Fin d → ℕ := fun n ↦ (seq n).1
    have hf_mem : ∀ n, f n ∈ I.1 ∧ f n ∉ I' := fun n ↦ (seq n).2
    have hf_lt : ∀ n, f n < f (n + 1) := fun n ↦ hnext_lt (seq n).1 (seq n).2
    have hf_mono : Monotone f := monotone_nat_of_le_succ fun n ↦ (hf_lt n).le
    have hf_sum : ∀ n, n ≤ ∑ j : Fin d, f n j := fun n ↦ by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (l1Sum_lt_of_lt (hf_lt n)))
    let N₀ := d * m + 1
    obtain ⟨i, hi_gt⟩ : ∃ i : Fin d, m < f N₀ i := by
      by_contra! hle
      have hsum_le : (∑ j : Fin d, f N₀ j) ≤ d * m :=
        (Finset.sum_le_sum fun j _ ↦ hle j).trans (by simp)
      exact absurd (hf_sum N₀) (not_le_of_gt (lt_of_le_of_lt hsum_le (Nat.lt_succ_self (d * m))))
    have hcoord_lt : ∀ n ≥ N₀, ∀ j : Fin d, j ≠ i → f n j < m := fun n hn j hj ↦ by
      by_contra! hge
      exact lt_of_two_coords_ge hC hCov (hf_mem n).1 hj hge (hi_gt.le.trans (hf_mono hn i))
    let g : ℕ → ℕ := fun n ↦ ∑ j : { j : Fin d // j ≠ i }, f (N₀ + n) j.1
    have hg_mono : Monotone g := fun _ _ hle ↦
      Finset.sum_le_sum fun j _ ↦ hf_mono (Nat.add_le_add_left hle N₀) j.1
    have hg_le : ∀ n, g n ≤ d * m := fun n ↦ calc
      g n ≤ ∑ _ : { j : Fin d // j ≠ i }, m :=
        Finset.sum_le_sum fun j _ ↦ (hcoord_lt (N₀ + n) (Nat.le_add_right N₀ n) j.1 j.2).le
      _ ≤ d * m := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right m
          ((Fintype.card_subtype_le fun j : Fin d ↦ j ≠ i).trans (Fintype.card_fin d).le)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ≥ K, g n = g K := by
      have hR_fin : (Set.range g).Finite :=
        (Set.finite_le_nat (d * m)).subset (by rintro _ ⟨n, rfl⟩; exact hg_le n)
      obtain ⟨M, hM_max⟩ := hR_fin.exists_maximal ⟨g 0, 0, rfl⟩
      obtain ⟨K, hK⟩ := hM_max.prop
      exact ⟨K, fun n hn ↦ le_antisymm (hK ▸ hM_max.le_of_ge ⟨n, rfl⟩ (hK ▸ hg_mono hn))
        (hg_mono hn)⟩
    let N := N₀ + K
    have hdrop_const : ∀ n ≥ N, dropCoord i (f n) = dropCoord i (f N) := fun n hn ↦ by
      have hn_sub : N₀ + (n - N₀) = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right N₀ K) hn)
      have hsum_eq : (∑ j : { j : Fin d // j ≠ i }, f N j.1) =
          ∑ j : { j : Fin d // j ≠ i }, f n j.1 := by
        simpa [g, N, hn_sub] using (hK (n - N₀) (Nat.le_sub_of_add_le' hn)).symm
      ext j
      exact ((Finset.sum_eq_sum_iff_of_le fun j' _ ↦ hf_mono hn j'.1).mp hsum_eq j
        (Finset.mem_univ j)).symm
    have hi_strict : ∀ k : ℕ, k ≤ f (N + k) i := fun k ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hdrop_eq := (hdrop_const (N + k) (Nat.le_add_right N k)).trans
          (hdrop_const (N + k + 1) (by omega)).symm
        have hlt_i : f (N + k) i < f (N + k + 1) i := by
          by_contra! hle_i
          refine (hf_lt (N + k)).not_ge fun j ↦ ?_
          by_cases hj : j = i
          · exact hj ▸ hle_i
          · exact (congrFun hdrop_eq ⟨j, hj⟩).ge
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt_i)
    let y : { j : Fin d // j ≠ i } → ℕ := dropCoord i (f N)
    have hy_slice : y ∈ irredSlice I i := fun k ↦ by
      have hle : insertCoord i k y ≤ f (N + k) := by
        rw [← insertCoord_dropCoord i (f (N + k))]
        refine insertCoord_monotone i (hi_strict k) ?_
        rw [hdrop_const (N + k) (Nat.le_add_right N k)]
      exact I.1.lower hle (hf_mem (N + k)).1
    exact (hf_mem N).2 (LowerSet.mem_iSup_iff.mpr ⟨⟨i, mem_irredSupport.mpr ⟨y, hy_slice⟩⟩,
      hy_slice⟩)

/-- Every one-dimensional minimal ideal `I : MinOneIdealPoset (Fin d → ℕ)` has nonempty
irreducible support `irredSupport I`. -/
theorem irredSupport_nonempty {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (irredSupport I).Nonempty := by
  by_contra hS_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
  obtain ⟨x, hx⟩ := I.2.isMinimalInfiniteIdeal.nonempty
  rw [eq_iSup_irredOneDimIdeal_irredSlice I, SetLike.mem_coe, LowerSet.mem_iSup_iff] at hx
  obtain ⟨i, _⟩ := hx
  exact Finset.notMem_empty i.1 (hS_empty ▸ i.2)

/-- Every one-dimensional minimal ideal in `Fin d → ℕ` is a finite supremum of irreducible
one-dimensional minimal ideals corresponding to a nonempty subset `S : Finset (Fin d)`. -/
theorem exists_eq_iSup_irredOneDimIdeal_of_isOneDimIdeal {d : ℕ}
    {I : LowerSet (Fin d → ℕ)} (hI : IsOneDimIdeal I) :
    ∃ (S : Finset (Fin d))
      (ν : ∀ i : S, FinLowerSet ({ j : Fin d // j ≠ i.1 } → ℕ)),
      (∀ i : S, (ν i : Set ({ j : Fin d // j ≠ i.1 } → ℕ)).Nonempty) ∧
      S.Nonempty ∧ I = ⨆ i : S, irredOneDimIdeal i.1 (ν i) :=
  let J : MinOneIdealPoset (Fin d → ℕ) := ⟨I, hI⟩
  ⟨irredSupport J, fun i ↦ irredSlice J i.1, fun i ↦ mem_irredSupport.mp i.2,
    irredSupport_nonempty J, eq_iSup_irredOneDimIdeal_irredSlice J⟩

/-- Membership in `I.1` characterized via the canonical decomposition over `irredSupport I`. -/
lemma mem_iff_exists_irredSlice {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ) :
    x ∈ I.1 ↔ ∃ i ∈ irredSupport I, dropCoord i x ∈ irredSlice I i := by
  conv_lhs => rw [eq_iSup_irredOneDimIdeal_irredSlice I]
  rw [LowerSet.mem_iSup_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hmem⟩ ↦ ⟨⟨i, hi⟩, hmem⟩⟩

/-- Uniqueness of the canonical decomposition into irreducible one-dimensional ideals with
nonempty slices. -/
theorem irredSupport_unique_of_eq_iSup {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {S : Finset (Fin d)} {ν : ∀ i : S, FinLowerSet ({ j : Fin d // j ≠ i.1 } → ℕ)}
    (hν : ∀ i : S, (ν i : Set ({ j : Fin d // j ≠ i.1 } → ℕ)).Nonempty)
    (hEq : I.1 = ⨆ i : S, irredOneDimIdeal i.1 (ν i)) :
    (∀ i : Fin d, i ∈ S ↔ i ∈ irredSupport I) ∧
      ∀ {i : Fin d} (hi : i ∈ S), ν ⟨i, hi⟩ = irredSlice I i := by
  have hsub : ∀ {i : Fin d} (hi : i ∈ S), ν ⟨i, hi⟩ ≤ irredSlice I i := fun {i} hi y hy ↦ by
    rw [mem_irredSlice]; intro k
    exact hEq ▸ LowerSet.mem_iSup_iff.mpr ⟨⟨i, hi⟩, by simpa using hy⟩
  have hkey : ∀ {i : Fin d} {y : { j : Fin d // j ≠ i } → ℕ}, y ∈ irredSlice I i →
      ∃ hi : i ∈ S, y ∈ ν ⟨i, hi⟩ := by
    intro i y hy
    let B : S → Set ℕ := fun j ↦ { k : ℕ | j.1 ≠ i ∧ dropCoord j.1 (insertCoord i k y) ∈ ν j }
    have hB_fin : ∀ j : S, (B j).Finite := fun j ↦ by
      by_cases hij : j.1 = i
      · simp [B, hij]
      · have hinj : Function.Injective fun k : ℕ ↦ dropCoord j.1 (insertCoord i k y) := by
          intro k₁ k₂ heq; simpa [hij] using congrFun heq ⟨i, Ne.symm hij⟩
        exact ((ν j).finite.preimage hinj.injOn).subset fun k hk ↦ hk.2
    obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff (Set.finite_iUnion hB_fin)).nonempty
    obtain ⟨⟨j, hjS⟩, hj⟩ := LowerSet.mem_iSup_iff.mp (hEq ▸ (mem_irredSlice I i y).mp hy k)
    have hji : j = i := by
      by_contra hne; exact hk.2 (Set.mem_iUnion.mpr ⟨⟨j, hjS⟩, hne, hj⟩)
    subst hji; exact ⟨hjS, by simpa using hj⟩
  refine ⟨fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩, fun {i} hi ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hν ⟨i, hi⟩; exact mem_irredSupport.mpr ⟨y, hsub hi hy⟩
  · obtain ⟨y, hy⟩ := mem_irredSupport.mp hi; exact (hkey hy).1
  · ext y; exact ⟨fun hy ↦ hsub hi hy, fun hy ↦ (hkey hy).2⟩

end Decomposition

/-! ### 4. Canonical Ray Index, Ray Chains, and Overlap Lower Set -/

section RaysAndOverlap

/-- Canonical finite index type of rays composing a one-dimensional minimal ideal
`I : MinOneIdealPoset (Fin d → ℕ)`. -/
abbrev RayIndex {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :=
  Σ i : irredSupport I, ↥(irredSlice I i.1)

/-- Componentwise partial order on `RayIndex I`: rays in distinct irreducible components are
incomparable, and within a component `i` rays are ordered by the `(d - 1)`-slice order. -/
instance instPartialOrderRayIndex {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    PartialOrder (RayIndex I) where
  le c₁ c₂ := ∃ h : c₁.1 = c₂.1, (h ▸ c₁.2) ≤ c₂.2
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ ⟨i₃, y₃⟩ ⟨h1, hy1⟩ ⟨h2, hy2⟩
    dsimp only at h1 h2 hy1 hy2; subst h1; subst h2; exact ⟨rfl, hy1.trans hy2⟩
  le_antisymm := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ ⟨h1, hy1⟩ ⟨h2, hy2⟩
    dsimp only at h1 h2 hy1 hy2; subst h1; exact Sigma.ext rfl (heq_of_eq (le_antisymm hy1 hy2))

/-- Order characterization for `RayIndex I`. -/
lemma rayIndex_le_iff {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {c₁ c₂ : RayIndex I} :
    c₁ ≤ c₂ ↔ ∃ h : c₁.1 = c₂.1, (h ▸ c₁.2) ≤ c₂.2 := by rfl

/-- Component equality forced by `c₁ ≤ c₂` in `RayIndex I`. -/
lemma rayIndex_fst_eq_of_le {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {c₁ c₂ : RayIndex I}
    (h : c₁ ≤ c₂) : c₁.1 = c₂.1 := (rayIndex_le_iff.mp h).1

/-- Order characterization within a fixed component `i : irredSupport I`. -/
@[simp] lemma rayIndex_mk_le_mk_same {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {i : irredSupport I} {y₁ y₂ : ↥(irredSlice I i.1)} :
    (⟨i, y₁⟩ : RayIndex I) ≤ ⟨i, y₂⟩ ↔ y₁ ≤ y₂ :=
  ⟨fun ⟨_, hy⟩ ↦ by simpa using hy, fun h ↦ ⟨rfl, h⟩⟩

/-- Strict order characterization within a fixed component `i : irredSupport I`. -/
@[simp] lemma rayIndex_mk_lt_mk_same {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {i : irredSupport I} {y₁ y₂ : ↥(irredSlice I i.1)} :
    (⟨i, y₁⟩ : RayIndex I) < ⟨i, y₂⟩ ↔ y₁ < y₂ := by simp [lt_iff_le_not_ge]

/-- Decidable equality on `RayIndex I`. -/
instance instDecidableEqRayIndex {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    DecidableEq (RayIndex I) := inferInstance

/-- Finiteness of the canonical ray index `RayIndex I`. -/
noncomputable instance instFintypeRayIndex {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    Fintype (RayIndex I) := by
  let _ (i : irredSupport I) : Fintype ↥(irredSlice I i.1) :=
    Fintype.ofFinset (irredSlice I i.1).toFinset fun _ ↦ FinLowerSet.mem_toFinset
  infer_instance

/-- Nonemptiness of the canonical ray index `RayIndex I`. -/
instance instNonemptyRayIndex {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    Nonempty (RayIndex I) := by
  obtain ⟨i, hi⟩ := irredSupport_nonempty I; obtain ⟨y, hy⟩ := mem_irredSupport.mp hi
  exact ⟨⟨⟨i, hi⟩, ⟨y, hy⟩⟩⟩

/-- The infinite lattice chain (ray) in `Fin d → ℕ` indexed by `c : RayIndex I`. -/
def rayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) : Set (Fin d → ℕ) :=
  { x | ∃ k : ℕ, x = insertCoord c.1.1 k c.2.1 }

/-- Definitional unfolding of `rayChain`. -/
lemma rayChain_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) :
    rayChain I c = { x | ∃ k : ℕ, x = insertCoord c.1.1 k c.2.1 } := by rfl

/-- Membership characterization for `rayChain`. -/
@[simp, grind =] lemma mem_rayChain {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {c : RayIndex I} {x : Fin d → ℕ} :
    x ∈ rayChain I c ↔ ∃ k : ℕ, x = insertCoord c.1.1 k c.2.1 := by rfl

/-- Every `insertCoord c.1.1 k c.2.1` belongs to `rayChain I c`. -/
lemma insertCoord_mem_rayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (c : RayIndex I) (k : ℕ) : insertCoord c.1.1 k c.2.1 ∈ rayChain I c := ⟨k, rfl⟩

/-- Each `rayChain I c` is a chain in `Fin d → ℕ`. -/
theorem isChain_rayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) :
    IsChain (· ≤ ·) (rayChain I c) := by
  rintro x₁ ⟨k₁, rfl⟩ x₂ ⟨k₂, rfl⟩ _
  rcases le_total k₁ k₂ with h | h
  · exact Or.inl (insertCoord_monotone c.1.1 h le_rfl)
  · exact Or.inr (insertCoord_monotone c.1.1 h le_rfl)

/-- Every `rayChain I c` is contained in `I.1`. -/
theorem rayChain_subset_ideal {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) :
    rayChain I c ⊆ (I.1 : Set (Fin d → ℕ)) := by
  rintro x ⟨k, rfl⟩; exact (mem_irredSlice I c.1.1 c.2.1).mp c.2.2 k

/-- The finite overlap lower set consisting of all elements of `Fin d → ℕ` lying in at least
two distinct canonical irreducible components of `I`. -/
noncomputable def overlapLowerSet {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    FinLowerSet (Fin d → ℕ) where
  toLowerSet :=
    { carrier := { x : Fin d → ℕ | ∃ i₁ ∈ irredSupport I, ∃ i₂ ∈ irredSupport I, i₁ ≠ i₂ ∧
        x ∈ irredOneDimIdeal i₁ (irredSlice I i₁) ∧ x ∈ irredOneDimIdeal i₂ (irredSlice I i₂) }
      lower' := fun _ _ hba ⟨i₁, hi₁, i₂, hi₂, hne, hb₁, hb₂⟩ ↦
        ⟨i₁, hi₁, i₂, hi₂, hne,
          (irredOneDimIdeal i₁ (irredSlice I i₁)).lower hba hb₁,
          (irredOneDimIdeal i₂ (irredSlice I i₂)).lower hba hb₂⟩ }
  finite' := by
    let F : { p : Fin d × Fin d // p.1 ≠ p.2 } → Set (Fin d → ℕ) := fun p ↦
      (irredOneDimIdeal p.1.1 (irredSlice I p.1.1) : Set (Fin d → ℕ)) ∩
        (irredOneDimIdeal p.1.2 (irredSlice I p.1.2) : Set (Fin d → ℕ))
    refine (Set.finite_iUnion (f := F) fun p ↦ finite_inter_irredOneDimIdeal p.2 _ _).subset ?_
    rintro x ⟨i₁, _, i₂, _, hne, hx₁, hx₂⟩; exact Set.mem_iUnion.mpr ⟨⟨(i₁, i₂), hne⟩, hx₁, hx₂⟩

/-- Membership characterization for `overlapLowerSet I`. -/
lemma mem_overlapLowerSet {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ) :
    x ∈ overlapLowerSet I ↔
      ∃ i₁ ∈ irredSupport I, ∃ i₂ ∈ irredSupport I, i₁ ≠ i₂ ∧
        x ∈ irredOneDimIdeal i₁ (irredSlice I i₁) ∧ x ∈ irredOneDimIdeal i₂ (irredSlice I i₂) := by
  change x ∈ (overlapLowerSet I).toLowerSet ↔ _; rfl

/-- The finite overlap ideal `overlapLowerSet I` is contained in `I.1`. -/
theorem overlapLowerSet_le_ideal {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (overlapLowerSet I).toLowerSet ≤ I.1 := fun x hx ↦ by
  obtain ⟨i₁, _, _, _, _, hx₁, _⟩ := (mem_overlapLowerSet I x).mp (FinLowerSet.mem_toLowerSet.mp hx)
  exact irredOneDimIdeal_irredSlice_le I i₁ hx₁

end RaysAndOverlap

/-! ### 5. Component Isolation off `overlapLowerSet I` and Ray Prefix Lengths -/

section IsolationAndPrefix

/-- Every element of `I.1` outside `overlapLowerSet I` belongs to a unique canonical ray
`rayChain I c`. -/
theorem existsUnique_rayChain_of_mem_sdiff_overlap {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {x : Fin d → ℕ} (hxI : x ∈ I.1) (hxO : x ∉ overlapLowerSet I) :
    ∃! c : RayIndex I, x ∈ rayChain I c := by
  obtain ⟨i, hi, hdrop⟩ := (mem_iff_exists_irredSlice I x).mp hxI
  refine ⟨⟨⟨i, hi⟩, ⟨dropCoord i x, hdrop⟩⟩, ⟨x i, (insertCoord_dropCoord i x).symm⟩,
    fun c' ⟨k, hxk⟩ ↦ ?_⟩
  have hc' : x ∈ irredOneDimIdeal c'.1.1 (irredSlice I c'.1.1) := by
    rw [hxk, mem_irredOneDimIdeal, dropCoord_insertCoord]; exact c'.2.2
  have hi_eq : c'.1.1 = i := by
    by_contra hne
    exact hxO ((mem_overlapLowerSet I x).mpr ⟨c'.1.1, c'.1.2, i, hi, hne, hc', hdrop⟩)
  have hfst : c'.1 = ⟨i, hi⟩ := Subtype.ext hi_eq
  refine Sigma.ext hfst ?_
  have hy_eq : c'.2.1 = dropCoord c'.1.1 x := by rw [hxk, dropCoord_insertCoord]
  cases c' with | mk i' y' =>
  dsimp only at hfst hy_eq; subst hfst; exact heq_of_eq (Subtype.ext hy_eq)

/-- Projection mapping `x ∈ I.1 \ overlapLowerSet I` to its unique canonical ray `some c`,
and returning `none` otherwise. -/
noncomputable def rayProj {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ) :
    Option (RayIndex I) :=
  let _ := Classical.propDecidable (x ∈ I.1 ∧ x ∉ overlapLowerSet I)
  if h : x ∈ I.1 ∧ x ∉ overlapLowerSet I then
    some (Classical.choose (existsUnique_rayChain_of_mem_sdiff_overlap I h.1 h.2).exists)
  else none

/-- Characterization of `rayProj I x = some c`. -/
theorem rayProj_eq_some_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ)
    (c : RayIndex I) :
    rayProj I x = some c ↔ x ∈ I.1 ∧ x ∉ overlapLowerSet I ∧ x ∈ rayChain I c := by
  rw [rayProj]; split_ifs with h
  · constructor
    · intro hsome; exact ⟨h.1, h.2, Option.some.inj hsome ▸
        Classical.choose_spec (existsUnique_rayChain_of_mem_sdiff_overlap I h.1 h.2).exists⟩
    · rintro ⟨_, _, hxc⟩; congr 1
      exact (existsUnique_rayChain_of_mem_sdiff_overlap I h.1 h.2).unique
        (Classical.choose_spec (existsUnique_rayChain_of_mem_sdiff_overlap I h.1 h.2).exists) hxc
  · exact ⟨fun hsome ↦ by contradiction, fun ⟨hxI, hxO, _⟩ ↦ False.elim (h ⟨hxI, hxO⟩)⟩

/-- Characterization of `rayProj I x = none`. -/
theorem rayProj_eq_none_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ) :
    rayProj I x = none ↔ x ∉ I.1 ∨ x ∈ overlapLowerSet I := by
  rw [rayProj]; split_ifs with h
  · simp only [false_iff, not_or, not_not]; exact h
  · simp only [true_iff]; tauto

/-- If `rayProj I x = some c`, then `x ∈ rayChain I c`. -/
lemma mem_rayChain_of_rayProj_eq_some {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x : Fin d → ℕ} {c : RayIndex I} (h : rayProj I x = some c) : x ∈ rayChain I c :=
  ((rayProj_eq_some_iff I x c).mp h).2.2

/-- If `rayProj I x = some c`, then `x ∈ I.1`. -/
lemma mem_ideal_of_rayProj_eq_some {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x : Fin d → ℕ} {c : RayIndex I} (h : rayProj I x = some c) : x ∈ I.1 :=
  ((rayProj_eq_some_iff I x c).mp h).1

/-- If `rayProj I x = some c`, then `x ∉ overlapLowerSet I`. -/
lemma notMem_overlap_of_rayProj_eq_some {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x : Fin d → ℕ} {c : RayIndex I} (h : rayProj I x = some c) : x ∉ overlapLowerSet I :=
  ((rayProj_eq_some_iff I x c).mp h).2.1

/-- On a ray `c`, any point outside `overlapLowerSet I` projects back to `some c`. -/
lemma rayProj_insertCoord_of_notMem_overlap {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (c : RayIndex I) {k : ℕ} (hnot : insertCoord c.1.1 k c.2.1 ∉ overlapLowerSet I) :
    rayProj I (insertCoord c.1.1 k c.2.1) = some c :=
  (rayProj_eq_some_iff I _ c).mpr
    ⟨rayChain_subset_ideal I c (insertCoord_mem_rayChain I c k), hnot,
      insertCoord_mem_rayChain I c k⟩

/-- Elements off `overlapLowerSet I` belonging to distinct irreducible components cannot be
order-comparable (`x₁ ≤ x₂`). -/
theorem not_le_of_mem_diff_irred_sdiff_overlap {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x₁ x₂ : Fin d → ℕ} {c₁ c₂ : RayIndex I}
    (h₁ : rayProj I x₁ = some c₁) (h₂ : rayProj I x₂ = some c₂) (hne : c₁.1 ≠ c₂.1) :
    ¬ x₁ ≤ x₂ := by
  intro hle
  obtain ⟨k₁, rfl⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some h₁)
  obtain ⟨k₂, rfl⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some h₂)
  have hx₁_1 : insertCoord c₁.1.1 k₁ c₁.2.1 ∈ irredOneDimIdeal c₁.1.1 (irredSlice I c₁.1.1) := by
    simp [c₁.2.2]
  have hx₂_2 : insertCoord c₂.1.1 k₂ c₂.2.1 ∈ irredOneDimIdeal c₂.1.1 (irredSlice I c₂.1.1) := by
    simp [c₂.2.2]
  exact notMem_overlap_of_rayProj_eq_some h₁ ((mem_overlapLowerSet I _).mpr
    ⟨c₁.1.1, c₁.1.2, c₂.1.1, c₂.1.2, Subtype.coe_ne_coe.mpr hne, hx₁_1,
      (irredOneDimIdeal c₂.1.1 (irredSlice I c₂.1.1)).lower hle hx₂_2⟩)

/-- Order comparison `x₁ ≤ x₂` outside `overlapLowerSet I` forces `rayProj I x₁` and
`rayProj I x₂` to lie in the same irreducible component. -/
theorem rayProj_fst_eq_of_le {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x₁ x₂ : Fin d → ℕ} {c₁ c₂ : RayIndex I}
    (h₁ : rayProj I x₁ = some c₁) (h₂ : rayProj I x₂ = some c₂) (hle : x₁ ≤ x₂) :
    c₁.1 = c₂.1 := by by_contra hne; exact not_le_of_mem_diff_irred_sdiff_overlap h₁ h₂ hne hle

/-- Order comparison `x₁ ≤ x₂` outside `overlapLowerSet I` induces `c₁ ≤ c₂` in `RayIndex I`. -/
theorem rayProj_le_of_le {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x₁ x₂ : Fin d → ℕ} {c₁ c₂ : RayIndex I}
    (h₁ : rayProj I x₁ = some c₁) (h₂ : rayProj I x₂ = some c₂) (hle : x₁ ≤ x₂) :
    c₁ ≤ c₂ := by
  have hfst := rayProj_fst_eq_of_le h₁ h₂ hle
  obtain ⟨k₁, hx₁⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some h₁)
  obtain ⟨k₂, hx₂⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some h₂)
  refine rayIndex_le_iff.mpr ⟨hfst, ?_⟩
  rcases c₁ with ⟨i₁, y₁⟩; rcases c₂ with ⟨i₂, y₂⟩
  dsimp only at hfst hx₁ hx₂; subst hfst
  have hdrop := dropCoord_monotone i₁.1 hle
  rwa [hx₁, hx₂, dropCoord_insertCoord, dropCoord_insertCoord] at hdrop

/-- Finiteness of the set of ray parameters `k : ℕ` with `insertCoord c.1.1 k c.2.1 ∈ G`. -/
lemma finite_rayPrefixSet {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) (c : RayIndex I) :
    { k : ℕ | insertCoord c.1.1 k c.2.1 ∈ G }.Finite :=
  G.finite.preimage (insertCoord_strictMono_left c.1.1 c.2.1).injective.injOn

/-- Number of elements along ray `c : RayIndex I` belonging to a finite lower set `G`. -/
noncomputable def rayPrefixLen {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) (c : RayIndex I) : ℕ :=
  (finite_rayPrefixSet I G c).toFinset.card

/-- Definitional unfolding of `rayPrefixLen`. -/
lemma rayPrefixLen_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) (c : RayIndex I) :
    rayPrefixLen I G c = (finite_rayPrefixSet I G c).toFinset.card := by rfl

/-- Membership along ray `c` in any finite lower set `G` is an initial segment
`{0, ..., rayPrefixLen I G c - 1}`. -/
theorem insertCoord_mem_iff_lt_rayPrefixLen {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) (c : RayIndex I) (k : ℕ) :
    insertCoord c.1.1 k c.2.1 ∈ G ↔ k < rayPrefixLen I G c := by
  let S : Finset ℕ := (finite_rayPrefixSet I G c).toFinset
  have hS_mem : ∀ m : ℕ, m ∈ S ↔ insertCoord c.1.1 m c.2.1 ∈ G := fun m ↦
    (finite_rayPrefixSet I G c).mem_toFinset
  have hS_down : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ∈ S → m₁ ∈ S := fun hm₁₂ hm₂ ↦
    (hS_mem _).mpr (G.mem_of_le (insertCoord_monotone c.1.1 hm₁₂ le_rfl) ((hS_mem _).mp hm₂))
  have hS_sub : S ⊆ Finset.range S.card := fun m hm ↦ by
    rw [Finset.mem_range]; by_contra! hle
    have hcard := Finset.card_le_card (s := Finset.range (m + 1)) (t := S) fun j hj ↦
      hS_down (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hm
    rw [Finset.card_range] at hcard; omega
  have hS_eq : S = Finset.range S.card := Finset.eq_of_subset_of_card_le hS_sub (by simp)
  rw [rayPrefixLen_def, ← hS_mem k, hS_eq, Finset.mem_range]

/-- The bottom finite lower set `⊥` has zero prefix length on every ray. -/
@[simp] lemma rayPrefixLen_bot {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) :
    rayPrefixLen I ⊥ c = 0 := by
  by_contra hne; exact FinLowerSet.notMem_bot _
    ((insertCoord_mem_iff_lt_rayPrefixLen I ⊥ c 0).mpr (Nat.pos_of_ne_zero hne))

/-- `rayPrefixLen` is monotone in the finite lower set `G`. -/
lemma rayPrefixLen_mono {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {G₁ G₂ : FinLowerSet (Fin d → ℕ)} (hG : G₁ ≤ G₂) (c : RayIndex I) :
    rayPrefixLen I G₁ c ≤ rayPrefixLen I G₂ c := by
  refine Finset.card_le_card fun k hk ↦ ?_; rw [Set.Finite.mem_toFinset] at hk ⊢; exact hG hk

/-- Within each irreducible component `i`, `rayPrefixLen I G` is antitone with respect to the
`(d - 1)`-slice order. -/
theorem rayPrefixLen_antitone_within_component {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) (i : irredSupport I)
    {y₁ y₂ : ↥(irredSlice I i.1)} (hy : y₁ ≤ y₂) :
    rayPrefixLen I G ⟨i, y₂⟩ ≤ rayPrefixLen I G ⟨i, y₁⟩ := by
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Set.Finite.mem_toFinset] at hk ⊢; exact G.mem_of_le (insertCoord_monotone i.1 le_rfl hy) hk

/-- `rayPrefixLen I G` is antitone on `RayIndex I`. -/
theorem rayPrefixLen_antitone {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (G : FinLowerSet (Fin d → ℕ)) : Antitone (rayPrefixLen I G) := by
  rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
  obtain ⟨hfst, hy⟩ := rayIndex_le_iff.mp h
  dsimp only at hfst hy; subst hfst; exact rayPrefixLen_antitone_within_component I G i₁ hy

end IsolationAndPrefix

end Papers.arxiv_2210_08543
