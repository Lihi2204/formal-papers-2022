module

/- Source paper attribution (adapted work):
   Adapted from: Béla Jónás, "Distribution of rooks on a chess-board representing a Latin
   square partitioned by a subsystem (Part 1.)", arXiv:2208.04113 (v2),
   https://arxiv.org/abs/2208.04113 (Ann. Univ. Sci. Budapest. Sect. Math. 65 (2022), 43-68).
   Copyright (c) 2022 Béla Jónás, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Subsquare
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Partition.Finpartition

/-!
# Latin Supercubes, Chessboard Subspaces, and Main Classes of Latin Squares

Foundational combinatorics of finite Latin-square triple sets, primary and secondary conjugates,
paratopism and main classes, `d`-dimensional chessboards `Fin d → Fin n` with coordinate subspaces,
files, and layers, and bundled `d`-dimensional Latin supercubes (`LatinSuperCube d n`).

## Main declarations

- **Section 1 & primary/secondary conjugates (`LatinSquare`)**:
  - `LatinSquare.tripleFinset`, `LatinSquare.card_tripleFinset`,
    `LatinSquare.two_le_hammingDist_of_mem_tripleFinset`,
    `LatinSquare.isOrthogonalArray3_iff_card_and_hammingDist`: finite `(row, column, symbol)`
    triple representation of a Latin square and its characterization by cardinality `|α| ^ 2` and
    minimum Hamming distance `2`.
  - `LatinSquare.Isotopism.parastrophy`, `LatinSquare.isotopic_parastrophy_iff`: commutation of
    isotopisms and isotopy with `Equiv.Perm (Fin 3)` parastrophy (building on
    `_root_.LatinSquare.Isotopic.parastrophy`).
  - `LatinSquare.IsPrimaryConjugate`, `LatinSquare.IsSecondaryConjugate`,
    `LatinSquare.isPrimaryConjugate_or_isSecondaryConjugate_of_parastrophy`: even and odd
    conjugates of a Latin square.
  - `LatinSquare.mainClassSetoid`, `LatinSquare.MainClass`, `LatinSquare.mainClass`,
    `LatinSquare.isotopyClassToMainClass`: main classes of Latin squares under
    `_root_.LatinSquare.Paratopic`.
- **Section 2 (`chessSubspace`, `chessFile`, `chessLayer`, `LatinSuperCube`)**:
  - `chessSubspace`, `card_chessSubspace`, `chessSubspaceFinpartition`, `chessSubspaceOfCoords`,
    `chessFile`, `card_chessFile`, `hammingDist_eq_one_of_mem_chessFile_of_ne`, `chessLayer`,
    `card_chessLayer`: coordinate subspaces, partitions, files, and layers of `Fin d → Fin n`.
  - `LatinSuperCube`: bundled `d`-dimensional Latin supercubes of order `n` (`n ^ (d - 1)` pairwise
    non-attacking rooks on `Fin d → Fin n`).
  - `LatinSuperCube.card_rooks_inter_chessFile`, `LatinSuperCube.existsUnique_rook_in_chessFile`,
    `LatinSuperCube.fileRook`, `LatinSuperCube.ofUniqueFileRook`,
    `LatinSuperCube.two_le_hammingDist_and_card_iff_existsUnique_chessFile`,
    `LatinSuperCube.exists_rooks_eq_iff_existsUnique_chessFile`: unique rook per file and converse
    characterization.
  - `LatinSuperCube.card_rooks_inter_chessSubspaceOfCoords`,
    `LatinSuperCube.card_rooks_inter_chessSubspace`, `LatinSuperCube.card_rooks_inter_chessLayer`,
    `LatinSuperCube.sliceSubspace`, `LatinSuperCube.sliceLayer`: subspace and layer rook counts and
    induced `k`-dimensional subspace and `2`-dimensional layer supercubes.
  - `LatinSuperCube.permuteCell`, `LatinSuperCube.permuteLayers`, `LatinSuperCube.Isotopic`,
    `LatinSuperCube.isotopic_equivalence`, `LatinSuperCube.cyclic`: coordinate layer permutations,
    supercube isotopy, cyclic supercubes, and non-vacuity instances.

## Source correspondence

Formalizes Sections 1 and 2 (lines 79–125) together with the definitions of primary and secondary
conjugates from Section 3 (lines 174–182) of Béla Jónás, *Distribution of rooks on a chess-board
representing a Latin square partitioned by a subsystem (Part 1.)*, `arXiv:2208.04113v2`:
- Section 1 (lines 79–92): `LatinSquare.tripleFinset`,
  `LatinSquare.two_le_hammingDist_of_mem_tripleFinset`,
  `LatinSquare.isOrthogonalArray3_iff_card_and_hammingDist`,
  `LatinSquare.Isotopism.parastrophy`, `LatinSquare.isotopic_parastrophy_iff`,
  `LatinSquare.mainClassSetoid`, `LatinSquare.MainClass` (using
  `_root_.LatinSquare.Paratopic` and `_root_.LatinSquare.Isotopic.parastrophy`).
- Section 3 (lines 174–182): `LatinSquare.IsPrimaryConjugate`, `LatinSquare.IsSecondaryConjugate`,
  `LatinSquare.isPrimaryConjugate_or_isSecondaryConjugate_of_parastrophy`.
- Section 2 (lines 94–125): `chessSubspace`, `chessSubspaceFinpartition`, `chessSubspaceOfCoords`,
  `chessFile`, `chessLayer`, `LatinSuperCube`, `LatinSuperCube.card_rooks_inter_chessFile`,
  `LatinSuperCube.existsUnique_rook_in_chessFile`, `LatinSuperCube.fileRook`,
  `LatinSuperCube.ofUniqueFileRook`, `LatinSuperCube.card_rooks_inter_chessSubspaceOfCoords`,
  `LatinSuperCube.card_rooks_inter_chessSubspace`, `LatinSuperCube.card_rooks_inter_chessLayer`,
  `LatinSuperCube.sliceSubspace`, `LatinSuperCube.sliceLayer`, `LatinSuperCube.permuteLayers`,
  `LatinSuperCube.Isotopic`, `LatinSuperCube.cyclic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

open _root_.LatinSquare

/-! ### Section 1: Finite triple sets, conjugates, paratopism, and main classes -/

namespace LatinSquare

section TripleFinset

private lemma finThree_ext {α : Type*} {t s : Fin 3 → α}
    (h0 : t 0 = s 0) (h1 : t 1 = s 1) (h2 : t 2 = s 2) : t = s := by
  funext ⟨k, hk⟩
  match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma card_eq_coords_add_hammingDist {α : Type*} [DecidableEq α] (x y : Fin 3 → α) :
    (Finset.univ.filter fun i : Fin 3 ↦ x i = y i).card + hammingDist x y = 3 := by
  simpa [hammingDist] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (fun i : Fin 3 ↦ x i = y i)

private lemma two_le_hammingDist_of_isOrthogonalArray3 {α : Type*} [DecidableEq α]
    {T : Set (Fin 3 → α)} (hOA : IsOrthogonalArray3 T) {x y : Fin 3 → α}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : 2 ≤ hammingDist x y := by
  by_contra hlt
  have hcard : 1 < (Finset.univ.filter fun i : Fin 3 ↦ x i = y i).card := by
    have := card_eq_coords_add_hammingDist x y; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact hne (((isOrthogonalArray3_iff.mp hOA) i j hij (x i) (x j)).unique
    ⟨hx, rfl, rfl⟩ ⟨hy, hi.symm, hj.symm⟩)

section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of `(row, column, symbol)` triples `{t : Fin 3 → α | Q (t 0) (t 1) = t 2}` of a
Latin square `Q` on a finite carrier `α`. -/
def tripleFinset (Q : _root_.LatinSquare α) : Finset (Fin 3 → α) :=
  Finset.univ.filter fun t ↦ Q (t 0) (t 1) = t 2

/-- Definitional unfolding of `LatinSquare.tripleFinset`. -/
lemma tripleFinset_def (Q : _root_.LatinSquare α) :
    tripleFinset Q = Finset.univ.filter fun t ↦ Q (t 0) (t 1) = t 2 := rfl

/-- Membership of `t` in `tripleFinset Q` holds if and only if `Q (t 0) (t 1) = t 2`. -/
@[simp, grind =]
lemma mem_tripleFinset_iff {Q : _root_.LatinSquare α} {t : Fin 3 → α} :
    t ∈ tripleFinset Q ↔ Q (t 0) (t 1) = t 2 := by simp [tripleFinset_def]

/-- Coercing `tripleFinset Q` to `Set (Fin 3 → α)` recovers `Q.tripleSet`. -/
@[simp]
theorem coe_tripleFinset (Q : _root_.LatinSquare α) :
    (tripleFinset Q : Set (Fin 3 → α)) = Q.tripleSet := by ext t; simp [mem_tripleSet_iff]

/-- Two finite Latin squares have equal `tripleFinset` if and only if they are equal. -/
theorem tripleFinset_injective : Function.Injective (tripleFinset (α := α)) := fun Q₁ Q₂ h ↦ by
  apply tripleSet_injective; rw [← coe_tripleFinset, ← coe_tripleFinset, h]

/-- Equality of finite triple sets `tripleFinset Q₁ = tripleFinset Q₂` is equivalent to
`Q₁ = Q₂`. -/
@[simp]
lemma tripleFinset_inj {Q₁ Q₂ : _root_.LatinSquare α} :
    tripleFinset Q₁ = tripleFinset Q₂ ↔ Q₁ = Q₂ := tripleFinset_injective.eq_iff

/-- Membership in `tripleFinset (parastrophy π Q)` holds iff `(t ∘ π) ∈ tripleFinset Q`. -/
@[grind =]
lemma mem_tripleFinset_parastrophy_iff {π : Equiv.Perm (Fin 3)} {Q : _root_.LatinSquare α}
    {t : Fin 3 → α} :
    t ∈ tripleFinset (parastrophy π Q) ↔ (t ∘ π) ∈ tripleFinset Q := by
  rw [← Finset.mem_coe, coe_tripleFinset, mem_tripleSet_parastrophy_iff, ← coe_tripleFinset,
    Finset.mem_coe]

/-- The finite triple set of a Latin square `Q` on `α` has cardinality `Fintype.card α ^ 2`. -/
@[simp]
theorem card_tripleFinset (Q : _root_.LatinSquare α) :
    (tripleFinset Q).card = Fintype.card α ^ 2 := by
  have hbij : (tripleFinset Q).card = (Finset.univ : Finset (α × α)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ ![p.1, p.2, Q p.1 p.2])
      (fun p _ ↦ mem_tripleFinset_iff.mpr rfl)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1))
      (fun t ht ↦ ⟨(t 0, t 1), Finset.mem_univ _,
        finThree_ext rfl rfl (mem_tripleFinset_iff.mp ht)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_prod, sq]

/-- Distinct triples of a Latin square have Hamming distance at least `2`. -/
theorem two_le_hammingDist_of_mem_tripleFinset {Q : _root_.LatinSquare α} {t₁ t₂ : Fin 3 → α}
    (ht₁ : t₁ ∈ tripleFinset Q) (ht₂ : t₂ ∈ tripleFinset Q) (hne : t₁ ≠ t₂) :
    2 ≤ hammingDist t₁ t₂ :=
  two_le_hammingDist_of_isOrthogonalArray3 Q.isOrthogonalArray3_tripleSet
    (coe_tripleFinset Q ▸ ht₁) (coe_tripleFinset Q ▸ ht₂) hne

/-- A finite set of triples `T : Finset (Fin 3 → α)` forms a strength-`2` orthogonal array if and
only if it has cardinality `Fintype.card α ^ 2` and every pair of distinct triples in `T` has
Hamming distance at least `2`. -/
theorem isOrthogonalArray3_iff_card_and_hammingDist {T : Finset (Fin 3 → α)} :
    IsOrthogonalArray3 (T : Set (Fin 3 → α)) ↔
      T.card = Fintype.card α ^ 2 ∧
        ∀ ⦃x⦄, x ∈ T → ∀ ⦃y⦄, y ∈ T → x ≠ y → 2 ≤ hammingDist x y := by
  refine ⟨fun hOA ↦ ?_, fun ⟨hcard, hdist⟩ ↦ isOrthogonalArray3_iff.mpr fun i j hij a b ↦ ?_⟩
  · let Q := ofOrthogonalArray3 hOA
    have hQT : tripleFinset Q = T := Finset.coe_inj.mp (by rw [coe_tripleFinset]; simp [Q])
    exact ⟨hQT ▸ card_tripleFinset Q, fun x hx y hy hne ↦
      two_le_hammingDist_of_isOrthogonalArray3 hOA hx hy hne⟩
  · let proj : (Fin 3 → α) → α × α := fun t ↦ (t i, t j)
    have hinj : Set.InjOn proj (T : Set (Fin 3 → α)) := fun x hx y hy hxy ↦ by
      by_contra hne
      have hd := hdist hx hy hne
      have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun k : Fin 3 ↦ x k = y k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl
        exacts [congrArg Prod.fst hxy, congrArg Prod.snd hxy]
      have hle : 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ x k = y k).card := by
        simpa [Finset.card_pair hij] using Finset.card_le_card hsub
      have hsum := card_eq_coords_add_hammingDist x y
      omega
    have himg : T.image proj = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_prod, sq])
    obtain ⟨t, ht, hproj⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (a, b))
    exact ⟨t, ⟨ht, congrArg Prod.fst hproj, congrArg Prod.snd hproj⟩,
      fun s ⟨hs, hsi, hsj⟩ ↦ hinj hs ht (Prod.ext (hsi.trans (congrArg Prod.fst hproj).symm)
        (hsj.trans (congrArg Prod.snd hproj).symm))⟩

end

/-- Equivalence between finite Latin squares on `α` and finite sets of triples
`T : Finset (Fin 3 → α)` of cardinality `Fintype.card α ^ 2` whose distinct elements have Hamming
distance at least `2`. -/
noncomputable def equivTripleFinset (α : Type*) [Fintype α] [DecidableEq α] :
    _root_.LatinSquare α ≃
      {T : Finset (Fin 3 → α) //
        T.card = Fintype.card α ^ 2 ∧
          ∀ ⦃x⦄, x ∈ T → ∀ ⦃y⦄, y ∈ T → x ≠ y → 2 ≤ hammingDist x y} where
  toFun Q := ⟨tripleFinset Q, card_tripleFinset Q, fun _ hx _ hy hne ↦
    two_le_hammingDist_of_mem_tripleFinset hx hy hne⟩
  invFun T := ofOrthogonalArray3 (isOrthogonalArray3_iff_card_and_hammingDist.mpr T.2)
  left_inv Q := by
    apply tripleSet_injective
    rw [tripleSet_ofOrthogonalArray3, coe_tripleFinset]
  right_inv T := by
    ext t
    rw [mem_tripleFinset_iff, ← mem_tripleSet_iff, tripleSet_ofOrthogonalArray3, Finset.mem_coe]

/-- Definitional unfolding of `LatinSquare.equivTripleFinset`. -/
lemma equivTripleFinset_def (α : Type*) [Fintype α] [DecidableEq α] :
    equivTripleFinset α =
      ⟨fun Q ↦ ⟨tripleFinset Q, card_tripleFinset Q, fun _ hx _ hy hne ↦
          two_le_hammingDist_of_mem_tripleFinset hx hy hne⟩,
        fun T ↦ ofOrthogonalArray3 (isOrthogonalArray3_iff_card_and_hammingDist.mpr T.2),
        (equivTripleFinset α).left_inv, (equivTripleFinset α).right_inv⟩ := rfl

/-- The underlying finite triple set of `equivTripleFinset α Q` is `tripleFinset Q`. -/
@[simp]
lemma equivTripleFinset_apply {α : Type*} [Fintype α] [DecidableEq α]
    (Q : _root_.LatinSquare α) :
    (equivTripleFinset α Q : Finset (Fin 3 → α)) = tripleFinset Q := rfl

/-- The inverse of `equivTripleFinset α` reconstructs the Latin square via `ofOrthogonalArray3`. -/
@[simp]
lemma equivTripleFinset_symm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (T : {T : Finset (Fin 3 → α) //
      T.card = Fintype.card α ^ 2 ∧
        ∀ ⦃x⦄, x ∈ T → ∀ ⦃y⦄, y ∈ T → x ≠ y → 2 ≤ hammingDist x y}) :
    (equivTripleFinset α).symm T =
      ofOrthogonalArray3 (isOrthogonalArray3_iff_card_and_hammingDist.mpr T.2) := rfl

end TripleFinset

/-! ### Commutation of isotopy and parastrophy -/

section ParastrophyIsotopy

namespace Isotopism

/-- Push forward an isotopism `φ : Isotopism L₁ L₂` along a coordinate permutation
`π : Equiv.Perm (Fin 3)` to an isotopism between the `π`-parastrophes of `L₁` and `L₂`. -/
def parastrophy {α β : Type*} {L₁ : _root_.LatinSquare α} {L₂ : _root_.LatinSquare β}
    (π : Equiv.Perm (Fin 3)) (φ : Isotopism L₁ L₂) :
    Isotopism (_root_.LatinSquare.parastrophy π L₁) (_root_.LatinSquare.parastrophy π L₂) where
  rowEquiv := ![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 0)
  colEquiv := ![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 1)
  symEquiv := ![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 2)
  map_apply i j := by
    symm
    rw [parastrophy_apply_eq_iff]
    let e : Fin 3 → (α ≃ β) := ![φ.rowEquiv, φ.colEquiv, φ.symEquiv]
    let t : Fin 3 → α := ![i, j, _root_.LatinSquare.parastrophy π L₁ i j]
    let u : Fin 3 → β := ![e (π.symm 0) i, e (π.symm 1) j,
      e (π.symm 2) (_root_.LatinSquare.parastrophy π L₁ i j)]
    have hu : ∀ m : Fin 3, u m = e (π.symm m) (t m) := fun ⟨m, hm⟩ ↦ by
      match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
    have hπ : ∀ k : Fin 3, u (π k) = e k (t (π k)) := fun k ↦ by
      rw [hu (π k), π.symm_apply_apply]
    change L₂ (u (π 0)) (u (π 1)) = u (π 2)
    rw [hπ 0, hπ 1, hπ 2]
    change L₂ (φ.rowEquiv (t (π 0))) (φ.colEquiv (t (π 1))) = φ.symEquiv (t (π 2))
    rw [← φ.map_apply]
    exact congrArg φ.symEquiv
      ((parastrophy_apply_eq_iff π L₁ i j (_root_.LatinSquare.parastrophy π L₁ i j)).mp rfl)

/-- Definitional unfolding of `LatinSquare.Isotopism.parastrophy`. -/
lemma parastrophy_def {α β : Type*} {L₁ : _root_.LatinSquare α} {L₂ : _root_.LatinSquare β}
    (π : Equiv.Perm (Fin 3)) (φ : Isotopism L₁ L₂) :
    parastrophy π φ =
      ⟨![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 0),
        ![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 1),
        ![φ.rowEquiv, φ.colEquiv, φ.symEquiv] (π.symm 2),
        (parastrophy π φ).map_apply⟩ := rfl

end Isotopism

/-- Two `π`-parastrophes are isotopic if and only if the original Latin squares are isotopic. -/
lemma isotopic_parastrophy_iff {α β : Type*} {L₁ : _root_.LatinSquare α} {L₂ : _root_.LatinSquare β}
    (π : Equiv.Perm (Fin 3)) :
    (parastrophy π L₁).Isotopic (parastrophy π L₂) ↔ L₁.Isotopic L₂ :=
  ⟨fun h ↦ by simpa [← parastrophy_mul] using _root_.LatinSquare.Isotopic.parastrophy π⁻¹ h,
    fun h ↦ _root_.LatinSquare.Isotopic.parastrophy π h⟩

end ParastrophyIsotopy

/-! ### Primary and secondary conjugates, isotopy classes, paratopism, and main classes -/

section ConjugatesAndMainClasses

variable {α : Type*}

/-- `IsPrimaryConjugate Q Q'` means `Q'` is obtained from `Q` by an even coordinate permutation
`π : Equiv.Perm (Fin 3)` (`Equiv.Perm.sign π = 1`), i.e., one of the three cyclic conjugates
`Q(i, j, k)`, `Q(j, k, i)`, `Q(k, i, j)`. -/
def IsPrimaryConjugate (Q Q' : _root_.LatinSquare α) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = 1 ∧ Q' = parastrophy π Q

/-- Definitional unfolding of `LatinSquare.IsPrimaryConjugate`. -/
lemma isPrimaryConjugate_def (Q Q' : _root_.LatinSquare α) :
    IsPrimaryConjugate Q Q' =
      ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = 1 ∧ Q' = parastrophy π Q := rfl

/-- Characterization of `IsPrimaryConjugate Q Q'` by an even coordinate permutation. -/
@[simp, grind =]
lemma isPrimaryConjugate_iff {Q Q' : _root_.LatinSquare α} :
    IsPrimaryConjugate Q Q' ↔
      ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = 1 ∧ Q' = parastrophy π Q := Iff.rfl

/-- Every Latin square is a primary conjugate of itself. -/
theorem IsPrimaryConjugate.refl (Q : _root_.LatinSquare α) : IsPrimaryConjugate Q Q :=
  ⟨1, Equiv.Perm.sign_one, (parastrophy_one Q).symm⟩

/-- Being a primary conjugate is symmetric. -/
theorem IsPrimaryConjugate.symm {Q Q' : _root_.LatinSquare α} (h : IsPrimaryConjugate Q Q') :
    IsPrimaryConjugate Q' Q := by
  obtain ⟨π, hsign, rfl⟩ := h
  exact ⟨π⁻¹, by rw [Equiv.Perm.sign_inv, hsign],
    by rw [← parastrophy_mul, inv_mul_cancel, parastrophy_one]⟩

/-- Being a primary conjugate is transitive. -/
theorem IsPrimaryConjugate.trans {Q₁ Q₂ Q₃ : _root_.LatinSquare α}
    (h₁₂ : IsPrimaryConjugate Q₁ Q₂) (h₂₃ : IsPrimaryConjugate Q₂ Q₃) :
    IsPrimaryConjugate Q₁ Q₃ := by
  obtain ⟨π₁, hs₁, rfl⟩ := h₁₂
  obtain ⟨π₂, hs₂, rfl⟩ := h₂₃
  exact ⟨π₂ * π₁, by rw [map_mul, hs₂, hs₁, mul_one], (parastrophy_mul π₂ π₁ Q₁).symm⟩

/-- `IsSecondaryConjugate Q Q'` means `Q'` is obtained from `Q` by an odd coordinate permutation
`π : Equiv.Perm (Fin 3)` (`Equiv.Perm.sign π = -1`), i.e., one of the three transposition
conjugates `Q(j, i, k)`, `Q(i, k, j)`, `Q(k, j, i)`. -/
def IsSecondaryConjugate (Q Q' : _root_.LatinSquare α) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = -1 ∧ Q' = parastrophy π Q

/-- Definitional unfolding of `LatinSquare.IsSecondaryConjugate`. -/
lemma isSecondaryConjugate_def (Q Q' : _root_.LatinSquare α) :
    IsSecondaryConjugate Q Q' =
      ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = -1 ∧ Q' = parastrophy π Q := rfl

/-- Characterization of `IsSecondaryConjugate Q Q'` by an odd coordinate permutation. -/
@[simp, grind =]
lemma isSecondaryConjugate_iff {Q Q' : _root_.LatinSquare α} :
    IsSecondaryConjugate Q Q' ↔
      ∃ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = -1 ∧ Q' = parastrophy π Q := Iff.rfl

/-- Being a secondary conjugate is symmetric. -/
theorem IsSecondaryConjugate.symm {Q Q' : _root_.LatinSquare α} (h : IsSecondaryConjugate Q Q') :
    IsSecondaryConjugate Q' Q := by
  obtain ⟨π, hsign, rfl⟩ := h
  exact ⟨π⁻¹, by rw [Equiv.Perm.sign_inv, hsign],
    by rw [← parastrophy_mul, inv_mul_cancel, parastrophy_one]⟩

/-- Every `π`-parastrophe of a Latin square `Q` is either a primary conjugate or a secondary
conjugate of `Q`. -/
theorem isPrimaryConjugate_or_isSecondaryConjugate_of_parastrophy
    (Q : _root_.LatinSquare α) (π : Equiv.Perm (Fin 3)) :
    IsPrimaryConjugate Q (parastrophy π Q) ∨ IsSecondaryConjugate Q (parastrophy π Q) :=
  (Int.units_eq_one_or (Equiv.Perm.sign π)).imp (fun h ↦ ⟨π, h, rfl⟩) (fun h ↦ ⟨π, h, rfl⟩)

/-- Isotopic Latin squares are paratopic. -/
theorem Isotopic.paratopic {Q₁ Q₂ : _root_.LatinSquare α} (h : Q₁.Isotopic Q₂) :
    _root_.LatinSquare.Paratopic Q₁ Q₂ :=
  _root_.LatinSquare.paratopic_iff.mpr ⟨1, by rwa [parastrophy_one]⟩

/-- Every Latin square `Q` is paratopic to each of its `π`-parastrophes `parastrophy π Q`. -/
theorem paratopic_parastrophy (Q : _root_.LatinSquare α) (π : Equiv.Perm (Fin 3)) :
    _root_.LatinSquare.Paratopic Q (parastrophy π Q) :=
  _root_.LatinSquare.paratopic_iff.mpr
    ⟨π⁻¹, by rw [← parastrophy_mul, inv_mul_cancel, parastrophy_one]; exact Isotopic.refl Q⟩

/-- Every primary conjugate of `Q` is paratopic to `Q`. -/
theorem IsPrimaryConjugate.paratopic {Q Q' : _root_.LatinSquare α} (h : IsPrimaryConjugate Q Q') :
    _root_.LatinSquare.Paratopic Q Q' := by
  obtain ⟨π, -, rfl⟩ := h
  exact paratopic_parastrophy Q π

/-- Every secondary conjugate of `Q` is paratopic to `Q`. -/
theorem IsSecondaryConjugate.paratopic {Q Q' : _root_.LatinSquare α}
    (h : IsSecondaryConjugate Q Q') :
    _root_.LatinSquare.Paratopic Q Q' := by
  obtain ⟨π, -, rfl⟩ := h
  exact paratopic_parastrophy Q π

/-- The setoid on `_root_.LatinSquare α` defined by isotopy (`Isotopic`), whose equivalence classes
are isotopy classes. -/
def isotopySetoid (α : Type*) : Setoid (_root_.LatinSquare α) :=
  ⟨Isotopic, isotopic_equivalence α⟩

/-- Definitional unfolding of `LatinSquare.isotopySetoid`. -/
lemma isotopySetoid_def (α : Type*) :
    isotopySetoid α = ⟨Isotopic, isotopic_equivalence α⟩ := rfl

/-- Equivalence in `isotopySetoid α` holds if and only if `Q₁.Isotopic Q₂`. -/
@[simp, grind =]
lemma isotopySetoid_rel_iff {Q₁ Q₂ : _root_.LatinSquare α} :
    (isotopySetoid α).r Q₁ Q₂ ↔ Q₁.Isotopic Q₂ := Iff.rfl

/-- The quotient of `_root_.LatinSquare α` by isotopy (`isotopySetoid α`), representing isotopy
classes of Latin squares on `α`. -/
abbrev IsotopyClass (α : Type*) : Type _ :=
  Quotient (isotopySetoid α)

/-- The isotopy class of a Latin square `Q : _root_.LatinSquare α` in `IsotopyClass α`. -/
def isotopyClass (Q : _root_.LatinSquare α) : IsotopyClass α :=
  Quotient.mk (isotopySetoid α) Q

/-- Definitional unfolding of `LatinSquare.isotopyClass`. -/
lemma isotopyClass_def (Q : _root_.LatinSquare α) :
    isotopyClass Q = Quotient.mk (isotopySetoid α) Q := rfl

/-- Two Latin squares have the same `isotopyClass` if and only if they are isotopic. -/
@[simp, grind =]
lemma isotopyClass_eq_iff {Q₁ Q₂ : _root_.LatinSquare α} :
    isotopyClass Q₁ = isotopyClass Q₂ ↔ Q₁.Isotopic Q₂ :=
  Quotient.eq (r := isotopySetoid α)

/-- The setoid on `_root_.LatinSquare α` defined by paratopism (`_root_.LatinSquare.Paratopic`),
whose equivalence classes are main classes. -/
def mainClassSetoid (α : Type*) : Setoid (_root_.LatinSquare α) :=
  ⟨_root_.LatinSquare.Paratopic, _root_.LatinSquare.paratopic_equivalence α⟩

/-- Definitional unfolding of `LatinSquare.mainClassSetoid`. -/
lemma mainClassSetoid_def (α : Type*) :
    mainClassSetoid α =
      ⟨_root_.LatinSquare.Paratopic, _root_.LatinSquare.paratopic_equivalence α⟩ := rfl

/-- Equivalence in `mainClassSetoid α` holds if and only if
`_root_.LatinSquare.Paratopic Q₁ Q₂`. -/
@[simp, grind =]
lemma mainClassSetoid_rel_iff {Q₁ Q₂ : _root_.LatinSquare α} :
    (mainClassSetoid α).r Q₁ Q₂ ↔ _root_.LatinSquare.Paratopic Q₁ Q₂ := Iff.rfl

/-- The quotient of `_root_.LatinSquare α` by paratopism (`mainClassSetoid α`), representing main
classes of Latin squares on `α`. -/
abbrev MainClass (α : Type*) : Type _ :=
  Quotient (mainClassSetoid α)

/-- The main class of a Latin square `Q : _root_.LatinSquare α` in `MainClass α`. -/
def mainClass (Q : _root_.LatinSquare α) : MainClass α :=
  Quotient.mk (mainClassSetoid α) Q

/-- Definitional unfolding of `LatinSquare.mainClass`. -/
lemma mainClass_def (Q : _root_.LatinSquare α) :
    mainClass Q = Quotient.mk (mainClassSetoid α) Q := rfl

/-- Two Latin squares have the same `mainClass` if and only if they are paratopic. -/
@[simp, grind =]
lemma mainClass_eq_iff {Q₁ Q₂ : _root_.LatinSquare α} :
    mainClass Q₁ = mainClass Q₂ ↔ _root_.LatinSquare.Paratopic Q₁ Q₂ :=
  Quotient.eq (r := mainClassSetoid α)

/-- Canonical surjection from isotopy classes `IsotopyClass α` to main classes `MainClass α`,
sending the isotopy class of `Q` to its paratopism main class `mainClass Q`. -/
def isotopyClassToMainClass : IsotopyClass α → MainClass α :=
  Quotient.map id fun _ _ h ↦ Isotopic.paratopic h

/-- Definitional unfolding of `LatinSquare.isotopyClassToMainClass`. -/
lemma isotopyClassToMainClass_def :
    isotopyClassToMainClass (α := α) = Quotient.map id fun _ _ h ↦ Isotopic.paratopic h := rfl

/-- Applying `isotopyClassToMainClass` to `isotopyClass Q` yields `mainClass Q`. -/
@[simp, grind =]
lemma isotopyClassToMainClass_isotopyClass (Q : _root_.LatinSquare α) :
    isotopyClassToMainClass (isotopyClass Q) = mainClass Q := rfl

/-- The canonical map `isotopyClassToMainClass : IsotopyClass α → MainClass α` is surjective. -/
theorem isotopyClassToMainClass_surjective :
    Function.Surjective (isotopyClassToMainClass (α := α)) :=
  Quotient.ind fun Q ↦ ⟨isotopyClass Q, rfl⟩

end ConjugatesAndMainClasses

end LatinSquare

/-! ### Section 2: `d`-dimensional chessboards, subspaces, files, and layers -/

section Chessboard

/-- The `(d - 1)`-dimensional coordinate subspace `H_i(j) = {x : Fin d → Fin n | x i = j}` of the
`d`-dimensional chessboard `Fin d → Fin n` fixing coordinate `i` to `j`. -/
def chessSubspace (d n : ℕ) (i : Fin d) (j : Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun x ↦ x i = j

/-- Definitional unfolding of `chessSubspace`. -/
lemma chessSubspace_def (d n : ℕ) (i : Fin d) (j : Fin n) :
    chessSubspace d n i j = Finset.univ.filter fun x ↦ x i = j := rfl

/-- Membership of `x` in `chessSubspace d n i j` holds if and only if `x i = j`. -/
@[simp, grind =]
lemma mem_chessSubspace_iff {d n : ℕ} {i : Fin d} {j : Fin n} {x : Fin d → Fin n} :
    x ∈ chessSubspace d n i j ↔ x i = j := by simp [chessSubspace_def]

/-- Distinct coordinate values `j₁ ≠ j₂` along axis `i` define disjoint `(d - 1)`-dimensional
subspaces of `Fin d → Fin n`. -/
theorem disjoint_chessSubspace_of_ne {d n : ℕ} (i : Fin d) {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    Disjoint (chessSubspace d n i j₁) (chessSubspace d n i j₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((mem_chessSubspace_iff.mp hx₁).symm.trans (mem_chessSubspace_iff.mp hx₂))

/-- Along any fixed axis `i : Fin d`, the subspaces `chessSubspace d n i j` for `j : Fin n` are
pairwise disjoint. -/
theorem pairwiseDisjoint_chessSubspace (d n : ℕ) (i : Fin d) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (chessSubspace d n i) :=
  fun _ _ _ _ hne ↦ disjoint_chessSubspace_of_ne i hne

/-- The union of `chessSubspace d n i j` over all `j : Fin n` covers the entire chessboard
`Fin d → Fin n`. -/
@[simp]
theorem biUnion_chessSubspace_eq_univ (d n : ℕ) (i : Fin d) :
    (Finset.univ : Finset (Fin n)).biUnion (chessSubspace d n i) = Finset.univ := by ext x; simp

/-- Along any axis `i : Fin d`, the `(d - 1)`-dimensional subspaces `chessSubspace d n i j` for
`j : Fin n` form a finite partition (`Finpartition`) of the chessboard `Fin d → Fin n`. -/
def chessSubspaceFinpartition (d n : ℕ) (i : Fin d) :
    Finpartition (Finset.univ : Finset (Fin d → Fin n)) where
  parts := (Finset.univ : Finset (Fin n)).image (chessSubspace d n i)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨j₁, -, rfl⟩ := hA
    obtain ⟨j₂, -, rfl⟩ := hB
    exact disjoint_chessSubspace_of_ne i fun h ↦ hAB (h ▸ rfl)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, biUnion_chessSubspace_eq_univ]
  bot_notMem := by
    rw [Finset.mem_image]
    rintro ⟨j, -, hj⟩
    have hmem : (fun _ : Fin d ↦ j) ∈ chessSubspace d n i j := mem_chessSubspace_iff.mpr rfl
    rw [Finset.bot_eq_empty] at hj
    exact Finset.notMem_empty _ (hj ▸ hmem)

/-- Definitional unfolding of `chessSubspaceFinpartition`. -/
lemma chessSubspaceFinpartition_def (d n : ℕ) (i : Fin d) :
    chessSubspaceFinpartition d n i =
      ⟨(Finset.univ : Finset (Fin n)).image (chessSubspace d n i),
        (chessSubspaceFinpartition d n i).supIndep,
        (chessSubspaceFinpartition d n i).sup_parts,
        (chessSubspaceFinpartition d n i).bot_notMem⟩ := rfl

/-- The parts of `chessSubspaceFinpartition d n i` are the subspaces `chessSubspace d n i j` for
`j : Fin n`. -/
lemma parts_chessSubspaceFinpartition (d n : ℕ) (i : Fin d) :
    (chessSubspaceFinpartition d n i).parts =
      (Finset.univ : Finset (Fin n)).image (chessSubspace d n i) := rfl

/-- The number of parts in `chessSubspaceFinpartition d n i` is `n`. -/
@[simp]
theorem card_parts_chessSubspaceFinpartition (d n : ℕ) (i : Fin d) :
    (chessSubspaceFinpartition d n i).parts.card = n := by
  rw [parts_chessSubspaceFinpartition, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hmem : (fun _ : Fin d ↦ j₁) ∈ chessSubspace d n i j₁ := mem_chessSubspace_iff.mpr rfl
    rwa [h, mem_chessSubspace_iff] at hmem

/-- The `|S|`-dimensional coordinate subspace `{x : Fin d → Fin n | ∀ j ∉ S, x j = base j}` of
`Fin d → Fin n` obtained by allowing coordinates in `S` to vary freely and fixing coordinates
outside `S` to agree with `base`. -/
def chessSubspaceOfCoords {d n : ℕ} (S : Finset (Fin d)) (base : Fin d → Fin n) :
    Finset (Fin d → Fin n) :=
  Finset.univ.filter fun x ↦ ∀ j ∉ S, x j = base j

/-- Definitional unfolding of `chessSubspaceOfCoords`. -/
lemma chessSubspaceOfCoords_def {d n : ℕ} (S : Finset (Fin d)) (base : Fin d → Fin n) :
    chessSubspaceOfCoords S base = Finset.univ.filter fun x ↦ ∀ j ∉ S, x j = base j := rfl

/-- Membership of `x` in `chessSubspaceOfCoords S base` holds iff `x` agrees with `base` outside
`S`. -/
@[simp, grind =]
lemma mem_chessSubspaceOfCoords_iff {d n : ℕ} {S : Finset (Fin d)} {base x : Fin d → Fin n} :
    x ∈ chessSubspaceOfCoords S base ↔ ∀ j ∉ S, x j = base j := by simp [chessSubspaceOfCoords_def]

/-- The coordinate subspace `chessSubspaceOfCoords S base` has cardinality `n ^ S.card`. -/
@[simp]
theorem card_chessSubspaceOfCoords {d n : ℕ} (S : Finset (Fin d)) (base : Fin d → Fin n) :
    (chessSubspaceOfCoords S base).card = n ^ S.card := by
  have hbij : (chessSubspaceOfCoords S base).card = (Finset.univ : Finset (S → Fin n)).card := by
    symm
    refine Finset.card_bij (fun u _ j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else base j)
      (fun u _ ↦ mem_chessSubspaceOfCoords_iff.mpr fun j hj ↦ by simp [hj])
      (fun u₁ _ u₂ _ h ↦ funext fun ⟨j, hj⟩ ↦ by simpa [hj] using congrFun h j)
      (fun x hx ↦ ⟨fun k ↦ x k.1, Finset.mem_univ _, funext fun j ↦ by
        by_cases hj : j ∈ S <;> simp [hj, mem_chessSubspaceOfCoords_iff.mp hx j]⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Express `chessSubspace d n i j` as `chessSubspaceOfCoords` over `Finset.univ.erase i`. -/
theorem chessSubspace_eq_chessSubspaceOfCoords (d n : ℕ) (i : Fin d) (j : Fin n) :
    chessSubspace d n i j = chessSubspaceOfCoords (Finset.univ.erase i) (fun _ ↦ j) := by
  ext x; simp [mem_chessSubspace_iff, mem_chessSubspaceOfCoords_iff]

/-- Every `(d - 1)`-dimensional coordinate subspace `chessSubspace d n i j` contains `n ^ (d - 1)`
cells. -/
@[simp]
theorem card_chessSubspace (d n : ℕ) (i : Fin d) (j : Fin n) :
    (chessSubspace d n i j).card = n ^ (d - 1) := by
  rw [chessSubspace_eq_chessSubspaceOfCoords, card_chessSubspaceOfCoords,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- A `1`-dimensional coordinate subspace (file) `{x : Fin d → Fin n | ∀ j ≠ i, x j = base j}`
parallel to axis `i` through `base`. -/
def chessFile {d n : ℕ} (i : Fin d) (base : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun x ↦ ∀ j ≠ i, x j = base j

/-- Definitional unfolding of `chessFile`. -/
lemma chessFile_def {d n : ℕ} (i : Fin d) (base : Fin d → Fin n) :
    chessFile i base = Finset.univ.filter fun x ↦ ∀ j ≠ i, x j = base j := rfl

/-- Membership of `x` in `chessFile i base` holds iff `x j = base j` for all `j ≠ i`. -/
@[simp, grind =]
lemma mem_chessFile_iff {d n : ℕ} {i : Fin d} {base x : Fin d → Fin n} :
    x ∈ chessFile i base ↔ ∀ j ≠ i, x j = base j := by simp [chessFile_def]

/-- Express `chessFile i base` as `chessSubspaceOfCoords {i} base`. -/
theorem chessFile_eq_chessSubspaceOfCoords {d n : ℕ} (i : Fin d) (base : Fin d → Fin n) :
    chessFile i base = chessSubspaceOfCoords {i} base := by ext x; simp

/-- Every file `chessFile i base` contains `n` cells. -/
@[simp]
theorem card_chessFile {d n : ℕ} (i : Fin d) (base : Fin d → Fin n) :
    (chessFile i base).card = n := by
  rw [chessFile_eq_chessSubspaceOfCoords, card_chessSubspaceOfCoords,
    Finset.card_singleton, pow_one]

/-- Distinct cells lying in the same file have Hamming distance `1`. -/
theorem hammingDist_eq_one_of_mem_chessFile_of_ne {d n : ℕ} {i : Fin d}
    {base x y : Fin d → Fin n} (hx : x ∈ chessFile i base) (hy : y ∈ chessFile i base)
    (hne : x ≠ y) : hammingDist x y = 1 := by
  have hset : (Finset.univ.filter fun j : Fin d ↦ x j ≠ y j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hxy ↦ ?_, fun hji ↦ hji ▸ fun hxi ↦ hne (funext fun k ↦ ?_)⟩
    · by_contra hji
      exact hxy ((mem_chessFile_iff.mp hx j hji).trans (mem_chessFile_iff.mp hy j hji).symm)
    · by_cases hkj : k = i
      · exact hkj ▸ hxi
      · exact (mem_chessFile_iff.mp hx k hkj).trans (mem_chessFile_iff.mp hy k hkj).symm
  simp [hammingDist, hset]

/-- A `2`-dimensional coordinate subspace (layer)
`{x : Fin d → Fin n | ∀ j, j ≠ i₁ → j ≠ i₂ → x j = base j}` spanned by axes `i₁` and `i₂` through
`base`. -/
def chessLayer {d n : ℕ} (i₁ i₂ : Fin d) (base : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun x ↦ ∀ j, j ≠ i₁ → j ≠ i₂ → x j = base j

/-- Definitional unfolding of `chessLayer`. -/
lemma chessLayer_def {d n : ℕ} (i₁ i₂ : Fin d) (base : Fin d → Fin n) :
    chessLayer i₁ i₂ base =
      Finset.univ.filter fun x ↦ ∀ j, j ≠ i₁ → j ≠ i₂ → x j = base j := rfl

/-- Membership of `x` in `chessLayer i₁ i₂ base` holds iff `x j = base j` for all
`j ∉ {i₁, i₂}`. -/
@[simp, grind =]
lemma mem_chessLayer_iff {d n : ℕ} {i₁ i₂ : Fin d} {base x : Fin d → Fin n} :
    x ∈ chessLayer i₁ i₂ base ↔ ∀ j, j ≠ i₁ → j ≠ i₂ → x j = base j := by simp [chessLayer_def]

/-- Express `chessLayer i₁ i₂ base` as `chessSubspaceOfCoords {i₁, i₂} base`. -/
theorem chessLayer_eq_chessSubspaceOfCoords {d n : ℕ} (i₁ i₂ : Fin d) (base : Fin d → Fin n) :
    chessLayer i₁ i₂ base = chessSubspaceOfCoords {i₁, i₂} base := by ext x; simp [and_imp]

/-- For distinct axes `i₁ ≠ i₂`, every layer `chessLayer i₁ i₂ base` contains `n ^ 2` cells. -/
@[simp]
theorem card_chessLayer {d n : ℕ} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) (base : Fin d → Fin n) :
    (chessLayer i₁ i₂ base).card = n ^ 2 := by
  rw [chessLayer_eq_chessSubspaceOfCoords, card_chessSubspaceOfCoords, Finset.card_pair hi]

end Chessboard

/-! ### Bundled `d`-dimensional Latin supercubes (`LatinSuperCube`) -/

/-- A `d`-dimensional Latin supercube (`d`-LSC) of order `n`: a placement of `n ^ (d - 1)` pairwise
non-attacking rooks (`2 ≤ hammingDist x y` for distinct rooks) on the `d`-dimensional chessboard
`Fin d → Fin n`. -/
@[ext]
structure LatinSuperCube (d n : ℕ) where
  /-- Set of cells occupied by rooks on the `d`-dimensional chess-board `Fin d → Fin n`. -/
  rooks : Finset (Fin d → Fin n)
  /-- Distinct rooks do not attack each other (`2 ≤ hammingDist x y`). -/
  two_le_hammingDist : ∀ ⦃x⦄, x ∈ rooks → ∀ ⦃y⦄, y ∈ rooks → x ≠ y → 2 ≤ hammingDist x y
  /-- Total number of rooks equals `n ^ (d - 1)`. -/
  card_rooks : rooks.card = n ^ (d - 1)

namespace LatinSuperCube

/-- The number of rooks of `L : LatinSuperCube d n` equals `n ^ (d - 1)`. -/
@[simp]
theorem card_rooks_eq {d n : ℕ} (L : LatinSuperCube d n) : L.rooks.card = n ^ (d - 1) :=
  L.card_rooks

section FilesAndSubspaces

private lemma sum_card_filter_restrict_eq_card {d n : ℕ} (T : Finset (Fin d → Fin n))
    (S' : Finset (Fin d)) :
    ∑ u : S' → Fin n, (T.filter fun x ↦ (fun k : S' ↦ x k.1) = u).card = T.card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp

private lemma card_rooks_inter_chessFile_le_one {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (b : Fin d → Fin n) : (L.rooks ∩ chessFile i b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hne
  have h1 := hammingDist_eq_one_of_mem_chessFile_of_ne
    (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hne
  have h2 := L.two_le_hammingDist (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
  omega

/-- Every file `chessFile i base` of `Fin d → Fin n` contains exactly `1` rook of a Latin supercube
`L : LatinSuperCube d n`. -/
@[simp]
theorem card_rooks_inter_chessFile {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) : (L.rooks ∩ chessFile i base).card = 1 := by
  let S' : Finset (Fin d) := Finset.univ.erase i
  let lift : (S' → Fin n) → (Fin d → Fin n) :=
    fun u j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else base i
  have hfiber : ∀ u : S' → Fin n,
      (L.rooks.filter fun x ↦ (fun k : S' ↦ x k.1) = u) = L.rooks ∩ chessFile i (lift u) := by
    intro u; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_chessFile_iff, funext_iff, Subtype.forall,
      lift]
    refine and_congr_right fun _ ↦ ⟨fun h j hji ↦ ?_, fun h j hjS ↦ ?_⟩
    · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      simp [hjS, h j hjS]
    · simpa [hjS] using h j (Finset.mem_erase.mp hjS).1
  have hle : ∀ u ∈ (Finset.univ : Finset (S' → Fin n)),
      (L.rooks ∩ chessFile i (lift u)).card ≤ 1 :=
    fun u _ ↦ card_rooks_inter_chessFile_le_one L i (lift u)
  have hsum : ∑ u ∈ (Finset.univ : Finset (S' → Fin n)),
      (L.rooks ∩ chessFile i (lift u)).card =
        ∑ _ ∈ (Finset.univ : Finset (S' → Fin n)), 1 := by
    simp_rw [← hfiber]
    rw [sum_card_filter_restrict_eq_card, L.card_rooks, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  let u₀ : S' → Fin n := fun k ↦ base k.1
  have hfile : chessFile i (lift u₀) = chessFile i base := by
    ext x; simp only [mem_chessFile_iff, lift, u₀]
    exact forall_congr' fun j ↦ imp_congr_right fun hji ↦ by
      have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      simp [hjS]
  rw [← hfile]
  exact hall u₀ (Finset.mem_univ u₀)

/-- Every file `chessFile i base` contains a unique rook of `L : LatinSuperCube d n`. -/
theorem existsUnique_rook_in_chessFile {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) : ∃! x : Fin d → Fin n, x ∈ L.rooks ∧ x ∈ chessFile i base := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (L.card_rooks_inter_chessFile i base)
  exact ⟨a, Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a),
    fun x hx ↦ Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr hx)⟩

/-- The unique rook of `L : LatinSuperCube d n` lying in the file `chessFile i base`. -/
noncomputable def fileRook {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) : Fin d → Fin n :=
  (L.existsUnique_rook_in_chessFile i base).choose

/-- Definitional unfolding of `LatinSuperCube.fileRook`. -/
lemma fileRook_def {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d) (base : Fin d → Fin n) :
    L.fileRook i base = (L.existsUnique_rook_in_chessFile i base).choose := rfl

/-- `L.fileRook i base` is a rook of `L`. -/
@[simp]
theorem fileRook_mem_rooks {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) : L.fileRook i base ∈ L.rooks :=
  ((L.existsUnique_rook_in_chessFile i base).choose_spec).1.1

/-- `L.fileRook i base` belongs to `chessFile i base`. -/
theorem fileRook_mem_chessFile {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) : L.fileRook i base ∈ chessFile i base :=
  ((L.existsUnique_rook_in_chessFile i base).choose_spec).1.2

/-- Off axis `i`, `L.fileRook i base` agrees with `base`. -/
@[simp]
lemma fileRook_apply_of_ne {d n : ℕ} (L : LatinSuperCube d n) (i : Fin d)
    (base : Fin d → Fin n) {j : Fin d} (hj : j ≠ i) : L.fileRook i base j = base j :=
  mem_chessFile_iff.mp (L.fileRook_mem_chessFile i base) j hj

/-- Any rook `x ∈ L.rooks` lying in `chessFile i base` equals `L.fileRook i base`. -/
theorem eq_fileRook_of_mem {d n : ℕ} {L : LatinSuperCube d n} {i : Fin d}
    {base x : Fin d → Fin n} (hx : x ∈ L.rooks) (hf : x ∈ chessFile i base) :
    x = L.fileRook i base :=
  (L.existsUnique_rook_in_chessFile i base).choose_spec.2 x ⟨hx, hf⟩

/-- Construct a `LatinSuperCube d n` (`1 ≤ d`, `n ≠ 0`) from a finite set `rooks` of cells having
a unique cell in every file `chessFile i base`. -/
def ofUniqueFileRook {d n : ℕ} (hd : 1 ≤ d) [NeZero n] (rooks : Finset (Fin d → Fin n))
    (h : ∀ (i : Fin d) (base : Fin d → Fin n), ∃! x, x ∈ rooks ∧ x ∈ chessFile i base) :
    LatinSuperCube d n where
  rooks := rooks
  two_le_hammingDist x hx y hy hne := by
    by_contra hlt
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : hammingDist x y = 1)
    have hy_file : y ∈ chessFile i x := mem_chessFile_iff.mpr fun j hji ↦ by
      by_contra hxy
      have hmem : j ∈ (Finset.univ.filter fun k : Fin d ↦ x k ≠ y k) := by simp [Ne.symm hxy]
      exact hji (Finset.mem_singleton.mp (hi ▸ hmem))
    exact hne ((h i x).unique ⟨hx, mem_chessFile_iff.mpr fun _ _ ↦ rfl⟩ ⟨hy, hy_file⟩)
  card_rooks := by
    let i₀ : Fin d := ⟨0, hd⟩
    let v₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let S' : Finset (Fin d) := Finset.univ.erase i₀
    let lift : (S' → Fin n) → (Fin d → Fin n) :=
      fun u j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else v₀
    have hcard1 : ∀ u : S' → Fin n,
        (rooks.filter fun x ↦ (fun k : S' ↦ x k.1) = u).card = 1 := fun u ↦ by
      obtain ⟨w, hw, huniq⟩ := h i₀ (lift u)
      refine Finset.card_eq_one.mpr ⟨w, Finset.ext fun x ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxu⟩ ↦ huniq x ⟨hx, mem_chessFile_iff.mpr fun j hji ↦ ?_⟩, fun hxw ↦ ?_⟩
      · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        simp [lift, hjS, congrFun hxu ⟨j, hjS⟩]
      · subst hxw
        exact ⟨hw.1, funext fun ⟨j, hjS⟩ ↦ by
          simpa [lift, hjS] using mem_chessFile_iff.mp hw.2 j (Finset.mem_erase.mp hjS).1⟩
    rw [← sum_card_filter_restrict_eq_card rooks S']
    simp_rw [hcard1]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]

/-- Definitional unfolding of `LatinSuperCube.ofUniqueFileRook`. -/
lemma ofUniqueFileRook_def {d n : ℕ} (hd : 1 ≤ d) [NeZero n] (rooks : Finset (Fin d → Fin n))
    (h : ∀ (i : Fin d) (base : Fin d → Fin n), ∃! x, x ∈ rooks ∧ x ∈ chessFile i base) :
    ofUniqueFileRook hd rooks h =
      ⟨rooks, (ofUniqueFileRook hd rooks h).two_le_hammingDist,
        (ofUniqueFileRook hd rooks h).card_rooks⟩ := rfl

/-- The rook set of `ofUniqueFileRook hd rooks h` is `rooks`. -/
@[simp, grind =]
lemma rooks_ofUniqueFileRook {d n : ℕ} (hd : 1 ≤ d) [NeZero n] (rooks : Finset (Fin d → Fin n))
    (h : ∀ (i : Fin d) (base : Fin d → Fin n), ∃! x, x ∈ rooks ∧ x ∈ chessFile i base) :
    (ofUniqueFileRook hd rooks h).rooks = rooks := rfl

/-- For `1 ≤ d` and `n ≠ 0`, a finite cell set `rooks : Finset (Fin d → Fin n)` satisfies minimum
Hamming distance `2` and `rooks.card = n ^ (d - 1)` if and only if every file `chessFile i base`
contains a unique cell of `rooks`. -/
theorem two_le_hammingDist_and_card_iff_existsUnique_chessFile {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (rooks : Finset (Fin d → Fin n)) :
    ((∀ ⦃x⦄, x ∈ rooks → ∀ ⦃y⦄, y ∈ rooks → x ≠ y → 2 ≤ hammingDist x y) ∧
      rooks.card = n ^ (d - 1)) ↔
      ∀ (i : Fin d) (base : Fin d → Fin n), ∃! x, x ∈ rooks ∧ x ∈ chessFile i base :=
  ⟨fun ⟨hdist, hcard⟩ ↦ (⟨rooks, hdist, hcard⟩ : LatinSuperCube d n).existsUnique_rook_in_chessFile,
    fun h ↦ ⟨(ofUniqueFileRook hd rooks h).two_le_hammingDist,
      (ofUniqueFileRook hd rooks h).card_rooks⟩⟩

/-- For `1 ≤ d` and `n ≠ 0`, `rooks` is the rook set of some `LatinSuperCube d n` if and only if
every file `chessFile i base` contains a unique cell of `rooks`. -/
theorem exists_rooks_eq_iff_existsUnique_chessFile {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (rooks : Finset (Fin d → Fin n)) :
    (∃ L : LatinSuperCube d n, L.rooks = rooks) ↔
      ∀ (i : Fin d) (base : Fin d → Fin n), ∃! x, x ∈ rooks ∧ x ∈ chessFile i base :=
  ⟨fun ⟨L, hL⟩ ↦ hL ▸ L.existsUnique_rook_in_chessFile,
    fun h ↦ ⟨ofUniqueFileRook hd rooks h, rfl⟩⟩

/-- Every nonempty coordinate subspace `chessSubspaceOfCoords S base` (`S.Nonempty`) contains
exactly `n ^ (S.card - 1)` rooks of `L : LatinSuperCube d n`. -/
theorem card_rooks_inter_chessSubspaceOfCoords {d n : ℕ} (L : LatinSuperCube d n)
    {S : Finset (Fin d)} (hS : S.Nonempty) (base : Fin d → Fin n) :
    (L.rooks ∩ chessSubspaceOfCoords S base).card = n ^ (S.card - 1) := by
  obtain ⟨i₀, hi₀⟩ := hS
  let S' : Finset (Fin d) := S.erase i₀
  let lift : (S' → Fin n) → (Fin d → Fin n) :=
    fun u j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else base j
  have hfiber : ∀ u : S' → Fin n,
      ((L.rooks ∩ chessSubspaceOfCoords S base).filter fun x ↦ (fun k : S' ↦ x k.1) = u) =
        L.rooks ∩ chessFile i₀ (lift u) := by
    intro u; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_chessSubspaceOfCoords_iff,
      mem_chessFile_iff, lift]
    refine ⟨fun ⟨⟨hxR, hxS⟩, hxu⟩ ↦ ⟨hxR, fun j hji ↦ ?_⟩,
      fun ⟨hxR, hxf⟩ ↦ ⟨⟨hxR, fun j hjS ↦ ?_⟩, funext fun ⟨j, hjS'⟩ ↦ ?_⟩⟩
    · by_cases hjS : j ∈ S
      · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hjS⟩
        simp [hjS', congrFun hxu ⟨j, hjS'⟩]
      · simp [show j ∉ S' from fun h ↦ hjS (Finset.erase_subset i₀ S h), hxS j hjS]
    · simpa [show j ∉ S' from fun h ↦ hjS (Finset.erase_subset i₀ S h)] using
        hxf j (fun h ↦ hjS (h ▸ hi₀))
    · simpa [hjS'] using hxf j (Finset.mem_erase.mp hjS').1
  rw [← sum_card_filter_restrict_eq_card (L.rooks ∩ chessSubspaceOfCoords S base) S']
  simp_rw [hfiber, L.card_rooks_inter_chessFile]
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hi₀]

/-- For `2 ≤ d`, every `(d - 1)`-dimensional subspace `chessSubspace d n i j` contains exactly
`n ^ (d - 2)` rooks of `L : LatinSuperCube d n`. -/
@[simp]
theorem card_rooks_inter_chessSubspace {d n : ℕ} (hd : 2 ≤ d) (L : LatinSuperCube d n)
    (i : Fin d) (j : Fin n) : (L.rooks ∩ chessSubspace d n i j).card = n ^ (d - 2) := by
  have hS : (Finset.univ.erase i : Finset (Fin d)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]; omega
  rw [chessSubspace_eq_chessSubspaceOfCoords, L.card_rooks_inter_chessSubspaceOfCoords hS,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rfl

/-- Every `2`-dimensional layer `chessLayer i₁ i₂ base` (`i₁ ≠ i₂`) contains exactly `n` rooks of
`L : LatinSuperCube d n`. -/
@[simp]
theorem card_rooks_inter_chessLayer {d n : ℕ} (L : LatinSuperCube d n) {i₁ i₂ : Fin d}
    (hi : i₁ ≠ i₂) (base : Fin d → Fin n) :
    (L.rooks ∩ chessLayer i₁ i₂ base).card = n := by
  rw [chessLayer_eq_chessSubspaceOfCoords,
    L.card_rooks_inter_chessSubspaceOfCoords (Finset.insert_nonempty i₁ {i₂}),
    Finset.card_pair hi, pow_one]

/-! ### Induced `k`-dimensional supercube on a coordinate subspace (`sliceSubspace`) -/

private noncomputable def embedSubspace {d k n : ℕ} (e : Fin k ↪ Fin d) (base : Fin d → Fin n)
    (a : Fin k → Fin n) : Fin d → Fin n :=
  Function.extend e a base

private lemma embedSubspace_apply_map {d k n : ℕ} (e : Fin k ↪ Fin d) (base : Fin d → Fin n)
    (a : Fin k → Fin n) (m : Fin k) : embedSubspace e base a (e m) = a m :=
  e.injective.extend_apply a base m

private lemma embedSubspace_apply_of_notMem {d k n : ℕ} (e : Fin k ↪ Fin d)
    (base : Fin d → Fin n) (a : Fin k → Fin n) {j : Fin d} (hj : j ∉ Finset.univ.map e) :
    embedSubspace e base a j = base j :=
  Function.extend_apply' a base j (by simpa using hj)

private lemma embedSubspace_injective {d k n : ℕ} (e : Fin k ↪ Fin d) (base : Fin d → Fin n) :
    Function.Injective (embedSubspace e base) := fun a b hab ↦
  funext fun m ↦ by simpa [embedSubspace_apply_map] using congrFun hab (e m)

private lemma embedSubspace_comp_eq_of_mem {d k n : ℕ} (e : Fin k ↪ Fin d)
    {base x : Fin d → Fin n} (hx : x ∈ chessSubspaceOfCoords (Finset.univ.map e) base) :
    embedSubspace e base (fun m ↦ x (e m)) = x := by
  funext j
  by_cases hj : j ∈ (Finset.univ : Finset (Fin k)).map e
  · obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hj
    exact embedSubspace_apply_map e base (fun m ↦ x (e m)) m
  · rw [embedSubspace_apply_of_notMem e base _ hj, mem_chessSubspaceOfCoords_iff.mp hx j hj]

private lemma hammingDist_embedSubspace {d k n : ℕ} (e : Fin k ↪ Fin d) (base : Fin d → Fin n)
    (a b : Fin k → Fin n) :
    hammingDist (embedSubspace e base a) (embedSubspace e base b) = hammingDist a b := by
  have hset : (Finset.univ.filter fun j : Fin d ↦
      embedSubspace e base a j ≠ embedSubspace e base b j) =
      (Finset.univ.filter fun m : Fin k ↦ a m ≠ b m).map e := by
    ext j
    by_cases hj : j ∈ (Finset.univ : Finset (Fin k)).map e
    · obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hj
      simp [embedSubspace_apply_map]
    · have hnot : ∀ m : Fin k, e m ≠ j := by simpa using hj
      simp [embedSubspace_apply_of_notMem e base _ hj, hnot]
  rw [hammingDist, hammingDist, hset, Finset.card_map]

private lemma map_embedSubspace_rooks {d k n : ℕ} (L : LatinSuperCube d n) (e : Fin k ↪ Fin d)
    (base : Fin d → Fin n) :
    ((L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).image fun x m ↦ x (e m)).map
        ⟨embedSubspace e base, embedSubspace_injective e base⟩ =
      L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base := by
  ext x
  simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun hx ↦ ⟨fun m ↦ x (e m), ⟨x, hx, rfl⟩,
    embedSubspace_comp_eq_of_mem e (Finset.mem_inter.mp hx).2⟩⟩
  rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩
  rwa [embedSubspace_comp_eq_of_mem e (Finset.mem_inter.mp hy).2]

/-- The `k`-dimensional Latin supercube (`LatinSuperCube k n`, `1 ≤ k`) induced by slicing `L`
along the `k`-dimensional coordinate subspace `chessSubspaceOfCoords (Finset.univ.map e) base`
spanned by the axes `e : Fin k ↪ Fin d` through `base`. -/
def sliceSubspace {d k n : ℕ} (hk : 1 ≤ k) (L : LatinSuperCube d n) (e : Fin k ↪ Fin d)
    (base : Fin d → Fin n) : LatinSuperCube k n where
  rooks := (L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).image fun x m ↦ x (e m)
  two_le_hammingDist a ha b hb hne := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [← hammingDist_embedSubspace e base,
      embedSubspace_comp_eq_of_mem e (Finset.mem_inter.mp hx).2,
      embedSubspace_comp_eq_of_mem e (Finset.mem_inter.mp hy).2]
    exact L.two_le_hammingDist (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      fun hxy ↦ hne (hxy ▸ rfl)
  card_rooks := by
    have hmap := congrArg Finset.card (map_embedSubspace_rooks L e base)
    have hS : (Finset.univ.map e : Finset (Fin d)).Nonempty :=
      ⟨e ⟨0, hk⟩, Finset.mem_map_of_mem e (Finset.mem_univ _)⟩
    rw [Finset.card_map, L.card_rooks_inter_chessSubspaceOfCoords hS base, Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at hmap
    exact hmap

/-- Definitional unfolding of `LatinSuperCube.sliceSubspace`. -/
lemma sliceSubspace_def {d k n : ℕ} (hk : 1 ≤ k) (L : LatinSuperCube d n) (e : Fin k ↪ Fin d)
    (base : Fin d → Fin n) :
    L.sliceSubspace hk e base =
      ⟨(L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).image
          fun (x : Fin d → Fin n) (m : Fin k) ↦ x (e m),
        (L.sliceSubspace hk e base).two_le_hammingDist,
        (L.sliceSubspace hk e base).card_rooks⟩ := rfl

/-- A tuple `a : Fin k → Fin n` is a rook of `L.sliceSubspace hk e base` iff extending `a` along
`e` by `base` outside `Finset.univ.map e` yields a rook of `L`. -/
@[simp, grind =]
lemma mem_rooks_sliceSubspace_iff {d k n : ℕ} (hk : 1 ≤ k) {L : LatinSuperCube d n}
    {e : Fin k ↪ Fin d} {base : Fin d → Fin n} {a : Fin k → Fin n} :
    a ∈ (L.sliceSubspace hk e base).rooks ↔ Function.extend e a base ∈ L.rooks := by
  change a ∈ (L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).image
      (fun x m ↦ x (e m)) ↔ embedSubspace e base a ∈ L.rooks
  rw [Finset.mem_image]
  refine ⟨?_, fun ha ↦ ⟨embedSubspace e base a, Finset.mem_inter.mpr
    ⟨ha, mem_chessSubspaceOfCoords_iff.mpr fun j hj ↦ embedSubspace_apply_of_notMem e base a hj⟩,
    funext fun m ↦ embedSubspace_apply_map e base a m⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [embedSubspace_comp_eq_of_mem e (Finset.mem_inter.mp hx).2]
  exact (Finset.mem_inter.mp hx).1

/-- The number of rooks in `L.sliceSubspace hk e base` equals
`(L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).card`. -/
theorem card_rooks_sliceSubspace_eq_inter {d k n : ℕ} (hk : 1 ≤ k) (L : LatinSuperCube d n)
    (e : Fin k ↪ Fin d) (base : Fin d → Fin n) :
    (L.sliceSubspace hk e base).rooks.card =
      (L.rooks ∩ chessSubspaceOfCoords (Finset.univ.map e) base).card := by
  have hS : (Finset.univ.map e : Finset (Fin d)).Nonempty :=
    ⟨e ⟨0, hk⟩, Finset.mem_map_of_mem e (Finset.mem_univ _)⟩
  rw [(L.sliceSubspace hk e base).card_rooks, L.card_rooks_inter_chessSubspaceOfCoords hS base,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Induced `2`-dimensional supercube on a layer (`sliceLayer`) -/

private def embedLayer {d n : ℕ} (i₁ i₂ : Fin d) (base : Fin d → Fin n) (a : Fin 2 → Fin n) :
    Fin d → Fin n :=
  Function.update (Function.update base i₁ (a 0)) i₂ (a 1)

private lemma embedLayer_apply_first {d n : ℕ} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) (a : Fin 2 → Fin n) : embedLayer i₁ i₂ base a i₁ = a 0 := by
  simp [embedLayer, hi]

private lemma embedLayer_apply_second {d n : ℕ} (i₁ i₂ : Fin d)
    (base : Fin d → Fin n) (a : Fin 2 → Fin n) : embedLayer i₁ i₂ base a i₂ = a 1 := by
  simp [embedLayer]

private lemma embedLayer_apply_other {d n : ℕ} {i₁ i₂ j : Fin d} (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂)
    (base : Fin d → Fin n) (a : Fin 2 → Fin n) : embedLayer i₁ i₂ base a j = base j := by
  simp [embedLayer, hj₁, hj₂]

private lemma embedLayer_injective {d n : ℕ} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) : Function.Injective (embedLayer i₁ i₂ base) := fun a b hab ↦ by
  funext ⟨k, hk⟩
  match k with
  | 0 => simpa [embedLayer_apply_first hi] using congrFun hab i₁
  | 1 => simpa [embedLayer_apply_second] using congrFun hab i₂
  | _ + 2 => omega

private lemma hammingDist_embedLayer {d n : ℕ} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) (a b : Fin 2 → Fin n) :
    hammingDist (embedLayer i₁ i₂ base a) (embedLayer i₁ i₂ base b) = hammingDist a b := by
  simp only [hammingDist]
  refine Finset.card_bij (fun j _ ↦ if j = i₁ then (0 : Fin 2) else 1)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases h1 : j = i₁
    · subst h1; simpa [embedLayer_apply_first hi] using hj
    · have h2 : j = i₂ := by
        by_contra h2
        exact hj (by rw [embedLayer_apply_other h1 h2, embedLayer_apply_other h1 h2])
      subst h2; simpa [h1, embedLayer_apply_second] using hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hj₁_cases : j₁ = i₁ ∨ j₁ = i₂ := by
      by_contra hc; push Not at hc
      exact hj₁ (by rw [embedLayer_apply_other hc.1 hc.2, embedLayer_apply_other hc.1 hc.2])
    have hj₂_cases : j₂ = i₁ ∨ j₂ = i₂ := by
      by_contra hc; push Not at hc
      exact hj₂ (by rw [embedLayer_apply_other hc.1 hc.2, embedLayer_apply_other hc.1 hc.2])
    rcases hj₁_cases with rfl | rfl <;> rcases hj₂_cases with rfl | rfl <;>
      first | rfl | simp [hi.symm] at h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases k with ⟨_ | _ | k, hlt⟩
    · exact ⟨i₁, by simpa [embedLayer_apply_first hi] using hk, by simp⟩
    · exact ⟨i₂, by simpa [embedLayer_apply_second] using hk, by simp [hi.symm]⟩
    · omega

private lemma map_embedLayer_rooks {d n : ℕ} (L : LatinSuperCube d n) {i₁ i₂ : Fin d}
    (hi : i₁ ≠ i₂) (base : Fin d → Fin n) :
    (Finset.univ.filter fun a : Fin 2 → Fin n ↦
        Function.update (Function.update base i₁ (a 0)) i₂ (a 1) ∈ L.rooks).map
      ⟨embedLayer i₁ i₂ base, embedLayer_injective hi base⟩ =
      L.rooks ∩ chessLayer i₁ i₂ base := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_inter, mem_chessLayer_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨ha, fun j hj₁ hj₂ ↦ embedLayer_apply_other hj₁ hj₂ base a⟩,
    fun ⟨hxR, hxL⟩ ↦ ?_⟩
  have hxeq : embedLayer i₁ i₂ base ![x i₁, x i₂] = x := funext fun j ↦ by
    by_cases hj₁ : j = i₁
    · subst hj₁; simpa using embedLayer_apply_first hi base ![x j, x i₂]
    · by_cases hj₂ : j = i₂
      · subst hj₂; simpa using embedLayer_apply_second i₁ j base ![x i₁, x j]
      · rw [embedLayer_apply_other hj₁ hj₂, hxL j hj₁ hj₂]
  exact ⟨![x i₁, x i₂], by change embedLayer i₁ i₂ base ![x i₁, x i₂] ∈ L.rooks; rwa [hxeq], hxeq⟩

/-- The `2`-dimensional Latin supercube (`LatinSuperCube 2 n`) induced by slicing `L` along the
layer `chessLayer i₁ i₂ base` for `i₁ ≠ i₂`. -/
def sliceLayer {d n : ℕ} (L : LatinSuperCube d n) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) : LatinSuperCube 2 n where
  rooks := Finset.univ.filter fun a : Fin 2 → Fin n ↦
    Function.update (Function.update base i₁ (a 0)) i₂ (a 1) ∈ L.rooks
  two_le_hammingDist a ha b hb hne := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← hammingDist_embedLayer hi base a b]
    exact L.two_le_hammingDist ha hb ((embedLayer_injective hi base).ne hne)
  card_rooks := by
    have hmap := congrArg Finset.card (map_embedLayer_rooks L hi base)
    rw [Finset.card_map, L.card_rooks_inter_chessLayer hi base] at hmap
    simpa using hmap

/-- Definitional unfolding of `LatinSuperCube.sliceLayer`. -/
lemma sliceLayer_def {d n : ℕ} (L : LatinSuperCube d n) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) :
    L.sliceLayer hi base =
      ⟨Finset.univ.filter fun a : Fin 2 → Fin n ↦
          Function.update (Function.update base i₁ (a 0)) i₂ (a 1) ∈ L.rooks,
        (L.sliceLayer hi base).two_le_hammingDist, (L.sliceLayer hi base).card_rooks⟩ := rfl

/-- A pair `a : Fin 2 → Fin n` is a rook of `L.sliceLayer hi base` iff updating `base` at `i₁` by
`a 0` and at `i₂` by `a 1` yields a rook of `L`. -/
@[simp, grind =]
lemma mem_rooks_sliceLayer_iff {d n : ℕ} {L : LatinSuperCube d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} {a : Fin 2 → Fin n} :
    a ∈ (L.sliceLayer hi base).rooks ↔
      Function.update (Function.update base i₁ (a 0)) i₂ (a 1) ∈ L.rooks := by
  simp [sliceLayer_def]

/-- The number of rooks in `L.sliceLayer hi base` equals
`(L.rooks ∩ chessLayer i₁ i₂ base).card`. -/
theorem card_rooks_sliceLayer_eq_inter_chessLayer {d n : ℕ} (L : LatinSuperCube d n)
    {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) (base : Fin d → Fin n) :
    (L.sliceLayer hi base).rooks.card = (L.rooks ∩ chessLayer i₁ i₂ base).card := by
  rw [(L.sliceLayer hi base).card_rooks, L.card_rooks_inter_chessLayer hi base, pow_one]

end FilesAndSubspaces

/-! ### Coordinate layer permutations and supercube isotopy -/

section LayerPermutations

/-- Apply coordinatewise permutations `σ : Fin d → Equiv.Perm (Fin n)` to a cell
`x : Fin d → Fin n`. -/
def permuteCell {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n)) (x : Fin d → Fin n) : Fin d → Fin n :=
  fun i ↦ σ i (x i)

/-- Definitional unfolding of `LatinSuperCube.permuteCell`. -/
lemma permuteCell_def {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n)) (x : Fin d → Fin n) :
    permuteCell σ x = fun i ↦ σ i (x i) := rfl

/-- Evaluating `permuteCell σ x` at coordinate `i` returns `σ i (x i)`. -/
@[simp, grind =]
lemma permuteCell_apply {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n)) (x : Fin d → Fin n)
    (i : Fin d) : permuteCell σ x i = σ i (x i) := rfl

/-- The identity permutation tuple acts trivially via `permuteCell`. -/
@[simp]
lemma permuteCell_one {d n : ℕ} (x : Fin d → Fin n) : permuteCell 1 x = x := rfl

/-- Coordinatewise cell permutations compose via pointwise multiplication in
`Fin d → Equiv.Perm (Fin n)`. -/
theorem permuteCell_mul {d n : ℕ} (σ τ : Fin d → Equiv.Perm (Fin n)) (x : Fin d → Fin n) :
    permuteCell (σ * τ) x = permuteCell σ (permuteCell τ x) := rfl

/-- Left inverse law for `permuteCell σ⁻¹` and `permuteCell σ`. -/
@[simp]
lemma permuteCell_inv_apply_self {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n))
    (x : Fin d → Fin n) : permuteCell σ⁻¹ (permuteCell σ x) = x := by funext i; simp

/-- Right inverse law for `permuteCell σ` and `permuteCell σ⁻¹`. -/
@[simp]
lemma permuteCell_apply_inv_self {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n))
    (x : Fin d → Fin n) : permuteCell σ (permuteCell σ⁻¹ x) = x := by funext i; simp

/-- `permuteCell σ` is injective for every `σ : Fin d → Equiv.Perm (Fin n)`. -/
theorem permuteCell_injective {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n)) :
    Function.Injective (permuteCell σ) := fun x y h ↦ by
  rw [← permuteCell_inv_apply_self σ x, ← permuteCell_inv_apply_self σ y, h]

/-- Coordinatewise permutations preserve Hamming distance on `Fin d → Fin n`. -/
@[simp]
theorem hammingDist_permuteCell {d n : ℕ} (σ : Fin d → Equiv.Perm (Fin n))
    (x y : Fin d → Fin n) :
    hammingDist (permuteCell σ x) (permuteCell σ y) = hammingDist x y :=
  hammingDist_comp (fun i ↦ σ i) (fun i ↦ (σ i).injective)

/-- Permute the coordinate subspaces (layers) of `L : LatinSuperCube d n` along
`σ : Fin d → Equiv.Perm (Fin n)`. -/
def permuteLayers {d n : ℕ} (L : LatinSuperCube d n) (σ : Fin d → Equiv.Perm (Fin n)) :
    LatinSuperCube d n where
  rooks := L.rooks.map ⟨permuteCell σ, permuteCell_injective σ⟩
  two_le_hammingDist x hx y hy hne := by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    dsimp only [Function.Embedding.coeFn_mk] at hne ⊢
    rw [hammingDist_permuteCell]
    exact L.two_le_hammingDist hx₀ hy₀ (fun h ↦ hne (h ▸ rfl))
  card_rooks := (Finset.card_map _).trans L.card_rooks

/-- Definitional unfolding of `LatinSuperCube.permuteLayers`. -/
lemma permuteLayers_def {d n : ℕ} (L : LatinSuperCube d n) (σ : Fin d → Equiv.Perm (Fin n)) :
    L.permuteLayers σ =
      ⟨L.rooks.map ⟨permuteCell σ, permuteCell_injective σ⟩,
        (L.permuteLayers σ).two_le_hammingDist, (L.permuteLayers σ).card_rooks⟩ := rfl

/-- A cell `x` is a rook of `L.permuteLayers σ` if and only if `permuteCell σ⁻¹ x ∈ L.rooks`. -/
@[simp, grind =]
lemma mem_rooks_permuteLayers_iff {d n : ℕ} {L : LatinSuperCube d n}
    {σ : Fin d → Equiv.Perm (Fin n)} {x : Fin d → Fin n} :
    x ∈ (L.permuteLayers σ).rooks ↔ permuteCell σ⁻¹ x ∈ L.rooks := by
  change x ∈ L.rooks.map ⟨permuteCell σ, permuteCell_injective σ⟩ ↔ permuteCell σ⁻¹ x ∈ L.rooks
  rw [Finset.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
    fun h ↦ ⟨permuteCell σ⁻¹ x, h, permuteCell_apply_inv_self σ x⟩⟩

/-- Permuting the layers of `L` by the identity permutation leaves `L` unchanged. -/
@[simp]
theorem permuteLayers_one {d n : ℕ} (L : LatinSuperCube d n) : L.permuteLayers 1 = L := by
  ext x; simp [inv_one]

/-- Permuting layers by `σ` and then by `τ` equals permuting layers by `τ * σ`. -/
theorem permuteLayers_comp {d n : ℕ} (L : LatinSuperCube d n)
    (σ τ : Fin d → Equiv.Perm (Fin n)) :
    (L.permuteLayers σ).permuteLayers τ = L.permuteLayers (τ * σ) := by
  ext x; simp [mul_inv_rev, permuteCell_mul]

/-- Two `d`-dimensional Latin supercubes `L₁` and `L₂` are isotopic when `L₂` is obtained from
`L₁` by permuting coordinate layers along each axis. -/
def Isotopic {d n : ℕ} (L₁ L₂ : LatinSuperCube d n) : Prop :=
  ∃ σ : Fin d → Equiv.Perm (Fin n), L₂ = L₁.permuteLayers σ

/-- Definitional unfolding of `LatinSuperCube.Isotopic`. -/
lemma isotopic_def {d n : ℕ} (L₁ L₂ : LatinSuperCube d n) :
    L₁.Isotopic L₂ = ∃ σ : Fin d → Equiv.Perm (Fin n), L₂ = L₁.permuteLayers σ := rfl

/-- Characterization of `L₁.Isotopic L₂` by coordinate layer permutations. -/
@[simp, grind =]
lemma isotopic_iff {d n : ℕ} {L₁ L₂ : LatinSuperCube d n} :
    L₁.Isotopic L₂ ↔ ∃ σ : Fin d → Equiv.Perm (Fin n), L₂ = L₁.permuteLayers σ := Iff.rfl

/-- Supercube isotopy is reflexive. -/
theorem Isotopic.refl {d n : ℕ} (L : LatinSuperCube d n) : L.Isotopic L :=
  ⟨1, L.permuteLayers_one.symm⟩

/-- Supercube isotopy is symmetric. -/
theorem Isotopic.symm {d n : ℕ} {L₁ L₂ : LatinSuperCube d n} (h : L₁.Isotopic L₂) :
    L₂.Isotopic L₁ := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ⁻¹, by rw [permuteLayers_comp, inv_mul_cancel, permuteLayers_one]⟩

/-- Supercube isotopy is transitive. -/
theorem Isotopic.trans {d n : ℕ} {L₁ L₂ L₃ : LatinSuperCube d n}
    (h₁₂ : L₁.Isotopic L₂) (h₂₃ : L₂.Isotopic L₃) : L₁.Isotopic L₃ := by
  obtain ⟨σ, rfl⟩ := h₁₂; obtain ⟨τ, rfl⟩ := h₂₃
  exact ⟨τ * σ, L₁.permuteLayers_comp σ τ⟩

/-- Supercube isotopy is an equivalence relation on `LatinSuperCube d n`. -/
theorem isotopic_equivalence (d n : ℕ) : Equivalence (Isotopic (d := d) (n := n)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Every supercube `L` is isotopic to `L.permuteLayers σ`. -/
theorem isotopic_permuteLayers {d n : ℕ} (L : LatinSuperCube d n)
    (σ : Fin d → Equiv.Perm (Fin n)) : L.Isotopic (L.permuteLayers σ) := ⟨σ, rfl⟩

end LayerPermutations

/-! ### Canonical cyclic hypercube and non-vacuity instances -/

section CyclicAndWitnesses

/-- The canonical cyclic `d`-dimensional Latin supercube of order `n` (`d ≠ 0`, `n ≠ 0`), whose
rooks occupy the modular zero-sum hyperplane
`{x : Fin d → Fin n | ∑ i : Fin d, (x i : ZMod n) = 0}`. -/
def cyclic (d n : ℕ) [NeZero d] [NeZero n] : LatinSuperCube d n :=
  ofUniqueFileRook (Nat.pos_of_ne_zero (NeZero.ne d))
    (Finset.univ.filter fun x : Fin d → Fin n ↦ ∑ i : Fin d, (x i : ZMod n) = 0)
    fun i base ↦ by
      let s : ZMod n := -∑ j ∈ Finset.univ.erase i, (base j : ZMod n)
      let v : Fin n := ⟨s.val, ZMod.val_lt s⟩
      have hv : (v : ZMod n) = s := ZMod.natCast_zmod_val s
      refine ⟨Function.update base i v, ?_, fun x ⟨hxR, hxF⟩ ↦ ?_⟩
      · refine ⟨?_, mem_chessFile_iff.mpr fun j hj ↦ Function.update_of_ne hj v base⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hv]
        have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update base i v j : ZMod n) =
            ∑ j ∈ Finset.univ.erase i, (base j : ZMod n) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsum]; exact neg_add_cancel _
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxR
        have hsum : ∑ j ∈ Finset.univ.erase i, (x j : ZMod n) =
            ∑ j ∈ Finset.univ.erase i, (base j : ZMod n) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [mem_chessFile_iff.mp hxF j (Finset.ne_of_mem_erase hj)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum] at hxR
        have hxi_val : (x i : ℕ) = v.val := by
          have h1 := congrArg ZMod.val (eq_neg_of_add_eq_zero_left hxR)
          rwa [ZMod.val_natCast_of_lt (x i).isLt] at h1
        funext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact Fin.ext hxi_val
        · rw [Function.update_of_ne hji, mem_chessFile_iff.mp hxF j hji]

/-- Definitional unfolding of `LatinSuperCube.cyclic`. -/
lemma cyclic_def (d n : ℕ) [NeZero d] [NeZero n] :
    cyclic d n =
      ⟨Finset.univ.filter fun x : Fin d → Fin n ↦ ∑ i : Fin d, (x i : ZMod n) = 0,
        (cyclic d n).two_le_hammingDist, (cyclic d n).card_rooks⟩ := rfl

/-- A cell `x` is a rook of `cyclic d n` iff the sum of its coordinates in `ZMod n` is `0`. -/
@[simp, grind =]
lemma mem_rooks_cyclic_iff {d n : ℕ} [NeZero d] [NeZero n] {x : Fin d → Fin n} :
    x ∈ (cyclic d n).rooks ↔ ∑ i : Fin d, (x i : ZMod n) = 0 := by simp [cyclic_def]

/-- For every dimension `d` and nonzero order `n`, `LatinSuperCube d n` is nonempty. -/
instance instNonempty (d n : ℕ) [NeZero n] : Nonempty (LatinSuperCube d n) := by
  rcases d with _ | d
  · exact ⟨⟨Finset.univ, fun x _ y _ hne ↦ (hne (Subsingleton.elim x y)).elim, by simp⟩⟩
  · exact ⟨cyclic (d + 1) n⟩

/-- There exist at least two distinct `3`-dimensional Latin supercubes of order `3`. -/
instance instNontrivialThreeThree : Nontrivial (LatinSuperCube 3 3) := by
  refine ⟨⟨cyclic 3 3, (cyclic 3 3).permuteLayers ![Equiv.swap 0 1, 1, 1], fun h ↦ ?_⟩⟩
  have h0 : (0 : Fin 3 → Fin 3) ∈ (cyclic 3 3).rooks := by simp [mem_rooks_cyclic_iff]
  rw [h, mem_rooks_permuteLayers_iff, mem_rooks_cyclic_iff] at h0
  revert h0; decide

/-- The hypothesis `2 ≤ d` in `card_rooks_inter_chessSubspace` cannot be weakened to `1 ≤ d`:
for `d = 1` and `n = 2`, there exist `L : LatinSuperCube 1 2`, `i : Fin 1`, and `j : Fin 2` such
that `(L.rooks ∩ chessSubspace 1 2 i j).card ≠ 2 ^ (1 - 2)`. -/
theorem exists_card_rooks_inter_chessSubspace_ne_dim_one :
    ∃ (L : LatinSuperCube 1 2) (i : Fin 1) (j : Fin 2),
      (L.rooks ∩ chessSubspace 1 2 i j).card ≠ 2 ^ (1 - 2) := by
  refine ⟨cyclic 1 2, 0, 1, ?_⟩
  have hempty : (cyclic 1 2).rooks ∩ chessSubspace 1 2 0 1 = ∅ := by
    ext x
    simp only [Finset.mem_inter, mem_rooks_cyclic_iff, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, mem_chessSubspace_iff, Finset.notMem_empty, iff_false, not_and]
    intro hx0 hx1
    rw [hx1] at hx0
    revert hx0
    decide
  rw [hempty, Finset.card_empty]
  decide

end CyclicAndWitnesses

end LatinSuperCube

end Papers.arxiv_2208_04113
