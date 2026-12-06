module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Green's
   relations and unit-regularity for semigroup of transformations whose characters are
   bijective", arXiv:2212.14239 (v1), https://arxiv.org/abs/2212.14239v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14239.GreensRelations

/-!
# Separation of Green's $\mathcal{D}$- and $\mathcal{J}$-Relations on $\mathcal{B}(X, \mathcal{P})$

This module formalizes Section 4 Example 4.9 and Proposition 4.10 of Sarkar and Singh
(`arXiv:2212.14239v1`) on the submonoid $\mathcal{B}(X, \mathcal{P})$
(`Semigroup.bijectiveCharacterSubmonoid hP`) of partition-preserving transformations on
`(Function.End X)ᵐᵒᵖ` with bijective character:

1. **Concrete separation on $\mathbb{N}^+$ with blocks of sizes $1$, $2$, and $4$**:
   on $X = \mathbb{N}^+$ (`ℕ+`) equipped with the index set
   $I = \{1, 3, 5k, 5k + 1 : k \in \mathbb{N}^+\}$ (`pnatSepIndexSet`) and partition
   $X_1 = \{1, 2\}$, $X_3 = \{3, 4\}$, $X_{5k} = \{5k\}$,
   $X_{5k+1} = \{5k+1, 5k+2, 5k+3, 5k+4\}$ (`pnatSepBlock`, `pnatSepPartition`), the map
   `pnatSepMapF` collapsing $X_1$ to $\{1\}$ and fixing $X \setminus X_1$ and the identity map
   `pnatSepMapG` both have trivial character (`charPerm = 1`), satisfy
   `blockImageCardCount pnatSepPartition pnatSepMapF 2 = 1` versus
   `blockImageCardCount pnatSepPartition pnatSepMapG 2 = 2` (so `¬ GreenD f g`), yet satisfy
   `GreenJ f g` via `α = 1` and the explicit shift permutation `pnatSepBetaPerm`
   (`greenJ_and_not_greenD_pnatSepMap`, `greenDSetoid_ne_greenJSetoid_pnatSepPartition`).
2. **General separation when infinitely many blocks have size at least $3$**:
   for any indexed partition `hP : IndexedPartition P` whose set of blocks of cardinality at least
   $3$, $J = \{i \in I : |P_i| \ge 3\}$, is infinite, there exist transformations
   `f g : bijectiveCharacterSubmonoid hP` with `Semigroup.GreenJ f g ∧ ¬ Semigroup.GreenD f g`
   (`exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite`), whence
   `Semigroup.greenDSetoid (bijectiveCharacterSubmonoid hP) ≠
     Semigroup.greenJSetoid (bijectiveCharacterSubmonoid hP)`
   (`greenDSetoid_ne_greenJSetoid_bijectiveCharacterSubmonoid_of_infinite`) and
   `Semigroup.GreenD ≠ Semigroup.GreenJ` on `bijectiveCharacterSubmonoid hP`
   (`greenD_ne_greenJ_bijectiveCharacterSubmonoid_of_infinite`).

## Main declarations

All declarations below live in the `Papers.arxiv_2212_14239` namespace:

- `pnatSepIndexSet`, `pnatSepIndexSet_def`, `mem_pnatSepIndexSet_iff`,
  `mem_pnatSepIndexSet_iff_mod`
- `pnatSepBlock`, `pnatSepBlock_def`, `pnatSepPartition`
- `pnatSepMapF`, `pnatSepMapF_def`, `unop_coe_pnatSepMapF_apply`, `charPerm_pnatSepMapF`,
  `pnatSepMapG`, `pnatSepMapG_def`, `unop_coe_pnatSepMapG_apply`, `charPerm_pnatSepMapG`
- `blockImageCardCount_pnatSepMapF_two`, `blockImageCardCount_pnatSepMapG_two`,
  `pnatSepBetaPerm`, `pnatSepBetaPerm_def`, `coe_pnatSepBetaPerm_apply`,
  `greenJ_and_not_greenD_pnatSepMap`, `greenDSetoid_ne_greenJSetoid_pnatSepPartition`
- `exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite`,
  `greenDSetoid_ne_greenJSetoid_bijectiveCharacterSubmonoid_of_infinite`,
  `greenD_ne_greenJ_bijectiveCharacterSubmonoid_of_infinite`

## Source correspondence

- `main.tex` (`arXiv:2212.14239v1`, Section 4, lines 555–627;
  declarations in `Papers.arxiv_2212_14239`):
  - Example 4.9 (lines 555–579):
    `pnatSepIndexSet`, `pnatSepBlock`, `pnatSepPartition`, `pnatSepMapF`, `pnatSepMapG`,
    `blockImageCardCount_pnatSepMapF_two`, `blockImageCardCount_pnatSepMapG_two`,
    `pnatSepBetaPerm`, `greenJ_and_not_greenD_pnatSepMap`,
    `greenDSetoid_ne_greenJSetoid_pnatSepPartition`.
  - Proposition 4.10 (`\label{p3-infinite}`, lines 586–627):
    `exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite`,
    `greenDSetoid_ne_greenJSetoid_bijectiveCharacterSubmonoid_of_infinite`,
    `greenD_ne_greenJ_bijectiveCharacterSubmonoid_of_infinite`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2212_14239

open Semigroup

/-! ### Shared private helpers -/

section Helpers

private lemma mk_pair_of_ne {α : Type u} {x y : α} (hxy : x ≠ y) :
    Cardinal.mk ↥({x, y} : Set α) = 2 := by
  rw [Cardinal.mk_insert (Set.mem_singleton_iff.not.mpr hxy), Cardinal.mk_singleton]
  norm_cast

private lemma mk_triple_of_ne {α : Type u} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : Cardinal.mk ↥({x, y, z} : Set α) = 3 := by
  have hx : x ∉ ({y, z} : Set α) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxy, hxz⟩
  rw [Cardinal.mk_insert hx, mk_pair_of_ne hyz]
  norm_cast

private lemma mk_quad_of_ne {α : Type u} {w x y z : α} (hwx : w ≠ x) (hwy : w ≠ y)
    (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Cardinal.mk ↥({w, x, y, z} : Set α) = 4 := by
  have hw : w ∉ ({x, y, z} : Set α) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hwx, hwy, hwz⟩
  rw [Cardinal.mk_insert hw, mk_triple_of_ne hxy hxz hyz]
  norm_cast

private lemma blockImageCardCount_eq_of_greenD {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) {f g : bijectiveCharacterSubmonoid hP}
    (h : GreenD f g) (κ : Cardinal.{u}) :
    blockImageCardCount hP f κ = blockImageCardCount hP g κ := by
  obtain ⟨α, hα⟩ := (greenD_bijectiveCharacterSubmonoid_iff hP f g).mp h
  rw [blockImageCardCount_def, blockImageCardCount_def]
  exact Cardinal.mk_congr
    { toFun := fun i ↦
        ⟨α i.1, by
          rw [mem_blockImageCardIndexSet_iff, ← hα i.1]
          exact (mem_blockImageCardIndexSet_iff hP f κ).mp i.2⟩
      invFun := fun j ↦
        ⟨α.symm j.1, by
          rw [mem_blockImageCardIndexSet_iff, hα (α.symm j.1), α.apply_symm_apply]
          exact (mem_blockImageCardIndexSet_iff hP g κ).mp j.2⟩
      left_inv := fun i ↦ Subtype.ext (α.symm_apply_apply i.1)
      right_inv := fun j ↦ Subtype.ext (α.apply_symm_apply j.1) }

private lemma one_le_mk_image_block {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) (i : I) :
    (1 : Cardinal.{u}) ≤ Cardinal.mk ↥(f.1.unop '' P i) := by
  have : Nonempty ↥(f.1.unop '' P i) :=
    ⟨⟨f.1.unop (hP.some i), hP.some i, hP.some_mem i, rfl⟩⟩
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)

end Helpers

/-! ### 1. Concrete $\mathcal{D} \ne \mathcal{J}$ example on $\mathbb{N}^+$ -/

section PNatSeparationExample

open scoped Function

/-- The block index subset $I = \{1, 3, 5k, 5k + 1 : k \in \mathbb{N}^+\} \subseteq \mathbb{N}^+$
on `ℕ+` used to separate Green's $\mathcal{D}$- and $\mathcal{J}$-relations. -/
def pnatSepIndexSet : Set ℕ+ :=
  {i : ℕ+ | (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨
    (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ)) ∨ (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ) + 1)}

lemma pnatSepIndexSet_def :
    pnatSepIndexSet =
      {i : ℕ+ | (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨
        (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ)) ∨ (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ) + 1)} := by
  rfl

@[simp, grind =]
theorem mem_pnatSepIndexSet_iff {i : ℕ+} :
    i ∈ pnatSepIndexSet ↔
      (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨
        (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ)) ∨ (∃ k : ℕ+, (i : ℕ) = 5 * (k : ℕ) + 1) := by
  rfl

/-- Modular-arithmetic characterization of membership in `pnatSepIndexSet`. -/
theorem mem_pnatSepIndexSet_iff_mod {i : ℕ+} :
    i ∈ pnatSepIndexSet ↔
      (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨ 5 ∣ (i : ℕ) ∨ (6 ≤ (i : ℕ) ∧ (i : ℕ) % 5 = 1) := by
  rw [mem_pnatSepIndexSet_iff]
  have hipos : 0 < (i : ℕ) := i.2
  constructor
  · rintro (h1 | h3 | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
    · have hkpos : 0 < (k : ℕ) := k.2
      exact Or.inr (Or.inr (Or.inr (by omega)))
  · rintro (h1 | h3 | hdvd | ⟨h6, hmod⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
    · have hqpos : 0 < (i : ℕ) / 5 := by omega
      refine Or.inr (Or.inr (Or.inl ⟨⟨(i : ℕ) / 5, hqpos⟩, ?_⟩))
      change (i : ℕ) = 5 * ((i : ℕ) / 5)
      omega
    · have hqpos : 0 < (i : ℕ) / 5 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨⟨(i : ℕ) / 5, hqpos⟩, ?_⟩))
      change (i : ℕ) = 5 * ((i : ℕ) / 5) + 1
      omega

/-- The indexed family of blocks on `ℕ+` given by $X_1 = \{1, 2\}$, $X_3 = \{3, 4\}$,
$X_{5k} = \{5k\}$, and $X_{5k+1} = \{5k+1, 5k+2, 5k+3, 5k+4\}$ for $k \in \mathbb{N}^+$. -/
def pnatSepBlock (i : ↥pnatSepIndexSet) : Set ℕ+ :=
  if i.1 = 1 then
    {1, 2}
  else if i.1 = 3 then
    {3, 4}
  else if 5 ∣ (i.1 : ℕ) then
    {i.1}
  else
    {i.1, i.1 + 1, i.1 + 2, i.1 + 3}

lemma pnatSepBlock_def (i : ↥pnatSepIndexSet) :
    pnatSepBlock i =
      if i.1 = 1 then
        {1, 2}
      else if i.1 = 3 then
        {3, 4}
      else if 5 ∣ (i.1 : ℕ) then
        {i.1}
      else
        {i.1, i.1 + 1, i.1 + 2, i.1 + 3} := by
  rfl

/-- `pnatSepBlock` forms an indexed partition of `ℕ+`. -/
noncomputable def pnatSepPartition : IndexedPartition pnatSepBlock := by
  have hbounds : ∀ {i : ↥pnatSepIndexSet} {x : ℕ+}, x ∈ pnatSepBlock i →
      ((i.1 : ℕ) = 1 ∧ ((x : ℕ) = 1 ∨ (x : ℕ) = 2)) ∨
        ((i.1 : ℕ) = 3 ∧ ((x : ℕ) = 3 ∨ (x : ℕ) = 4)) ∨
        (5 ∣ (i.1 : ℕ) ∧ (x : ℕ) = (i.1 : ℕ)) ∨
        (6 ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) % 5 = 1 ∧
          ((x : ℕ) = (i.1 : ℕ) ∨ (x : ℕ) = (i.1 : ℕ) + 1 ∨
            (x : ℕ) = (i.1 : ℕ) + 2 ∨ (x : ℕ) = (i.1 : ℕ) + 3)) := by
    intro i x hx
    have hi := mem_pnatSepIndexSet_iff_mod.mp i.2
    rw [pnatSepBlock_def] at hx
    split_ifs at hx with h1 h3 h5
    · have hi1 : (i.1 : ℕ) = 1 := congrArg Subtype.val h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨hi1, Or.inl rfl⟩
      · exact Or.inl ⟨hi1, Or.inr rfl⟩
    · have hi3 : (i.1 : ℕ) = 3 := congrArg Subtype.val h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl ⟨hi3, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨hi3, Or.inr rfl⟩)
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))
    · have h1' : (i.1 : ℕ) ≠ 1 := fun h ↦ h1 (PNat.coe_inj.mp h)
      have h3' : (i.1 : ℕ) ≠ 3 := fun h ↦ h3 (PNat.coe_inj.mp h)
      have h61 : 6 ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) % 5 = 1 := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨h61.1, h61.2, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h61.1, h61.2, Or.inr (Or.inl rfl)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h61.1, h61.2, Or.inr (Or.inr (Or.inl rfl))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h61.1, h61.2, Or.inr (Or.inr (Or.inr rfl))⟩))
  refine IndexedPartition.mk' pnatSepBlock ?_ ?_ ?_
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hne : (i.1 : ℕ) ≠ (j.1 : ℕ) := fun h ↦ hij (Subtype.ext (PNat.coe_inj.mp h))
    have bi := hbounds hxi
    have bj := hbounds hxj
    omega
  · intro i
    rw [pnatSepBlock_def]
    split_ifs
    · exact ⟨1, Set.mem_insert _ _⟩
    · exact ⟨3, Set.mem_insert _ _⟩
    · exact ⟨i.1, Set.mem_singleton _⟩
    · exact ⟨i.1, Set.mem_insert _ _⟩
  · intro x
    have hxpos : 0 < (x : ℕ) := x.2
    by_cases hle2 : (x : ℕ) ≤ 2
    · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
      change x ∈ ({1, 2} : Set ℕ+)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj, PNat.val_ofNat]
      omega
    · by_cases hle4 : (x : ℕ) ≤ 4
      · refine ⟨⟨3, Or.inr (Or.inl rfl)⟩, ?_⟩
        change x ∈ ({3, 4} : Set ℕ+)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj, PNat.val_ofNat]
        omega
      · by_cases hdvd : 5 ∣ (x : ℕ)
        · have hxmem : x ∈ pnatSepIndexSet :=
            mem_pnatSepIndexSet_iff_mod.mpr (Or.inr (Or.inr (Or.inl hdvd)))
          refine ⟨⟨x, hxmem⟩, ?_⟩
          have hne1 : x ≠ 1 := fun h ↦ hle2 (by rw [h]; decide)
          have hne3 : x ≠ 3 := fun h ↦ hle4 (by rw [h]; decide)
          simp only [pnatSepBlock_def, hne1, hne3, hdvd, ↓reduceIte, Set.mem_singleton_iff]
        · let m : ℕ := 5 * ((x : ℕ) / 5) + 1
          have hmpos : 0 < m := by omega
          have hm61 : 6 ≤ m ∧ m % 5 = 1 := by omega
          let idx : ℕ+ := ⟨m, hmpos⟩
          have hidx_coe : (idx : ℕ) = m := rfl
          have hidx_mem : idx ∈ pnatSepIndexSet :=
            mem_pnatSepIndexSet_iff_mod.mpr (Or.inr (Or.inr (Or.inr hm61)))
          refine ⟨⟨idx, hidx_mem⟩, ?_⟩
          have hne1 : idx ≠ 1 := fun h ↦ by
            have hc : m = 1 := congrArg Subtype.val h
            omega
          have hne3 : idx ≠ 3 := fun h ↦ by
            have hc : m = 3 := congrArg Subtype.val h
            omega
          have hndvd : ¬ 5 ∣ m := by omega
          rw [pnatSepBlock_def]
          dsimp only
          simp only [hne1, hne3, hidx_coe, hndvd, ↓reduceIte, Set.mem_insert_iff,
            Set.mem_singleton_iff, ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat]
          omega

/-- The transformation $f \in \mathcal{B}(\mathbb{N}^+, \mathcal{P})$ mapping $X_1 = \{1, 2\}$ to
$1$ and fixing every element outside $X_1$. -/
noncomputable def pnatSepMapF : bijectiveCharacterSubmonoid pnatSepPartition :=
  mkBijectiveCharacter pnatSepPartition (fun x ↦ if x = 1 ∨ x = 2 then 1 else x) 1 fun i ↦ by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Equiv.Perm.one_apply]
    split_ifs with hx12
    · have hx1 : x ∈ pnatSepBlock ⟨1, Or.inl rfl⟩ := hx12
      have hi : i = ⟨1, Or.inl rfl⟩ := pnatSepPartition.eq_of_mem hx hx1
      subst hi
      exact Set.mem_insert _ _
    · exact hx

lemma pnatSepMapF_def :
    (pnatSepMapF : (Function.End ℕ+)ᵐᵒᵖ) =
      MulOpposite.op (fun x : ℕ+ ↦ if x = 1 ∨ x = 2 then 1 else x) :=
  mkBijectiveCharacter_def _ _ _ _

@[simp, grind =]
theorem unop_coe_pnatSepMapF_apply (x : ℕ+) :
    (pnatSepMapF : (Function.End ℕ+)ᵐᵒᵖ).unop x = if x = 1 ∨ x = 2 then 1 else x :=
  unop_coe_mkBijectiveCharacter_apply _ _ _ _ x

@[simp]
theorem charPerm_pnatSepMapF : charPerm pnatSepPartition pnatSepMapF = 1 :=
  charPerm_mkBijectiveCharacter _ _ _ _

/-- The identity transformation $g = \mathrm{id}_{\mathbb{N}^+} \in
\mathcal{B}(\mathbb{N}^+, \mathcal{P})$. -/
noncomputable def pnatSepMapG : bijectiveCharacterSubmonoid pnatSepPartition :=
  1

lemma pnatSepMapG_def : pnatSepMapG = 1 := by
  rfl

@[simp, grind =]
theorem unop_coe_pnatSepMapG_apply (x : ℕ+) :
    (pnatSepMapG : (Function.End ℕ+)ᵐᵒᵖ).unop x = x := by
  rfl

@[simp]
theorem charPerm_pnatSepMapG : charPerm pnatSepPartition pnatSepMapG = 1 := by
  rw [pnatSepMapG_def, charPerm_one]

private def pnatSepIdxOne : ↥pnatSepIndexSet := ⟨1, Or.inl rfl⟩

private def pnatSepIdxThree : ↥pnatSepIndexSet := ⟨3, Or.inr (Or.inl rfl)⟩

private lemma card_image_pnatSepMapF (i : ↥pnatSepIndexSet) :
    Cardinal.mk ↥(pnatSepMapF.1.unop '' pnatSepBlock i) =
      if i.1 = 1 then 1
      else if i.1 = 3 then 2
      else if 5 ∣ (i.1 : ℕ) then 1
      else 4 := by
  let f₀ : ℕ+ → ℕ+ := fun x ↦ if x = 1 ∨ x = 2 then 1 else x
  have himg0 : pnatSepMapF.1.unop '' pnatSepBlock i = f₀ '' pnatSepBlock i := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (unop_coe_pnatSepMapF_apply x).symm.trans hy⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (unop_coe_pnatSepMapF_apply x).trans hy⟩⟩
  rw [himg0]
  have hi := mem_pnatSepIndexSet_iff_mod.mp i.2
  rw [pnatSepBlock_def]
  split_ifs with h1 h3 h5
  · have himg : f₀ '' ({1, 2} : Set ℕ+) = {1} := by
      ext y
      simp only [f₀, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
      · rintro rfl
        exact ⟨1, Or.inl rfl, by simp⟩
    rw [himg, Cardinal.mk_singleton]
  · have himg : f₀ '' ({3, 4} : Set ℕ+) = {3, 4} := by
      ext y
      simp only [f₀, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
      · rintro (rfl | rfl)
        · exact ⟨3, Or.inl rfl, by decide⟩
        · exact ⟨4, Or.inr rfl, by decide⟩
    rw [himg]
    exact mk_pair_of_ne (by decide)
  · rw [Set.image_singleton, Cardinal.mk_singleton]
  · have h1' : (i.1 : ℕ) ≠ 1 := fun h ↦ h1 (PNat.coe_inj.mp h)
    have h3' : (i.1 : ℕ) ≠ 3 := fun h ↦ h3 (PNat.coe_inj.mp h)
    have h6 : 6 ≤ (i.1 : ℕ) := by omega
    have hfix : ∀ x ∈ ({i.1, i.1 + 1, i.1 + 2, i.1 + 3} : Set ℕ+), f₀ x = x := by
      intro x hx
      dsimp only [f₀]
      split_ifs with hx12
      · exfalso
        rcases hx12 with rfl | rfl <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj,
            PNat.add_coe, PNat.val_ofNat] at hx <;>
          omega
      · rfl
    have himg : f₀ '' ({i.1, i.1 + 1, i.1 + 2, i.1 + 3} : Set ℕ+) =
        {i.1, i.1 + 1, i.1 + 2, i.1 + 3} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hfix x hx]
      · intro hy
        exact ⟨y, hy, hfix y hy⟩
    rw [himg]
    refine mk_quad_of_ne ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [ne_eq, ← PNat.coe_inj]; simp only [PNat.add_coe, PNat.val_ofNat]; omega)

private lemma card_image_pnatSepMapG (i : ↥pnatSepIndexSet) :
    Cardinal.mk ↥(pnatSepMapG.1.unop '' pnatSepBlock i) =
      if i.1 = 1 then 2
      else if i.1 = 3 then 2
      else if 5 ∣ (i.1 : ℕ) then 1
      else 4 := by
  have himg : pnatSepMapG.1.unop '' pnatSepBlock i = pnatSepBlock i := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [himg, pnatSepBlock_def]
  split_ifs with h1 h3 h5
  · exact mk_pair_of_ne (by decide)
  · exact mk_pair_of_ne (by decide)
  · exact Cardinal.mk_singleton i.1
  · refine mk_quad_of_ne ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [ne_eq, ← PNat.coe_inj]; simp only [PNat.add_coe, PNat.val_ofNat]; omega)

/-- Under `pnatSepMapF`, exactly one block image ($X_3 f = \{3, 4\}$) has cardinality $2$. -/
theorem blockImageCardCount_pnatSepMapF_two :
    blockImageCardCount pnatSepPartition pnatSepMapF 2 = 1 := by
  have hset : blockImageCardIndexSet pnatSepPartition pnatSepMapF 2 = {pnatSepIdxThree} := by
    ext i
    rw [mem_blockImageCardIndexSet_iff, card_image_pnatSepMapF, Set.mem_singleton_iff]
    split_ifs with h1 h3 h5
    · refine ⟨fun h ↦ absurd h (by norm_cast), fun h ↦ ?_⟩
      rw [h] at h1
      exact absurd h1 (by decide)
    · exact ⟨fun _ ↦ Subtype.ext h3, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd h (by norm_cast), fun h ↦ ?_⟩
      rw [h] at h3
      exact absurd rfl h3
    · refine ⟨fun h ↦ absurd h (by norm_cast), fun h ↦ ?_⟩
      rw [h] at h3
      exact absurd rfl h3
  rw [blockImageCardCount_def, hset, Cardinal.mk_singleton]

/-- Under `pnatSepMapG`, exactly two block images ($X_1 g = \{1, 2\}$ and $X_3 g = \{3, 4\}$) have
cardinality $2$. -/
theorem blockImageCardCount_pnatSepMapG_two :
    blockImageCardCount pnatSepPartition pnatSepMapG 2 = 2 := by
  have hset :
      blockImageCardIndexSet pnatSepPartition pnatSepMapG 2 =
        {pnatSepIdxOne, pnatSepIdxThree} := by
    ext i
    rw [mem_blockImageCardIndexSet_iff, card_image_pnatSepMapG, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    split_ifs with h1 h3 h5
    · exact ⟨fun _ ↦ Or.inl (Subtype.ext h1), fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Subtype.ext h3), fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd h (by norm_cast), ?_⟩
      rintro (rfl | rfl)
      · exact absurd rfl h1
      · exact absurd rfl h3
    · refine ⟨fun h ↦ absurd h (by norm_cast), ?_⟩
      rintro (rfl | rfl)
      · exact absurd rfl h1
      · exact absurd rfl h3
  have hne : pnatSepIdxOne ≠ pnatSepIdxThree := fun h ↦
    absurd (congrArg Subtype.val h) (by decide)
  rw [blockImageCardCount_def, hset, mk_pair_of_ne hne]

/-- The explicit index permutation $\beta \in \mathrm{Sym}(I)$ on `pnatSepIndexSet` sending
$1 \mapsto 6$, $3 \mapsto 3$, $5 \mapsto 1$, $5k \mapsto 5(k - 1)$ for $k \ge 2$, and
$5k + 1 \mapsto 5(k + 1) + 1$ for $k \ge 1$. -/
def pnatSepBetaPerm : Equiv.Perm ↥pnatSepIndexSet :=
  let fwdCoe : ∀ {i : ℕ+}, i ∈ pnatSepIndexSet →
      (((if i = 1 then 6 else if i = 3 then 3 else if i = 5 then 1
        else if 5 ∣ (i : ℕ) then i - 5 else i + 5 : ℕ+) : ℕ)) =
      if (i : ℕ) = 1 then 6 else if (i : ℕ) = 3 then 3 else if (i : ℕ) = 5 then 1
        else if 5 ∣ (i : ℕ) then (i : ℕ) - 5 else (i : ℕ) + 5 := fun {i} hi ↦ by
    have himod := mem_pnatSepIndexSet_iff_mod.mp hi
    have hipos : 0 < (i : ℕ) := i.2
    simp only [← PNat.coe_inj, PNat.val_ofNat]
    split_ifs with h1 h3 h5 hdvd
    · rfl
    · rfl
    · rfl
    · rw [PNat.sub_coe]
      have hgt : (5 : ℕ+) < i := by rw [← PNat.coe_lt_coe]; change 5 < (i : ℕ); omega
      simp only [hgt, ↓reduceIte, PNat.val_ofNat]
    · rfl
  let invCoe : ∀ {i : ℕ+}, i ∈ pnatSepIndexSet →
      (((if i = 6 then 1 else if i = 3 then 3 else if i = 1 then 5
        else if 5 ∣ (i : ℕ) then i + 5 else i - 5 : ℕ+) : ℕ)) =
      if (i : ℕ) = 6 then 1 else if (i : ℕ) = 3 then 3 else if (i : ℕ) = 1 then 5
        else if 5 ∣ (i : ℕ) then (i : ℕ) + 5 else (i : ℕ) - 5 := fun {i} hi ↦ by
    have himod := mem_pnatSepIndexSet_iff_mod.mp hi
    have hipos : 0 < (i : ℕ) := i.2
    simp only [← PNat.coe_inj, PNat.val_ofNat]
    split_ifs with h6 h3 h1 hdvd
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [PNat.sub_coe]
      have hgt : (5 : ℕ+) < i := by rw [← PNat.coe_lt_coe]; change 5 < (i : ℕ); omega
      simp only [hgt, ↓reduceIte, PNat.val_ofNat]
  { toFun := fun i ↦
      ⟨if i.1 = 1 then 6 else if i.1 = 3 then 3 else if i.1 = 5 then 1
        else if 5 ∣ (i.1 : ℕ) then i.1 - 5 else i.1 + 5, by
        have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
        rw [mem_pnatSepIndexSet_iff_mod, fwdCoe i.2]; split_ifs <;> omega⟩
    invFun := fun i ↦
      ⟨if i.1 = 6 then 1 else if i.1 = 3 then 3 else if i.1 = 1 then 5
        else if 5 ∣ (i.1 : ℕ) then i.1 + 5 else i.1 - 5, by
        have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
        rw [mem_pnatSepIndexSet_iff_mod, invCoe i.2]; split_ifs <;> omega⟩
    left_inv := fun i ↦ by
      apply Subtype.ext; apply PNat.coe_inj.mp
      have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
      have hmem : (if i.1 = 1 then 6 else if i.1 = 3 then 3 else if i.1 = 5 then 1
          else if 5 ∣ (i.1 : ℕ) then i.1 - 5 else i.1 + 5) ∈ pnatSepIndexSet := by
        rw [mem_pnatSepIndexSet_iff_mod, fwdCoe i.2]; split_ifs <;> omega
      rw [invCoe hmem, fwdCoe i.2]
      by_cases h1 : (i.1 : ℕ) = 1
      · simp [h1]
      · by_cases h3 : (i.1 : ℕ) = 3
        · simp [h3]
        · by_cases h5 : (i.1 : ℕ) = 5
          · simp [h5]
          · by_cases hdvd : 5 ∣ (i.1 : ℕ) <;>
              (simp only [h1, h3, h5, hdvd, ↓reduceIte]; split_ifs <;> omega)
    right_inv := fun i ↦ by
      apply Subtype.ext; apply PNat.coe_inj.mp
      have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
      have hmem : (if i.1 = 6 then 1 else if i.1 = 3 then 3 else if i.1 = 1 then 5
          else if 5 ∣ (i.1 : ℕ) then i.1 + 5 else i.1 - 5) ∈ pnatSepIndexSet := by
        rw [mem_pnatSepIndexSet_iff_mod, invCoe i.2]; split_ifs <;> omega
      rw [fwdCoe hmem, invCoe i.2]
      by_cases h6 : (i.1 : ℕ) = 6
      · simp [h6]
      · by_cases h3 : (i.1 : ℕ) = 3
        · simp [h3]
        · by_cases h1 : (i.1 : ℕ) = 1
          · simp [h1]
          · by_cases hdvd : 5 ∣ (i.1 : ℕ) <;>
              (simp only [h6, h3, h1, hdvd, ↓reduceIte]; split_ifs <;> omega) }

lemma pnatSepBetaPerm_def (i : ↥pnatSepIndexSet) :
    ((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) =
      if i.1 = 1 then 6 else if i.1 = 3 then 3 else if i.1 = 5 then 1
      else if 5 ∣ (i.1 : ℕ) then i.1 - 5 else i.1 + 5 := by
  rfl

@[simp, grind =]
theorem coe_pnatSepBetaPerm_apply (i : ↥pnatSepIndexSet) :
    ((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) =
      if i.1 = 1 then 6 else if i.1 = 3 then 3 else if i.1 = 5 then 1
      else if 5 ∣ (i.1 : ℕ) then i.1 - 5 else i.1 + 5 := by
  rfl

private lemma coe_pnatSepBetaPerm_nat (i : ↥pnatSepIndexSet) :
    (((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) : ℕ) =
      if (i.1 : ℕ) = 1 then 6 else if (i.1 : ℕ) = 3 then 3 else if (i.1 : ℕ) = 5 then 1
        else if 5 ∣ (i.1 : ℕ) then (i.1 : ℕ) - 5 else (i.1 : ℕ) + 5 := by
  have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
  rw [coe_pnatSepBetaPerm_apply]; simp only [← PNat.coe_inj, PNat.val_ofNat]
  split_ifs with h1 h3 h5 hdvd
  · rfl
  · rfl
  · rfl
  · rw [PNat.sub_coe]
    have hgt : (5 : ℕ+) < i.1 := by rw [← PNat.coe_lt_coe]; change 5 < (i.1 : ℕ); omega
    simp only [hgt, ↓reduceIte, PNat.val_ofNat]
  · rfl

/-- In `bijectiveCharacterSubmonoid pnatSepPartition`, `pnatSepMapF` and `pnatSepMapG` are
$\mathcal{J}$-related yet not $\mathcal{D}$-related. -/
theorem greenJ_and_not_greenD_pnatSepMap :
    GreenJ pnatSepMapF pnatSepMapG ∧ ¬ GreenD pnatSepMapF pnatSepMapG := by
  refine ⟨?_, fun hD ↦ ?_⟩
  · rw [greenJ_bijectiveCharacterSubmonoid_iff]
    refine ⟨1, pnatSepBetaPerm, fun i ↦ ⟨?_, ?_⟩⟩
    · simp only [Equiv.Perm.one_apply, card_image_pnatSepMapF, card_image_pnatSepMapG]
      split_ifs <;> norm_cast
    · have himod := mem_pnatSepIndexSet_iff_mod.mp i.2; have hipos : 0 < (i.1 : ℕ) := i.1.2
      have hβ := coe_pnatSepBetaPerm_nat i
      rw [card_image_pnatSepMapG i, card_image_pnatSepMapF (pnatSepBetaPerm i)]
      by_cases h1 : (i.1 : ℕ) = 1
      · have hb : (((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) : ℕ) = 6 := by
          rw [hβ]; simp only [h1, ↓reduceIte]
        have h1' : i.1 = 1 := PNat.coe_inj.mp h1
        have hb1 : (pnatSepBetaPerm i).1 ≠ 1 := fun h ↦ by
          have hc : ((pnatSepBetaPerm i).1 : ℕ) = 1 := congrArg Subtype.val h; omega
        have hb3 : (pnatSepBetaPerm i).1 ≠ 3 := fun h ↦ by
          have hc : ((pnatSepBetaPerm i).1 : ℕ) = 3 := congrArg Subtype.val h; omega
        have hb5 : ¬ 5 ∣ ((pnatSepBetaPerm i).1 : ℕ) := by rw [hb]; omega
        simp only [h1', hb1, hb3, hb5, ↓reduceIte]; norm_cast
      · by_cases h3 : (i.1 : ℕ) = 3
        · have hb : (((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) : ℕ) = 3 := by
            rw [hβ, h3]; decide
          have h3' : i.1 = 3 := PNat.coe_inj.mp h3
          have hb3 : (pnatSepBetaPerm i).1 = 3 := PNat.coe_inj.mp hb
          have h3ne1 : (3 : ℕ+) ≠ 1 := by decide
          simp only [h3', hb3, h3ne1, ↓reduceIte]; norm_cast
        · by_cases hdvd : 5 ∣ (i.1 : ℕ)
          · have h1' : i.1 ≠ 1 := fun h ↦ h1 (congrArg Subtype.val h)
            have h3' : i.1 ≠ 3 := fun h ↦ h3 (congrArg Subtype.val h)
            simp only [h1', h3', hdvd, ↓reduceIte]; split_ifs <;> norm_cast
          · have h1' : i.1 ≠ 1 := fun h ↦ h1 (congrArg Subtype.val h)
            have h3' : i.1 ≠ 3 := fun h ↦ h3 (congrArg Subtype.val h)
            have h5 : (i.1 : ℕ) ≠ 5 := by omega
            have hb : (((pnatSepBetaPerm i : ↥pnatSepIndexSet) : ℕ+) : ℕ) = (i.1 : ℕ) + 5 := by
              rw [hβ]; simp only [h1, h3, h5, hdvd, ↓reduceIte]
            have hb1 : (pnatSepBetaPerm i).1 ≠ 1 := fun h ↦ by
              have hc : ((pnatSepBetaPerm i).1 : ℕ) = 1 := congrArg Subtype.val h; omega
            have hb3 : (pnatSepBetaPerm i).1 ≠ 3 := fun h ↦ by
              have hc : ((pnatSepBetaPerm i).1 : ℕ) = 3 := congrArg Subtype.val h; omega
            have hb5 : ¬ 5 ∣ ((pnatSepBetaPerm i).1 : ℕ) := by rw [hb]; omega
            simp only [h1', h3', hdvd, hb1, hb3, hb5, ↓reduceIte]; norm_cast
  · have hcount := blockImageCardCount_eq_of_greenD pnatSepPartition hD 2
    rw [blockImageCardCount_pnatSepMapF_two, blockImageCardCount_pnatSepMapG_two] at hcount
    exact absurd hcount (by norm_cast)

/-- Green's $\mathcal{D}$-setoid and $\mathcal{J}$-setoid do not coincide on
`bijectiveCharacterSubmonoid pnatSepPartition`. -/
theorem greenDSetoid_ne_greenJSetoid_pnatSepPartition :
    greenDSetoid (bijectiveCharacterSubmonoid pnatSepPartition) ≠
      greenJSetoid (bijectiveCharacterSubmonoid pnatSepPartition) := by
  intro h
  obtain ⟨hJ, hnotD⟩ := greenJ_and_not_greenD_pnatSepMap
  exact hnotD ((Setoid.ext_iff.mp h pnatSepMapF pnatSepMapG).mpr hJ)

end PNatSeparationExample

/-! ### 2. General $\mathcal{D} \ne \mathcal{J}$ criterion for infinite blocks of size $\ge 3$ -/

section InfiniteBlocksAtLeastThree

private lemma exists_three_mem_of_three_le_mk {α : Type u} {s : Set α}
    (hs : (3 : Cardinal.{u}) ≤ Cardinal.mk ↥s) :
    ∃ u v w : α, u ∈ s ∧ v ∈ s ∧ w ∈ s ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hfin3 : Cardinal.mk (ULift.{u} (Fin 3)) = (3 : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.lift_mk_fin]
    rfl
  rw [← hfin3, Cardinal.le_def] at hs
  obtain ⟨emb⟩ := hs
  let u := emb (ULift.up 0)
  let v := emb (ULift.up 1)
  let w := emb (ULift.up 2)
  have hne : ∀ {a b : Fin 3}, a ≠ b → (emb (ULift.up a)).1 ≠ (emb (ULift.up b)).1 :=
    fun hab heq ↦ hab (ULift.up.inj (emb.injective (Subtype.ext heq)))
  exact ⟨u.1, v.1, w.1, u.2, v.2, w.2, hne (by decide), hne (by decide), hne (by decide)⟩

private def natParityShiftPerm : Equiv.Perm ℕ where
  toFun m := if m % 2 = 0 then m + 2 else if m = 1 then 0 else m - 2
  invFun m := if m = 0 then 1 else if m % 2 = 0 then m - 2 else m + 2
  left_inv m := by
    dsimp only
    by_cases hm0 : m % 2 = 0
    · have h1 : m + 2 ≠ 0 := by omega
      have h2 : (m + 2) % 2 = 0 := by omega
      simp only [hm0, h1, h2, ↓reduceIte]
      omega
    · by_cases hm1 : m = 1
      · simp [hm1]
      · have h1 : m - 2 ≠ 0 := by omega
        have h2 : ¬ (m - 2) % 2 = 0 := by omega
        simp only [hm0, hm1, h1, h2, ↓reduceIte]
        omega
  right_inv m := by
    dsimp only
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases hmev : m % 2 = 0
      · have h1 : (m - 2) % 2 = 0 := by omega
        simp only [hm0, hmev, h1, ↓reduceIte]
        omega
      · have h1 : ¬ (m + 2) % 2 = 0 := by omega
        have h2 : m + 2 ≠ 1 := by omega
        simp only [hm0, hmev, h1, h2, ↓reduceIte]
        omega

private noncomputable def liftNatMap {I : Type v} (e : ℕ ↪ I) (σ : ℕ → ℕ) (i : I) : I := by
  classical
  exact if hi : i ∈ Set.range e then e (σ hi.choose) else i

private lemma liftNatMap_apply_embed {I : Type v} (e : ℕ ↪ I) (σ : ℕ → ℕ) (n : ℕ) :
    liftNatMap e σ (e n) = e (σ n) := by
  classical
  have hn : e n ∈ Set.range e := ⟨n, rfl⟩
  simp only [liftNatMap, hn, ↓reduceDIte]
  exact congrArg e (congrArg σ (e.injective hn.choose_spec))

private lemma liftNatMap_apply_notMem {I : Type v} (e : ℕ ↪ I) (σ : ℕ → ℕ) {i : I}
    (hi : i ∉ Set.range e) : liftNatMap e σ i = i := by
  classical
  simp only [liftNatMap, hi, ↓reduceDIte]

private noncomputable def extendNatPerm {I : Type v} (e : ℕ ↪ I) (τ : Equiv.Perm ℕ) :
    Equiv.Perm I where
  toFun := liftNatMap e τ
  invFun := liftNatMap e τ.symm
  left_inv i := by
    by_cases hi : i ∈ Set.range e
    · rcases hi with ⟨n, rfl⟩
      rw [liftNatMap_apply_embed, liftNatMap_apply_embed, τ.symm_apply_apply]
    · rw [liftNatMap_apply_notMem e τ hi, liftNatMap_apply_notMem e τ.symm hi]
  right_inv i := by
    by_cases hi : i ∈ Set.range e
    · rcases hi with ⟨n, rfl⟩
      rw [liftNatMap_apply_embed, liftNatMap_apply_embed, τ.apply_symm_apply]
    · rw [liftNatMap_apply_notMem e τ.symm hi, liftNatMap_apply_notMem e τ hi]

private lemma extendNatPerm_apply_embed {I : Type v} (e : ℕ ↪ I) (τ : Equiv.Perm ℕ) (n : ℕ) :
    extendNatPerm e τ (e n) = e (τ n) :=
  liftNatMap_apply_embed e τ n

private lemma card_image_pair_collapse {X : Type u} {s : Set X} {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (h : X → X)
    (hmem : ∀ x ∈ s, h x = a ∨ h x = b) (hfa : h a = a) (hfb : h b = b) :
    Cardinal.mk ↥(h '' s) = 2 := by
  have himg : h '' s = {a, b} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hmem x hx, fun hy ↦ ?_⟩
    rcases hy with hy | hy
    · exact ⟨a, ha, hfa.trans hy.symm⟩
    · exact ⟨b, hb, hfb.trans hy.symm⟩
  rw [himg]
  exact mk_pair_of_ne hab

private lemma card_image_triple_collapse {X : Type u} {s : Set X} {a b c : X}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : X → X) (hmem : ∀ x ∈ s, h x = a ∨ h x = b ∨ h x = c)
    (hfa : h a = a) (hfb : h b = b) (hfc : h c = c) :
    Cardinal.mk ↥(h '' s) = 3 := by
  have himg : h '' s = {a, b, c} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hmem x hx, fun hy ↦ ?_⟩
    rcases hy with hy | hy | hy
    · exact ⟨a, ha, hfa.trans hy.symm⟩
    · exact ⟨b, hb, hfb.trans hy.symm⟩
    · exact ⟨c, hc, hfc.trans hy.symm⟩
  rw [himg]
  exact mk_triple_of_ne hab hac hbc

private lemma card_image_const_block {X : Type u} {s : Set X} {z : X} (hz : z ∈ s) (h : X → X)
    (hh : ∀ x ∈ s, h x = z) : Cardinal.mk ↥(h '' s) = 1 := by
  have himg : h '' s = {z} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy.symm.trans (hh x hx), fun hy ↦ ⟨z, hz, (hh z hz).trans hy.symm⟩⟩
  rw [himg, Cardinal.mk_singleton]

/-- If an indexed partition `hP : IndexedPartition P` has infinitely many blocks of cardinality at
least $3$, then `bijectiveCharacterSubmonoid hP` contains transformations `f` and `g` that are
$\mathcal{J}$-related but not $\mathcal{D}$-related. -/
theorem exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hinf : {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Infinite) :
    ∃ f g : bijectiveCharacterSubmonoid hP, GreenJ f g ∧ ¬ GreenD f g := by
  classical
  let J : Set I := {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}
  let eJ : ℕ ↪ ↥J := hinf.natEmbedding
  let e : ℕ ↪ I := ⟨fun n ↦ (eJ n).1, fun _ _ h ↦ eJ.injective (Subtype.ext h)⟩
  let K : Set I := Set.range fun n : ℕ ↦ e (2 * n)
  let k : I := e 0
  have hkK : k ∈ K := ⟨0, rfl⟩
  have htriple : ∀ i : I,
      ∃ u v w : X,
        (i ∈ K → u ∈ P i ∧ v ∈ P i ∧ w ∈ P i ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
    intro i
    by_cases hi : i ∈ K
    · rcases hi with ⟨n, rfl⟩
      obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := exists_three_mem_of_three_le_mk (eJ (2 * n)).2
      exact ⟨u, v, w, fun _ ↦ ⟨hu, hv, hw, huv, huw, hvw⟩⟩
    · exact ⟨hP.some i, hP.some i, hP.some i, fun h ↦ absurd h hi⟩
  let u : I → X := fun i ↦ (htriple i).choose
  let v : I → X := fun i ↦ (htriple i).choose_spec.choose
  let w : I → X := fun i ↦ (htriple i).choose_spec.choose_spec.choose
  have hspec : ∀ {i : I}, i ∈ K →
      u i ∈ P i ∧ v i ∈ P i ∧ w i ∈ P i ∧ u i ≠ v i ∧ u i ≠ w i ∧ v i ≠ w i :=
    fun {i} hi ↦ (htriple i).choose_spec.choose_spec.choose_spec hi
  let f₀ : X → X := fun x ↦
    if hP.index x ∈ K then
      if hP.index x = k then
        if x = u k then u k else v k
      else
        if x = u (hP.index x) then u (hP.index x)
        else if x = v (hP.index x) then v (hP.index x)
        else w (hP.index x)
    else
      hP.some (hP.index x)
  let g₀ : X → X := fun x ↦
    if hP.index x ∈ K then
      if hP.index x = k then
        u k
      else
        if x = u (hP.index x) then u (hP.index x)
        else if x = v (hP.index x) then v (hP.index x)
        else w (hP.index x)
    else
      hP.some (hP.index x)
  have hf₀_on : ∀ {i : I} {x : X}, x ∈ P i →
      f₀ x =
        if i ∈ K then
          if i = k then if x = u k then u k else v k
          else if x = u i then u i else if x = v i then v i else w i
        else hP.some i := fun hx ↦ by
    dsimp only [f₀]; rw [hP.mem_iff_index_eq.mp hx]
  have hg₀_on : ∀ {i : I} {x : X}, x ∈ P i →
      g₀ x =
        if i ∈ K then
          if i = k then u k
          else if x = u i then u i else if x = v i then v i else w i
        else hP.some i := fun hx ↦ by
    dsimp only [g₀]; rw [hP.mem_iff_index_eq.mp hx]
  have hf₀_sub : ∀ i : I, f₀ '' P i ⊆ P ((1 : Equiv.Perm I) i) := by
    rintro i _ ⟨x, hx, rfl⟩
    simp only [Equiv.Perm.one_apply]; rw [hf₀_on hx]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; split_ifs
        · exact (hspec hi).1
        · exact (hspec hi).2.1
      · simp only [hik, ↓reduceIte]; split_ifs
        · exact (hspec hi).1
        · exact (hspec hi).2.1
        · exact (hspec hi).2.2.1
    · simp only [hi, ↓reduceIte]; exact hP.some_mem i
  have hg₀_sub : ∀ i : I, g₀ '' P i ⊆ P ((1 : Equiv.Perm I) i) := by
    rintro i _ ⟨x, hx, rfl⟩
    simp only [Equiv.Perm.one_apply]; rw [hg₀_on hx]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; exact (hspec hi).1
      · simp only [hik, ↓reduceIte]; split_ifs
        · exact (hspec hi).1
        · exact (hspec hi).2.1
        · exact (hspec hi).2.2.1
    · simp only [hi, ↓reduceIte]; exact hP.some_mem i
  let f : bijectiveCharacterSubmonoid hP := mkBijectiveCharacter hP f₀ 1 hf₀_sub
  let g : bijectiveCharacterSubmonoid hP := mkBijectiveCharacter hP g₀ 1 hg₀_sub
  have hf_img : ∀ i : I, f.1.unop '' P i = f₀ '' P i := fun i ↦ by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ ↦
        ⟨x, hx, (unop_coe_mkBijectiveCharacter_apply hP f₀ 1 hf₀_sub x).symm.trans hy⟩,
      fun ⟨x, hx, hy⟩ ↦
        ⟨x, hx, (unop_coe_mkBijectiveCharacter_apply hP f₀ 1 hf₀_sub x).trans hy⟩⟩
  have hg_img : ∀ i : I, g.1.unop '' P i = g₀ '' P i := fun i ↦ by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ ↦
        ⟨x, hx, (unop_coe_mkBijectiveCharacter_apply hP g₀ 1 hg₀_sub x).symm.trans hy⟩,
      fun ⟨x, hx, hy⟩ ↦
        ⟨x, hx, (unop_coe_mkBijectiveCharacter_apply hP g₀ 1 hg₀_sub x).trans hy⟩⟩
  have hf_card_k : Cardinal.mk ↥(f.1.unop '' P k) = 2 := by
    rw [hf_img]
    exact card_image_pair_collapse (hspec hkK).1 (hspec hkK).2.1 (hspec hkK).2.2.2.1 f₀
      (fun x hx ↦ by rw [hf₀_on hx]; simp only [hkK, ↓reduceIte]; split_ifs <;> simp)
      (by rw [hf₀_on (hspec hkK).1]; simp [hkK])
      (by rw [hf₀_on (hspec hkK).2.1]; simp [hkK, (hspec hkK).2.2.2.1.symm])
  have hg_card_k : Cardinal.mk ↥(g.1.unop '' P k) = 1 := by
    rw [hg_img]
    exact card_image_const_block (hspec hkK).1 g₀ fun x hx ↦ by
      rw [hg₀_on hx]; simp only [hkK, ↓reduceIte]
  have hfg_card_K_ne : ∀ {i : I}, i ∈ K → i ≠ k →
      Cardinal.mk ↥(f.1.unop '' P i) = 3 ∧
        Cardinal.mk ↥(g.1.unop '' P i) = 3 := fun {i} hi hik ↦
    ⟨by
      rw [hf_img]
      exact card_image_triple_collapse (hspec hi).1 (hspec hi).2.1 (hspec hi).2.2.1
        (hspec hi).2.2.2.1 (hspec hi).2.2.2.2.1 (hspec hi).2.2.2.2.2 f₀
        (fun x hx ↦ by rw [hf₀_on hx]; simp only [hi, hik, ↓reduceIte]; split_ifs <;> simp)
        (by rw [hf₀_on (hspec hi).1]; simp [hi, hik])
        (by rw [hf₀_on (hspec hi).2.1]; simp [hi, hik, (hspec hi).2.2.2.1.symm])
        (by rw [hf₀_on (hspec hi).2.2.1]
            simp [hi, hik, (hspec hi).2.2.2.2.1.symm, (hspec hi).2.2.2.2.2.symm]),
      by
      rw [hg_img]
      exact card_image_triple_collapse (hspec hi).1 (hspec hi).2.1 (hspec hi).2.2.1
        (hspec hi).2.2.2.1 (hspec hi).2.2.2.2.1 (hspec hi).2.2.2.2.2 g₀
        (fun x hx ↦ by rw [hg₀_on hx]; simp only [hi, hik, ↓reduceIte]; split_ifs <;> simp)
        (by rw [hg₀_on (hspec hi).1]; simp [hi, hik])
        (by rw [hg₀_on (hspec hi).2.1]; simp [hi, hik, (hspec hi).2.2.2.1.symm])
        (by rw [hg₀_on (hspec hi).2.2.1]
            simp [hi, hik, (hspec hi).2.2.2.2.1.symm, (hspec hi).2.2.2.2.2.symm])⟩
  have hfg_card_notK : ∀ {i : I}, i ∉ K →
      Cardinal.mk ↥(f.1.unop '' P i) = 1 ∧
        Cardinal.mk ↥(g.1.unop '' P i) = 1 := fun {i} hi ↦
    ⟨by
      rw [hf_img]
      exact card_image_const_block (hP.some_mem i) f₀ fun x hx ↦ by
        rw [hf₀_on hx]; simp only [hi, ↓reduceIte],
      by
      rw [hg_img]
      exact card_image_const_block (hP.some_mem i) g₀ fun x hx ↦ by
        rw [hg₀_on hx]; simp only [hi, ↓reduceIte]⟩
  refine ⟨f, g, ?_, ?_⟩
  · rw [greenJ_bijectiveCharacterSubmonoid_iff]
    let α : Equiv.Perm I := extendNatPerm e natParityShiftPerm
    refine ⟨α, 1, fun i ↦ ⟨?_, ?_⟩⟩
    · by_cases hi : i ∈ K
      · rcases hi with ⟨n, rfl⟩
        have hα : α (e (2 * n)) = e (2 * (n + 1)) := by
          change extendNatPerm e natParityShiftPerm (e (2 * n)) = e (2 * (n + 1))
          rw [extendNatPerm_apply_embed]
          congr 1
          change (if (2 * n) % 2 = 0 then 2 * n + 2 else _) = 2 * (n + 1)
          have heven : (2 * n) % 2 = 0 := by omega
          simp only [heven, ↓reduceIte]
          omega
        have hαK : α (e (2 * n)) ∈ K := ⟨n + 1, hα.symm⟩
        have hαne : α (e (2 * n)) ≠ k := by
          rw [hα]
          intro heq
          have hn : 2 * (n + 1) = 0 := e.injective heq
          omega
        rw [(hfg_card_K_ne hαK hαne).2]
        by_cases hn0 : n = 0
        · subst hn0
          change Cardinal.mk ↥(f.1.unop '' P k) ≤ 3
          rw [hf_card_k]
          norm_cast
        · have hne_k : e (2 * n) ≠ k := fun heq ↦ hn0 (by have := e.injective heq; omega)
          rw [(hfg_card_K_ne ⟨n, rfl⟩ hne_k).1]
      · rw [(hfg_card_notK hi).1]
        exact one_le_mk_image_block hP g (α i)
    · simp only [Equiv.Perm.one_apply]
      by_cases hi : i ∈ K
      · by_cases hik : i = k
        · subst hik
          rw [hg_card_k, hf_card_k]
          norm_cast
        · rw [(hfg_card_K_ne hi hik).1, (hfg_card_K_ne hi hik).2]
      · rw [(hfg_card_notK hi).1, (hfg_card_notK hi).2]
  · rw [greenD_bijectiveCharacterSubmonoid_iff]
    rintro ⟨α, hα⟩
    have hk_eq := hα k
    rw [hf_card_k] at hk_eq
    by_cases hjK : α k ∈ K
    · by_cases hjk : α k = k
      · rw [hjk, hg_card_k] at hk_eq
        exact absurd hk_eq (by norm_cast)
      · rw [(hfg_card_K_ne hjK hjk).2] at hk_eq
        exact absurd hk_eq (by norm_cast)
    · rw [(hfg_card_notK hjK).2] at hk_eq
      exact absurd hk_eq (by norm_cast)

/-- If an indexed partition `hP : IndexedPartition P` has infinitely many blocks of cardinality at
least $3$, then Green's $\mathcal{D}$-setoid and $\mathcal{J}$-setoid do not coincide on
`bijectiveCharacterSubmonoid hP`. -/
theorem greenDSetoid_ne_greenJSetoid_bijectiveCharacterSubmonoid_of_infinite
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hinf : {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Infinite) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) ≠
      greenJSetoid (bijectiveCharacterSubmonoid hP) := by
  intro h
  obtain ⟨f, g, hJ, hnotD⟩ :=
    exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite hP hinf
  exact hnotD ((Setoid.ext_iff.mp h f g).mpr hJ)

/-- If an indexed partition `hP : IndexedPartition P` has infinitely many blocks of cardinality at
least $3$, then Green's $\mathcal{D}$-relation and $\mathcal{J}$-relation do not coincide on
`bijectiveCharacterSubmonoid hP`. -/
theorem greenD_ne_greenJ_bijectiveCharacterSubmonoid_of_infinite
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hinf : {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Infinite) :
    (@GreenD (bijectiveCharacterSubmonoid hP) _) ≠
      (@GreenJ (bijectiveCharacterSubmonoid hP) _) := by
  intro h
  obtain ⟨f, g, hJ, hnotD⟩ :=
    exists_greenJ_and_not_greenD_bijectiveCharacterSubmonoid_of_infinite hP hinf
  exact hnotD (h ▸ hJ)

end InfiniteBlocksAtLeastThree

end Papers.arxiv_2212_14239
