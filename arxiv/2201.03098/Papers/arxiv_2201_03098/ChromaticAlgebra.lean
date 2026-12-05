module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ComplexAlgebra
public import PaperLib.Logic.NonClassical.RepresentabilityReduction
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Set.Card

/-!
# Chromatic Algebras and Section 3 (`arxiv-2201.03098`)

Formalizes Definition `defn:chromatic` (chromatic nonassociative relation algebras `E_{n+1}^S`,
generalized over an arbitrary color type `C : Type u`), Lemma `lem:combinatorial` (combinatorial
characterization of strong, qualitative, and feeble representations via complete-graph edge
colorings), and Lemma `lem:feeble-expansion`.

## Main declarations

- `Papers.arxiv_2201_03098.ChromaticAtom`,
  `Papers.arxiv_2201_03098.chromaticAtomStructure`,
  `Papers.arxiv_2201_03098.ChromaticAlg`: atoms, Peircean atom structure, and complex algebra
  of a chromatic algebra over color type `C` and allowed-triple set `S ⊆ {1, 2, 3}`.
- `Papers.arxiv_2201_03098.coloringRep`,
  `Papers.arxiv_2201_03098.IsSurjectiveColoring`,
  `Papers.arxiv_2201_03098.IsQualColoring`,
  `Papers.arxiv_2201_03098.IsFeebleColoring`,
  `Papers.arxiv_2201_03098.IsStrongColoring`: complete-graph coloring representations and
  Lemma `lem:combinatorial` equivalences.
- `Papers.arxiv_2201_03098.isFeeblyRepresentable_mono`: Lemma `lem:feeble-expansion`.
- `Papers.arxiv_2201_03098.isQualitativelyRepresentable_of_isStronglyRepresentable`,
  `Papers.arxiv_2201_03098.isFeeblyRepresentable_of_isQualitativelyRepresentable`,
  `Papers.arxiv_2201_03098.chromaticAlg_comp_assoc_of_isStronglyRepresentable`: shared
  representability hierarchy and associativity consequences.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v

open scoped RelationAlgebra SetRel

/-- Atoms `C⁺ = {1'} ⊔ C` of a chromatic algebra with proper color type `C`. -/
inductive ChromaticAtom (C : Type u) : Type u where
  | id : ChromaticAtom C
  | color (c : C) : ChromaticAtom C
  deriving DecidableEq

/-- Canonical equivalence between `ChromaticAtom C` and `Option C`. -/
@[expose] def chromaticAtomEquivOption (C : Type u) : ChromaticAtom C ≃ Option C where
  toFun
    | .id => none
    | .color c => some c
  invFun
    | none => .id
    | some c => .color c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeChromaticAtom (C : Type u) [Fintype C] : Fintype (ChromaticAtom C) :=
  Fintype.ofEquiv (Option C) (chromaticAtomEquivOption C).symm

instance instFiniteChromaticAtom (C : Type u) [Finite C] : Finite (ChromaticAtom C) :=
  Finite.of_equiv (Option C) (chromaticAtomEquivOption C).symm

@[simp] lemma card_chromaticAtom_fin (n : ℕ) :
    Fintype.card (ChromaticAtom (Fin n)) = n + 1 := by
  rw [Fintype.card_congr (chromaticAtomEquivOption (Fin n)), Fintype.card_option,
    Fintype.card_fin]

lemma natCard_chromaticAtom_fin (n : ℕ) :
    Nat.card (ChromaticAtom (Fin n)) = n + 1 := by
  rw [Nat.card_eq_fintype_card, card_chromaticAtom_fin]

section TripleCard

lemma ncard_triple_eq_one {C : Type*} (a b c : C) :
    ({a, b, c} : Set C).ncard = 1 ↔ a = b ∧ b = c := by
  have hfin : ({a, b, c} : Set C).Finite := by simp
  rw [← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, Nat.cast_one, Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have ha : a ∈ ({x} : Set C) := hx ▸ by simp
    have hb : b ∈ ({x} : Set C) := hx ▸ by simp
    have hc : c ∈ ({x} : Set C) := hx ▸ by simp
    simp only [Set.mem_singleton_iff] at ha hb hc
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, by simp⟩

lemma ncard_triple_eq_three {C : Type*} (a b c : C) :
    ({a, b, c} : Set C).ncard = 3 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hfin : ({a, b, c} : Set C).Finite := by simp
  rw [← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, Nat.cast_ofNat, Set.encard_eq_three]
  constructor
  · rintro ⟨x, y, z, hxy, hxz, hyz, hset⟩
    have hx : x ∈ ({a, b, c} : Set C) := hset.symm ▸ by simp
    have hy : y ∈ ({a, b, c} : Set C) := hset.symm ▸ by simp
    have hz : z ∈ ({a, b, c} : Set C) := hset.symm ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      exact ⟨fun h ↦ by simp_all, fun h ↦ by simp_all, fun h ↦ by simp_all⟩
  · rintro ⟨hab, hac, hbc⟩
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩

lemma ncard_triple_mem_123 {C : Type*} (a b c : C) :
    ({a, b, c} : Set C).ncard ∈ ({1, 2, 3} : Set ℕ) := by
  have h1 : 1 ≤ ({a, b, c} : Set C).ncard := by
    rw [Nat.one_le_iff_ne_zero]
    exact Set.ncard_ne_zero_of_mem (a := a) (by simp) (by simp)
  have h3 : ({a, b, c} : Set C).ncard ≤ 3 := by
    have := Set.ncard_insert_le a {b, c}
    have := Set.ncard_insert_le b {c}
    simp only [Set.ncard_singleton] at *
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

lemma ncard_triple_eq_two {C : Type*} (a b c : C) :
    ({a, b, c} : Set C).ncard = 2 ↔
      (a = b ∧ b ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ a ≠ b) := by
  have hmem := ncard_triple_mem_123 a b c
  have h1 := ncard_triple_eq_one a b c
  have h3 := ncard_triple_eq_three a b c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;> simp_all

lemma ncard_triple_le_two_iff {C : Type*} (a b c : C) :
    ({a, b, c} : Set C).ncard ∈ ({1, 2} : Set ℕ) ↔ a = b ∨ a = c ∨ b = c := by
  have hmem := ncard_triple_mem_123 a b c
  have h3 := ncard_triple_eq_three a b c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;> simp_all

private lemma ncard_triple_perm₁ {C : Type*} (a b c : C) :
    ({c, a, b} : Set C).ncard = ({a, b, c} : Set C).ncard := by
  congr 1; ext x; simp [or_comm, or_left_comm]

private lemma ncard_triple_perm₂ {C : Type*} (a b c : C) :
    ({b, a, c} : Set C).ncard = ({a, b, c} : Set C).ncard := by
  congr 1; ext x; simp [or_left_comm]

end TripleCard

/-- The atom structure of the chromatic algebra with proper color type `C` and allowed
triple-size set `S ⊆ {1, 2, 3}` (Definition `defn:chromatic`). -/
noncomputable def chromaticAtomStructure (C : Type u) (S : Set ℕ) :
    RelationAlgebra.AtomStructure (ChromaticAtom C) where
  conv := id
  idAtoms := {.id}
  triples :=
    {t | (t.1 = .id ∧ t.2.1 = t.2.2) ∨ (t.2.1 = .id ∧ t.1 = t.2.2) ∨
      (t.2.2 = .id ∧ t.1 = t.2.1) ∨
      (∃ a b c : C, t = (.color a, .color b, .color c) ∧ ({a, b, c} : Set C).ncard ∈ S)}

@[simp] lemma chromaticAtomStructure_conv (C : Type u) (S : Set ℕ) (x : ChromaticAtom C) :
    (chromaticAtomStructure C S).conv x = x := by
  unfold chromaticAtomStructure; rfl

@[simp] lemma mem_chromaticAtomStructure_idAtoms {C : Type u} {S : Set ℕ}
    {x : ChromaticAtom C} :
    x ∈ (chromaticAtomStructure C S).idAtoms ↔ x = .id := by
  unfold chromaticAtomStructure; rfl

lemma mem_chromaticAtomStructure_triples_iff {C : Type u} {S : Set ℕ}
    (t : ChromaticAtom C × ChromaticAtom C × ChromaticAtom C) :
    t ∈ (chromaticAtomStructure C S).triples ↔
      (t.1 = .id ∧ t.2.1 = t.2.2) ∨ (t.2.1 = .id ∧ t.1 = t.2.2) ∨
      (t.2.2 = .id ∧ t.1 = t.2.1) ∨
      (∃ a b c : C, t = (.color a, .color b, .color c) ∧
        ({a, b, c} : Set C).ncard ∈ S) := by
  unfold chromaticAtomStructure; rfl

@[simp] lemma mem_chromaticAtomStructure_triples_color {C : Type u} {S : Set ℕ} (a b c : C) :
    (.color a, .color b, .color c) ∈ (chromaticAtomStructure C S).triples ↔
      ({a, b, c} : Set C).ncard ∈ S := by
  rw [mem_chromaticAtomStructure_triples_iff]
  simp

lemma chromaticAtomStructure_isPeircean (C : Type u) (S : Set ℕ) :
    (chromaticAtomStructure C S).IsPeircean where
  conv_conv _ := by simp
  id_iff b c := by
    simp only [mem_chromaticAtomStructure_idAtoms, mem_chromaticAtomStructure_triples_iff]
    constructor
    · rintro rfl; exact ⟨.id, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨e, rfl, h⟩
      rcases h with ⟨_, hbc⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨a, _, _, heq, _⟩
      · exact hbc
      · exact h2.trans h3
      · exact (h2.trans h3).symm
      · cases heq
  peirce_rot₁ {x y z} h := by
    rw [mem_chromaticAtomStructure_triples_iff] at h ⊢
    simp only [chromaticAtomStructure_conv]
    dsimp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, c, heq, hS⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
    · exact Or.inl ⟨h1, h2⟩
    · rcases heq with ⟨rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨c, a, b, rfl, (ncard_triple_perm₁ a b c).symm ▸ hS⟩))
  peirce_rot₂ {x y z} h := by
    rw [mem_chromaticAtomStructure_triples_iff] at h ⊢
    simp only [chromaticAtomStructure_conv]
    dsimp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, c, heq, hS⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
    · rcases heq with ⟨rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨b, a, c, rfl, (ncard_triple_perm₂ a b c).symm ▸ hS⟩))

/-- The chromatic nonassociative relation algebra `E_{n+1}^S` (generalized to any proper color
type `C : Type u`). -/
abbrev ChromaticAlg (C : Type u) (S : Set ℕ) : Type u :=
  RelationAlgebra.ComplexAlgebra (chromaticAtomStructure C S)

/-- Canonical `NonAssocRelAlg` instance on `ChromaticAlg C S`. -/
@[instance_reducible]
noncomputable def instNonAssocRelAlgChromaticAlg (C : Type u) (S : Set ℕ) :
    RelationAlgebra.NonAssocRelAlg (ChromaticAlg C S) :=
  RelationAlgebra.ComplexAlgebra.nonAssocRelAlg (chromaticAtomStructure_isPeircean C S)

noncomputable instance (C : Type u) (S : Set ℕ) :
    RelationAlgebra.NonAssocRelAlg (ChromaticAlg C S) :=
  instNonAssocRelAlgChromaticAlg C S

namespace ChromaticAlg

variable {C : Type u} {S : Set ℕ}

lemma relComp_eq (X Y : ChromaticAlg C S) :
    X ;ᵣ Y = RelationAlgebra.ComplexAlgebra.relComp X Y := by
  change @RelationAlgebra.NonAssocRelAlg.relComp (ChromaticAlg C S) _
    (instNonAssocRelAlgChromaticAlg C S) X Y = _
  unfold instNonAssocRelAlgChromaticAlg
  exact RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp _ X Y

lemma conv_eq (X : ChromaticAlg C S) :
    X⌣ = RelationAlgebra.ComplexAlgebra.conv X := by
  change @RelationAlgebra.NonAssocRelAlg.conv (ChromaticAlg C S) _
    (instNonAssocRelAlgChromaticAlg C S) X = _
  unfold instNonAssocRelAlgChromaticAlg
  exact RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv _ X

lemma relId_eq :
    (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) =
      RelationAlgebra.ComplexAlgebra.relId (chromaticAtomStructure C S) := by
  change @RelationAlgebra.NonAssocRelAlg.relId (ChromaticAlg C S) _
    (instNonAssocRelAlgChromaticAlg C S) = _
  unfold instNonAssocRelAlgChromaticAlg
  exact RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId _

/-- The identity atom `1'` of `ChromaticAlg C S`. -/
noncomputable def idAtom (C : Type u) (S : Set ℕ) : ChromaticAlg C S :=
  RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) .id

/-- The diversity atom corresponding to proper color `c : C`. -/
noncomputable def colorAtom (c : C) : ChromaticAlg C S :=
  RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) (.color c)

lemma idAtom_eq_singleton :
    idAtom C S = RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) .id := by
  unfold idAtom; rfl

lemma colorAtom_eq_singleton (c : C) :
    colorAtom (S := S) c =
      RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) (.color c) := by
  unfold colorAtom; rfl

@[simp] lemma mem_idAtom {t : ChromaticAtom C} :
    t ∈ idAtom C S ↔ t = .id := by
  unfold idAtom; exact RelationAlgebra.ComplexAlgebra.mem_singleton

@[simp] lemma mem_colorAtom {a : C} {t : ChromaticAtom C} :
    t ∈ colorAtom (S := S) a ↔ t = .color a := by
  unfold colorAtom; exact RelationAlgebra.ComplexAlgebra.mem_singleton

@[simp] lemma isAtom_idAtom : IsAtom (idAtom C S) := by
  unfold idAtom
  exact RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨.id, rfl⟩

@[simp] lemma isAtom_colorAtom (c : C) : IsAtom (colorAtom (S := S) c) := by
  unfold colorAtom
  exact RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨.color c, rfl⟩

lemma colorAtom_injective : Function.Injective (colorAtom (C := C) (S := S)) := by
  intro a b h
  have ha : ChromaticAtom.color a ∈ colorAtom (S := S) a := mem_colorAtom.mpr rfl
  rw [h] at ha
  exact ChromaticAtom.color.inj (mem_colorAtom.mp ha)

lemma relId_eq_idAtom :
    (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) = idAtom C S := by
  rw [relId_eq]
  ext x
  simp [idAtom]

@[simp] lemma conv_idAtom : (idAtom C S)⌣ = idAtom C S := by
  rw [conv_eq]
  unfold idAtom
  simp

@[simp] lemma conv_colorAtom (c : C) : (colorAtom (S := S) c)⌣ = colorAtom c := by
  rw [conv_eq]
  unfold colorAtom
  simp

lemma atom_comp_inf_atom_ne_bot_iff (x y z : ChromaticAtom C) :
    (RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) x ;ᵣ
      RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) y) ⊓
      RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) z ≠ ⊥ ↔
      (x, y, z) ∈ (chromaticAtomStructure C S).triples := by
  rw [relComp_eq]
  constructor
  · intro hne
    by_contra hnot
    apply hne
    ext t
    simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_inf, RelationAlgebra.ComplexAlgebra.mem_bot,
      iff_false, not_and]
    intro hcomp ht
    have htz : t = z := RelationAlgebra.ComplexAlgebra.mem_singleton.mp ht
    rw [htz] at hcomp
    simp only [RelationAlgebra.ComplexAlgebra.mem_relComp,
      RelationAlgebra.ComplexAlgebra.mem_singleton] at hcomp
    rcases hcomp with ⟨x', rfl, y', rfl, htri⟩
    exact hnot htri
  · intro htri hbot
    have hz : z ∈ (⊥ : ChromaticAlg C S) := hbot ▸ RelationAlgebra.ComplexAlgebra.mem_inf.mpr
      ⟨RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
        ⟨x, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl,
         y, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, htri⟩,
       RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl⟩
    exact RelationAlgebra.ComplexAlgebra.mem_bot.mp hz

lemma colorAtom_comp_inf_colorAtom_ne_bot_iff (a b c : C) :
    (colorAtom (S := S) a ;ᵣ colorAtom b) ⊓ colorAtom c ≠ ⊥ ↔
      ({a, b, c} : Set C).ncard ∈ S := by
  exact (atom_comp_inf_atom_ne_bot_iff (.color a) (.color b) (.color c)).trans
    (mem_chromaticAtomStructure_triples_color a b c)

lemma idAtom_le_colorAtom_comp_self (a : C) :
    idAtom C S ≤ colorAtom a ;ᵣ colorAtom a := by
  rw [relComp_eq]
  intro t ht
  have htid : t = .id := RelationAlgebra.ComplexAlgebra.mem_singleton.mp ht
  subst htid
  refine RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
    ⟨.color a, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl,
     .color a, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, ?_⟩
  rw [mem_chromaticAtomStructure_triples_iff]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

end ChromaticAlg

section StrongSquareEquiv

/-- Every strong representation of `ChromaticAlg C S` on an equivalence relation `E` restricts to
a strong square representation on any `E`-equivalence class (Lemma `lem:combinatorial(1)`). -/
theorem chromaticAlg_isStronglyRepresentable_iff_square (C : Type u) (S : Set ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) ↔
      RelationAlgebra.IsStronglySquareRepresentable (ChromaticAlg C S) := by
  rw [RelationAlgebra.isStronglyRepresentable_iff,
    RelationAlgebra.isStronglySquareRepresentable_iff]
  constructor
  · rintro ⟨U, φ, E, hφ⟩
    have hU : Nonempty U := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      have hne : (ChromaticAlg.idAtom C S : ChromaticAlg C S) ≠ ⊥ :=
        ChromaticAlg.isAtom_idAtom.ne_bot
      apply hne
      apply hφ.injective
      ext ⟨u, _⟩
      exact IsEmpty.elim hE u
    obtain ⟨u₀⟩ := hU
    let U₀ := {v : U // (u₀, v) ∈ E}
    let ψ : ChromaticAlg C S → SetRel U₀ U₀ :=
      fun A ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ A
    have hU0_mem : ∀ {x y : U}, x ∈ {v : U | (u₀, v) ∈ E} → (x, y) ∈ E → (u₀, y) ∈ E :=
      fun hx hxy ↦ hφ.equiv.trans hx hxy
    have hψ_sq : RelationAlgebra.IsStrongSquareRep ψ := by
      rw [RelationAlgebra.isStrongSquareRep_iff]
      refine ⟨
        { injective := fun A B hAB ↦ ?_
          map_bot := by simp [ψ, hφ.map_bot]
          map_top := by
            ext ⟨x, y⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, hφ.map_top, Set.mem_univ, iff_true]
            exact hφ.equiv.trans (hφ.equiv.symm x.2) y.2
          map_relId := by
            ext ⟨x, y⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, hφ.map_relId, SetRel.mem_id]
            exact Subtype.ext_iff.symm
          map_sup := fun A B ↦ by ext ⟨x, y⟩; simp [ψ, hφ.map_sup]
          map_inf := fun A B ↦ by ext ⟨x, y⟩; simp [ψ, hφ.map_inf]
          map_compl := fun A ↦ by
            ext ⟨x, y⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, hφ.map_compl, Set.mem_sdiff,
              Set.mem_compl_iff]
            have hxyE : (x.1, y.1) ∈ E := hφ.equiv.trans (hφ.equiv.symm x.2) y.2
            simp [hxyE]
          map_conv := fun A ↦ by
            ext ⟨x, y⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, SetRel.mem_inv]
            exact Set.ext_iff.mp (hφ.map_conv A) (x.1, y.1) }, fun A B ↦ by
            ext ⟨x, y⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, hφ.map_comp, SetRel.mem_comp]
            constructor
            · rintro ⟨w, hxw, hwy⟩
              have hwE : (u₀, w) ∈ E := by
                have hxwE : (x.1, w) ∈ E := by
                  have hsub : φ A ⊆ φ ⊤ := hφ.le_iff.mpr (le_top : A ≤ ⊤)
                  rw [hφ.map_top] at hsub
                  exact hsub hxw
                exact hU0_mem x.2 hxwE
              exact ⟨⟨w, hwE⟩, hxw, hwy⟩
            · rintro ⟨w, hxw, hwy⟩
              exact ⟨w.1, hxw, hwy⟩⟩
      · by_contra hne
        have hdiff : (A ⊓ Bᶜ) ⊔ (B ⊓ Aᶜ) ≠ ⊥ := by
          intro h0
          have h1 : A ⊓ Bᶜ = ⊥ := le_bot_iff.mp (le_sup_left.trans_eq h0)
          have h2 : B ⊓ Aᶜ = ⊥ := le_bot_iff.mp (le_sup_right.trans_eq h0)
          exact hne (le_antisymm (disjoint_compl_right_iff.mp (disjoint_iff.mpr h1))
            (disjoint_compl_right_iff.mp (disjoint_iff.mpr h2)))
        obtain ⟨a, ha, hale⟩ :=
          (IsAtomic.eq_bot_or_exists_atom_le ((A ⊓ Bᶜ) ⊔ (B ⊓ Aᶜ))).resolve_left hdiff
        obtain ⟨x, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha
        have hx_in : x ∈ (A ⊓ Bᶜ) ⊔ (B ⊓ Aᶜ) :=
          hale (RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl)
        have hx_u0 : (u₀, u₀) ∈ φ (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) := by
          rw [hφ.map_relId]; rfl
        have hpair : ∃ v : U, (u₀, v) ∈ φ
            (RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) x) ∧
            (u₀, v) ∈ E := by
          cases x with
          | id =>
            refine ⟨u₀, ?_, hφ.equiv.refl u₀⟩
            rwa [← ChromaticAlg.idAtom_eq_singleton, ← ChromaticAlg.relId_eq_idAtom]
          | color c =>
            have hle : ChromaticAlg.idAtom C S ≤
                ChromaticAlg.colorAtom (S := S) c ;ᵣ ChromaticAlg.colorAtom c :=
              ChromaticAlg.idAtom_le_colorAtom_comp_self c
            have hsub := hφ.le_iff.mpr hle
            rw [← ChromaticAlg.relId_eq_idAtom, hφ.map_comp] at hsub
            obtain ⟨v, huv, _⟩ := hsub hx_u0
            have hvE : (u₀, v) ∈ E := by
              have htop := hφ.le_iff.mpr (le_top : ChromaticAlg.colorAtom (S := S) c ≤ ⊤)
              rw [hφ.map_top] at htop
              exact htop huv
            rw [ChromaticAlg.colorAtom_eq_singleton] at huv
            exact ⟨v, huv, hvE⟩
        obtain ⟨v, huv, hvE⟩ := hpair
        have hsing_le : ∀ Z : ChromaticAlg C S,
            RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) x ≤ Z ↔
              x ∈ Z := fun Z ↦
          ⟨fun h ↦ h (RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl),
           fun h t ht ↦ (RelationAlgebra.ComplexAlgebra.mem_singleton.mp ht) ▸ h⟩
        rcases hx_in with ⟨hxA, hxBc⟩ | ⟨hxB, hxAc⟩
        · have huvA : (u₀, v) ∈ φ A := hφ.le_iff.mpr ((hsing_le A).mpr hxA) huv
          have huvBc : (u₀, v) ∈ φ Bᶜ := hφ.le_iff.mpr ((hsing_le Bᶜ).mpr hxBc) huv
          rw [hφ.map_compl, Set.mem_sdiff] at huvBc
          have hvA : (⟨u₀, hφ.equiv.refl u₀⟩, ⟨v, hvE⟩) ∈ ψ A := huvA
          rw [hAB] at hvA
          exact huvBc.2 hvA
        · have huvB : (u₀, v) ∈ φ B := hφ.le_iff.mpr ((hsing_le B).mpr hxB) huv
          have huvAc : (u₀, v) ∈ φ Aᶜ := hφ.le_iff.mpr ((hsing_le Aᶜ).mpr hxAc) huv
          rw [hφ.map_compl, Set.mem_sdiff] at huvAc
          have hvB : (⟨u₀, hφ.equiv.refl u₀⟩, ⟨v, hvE⟩) ∈ ψ B := huvB
          rw [← hAB] at hvB
          exact huvAc.2 hvB
    exact ⟨U₀, ψ, hψ_sq⟩
  · rintro ⟨U, φ, hφ⟩
    exact ⟨U, φ, Set.univ, hφ.toIsStrongRepOn⟩

end StrongSquareEquiv

section Combinatorial

/-- Representation of `ChromaticAlg C S` induced by a complete-graph edge coloring
`λ : SimpleGraph.TopEdgeLabeling V C` (sending `1'` to `Id_V` and each color `c` to `λ⁻¹(c)`).
-/
def coloringRep {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) (X : ChromaticAlg C S) : SetRel V V :=
  {p | (p.1 = p.2 ∧ ChromaticAtom.id ∈ X) ∨
    (∃ h : p.1 ≠ p.2, ChromaticAtom.color (c.get p.1 p.2 h) ∈ X)}

lemma mem_coloringRep {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) (X : ChromaticAlg C S) {x y : V} :
    (x, y) ∈ coloringRep c X ↔
      (x = y ∧ ChromaticAtom.id ∈ X) ∨
        (∃ h : x ≠ y, ChromaticAtom.color (c.get x y h) ∈ X) := by
  unfold coloringRep; rfl

@[simp] lemma mem_coloringRep_idAtom {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) {x y : V} :
    (x, y) ∈ coloringRep (S := S) c (ChromaticAlg.idAtom C S) ↔ x = y := by
  simp [mem_coloringRep]

@[simp] lemma mem_coloringRep_colorAtom {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) {a : C} {x y : V} :
    (x, y) ∈ coloringRep (S := S) c (ChromaticAlg.colorAtom a) ↔
      ∃ h : x ≠ y, c.get x y h = a := by
  simp [mem_coloringRep]

/-- A complete-graph edge coloring `λ` is surjective if `V` is nonempty and every color `a : C`
occurs on at least one edge. -/
def IsSurjectiveColoring {V : Type v} {C : Type u} (c : SimpleGraph.TopEdgeLabeling V C) : Prop :=
  Nonempty V ∧ ∀ a : C, ∃ (x y : V) (h : x ≠ y), c.get x y h = a

/-- Combinatorial condition (2)(a) for a complete-graph edge coloring: forbidden triangle types
(`|{a, b, d}| ∉ S`) never occur and allowed triangle types (`|{a, b, d}| ∈ S`) are witnessed. -/
def IsQualColoring {V : Type v} {C : Type u} (S : Set ℕ)
    (c : SimpleGraph.TopEdgeLabeling V C) : Prop :=
  IsSurjectiveColoring c ∧
    ∀ a b d : C,
      ({a, b, d} : Set C).ncard ∈ S ↔
        ∃ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
          c.get x z hxz = a ∧ c.get z y hzy = b ∧ c.get x y hxy = d

/-- Combinatorial condition (3)(a') for a complete-graph edge coloring: no forbidden triangle
occurs. -/
def IsFeebleColoring {V : Type v} {C : Type u} (S : Set ℕ)
    (c : SimpleGraph.TopEdgeLabeling V C) : Prop :=
  IsSurjectiveColoring c ∧
    ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S

/-- Combinatorial condition (1)(a)–(1)(b) for strong square representability: forbidden-triangle
avoidance plus forward extension witnesses on every edge of color `d` when `|{a, b, d}| ∈ S`. -/
def IsStrongColoring {V : Type v} {C : Type u} (S : Set ℕ)
    (c : SimpleGraph.TopEdgeLabeling V C) : Prop :=
  IsSurjectiveColoring c ∧
    (∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S) ∧
    (∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = d →
        ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = a ∧ c.get z y hzy = b)

/-- Equivalence unfolding `IsSurjectiveColoring`. -/
lemma isSurjectiveColoring_iff {V : Type v} {C : Type u}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    IsSurjectiveColoring c ↔
      Nonempty V ∧ ∀ a : C, ∃ (x y : V) (h : x ≠ y), c.get x y h = a := by
  unfold IsSurjectiveColoring; rfl

/-- Equivalence unfolding `IsQualColoring`. -/
lemma isQualColoring_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    IsQualColoring S c ↔
      IsSurjectiveColoring c ∧
        ∀ a b d : C,
          ({a, b, d} : Set C).ncard ∈ S ↔
            ∃ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
              c.get x z hxz = a ∧ c.get z y hzy = b ∧ c.get x y hxy = d := by
  unfold IsQualColoring; rfl

/-- Equivalence unfolding `IsFeebleColoring`. -/
lemma isFeebleColoring_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    IsFeebleColoring S c ↔
      IsSurjectiveColoring c ∧
        ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
          ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S := by
  unfold IsFeebleColoring; rfl

/-- Equivalence unfolding `IsStrongColoring`. -/
lemma isStrongColoring_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    IsStrongColoring S c ↔
      IsSurjectiveColoring c ∧
        (∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
          ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S) ∧
        (∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
          ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = d →
            ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = a ∧ c.get z y hzy = b) := by
  unfold IsStrongColoring; rfl

lemma coloringRep_isHerdMap_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    RelationAlgebra.IsHerdMap (coloringRep (S := S) c) ↔ IsSurjectiveColoring c := by
  constructor
  · intro hφ
    refine ⟨?_, fun a ↦ ?_⟩
    · by_contra hE
      rw [not_nonempty_iff] at hE
      have hne : (ChromaticAlg.idAtom C S : ChromaticAlg C S) ≠ ⊥ :=
        ChromaticAlg.isAtom_idAtom.ne_bot
      apply hne
      apply hφ.injective
      ext ⟨x, _⟩
      exact IsEmpty.elim hE x
    · by_contra hno
      push Not at hno
      have hbot : coloringRep (S := S) c (ChromaticAlg.colorAtom a) =
          coloringRep (S := S) c ⊥ := by
        ext ⟨x, y⟩
        simp only [mem_coloringRep_colorAtom, hφ.map_bot, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, hc⟩
        exact hno x y h hc
      exact (ChromaticAlg.isAtom_colorAtom (S := S) a).ne_bot (hφ.injective hbot)
  · rintro ⟨⟨v₀⟩, hsurj⟩
    refine
      { injective := fun A B hAB ↦ ?_
        map_bot := by ext ⟨x, y⟩; simp [mem_coloringRep]
        map_top := by ext ⟨x, y⟩; simp [mem_coloringRep, em (x = y)]
        map_relId := by
          ext ⟨x, y⟩
          simp [mem_coloringRep, SetRel.mem_id]
        map_sup := fun A B ↦ by
          ext ⟨x, y⟩
          simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_sup, Set.mem_union]
          by_cases hxy : x = y <;> simp [hxy]
        map_inf := fun A B ↦ by
          ext ⟨x, y⟩
          simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_inf, Set.mem_inter_iff]
          by_cases hxy : x = y <;> simp [hxy]
        map_compl := fun A ↦ by
          ext ⟨x, y⟩
          simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_compl, Set.mem_compl_iff]
          by_cases hxy : x = y <;> simp [hxy]
        map_conv := fun A ↦ by
          ext ⟨x, y⟩
          simp only [SetRel.mem_inv, mem_coloringRep, ChromaticAlg.conv_eq,
            RelationAlgebra.ComplexAlgebra.mem_conv, chromaticAtomStructure_conv, exists_eq_right]
          constructor
          · rintro (⟨rfl, hx⟩ | ⟨h, hx⟩)
            · exact Or.inl ⟨rfl, hx⟩
            · refine Or.inr ⟨h.symm, ?_⟩
              rw [SimpleGraph.EdgeLabeling.get_comm]
              exact hx
          · rintro (⟨rfl, hx⟩ | ⟨h, hx⟩)
            · exact Or.inl ⟨rfl, hx⟩
            · refine Or.inr ⟨h.symm, ?_⟩
              rw [SimpleGraph.EdgeLabeling.get_comm]
              exact hx }
    · ext t
      cases t with
      | id =>
        have hmem := congrArg (fun R : SetRel V V ↦ (v₀, v₀) ∈ R) hAB
        simpa [mem_coloringRep] using hmem
      | color a =>
        obtain ⟨x, y, hxy, hget⟩ := hsurj a
        have hmem := congrArg (fun R : SetRel V V ↦ (x, y) ∈ R) hAB
        simpa [mem_coloringRep, hxy, hget] using hmem

lemma coloringRep_isAtomCovering {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    RelationAlgebra.IsAtomCovering (coloringRep (S := S) c) := by
  rw [RelationAlgebra.isAtomCovering_iff]
  rintro ⟨x, y⟩
  by_cases hxy : x = y
  · exact ⟨⟨ChromaticAlg.idAtom C S, ChromaticAlg.isAtom_idAtom⟩, by simp [hxy]⟩
  · exact ⟨⟨ChromaticAlg.colorAtom (c.get x y hxy), ChromaticAlg.isAtom_colorAtom _⟩,
      by simp [hxy]⟩

private lemma coloringRep_singleton_eq {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) {s t : ChromaticAtom C} {x y : V}
    (hs : (x, y) ∈ coloringRep (S := S) c
      (RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) s))
    (ht : (x, y) ∈ coloringRep (S := S) c
      (RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) t)) :
    s = t := by
  simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hs ht
  by_cases hxy : x = y
  · rcases hs with ⟨_, rfl⟩ | ⟨h, _⟩
    · rcases ht with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact False.elim (h hxy)
    · exact False.elim (h hxy)
  · rcases hs with ⟨h, _⟩ | ⟨_, rfl⟩
    · exact False.elim (hxy h)
    · rcases ht with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hxy h)
      · rfl

private lemma satisfiesFeebleAtomCond_of_isFeebleColoring {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C)
    (hc : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S) :
    RelationAlgebra.SatisfiesFeebleAtomCond (coloringRep (S := S) c) := by
  rw [RelationAlgebra.satisfiesFeebleAtomCond_iff]
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩ ⟨x, y, z, hxz, hzy, hxy⟩
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
  obtain ⟨d, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hD
  rw [ChromaticAlg.atom_comp_inf_atom_ne_bot_iff, mem_chromaticAtomStructure_triples_iff]
  cases a with
  | id =>
    have hxz' : x = z := by
      simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxz
      rcases hxz with ⟨h, _⟩ | ⟨_, hcon⟩
      · exact h
      · cases hcon
    subst hxz'
    have hbd : b = d := coloringRep_singleton_eq c hzy hxy
    exact Or.inl ⟨rfl, hbd⟩
  | color a =>
    cases b with
    | id =>
      have hzy' : z = y := by
        simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hzy
        rcases hzy with ⟨h, _⟩ | ⟨_, hcon⟩
        · exact h
        · cases hcon
      subst hzy'
      have had : ChromaticAtom.color a = d := coloringRep_singleton_eq c hxz hxy
      exact Or.inr (Or.inl ⟨rfl, had⟩)
    | color b =>
      cases d with
      | id =>
        have hxy' : x = y := by
          simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxy
          rcases hxy with ⟨h, _⟩ | ⟨_, hcon⟩
          · exact h
          · cases hcon
        subst hxy'
        simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxz hzy
        rcases hxz with ⟨_, hcon⟩ | ⟨hxz', ha⟩
        · cases hcon
        rcases hzy with ⟨_, hcon⟩ | ⟨hzx', hb⟩
        · cases hcon
        refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
        have hca : c.get x z hxz' = a := ChromaticAtom.color.inj ha
        have hcb : c.get z x hzx' = b := ChromaticAtom.color.inj hb
        rw [← hca, ← hcb, SimpleGraph.EdgeLabeling.get_comm z x]
      | color d =>
        simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxz hzy hxy
        rcases hxz with ⟨_, hcon⟩ | ⟨hxz', ha⟩
        · cases hcon
        rcases hzy with ⟨_, hcon⟩ | ⟨hzy', hb⟩
        · cases hcon
        rcases hxy with ⟨_, hcon⟩ | ⟨hxy', hd⟩
        · cases hcon
        have hca : c.get x z hxz' = a := ChromaticAtom.color.inj ha
        have hcb : c.get z y hzy' = b := ChromaticAtom.color.inj hb
        have hcd : c.get x y hxy' = d := ChromaticAtom.color.inj hd
        refine Or.inr (Or.inr (Or.inr ⟨a, b, d, rfl, ?_⟩))
        rw [← hca, ← hcb, ← hcd]
        exact hc x y z hxz' hzy' hxy'

lemma coloringRep_isFeebleRep_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    RelationAlgebra.IsFeebleRep (coloringRep (S := S) c) ↔ IsFeebleColoring S c := by
  constructor
  · intro hf
    have hφ := hf.isHerdMap
    rw [RelationAlgebra.feebleRep_iff_atoms hφ (coloringRep_isAtomCovering c),
      RelationAlgebra.satisfiesFeebleAtomCond_iff] at hf
    refine ⟨(coloringRep_isHerdMap_iff c).mp hφ, fun x y z hxz hzy hxy ↦ ?_⟩
    exact (ChromaticAlg.colorAtom_comp_inf_colorAtom_ne_bot_iff _ _ _).mp
      (hf ⟨_, ChromaticAlg.isAtom_colorAtom _⟩ ⟨_, ChromaticAlg.isAtom_colorAtom _⟩
        ⟨_, ChromaticAlg.isAtom_colorAtom _⟩
        ⟨x, y, z, by simp [hxz], by simp [hzy], by simp [hxy]⟩)
  · rintro ⟨hsurj, hcond⟩
    have hφ := (coloringRep_isHerdMap_iff (S := S) c).mpr hsurj
    exact (RelationAlgebra.feebleRep_iff_atoms hφ (coloringRep_isAtomCovering c)).mpr
      (satisfiesFeebleAtomCond_of_isFeebleColoring c hcond)

private lemma satisfiesQualAtomCond_of_isQualColoring {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) (hsurj : IsSurjectiveColoring c)
    (hc : ∀ a b d : C,
      ({a, b, d} : Set C).ncard ∈ S ↔
        ∃ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
          c.get x z hxz = a ∧ c.get z y hzy = b ∧ c.get x y hxy = d) :
    RelationAlgebra.SatisfiesQualAtomCond (coloringRep (S := S) c) := by
  have hfeeble : ∀ a b d : {x : ChromaticAlg C S // IsAtom x},
      (∃ x y z : V, (x, z) ∈ coloringRep c a.1 ∧ (z, y) ∈ coloringRep c b.1 ∧
        (x, y) ∈ coloringRep c d.1) →
      (a.1 ;ᵣ b.1) ⊓ d.1 ≠ ⊥ := by
    rw [← RelationAlgebra.satisfiesFeebleAtomCond_iff]
    refine satisfiesFeebleAtomCond_of_isFeebleColoring c fun x y z hxz hzy hxy ↦ ?_
    exact (hc _ _ _).mpr ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
  rw [RelationAlgebra.satisfiesQualAtomCond_iff]
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩
  refine ⟨fun hne ↦ ?_, hfeeble ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩⟩
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
  obtain ⟨d, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hD
  rw [ChromaticAlg.atom_comp_inf_atom_ne_bot_iff, mem_chromaticAtomStructure_triples_iff] at hne
  obtain ⟨v₀⟩ := hsurj.1
  rcases hne with ⟨rfl, hbd⟩ | ⟨rfl, had⟩ | ⟨rfl, hab⟩ | ⟨a', b', d', heq, hS⟩
  · cases b with
    | id =>
      cases hbd
      exact ⟨v₀, v₀, v₀,
        by simp [mem_coloringRep], by simp [mem_coloringRep], by simp [mem_coloringRep]⟩
    | color b =>
      cases hbd
      obtain ⟨x, y, hxy, hget⟩ := hsurj.2 b
      refine ⟨x, y, x, by simp [mem_coloringRep], ?_, ?_⟩
      · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hget⟩
      · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hget⟩
  · cases a with
    | id =>
      cases had
      exact ⟨v₀, v₀, v₀,
        by simp [mem_coloringRep], by simp [mem_coloringRep], by simp [mem_coloringRep]⟩
    | color a =>
      cases had
      obtain ⟨x, y, hxy, hget⟩ := hsurj.2 a
      refine ⟨x, y, y, ?_, by simp [mem_coloringRep], ?_⟩
      · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hget⟩
      · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hget⟩
  · cases a with
    | id =>
      cases hab
      exact ⟨v₀, v₀, v₀,
        by simp [mem_coloringRep], by simp [mem_coloringRep], by simp [mem_coloringRep]⟩
    | color a =>
      cases hab
      obtain ⟨x, y, hxy, hget⟩ := hsurj.2 a
      refine ⟨x, x, y, ?_, ?_, by simp [mem_coloringRep]⟩
      · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hget⟩
      · simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton]
        refine Or.inr ⟨hxy.symm, ?_⟩
        rw [SimpleGraph.EdgeLabeling.get_comm]
        exact congrArg ChromaticAtom.color hget
  · rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨x, y, z, hxz, hzy, hxy, hc1, hc2, hc3⟩ := (hc a' b' d').mp hS
    refine ⟨x, y, z, ?_, ?_, ?_⟩
    · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxz, hc1⟩
    · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hzy, hc2⟩
    · simpa [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] using ⟨hxy, hc3⟩

lemma coloringRep_isQualRep_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    RelationAlgebra.IsQualRep (coloringRep (S := S) c) ↔ IsQualColoring S c := by
  constructor
  · intro hq
    have hφ := hq.isHerdMap
    rw [RelationAlgebra.qualRep_iff_atoms hφ (coloringRep_isAtomCovering c),
      RelationAlgebra.satisfiesQualAtomCond_iff] at hq
    refine ⟨(coloringRep_isHerdMap_iff c).mp hφ, fun a b d ↦ ?_⟩
    rw [← ChromaticAlg.colorAtom_comp_inf_colorAtom_ne_bot_iff (S := S) a b d]
    rw [hq ⟨_, ChromaticAlg.isAtom_colorAtom a⟩ ⟨_, ChromaticAlg.isAtom_colorAtom b⟩
      ⟨_, ChromaticAlg.isAtom_colorAtom d⟩]
    constructor
    · rintro ⟨x, y, z, hxz, hzy, hxy⟩
      simp only [mem_coloringRep_colorAtom] at hxz hzy hxy
      obtain ⟨h1, hc1⟩ := hxz
      obtain ⟨h2, hc2⟩ := hzy
      obtain ⟨h3, hc3⟩ := hxy
      exact ⟨x, y, z, h1, h2, h3, hc1, hc2, hc3⟩
    · rintro ⟨x, y, z, h1, h2, h3, hc1, hc2, hc3⟩
      exact ⟨x, y, z, (mem_coloringRep_colorAtom c).mpr ⟨h1, hc1⟩,
        (mem_coloringRep_colorAtom c).mpr ⟨h2, hc2⟩, (mem_coloringRep_colorAtom c).mpr ⟨h3, hc3⟩⟩
  · rintro ⟨hsurj, hcond⟩
    have hφ := (coloringRep_isHerdMap_iff (S := S) c).mpr hsurj
    exact (RelationAlgebra.qualRep_iff_atoms hφ (coloringRep_isAtomCovering c)).mpr
      (satisfiesQualAtomCond_of_isQualColoring c hsurj hcond)

private lemma exists_edge_of_color_at_vertex {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) (hsurj : IsSurjectiveColoring c)
    (hf : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S)
    (hs : ∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = d →
        ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = a ∧ c.get z y hzy = b)
    (x : V) (a : C) :
    ∃ (z : V) (hxz : x ≠ z), c.get x z hxz = a := by
  obtain ⟨u, v, huv, hcuv⟩ := hsurj.2 a
  by_cases hxu : x = u
  · refine ⟨v, hxu ▸ huv, ?_⟩
    subst hxu; exact hcuv
  by_cases hxv : x = v
  · refine ⟨u, hxv ▸ huv.symm, ?_⟩
    subst hxv; rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcuv
  set p := c.get x u hxu
  set q := c.get x v hxv
  by_cases hpa : p = a
  · exact ⟨u, hxu, hpa⟩
  by_cases hqa : q = a
  · exact ⟨v, hxv, hqa⟩
  by_cases h2 : 2 ∈ S
  · have hcard2 : ({a, p, p} : Set C).ncard = 2 :=
      (ncard_triple_eq_two a p p).mpr (Or.inr (Or.inr ⟨rfl, Ne.symm hpa⟩))
    obtain ⟨z, hxz, _, haz, _⟩ := hs a p p (hcard2 ▸ h2) x u hxu rfl
    exact ⟨z, hxz, haz⟩
  · have htri := hf x v u hxu huv hxv
    rw [hcuv] at htri
    have hmem123 := ncard_triple_mem_123 p a q
    have hne1 : ({p, a, q} : Set C).ncard ≠ 1 := by
      rw [ne_eq, ncard_triple_eq_one]; rintro ⟨h1, _⟩; exact hpa h1
    have hne2 : ({p, a, q} : Set C).ncard ≠ 2 := fun h ↦ h2 (h ▸ htri)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem123
    have hcard3 : ({p, a, q} : Set C).ncard = 3 := by omega
    have hperm : ({a, p, q} : Set C).ncard = 3 := by
      rw [← hcard3, Set.insert_comm]
    have h3S : 3 ∈ S := hcard3 ▸ htri
    obtain ⟨z, hxz, _, haz, _⟩ := hs a p q (hperm ▸ h3S) x v hxv rfl
    exact ⟨z, hxz, haz⟩

private lemma satisfiesStrongAtomCond_of_isStrongColoring {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) (hsurj : IsSurjectiveColoring c)
    (hf : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S)
    (hs : ∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = d →
        ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = a ∧ c.get z y hzy = b) :
    RelationAlgebra.SatisfiesStrongAtomCond (coloringRep (S := S) c) := by
  have hfeeble : ∀ a b d : {x : ChromaticAlg C S // IsAtom x},
      (∃ x y z : V, (x, z) ∈ coloringRep c a.1 ∧ (z, y) ∈ coloringRep c b.1 ∧
        (x, y) ∈ coloringRep c d.1) →
      (a.1 ;ᵣ b.1) ⊓ d.1 ≠ ⊥ := by
    rw [← RelationAlgebra.satisfiesFeebleAtomCond_iff]
    exact satisfiesFeebleAtomCond_of_isFeebleColoring c hf
  rw [RelationAlgebra.satisfiesStrongAtomCond_iff]
  refine ⟨?_, hfeeble⟩
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩ hne x y hxy
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
  obtain ⟨d, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hD
  rw [ChromaticAlg.atom_comp_inf_atom_ne_bot_iff, mem_chromaticAtomStructure_triples_iff] at hne
  rcases hne with ⟨rfl, hbd⟩ | ⟨rfl, had⟩ | ⟨rfl, hab⟩ | ⟨a', b', d', heq, hS⟩
  · cases hbd
    exact ⟨x, by simp [mem_coloringRep], hxy⟩
  · cases had
    exact ⟨y, hxy, by simp [mem_coloringRep]⟩
  · cases hab
    simp only [mem_coloringRep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxy
    rcases hxy with ⟨rfl, _⟩ | ⟨_, hcon⟩
    · cases a with
      | id => exact ⟨x, by simp [mem_coloringRep], by simp [mem_coloringRep]⟩
      | color a =>
        obtain ⟨z, hxz, hget⟩ := exists_edge_of_color_at_vertex c hsurj hf hs x a
        dsimp only
        rw [← ChromaticAlg.colorAtom_eq_singleton]
        refine ⟨z, (mem_coloringRep_colorAtom c).mpr ⟨hxz, hget⟩,
          (mem_coloringRep_colorAtom c).mpr ⟨hxz.symm, ?_⟩⟩
        rw [SimpleGraph.EdgeLabeling.get_comm]; exact hget
    · cases hcon
  · rcases heq with ⟨rfl, rfl, rfl⟩
    dsimp only at hxy ⊢
    rw [← ChromaticAlg.colorAtom_eq_singleton] at hxy ⊢
    obtain ⟨hxy', hd'⟩ := (mem_coloringRep_colorAtom c).mp hxy
    obtain ⟨z, hxz, hzy, ha', hb'⟩ := hs a' b' d' hS x y hxy' hd'
    exact ⟨z, (mem_coloringRep_colorAtom c).mpr ⟨hxz, ha'⟩,
      (mem_coloringRep_colorAtom c).mpr ⟨hzy, hb'⟩⟩

lemma coloringRep_isStrongSquareRep_iff {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    RelationAlgebra.IsStrongSquareRep (coloringRep (S := S) c) ↔ IsStrongColoring S c := by
  constructor
  · intro hs
    have hφ := hs.isHerdMap
    rw [RelationAlgebra.strongSquareRep_iff_atoms hφ (coloringRep_isAtomCovering c),
      RelationAlgebra.satisfiesStrongAtomCond_iff] at hs
    refine ⟨(coloringRep_isHerdMap_iff c).mp hφ, ?_, ?_⟩
    · intro x y z hxz hzy hxy
      exact (ChromaticAlg.colorAtom_comp_inf_colorAtom_ne_bot_iff _ _ _).mp
        (hs.2 ⟨_, ChromaticAlg.isAtom_colorAtom _⟩ ⟨_, ChromaticAlg.isAtom_colorAtom _⟩
          ⟨_, ChromaticAlg.isAtom_colorAtom _⟩
          ⟨x, y, z, by simp [hxz], by simp [hzy], by simp [hxy]⟩)
    · intro a b d hS x y hxy hd
      have hne := (ChromaticAlg.colorAtom_comp_inf_colorAtom_ne_bot_iff (S := S) a b d).mpr hS
      obtain ⟨z, hxz, hzy⟩ := hs.1 ⟨_, ChromaticAlg.isAtom_colorAtom a⟩
        ⟨_, ChromaticAlg.isAtom_colorAtom b⟩ ⟨_, ChromaticAlg.isAtom_colorAtom d⟩
        hne x y ((mem_coloringRep_colorAtom c).mpr ⟨hxy, hd⟩)
      obtain ⟨h1, hc1⟩ := (mem_coloringRep_colorAtom c).mp hxz
      obtain ⟨h2, hc2⟩ := (mem_coloringRep_colorAtom c).mp hzy
      exact ⟨z, h1, h2, hc1, hc2⟩
  · rintro ⟨hsurj, hf, hs⟩
    have hφ := (coloringRep_isHerdMap_iff (S := S) c).mpr hsurj
    exact (RelationAlgebra.strongSquareRep_iff_atoms hφ (coloringRep_isAtomCovering c)).mpr
      (satisfiesStrongAtomCond_of_isStrongColoring c hsurj hf hs)

/-- Extract a complete-graph edge coloring `SimpleGraph.TopEdgeLabeling V C` from any
atom-covering herd embedding `φ : ChromaticAlg C S → SetRel V V`. -/
noncomputable def toEdgeLabeling {V : Type v} {C : Type u} {S : Set ℕ}
    {φ : ChromaticAlg C S → SetRel V V} (hφ : RelationAlgebra.IsHerdMap φ)
    (hcov : RelationAlgebra.IsAtomCovering φ) :
    SimpleGraph.TopEdgeLabeling V C :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y hxy ↦
      have hex : ∃ c : C, (x, y) ∈ φ (ChromaticAlg.colorAtom c) := by
        rw [RelationAlgebra.isAtomCovering_iff] at hcov
        obtain ⟨⟨a, ha⟩, hpa⟩ := hcov (x, y)
        obtain ⟨t, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha
        cases t with
        | id =>
          exfalso
          have hid : (x, y) ∈ φ (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) := by
            rwa [ChromaticAlg.relId_eq_idAtom]
          rw [hφ.map_relId, SetRel.mem_id] at hid
          exact hxy hid
        | color c => exact ⟨c, hpa⟩
      hex.choose)
    (fun x y hxy ↦ by
      classical
      rw [RelationAlgebra.isAtomCovering_iff] at hcov
      set L1 : ∃ c : C, (y, x) ∈ φ (ChromaticAlg.colorAtom (S := S) c) := by
        obtain ⟨⟨a, ha⟩, hpa⟩ := hcov (y, x)
        obtain ⟨t, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha
        cases t with
        | id =>
          exfalso
          have hid : (y, x) ∈ φ (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) := by
            rwa [ChromaticAlg.relId_eq_idAtom]
          rw [hφ.map_relId, SetRel.mem_id] at hid
          exact hxy.symm hid
        | color c => exact ⟨c, hpa⟩
      set L2 : ∃ c : C, (x, y) ∈ φ (ChromaticAlg.colorAtom (S := S) c) := by
        obtain ⟨⟨a, ha⟩, hpa⟩ := hcov (x, y)
        obtain ⟨t, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha
        cases t with
        | id =>
          exfalso
          have hid : (x, y) ∈ φ (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg C S) := by
            rwa [ChromaticAlg.relId_eq_idAtom]
          rw [hφ.map_relId, SetRel.mem_id] at hid
          exact hxy hid
        | color c => exact ⟨c, hpa⟩
      have hc1 : (x, y) ∈ φ (ChromaticAlg.colorAtom (S := S) L1.choose) := by
        have hconv : (x, y) ∈ (φ (ChromaticAlg.colorAtom (S := S) L1.choose)).inv :=
          L1.choose_spec
        rwa [← hφ.map_conv, ChromaticAlg.conv_colorAtom] at hconv
      have hc2 : (x, y) ∈ φ (ChromaticAlg.colorAtom (S := S) L2.choose) := L2.choose_spec
      by_contra hne
      have hdisj : ChromaticAlg.colorAtom (S := S) L1.choose ⊓
          ChromaticAlg.colorAtom (S := S) L2.choose = ⊥ := by
        ext t
        simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
          RelationAlgebra.ComplexAlgebra.mem_inf, ChromaticAlg.mem_colorAtom,
          RelationAlgebra.ComplexAlgebra.mem_bot, iff_false, not_and]
        intro h1 h2
        rw [h1] at h2
        exact hne (ChromaticAtom.color.inj h2)
      have hinter : (x, y) ∈ φ (⊥ : ChromaticAlg C S) := by
        rw [← hdisj, hφ.map_inf]; exact ⟨hc1, hc2⟩
      rw [hφ.map_bot] at hinter
      exact hinter)

lemma coloringRep_toEdgeLabeling {V : Type v} {C : Type u} {S : Set ℕ}
    {φ : ChromaticAlg C S → SetRel V V} (hφ : RelationAlgebra.IsHerdMap φ)
    (hcov : RelationAlgebra.IsAtomCovering φ) :
    coloringRep (S := S) (toEdgeLabeling hφ hcov) = φ := by
  funext X
  ext ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [mem_coloringRep, ne_eq, not_true_eq_false, IsEmpty.exists_iff, or_false,
      true_and]
    by_cases hid : ChromaticAtom.id ∈ X
    · simp only [hid, true_iff]
      have hle : ChromaticAlg.idAtom C S ≤ X :=
        RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun t ht ↦
          (ChromaticAlg.mem_idAtom.mp ht) ▸ hid
      have hid_mem : (x, x) ∈ φ (ChromaticAlg.idAtom C S) := by
        rw [← ChromaticAlg.relId_eq_idAtom, hφ.map_relId]; rfl
      exact hφ.le_iff.mpr hle hid_mem
    · simp only [hid, false_iff]
      have hle : ChromaticAlg.idAtom C S ≤ Xᶜ :=
        RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun t ht ↦
          (ChromaticAlg.mem_idAtom.mp ht) ▸ hid
      have hid_mem : (x, x) ∈ φ (ChromaticAlg.idAtom C S) := by
        rw [← ChromaticAlg.relId_eq_idAtom, hφ.map_relId]; rfl
      have hcompl := hφ.le_iff.mpr hle hid_mem
      rw [hφ.map_compl, Set.mem_compl_iff] at hcompl
      exact hcompl
  · simp only [mem_coloringRep, hxy, false_and, false_or]
    have hget :
        (x, y) ∈
          φ (ChromaticAlg.colorAtom (S := S) ((toEdgeLabeling hφ hcov).get x y hxy)) := by
      dsimp [toEdgeLabeling]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      generalize_proofs hex
      exact hex.choose_spec
    constructor
    · rintro ⟨_, hx⟩
      have hle : ChromaticAlg.colorAtom ((toEdgeLabeling hφ hcov).get x y hxy) ≤ X :=
        RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun t ht ↦
          (ChromaticAlg.mem_colorAtom.mp ht) ▸ hx
      exact hφ.le_iff.mpr hle hget
    · intro hmem
      refine ⟨hxy, ?_⟩
      by_contra hnot
      have hle : ChromaticAlg.colorAtom ((toEdgeLabeling hφ hcov).get x y hxy) ≤ Xᶜ :=
        RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun t ht ↦
          (ChromaticAlg.mem_colorAtom.mp ht) ▸ hnot
      have hcompl := hφ.le_iff.mpr hle hget
      rw [hφ.map_compl, Set.mem_compl_iff] at hcompl
      exact hcompl hmem

private lemma finite_chromaticAlg {C : Type u} [Finite C] {S : Set ℕ} :
    Finite (ChromaticAlg C S) :=
  Finite.of_injective (fun X : ChromaticAlg C S ↦ X.carrier)
    (fun _ _ h ↦ RelationAlgebra.ComplexAlgebra.ext h)

lemma isFeeblyRepresentable_iff_coloring {C : Type u} [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type u) (c : SimpleGraph.TopEdgeLabeling V C), IsFeebleColoring S c := by
  rw [RelationAlgebra.isFeeblyRepresentable_iff]
  constructor
  · rintro ⟨V, φ, hφ⟩
    have : Finite (ChromaticAlg C S) := finite_chromaticAlg
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isFeebleRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isFeebleRep_iff c).mpr hc⟩

lemma isQualitativelyRepresentable_iff_coloring {C : Type u} [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type u) (c : SimpleGraph.TopEdgeLabeling V C), IsQualColoring S c := by
  rw [RelationAlgebra.isQualitativelyRepresentable_iff]
  constructor
  · rintro ⟨V, φ, hφ⟩
    have : Finite (ChromaticAlg C S) := finite_chromaticAlg
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isQualRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isQualRep_iff c).mpr hc⟩

lemma isStronglyRepresentable_iff_coloring {C : Type u} [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type u) (c : SimpleGraph.TopEdgeLabeling V C), IsStrongColoring S c := by
  rw [chromaticAlg_isStronglyRepresentable_iff_square,
    RelationAlgebra.isStronglySquareRepresentable_iff]
  constructor
  · rintro ⟨V, φ, hφ⟩
    have : Finite (ChromaticAlg C S) := finite_chromaticAlg
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isStrongSquareRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isStrongSquareRep_iff c).mpr hc⟩

/-- Any feeble edge coloring on an arbitrary vertex universe `V : Type v` witnesses feeble
representability of `ChromaticAlg C S` without requiring `[Finite C]`. -/
lemma isFeeblyRepresentable_of_coloring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring S c) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) :=
  RelationAlgebra.IsFeeblyRepresentable.of_isFeebleRep
    ((coloringRep_isFeebleRep_iff c).mpr hc)

/-- Any qualitative edge coloring on an arbitrary vertex universe `V : Type v` witnesses
qualitative representability of `ChromaticAlg C S` without requiring `[Finite C]`. -/
lemma isQualitativelyRepresentable_of_coloring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring S c) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) :=
  RelationAlgebra.IsQualitativelyRepresentable.of_isQualRep
    ((coloringRep_isQualRep_iff c).mpr hc)

/-- Any strong edge coloring on an arbitrary vertex universe `V : Type v` witnesses strong
representability of `ChromaticAlg C S` without requiring `[Finite C]`. -/
lemma isStronglyRepresentable_of_coloring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsStrongColoring S c) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) :=
  RelationAlgebra.IsStronglyRepresentable.of_isStrongRepOn
    ((coloringRep_isStrongSquareRep_iff c).mpr hc).toIsStrongRepOn

/-- Universe-decoupled characterization of feeble representability via edge colorings over any
target vertex universe `v`. -/
lemma isFeeblyRepresentable_iff_coloring_exists (C : Type u) [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type v) (c : SimpleGraph.TopEdgeLabeling V C), IsFeebleColoring S c := by
  have _ : Finite (ChromaticAlg C S) := finite_chromaticAlg
  have _ : Countable (ChromaticAlg C S) := Finite.to_countable
  rw [RelationAlgebra.isFeeblyRepresentable_iff_exists.{u, v}]
  constructor
  · rintro ⟨V, φ, hφ⟩
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isFeebleRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isFeebleRep_iff c).mpr hc⟩

/-- Universe-decoupled characterization of qualitative representability via edge colorings over any
target vertex universe `v`. -/
lemma isQualitativelyRepresentable_iff_coloring_exists (C : Type u) [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type v) (c : SimpleGraph.TopEdgeLabeling V C), IsQualColoring S c := by
  have _ : Finite (ChromaticAlg C S) := finite_chromaticAlg
  have _ : Countable (ChromaticAlg C S) := Finite.to_countable
  rw [RelationAlgebra.isQualitativelyRepresentable_iff_exists.{u, v}]
  constructor
  · rintro ⟨V, φ, hφ⟩
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isQualRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isQualRep_iff c).mpr hc⟩

/-- Universe-decoupled characterization of strong representability via edge colorings over any
target vertex universe `v`. -/
lemma isStronglyRepresentable_iff_coloring_exists (C : Type u) [Finite C] (S : Set ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) ↔
      ∃ (V : Type v) (c : SimpleGraph.TopEdgeLabeling V C), IsStrongColoring S c := by
  have _ : Finite (ChromaticAlg C S) := finite_chromaticAlg
  have _ : Countable (ChromaticAlg C S) := Finite.to_countable
  rw [chromaticAlg_isStronglyRepresentable_iff_square,
    RelationAlgebra.isStronglySquareRepresentable_iff_exists.{u, v}]
  constructor
  · rintro ⟨V, φ, hφ⟩
    let c := toEdgeLabeling hφ.isHerdMap hφ.isHerdMap.isAtomCovering_of_finite
    refine ⟨V, c, (coloringRep_isStrongSquareRep_iff c).mp ?_⟩
    rwa [coloringRep_toEdgeLabeling]
  · rintro ⟨V, c, hc⟩
    exact ⟨V, coloringRep c, (coloringRep_isStrongSquareRep_iff c).mpr hc⟩

/-- Exact equivalence between `IsStrongColoring` and the paper's `(1)(a)`–`(1)(b)` formulation
in Lemma `lem:combinatorial(1)`. -/
lemma isStrongColoring_iff_paper {V : Type v} {C : Type u} {S : Set ℕ}
    (c : SimpleGraph.TopEdgeLabeling V C) :
    IsStrongColoring S c ↔
      IsSurjectiveColoring c ∧
      (∀ a b d : C,
        (({a, b, d} : Set C).ncard ∈ ({1, 2, 3} : Set ℕ) \ S ↔
          ¬ ∃ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
            c.get x z hxz = a ∧ c.get z y hzy = b ∧ c.get x y hxy = d)) ∧
      (∀ a b d : C,
        (({a, b, d} : Set C).ncard ∈ S ↔
          ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = d →
            ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = a ∧ c.get z y hzy = b)) := by
  constructor
  · rintro ⟨hsurj, hf, hs⟩
    refine ⟨hsurj, fun a b d ↦ ?_, fun a b d ↦ ⟨hs a b d, fun hfor ↦ ?_⟩⟩
    · constructor
      · rintro ⟨_, hnot⟩ ⟨x, y, z, hxz, hzy, hxy, ha, hb, hd⟩
        exact hnot (ha ▸ hb ▸ hd ▸ hf x y z hxz hzy hxy)
      · intro hno
        refine ⟨ncard_triple_mem_123 a b d, fun hmem ↦ ?_⟩
        obtain ⟨u, v, huv, hduv⟩ := hsurj.2 d
        obtain ⟨z, huz, hzv, haz, hzb⟩ := hs a b d hmem u v huv hduv
        exact hno ⟨u, v, z, huz, hzv, huv, haz, hzb, hduv⟩
    · by_contra hnot
      obtain ⟨u, v, huv, hduv⟩ := hsurj.2 d
      obtain ⟨z, huz, hzv, haz, hzb⟩ := hfor u v huv hduv
      have hmem := hf u v z huz hzv huv
      rw [haz, hzb, hduv] at hmem
      exact hnot hmem
  · rintro ⟨hsurj, hfa, hfb⟩
    refine ⟨hsurj, fun x y z hxz hzy hxy ↦ ?_, fun a b d hmem ↦ (hfb a b d).mp hmem⟩
    by_contra hnot
    have hmemF : ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈
        ({1, 2, 3} : Set ℕ) \ S :=
      ⟨ncard_triple_mem_123 _ _ _, hnot⟩
    exact ((hfa _ _ _).mp hmemF) ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩

/-- Lemma `lem:feeble-expansion`: if `S ⊆ S'`, any feeble coloring of `ChromaticAlg C S` is
also a feeble coloring of `ChromaticAlg C S'`. -/
lemma isFeebleColoring_mono {V : Type v} {C : Type u} {S S' : Set ℕ} (hSS' : S ⊆ S')
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring S c) :
    IsFeebleColoring S' c :=
  ⟨hc.1, fun x y z hxz hzy hxy ↦ hSS' (hc.2 x y z hxz hzy hxy)⟩

/-- Lemma `lem:feeble-expansion` at the algebraic level: if `S ⊆ S'`, feeble representability of
`ChromaticAlg C S` implies feeble representability of `ChromaticAlg C S'`. -/
theorem isFeeblyRepresentable_mono {C : Type u} [Finite C] {S S' : Set ℕ} (hSS' : S ⊆ S')
    (hrep : RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S)) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S') := by
  rw [isFeeblyRepresentable_iff_coloring] at hrep ⊢
  obtain ⟨V, c, hc⟩ := hrep
  exact ⟨V, c, isFeebleColoring_mono hSS' hc⟩

/-- Constant complete-graph edge coloring assigning every edge the same color `a : C`. -/
def constantColoring (V : Type v) {C : Type u} (a : C) : SimpleGraph.TopEdgeLabeling V C :=
  SimpleGraph.EdgeLabeling.mk (fun _ _ _ ↦ a) (fun _ _ _ ↦ rfl)

@[simp] lemma constantColoring_get (V : Type v) {C : Type u} (a : C) {x y : V} (h : x ≠ y) :
    (constantColoring V a).get x y h = a := by
  unfold constantColoring
  exact SimpleGraph.EdgeLabeling.get_mk _ _ x y h

/-- Strong representability of `ChromaticAlg C S` implies qualitative representability. -/
lemma isQualitativelyRepresentable_of_isStronglyRepresentable {C : Type u} {S : Set ℕ}
    (h : RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S)) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) := by
  rw [chromaticAlg_isStronglyRepresentable_iff_square,
    RelationAlgebra.isStronglySquareRepresentable_iff] at h
  obtain ⟨U, φ, hφ⟩ := h
  exact (RelationAlgebra.isQualitativelyRepresentable_iff).mpr ⟨U, φ, hφ.isQualRep⟩

/-- Qualitative representability of `ChromaticAlg C S` implies feeble representability. -/
lemma isFeeblyRepresentable_of_isQualitativelyRepresentable {C : Type u} {S : Set ℕ}
    (h : RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S)) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) := by
  rw [RelationAlgebra.isQualitativelyRepresentable_iff] at h
  obtain ⟨U, φ, hφ⟩ := h
  exact (RelationAlgebra.isFeeblyRepresentable_iff).mpr ⟨U, φ, hφ.isFeebleRep⟩

/-- Every strongly representable `ChromaticAlg C S` has associative relative composition. -/
lemma chromaticAlg_comp_assoc_of_isStronglyRepresentable {C : Type u} {S : Set ℕ}
    (h : RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S))
    (A B D : ChromaticAlg C S) : (A ;ᵣ B) ;ᵣ D = A ;ᵣ (B ;ᵣ D) := by
  rw [RelationAlgebra.isStronglyRepresentable_iff] at h
  obtain ⟨U, φ, _, hφ⟩ := h
  apply hφ.injective
  rw [hφ.map_comp, hφ.map_comp, hφ.map_comp, hφ.map_comp]
  ext ⟨x, y⟩
  simp only [SetRel.mem_comp]
  exact ⟨fun ⟨z, ⟨w, hxw, hwz⟩, hzy⟩ ↦ ⟨w, hxw, z, hwz, hzy⟩,
    fun ⟨w, hxw, z, hwz, hzy⟩ ↦ ⟨z, ⟨w, hxw, hwz⟩, hzy⟩⟩

end Combinatorial

section SummaryTableEquations

private lemma mem_colorAtom_comp_colorAtom_iff {C : Type u} {S : Set ℕ} (i j : C)
    (t : ChromaticAtom C) :
    t ∈ ChromaticAlg.colorAtom (S := S) i ;ᵣ ChromaticAlg.colorAtom j ↔
      (t = .id ∧ i = j) ∨ ∃ k : C, t = .color k ∧ ({i, j, k} : Set C).ncard ∈ S := by
  rw [ChromaticAlg.relComp_eq, RelationAlgebra.ComplexAlgebra.mem_relComp]
  simp only [ChromaticAlg.mem_colorAtom, exists_eq_left, mem_chromaticAtomStructure_triples_iff]
  cases t <;> simp

private lemma colorAtom_comp_ext {C : Type u} {S : Set ℕ} {i j : C} {X : ChromaticAlg C S}
    (hid : i = j ↔ ChromaticAtom.id ∈ X)
    (hcol : ∀ k : C, ({i, j, k} : Set C).ncard ∈ S ↔ ChromaticAtom.color k ∈ X) :
    ChromaticAlg.colorAtom (S := S) i ;ᵣ ChromaticAlg.colorAtom j = X := by
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier]
  rw [mem_colorAtom_comp_colorAtom_iff]
  cases t with
  | id => simpa using hid
  | color k => simpa using hcol k

/-- Summary Table Col 2 (`S = {1, 2, 3}`, `i ≠ j`): `a_i ; a_j = 0'`. -/
theorem colorAtom_comp_colorAtom_one_two_three_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {1, 2, 3}) i ;ᵣ ChromaticAlg.colorAtom j =
      (ChromaticAlg.idAtom C {1, 2, 3})ᶜ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by simpa using ncard_triple_mem_123 i j k

/-- Summary Table Col 2 (`S = {1, 2, 3}`, `i = j`): `a_i ; a_i = 1`. -/
theorem colorAtom_comp_self_one_two_three {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {1, 2, 3}) i ;ᵣ ChromaticAlg.colorAtom i = ⊤ :=
  colorAtom_comp_ext (by simp) fun k ↦ by simpa using ncard_triple_mem_123 i i k

/-- Summary Table Col 2 (`S = {2, 3}`, `i ≠ j`): `a_i ; a_j = 0'`. -/
theorem colorAtom_comp_colorAtom_two_three_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {2, 3}) i ;ᵣ ChromaticAlg.colorAtom j =
      (ChromaticAlg.idAtom C {2, 3})ᶜ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    have hmem := ncard_triple_mem_123 i j k
    have h1 : ({i, j, k} : Set C).ncard ≠ 1 := fun h ↦ hij ((ncard_triple_eq_one i j k).mp h).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    simp only [RelationAlgebra.ComplexAlgebra.mem_compl, ChromaticAlg.mem_idAtom, reduceCtorEq,
      not_false_eq_true, iff_true]
    omega

/-- Summary Table Col 2 (`S = {2, 3}`, `i = j`): `a_i ; a_i = ¬ a_i`. -/
theorem colorAtom_comp_self_two_three {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {2, 3}) i ;ᵣ ChromaticAlg.colorAtom i =
      (ChromaticAlg.colorAtom i)ᶜ :=
  colorAtom_comp_ext (by simp) fun k ↦ by
    have hmem := ncard_triple_mem_123 i i k
    have h1 := ncard_triple_eq_one i i k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    simp only [RelationAlgebra.ComplexAlgebra.mem_compl, ChromaticAlg.mem_colorAtom,
      ChromaticAtom.color.injEq]
    constructor
    · rintro (h2 | h3) hki <;> subst hki <;> have := h1.mpr ⟨rfl, rfl⟩ <;> omega
    · intro hne; have hne1 : ({i, i, k} : Set C).ncard ≠ 1 := fun h ↦ hne (h1.mp h).2.symm; omega

/-- Summary Table Col 2 (`S = {1, 3}`, `i ≠ j`): `a_i ; a_j = ¬ a_i ∧ ¬ a_j ∧ 0'`. -/
theorem colorAtom_comp_colorAtom_one_three_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {1, 3}) i ;ᵣ ChromaticAlg.colorAtom j =
      (ChromaticAlg.colorAtom i)ᶜ ⊓ (ChromaticAlg.colorAtom j)ᶜ ⊓
        (ChromaticAlg.idAtom C {1, 3})ᶜ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    have h1 : ({i, j, k} : Set C).ncard ≠ 1 := fun h ↦ hij ((ncard_triple_eq_one i j k).mp h).1
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, ncard_triple_eq_three]
    simp only [h1, false_or, hij, ne_eq, not_false_eq_true, true_and,
      RelationAlgebra.ComplexAlgebra.mem_inf, RelationAlgebra.ComplexAlgebra.mem_compl,
      ChromaticAlg.mem_colorAtom, ChromaticAlg.mem_idAtom, ChromaticAtom.color.injEq,
      reduceCtorEq, and_true]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨Ne.symm a, Ne.symm b⟩, fun ⟨a, b⟩ ↦ ⟨Ne.symm a, Ne.symm b⟩⟩

/-- Summary Table Col 2 (`S = {1, 3}`, `i = j`): `a_i ; a_i = 1' ∨ a_i`. -/
theorem colorAtom_comp_self_one_three {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {1, 3}) i ;ᵣ ChromaticAlg.colorAtom i =
      ChromaticAlg.idAtom C {1, 3} ⊔ ChromaticAlg.colorAtom i :=
  colorAtom_comp_ext (by simp) fun k ↦ by
    have h3 : ({i, i, k} : Set C).ncard ≠ 3 := fun h ↦ ((ncard_triple_eq_three i i k).mp h).1 rfl
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, ncard_triple_eq_one]
    simp only [h3, or_false, true_and, RelationAlgebra.ComplexAlgebra.mem_sup,
      ChromaticAlg.mem_idAtom, ChromaticAlg.mem_colorAtom, reduceCtorEq,
      ChromaticAtom.color.injEq, false_or, eq_comm]

/-- Summary Table Col 2 (`S = {1, 2}`, `i ≠ j`): `a_i ; a_j = a_i ∨ a_j`. -/
theorem colorAtom_comp_colorAtom_one_two_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {1, 2}) i ;ᵣ ChromaticAlg.colorAtom j =
      ChromaticAlg.colorAtom i ⊔ ChromaticAlg.colorAtom j :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    rw [ncard_triple_le_two_iff]; simp [hij, eq_comm]

/-- Summary Table Col 2 (`S = {1, 2}`, `i = j`): `a_i ; a_i = 1`. -/
theorem colorAtom_comp_self_one_two {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {1, 2}) i ;ᵣ ChromaticAlg.colorAtom i = ⊤ :=
  colorAtom_comp_ext (by simp) fun k ↦ by rw [ncard_triple_le_two_iff]; simp

/-- Summary Table Col 2 (`S = {3}`, `i ≠ j`): `a_i ; a_j = ¬ a_i ∧ ¬ a_j ∧ 0'`. -/
theorem colorAtom_comp_colorAtom_three_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {3}) i ;ᵣ ChromaticAlg.colorAtom j =
      (ChromaticAlg.colorAtom i)ᶜ ⊓ (ChromaticAlg.colorAtom j)ᶜ ⊓
        (ChromaticAlg.idAtom C {3})ᶜ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    rw [Set.mem_singleton_iff, ncard_triple_eq_three]
    simp only [hij, ne_eq, not_false_eq_true, true_and, RelationAlgebra.ComplexAlgebra.mem_inf,
      RelationAlgebra.ComplexAlgebra.mem_compl, ChromaticAlg.mem_colorAtom, ChromaticAlg.mem_idAtom,
      ChromaticAtom.color.injEq, reduceCtorEq, and_true]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨Ne.symm a, Ne.symm b⟩, fun ⟨a, b⟩ ↦ ⟨Ne.symm a, Ne.symm b⟩⟩

/-- Summary Table Col 2 (`S = {3}`, `i = j`): `a_i ; a_i = 1'`. -/
theorem colorAtom_comp_self_three {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {3}) i ;ᵣ ChromaticAlg.colorAtom i =
      ChromaticAlg.idAtom C {3} :=
  colorAtom_comp_ext (by simp) fun k ↦ by rw [Set.mem_singleton_iff, ncard_triple_eq_three]; simp

/-- Summary Table Col 2 (`S = {2}`, `i ≠ j`): `a_i ; a_j = a_i ∨ a_j`. -/
theorem colorAtom_comp_colorAtom_two_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {2}) i ;ᵣ ChromaticAlg.colorAtom j =
      ChromaticAlg.colorAtom i ⊔ ChromaticAlg.colorAtom j :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    rw [Set.mem_singleton_iff, ncard_triple_eq_two]
    simp only [hij, false_and, false_or, RelationAlgebra.ComplexAlgebra.mem_sup,
      ChromaticAlg.mem_colorAtom, ChromaticAtom.color.injEq, eq_comm]
    tauto

/-- Summary Table Col 2 (`S = {2}`, `i = j`): `a_i ; a_i = ¬ a_i`. -/
theorem colorAtom_comp_self_two {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {2}) i ;ᵣ ChromaticAlg.colorAtom i =
      (ChromaticAlg.colorAtom i)ᶜ :=
  colorAtom_comp_ext (by simp) fun k ↦ by
    rw [Set.mem_singleton_iff, ncard_triple_eq_two]; simp [eq_comm]

/-- Summary Table Col 2 (`S = {1}`, `i ≠ j`): `a_i ; a_j = ⊥`. -/
theorem colorAtom_comp_colorAtom_one_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := {1}) i ;ᵣ ChromaticAlg.colorAtom j = ⊥ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by
    rw [Set.mem_singleton_iff, ncard_triple_eq_one]; simp [hij]

/-- Summary Table Col 2 (`S = {1}`, `i = j`): `a_i ; a_i = 1' ∨ a_i`. -/
theorem colorAtom_comp_self_one {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := {1}) i ;ᵣ ChromaticAlg.colorAtom i =
      ChromaticAlg.idAtom C {1} ⊔ ChromaticAlg.colorAtom i :=
  colorAtom_comp_ext (by simp) fun k ↦ by
    rw [Set.mem_singleton_iff, ncard_triple_eq_one]; simp [eq_comm]

/-- Summary Table Col 2 (`S = ∅`, `i ≠ j`): `a_i ; a_j = ⊥`. -/
theorem colorAtom_comp_colorAtom_empty_of_ne {C : Type u} {i j : C} (hij : i ≠ j) :
    ChromaticAlg.colorAtom (S := ∅) i ;ᵣ ChromaticAlg.colorAtom j = ⊥ :=
  colorAtom_comp_ext (by simp [hij]) fun k ↦ by simp

/-- Summary Table Col 2 (`S = ∅`, `i = j`): `a_i ; a_i = 1'`. -/
theorem colorAtom_comp_self_empty {C : Type u} (i : C) :
    ChromaticAlg.colorAtom (S := ∅) i ;ᵣ ChromaticAlg.colorAtom i =
      ChromaticAlg.idAtom C ∅ :=
  colorAtom_comp_ext (by simp) fun k ↦ by simp

end SummaryTableEquations

end

end Papers.arxiv_2201_03098
