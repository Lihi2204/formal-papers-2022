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

public import Papers.arxiv_2201_03098.ChromaticAlgebra
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Papers.arxiv_2201_03098.TrichromaticStrong
import Papers.arxiv_2201_03098.Dichromatic

/-!
# Infinite Chromatic Algebras (`arxiv-2201.03098`, Section 9)

Formalizes Section 9 (`Infinite cardinalities`, prose on strong non-representability at `main.tex`
L1580–1582 and Theorem `thm:uncountable`) of Al Juaid–Jackson–Koussas–Kowalski
(`arXiv:2201.03098`), showing that for any infinite color type `C` (equivalently any infinite
cardinal `κ = #C`):
- For `S ∈ {∅, {1}, {2}, {3}}`, `ChromaticAlg C S` is not strongly representable.
- For any `S : Set ℕ`, `ChromaticAlg C S` is qualitatively (and feebly) representable if and
  only if `S ∩ {2, 3}` is nonempty.

## Main declarations

- `Papers.arxiv_2201_03098.not_isFeebleRep_of_nontrivial_of_not_two_not_three`,
  `Papers.arxiv_2201_03098.not_isQualitativelyRepresentable_of_nontrivial_of_not_two_not_three`:
  algebraic non-representability for any nontrivial color type `C` when `2 ∉ S` and `3 ∉ S`,
  proved without finiteness or atom-covering assumptions.
- `Papers.arxiv_2201_03098.not_isStronglyRepresentable_infinite_of_mem`,
  `Papers.arxiv_2201_03098.not_isStronglyRepresentable_cardinal_of_mem`: Section 9 prose
  impossibility of strong representations for infinite color sets when `S ∈ {∅, {1}, {2}, {3}}`.
- `Papers.arxiv_2201_03098.infiniteColoringTwo`,
  `Papers.arxiv_2201_03098.isQualColoring_infiniteColoringTwo`,
  `Papers.arxiv_2201_03098.infiniteColoringThree`,
  `Papers.arxiv_2201_03098.isQualColoring_infiniteColoringThree`: transfinite complete-graph
  colorings on `(#C).ord.ToType × Fin 3` realizing all allowed triples when `2 ∈ S` or `3 ∈ S`.
- `Papers.arxiv_2201_03098.isQualitativelyRepresentable_infinite_iff`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_cardinal_iff`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_ord_toType_iff`: Theorem
  `thm:uncountable` for arbitrary infinite types and infinite cardinals `κ ≥ ℵ₀`.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v

open scoped Cardinal Ordinal RelationAlgebra SetRel

section Impossibility

private lemma triple_color_color_false {C : Type u} {S : Set ℕ} (h2 : 2 ∉ S) (h3 : 3 ∉ S)
    {a b : C} (hab : a ≠ b) {t : ChromaticAtom C}
    (ht : (.color a, .color b, t) ∈ (chromaticAtomStructure C S).triples) : False := by
  rw [mem_chromaticAtomStructure_triples_iff] at ht
  dsimp only at ht
  rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2eq⟩ | ⟨a', b', c', heq, hS⟩
  · cases h1
  · cases h1
  · exact hab (ChromaticAtom.color.inj h2eq)
  · simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨ha', hb', _⟩
    have ha : a = a' := ChromaticAtom.color.inj ha'
    have hb : b = b' := ChromaticAtom.color.inj hb'
    subst ha hb
    have hmem := ncard_triple_mem_123 a b c'
    have hne1 : ({a, b, c'} : Set C).ncard ≠ 1 := by
      rw [ne_eq, ncard_triple_eq_one]
      rintro ⟨h, _⟩
      exact hab h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2eq | h3eq
    · exact hne1 h1
    · exact h2 (h2eq ▸ hS)
    · exact h3 (h3eq ▸ hS)

private lemma colorAtom_comp_colorAtom_eq_bot {C : Type u} {S : Set ℕ} (h2 : 2 ∉ S) (h3 : 3 ∉ S)
    {a b : C} (hab : a ≠ b) :
    ChromaticAlg.colorAtom (S := S) a ;ᵣ ChromaticAlg.colorAtom b = ⊥ := by
  rw [ChromaticAlg.relComp_eq]
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
    RelationAlgebra.ComplexAlgebra.mem_relComp, ChromaticAlg.mem_colorAtom,
    RelationAlgebra.ComplexAlgebra.mem_bot, iff_false, not_exists, not_and]
  rintro x rfl y rfl ht
  exact triple_color_color_false h2 h3 hab ht

private lemma colorAtom_comp_compl_id_sup_colorAtom_eq_bot {C : Type u} {S : Set ℕ}
    (h2 : 2 ∉ S) (h3 : 3 ∉ S) (a : C) :
    ChromaticAlg.colorAtom (S := S) a ;ᵣ
      (ChromaticAlg.idAtom C S ⊔ ChromaticAlg.colorAtom a)ᶜ = ⊥ := by
  rw [ChromaticAlg.relComp_eq]
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
    RelationAlgebra.ComplexAlgebra.mem_relComp, ChromaticAlg.mem_colorAtom,
    RelationAlgebra.ComplexAlgebra.mem_compl, RelationAlgebra.ComplexAlgebra.mem_sup,
    ChromaticAlg.mem_idAtom, not_or, RelationAlgebra.ComplexAlgebra.mem_bot, iff_false,
    not_exists, not_and]
  rintro x rfl y ⟨hyid, hya⟩ ht
  cases y with
  | id => exact hyid rfl
  | color b =>
    have hab : a ≠ b := fun h ↦ hya (congrArg ChromaticAtom.color h.symm)
    exact triple_color_color_false h2 h3 hab ht

/-- For any nontrivial color type `C` and any `S : Set ℕ` disjoint from `{2, 3}`,
`ChromaticAlg C S` admits no feeble representation (without assuming `[Finite C]` or atom
covering). -/
theorem not_isFeebleRep_of_nontrivial_of_not_two_not_three {C : Type u} [Nontrivial C] {S : Set ℕ}
    (h2 : 2 ∉ S) (h3 : 3 ∉ S) {V : Type v} {φ : ChromaticAlg C S → SetRel V V}
    (hφ : RelationAlgebra.IsFeebleRep φ) : False := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  have hHerd := hφ.isHerdMap
  have hcomp := (RelationAlgebra.isFeebleRep_iff.mp hφ).2
  have hneA : φ (ChromaticAlg.colorAtom (S := S) a) ≠ ∅ := by
    intro h0
    apply (ChromaticAlg.isAtom_colorAtom (S := S) a).ne_bot
    apply hHerd.injective
    rw [h0, hHerd.map_bot]
  have hneB : φ (ChromaticAlg.colorAtom (S := S) b) ≠ ∅ := by
    intro h0
    apply (ChromaticAlg.isAtom_colorAtom (S := S) b).ne_bot
    apply hHerd.injective
    rw [h0, hHerd.map_bot]
  obtain ⟨⟨x, y⟩, hxy⟩ := Set.nonempty_iff_ne_empty.mpr hneA
  obtain ⟨⟨u, v⟩, huv⟩ := Set.nonempty_iff_ne_empty.mpr hneB
  let Z : ChromaticAlg C S := ChromaticAlg.idAtom C S ⊔ ChromaticAlg.colorAtom a
  have hyu_top : (y, u) ∈ φ (Z ⊔ Zᶜ) := by
    rw [sup_compl_eq_top, hHerd.map_top]
    trivial
  rw [hHerd.map_sup] at hyu_top
  rcases hyu_top with hyuZ | hyuZc
  · dsimp only [Z] at hyuZ
    rw [hHerd.map_sup] at hyuZ
    rcases hyuZ with hyu_id | hyu_a
    · rw [← ChromaticAlg.relId_eq_idAtom, hHerd.map_relId, SetRel.mem_id] at hyu_id
      subst hyu_id
      have hxv : (x, v) ∈ φ (ChromaticAlg.colorAtom (S := S) a) ○
          φ (ChromaticAlg.colorAtom b) := ⟨y, hxy, huv⟩
      have hbot := hcomp _ _ hxv
      rw [colorAtom_comp_colorAtom_eq_bot h2 h3 hab, hHerd.map_bot] at hbot
      exact hbot
    · have hyv : (y, v) ∈ φ (ChromaticAlg.colorAtom (S := S) a) ○
          φ (ChromaticAlg.colorAtom b) := ⟨u, hyu_a, huv⟩
      have hbot := hcomp _ _ hyv
      rw [colorAtom_comp_colorAtom_eq_bot h2 h3 hab, hHerd.map_bot] at hbot
      exact hbot
  · have hxu : (x, u) ∈ φ (ChromaticAlg.colorAtom (S := S) a) ○ φ Zᶜ := ⟨y, hxy, hyuZc⟩
    have hbot := hcomp _ _ hxu
    rw [colorAtom_comp_compl_id_sup_colorAtom_eq_bot h2 h3 a, hHerd.map_bot] at hbot
    exact hbot

/-- No qualitative representation of `ChromaticAlg C S` exists when `C` is nontrivial and
`2 ∉ S ∧ 3 ∉ S`. -/
theorem not_isQualRep_of_nontrivial_of_not_two_not_three {C : Type u} [Nontrivial C] {S : Set ℕ}
    (h2 : 2 ∉ S) (h3 : 3 ∉ S) {V : Type v} {φ : ChromaticAlg C S → SetRel V V}
    (hφ : RelationAlgebra.IsQualRep φ) : False :=
  not_isFeebleRep_of_nontrivial_of_not_two_not_three h2 h3 hφ.isFeebleRep

/-- `ChromaticAlg C S` is not feebly representable when `C` is nontrivial and `2 ∉ S ∧ 3 ∉ S`. -/
theorem not_isFeeblyRepresentable_of_nontrivial_of_not_two_not_three {C : Type u} [Nontrivial C]
    {S : Set ℕ} (h2 : 2 ∉ S) (h3 : 3 ∉ S) :
    ¬ RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) := by
  rw [RelationAlgebra.isFeeblyRepresentable_iff]
  rintro ⟨V, φ, hφ⟩
  exact not_isFeebleRep_of_nontrivial_of_not_two_not_three h2 h3 hφ

/-- `ChromaticAlg C S` is not qualitatively representable when `C` is nontrivial and
`2 ∉ S ∧ 3 ∉ S`. -/
theorem not_isQualitativelyRepresentable_of_nontrivial_of_not_two_not_three {C : Type u}
    [Nontrivial C] {S : Set ℕ} (h2 : 2 ∉ S) (h3 : 3 ∉ S) :
    ¬ RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) := by
  rw [RelationAlgebra.isQualitativelyRepresentable_iff]
  rintro ⟨V, φ, hφ⟩
  exact not_isQualRep_of_nontrivial_of_not_two_not_three h2 h3 hφ

end Impossibility

section InfiniteHelpers

private abbrev AllowedTriple (C : Type u) (S : Set ℕ) : Type u :=
  { t : C × C × C // ({t.1, t.2.1, t.2.2} : Set C).ncard ∈ S }

private def triColors {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) : Set C :=
  {(tri α).1.1, (tri α).1.2.1, (tri α).1.2.2}

private lemma ord_mk_toType_eq_typeLT (C : Type u) :
    Cardinal.ord #((#C).ord.ToType) = typeLT (#C).ord.ToType := by
  rw [Cardinal.mk_ord_toType, Ordinal.type_toType]

private lemma mk_Iio_lt_card {C : Type u} (α : (#C).ord.ToType) :
    #(Set.Iio α) < #C := by
  simpa only [Cardinal.mk_ord_toType] using
    Cardinal.mk_Iio_lt α (ord_mk_toType_eq_typeLT C)

private lemma mk_Iic_lt_card {C : Type u} [Infinite C] (α : (#C).ord.ToType) :
    #(Set.Iic α) < #C := by
  have hinf : ℵ₀ ≤ #((#C).ord.ToType) := by
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_le_mk C
  simpa only [Cardinal.mk_ord_toType] using
    Cardinal.mk_Iic_lt α (ord_mk_toType_eq_typeLT C) hinf

private lemma mk_triple_set_le {C : Type u} (a b c : C) :
    #({a, b, c} : Set C) ≤ (3 : Cardinal.{u}) := by
  let f : ULift.{u} (Fin 3) → ({a, b, c} : Set C) := fun i ↦
    match i.down with
    | 0 => ⟨a, by simp⟩
    | 1 => ⟨b, by simp⟩
    | 2 => ⟨c, by simp⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨ULift.up 0, rfl⟩
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 2, rfl⟩
  have hle := Cardinal.mk_le_of_surjective hsurj
  simpa using hle

private lemma mk_biUnion_Iic_triColors_lt {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) :
    #(⋃ β ∈ Set.Iic α, triColors tri β) < #C := by
  rw [Set.biUnion_eq_iUnion]
  have hsum : #(⋃ β : Set.Iic α, triColors tri β.1) ≤ #(Set.Iic α) * 3 := by
    refine Cardinal.mk_iUnion_le_sum_mk.trans ?_
    refine (Cardinal.sum_le_sum _ (fun _ ↦ (3 : Cardinal.{u})) fun β ↦ ?_).trans_eq
      (Cardinal.sum_const' _ _)
    exact mk_triple_set_le _ _ _
  refine hsum.trans_lt ?_
  exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk C) (mk_Iic_lt_card α)
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk C))

private lemma exists_two_distinct_from {C : Type u} [Infinite C] (c : C) :
    ∃ d : C, d ≠ c :=
  exists_ne c

private lemma exists_three_distinct_from {C : Type u} [Infinite C] (c : C) :
    ∃ d e : C, c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  obtain ⟨d, hdc⟩ := exists_ne c
  have hinf : (Set.univ \ ({c, d} : Set C)).Infinite := Set.infinite_univ.sdiff (by simp)
  obtain ⟨e, -, he⟩ := hinf.nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he
  exact ⟨d, e, hdc.symm, Ne.symm he.1, Ne.symm he.2⟩

private lemma card_allowedTriple_eq {C : Type u} [Infinite C] {S : Set ℕ}
    (hS : 2 ∈ S ∨ 3 ∈ S) :
    #(AllowedTriple C S) = #C := by
  refine le_antisymm ?_ ?_
  · refine (Cardinal.mk_subtype_le _).trans_eq ?_
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk C),
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk C)]
  · rcases hS with h2 | h3
    · let f : C → AllowedTriple C S := fun c ↦
        let d := (exists_two_distinct_from c).choose
        ⟨(c, c, d), by
          have hd : d ≠ c := (exists_two_distinct_from c).choose_spec
          have hcard : ({c, c, d} : Set C).ncard = 2 :=
            (ncard_triple_eq_two c c d).mpr (Or.inl ⟨rfl, hd.symm⟩)
          exact hcard ▸ h2⟩
      refine Cardinal.mk_le_of_injective (f := f) fun c₁ c₂ h ↦ ?_
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.1) h
    · let f : C → AllowedTriple C S := fun c ↦
        let d := (exists_three_distinct_from c).choose
        let e := (exists_three_distinct_from c).choose_spec.choose
        ⟨(c, d, e), by
          have hne := (exists_three_distinct_from c).choose_spec.choose_spec
          have hcard : ({c, d, e} : Set C).ncard = 3 :=
            (ncard_triple_eq_three c d e).mpr hne
          exact hcard ▸ h3⟩
      refine Cardinal.mk_le_of_injective (f := f) fun c₁ c₂ h ↦ ?_
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.1) h

private noncomputable def allowedTripleEquiv {C : Type u} [Infinite C] {S : Set ℕ}
    (hS : 2 ∈ S ∨ 3 ∈ S) :
    (#C).ord.ToType ≃ AllowedTriple C S :=
  Classical.choice <| Cardinal.eq.mp <| by
    rw [Cardinal.mk_ord_toType, card_allowedTriple_eq hS]

private def triColor {C : Type u} (t : C × C × C) (i j : Fin 3) : C :=
  match i.1, j.1 with
  | 0, 1 => t.1
  | 1, 0 => t.1
  | 1, 2 => t.2.1
  | 2, 1 => t.2.1
  | 0, 2 => t.2.2
  | 2, 0 => t.2.2
  | _, _ => t.1

private lemma triColor_symm {C : Type u} (t : C × C × C) (i j : Fin 3) :
    triColor t j i = triColor t i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma triColor_mem_triColors {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) (i j : Fin 3) :
    triColor (tri α).1 i j ∈ triColors tri α := by
  fin_cases i <;> fin_cases j <;> simp [triColor, triColors]

private lemma triColor_set_eq {C : Type u} (t : C × C × C) {i j k : Fin 3}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    ({triColor t i k, triColor t k j, triColor t i j} : Set C) = {t.1, t.2.1, t.2.2} := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (try contradiction) <;> ext x <;> simp [triColor] <;> tauto

private lemma isSurjectiveColoring_of_triangle_witness {V : Type v} {C : Type u} [Infinite C]
    {S : Set ℕ} (hS : 2 ∈ S ∨ 3 ∈ S) [Nonempty V] (c : SimpleGraph.TopEdgeLabeling V C)
    (hwit : ∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∃ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
        c.get x z hxz = a ∧ c.get z y hzy = b ∧ c.get x y hxy = d) :
    IsSurjectiveColoring c := by
  rw [isSurjectiveColoring_iff]
  refine ⟨‹Nonempty V›, fun a ↦ ?_⟩
  rcases hS with h2 | h3
  · obtain ⟨d, hdc⟩ := exists_two_distinct_from a
    have hcard : ({a, a, d} : Set C).ncard = 2 :=
      (ncard_triple_eq_two a a d).mpr (Or.inl ⟨rfl, hdc.symm⟩)
    obtain ⟨x, _, z, hxz, _, _, hget, _, _⟩ := hwit a a d (hcard ▸ h2)
    exact ⟨x, z, hxz, hget⟩
  · obtain ⟨b, d, hne⟩ := exists_three_distinct_from a
    have hcard : ({a, b, d} : Set C).ncard = 3 :=
      (ncard_triple_eq_three a b d).mpr hne
    obtain ⟨x, _, z, hxz, _, _, hget, _, _⟩ := hwit a b d (hcard ▸ h3)
    exact ⟨x, z, hxz, hget⟩

end InfiniteHelpers

section CaseTwo

private def forbiddenTwo {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → C) : Set C :=
  (⋃ β ∈ Set.Iic α, triColors tri β) ∪ Set.range (fun β : Set.Iio α ↦ prev β.1 β.2)

private lemma mk_forbiddenTwo_lt {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → C) :
    #(forbiddenTwo tri α prev) < #C := by
  refine (Cardinal.mk_union_le _ _).trans_lt ?_
  refine Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk C)
    (mk_biUnion_Iic_triColors_lt tri α) ?_
  exact Cardinal.mk_range_le.trans_lt (mk_Iio_lt_card α)

private lemma forbiddenTwo_compl_nonempty {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → C) :
    ((forbiddenTwo tri α prev)ᶜ : Set C).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  have hlt := mk_forbiddenTwo_lt tri α prev
  rw [h, Cardinal.mk_univ] at hlt
  exact hlt.false

private noncomputable def crossFunTwo {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) : (#C).ord.ToType → C :=
  WellFounded.fix wellFounded_lt fun α prev ↦
    Classical.choose (forbiddenTwo_compl_nonempty tri α prev)

private lemma crossFunTwo_notMem_forbidden {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) :
    crossFunTwo tri α ∉
      forbiddenTwo tri α (fun β _ ↦ crossFunTwo tri β) := by
  have hspec := Classical.choose_spec
    (forbiddenTwo_compl_nonempty tri α (fun β _ ↦ crossFunTwo tri β))
  have hfix : crossFunTwo tri α =
      Classical.choose (forbiddenTwo_compl_nonempty tri α (fun β _ ↦ crossFunTwo tri β)) :=
    WellFounded.fix_eq wellFounded_lt _ α
  rw [← hfix] at hspec
  exact hspec

private lemma crossFunTwo_notMem_triColors {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {α β : (#C).ord.ToType} (hβα : β ≤ α) :
    crossFunTwo tri α ∉ triColors tri β := by
  intro hmem
  apply crossFunTwo_notMem_forbidden tri α
  exact Or.inl (Set.mem_biUnion hβα hmem)

private lemma crossFunTwo_ne_of_lt {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {α β : (#C).ord.ToType} (hβα : β < α) :
    crossFunTwo tri α ≠ crossFunTwo tri β := by
  intro heq
  apply crossFunTwo_notMem_forbidden tri α
  exact Or.inr ⟨⟨β, hβα⟩, heq.symm⟩

private noncomputable def edgeColorTwo {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (g : (#C).ord.ToType → C)
    (u v : (#C).ord.ToType × Fin 3) : C :=
  if u.1 = v.1 then triColor (tri u.1).1 u.2 v.2 else g (max u.1 v.1)

private lemma edgeColorTwo_symm {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (g : (#C).ord.ToType → C)
    (u v : (#C).ord.ToType × Fin 3) :
    edgeColorTwo tri g v u = edgeColorTwo tri g u v := by
  unfold edgeColorTwo
  by_cases h : u.1 = v.1
  · simp [h, triColor_symm]
  · simp [h, Ne.symm h, max_comm]

/-- Transfinite complete-graph edge coloring on `(#C).ord.ToType × Fin 3` for infinite `C`
when `2 ∈ S`: each block `{α} × Fin 3` realizes the `α`-th allowed triple, and cross-block edges
between `{α}` and `{β}` receive a single fresh color `g (max α β)`. -/
noncomputable def infiniteColoringTwo {C : Type u} [Infinite C] (S : Set ℕ) (h2 : 2 ∈ S) :
    SimpleGraph.TopEdgeLabeling ((#C).ord.ToType × Fin 3) C :=
  let tri := allowedTripleEquiv (C := C) (S := S) (Or.inl h2)
  let g := crossFunTwo tri
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ edgeColorTwo tri g u v)
    (fun u v _ ↦ edgeColorTwo_symm tri g u v)

private lemma patternA_two {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {m : (#C).ord.ToType}
    {p q r : (#C).ord.ToType × Fin 3} (hp : p.1 = m) (hq : q.1 < m) (hr : r.1 < m) :
    edgeColorTwo tri (crossFunTwo tri) p q = crossFunTwo tri m ∧
      edgeColorTwo tri (crossFunTwo tri) p r = crossFunTwo tri m ∧
      edgeColorTwo tri (crossFunTwo tri) q r ≠ crossFunTwo tri m := by
  have hpq : p.1 ≠ q.1 := by rw [hp]; exact hq.ne'
  have hpr : p.1 ≠ r.1 := by rw [hp]; exact hr.ne'
  have hmpq : max p.1 q.1 = m := by rw [max_eq_left (hp ▸ hq.le), hp]
  have hmpr : max p.1 r.1 = m := by rw [max_eq_left (hp ▸ hr.le), hp]
  refine ⟨?_, ?_, ?_⟩
  · simp [edgeColorTwo, hpq, hmpq]
  · simp [edgeColorTwo, hpr, hmpr]
  · unfold edgeColorTwo
    split_ifs with hqr
    · exact fun heq ↦ crossFunTwo_notMem_triColors tri hq.le
        (heq ▸ triColor_mem_triColors tri q.1 q.2 r.2)
    · have hmax : max q.1 r.1 < m := max_lt hq hr
      exact (crossFunTwo_ne_of_lt tri hmax).symm

private lemma patternB_two {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {m : (#C).ord.ToType}
    {p q r : (#C).ord.ToType × Fin 3} (hp : p.1 = m) (hq : q.1 = m) (hr : r.1 < m) :
    edgeColorTwo tri (crossFunTwo tri) p r = crossFunTwo tri m ∧
      edgeColorTwo tri (crossFunTwo tri) q r = crossFunTwo tri m ∧
      edgeColorTwo tri (crossFunTwo tri) p q ≠ crossFunTwo tri m := by
  have hpr : p.1 ≠ r.1 := by rw [hp]; exact hr.ne'
  have hqr : q.1 ≠ r.1 := by rw [hq]; exact hr.ne'
  have hmpr : max p.1 r.1 = m := by rw [max_eq_left (hp ▸ hr.le), hp]
  have hmqr : max q.1 r.1 = m := by rw [max_eq_left (hq ▸ hr.le), hq]
  refine ⟨?_, ?_, ?_⟩
  · simp [edgeColorTwo, hpr, hmpr]
  · simp [edgeColorTwo, hqr, hmqr]
  · have hpq : p.1 = q.1 := hp.trans hq.symm
    simp only [edgeColorTwo, hpq, ↓reduceIte]
    have hmem : triColor (tri q.1).1 p.2 q.2 ∈ triColors tri m :=
      hq ▸ triColor_mem_triColors tri q.1 p.2 q.2
    exact fun heq ↦ crossFunTwo_notMem_triColors tri le_rfl (heq ▸ hmem)

/-- `infiniteColoringTwo S h2` is a qualitative `S`-coloring of `(#C).ord.ToType × Fin 3`. -/
theorem isQualColoring_infiniteColoringTwo {C : Type u} [Infinite C] {S : Set ℕ} (h2 : 2 ∈ S) :
    IsQualColoring S (infiniteColoringTwo (C := C) S h2) := by
  let tri := allowedTripleEquiv (C := C) (S := S) (Or.inl h2)
  have : Nonempty (#C).ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact (Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk C))).ne'
  have hwit : ∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∃ (x y z : (#C).ord.ToType × Fin 3) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
        (infiniteColoringTwo (C := C) S h2).get x z hxz = a ∧
        (infiniteColoringTwo (C := C) S h2).get z y hzy = b ∧
        (infiniteColoringTwo (C := C) S h2).get x y hxy = d := by
    intro a b d hS
    let α := tri.symm ⟨(a, b, d), hS⟩
    refine ⟨(α, 0), (α, 2), (α, 1), by simp, by simp, by simp, ?_, ?_, ?_⟩
    · dsimp only [infiniteColoringTwo]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorTwo]
      simp only [↓reduceIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.1) (tri.apply_symm_apply _)
    · dsimp only [infiniteColoringTwo]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorTwo]
      simp only [↓reduceIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.2.1) (tri.apply_symm_apply _)
    · dsimp only [infiniteColoringTwo]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorTwo]
      simp only [↓reduceIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.2.2) (tri.apply_symm_apply _)
  rw [isQualColoring_iff]
  refine ⟨isSurjectiveColoring_of_triangle_witness (C := C) (Or.inl h2) _ hwit, fun a b d ↦ ?_⟩
  refine ⟨fun hS ↦ hwit a b d hS, ?_⟩
  rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
  simp only [infiniteColoringTwo, SimpleGraph.EdgeLabeling.get_mk]
  change ({edgeColorTwo tri (crossFunTwo tri) x z, edgeColorTwo tri (crossFunTwo tri) z y,
    edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard ∈ S
  by_cases hsame : x.1 = z.1 ∧ z.1 = y.1
  · obtain ⟨hx1, hz1⟩ := hsame
    have hxy1 : x.1 = y.1 := hx1.trans hz1
    have hik : x.2 ≠ z.2 := fun h ↦ hxz (Prod.ext hx1 h)
    have hkj : z.2 ≠ y.2 := fun h ↦ hzy (Prod.ext hz1 h)
    have hij : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext hxy1 h)
    simp only [edgeColorTwo, hx1, hz1, ↓reduceIte]
    rw [triColor_set_eq (tri y.1).1 hik hkj hij]
    exact (tri y.1).2
  · let m := max x.1 (max z.1 y.1)
    have hxm : x.1 ≤ m := le_max_left _ _
    have hzm : z.1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hym : y.1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    rcases eq_or_lt_of_le hxm with hxm_eq | hxm_lt <;>
      rcases eq_or_lt_of_le hzm with hzm_eq | hzm_lt <;>
      rcases eq_or_lt_of_le hym with hym_eq | hym_lt
    · exact False.elim (hsame ⟨hxm_eq.trans hzm_eq.symm, hzm_eq.trans hym_eq.symm⟩)
    · obtain ⟨h1, h2', h3⟩ := patternB_two tri hxm_eq hzm_eq hym_lt
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inr (Or.inr ⟨h2'.trans h1.symm, fun heq ↦ h3 (heq.trans h2')⟩))
      exact hcard ▸ h2
    · obtain ⟨h1, h2', h3⟩ := patternB_two tri hxm_eq hym_eq hzm_lt
      rw [edgeColorTwo_symm] at h2'
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inl ⟨h1.trans h2'.symm, fun heq ↦ h3 (heq.symm.trans h2')⟩)
      exact hcard ▸ h2
    · obtain ⟨h1, h2', h3⟩ := patternA_two tri hxm_eq hzm_lt hym_lt
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inr (Or.inl ⟨h1.trans h2'.symm, fun heq ↦ h3 (heq.symm.trans h1)⟩))
      exact hcard ▸ h2
    · obtain ⟨h1, h2', h3⟩ := patternB_two tri hzm_eq hym_eq hxm_lt
      rw [edgeColorTwo_symm] at h1 h2'
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inr (Or.inl ⟨h1.trans h2'.symm, fun heq ↦ h3 (heq.symm.trans h1)⟩))
      exact hcard ▸ h2
    · obtain ⟨h1, h2', h3⟩ := patternA_two tri hzm_eq hxm_lt hym_lt
      rw [edgeColorTwo_symm] at h1
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inl ⟨h1.trans h2'.symm, fun heq ↦ h3 (heq.symm.trans h2')⟩)
      exact hcard ▸ h2
    · obtain ⟨h1, h2', h3⟩ := patternA_two tri hym_eq hxm_lt hzm_lt
      rw [edgeColorTwo_symm] at h1 h2'
      have hcard : ({edgeColorTwo tri (crossFunTwo tri) x z,
          edgeColorTwo tri (crossFunTwo tri) z y,
          edgeColorTwo tri (crossFunTwo tri) x y} : Set C).ncard = 2 :=
        (ncard_triple_eq_two _ _ _).mpr
          (Or.inr (Or.inr ⟨h2'.trans h1.symm, fun heq ↦ h3 (heq.trans h2')⟩))
      exact hcard ▸ h2
    · have hmax_lt : m < m := max_lt hxm_lt (max_lt hzm_lt hym_lt)
      exact False.elim (lt_irrefl m hmax_lt)

end CaseTwo

section CaseThree

private lemma mk_Iio_prod_fin3_lt {C : Type u} [Infinite C] (α : (#C).ord.ToType) :
    #(Set.Iio α × Fin 3 × Fin 3) < #C := by
  have hprod : #(Set.Iio α × Fin 3 × Fin 3) = #(Set.Iio α) * ((3 * 3 : ℕ) : Cardinal.{u}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_fintype (Fin 3 × Fin 3),
      Fintype.card_prod, Fintype.card_fin, Cardinal.lift_natCast]
  rw [hprod]
  exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk C) (mk_Iio_lt_card α)
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk C))

private def forbiddenThree {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → (Set.Iio β × Fin 3 × Fin 3) → C) : Set C :=
  (⋃ β ∈ Set.Iic α, triColors tri β) ∪
    (⋃ β : Set.Iio α, Set.range (prev β.1 β.2))

private lemma mk_forbiddenThree_lt {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → (Set.Iio β × Fin 3 × Fin 3) → C) :
    #(forbiddenThree tri α prev) < #C := by
  refine (Cardinal.mk_union_le _ _).trans_lt ?_
  refine Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk C)
    (mk_biUnion_Iic_triColors_lt tri α) ?_
  have hsum : #(⋃ β : Set.Iio α, Set.range (prev β.1 β.2)) ≤
      #(Set.Iio α) * #(Set.Iio α × Fin 3 × Fin 3) := by
    refine Cardinal.mk_iUnion_le_sum_mk.trans ?_
    refine (Cardinal.sum_le_sum _ (fun _ ↦ #(Set.Iio α × Fin 3 × Fin 3)) fun β ↦ ?_).trans_eq
      (Cardinal.sum_const' _ _)
    have hsub : Set.Iio β.1 ⊆ Set.Iio α := Set.Iio_subset_Iio (le_of_lt β.2)
    let f : (↥(Set.Iio β.1) × Fin 3 × Fin 3) → (↥(Set.Iio α) × Fin 3 × Fin 3) :=
      fun p ↦ (⟨p.1.1, hsub p.1.2⟩, p.2)
    refine Cardinal.mk_range_le.trans (Cardinal.mk_le_of_injective (f := f) ?_)
    rintro ⟨⟨x₁, hx₁⟩, i₁, j₁⟩ ⟨⟨x₂, hx₂⟩, i₂, j₂⟩ h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  refine hsum.trans_lt ?_
  exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk C) (mk_Iio_lt_card α)
    (mk_Iio_prod_fin3_lt α)

private lemma exists_embedding_compl_forbiddenThree {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (prev : ∀ β : (#C).ord.ToType, β < α → (Set.Iio β × Fin 3 × Fin 3) → C) :
    Nonempty ((Set.Iio α × Fin 3 × Fin 3) ↪ ↑(forbiddenThree tri α prev)ᶜ) := by
  rw [← Cardinal.le_def]
  rw [Cardinal.mk_compl_of_infinite _ (mk_forbiddenThree_lt tri α prev)]
  exact (mk_Iio_prod_fin3_lt α).le

private noncomputable def crossFunThree {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) :
    ∀ α : (#C).ord.ToType, (Set.Iio α × Fin 3 × Fin 3) → C :=
  WellFounded.fix wellFounded_lt fun α prev ↦
    fun p ↦ (Classical.choice (exists_embedding_compl_forbiddenThree tri α prev) p).1

private lemma crossFunThree_eq {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) :
    crossFunThree tri α =
      fun p ↦ (Classical.choice (exists_embedding_compl_forbiddenThree tri α
        (fun β _ ↦ crossFunThree tri β)) p).1 :=
  WellFounded.fix_eq wellFounded_lt _ α

private lemma crossFunThree_injective {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType) :
    Function.Injective (crossFunThree tri α) := by
  rw [crossFunThree_eq]
  exact Subtype.val_injective.comp
    (Classical.choice (exists_embedding_compl_forbiddenThree tri α _)).injective

private lemma crossFunThree_notMem_forbidden {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) (α : (#C).ord.ToType)
    (p : Set.Iio α × Fin 3 × Fin 3) :
    crossFunThree tri α p ∉
      forbiddenThree tri α (fun β _ ↦ crossFunThree tri β) := by
  rw [crossFunThree_eq]
  exact ((Classical.choice (exists_embedding_compl_forbiddenThree tri α _)) p).2

private lemma crossFunThree_notMem_triColors {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {α β : (#C).ord.ToType} (hβα : β ≤ α)
    (p : Set.Iio α × Fin 3 × Fin 3) :
    crossFunThree tri α p ∉ triColors tri β := by
  intro hmem
  apply crossFunThree_notMem_forbidden tri α p
  exact Or.inl (Set.mem_biUnion hβα hmem)

private lemma crossFunThree_ne_of_lt {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {α β : (#C).ord.ToType} (hβα : β < α)
    (p : Set.Iio α × Fin 3 × Fin 3) (q : Set.Iio β × Fin 3 × Fin 3) :
    crossFunThree tri α p ≠ crossFunThree tri β q := by
  intro heq
  apply crossFunThree_notMem_forbidden tri α p
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, q, heq.symm⟩)

private noncomputable def edgeColorThree {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S)
    (h : ∀ α : (#C).ord.ToType, (Set.Iio α × Fin 3 × Fin 3) → C)
    (u v : (#C).ord.ToType × Fin 3) : C :=
  if hlt : v.1 < u.1 then
    h u.1 (⟨v.1, hlt⟩, v.2, u.2)
  else if hgt : u.1 < v.1 then
    h v.1 (⟨u.1, hgt⟩, u.2, v.2)
  else
    triColor (tri u.1).1 u.2 v.2

private lemma edgeColorThree_symm {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S)
    (h : ∀ α : (#C).ord.ToType, (Set.Iio α × Fin 3 × Fin 3) → C)
    (u v : (#C).ord.ToType × Fin 3) :
    edgeColorThree tri h v u = edgeColorThree tri h u v := by
  unfold edgeColorThree
  rcases lt_trichotomy u.1 v.1 with huv | heq | hvu
  · simp [huv, lt_asymm huv]
  · simp [heq, triColor_symm]
  · simp [hvu, lt_asymm hvu]

/-- Transfinite complete-graph edge coloring on `(#C).ord.ToType × Fin 3` for infinite `C`
when `3 ∈ S`: each block `{α} × Fin 3` realizes the `α`-th allowed triple, and cross-block edges
incident to `{α}` from earlier blocks `{β}` (`β < α`) receive pairwise distinct fresh colors. -/
noncomputable def infiniteColoringThree {C : Type u} [Infinite C] (S : Set ℕ) (h3 : 3 ∈ S) :
    SimpleGraph.TopEdgeLabeling ((#C).ord.ToType × Fin 3) C :=
  let tri := allowedTripleEquiv (C := C) (S := S) (Or.inr h3)
  let h := crossFunThree tri
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ edgeColorThree tri h u v)
    (fun u v _ ↦ edgeColorThree_symm tri h u v)

private lemma edgeColorThree_lt {C : Type u} {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S)
    (h : ∀ α : (#C).ord.ToType, (Set.Iio α × Fin 3 × Fin 3) → C)
    {p q : (#C).ord.ToType × Fin 3} (hq : q.1 < p.1) :
    edgeColorThree tri h p q = h p.1 (⟨q.1, hq⟩, q.2, p.2) := by
  simp [edgeColorThree, hq]

private lemma patternA_three {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {m : (#C).ord.ToType}
    {p q r : (#C).ord.ToType × Fin 3} (hp : p.1 = m) (hq : q.1 < m) (hr : r.1 < m)
    (hqr : q ≠ r) :
    edgeColorThree tri (crossFunThree tri) p q ≠ edgeColorThree tri (crossFunThree tri) p r ∧
      edgeColorThree tri (crossFunThree tri) p q ≠ edgeColorThree tri (crossFunThree tri) q r ∧
      edgeColorThree tri (crossFunThree tri) p r ≠ edgeColorThree tri (crossFunThree tri) q r := by
  rcases p with ⟨p1, p2⟩
  dsimp only at hp
  subst hp
  rw [edgeColorThree_lt tri _ hq, edgeColorThree_lt tri _ hr]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have harg := crossFunThree_injective tri p1 heq
    simp only [Prod.mk.injEq] at harg
    exact hqr (Prod.ext (congrArg Subtype.val harg.1) harg.2.1)
  · intro heq
    unfold edgeColorThree at heq
    split_ifs at heq with h1 h2
    · exact crossFunThree_ne_of_lt tri hq _ _ heq
    · exact crossFunThree_ne_of_lt tri hr _ _ heq
    · exact crossFunThree_notMem_triColors tri hq.le _
        (heq.symm ▸ triColor_mem_triColors tri q.1 q.2 r.2)
  · intro heq
    unfold edgeColorThree at heq
    split_ifs at heq with h1 h2
    · exact crossFunThree_ne_of_lt tri hq _ _ heq
    · exact crossFunThree_ne_of_lt tri hr _ _ heq
    · exact crossFunThree_notMem_triColors tri hq.le _
        (heq.symm ▸ triColor_mem_triColors tri q.1 q.2 r.2)

private lemma patternB_three {C : Type u} [Infinite C] {S : Set ℕ}
    (tri : (#C).ord.ToType ≃ AllowedTriple C S) {m : (#C).ord.ToType}
    {p q r : (#C).ord.ToType × Fin 3} (hp : p.1 = m) (hq : q.1 = m) (hr : r.1 < m)
    (hpq : p ≠ q) :
    edgeColorThree tri (crossFunThree tri) p r ≠ edgeColorThree tri (crossFunThree tri) q r ∧
      edgeColorThree tri (crossFunThree tri) p r ≠ edgeColorThree tri (crossFunThree tri) p q ∧
      edgeColorThree tri (crossFunThree tri) q r ≠ edgeColorThree tri (crossFunThree tri) p q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  dsimp only at hp hq
  subst p1
  subst q1
  have hp2q2 : p2 ≠ q2 := fun h ↦ hpq (Prod.ext rfl h)
  rw [edgeColorThree_lt tri _ hr, edgeColorThree_lt tri _ hr]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have harg := crossFunThree_injective tri m heq
    simp only [Prod.mk.injEq] at harg
    exact hp2q2 harg.2.2
  · intro heq
    simp only [edgeColorThree, lt_self_iff_false, ↓reduceDIte] at heq
    exact crossFunThree_notMem_triColors tri le_rfl _
      (heq.symm ▸ triColor_mem_triColors tri m p2 q2)
  · intro heq
    simp only [edgeColorThree, lt_self_iff_false, ↓reduceDIte] at heq
    exact crossFunThree_notMem_triColors tri le_rfl _
      (heq.symm ▸ triColor_mem_triColors tri m p2 q2)

/-- `infiniteColoringThree S h3` is a qualitative `S`-coloring of `(#C).ord.ToType × Fin 3`. -/
theorem isQualColoring_infiniteColoringThree {C : Type u} [Infinite C] {S : Set ℕ} (h3 : 3 ∈ S) :
    IsQualColoring S (infiniteColoringThree (C := C) S h3) := by
  let tri := allowedTripleEquiv (C := C) (S := S) (Or.inr h3)
  have : Nonempty (#C).ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact (Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk C))).ne'
  have hwit : ∀ a b d : C, ({a, b, d} : Set C).ncard ∈ S →
      ∃ (x y z : (#C).ord.ToType × Fin 3) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
        (infiniteColoringThree (C := C) S h3).get x z hxz = a ∧
        (infiniteColoringThree (C := C) S h3).get z y hzy = b ∧
        (infiniteColoringThree (C := C) S h3).get x y hxy = d := by
    intro a b d hS
    let α := tri.symm ⟨(a, b, d), hS⟩
    refine ⟨(α, 0), (α, 2), (α, 1), by simp, by simp, by simp, ?_, ?_, ?_⟩
    · dsimp only [infiniteColoringThree]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorThree]
      simp only [lt_self_iff_false, ↓reduceDIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.1) (tri.apply_symm_apply _)
    · dsimp only [infiniteColoringThree]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorThree]
      simp only [lt_self_iff_false, ↓reduceDIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.2.1) (tri.apply_symm_apply _)
    · dsimp only [infiniteColoringThree]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      dsimp only [edgeColorThree]
      simp only [lt_self_iff_false, ↓reduceDIte]
      exact congrArg (fun t : AllowedTriple C S ↦ t.1.2.2) (tri.apply_symm_apply _)
  rw [isQualColoring_iff]
  refine ⟨isSurjectiveColoring_of_triangle_witness (C := C) (Or.inr h3) _ hwit, fun a b d ↦ ?_⟩
  refine ⟨fun hS ↦ hwit a b d hS, ?_⟩
  rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
  simp only [infiniteColoringThree, SimpleGraph.EdgeLabeling.get_mk]
  change ({edgeColorThree tri (crossFunThree tri) x z, edgeColorThree tri (crossFunThree tri) z y,
    edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard ∈ S
  by_cases hsame : x.1 = z.1 ∧ z.1 = y.1
  · obtain ⟨hx1, hz1⟩ := hsame
    have hxy1 : x.1 = y.1 := hx1.trans hz1
    have hik : x.2 ≠ z.2 := fun h ↦ hxz (Prod.ext hx1 h)
    have hkj : z.2 ≠ y.2 := fun h ↦ hzy (Prod.ext hz1 h)
    have hij : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext hxy1 h)
    simp only [edgeColorThree, hx1, hz1, lt_self_iff_false, ↓reduceDIte]
    rw [triColor_set_eq (tri y.1).1 hik hkj hij]
    exact (tri y.1).2
  · let m := max x.1 (max z.1 y.1)
    have hxm : x.1 ≤ m := le_max_left _ _
    have hzm : z.1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hym : y.1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    rcases eq_or_lt_of_le hxm with hxm_eq | hxm_lt <;>
      rcases eq_or_lt_of_le hzm with hzm_eq | hzm_lt <;>
      rcases eq_or_lt_of_le hym with hym_eq | hym_lt
    · exact False.elim (hsame ⟨hxm_eq.trans hzm_eq.symm, hzm_eq.trans hym_eq.symm⟩)
    · obtain ⟨h1, h2', h3'⟩ := patternB_three tri hxm_eq hzm_eq hym_lt hxz
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h3'.symm, h2'.symm, h1.symm⟩
      exact hcard ▸ h3
    · obtain ⟨h1, h2', h3'⟩ := patternB_three tri hxm_eq hym_eq hzm_lt hxy
      rw [edgeColorThree_symm (u := z) (v := y)] at h1 h3'
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h1, h2', h3'⟩
      exact hcard ▸ h3
    · obtain ⟨h1, h2', h3'⟩ := patternA_three tri hxm_eq hzm_lt hym_lt hzy
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h2', h1, h3'.symm⟩
      exact hcard ▸ h3
    · obtain ⟨h1, h2', h3'⟩ := patternB_three tri hzm_eq hym_eq hxm_lt hzy
      rw [edgeColorThree_symm (u := x) (v := z)] at h1 h2'
      rw [edgeColorThree_symm (u := x) (v := y)] at h1 h3'
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h2', h1, h3'.symm⟩
      exact hcard ▸ h3
    · obtain ⟨h1, h2', h3'⟩ := patternA_three tri hzm_eq hxm_lt hym_lt hxy
      rw [edgeColorThree_symm (u := x) (v := z)] at h1 h2'
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h1, h2', h3'⟩
      exact hcard ▸ h3
    · obtain ⟨h1, h2', h3'⟩ := patternA_three tri hym_eq hxm_lt hzm_lt hxz
      rw [edgeColorThree_symm (u := x) (v := y)] at h1 h2'
      rw [edgeColorThree_symm (u := z) (v := y)] at h1 h3'
      have hcard : ({edgeColorThree tri (crossFunThree tri) x z,
          edgeColorThree tri (crossFunThree tri) z y,
          edgeColorThree tri (crossFunThree tri) x y} : Set C).ncard = 3 :=
        (ncard_triple_eq_three _ _ _).mpr ⟨h3'.symm, h2'.symm, h1.symm⟩
      exact hcard ▸ h3
    · have hmax_lt : m < m := max_lt hxm_lt (max_lt hzm_lt hym_lt)
      exact False.elim (lt_irrefl m hmax_lt)

end CaseThree

section MainTheorem

private lemma mem_inter_two_three_nonempty_iff (S : Set ℕ) :
    (S ∩ ({2, 3} : Set ℕ)).Nonempty ↔ 2 ∈ S ∨ 3 ∈ S := by
  constructor
  · rintro ⟨n, hnS, h23⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h23
    rcases h23 with rfl | rfl
    · exact Or.inl hnS
    · exact Or.inr hnS
  · rintro (h2 | h3)
    · exact ⟨2, h2, by simp⟩
    · exact ⟨3, h3, by simp⟩

/-- Constructive qualitative representability for any infinite color type `C : Type u` when
`2 ∈ S ∨ 3 ∈ S`. -/
theorem isQualitativelyRepresentable_of_infinite {C : Type u} [Infinite C] {S : Set ℕ}
    (hS : 2 ∈ S ∨ 3 ∈ S) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) := by
  rw [RelationAlgebra.isQualitativelyRepresentable_iff]
  rcases hS with h2 | h3
  · exact ⟨(#C).ord.ToType × Fin 3, coloringRep (infiniteColoringTwo (C := C) S h2),
      (coloringRep_isQualRep_iff (infiniteColoringTwo (C := C) S h2)).mpr
        (isQualColoring_infiniteColoringTwo h2)⟩
  · exact ⟨(#C).ord.ToType × Fin 3, coloringRep (infiniteColoringThree (C := C) S h3),
      (coloringRep_isQualRep_iff (infiniteColoringThree (C := C) S h3)).mpr
        (isQualColoring_infiniteColoringThree h3)⟩

/-- Theorem `thm:uncountable` for any infinite proper color type `C : Type u`:
`ChromaticAlg C S` is qualitatively representable if and only if `S ∩ {2, 3}` is nonempty. -/
theorem isQualitativelyRepresentable_infinite_iff {C : Type u} [Infinite C] (S : Set ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) ↔
      (S ∩ ({2, 3} : Set ℕ)).Nonempty := by
  rw [mem_inter_two_three_nonempty_iff]
  constructor
  · intro hrep
    by_contra hnot
    rw [not_or] at hnot
    exact not_isQualitativelyRepresentable_of_nontrivial_of_not_two_not_three
      hnot.1 hnot.2 hrep
  · exact isQualitativelyRepresentable_of_infinite

/-- Theorem `thm:uncountable` stated directly for any infinite cardinal `κ : Cardinal.{u}` and
color type `C : Type u` of cardinality `#C = κ`. -/
theorem isQualitativelyRepresentable_cardinal_iff {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {C : Type u} (hC : #C = κ) (S : Set ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C S) ↔
      (S ∩ ({2, 3} : Set ℕ)).Nonempty := by
  exact @isQualitativelyRepresentable_infinite_iff C
    (Cardinal.aleph0_le_mk_iff.mp (hC.symm ▸ hκ)) S

/-- Theorem `thm:uncountable` on the canonical type `κ.ord.ToType` for any infinite cardinal
`κ ≥ ℵ₀`. -/
theorem isQualitativelyRepresentable_ord_toType_iff {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (S : Set ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg κ.ord.ToType S) ↔
      (S ∩ ({2, 3} : Set ℕ)).Nonempty :=
  isQualitativelyRepresentable_cardinal_iff hκ (Cardinal.mk_ord_toType κ) S

/-- Feeble representability characterization for any infinite proper color type `C : Type u`:
`ChromaticAlg C S` is feebly representable if and only if `S ∩ {2, 3}` is nonempty. -/
theorem isFeeblyRepresentable_infinite_iff {C : Type u} [Infinite C] (S : Set ℕ) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C S) ↔
      (S ∩ ({2, 3} : Set ℕ)).Nonempty := by
  rw [mem_inter_two_three_nonempty_iff]
  constructor
  · intro hrep
    by_contra hnot
    rw [not_or] at hnot
    exact not_isFeeblyRepresentable_of_nontrivial_of_not_two_not_three
      hnot.1 hnot.2 hrep
  · intro hS
    obtain ⟨V, φ, hφ⟩ := (RelationAlgebra.isQualitativelyRepresentable_iff).mp
      (isQualitativelyRepresentable_of_infinite (C := C) hS)
    exact (RelationAlgebra.isFeeblyRepresentable_iff).mpr ⟨V, φ, hφ.isFeebleRep⟩

end MainTheorem

section StrongInfiniteImpossibility

/-- Section 9 prose (`main.tex` L1580–1582): for any infinite color type `C` and any
`S ∈ {∅, {1}, {2}, {3}}`, `ChromaticAlg C S` admits no strong representation. -/
theorem not_isStronglyRepresentable_infinite_of_mem {C : Type u} [Infinite C] {S : Set ℕ}
    (hS : S = ∅ ∨ S = {1} ∨ S = {2} ∨ S = {3}) :
    ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) := by
  rcases hS with rfl | rfl | rfl | rfl
  · intro h
    exact not_isQualitativelyRepresentable_of_nontrivial_of_not_two_not_three
      (C := C) (S := ∅) (by simp) (by simp)
      (isQualitativelyRepresentable_of_isStronglyRepresentable h)
  · intro h
    exact not_isQualitativelyRepresentable_of_nontrivial_of_not_two_not_three
      (C := C) (S := {1}) (by decide) (by decide)
      (isQualitativelyRepresentable_of_isStronglyRepresentable h)
  · obtain ⟨c₀, c₁, c₂, h01, h02, h12⟩ : ∃ c₀ c₁ c₂ : C, c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ := by
      let c₀ : C := Infinite.natEmbedding C 0
      let c₁ : C := Infinite.natEmbedding C 1
      let c₂ : C := Infinite.natEmbedding C 2
      exact ⟨c₀, c₁, c₂,
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide)⟩
    exact not_isStronglyRepresentable_dichromatic_of_three_colors h01 h02 h12
  · obtain ⟨c₀, c₁, c₂, c₃, h01, h02, h03, h12, h13, h23⟩ :
        ∃ c₀ c₁ c₂ c₃ : C,
          c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
      let c₀ : C := Infinite.natEmbedding C 0
      let c₁ : C := Infinite.natEmbedding C 1
      let c₂ : C := Infinite.natEmbedding C 2
      let c₃ : C := Infinite.natEmbedding C 3
      exact ⟨c₀, c₁, c₂, c₃,
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide),
        (Infinite.natEmbedding C).injective.ne (by decide)⟩
    exact not_isStronglyRepresentable_trichromatic_of_four_colors h01 h02 h03 h12 h13 h23

/-- Cardinal-indexed form of Section 9 strong non-representability (`main.tex` L1580–1582). -/
theorem not_isStronglyRepresentable_cardinal_of_mem {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {C : Type u} (hC : #C = κ) {S : Set ℕ} (hS : S = ∅ ∨ S = {1} ∨ S = {2} ∨ S = {3}) :
    ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C S) :=
  @not_isStronglyRepresentable_infinite_of_mem C
    (Cardinal.aleph0_le_mk_iff.mp (hC.symm ▸ hκ)) S hS

end StrongInfiniteImpossibility

end

end Papers.arxiv_2201_03098
