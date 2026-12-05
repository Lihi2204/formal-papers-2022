module

public import Papers.arxiv_2208_02120.Defs
public import Papers.arxiv_2208_02120.ClassicalPresentation
public import Papers.arxiv_2208_02120.LongestRelations
public import Papers.arxiv_2208_02120.WellDefinedHom
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v1, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Main Presentation Theorem, Box-Relation Count, and Examples

This module formalizes the main presentation theorem, box-relation count, Remark 3.12
(`\ref{01 of 08 july 2022}`), and the explicit `PB_{A_4}` example from Sections 1.1 and 3.2 of
Caroline Namanya, *Pure braid group presentations via longest elements* (`arXiv:2208.02120v1`):

1. **Main Presentation Theorem (`Theorem \ref{Feb 2022}` / `Theorem \ref{02 02 2022}`)**:
   `newPresEquiv n : NewPresGroup n ≃* pureSubgroup (n + 1)` via `newPresToPure n` and bijectivity
   of `phiHom n : ClassicalGroup n →* NewPresGroup n`.
2. **Box-Relation Count**:
   `card_boxTuple n : Fintype.card (BoxTuple n) = Nat.choose (n + 2) 5`.
3. **Remark (`\ref{01 of 08 july 2022}`) and Example `PB_{A_4}`**:
   - Explicit `A_8` compatible box (`[1, 4]` and `[6, 8]`, cardinality `12`) and distance-2
     endpoints `{67, 68, 69}`.
   - Explicit 10-generator presentation `A4PresGroup` with the 6 box relations, exact unordered
     commuting-pair count `30` (and `≠ 29`), and isomorphism
     `a4PresEquiv : A4PresGroup ≃* pureSubgroup 5`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2208_02120

open TauCeti TauCeti.BraidGroup

section MainPresentationTheorem

public section

/-- Canonical group homomorphism from `NewPresGroup n` into `pureSubgroup (n + 1)` sending each
connected subgraph `A` to the squared longest element `A.fullTwist`. -/
def newPresToPure (n : ℕ) : NewPresGroup n →* pureSubgroup (n + 1) :=
  NewPresGroup.lift
    (fun A ↦ ⟨A.fullTwist, A.fullTwist_mem_pureSubgroup⟩)
    (fun A B h ↦ Subtype.ext <| by
      rcases h with hdist | hsub
      · exact (A.fullTwist_comm_of_dist hdist).eq
      · exact (A.fullTwist_comm_of_sub hsub).eq)
    (fun A B C h ↦ Subtype.ext <| by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using A.fullTwist_box_rel h)

theorem newPresToPure_def (n : ℕ) :
    newPresToPure n =
      NewPresGroup.lift
        (fun A ↦ ⟨A.fullTwist, A.fullTwist_mem_pureSubgroup⟩)
        (fun A B h ↦ Subtype.ext <| by
          rcases h with hdist | hsub
          · exact (A.fullTwist_comm_of_dist hdist).eq
          · exact (A.fullTwist_comm_of_sub hsub).eq)
        (fun A B C h ↦ Subtype.ext <| by
          simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
            A.fullTwist_box_rel h) :=
  (rfl)

@[simp]
theorem newPresToPure_of (n : ℕ) (A : ConnSubgraph n) :
    newPresToPure n (PresentedGroup.of A) = ⟨A.fullTwist, A.fullTwist_mem_pureSubgroup⟩ := by
  rw [newPresToPure_def, NewPresGroup.lift_of]

/-- Image of the boundary-safe generator `newGen n i j` under `newPresToPure n` in
`BraidGroup (n + 1)` equals `subFullTwist n i j`. -/
theorem coe_newPresToPure_newGen (n i j : ℕ) :
    (newPresToPure n (newGen n i j) : BraidGroup (n + 1)) = subFullTwist n i j := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · rw [newGen_eq_of h.1 h.2.1 h.2.2, newPresToPure_of]
    exact ConnSubgraph.fullTwist_def _
  · rw [newGen_of_not h, map_one, OneMemClass.coe_one]
    have hcases : i = 0 ∨ j < i ∨ n < j := by omega
    rcases hcases with rfl | hlt | hgt
    · rw [subFullTwist_zero_left]
    · rw [subFullTwist_of_lt hlt]
    · rw [subFullTwist_of_gt hgt]

/-- The triangle `ClassicalGroup n → NewPresGroup n → pureSubgroup (n + 1)` commutes with the
classical isomorphism `classicalToPure n`. -/
theorem newPresToPure_comp_phiHom (n : ℕ) :
    (newPresToPure n).comp (phiHom n) = classicalToPure n := by
  apply ClassicalGroup.hom_ext
  intro i j h1 h2 h3
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, phiHom_classicalGen h1 h2 h3, classicalToPure_classicalGen,
    map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, coe_newPresToPure_newGen]
  exact (artinPureGen_eq_subFullTwist h1 h2 h3).symm

/-- Injectivity of `phiHom n : ClassicalGroup n →* NewPresGroup n`. -/
theorem phiHom_injective (n : ℕ) : Function.Injective (phiHom n) := by
  have hcomp : Function.Injective ((newPresToPure n).comp (phiHom n)) := by
    rw [newPresToPure_comp_phiHom, ← classicalEquiv_toMonoidHom]
    exact (classicalEquiv n).injective
  intro a b hab
  exact hcomp (by simp only [MonoidHom.comp_apply, hab])

private lemma newGen_mem_range_phiHom (n : ℕ) :
    ∀ d i j : ℕ, j - i = d → 1 ≤ i → i ≤ j → j ≤ n → newGen n i j ∈ (phiHom n).range := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd h1 h2 h3
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · refine ⟨classicalGen n i (i + 1), ?_⟩
      rw [phiHom_classicalGen h1 (Nat.lt_succ_self i) (by omega),
        show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega,
        newGen_of_gt (by omega : i - 1 < i), newGen_of_gt (by omega : i - 1 < i + 1),
        newGen_of_gt (Nat.lt_succ_self i)]
      group
    · have h1_mem : newGen n i (j - 1) ∈ (phiHom n).range :=
        ih (j - 1 - i) (by omega) i (j - 1) rfl h1 (by omega) (by omega)
      have h3_mem : newGen n (i + 1) j ∈ (phiHom n).range :=
        ih (j - (i + 1)) (by omega) (i + 1) j rfl (by omega) hlt h3
      have h2_mem : newGen n (i + 1) (j - 1) ∈ (phiHom n).range := by
        by_cases hmid : i + 1 ≤ j - 1
        · exact ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl (by omega) hmid (by omega)
        · rw [newGen_of_gt (by omega)]
          exact (phiHom n).range.one_mem
      rcases h1_mem with ⟨g1, hg1⟩
      rcases h2_mem with ⟨g2, hg2⟩
      rcases h3_mem with ⟨g3, hg3⟩
      refine ⟨g1 * classicalGen n i (j + 1) * g3 * g2⁻¹, ?_⟩
      simp only [map_mul, map_inv, hg1, hg2, hg3,
        phiHom_classicalGen h1 (by omega : i < j + 1) (by omega : j + 1 ≤ n + 1),
        show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j by omega]
      group

/-- Surjectivity of `phiHom n : ClassicalGroup n →* NewPresGroup n`. -/
theorem phiHom_surjective (n : ℕ) : Function.Surjective (phiHom n) := by
  intro y
  have hy : y ∈ (phiHom n).range := by
    induction y using NewPresGroup.induction_on with
    | h_gen A =>
      rw [← newGen_eq_of A.one_le_lo A.lo_le_hi A.hi_le_n]
      exact newGen_mem_range_phiHom n (A.hi - A.lo) A.lo A.hi rfl
        A.one_le_lo A.lo_le_hi A.hi_le_n
    | h_one => exact (phiHom n).range.one_mem
    | h_mul a b ha hb => exact (phiHom n).range.mul_mem ha hb
    | h_inv a ha => exact (phiHom n).range.inv_mem ha
  exact hy

/-- Group isomorphism `ClassicalGroup n ≃* NewPresGroup n` induced by `phiHom n`. -/
noncomputable def phiEquiv (n : ℕ) : ClassicalGroup n ≃* NewPresGroup n :=
  MulEquiv.ofBijective (phiHom n) ⟨phiHom_injective n, phiHom_surjective n⟩

@[simp]
theorem phiEquiv_apply (n : ℕ) (x : ClassicalGroup n) : phiEquiv n x = phiHom n x :=
  (rfl)

/-- Bijectivity of `newPresToPure n : NewPresGroup n →* pureSubgroup (n + 1)`. -/
theorem newPresToPure_bijective (n : ℕ) : Function.Bijective (newPresToPure n) := by
  have hbij : Function.Bijective ((newPresToPure n).comp (phiHom n)) := by
    rw [newPresToPure_comp_phiHom, ← classicalEquiv_toMonoidHom]
    exact (classicalEquiv n).bijective
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases phiHom_surjective n x with ⟨a, rfl⟩
    rcases phiHom_surjective n y with ⟨b, rfl⟩
    have hab : a = b := hbij.1 (by simpa only [MonoidHom.comp_apply] using hxy)
    rw [hab]
  · intro z
    rcases hbij.2 z with ⟨a, ha⟩
    exact ⟨phiHom n a, ha⟩

/-- Main presentation isomorphism between the connected-subgraph presentation `NewPresGroup n`
and the pure braid group `pureSubgroup (n + 1)`. -/
noncomputable def newPresEquiv (n : ℕ) : NewPresGroup n ≃* pureSubgroup (n + 1) :=
  MulEquiv.ofBijective (newPresToPure n) (newPresToPure_bijective n)

@[simp]
theorem newPresEquiv_apply (n : ℕ) (x : NewPresGroup n) :
    newPresEquiv n x = newPresToPure n x :=
  (rfl)

theorem newPresEquiv_of (n : ℕ) (A : ConnSubgraph n) :
    newPresEquiv n (PresentedGroup.of A) = ⟨A.fullTwist, A.fullTwist_mem_pureSubgroup⟩ := by
  rw [newPresEquiv_apply, newPresToPure_of]

theorem coe_newPresEquiv_of (n : ℕ) (A : ConnSubgraph n) :
    (newPresEquiv n (PresentedGroup.of A) : BraidGroup (n + 1)) = A.fullTwist :=
  congrArg Subtype.val (newPresEquiv_of n A)

theorem coe_newPresEquiv_newGen (n i j : ℕ) :
    (newPresEquiv n (newGen n i j) : BraidGroup (n + 1)) = subFullTwist n i j := by
  rw [newPresEquiv_apply, coe_newPresToPure_newGen]

end

end MainPresentationTheorem

section BoxRelationCount

public section

/-- Decidability of box compatibility on `ConnSubgraph n`. -/
instance instDecidableConnSubgraphCompatible {n : ℕ} (A B C : ConnSubgraph n) :
    Decidable (A.Compatible B C) :=
  decidable_of_iff _ (ConnSubgraph.compatible_def A B C).symm

/-- Canonical left-to-right compatible triples `(A, B, C)` of connected subgraphs of `A_n`,
indexing the unordered palindromic box relations. -/
abbrev BoxTuple (n : ℕ) : Type :=
  { t : ConnSubgraph n × ConnSubgraph n × ConnSubgraph n //
    t.2.2.lo = t.1.hi + 2 ∧ t.1.Compatible t.2.1 t.2.2 }

private lemma boxTuple_bounds {n : ℕ} (t : BoxTuple n) :
    1 ≤ t.1.1.lo ∧ t.1.1.lo < t.1.2.1.lo ∧ t.1.2.1.lo ≤ t.1.1.hi + 1 ∧
      t.1.1.hi + 1 ≤ t.1.2.1.hi ∧ t.1.2.1.hi < t.1.2.2.hi ∧ t.1.2.2.hi ≤ n ∧
      t.1.2.2.lo = t.1.1.hi + 2 := by
  rcases t with ⟨⟨A, B, C⟩, hClo, hComp⟩
  rw [ConnSubgraph.compatible_def] at hComp
  have hA1 := A.one_le_lo
  have hA2 := A.lo_le_hi
  have hC2 := C.lo_le_hi
  have hC3 := C.hi_le_n
  rcases hComp with ⟨_, h2, h3, h4, h5⟩ | ⟨hAlo, _, _, _, _⟩
  · exact ⟨hA1, h2, h3, h4, h5, hC3, hClo⟩
  · omega

private def boxTupleToOrdEmb {n : ℕ} (t : BoxTuple n) : Fin 5 ↪o Fin (n + 2) :=
  have hb := boxTuple_bounds t
  let v : Fin 5 → Fin (n + 2)
    | ⟨0, _⟩ => ⟨t.1.1.lo - 1, by omega⟩
    | ⟨1, _⟩ => ⟨t.1.2.1.lo - 1, by omega⟩
    | ⟨2, _⟩ => ⟨t.1.1.hi + 1, by omega⟩
    | ⟨3, _⟩ => ⟨t.1.2.1.hi + 1, by omega⟩
    | ⟨4, _⟩ => ⟨t.1.2.2.hi + 1, by omega⟩
  OrderEmbedding.ofStrictMono v <| by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def, v] at hab ⊢ <;> omega

private def ordEmbToBoxTuple {n : ℕ} (e : Fin 5 ↪o Fin (n + 2)) : BoxTuple n :=
  have h01 : (e 0 : ℕ) < (e 1 : ℕ) := e.strictMono (by decide : (0 : Fin 5) < 1)
  have h12 : (e 1 : ℕ) < (e 2 : ℕ) := e.strictMono (by decide : (1 : Fin 5) < 2)
  have h23 : (e 2 : ℕ) < (e 3 : ℕ) := e.strictMono (by decide : (2 : Fin 5) < 3)
  have h34 : (e 3 : ℕ) < (e 4 : ℕ) := e.strictMono (by decide : (3 : Fin 5) < 4)
  have h4n : (e 4 : ℕ) < n + 2 := (e 4).isLt
  let A : ConnSubgraph n := ⟨(e 0 : ℕ) + 1, (e 2 : ℕ) - 1, by omega, by omega, by omega⟩
  let B : ConnSubgraph n := ⟨(e 1 : ℕ) + 1, (e 3 : ℕ) - 1, by omega, by omega, by omega⟩
  let C : ConnSubgraph n := ⟨(e 2 : ℕ) + 1, (e 4 : ℕ) - 1, by omega, by omega, by omega⟩
  ⟨(A, B, C), by dsimp [A, C]; omega, by
    rw [ConnSubgraph.compatible_def]
    left
    dsimp [A, B, C]
    omega⟩

/-- Explicit bijection between `BoxTuple n` and 5-element subsets of `Fin (n + 2)`. -/
def boxTupleEquiv (n : ℕ) : BoxTuple n ≃ { s : Finset (Fin (n + 2)) // s.card = 5 } where
  toFun t :=
    ⟨Finset.univ.map (boxTupleToOrdEmb t).toEmbedding, by simp⟩
  invFun s :=
    ordEmbToBoxTuple (s.1.orderEmbOfFin s.2)
  left_inv t := by
    have heq : (Finset.univ.map (boxTupleToOrdEmb t).toEmbedding).orderEmbOfFin (by simp) =
        boxTupleToOrdEmb t :=
      (Finset.orderEmbOfFin_unique' (by simp) (fun i ↦ by simp)).symm
    have hb := boxTuple_bounds t
    apply Subtype.ext
    dsimp only
    rw [heq]
    rcases t with ⟨⟨A, B, C⟩, hClo, hComp⟩
    dsimp only at hb
    refine Prod.ext (ConnSubgraph.ext (by change A.lo - 1 + 1 = A.lo; omega)
        (by change A.hi + 1 - 1 = A.hi; omega))
      (Prod.ext (ConnSubgraph.ext (by change B.lo - 1 + 1 = B.lo; omega)
          (by change B.hi + 1 - 1 = B.hi; omega))
        (ConnSubgraph.ext (by change A.hi + 1 + 1 = C.lo; omega)
          (by change C.hi + 1 - 1 = C.hi; omega)))
  right_inv s := by
    rcases s with ⟨s, hs⟩
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    have hord : boxTupleToOrdEmb (ordEmbToBoxTuple (s.orderEmbOfFin hs)) =
        s.orderEmbOfFin hs := by
      let e := s.orderEmbOfFin hs
      have h01 : (e 0 : ℕ) < (e 1 : ℕ) := e.strictMono (by decide : (0 : Fin 5) < 1)
      have h12 : (e 1 : ℕ) < (e 2 : ℕ) := e.strictMono (by decide : (1 : Fin 5) < 2)
      have h23 : (e 2 : ℕ) < (e 3 : ℕ) := e.strictMono (by decide : (2 : Fin 5) < 3)
      have h34 : (e 3 : ℕ) < (e 4 : ℕ) := e.strictMono (by decide : (3 : Fin 5) < 4)
      ext k
      fin_cases k
      · change (e 0 : ℕ) + 1 - 1 = (e 0 : ℕ); omega
      · change (e 1 : ℕ) + 1 - 1 = (e 1 : ℕ); omega
      · change (e 2 : ℕ) - 1 + 1 = (e 2 : ℕ); omega
      · change (e 3 : ℕ) - 1 + 1 = (e 3 : ℕ); omega
      · change (e 4 : ℕ) - 1 + 1 = (e 4 : ℕ); omega
    rw [hord]
    constructor
    · rintro ⟨k, rfl⟩
      exact Finset.orderEmbOfFin_mem s hs k
    · intro hx
      have hr : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact hr

/-- There are precisely `Nat.choose (n + 2) 5` unordered box relations in the presentation of
`PB_{A_n}`. -/
theorem card_boxTuple (n : ℕ) : Fintype.card (BoxTuple n) = Nat.choose (n + 2) 5 := by
  have heq1 : Fintype.card (BoxTuple n) =
      Fintype.card { s : Finset (Fin (n + 2)) // s.card = 5 } :=
    Fintype.card_congr (boxTupleEquiv n)
  have heq2 : Fintype.card { s : Finset (Fin (n + 2)) // s.card = 5 } =
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin (n + 2)))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq1, heq2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end

end BoxRelationCount

section RemarkA8AndExampleA4

public section

/-- The connected subgraph `[1, 4]` of `A_8` (double-index `15`). -/
def remarkA8A : ConnSubgraph 8 :=
  ⟨1, 4, by omega, by omega, by omega⟩

/-- The connected subgraph `[6, 8]` of `A_8` (double-index `69`). -/
def remarkA8C : ConnSubgraph 8 :=
  ⟨6, 8, by omega, by omega, by omega⟩

/-- Connected subgraphs `C` of `A_8` at distance `2` from `[1, 4]` are precisely `[6, 6]`, `[6, 7]`,
and `[6, 8]` (double-indices `67`, `68`, `69`). -/
theorem remarkA8_dist_two_iff (C : ConnSubgraph 8) :
    intervalDist remarkA8A C = 2 ↔ C.lo = 6 ∧ (C.hi = 6 ∨ C.hi = 7 ∨ C.hi = 8) := by
  rw [intervalDist_eq_two_iff]
  have h1 := C.one_le_lo
  have h2 := C.lo_le_hi
  have h3 := C.hi_le_n
  dsimp [remarkA8A]
  omega

/-- Connected subgraphs `B` of `A_8` compatible with `([1, 4], [6, 8])` are precisely those with
`2 ≤ B.lo ≤ 5` and `5 ≤ B.hi ≤ 7`. -/
theorem remarkA8_compatible_iff (B : ConnSubgraph 8) :
    remarkA8A.Compatible B remarkA8C ↔ (2 ≤ B.lo ∧ B.lo ≤ 5) ∧ (5 ≤ B.hi ∧ B.hi ≤ 7) := by
  rw [ConnSubgraph.compatible_def]
  have h1 := B.one_le_lo
  have h2 := B.lo_le_hi
  have h3 := B.hi_le_n
  dsimp [remarkA8A, remarkA8C]
  omega

/-- The compatible box for `([1, 4], [6, 8])` in `A_8` has cardinality `12`. -/
theorem remarkA8_compatible_card :
    Fintype.card { B : ConnSubgraph 8 // remarkA8A.Compatible B remarkA8C } = 12 := by
  let e : { B : ConnSubgraph 8 // remarkA8A.Compatible B remarkA8C } ≃ Fin 4 × Fin 3 :=
    { toFun := fun B ↦
        have h := (remarkA8_compatible_iff B.1).mp B.2
        (⟨B.1.lo - 2, by omega⟩, ⟨B.1.hi - 5, by omega⟩)
      invFun := fun p ↦
        ⟨⟨p.1.1 + 2, p.2.1 + 5, by omega, by omega, by omega⟩,
          (remarkA8_compatible_iff _).mpr (by dsimp; omega)⟩
      left_inv := fun B ↦ by
        have h := (remarkA8_compatible_iff B.1).mp B.2
        apply Subtype.ext
        ext <;> dsimp <;> omega
      right_inv := fun p ↦ by
        rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        ext <;> dsimp <;> omega }
  rw [Fintype.card_congr e]
  decide

/-- The 10 named generators `a, b, c, d, e, f, g, h, i, j` of the explicit `PB_{A_4}`
presentation. -/
inductive A4Gen : Type
  | a | b | c | d | e | f | g | h | i | j
  deriving DecidableEq

/-- Explicit bijection between `A4Gen` and `ConnSubgraph 4`:
`a=[1,1], b=[2,2], c=[3,3], d=[4,4], e=[1,2], f=[2,3], g=[3,4], h=[1,3], i=[2,4], j=[1,4]`. -/
def a4GenEquiv : A4Gen ≃ ConnSubgraph 4 where
  toFun
    | .a => ⟨1, 1, by omega, by omega, by omega⟩
    | .b => ⟨2, 2, by omega, by omega, by omega⟩
    | .c => ⟨3, 3, by omega, by omega, by omega⟩
    | .d => ⟨4, 4, by omega, by omega, by omega⟩
    | .e => ⟨1, 2, by omega, by omega, by omega⟩
    | .f => ⟨2, 3, by omega, by omega, by omega⟩
    | .g => ⟨3, 4, by omega, by omega, by omega⟩
    | .h => ⟨1, 3, by omega, by omega, by omega⟩
    | .i => ⟨2, 4, by omega, by omega, by omega⟩
    | .j => ⟨1, 4, by omega, by omega, by omega⟩
  invFun A :=
    if A.lo = 1 ∧ A.hi = 1 then .a
    else if A.lo = 2 ∧ A.hi = 2 then .b
    else if A.lo = 3 ∧ A.hi = 3 then .c
    else if A.lo = 4 ∧ A.hi = 4 then .d
    else if A.lo = 1 ∧ A.hi = 2 then .e
    else if A.lo = 2 ∧ A.hi = 3 then .f
    else if A.lo = 3 ∧ A.hi = 4 then .g
    else if A.lo = 1 ∧ A.hi = 3 then .h
    else if A.lo = 2 ∧ A.hi = 4 then .i
    else .j
  left_inv x := by cases x <;> rfl
  right_inv A := by
    rcases A with ⟨lo, hi, h1, h2, h3⟩
    have hcases : (lo = 1 ∧ hi = 1) ∨ (lo = 2 ∧ hi = 2) ∨ (lo = 3 ∧ hi = 3) ∨
        (lo = 4 ∧ hi = 4) ∨ (lo = 1 ∧ hi = 2) ∨ (lo = 2 ∧ hi = 3) ∨ (lo = 3 ∧ hi = 4) ∨
        (lo = 1 ∧ hi = 3) ∨ (lo = 2 ∧ hi = 4) ∨ (lo = 1 ∧ hi = 4) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

instance instFintypeA4Gen : Fintype A4Gen :=
  Fintype.ofEquiv (ConnSubgraph 4) a4GenEquiv.symm

/-- Commutator relator set for the explicit 10-generator presentation of `PB_{A_4}`. -/
def a4CommRelSet : Set (FreeGroup A4Gen) :=
  { w | ∃ x y : A4Gen,
      (2 ≤ intervalDist (a4GenEquiv x) (a4GenEquiv y) ∨
        (a4GenEquiv x).Sub (a4GenEquiv y) ∨ (a4GenEquiv y).Sub (a4GenEquiv x)) ∧
      w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ }

theorem a4CommRelSet_def :
    a4CommRelSet =
      { w | ∃ x y : A4Gen,
          (2 ≤ intervalDist (a4GenEquiv x) (a4GenEquiv y) ∨
            (a4GenEquiv x).Sub (a4GenEquiv y) ∨ (a4GenEquiv y).Sub (a4GenEquiv x)) ∧
          w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ } :=
  (rfl)

private def a4BoxWord (u x y z v : A4Gen) : FreeGroup A4Gen :=
  ((FreeGroup.of u)⁻¹ * FreeGroup.of x * FreeGroup.of y * FreeGroup.of z * (FreeGroup.of v)⁻¹) *
  ((FreeGroup.of v)⁻¹ * FreeGroup.of z * FreeGroup.of y * FreeGroup.of x * (FreeGroup.of u)⁻¹)⁻¹

/-- The six explicit box relators of `PB_{A_4}`:
`e⁻¹abcf⁻¹ = f⁻¹cbae⁻¹`, `f⁻¹bcdg⁻¹ = g⁻¹dcbf⁻¹`, `e⁻¹abgi⁻¹ = i⁻¹gbae⁻¹`,
`h⁻¹afgi⁻¹ = i⁻¹gfah⁻¹`, `h⁻¹ecdg⁻¹ = g⁻¹dceh⁻¹`, `h⁻¹efdi⁻¹ = i⁻¹dfeh⁻¹`. -/
def a4BoxRelSet : Set (FreeGroup A4Gen) :=
  { a4BoxWord .e .a .b .c .f,
    a4BoxWord .f .b .c .d .g,
    a4BoxWord .e .a .b .g .i,
    a4BoxWord .h .a .f .g .i,
    a4BoxWord .h .e .c .d .g,
    a4BoxWord .h .e .f .d .i }

theorem a4BoxRelSet_def :
    a4BoxRelSet =
      { ((FreeGroup.of A4Gen.e)⁻¹ * FreeGroup.of A4Gen.a * FreeGroup.of A4Gen.b *
            FreeGroup.of A4Gen.c * (FreeGroup.of A4Gen.f)⁻¹) *
          ((FreeGroup.of A4Gen.f)⁻¹ * FreeGroup.of A4Gen.c * FreeGroup.of A4Gen.b *
            FreeGroup.of A4Gen.a * (FreeGroup.of A4Gen.e)⁻¹)⁻¹,
        ((FreeGroup.of A4Gen.f)⁻¹ * FreeGroup.of A4Gen.b * FreeGroup.of A4Gen.c *
            FreeGroup.of A4Gen.d * (FreeGroup.of A4Gen.g)⁻¹) *
          ((FreeGroup.of A4Gen.g)⁻¹ * FreeGroup.of A4Gen.d * FreeGroup.of A4Gen.c *
            FreeGroup.of A4Gen.b * (FreeGroup.of A4Gen.f)⁻¹)⁻¹,
        ((FreeGroup.of A4Gen.e)⁻¹ * FreeGroup.of A4Gen.a * FreeGroup.of A4Gen.b *
            FreeGroup.of A4Gen.g * (FreeGroup.of A4Gen.i)⁻¹) *
          ((FreeGroup.of A4Gen.i)⁻¹ * FreeGroup.of A4Gen.g * FreeGroup.of A4Gen.b *
            FreeGroup.of A4Gen.a * (FreeGroup.of A4Gen.e)⁻¹)⁻¹,
        ((FreeGroup.of A4Gen.h)⁻¹ * FreeGroup.of A4Gen.a * FreeGroup.of A4Gen.f *
            FreeGroup.of A4Gen.g * (FreeGroup.of A4Gen.i)⁻¹) *
          ((FreeGroup.of A4Gen.i)⁻¹ * FreeGroup.of A4Gen.g * FreeGroup.of A4Gen.f *
            FreeGroup.of A4Gen.a * (FreeGroup.of A4Gen.h)⁻¹)⁻¹,
        ((FreeGroup.of A4Gen.h)⁻¹ * FreeGroup.of A4Gen.e * FreeGroup.of A4Gen.c *
            FreeGroup.of A4Gen.d * (FreeGroup.of A4Gen.g)⁻¹) *
          ((FreeGroup.of A4Gen.g)⁻¹ * FreeGroup.of A4Gen.d * FreeGroup.of A4Gen.c *
            FreeGroup.of A4Gen.e * (FreeGroup.of A4Gen.h)⁻¹)⁻¹,
        ((FreeGroup.of A4Gen.h)⁻¹ * FreeGroup.of A4Gen.e * FreeGroup.of A4Gen.f *
            FreeGroup.of A4Gen.d * (FreeGroup.of A4Gen.i)⁻¹) *
          ((FreeGroup.of A4Gen.i)⁻¹ * FreeGroup.of A4Gen.d * FreeGroup.of A4Gen.f *
            FreeGroup.of A4Gen.e * (FreeGroup.of A4Gen.h)⁻¹)⁻¹ } :=
  (rfl)

/-- The explicit 10-generator presentation of `PB_{A_4}`. -/
abbrev A4PresGroup : Type :=
  PresentedGroup (a4CommRelSet ∪ a4BoxRelSet)

private def fin10ToA4 : Fin 10 ≃ A4Gen where
  toFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .d
    | ⟨4, _⟩ => .e
    | ⟨5, _⟩ => .f
    | ⟨6, _⟩ => .g
    | ⟨7, _⟩ => .h
    | ⟨8, _⟩ => .i
    | ⟨9, _⟩ => .j
  invFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
    | .e => 4
    | .f => 5
    | .g => 6
    | .h => 7
    | .i => 8
    | .j => 9
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by cases y <;> rfl

/-- The exact number of unordered commuting pairs of distinct generators in `PB_{A_4}` is `30`. -/
theorem a4_commutator_count :
    Fintype.card
      { s : Finset (ConnSubgraph 4) //
        s.card = 2 ∧ ∀ A ∈ s, ∀ B ∈ s, A ≠ B →
          2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A } = 30 := by
  let e10 : Fin 10 ≃ ConnSubgraph 4 := fin10ToA4.trans a4GenEquiv
  let P : Fin 10 → Fin 10 → Prop := fun x y ↦
    2 ≤ intervalDist (e10 x) (e10 y) ∨ (e10 x).Sub (e10 y) ∨ (e10 y).Sub (e10 x)
  let Q : Fin 10 → Fin 10 → Prop := fun x y ↦
    ((e10 x).hi + 2 ≤ (e10 y).lo ∨ (e10 y).hi + 2 ≤ (e10 x).lo) ∨
      ((e10 y).lo ≤ (e10 x).lo ∧ (e10 x).hi ≤ (e10 y).hi) ∨
      ((e10 x).lo ≤ (e10 y).lo ∧ (e10 y).hi ≤ (e10 x).hi)
  have hPQ : ∀ x y, P x y ↔ Q x y := by
    intro x y
    simp only [P, Q, two_le_intervalDist_iff, ConnSubgraph.sub_def]
  have hPsym : ∀ x y, P x y → P y x := by
    intro x y h
    rcases h with h1 | h2 | h3
    · exact Or.inl (by rwa [intervalDist_comm])
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  let eqv : { s : Finset (ConnSubgraph 4) //
      s.card = 2 ∧ ∀ A ∈ s, ∀ B ∈ s, A ≠ B →
        2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A } ≃
      { p : Fin 10 × Fin 10 // p.1 < p.2 ∧ Q p.1 p.2 } :=
    { toFun := fun s ↦
        let t : Finset (Fin 10) := s.1.map e10.symm.toEmbedding
        have ht : t.card = 2 := by simp [t, s.2.1]
        let f := t.orderEmbOfFin ht
        ⟨(f 0, f 1),
          f.strictMono (by decide : (0 : Fin 2) < 1),
          by
            have h0 : e10 (f 0) ∈ s.1 := by
              have hm := Finset.orderEmbOfFin_mem t ht 0
              rw [Finset.mem_map] at hm
              rcases hm with ⟨A, hA, hAe⟩
              have hEq : e10 (f 0) = A := by
                simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
                  congrArg e10 hAe.symm
              exact hEq.symm ▸ hA
            have h1 : e10 (f 1) ∈ s.1 := by
              have hm := Finset.orderEmbOfFin_mem t ht 1
              rw [Finset.mem_map] at hm
              rcases hm with ⟨A, hA, hAe⟩
              have hEq : e10 (f 1) = A := by
                simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
                  congrArg e10 hAe.symm
              exact hEq.symm ▸ hA
            have hne : e10 (f 0) ≠ e10 (f 1) := by
              intro heq
              have h01 : f 0 = f 1 := e10.injective heq
              exact absurd (f.injective h01) (by decide)
            exact (hPQ _ _).mp (s.2.2 _ h0 _ h1 hne)⟩
      invFun := fun p ↦
        ⟨{e10 p.1.1, e10 p.1.2},
          by
            have hne : e10 p.1.1 ≠ e10 p.1.2 := fun h ↦
              ne_of_lt p.2.1 (e10.injective h)
            exact Finset.card_pair hne,
          by
            intro A hA B hB hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
            · exact (hne rfl).elim
            · exact (hPQ _ _).mpr p.2.2
            · exact hPsym _ _ ((hPQ _ _).mpr p.2.2)
            · exact (hne rfl).elim⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        let t : Finset (Fin 10) := s.1.map e10.symm.toEmbedding
        have ht : t.card = 2 := by simp [t, s.2.1]
        let f := t.orderEmbOfFin ht
        ext A
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · have hm := Finset.orderEmbOfFin_mem t ht 0
            rw [Finset.mem_map] at hm
            rcases hm with ⟨B, hB, hBe⟩
            have hEq : e10 (f 0) = B := by
              simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
                congrArg e10 hBe.symm
            exact hEq.symm ▸ hB
          · have hm := Finset.orderEmbOfFin_mem t ht 1
            rw [Finset.mem_map] at hm
            rcases hm with ⟨B, hB, hBe⟩
            have hEq : e10 (f 1) = B := by
              simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
                congrArg e10 hBe.symm
            exact hEq.symm ▸ hB
        · intro hA
          have hmem : e10.symm A ∈ Set.range f := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_map.mpr ⟨A, hA, rfl⟩
          rcases hmem with ⟨k, hk⟩
          fin_cases k
          · left; exact (e10.symm_apply_eq.mp hk.symm)
          · right; exact (e10.symm_apply_eq.mp hk.symm)
      right_inv := fun p ↦ by
        apply Subtype.ext
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2.1
        have hpair : ({e10 p.1.1, e10 p.1.2} : Finset (ConnSubgraph 4)).map
            e10.symm.toEmbedding = {p.1.1, p.1.2} := by
          ext x
          simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨A, rfl | rfl, rfl⟩ <;> simp
          · rintro (rfl | rfl)
            · exact ⟨e10 p.1.1, Or.inl rfl, by simp⟩
            · exact ⟨e10 p.1.2, Or.inr rfl, by simp⟩
        let emb : Fin 2 ↪o Fin 10 :=
          OrderEmbedding.ofStrictMono (fun k : Fin 2 ↦ if k = 0 then p.1.1 else p.1.2) <| by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all [p.2.1]
        have hord : (({e10 p.1.1, e10 p.1.2} : Finset (ConnSubgraph 4)).map
            e10.symm.toEmbedding).orderEmbOfFin (by rw [hpair, Finset.card_pair hne]) = emb := by
          refine (Finset.orderEmbOfFin_unique' (by rw [hpair, Finset.card_pair hne]) ?_).symm
          intro k
          rw [hpair]
          fin_cases k
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Prod.ext (congrArg (fun g ↦ g 0) hord) (congrArg (fun g ↦ g 1) hord) }
  rw [Fintype.card_congr eqv]
  decide

/-- The number of unordered commuting pairs of distinct generators in `PB_{A_4}` is `30`, not
`29`. -/
theorem a4_commutator_count_ne_29 :
    Fintype.card
      { s : Finset (ConnSubgraph 4) //
        s.card = 2 ∧ ∀ A ∈ s, ∀ B ∈ s, A ≠ B →
          2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A } ≠ 29 := by
  rw [a4_commutator_count]
  decide

/-- There are precisely `6` box relations in `PB_{A_4}`. -/
theorem a4_box_count : Fintype.card (BoxTuple 4) = 6 := by
  rw [card_boxTuple]
  decide

private lemma a4Pres_box_of_mem {u x y z v : A4Gen} (h : a4BoxWord u x y z v ∈ a4BoxRelSet) :
    (PresentedGroup.of u : A4PresGroup)⁻¹ * PresentedGroup.of x * PresentedGroup.of y *
        PresentedGroup.of z * (PresentedGroup.of v)⁻¹ =
      (PresentedGroup.of v)⁻¹ * PresentedGroup.of z * PresentedGroup.of y *
        PresentedGroup.of x * (PresentedGroup.of u)⁻¹ := by
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_union_right a4CommRelSet h)
  simp only [map_mul, map_inv] at hmk
  exact hmk

private def a4PresToNewPres : A4PresGroup →* NewPresGroup 4 :=
  PresentedGroup.toGroup (f := fun x : A4Gen ↦ PresentedGroup.of (a4GenEquiv x)) <| by
    intro w hw
    rcases hw with hcomm | hbox
    · rw [a4CommRelSet_def] at hcomm
      rcases hcomm with ⟨x, y, h, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [newPres_comm_of_far_or_sub h]
      group
    · have checkBox : ∀ {u x y z v : A4Gen},
          (a4GenEquiv x).Compatible (a4GenEquiv y) (a4GenEquiv z) →
          (a4GenEquiv x).span (a4GenEquiv y) = a4GenEquiv u →
          (a4GenEquiv y).span (a4GenEquiv z) = a4GenEquiv v →
          FreeGroup.lift (fun t : A4Gen ↦ (PresentedGroup.of (a4GenEquiv t) : NewPresGroup 4))
            (a4BoxWord u x y z v) = 1 := by
        intro u x y z v hComp hu hv
        simp only [a4BoxWord, map_mul, map_inv, FreeGroup.lift_apply_of]
        have hrel := newPres_box hComp
        rw [ConnSubgraph.span_comm (a4GenEquiv z) (a4GenEquiv y),
          ConnSubgraph.span_comm (a4GenEquiv y) (a4GenEquiv x), hu, hv] at hrel
        rw [hrel]
        group
      simp only [a4BoxRelSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hbox
      rcases hbox with rfl | rfl | rfl | rfl | rfl | rfl
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])
      · exact checkBox (by rw [ConnSubgraph.compatible_def]; left; dsimp [a4GenEquiv]; omega)
          (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv])

private lemma a4GenEquiv_symm_span {x y u : A4Gen}
    (h : (a4GenEquiv x).span (a4GenEquiv y) = a4GenEquiv u) :
    a4GenEquiv.symm ((a4GenEquiv x).span (a4GenEquiv y)) = u := by
  rw [h, Equiv.symm_apply_apply]

private def newPresToA4Pres : NewPresGroup 4 →* A4PresGroup :=
  NewPresGroup.lift (fun A ↦ PresentedGroup.of (a4GenEquiv.symm A))
    (fun A B h ↦ by
      have hmem : (FreeGroup.of (a4GenEquiv.symm A) * FreeGroup.of (a4GenEquiv.symm B)) *
          (FreeGroup.of (a4GenEquiv.symm B) * FreeGroup.of (a4GenEquiv.symm A))⁻¹ ∈
          a4CommRelSet ∪ a4BoxRelSet := by
        left
        rw [a4CommRelSet_def]
        refine ⟨a4GenEquiv.symm A, a4GenEquiv.symm B, ?_, by group⟩
        simpa only [Equiv.apply_symm_apply] using h
      have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
      simp only [map_mul] at hmk
      exact hmk)
    (fun A B C h ↦ by
      have case_left : ∀ {X Y Z : ConnSubgraph 4},
          Z.lo = X.hi + 2 → X.lo < Y.lo → Y.lo ≤ X.hi + 1 → X.hi + 1 ≤ Y.hi → Y.hi < Z.hi →
          (PresentedGroup.of (a4GenEquiv.symm (X.span Y)) : A4PresGroup)⁻¹ *
            PresentedGroup.of (a4GenEquiv.symm X) *
            PresentedGroup.of (a4GenEquiv.symm Y) *
            PresentedGroup.of (a4GenEquiv.symm Z) *
            (PresentedGroup.of (a4GenEquiv.symm (Y.span Z)))⁻¹ =
          (PresentedGroup.of (a4GenEquiv.symm (Z.span Y)))⁻¹ *
            PresentedGroup.of (a4GenEquiv.symm Z) *
            PresentedGroup.of (a4GenEquiv.symm Y) *
            PresentedGroup.of (a4GenEquiv.symm X) *
            (PresentedGroup.of (a4GenEquiv.symm (Y.span X)))⁻¹ := by
        have mkBox : ∀ {X Y Z : ConnSubgraph 4} {u x y z v : A4Gen},
            X = a4GenEquiv x → Y = a4GenEquiv y → Z = a4GenEquiv z →
            (a4GenEquiv x).span (a4GenEquiv y) = a4GenEquiv u →
            (a4GenEquiv y).span (a4GenEquiv z) = a4GenEquiv v →
            a4BoxWord u x y z v ∈ a4BoxRelSet →
            (PresentedGroup.of (a4GenEquiv.symm (X.span Y)) : A4PresGroup)⁻¹ *
              PresentedGroup.of (a4GenEquiv.symm X) *
              PresentedGroup.of (a4GenEquiv.symm Y) *
              PresentedGroup.of (a4GenEquiv.symm Z) *
              (PresentedGroup.of (a4GenEquiv.symm (Y.span Z)))⁻¹ =
            (PresentedGroup.of (a4GenEquiv.symm (Z.span Y)))⁻¹ *
              PresentedGroup.of (a4GenEquiv.symm Z) *
              PresentedGroup.of (a4GenEquiv.symm Y) *
              PresentedGroup.of (a4GenEquiv.symm X) *
              (PresentedGroup.of (a4GenEquiv.symm (Y.span X)))⁻¹ := by
          rintro X Y Z u x y z v rfl rfl rfl hu hv hmem
          rw [ConnSubgraph.span_comm (a4GenEquiv z) (a4GenEquiv y),
            ConnSubgraph.span_comm (a4GenEquiv y) (a4GenEquiv x),
            a4GenEquiv_symm_span hu, a4GenEquiv_symm_span hv,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact a4Pres_box_of_mem hmem
        rintro ⟨x1, x2, hx1, hx2, hx3⟩ ⟨y1, y2, hy1, hy2, hy3⟩ ⟨z1, z2, hz1, hz2, hz3⟩
          h1 h2 h3 h4 h5
        dsimp only at h1 h2 h3 h4 h5
        have hcases :
            (x1 = 1 ∧ x2 = 1 ∧ y1 = 2 ∧ y2 = 2 ∧ z1 = 3 ∧ z2 = 3) ∨
            (x1 = 2 ∧ x2 = 2 ∧ y1 = 3 ∧ y2 = 3 ∧ z1 = 4 ∧ z2 = 4) ∨
            (x1 = 1 ∧ x2 = 1 ∧ y1 = 2 ∧ y2 = 2 ∧ z1 = 3 ∧ z2 = 4) ∨
            (x1 = 1 ∧ x2 = 1 ∧ y1 = 2 ∧ y2 = 3 ∧ z1 = 3 ∧ z2 = 4) ∨
            (x1 = 1 ∧ x2 = 2 ∧ y1 = 3 ∧ y2 = 3 ∧ z1 = 4 ∧ z2 = 4) ∨
            (x1 = 1 ∧ x2 = 2 ∧ y1 = 2 ∧ y2 = 3 ∧ z1 = 4 ∧ z2 = 4) := by omega
        rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact mkBox (u := .e) (x := .a) (y := .b) (z := .c) (v := .f) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
        · exact mkBox (u := .f) (x := .b) (y := .c) (z := .d) (v := .g) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
        · exact mkBox (u := .e) (x := .a) (y := .b) (z := .g) (v := .i) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
        · exact mkBox (u := .h) (x := .a) (y := .f) (z := .g) (v := .i) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
        · exact mkBox (u := .h) (x := .e) (y := .c) (z := .d) (v := .g) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
        · exact mkBox (u := .h) (x := .e) (y := .f) (z := .d) (v := .i) rfl rfl rfl
            (by ext <;> simp [a4GenEquiv]) (by ext <;> simp [a4GenEquiv]) (by simp [a4BoxRelSet])
      rw [ConnSubgraph.compatible_def] at h
      rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact case_left h1 h2 h3 h4 h5
      · exact (case_left h1 h2 h3 h4 h5).symm)

private def a4PresNewPresEquiv : A4PresGroup ≃* NewPresGroup 4 where
  toFun := a4PresToNewPres
  invFun := newPresToA4Pres
  left_inv := by
    have hcomp : newPresToA4Pres.comp a4PresToNewPres = MonoidHom.id A4PresGroup := by
      apply PresentedGroup.ext
      intro x
      change newPresToA4Pres (a4PresToNewPres (PresentedGroup.of x)) = PresentedGroup.of x
      have h1 : a4PresToNewPres (PresentedGroup.of x) = PresentedGroup.of (a4GenEquiv x) :=
        PresentedGroup.toGroup.of _
      rw [h1]
      have h2 : newPresToA4Pres (PresentedGroup.of (a4GenEquiv x)) =
          PresentedGroup.of (a4GenEquiv.symm (a4GenEquiv x)) :=
        NewPresGroup.lift_of _ _ _ _
      rw [h2, Equiv.symm_apply_apply]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  right_inv := by
    have hcomp : a4PresToNewPres.comp newPresToA4Pres = MonoidHom.id (NewPresGroup 4) := by
      apply NewPresGroup.hom_ext
      intro A
      change a4PresToNewPres (newPresToA4Pres (PresentedGroup.of A)) = PresentedGroup.of A
      have h1 : newPresToA4Pres (PresentedGroup.of A) = PresentedGroup.of (a4GenEquiv.symm A) :=
        NewPresGroup.lift_of _ _ _ _
      rw [h1]
      have h2 : a4PresToNewPres (PresentedGroup.of (a4GenEquiv.symm A)) =
          PresentedGroup.of (a4GenEquiv (a4GenEquiv.symm A)) :=
        PresentedGroup.toGroup.of _
      rw [h2, Equiv.apply_symm_apply]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  map_mul' := a4PresToNewPres.map_mul

/-- Group isomorphism between the explicit 10-generator presentation `A4PresGroup` and the pure
braid group `pureSubgroup 5` on 5 strands (`PB_{A_4}`). -/
noncomputable def a4PresEquiv : A4PresGroup ≃* pureSubgroup 5 :=
  a4PresNewPresEquiv.trans (newPresEquiv 4)

end

end RemarkA8AndExampleA4

end Papers.arxiv_2208_02120
