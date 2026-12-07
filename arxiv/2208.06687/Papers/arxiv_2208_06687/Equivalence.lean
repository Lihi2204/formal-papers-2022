module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Miltzow, Miloš Stojaković,
   "Avoider-Enforcer Game is NP-hard", arXiv:2208.06687 (v2), https://arxiv.org/abs/2208.06687.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06687.BoxLemma

/-!
# Bidirectional 3-SAT Reduction Equivalence for Strict Avoider–Enforcer Games

Formalizes both directions of the reduction equivalence in Section `\label{sec:NP}` of
`arXiv:2208.06687v2`:

- **Satisfiability implies Avoider wins**
  (`avoiderWins_threeSATToAvoiderEnforcer_of_isSatisfiable`):
  given a satisfying truth assignment `τ` of `Φ`, constructs an explicit winning strategy for
  Avoider in the `boxPrec`-restricted game (`BoxAlignedWithAssignment`) and transfers it to the
  unrestricted strict Avoider–Enforcer game via
  `restrictedAvoiderWins_iff_avoiderWins_construction`.
- **Avoider wins implies satisfiability**
  (`isSatisfiable_of_avoiderWins_threeSATToAvoiderEnforcer`):
  plays Enforcer box-by-box in two phases against a `boxPrec`-restricted Avoider winning strategy,
  uses `enforcer_in_box_forces_restricted_avoider_same_box` to force Avoider to
  claim $s_i$ and exactly one of $x_i, \overline{x_i}$ in every variable box $i$, and reads off a
  satisfying assignment of `Φ`.
- **Full bidirectional equivalence**: `avoiderWins_threeSATToAvoiderEnforcer_iff` (Enforcer-first)
  and `avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable` (Avoider-first).

## Main declarations

- `avoiderWins_threeSATToAvoiderEnforcer_of_isSatisfiable`
- `isSatisfiable_of_avoiderWins_threeSATToAvoiderEnforcer`
- `avoiderWins_threeSATToAvoiderEnforcer_iff`
- `avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable`

## Source correspondence

- `main.tex` (`arXiv:2208.06687v2`), Section `\label{sec:NP}`
  (*"Satisfiability implies Avoider wins"* and *"Avoider wins implies satisfiability"*,
  lines 289–322).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06687

section BidirectionalReduction

private def BoxAlignedWithAssignment {n : ℕ} (τ : Fin n → Bool)
    (A E : Finset (Fin (4 * n))) : Prop :=
  ∀ i : Fin n,
    (A ∩ boxFinset i = ∅ ∧ E ∩ boxFinset i = ∅) ∨
    (A ∩ boxFinset i = {litVertex i (τ i)} ∧ E ∩ boxFinset i = {boxVertex i 0}) ∨
    (A ∩ boxFinset i = {litVertex i (τ i), boxVertex i 3} ∧
      E ∩ boxFinset i = {boxVertex i 0, litVertex i (!τ i)})

private lemma card_sdiff_insert_left_lt_eq {X : Type*} [DecidableEq X] {B A E : Finset X}
    {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  have hEq : B \ (insert m A ∪ E) = (B \ (A ∪ E)).erase m := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hEq]
  exact Finset.card_erase_lt_of_mem hm

private lemma card_sdiff_insert_right_lt_eq {X : Type*} [DecidableEq X] {B A E : Finset X}
    {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  exact card_sdiff_insert_left_lt_eq (by rwa [Finset.union_comm])

private lemma litVertex_val {n : ℕ} (i : Fin n) (pol : Bool) :
    (litVertex i pol).1 = 4 * i.1 + (if pol then 1 else 2) := by
  cases pol <;> rfl

private lemma boxRank_zero_or_one_or_two {n : ℕ} (v : Fin (4 * n)) :
    boxRank v = 0 ∨ boxRank v = 1 ∨ boxRank v = 2 := by
  rw [boxRank_def]; split_ifs <;> omega

private lemma mem_legalMoves_boxPrec_iff {n : ℕ} {U : Finset (Fin (4 * n))}
    {v : Fin (4 * n)} :
    v ∈ Combinatorics.legalMoves (boxPrec n) U ↔
      v ∈ U ∧ ∀ u ∈ U, boxOf u = boxOf v → ¬ boxRank u < boxRank v := by
  rw [Combinatorics.mem_legalMoves_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu hBox hRank ↦ h u hu ⟨hBox, hRank⟩,
    fun h u hu hPrec ↦ h u hu hPrec.1 hPrec.2⟩

private lemma boxVertex_zero_ne_litVertex_local {n : ℕ} (i : Fin n) (pol : Bool) :
    boxVertex i 0 ≠ litVertex i pol := by
  cases pol <;> intro h <;> exact absurd (boxVertex_eq_iff.mp h).2 (by decide)

private lemma litVertex_ne_boxVertex_three {n : ℕ} (i : Fin n) (pol : Bool) :
    litVertex i pol ≠ boxVertex i 3 := by
  cases pol <;> intro h <;> exact absurd (boxVertex_eq_iff.mp h).2 (by decide)

private lemma litVertex_ne_litVertex_not {n : ℕ} (i : Fin n) (pol : Bool) :
    litVertex i pol ≠ litVertex i (!pol) := by
  cases pol <;> intro h <;> exact absurd (boxVertex_eq_iff.mp h).2 (by decide)

private lemma boxRank_litVertex {n : ℕ} (i : Fin n) (pol : Bool) :
    boxRank (litVertex i pol) = 1 := by
  cases pol <;>
    simp only [litVertex_def, Bool.false_eq_true, ↓reduceIte, boxRank_def, boxVertex_val,
      Nat.mul_add_mod] <;> decide

private lemma boxRank_boxVertex_zero {n : ℕ} (i : Fin n) :
    boxRank (boxVertex i 0) = 0 := by
  rw [boxRank_def, boxVertex_val, Nat.mul_add_mod]; decide

private lemma boxRank_boxVertex_three {n : ℕ} (i : Fin n) :
    boxRank (boxVertex i 3) = 2 := by
  rw [boxRank_def, boxVertex_val, Nat.mul_add_mod]; decide

private lemma mem_boxFinset_litVertex {n : ℕ} (i : Fin n) (pol : Bool) :
    litVertex i pol ∈ boxFinset i :=
  (mem_boxFinset_iff i _).mpr (boxOf_litVertex i pol)

private lemma mem_boxFinset_boxVertex {n : ℕ} (i : Fin n) (r : Fin 4) :
    boxVertex i r ∈ boxFinset i :=
  (mem_boxFinset_iff i _).mpr (boxOf_boxVertex i r)

private lemma boxAligned_step {n : ℕ} {τ : Fin n → Bool} {A E : Finset (Fin (4 * n))}
    (hAlign : BoxAlignedWithAssignment τ A E) {e : Fin (4 * n)}
    (heLeg : e ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ E))) :
    ∃ m ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ insert e E)),
      BoxAlignedWithAssignment τ (insert m A) (insert e E) := by
  obtain ⟨i, hei⟩ : ∃ i, boxOf e = i := ⟨boxOf e, rfl⟩
  have heU := Combinatorics.legalMoves_subset (boxPrec n) _ heLeg
  have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp heU).2
  have heiMem : e ∈ boxFinset i := (mem_boxFinset_iff i e).mpr hei
  rcases hAlign i with ⟨hAi, hEi⟩ | ⟨hAi, hEi⟩ | ⟨hAi, hEi⟩
  · have ha0U : boxVertex i 0 ∈ Finset.univ \ (A ∪ E) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      rcases Finset.mem_union.mp h with hA | hE
      · have : boxVertex i 0 ∈ A ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 0⟩
        rw [hAi] at this; exact Finset.notMem_empty _ this
      · have : boxVertex i 0 ∈ E ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 0⟩
        rw [hEi] at this; exact Finset.notMem_empty _ this
    have heEq0 : e = boxVertex i 0 := by
      by_contra hNe0
      have hRankPos : 0 < boxRank e := by
        rcases boxRank_zero_or_one_or_two e with h0 | h1 | h2
        · have hMod0 : e.1 % 4 = 0 := by
            rw [boxRank_def] at h0; split_ifs at h0 with hMod; omega
          have hd := Nat.div_add_mod e.1 4
          have hDiv : e.1 / 4 = i.1 := boxOf_val e ▸ congrArg Fin.val hei
          exact absurd (Fin.ext (by rw [boxVertex_val]; omega)) hNe0
        · omega
        · omega
      exact (mem_legalMoves_boxPrec_iff.mp heLeg).2 (boxVertex i 0) ha0U
        ((boxOf_boxVertex i 0).trans hei.symm) (by rw [boxRank_boxVertex_zero]; omega)
    rw [heEq0]
    refine ⟨litVertex i (τ i), mem_legalMoves_boxPrec_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      rcases Finset.mem_union.mp h with hA | hE
      · have : litVertex i (τ i) ∈ A ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hA, mem_boxFinset_litVertex i (τ i)⟩
        rw [hAi] at this; exact Finset.notMem_empty _ this
      · rcases Finset.mem_insert.mp hE with hEq | hE0
        · exact boxVertex_zero_ne_litVertex_local i (τ i) hEq.symm
        · have : litVertex i (τ i) ∈ E ∩ boxFinset i :=
            Finset.mem_inter.mpr ⟨hE0, mem_boxFinset_litVertex i (τ i)⟩
          rw [hEi] at this; exact Finset.notMem_empty _ this
    · intro u hu hBox hRank
      rw [boxOf_litVertex] at hBox
      rw [boxRank_litVertex] at hRank
      have huNot : u ∉ A ∪ insert (boxVertex i 0) E := (Finset.mem_sdiff.mp hu).2
      have huNe0 : u ≠ boxVertex i 0 := fun hEq ↦
        huNot (Finset.mem_union_right A (hEq ▸ Finset.mem_insert_self (boxVertex i 0) E))
      have huMod0 : u.1 % 4 = 0 := by
        rw [boxRank_def] at hRank; split_ifs at hRank with hMod <;> omega
      have hd := Nat.div_add_mod u.1 4
      have hDiv : u.1 / 4 = i.1 := boxOf_val u ▸ congrArg Fin.val hBox
      exact huNe0 (Fin.ext (by rw [boxVertex_val]; omega))
    · intro k
      by_cases hk : k = i
      · rcases hk with rfl
        right; left
        refine ⟨?_, ?_⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxA, hxk⟩
            · rfl
            · have : x ∈ A ∩ boxFinset k := Finset.mem_inter.mpr ⟨hxA, hxk⟩
              rw [hAi] at this; exact absurd this (Finset.notMem_empty x)
          · rintro rfl; exact ⟨Or.inl rfl, mem_boxFinset_litVertex k (τ k)⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxE, hxk⟩
            · rfl
            · have : x ∈ E ∩ boxFinset k := Finset.mem_inter.mpr ⟨hxE, hxk⟩
              rw [hEi] at this; exact absurd this (Finset.notMem_empty x)
          · rintro rfl; exact ⟨Or.inl rfl, mem_boxFinset_boxVertex k 0⟩
      · have hNotLit : litVertex i (τ i) ∉ boxFinset k := fun h ↦
          hk (((mem_boxFinset_iff k _).mp h).symm.trans (boxOf_litVertex i (τ i)))
        have hNot0 : boxVertex i 0 ∉ boxFinset k := fun h ↦
          hk (((mem_boxFinset_iff k _).mp h).symm.trans (boxOf_boxVertex i 0))
        have hAk : insert (litVertex i (τ i)) A ∩ boxFinset k = A ∩ boxFinset k := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hNotLit (hEq ▸ hxk)), hxk⟩,
            fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
        have hEk : insert (boxVertex i 0) E ∩ boxFinset k = E ∩ boxFinset k := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hNot0 (hEq ▸ hxk)), hxk⟩,
            fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
        rw [hAk, hEk]; exact hAlign k
  · have hNotLitU : litVertex i (!τ i) ∈ Finset.univ \ (A ∪ E) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      rcases Finset.mem_union.mp h with hA | hE
      · have : litVertex i (!τ i) ∈ A ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hA, mem_boxFinset_litVertex i (!τ i)⟩
        rw [hAi, Finset.mem_singleton] at this
        exact litVertex_ne_litVertex_not i (τ i) this.symm
      · have : litVertex i (!τ i) ∈ E ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hE, mem_boxFinset_litVertex i (!τ i)⟩
        rw [hEi, Finset.mem_singleton] at this
        exact boxVertex_zero_ne_litVertex_local i (!τ i) this.symm
    have heEqNot : e = litVertex i (!τ i) := by
      by_contra hNeNot
      have heNe0 : e ≠ boxVertex i 0 := fun hEq ↦ heNot (Finset.mem_union_right A (by
        have : boxVertex i 0 ∈ E ∩ boxFinset i := by rw [hEi]; exact Finset.mem_singleton_self _
        rw [hEq]; exact (Finset.mem_inter.mp this).1))
      have heNeLit : e ≠ litVertex i (τ i) := fun hEq ↦ heNot (Finset.mem_union_left E (by
        have : litVertex i (τ i) ∈ A ∩ boxFinset i := by rw [hAi]; exact Finset.mem_singleton_self _
        rw [hEq]; exact (Finset.mem_inter.mp this).1))
      have hMod : e.1 % 4 < 4 := Nat.mod_lt e.1 (by omega)
      have hd := Nat.div_add_mod e.1 4
      have hDiv : e.1 / 4 = i.1 := boxOf_val e ▸ congrArg Fin.val hei
      have heEq3 : e = boxVertex i 3 := by
        rcases (by omega : e.1 % 4 = 0 ∨ e.1 % 4 = 1 ∨ e.1 % 4 = 2 ∨ e.1 % 4 = 3) with
          h0 | h1 | h2 | h3
        · exact absurd (Fin.ext (by rw [boxVertex_val]; omega)) heNe0
        · have hLit1 := litVertex_val i (τ i)
          have hLit2 := litVertex_val i (!τ i)
          cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
          · exact absurd (Fin.ext (by simp only [hτ, Bool.not_false, hLit2]; omega)) hNeNot
          · exact absurd (Fin.ext (by simp only [hτ, hLit1]; omega)) heNeLit
        · have hLit1 := litVertex_val i (τ i)
          have hLit2 := litVertex_val i (!τ i)
          cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
          · exact absurd (Fin.ext (by simp only [hτ, hLit1]; omega)) heNeLit
          · exact absurd (Fin.ext (by simp only [hτ, Bool.not_true, hLit2]; omega)) hNeNot
        · exact Fin.ext (by rw [boxVertex_val]; omega)
      rw [heEq3] at heLeg
      exact (mem_legalMoves_boxPrec_iff.mp heLeg).2 (litVertex i (!τ i)) hNotLitU
        ((boxOf_litVertex i (!τ i)).trans (boxOf_boxVertex i 3).symm)
        (by rw [boxRank_litVertex, boxRank_boxVertex_three]; omega)
    rw [heEqNot]
    refine ⟨boxVertex i 3, mem_legalMoves_boxPrec_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      rcases Finset.mem_union.mp h with hA | hE
      · have : boxVertex i 3 ∈ A ∩ boxFinset i :=
          Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 3⟩
        rw [hAi, Finset.mem_singleton] at this
        exact litVertex_ne_boxVertex_three i (τ i) this.symm
      · rcases Finset.mem_insert.mp hE with hEq | hE0
        · exact litVertex_ne_boxVertex_three i (!τ i) hEq.symm
        · have : boxVertex i 3 ∈ E ∩ boxFinset i :=
            Finset.mem_inter.mpr ⟨hE0, mem_boxFinset_boxVertex i 3⟩
          rw [hEi, Finset.mem_singleton] at this
          exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
    · intro u hu hBox hRank
      have hBoxI : boxOf u = i := hBox.trans (boxOf_boxVertex i 3)
      have huNot : u ∉ A ∪ insert (litVertex i (!τ i)) E := (Finset.mem_sdiff.mp hu).2
      have huMem : u ∈ boxFinset i := (mem_boxFinset_iff i u).mpr hBoxI
      have huNotA : u ∉ A ∩ boxFinset i := fun h ↦
        huNot (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
      have huNotE : u ∉ E ∩ boxFinset i := fun h ↦
        huNot (Finset.mem_union_right A (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1))
      rw [hAi, Finset.mem_singleton] at huNotA
      rw [hEi, Finset.mem_singleton] at huNotE
      have huNeNot : u ≠ litVertex i (!τ i) := fun hEq ↦
        huNot (Finset.mem_union_right A (hEq ▸ Finset.mem_insert_self (litVertex i (!τ i)) E))
      have hMod : u.1 % 4 < 4 := Nat.mod_lt u.1 (by omega)
      have hd := Nat.div_add_mod u.1 4
      have hDiv : u.1 / 4 = i.1 := boxOf_val u ▸ congrArg Fin.val hBoxI
      rcases (by omega : u.1 % 4 = 0 ∨ u.1 % 4 = 1 ∨ u.1 % 4 = 2 ∨ u.1 % 4 = 3) with
        h0 | h1 | h2 | h3
      · exact huNotE (Fin.ext (by rw [boxVertex_val]; omega))
      · have hLit1 := litVertex_val i (τ i)
        have hLit2 := litVertex_val i (!τ i)
        cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
        · exact huNeNot (Fin.ext (by simp only [hτ, Bool.not_false, hLit2]; omega))
        · exact huNotA (Fin.ext (by simp only [hτ, hLit1]; omega))
      · have hLit1 := litVertex_val i (τ i)
        have hLit2 := litVertex_val i (!τ i)
        cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
        · exact huNotA (Fin.ext (by simp only [hτ, hLit1]; omega))
        · exact huNeNot (Fin.ext (by simp only [hτ, Bool.not_true, hLit2]; omega))
      · have huEq3 : u = boxVertex i 3 := Fin.ext (by rw [boxVertex_val]; omega)
        rw [huEq3] at hRank
        exact Nat.lt_irrefl _ hRank
    · intro k
      by_cases hk : k = i
      · rcases hk with rfl
        right; right
        refine ⟨?_, ?_⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxA, hxk⟩
            · exact Or.inr rfl
            · have : x ∈ A ∩ boxFinset k := Finset.mem_inter.mpr ⟨hxA, hxk⟩
              rw [hAi, Finset.mem_singleton] at this; exact Or.inl this
          · rintro (rfl | rfl)
            · have : litVertex k (τ k) ∈ A ∩ boxFinset k := by
                rw [hAi]; exact Finset.mem_singleton_self _
              exact ⟨Or.inr (Finset.mem_inter.mp this).1, mem_boxFinset_litVertex k (τ k)⟩
            · exact ⟨Or.inl rfl, mem_boxFinset_boxVertex k 3⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxE, hxk⟩
            · exact Or.inr rfl
            · have : x ∈ E ∩ boxFinset k := Finset.mem_inter.mpr ⟨hxE, hxk⟩
              rw [hEi, Finset.mem_singleton] at this; exact Or.inl this
          · rintro (rfl | rfl)
            · have : boxVertex k 0 ∈ E ∩ boxFinset k := by
                rw [hEi]; exact Finset.mem_singleton_self _
              exact ⟨Or.inr (Finset.mem_inter.mp this).1, mem_boxFinset_boxVertex k 0⟩
            · exact ⟨Or.inl rfl, mem_boxFinset_litVertex k (!τ k)⟩
      · have hNot3 : boxVertex i 3 ∉ boxFinset k := fun h ↦
          hk (((mem_boxFinset_iff k _).mp h).symm.trans (boxOf_boxVertex i 3))
        have hNotLit : litVertex i (!τ i) ∉ boxFinset k := fun h ↦
          hk (((mem_boxFinset_iff k _).mp h).symm.trans (boxOf_litVertex i (!τ i)))
        have hAk : insert (boxVertex i 3) A ∩ boxFinset k = A ∩ boxFinset k := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hNot3 (hEq ▸ hxk)), hxk⟩,
            fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
        have hEk : insert (litVertex i (!τ i)) E ∩ boxFinset k = E ∩ boxFinset k := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hNotLit (hEq ▸ hxk)), hxk⟩,
            fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
        rw [hAk, hEk]; exact hAlign k
  · exfalso
    have hUnion : (A ∪ E) ∩ boxFinset i = boxFinset i := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun h ↦ h.2, fun hxi ↦ ⟨?_, hxi⟩⟩
      have hAiMem : x ∈ A ∩ boxFinset i ↔ x = litVertex i (τ i) ∨ x = boxVertex i 3 := by
        rw [hAi]; simp
      have hEiMem : x ∈ E ∩ boxFinset i ↔ x = boxVertex i 0 ∨ x = litVertex i (!τ i) := by
        rw [hEi]; simp
      have hBoxX : boxOf x = i := (mem_boxFinset_iff i x).mp hxi
      have hMod : x.1 % 4 < 4 := Nat.mod_lt x.1 (by omega)
      have hd := Nat.div_add_mod x.1 4
      have hDiv : x.1 / 4 = i.1 := boxOf_val x ▸ congrArg Fin.val hBoxX
      rcases (by omega : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3) with
        h0 | h1 | h2 | h3
      · right; exact (Finset.mem_inter.mp (hEiMem.mpr (Or.inl
          (Fin.ext (by rw [boxVertex_val]; omega))))).1
      · have hLit1 := litVertex_val i (τ i)
        have hLit2 := litVertex_val i (!τ i)
        cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
        · right; exact (Finset.mem_inter.mp (hEiMem.mpr (Or.inr
            (Fin.ext (by simp only [hτ, Bool.not_false, hLit2]; omega))))).1
        · left; exact (Finset.mem_inter.mp (hAiMem.mpr (Or.inl
            (Fin.ext (by simp only [hτ, hLit1]; omega))))).1
      · have hLit1 := litVertex_val i (τ i)
        have hLit2 := litVertex_val i (!τ i)
        cases hτ : τ i <;> simp only [hτ, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hLit1 hLit2
        · left; exact (Finset.mem_inter.mp (hAiMem.mpr (Or.inl
            (Fin.ext (by simp only [hτ, hLit1]; omega))))).1
        · right; exact (Finset.mem_inter.mp (hEiMem.mpr (Or.inr
            (Fin.ext (by simp only [hτ, Bool.not_true, hLit2]; omega))))).1
      · left; exact (Finset.mem_inter.mp (hAiMem.mpr (Or.inr
          (Fin.ext (by rw [boxVertex_val]; omega))))).1
    have : e ∈ (A ∪ E) ∩ boxFinset i := by rw [hUnion]; exact heiMem
    exact heNot (Finset.mem_inter.mp this).1

private lemma restrictedAvoiderWinsFrom_of_boxAligned (Φ : Computability.ThreeSATInstance)
    {τ : Fin Φ.numVars → Bool} (hSat : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ∀ (rem : ℕ) (A E : Finset (Fin (4 * Φ.numVars))),
      (Finset.univ \ (A ∪ E)).card = rem →
      BoxAlignedWithAssignment τ A E →
      Combinatorics.RestrictedAvoiderWinsFrom Finset.univ (boxPrec Φ.numVars)
        (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) false A E := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro A E hRem hAlign
    by_cases hEmpty : Finset.univ \ (A ∪ E) = ∅
    · refine Combinatorics.RestrictedAvoiderWinsFrom.terminal hEmpty fun hLose ↦ ?_
      rw [Combinatorics.subsetAvoiderLoses_iff] at hLose
      obtain ⟨p, hpMem, hCard⟩ := hLose
      rw [mem_constructionSubsetFamily_iff] at hpMem
      have hFull : ∀ i : Fin Φ.numVars,
          A ∩ boxFinset i = {litVertex i (τ i), boxVertex i 3} ∧
            E ∩ boxFinset i = {boxVertex i 0, litVertex i (!τ i)} := by
        intro i
        rcases hAlign i with ⟨hAi, hEi⟩ | ⟨hAi, hEi⟩ | hBoth
        · exfalso
          have h3 : boxVertex i 3 ∈ Finset.univ \ (A ∪ E) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
            rcases Finset.mem_union.mp h with hA | hE
            · have : boxVertex i 3 ∈ A ∩ boxFinset i :=
                Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 3⟩
              rw [hAi] at this; exact Finset.notMem_empty _ this
            · have : boxVertex i 3 ∈ E ∩ boxFinset i :=
                Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 3⟩
              rw [hEi] at this; exact Finset.notMem_empty _ this
          rw [hEmpty] at h3; exact Finset.notMem_empty _ h3
        · exfalso
          have h3 : boxVertex i 3 ∈ Finset.univ \ (A ∪ E) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
            rcases Finset.mem_union.mp h with hA | hE
            · have : boxVertex i 3 ∈ A ∩ boxFinset i :=
                Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 3⟩
              rw [hAi, Finset.mem_singleton] at this
              exact litVertex_ne_boxVertex_three i (τ i) this.symm
            · have : boxVertex i 3 ∈ E ∩ boxFinset i :=
                Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 3⟩
              rw [hEi, Finset.mem_singleton] at this
              exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
          rw [hEmpty] at h3; exact Finset.notMem_empty _ h3
        · exact hBoth
      rcases hpMem with ⟨i, rfl⟩ | ⟨c, hc, rfl⟩
      · obtain ⟨hAi, _⟩ := hFull i
        rw [hAi] at hCard
        have hLe : ({litVertex i (τ i), boxVertex i 3} :
            Finset (Fin (4 * Φ.numVars))).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      · dsimp only at hCard
        have hSub : clauseLosingSet Φ.numVars c ⊆ A :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hCard) ▸
            Finset.inter_subset_left
        have hLitNotMem : ∀ (idx : Fin Φ.numVars) (pol : Bool),
            τ idx = pol → litVertex idx (!pol) ∉ A := by
          intro idx pol hEq hMemA
          have hMemInter : litVertex idx (!pol) ∈ A ∩ boxFinset idx :=
            Finset.mem_inter.mpr ⟨hMemA, mem_boxFinset_litVertex idx (!pol)⟩
          rw [(hFull idx).1, hEq, Finset.mem_insert, Finset.mem_singleton] at hMemInter
          rcases hMemInter with h1 | h2
          · exact litVertex_ne_litVertex_not idx pol h1.symm
          · exact litVertex_ne_boxVertex_three idx (!pol) h2
        rcases Computability.ThreeSATClause.satisfies_iff.mp (hSat c hc) with h1 | h2 | h3
        · exact hLitNotMem c.1.1 c.1.2 h1 (hSub (by rw [clauseLosingSet_def]; simp))
        · exact hLitNotMem c.2.1.1 c.2.1.2 h2 (hSub (by rw [clauseLosingSet_def]; simp))
        · exact hLitNotMem c.2.2.1 c.2.2.2 h3 (hSub (by rw [clauseLosingSet_def]; simp))
    · have hne : (Finset.univ \ (A ∪ E)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      refine Combinatorics.RestrictedAvoiderWinsFrom.enforcerStep hne fun e heLeg ↦ ?_
      have heU := Combinatorics.legalMoves_subset (boxPrec Φ.numVars) _ heLeg
      obtain ⟨m, hmLeg, hAlign'⟩ := boxAligned_step hAlign heLeg
      have hmU := Combinatorics.legalMoves_subset (boxPrec Φ.numVars) _ hmLeg
      refine Combinatorics.RestrictedAvoiderWinsFrom.avoiderStep m hmLeg
        (ih _ ?_ (insert m A) (insert e E) rfl hAlign')
      calc (Finset.univ \ (insert m A ∪ insert e E)).card
        _ < (Finset.univ \ (A ∪ insert e E)).card := card_sdiff_insert_left_lt_eq hmU
        _ < (Finset.univ \ (A ∪ E)).card := card_sdiff_insert_right_lt_eq heU
        _ = rem := hRem

/-- **Satisfiability Implies Avoider Wins** (`\label{sec:NP}`, *"Satisfiability implies Avoider
wins"*): if the 3-SAT instance `Φ` is satisfiable, then Avoider has a winning strategy in the
Enforcer-first strict Avoider–Enforcer game `threeSATToAvoiderEnforcer Φ`. -/
theorem avoiderWins_threeSATToAvoiderEnforcer_of_isSatisfiable
    {Φ : Computability.ThreeSATInstance} (hSat : Φ.IsSatisfiable) :
    Combinatorics.AvoiderWins Finset.univ
      (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets)) false := by
  obtain ⟨τ, hτ⟩ := Computability.ThreeSATInstance.isSatisfiable_iff.mp hSat
  refine (restrictedAvoiderWins_iff_avoiderWins_construction Φ false).mp ?_
  exact restrictedAvoiderWinsFrom_of_boxAligned Φ hτ _ ∅ ∅ rfl fun i ↦ Or.inl ⟨by simp, by simp⟩

private lemma exists_terminal_from_restrictedAvoiderWins (Φ : Computability.ThreeSATInstance)
    (hWin : Combinatorics.RestrictedAvoiderWins Finset.univ (boxPrec Φ.numVars)
      (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) false) :
    ∃ A : Finset (Fin (4 * Φ.numVars)),
      ¬ Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ) A ∧
      ∀ i : Fin Φ.numVars,
        boxVertex i 3 ∈ A ∧ (boxVertex i 1 ∈ A ↔ boxVertex i 2 ∉ A) := by
  set n := Φ.numVars
  set Loses := Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)
  have hBox : ∀ (k : Fin n) (S : Finset (Fin (4 * n))),
      3 ≤ (S ∩ boxFinset k).card → Loses S := fun k S hk ↦
    (Combinatorics.subsetAvoiderLoses_iff _ S).mpr
      ⟨(boxFinset k, 3), (mem_constructionSubsetFamily_iff Φ _).mpr (Or.inl ⟨k, rfl⟩), hk⟩
  have hPhase1 : ∀ k ≤ n, ∃ A E : Finset (Fin (4 * n)),
      Disjoint A E ∧
      BalancedBoxes A E ∧
      Combinatorics.RestrictedAvoiderWinsFrom Finset.univ (boxPrec n) Loses false A E ∧
      (∀ i : Fin n, i.1 < k →
        boxVertex i 0 ∈ E ∧
        ((A ∩ boxFinset i = {boxVertex i 1} ∧ E ∩ boxFinset i = {boxVertex i 0}) ∨
         (A ∩ boxFinset i = {boxVertex i 2} ∧ E ∩ boxFinset i = {boxVertex i 0}))) ∧
      (∀ i : Fin n, k ≤ i.1 → A ∩ boxFinset i = ∅ ∧ E ∩ boxFinset i = ∅) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, ∅, Finset.disjoint_empty_left ∅, balancedBoxes_empty n, hWin,
        fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ⟨by simp, by simp⟩⟩
    | succ k ih =>
      intro hkSn
      obtain ⟨A, E, hDisj, hBal, hWinK, hDone, hRest⟩ := ih (Nat.le_of_succ_le hkSn)
      let i : Fin n := ⟨k, hkSn⟩
      obtain ⟨hAi0, hEi0⟩ := hRest i le_rfl
      have ha0Leg : boxVertex i 0 ∈
          Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ E)) := by
        refine mem_legalMoves_boxPrec_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩,
          fun u _ _ hRank ↦ ?_⟩
        · rcases Finset.mem_union.mp h with hA | hE
          · have : boxVertex i 0 ∈ A ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 0⟩
            rw [hAi0] at this; exact Finset.notMem_empty _ this
          · have : boxVertex i 0 ∈ E ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 0⟩
            rw [hEi0] at this; exact Finset.notMem_empty _ this
        · rw [boxRank_boxVertex_zero] at hRank
          omega
      have ha0U := Combinatorics.legalMoves_subset (boxPrec n) _ ha0Leg
      have hne : (Finset.univ \ (A ∪ E)).Nonempty := ⟨boxVertex i 0, ha0U⟩
      have hAfterE := (Combinatorics.restrictedAvoiderWinsFrom_false_iff hne).mp hWinK
        (boxVertex i 0) ha0Leg
      have h1U : boxVertex i 1 ∈ Finset.univ \ (A ∪ insert (boxVertex i 0) E) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
        rcases Finset.mem_union.mp h with hA | hE
        · have : boxVertex i 1 ∈ A ∩ boxFinset i :=
            Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 1⟩
          rw [hAi0] at this; exact Finset.notMem_empty _ this
        · rcases Finset.mem_insert.mp hE with hEq | hE0
          · exact absurd (boxVertex_eq_iff.mp hEq).2 (by decide)
          · have : boxVertex i 1 ∈ E ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hE0, mem_boxFinset_boxVertex i 1⟩
            rw [hEi0] at this; exact Finset.notMem_empty _ this
      obtain ⟨m, hmLeg, hmWin⟩ :=
        (Combinatorics.restrictedAvoiderWinsFrom_true_iff ⟨boxVertex i 1, h1U⟩).mp hAfterE
      have hmU := Combinatorics.legalMoves_subset (boxPrec n) _ hmLeg
      have hmBox : boxOf m = i :=
        (enforcer_in_box_forces_restricted_avoider_same_box
          hBox hDisj hBal ha0Leg hmLeg hmWin).trans (boxOf_boxVertex i 0)
      have hmNot : m ∉ A ∪ insert (boxVertex i 0) E := (Finset.mem_sdiff.mp hmU).2
      have hmNe0 : m ≠ boxVertex i 0 := fun hEq ↦
        hmNot (Finset.mem_union_right A (hEq ▸ Finset.mem_insert_self (boxVertex i 0) E))
      have hmNe3 : m ≠ boxVertex i 3 := fun hEq ↦ by
        subst hEq
        exact (mem_legalMoves_boxPrec_iff.mp hmLeg).2 (boxVertex i 1) h1U (by simp) (by
          rw [boxRank_boxVertex_three, boxRank_def, boxVertex_val, Nat.mul_add_mod]; decide)
      have hMod : m.1 % 4 < 4 := Nat.mod_lt m.1 (by omega)
      have hd := Nat.div_add_mod m.1 4
      have hDiv : m.1 / 4 = i.1 := boxOf_val m ▸ congrArg Fin.val hmBox
      have hm12 : m = boxVertex i 1 ∨ m = boxVertex i 2 := by
        rcases (by omega : m.1 % 4 = 0 ∨ m.1 % 4 = 1 ∨ m.1 % 4 = 2 ∨ m.1 % 4 = 3) with
          h0 | h1 | h2 | h3
        · exact absurd (Fin.ext (by rw [boxVertex_val]; omega)) hmNe0
        · exact Or.inl (Fin.ext (by rw [boxVertex_val]; omega))
        · exact Or.inr (Fin.ext (by rw [boxVertex_val]; omega))
        · exact absurd (Fin.ext (by rw [boxVertex_val]; omega)) hmNe3
      have heNot : boxVertex i 0 ∉ A ∪ E := (Finset.mem_sdiff.mp ha0U).2
      refine ⟨insert m A, insert (boxVertex i 0) E,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hmNot (Finset.mem_union_right A h),
          Finset.disjoint_insert_right.mpr ⟨fun h ↦ heNot (Finset.mem_union_left E h), hDisj⟩⟩,
        hBal.insert_same_box heNot hmNot (hmBox.trans (boxOf_boxVertex i 0).symm), hmWin, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j.1 < k
        · obtain ⟨heJ, hCaseJ⟩ := hDone j hjk
          have hjNeI : j ≠ i := fun hEq ↦ by
            have := congrArg Fin.val hEq; dsimp [i] at this; omega
          have hmNotJ : m ∉ boxFinset j := fun h ↦
            hjNeI (((mem_boxFinset_iff j m).mp h).symm.trans hmBox)
          have haNotJ : boxVertex i 0 ∉ boxFinset j := fun h ↦
            hjNeI (((mem_boxFinset_iff j _).mp h).symm.trans (boxOf_boxVertex i 0))
          have hAJ : insert m A ∩ boxFinset j = A ∩ boxFinset j := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hmNotJ (hEq ▸ hxj)), hxj⟩,
              fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
          have hEJ : insert (boxVertex i 0) E ∩ boxFinset j = E ∩ boxFinset j := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ haNotJ (hEq ▸ hxj)), hxj⟩,
              fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
          rw [hAJ, hEJ]
          exact ⟨Finset.mem_insert_of_mem heJ, hCaseJ⟩
        · have hji : j = i := Fin.ext (by dsimp [i]; omega)
          subst hji
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          have hEBox : insert (boxVertex i 0) E ∩ boxFinset i = {boxVertex i 0} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hx, hxi⟩ ↦ hx.resolve_right fun hxE ↦ ?_,
              fun hEq ↦ ⟨Or.inl hEq, hEq ▸ mem_boxFinset_boxVertex i 0⟩⟩
            have : x ∈ E ∩ boxFinset i := Finset.mem_inter.mpr ⟨hxE, hxi⟩
            rw [hEi0] at this; exact Finset.notMem_empty x this
          have hABox : insert m A ∩ boxFinset i = {m} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hx, hxi⟩ ↦ hx.resolve_right fun hxA ↦ ?_,
              fun hEq ↦ ⟨Or.inl hEq, (mem_boxFinset_iff i x).mpr (hEq ▸ hmBox)⟩⟩
            have : x ∈ A ∩ boxFinset i := Finset.mem_inter.mpr ⟨hxA, hxi⟩
            rw [hAi0] at this; exact Finset.notMem_empty x this
          rw [hABox, hEBox]
          rcases hm12 with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · intro j hj
        have hjNeI : j ≠ i := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp [i] at this; omega
        have hmNotJ : m ∉ boxFinset j := fun h ↦
          hjNeI (((mem_boxFinset_iff j m).mp h).symm.trans hmBox)
        have haNotJ : boxVertex i 0 ∉ boxFinset j := fun h ↦
          hjNeI (((mem_boxFinset_iff j _).mp h).symm.trans (boxOf_boxVertex i 0))
        have hAJ : insert m A ∩ boxFinset j = A ∩ boxFinset j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hmNotJ (hEq ▸ hxj)), hxj⟩,
            fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
        have hEJ : insert (boxVertex i 0) E ∩ boxFinset j = E ∩ boxFinset j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ haNotJ (hEq ▸ hxj)), hxj⟩,
            fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
        rw [hAJ, hEJ]
        exact hRest j (Nat.le_of_succ_le hj)
  obtain ⟨A₁, E₁, hDisj₁, hBal₁, hWin₁, hBoxes₁, _⟩ := hPhase1 n le_rfl
  have hPhase2 : ∀ k ≤ n, ∃ A E : Finset (Fin (4 * n)),
      Disjoint A E ∧
      BalancedBoxes A E ∧
      Combinatorics.RestrictedAvoiderWinsFrom Finset.univ (boxPrec n) Loses false A E ∧
      (∀ i : Fin n, i.1 < k →
        boxVertex i 3 ∈ A ∧ (boxVertex i 1 ∈ A ↔ boxVertex i 2 ∉ A) ∧
        (A ∪ E) ∩ boxFinset i = boxFinset i) ∧
      (∀ i : Fin n, k ≤ i.1 →
        (A ∩ boxFinset i = {boxVertex i 1} ∧ E ∩ boxFinset i = {boxVertex i 0}) ∨
        (A ∩ boxFinset i = {boxVertex i 2} ∧ E ∩ boxFinset i = {boxVertex i 0})) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨A₁, E₁, hDisj₁, hBal₁, hWin₁,
        fun i hi ↦ absurd hi (Nat.not_lt_zero _),
        fun i _ ↦ (hBoxes₁ i i.2).2⟩
    | succ k ih =>
      intro hkSn
      obtain ⟨A, E, hDisj, hBal, hWinK, hFull, hHalf⟩ := ih (Nat.le_of_succ_le hkSn)
      let i : Fin n := ⟨k, hkSn⟩
      have hHalfI := hHalf i le_rfl
      obtain ⟨e, heBox, heUnclaimed, heRank1, hChoice⟩ :
          ∃ e : Fin (4 * n), boxOf e = i ∧ e ∈ Finset.univ \ (A ∪ E) ∧ boxRank e = 1 ∧
            ((A ∩ boxFinset i = {boxVertex i 1} ∧ e = boxVertex i 2) ∨
             (A ∩ boxFinset i = {boxVertex i 2} ∧ e = boxVertex i 1)) := by
        rcases hHalfI with ⟨hAi, hEi⟩ | ⟨hAi, hEi⟩
        · refine ⟨boxVertex i 2, boxOf_boxVertex i 2,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩,
            by rw [boxRank_def, boxVertex_val, Nat.mul_add_mod]; decide,
            Or.inl ⟨hAi, rfl⟩⟩
          rcases Finset.mem_union.mp h with hA | hE
          · have : boxVertex i 2 ∈ A ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 2⟩
            rw [hAi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
          · have : boxVertex i 2 ∈ E ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 2⟩
            rw [hEi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
        · refine ⟨boxVertex i 1, boxOf_boxVertex i 1,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩,
            by rw [boxRank_def, boxVertex_val, Nat.mul_add_mod]; decide,
            Or.inr ⟨hAi, rfl⟩⟩
          rcases Finset.mem_union.mp h with hA | hE
          · have : boxVertex i 1 ∈ A ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 1⟩
            rw [hAi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
          · have : boxVertex i 1 ∈ E ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hE, mem_boxFinset_boxVertex i 1⟩
            rw [hEi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
      have heLeg : e ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ E)) := by
        refine mem_legalMoves_boxPrec_iff.mpr ⟨heUnclaimed, fun u hu hBoxU hRank ↦ ?_⟩
        have huNot : u ∉ A ∪ E := (Finset.mem_sdiff.mp hu).2
        have hEi : E ∩ boxFinset i = {boxVertex i 0} := hHalfI.elim And.right And.right
        have huMod0 : u.1 % 4 = 0 := by
          rw [boxRank_def] at hRank; split_ifs at hRank with hMod <;> omega
        have hd := Nat.div_add_mod u.1 4
        have hDiv : u.1 / 4 = i.1 := boxOf_val u ▸ congrArg Fin.val (hBoxU.trans heBox)
        have huEq0 : u = boxVertex i 0 := Fin.ext (by rw [boxVertex_val]; omega)
        subst huEq0
        have : boxVertex i 0 ∈ E ∩ boxFinset i := by rw [hEi]; exact Finset.mem_singleton_self _
        exact huNot (Finset.mem_union_right A (Finset.mem_inter.mp this).1)
      have hne : (Finset.univ \ (A ∪ E)).Nonempty := ⟨e, heUnclaimed⟩
      have hAfterE := (Combinatorics.restrictedAvoiderWinsFrom_false_iff hne).mp hWinK e heLeg
      have h3U : boxVertex i 3 ∈ Finset.univ \ (A ∪ insert e E) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
        rcases Finset.mem_union.mp h with hA | hE
        · have : boxVertex i 3 ∈ A ∩ boxFinset i :=
            Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 3⟩
          rcases hHalfI with ⟨hAi, _⟩ | ⟨hAi, _⟩
          · rw [hAi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
          · rw [hAi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
        · rcases Finset.mem_insert.mp hE with rfl | hE0
          · rw [boxRank_boxVertex_three] at heRank1; omega
          · have hEi : E ∩ boxFinset i = {boxVertex i 0} := hHalfI.elim And.right And.right
            have : boxVertex i 3 ∈ E ∩ boxFinset i :=
              Finset.mem_inter.mpr ⟨hE0, mem_boxFinset_boxVertex i 3⟩
            rw [hEi, Finset.mem_singleton] at this
            exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
      obtain ⟨m, hmLeg, hmWin⟩ :=
        (Combinatorics.restrictedAvoiderWinsFrom_true_iff ⟨boxVertex i 3, h3U⟩).mp hAfterE
      have hmU := Combinatorics.legalMoves_subset (boxPrec n) _ hmLeg
      have hmBox : boxOf m = i :=
        (enforcer_in_box_forces_restricted_avoider_same_box hBox hDisj hBal heLeg hmLeg hmWin).trans
          heBox
      have hmEq3 : m = boxVertex i 3 := by
        have hmNot : m ∉ A ∪ insert e E := (Finset.mem_sdiff.mp hmU).2
        have hEi : E ∩ boxFinset i = {boxVertex i 0} := hHalfI.elim And.right And.right
        have hmNe0 : m ≠ boxVertex i 0 := fun hEq ↦ hmNot (Finset.mem_union_right A
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp (by rw [hEi]; simp [hEq])).1))
        have hmNeE : m ≠ e := fun hEq ↦
          hmNot (Finset.mem_union_right A (hEq ▸ Finset.mem_insert_self e E))
        have hmNeA : ∀ x ∈ A ∩ boxFinset i, m ≠ x := fun x hx hEq ↦
          hmNot (Finset.mem_union_left _ (hEq ▸ (Finset.mem_inter.mp hx).1))
        have hMod : m.1 % 4 < 4 := Nat.mod_lt m.1 (by omega)
        have hd := Nat.div_add_mod m.1 4
        have hDiv : m.1 / 4 = i.1 := boxOf_val m ▸ congrArg Fin.val hmBox
        rcases (by omega : m.1 % 4 = 0 ∨ m.1 % 4 = 1 ∨ m.1 % 4 = 2 ∨ m.1 % 4 = 3) with
          h0 | h1 | h2 | h3
        · exact absurd (Fin.ext (by rw [boxVertex_val i 0]; omega)) hmNe0
        · rcases hChoice with ⟨hAi, rfl⟩ | ⟨hAi, rfl⟩
          · exact absurd (Fin.ext (by rw [boxVertex_val i 1]; omega))
              (hmNeA _ (by rw [hAi]; exact Finset.mem_singleton_self _))
          · exact absurd (Fin.ext (by rw [boxVertex_val i 1]; omega)) hmNeE
        · rcases hChoice with ⟨hAi, rfl⟩ | ⟨hAi, rfl⟩
          · exact absurd (Fin.ext (by rw [boxVertex_val i 2]; omega)) hmNeE
          · exact absurd (Fin.ext (by rw [boxVertex_val i 2]; omega))
              (hmNeA _ (by rw [hAi]; exact Finset.mem_singleton_self _))
        · exact Fin.ext (by rw [boxVertex_val i 3]; omega)
      subst hmEq3
      have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp heUnclaimed).2
      have hmNot : boxVertex i 3 ∉ A ∪ insert e E := (Finset.mem_sdiff.mp hmU).2
      refine ⟨insert (boxVertex i 3) A, insert e E,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hmNot (Finset.mem_union_right A h),
          Finset.disjoint_insert_right.mpr ⟨fun h ↦ heNot (Finset.mem_union_left E h), hDisj⟩⟩,
        hBal.insert_same_box heNot hmNot ((boxOf_boxVertex i 3).trans heBox.symm), hmWin, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j.1 < k
        · obtain ⟨h3J, h12J, hFullJ⟩ := hFull j hjk
          have hjNeI : j ≠ i := fun hEq ↦ by
            have := congrArg Fin.val hEq; dsimp [i] at this; omega
          have h3NotJ : boxVertex i 3 ∉ boxFinset j := fun h ↦
            hjNeI (((mem_boxFinset_iff j _).mp h).symm.trans (boxOf_boxVertex i 3))
          have heNotJ : e ∉ boxFinset j := fun h ↦
            hjNeI (((mem_boxFinset_iff j e).mp h).symm.trans heBox)
          have hAJ : insert (boxVertex i 3) A ∩ boxFinset j = A ∩ boxFinset j := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ h3NotJ (hEq ▸ hxj)), hxj⟩,
              fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
          have hEJ : insert e E ∩ boxFinset j = E ∩ boxFinset j := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ heNotJ (hEq ▸ hxj)), hxj⟩,
              fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
          refine ⟨Finset.mem_insert_of_mem h3J, ?_, ?_⟩
          · simp [boxVertex_eq_iff, hjNeI, h12J]
          · rw [Finset.union_inter_distrib_right, hAJ, hEJ,
              ← Finset.union_inter_distrib_right, hFullJ]
        · have hji : j = i := Fin.ext (by dsimp [i]; omega)
          subst hji
          have hEi : E ∩ boxFinset i = {boxVertex i 0} := hHalfI.elim And.right And.right
          refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
          · rcases hChoice with ⟨hAi, rfl⟩ | ⟨hAi, rfl⟩
            · have h1Mem : boxVertex i 1 ∈ A :=
                (Finset.mem_inter.mp (by rw [hAi]; exact Finset.mem_singleton_self _)).1
              have h2NotMem : boxVertex i 2 ∉ insert (boxVertex i 3) A := by
                simp only [Finset.mem_insert, boxVertex_eq_iff]
                rintro (h | hA)
                · exact absurd h.2 (by decide)
                · have : boxVertex i 2 ∈ A ∩ boxFinset i :=
                    Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 2⟩
                  rw [hAi, Finset.mem_singleton] at this
                  exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
              exact ⟨fun _ ↦ h2NotMem, fun _ ↦ Finset.mem_insert_of_mem h1Mem⟩
            · have h2Mem : boxVertex i 2 ∈ A :=
                (Finset.mem_inter.mp (by rw [hAi]; exact Finset.mem_singleton_self _)).1
              have h1NotMem : boxVertex i 1 ∉ insert (boxVertex i 3) A := by
                simp only [Finset.mem_insert, boxVertex_eq_iff]
                rintro (h | hA)
                · exact absurd h.2 (by decide)
                · have : boxVertex i 1 ∈ A ∩ boxFinset i :=
                    Finset.mem_inter.mpr ⟨hA, mem_boxFinset_boxVertex i 1⟩
                  rw [hAi, Finset.mem_singleton] at this
                  exact absurd (boxVertex_eq_iff.mp this).2 (by decide)
              exact ⟨fun h ↦ absurd h h1NotMem, fun h ↦ absurd (Finset.mem_insert_of_mem h2Mem) h⟩
          · ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, mem_boxFinset_iff]
            refine ⟨fun h ↦ h.2, fun hxi ↦ ⟨?_, hxi⟩⟩
            have hMod : x.1 % 4 < 4 := Nat.mod_lt x.1 (by omega)
            have hd := Nat.div_add_mod x.1 4
            have hDiv : x.1 / 4 = i.1 := boxOf_val x ▸ congrArg Fin.val hxi
            rcases (by omega : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3) with
              h0 | h1 | h2 | h3
            · have hx0 : x = boxVertex i 0 := Fin.ext (by rw [boxVertex_val i 0]; omega)
              subst hx0
              exact Or.inr (Or.inr (Finset.mem_inter.mp (by rw [hEi]; simp)).1)
            · have hx1 : x = boxVertex i 1 := Fin.ext (by rw [boxVertex_val i 1]; omega)
              subst hx1
              rcases hChoice with ⟨hAi, _⟩ | ⟨_, rfl⟩
              · exact Or.inl (Or.inr (Finset.mem_inter.mp (by rw [hAi]; simp)).1)
              · exact Or.inr (Or.inl rfl)
            · have hx2 : x = boxVertex i 2 := Fin.ext (by rw [boxVertex_val i 2]; omega)
              subst hx2
              rcases hChoice with ⟨_, rfl⟩ | ⟨hAi, _⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (Or.inr (Finset.mem_inter.mp (by rw [hAi]; simp)).1)
            · exact Or.inl (Or.inl (Fin.ext (by rw [boxVertex_val i 3]; omega)))
      · intro j hj
        have hjNeI : j ≠ i := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp [i] at this; omega
        have h3NotJ : boxVertex i 3 ∉ boxFinset j := fun h ↦
          hjNeI (((mem_boxFinset_iff j _).mp h).symm.trans (boxOf_boxVertex i 3))
        have heNotJ : e ∉ boxFinset j := fun h ↦
          hjNeI (((mem_boxFinset_iff j e).mp h).symm.trans heBox)
        have hAJ : insert (boxVertex i 3) A ∩ boxFinset j = A ∩ boxFinset j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ h3NotJ (hEq ▸ hxj)), hxj⟩,
            fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
        have hEJ : insert e E ∩ boxFinset j = E ∩ boxFinset j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ heNotJ (hEq ▸ hxj)), hxj⟩,
            fun ⟨hx, hxj⟩ ↦ ⟨Or.inr hx, hxj⟩⟩
        rw [hAJ, hEJ]
        exact hHalf j (Nat.le_of_succ_le hj)
  obtain ⟨A₂, E₂, _, _, hWin₂, hBoxes₂, _⟩ := hPhase2 n le_rfl
  have hEmpty : Finset.univ \ (A₂ ∪ E₂) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hFullBox := (hBoxes₂ (boxOf x) (boxOf x).2).2.2
    have hxMem : x ∈ (A₂ ∪ E₂) ∩ boxFinset (boxOf x) := by
      rw [hFullBox]; exact (mem_boxFinset_iff _ x).mpr rfl
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hxMem).1
  exact ⟨A₂, (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff hEmpty).mp hWin₂,
    fun i ↦ ⟨(hBoxes₂ i i.2).1, (hBoxes₂ i i.2).2.1⟩⟩

/-- **Avoider Wins Implies Satisfiability** (`\label{sec:NP}`, *"Avoider wins implies
satisfiability"*): if Avoider has a winning strategy in the Enforcer-first strict Avoider–Enforcer
game `threeSATToAvoiderEnforcer Φ`, then the 3-SAT instance `Φ` is satisfiable. -/
theorem isSatisfiable_of_avoiderWins_threeSATToAvoiderEnforcer
    {Φ : Computability.ThreeSATInstance}
    (hWin : Combinatorics.AvoiderWins Finset.univ
      (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets)) false) :
    Φ.IsSatisfiable := by
  have hRestrWin := (restrictedAvoiderWins_iff_avoiderWins_construction Φ false).mpr hWin
  obtain ⟨A, hSafe, hBoxProps⟩ := exists_terminal_from_restrictedAvoiderWins Φ hRestrWin
  classical
  refine Computability.ThreeSATInstance.isSatisfiable_iff.mpr
    ⟨fun i ↦ decide (boxVertex i 1 ∈ A), fun c hc ↦ ?_⟩
  have hNotLose : ¬ (clauseLosingSet Φ.numVars c ⊆ A) := fun hSub ↦
    hSafe ((Combinatorics.subsetAvoiderLoses_iff _ A).mpr
      ⟨(clauseLosingSet Φ.numVars c, (clauseLosingSet Φ.numVars c).card),
        (mem_constructionSubsetFamily_iff Φ _).mpr (Or.inr ⟨c, hc, rfl⟩),
        by dsimp only; rw [Finset.inter_eq_right.mpr hSub]⟩)
  have hLitSat : ∀ (i : Fin Φ.numVars) (pol : Bool),
      litVertex i (!pol) ∉ A → decide (boxVertex i 1 ∈ A) = pol := by
    intro i pol hNotMem
    cases pol
    · simp only [Bool.not_false, litVertex_true] at hNotMem
      simp [hNotMem]
    · simp only [Bool.not_true, litVertex_false] at hNotMem
      have h1Mem : boxVertex i 1 ∈ A := (hBoxProps i).2.mpr hNotMem
      simp [h1Mem]
  rw [clauseLosingSet_def] at hNotLose
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and] at hNotLose
  have hS1 : boxVertex c.1.1 3 ∈ A := (hBoxProps c.1.1).1
  have hS2 : boxVertex c.2.1.1 3 ∈ A := (hBoxProps c.2.1.1).1
  have hS3 : boxVertex c.2.2.1 3 ∈ A := (hBoxProps c.2.2.1).1
  by_cases hL1 : litVertex c.1.1 (!c.1.2) ∈ A
  · by_cases hL2 : litVertex c.2.1.1 (!c.2.1.2) ∈ A
    · have hL3 : litVertex c.2.2.1 (!c.2.2.2) ∉ A := hNotLose hS1 hS2 hS3 hL1 hL2
      exact Computability.ThreeSATClause.satisfies_iff.mpr
        (Or.inr (Or.inr (hLitSat c.2.2.1 c.2.2.2 hL3)))
    · exact Computability.ThreeSATClause.satisfies_iff.mpr
        (Or.inr (Or.inl (hLitSat c.2.1.1 c.2.1.2 hL2)))
  · exact Computability.ThreeSATClause.satisfies_iff.mpr
      (Or.inl (hLitSat c.1.1 c.1.2 hL1))

/-- **Full Reduction Equivalence (Enforcer-First)**: Avoider wins the Enforcer-first strict
Avoider–Enforcer game `threeSATToAvoiderEnforcer Φ` if and only if `Φ` is satisfiable. -/
theorem avoiderWins_threeSATToAvoiderEnforcer_iff (Φ : Computability.ThreeSATInstance) :
    Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets)) false ↔
      Φ.IsSatisfiable :=
  ⟨isSatisfiable_of_avoiderWins_threeSATToAvoiderEnforcer,
   avoiderWins_threeSATToAvoiderEnforcer_of_isSatisfiable⟩

/-- **Full Reduction Equivalence (Avoider-First)**: Avoider wins the Avoider-first strict
Avoider–Enforcer game `threeSATToAvoiderEnforcerAvoiderFirst Φ` if and only if `Φ` is
satisfiable. -/
theorem avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable
    (Φ : Computability.ThreeSATInstance) :
    Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses
          (Set.range (threeSATToAvoiderEnforcerAvoiderFirst Φ).sets)) true ↔
      Φ.IsSatisfiable :=
  (avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff Φ).trans
    (avoiderWins_threeSATToAvoiderEnforcer_iff Φ)

end BidirectionalReduction

end Papers.arxiv_2208_06687
