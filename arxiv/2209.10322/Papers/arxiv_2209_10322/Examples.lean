module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.BoundedGames
import Mathlib.Data.Fintype.Card

/-!
# Running Examples and Non-Compositionality of Strategy Semantics

Formalization of the running Thief-and-Guard game arena (`Fig:ga`) and examples from Section 2
and Section 4 of Brihaye, Pinchinat, and Terefenko (`arXiv:2209.10322`):

* `thiefArena`: the 9-position concurrent game arena of Figure `ga` (`main.tex:365-405`).
* Path semantics example (`main.tex:714-716`): `(o, m)(d₁, d₂) ∈ Paths_G(d₁ ∧ ¬seen)`.
* Examples `Ex:stratstree`, `Ex:prefix`, and `Ex:cst` (`main.tex:753-817`): `T_a` is a prefix and
  reachability witness of `T^μ_{(o, d₁)}` while `T_b` is not a prefix.
* Example `Ex:OR` (`main.tex:855-858`): **non-compositionality of strategy semantics**:
  `Strat_G(τ₁) = ∅` and `Strat_G(τ₂) = ∅`, yet `Strat_G(OR(τ₁, τ₂)) ≠ ∅`, which also serves as a
  concrete non-degenerate witness for the core definitions.
-/

public section

namespace Papers.arxiv_2209_10322

section ThiefAndGuard

/-- Positions of the thief in the entrance of the building (`o` outside, `d1`/`d2` doors). -/
inductive ThiefPos : Type
  | o | d1 | d2
  deriving DecidableEq, Repr

/-- Positions of the guard patrolling between doors `d1` and `d2` via midpoint `m`. -/
inductive GuardPos : Type
  | d1 | m | d2
  deriving DecidableEq, Repr

/-- Actions available to the thief (Attacker). -/
inductive ThiefAct : Type
  | wait | goD1 | goD2
  deriving DecidableEq, Repr

/-- Actions available to the guard (Defender): move toward/stay at door 1 (`towardD1`) or
move toward/stay at door 2 (`towardD2`). -/
inductive GuardAct : Type
  | towardD1 | towardD2
  deriving DecidableEq, Repr

/-- Atomic propositions of the entrance game arena (`Ex:OR`, Figure `ga`). -/
inductive ThiefProp : Type
  | start | d1 | d2 | seen
  deriving DecidableEq, Repr

instance : Nonempty ThiefAct := ⟨.wait⟩
instance : Nonempty GuardAct := ⟨.towardD1⟩

instance : Finite ThiefPos :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i => match i.val with | 0 => .o | 1 => .d1 | _ => .d2
      invFun := fun p => match p with
        | .o => ⟨0, by omega⟩ | .d1 => ⟨1, by omega⟩ | .d2 => ⟨2, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun p => by cases p <;> rfl }

instance : Finite GuardPos :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i => match i.val with | 0 => .d1 | 1 => .m | _ => .d2
      invFun := fun p => match p with
        | .d1 => ⟨0, by omega⟩ | .m => ⟨1, by omega⟩ | .d2 => ⟨2, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun p => by cases p <;> rfl }

/-- Next thief position under action `a₁`. -/
@[expose]
def thiefNext : ThiefPos → ThiefAct → ThiefPos
  | .o, .wait => .o
  | .o, .goD1 => .d1
  | .o, .goD2 => .d2
  | .d1, _ => .d1
  | .d2, _ => .d2

/-- Next guard position under action `a₂`. -/
@[expose]
def guardNext : GuardPos → GuardAct → GuardPos
  | .d1, .towardD1 => .d1
  | .d1, .towardD2 => .m
  | .m, .towardD1 => .d1
  | .m, .towardD2 => .d2
  | .d2, .towardD1 => .m
  | .d2, .towardD2 => .d2

/-- Decidable proposition valuation for the Thief-and-Guard game arena. -/
@[expose]
def thiefValB : ThiefPos × GuardPos → ThiefProp → Bool
  | (.o, .m), .start => true
  | (.d1, _), .d1 => true
  | (.d2, _), .d2 => true
  | (.d1, .d1), .seen => true
  | (.d2, .d2), .seen => true
  | _, _ => false

/-- Proposition valuation set for the Thief-and-Guard game arena (Figure `ga` + `Ex:OR`). -/
@[expose]
def thiefVal (s : ThiefPos × GuardPos) : Set ThiefProp :=
  {p | thiefValB s p = true}

/-- The concurrent Thief-and-Guard game arena of Figure `ga` (`main.tex:365-405`). -/
@[expose]
def thiefArena : GameArena (ThiefPos × GuardPos) ThiefAct GuardAct ThiefProp where
  trans := fun p a₁ a₂ => (thiefNext p.1 a₁, guardNext p.2 a₂)
  val := thiefVal

/-- Formula `d₁ ∧ ¬seen` ("cross door 1 unseen"). -/
@[expose]
def fCrossD1 : BoolFormula ThiefProp := .and (.var .d1) (.not (.var .seen))

/-- Formula `d₂ ∧ ¬seen` ("cross door 2 unseen"). -/
@[expose]
def fCrossD2 : BoolFormula ThiefProp := .and (.var .d2) (.not (.var .seen))

/-- Attack tree `τ₁ = SAND(start, d₁ ∧ ¬seen)` of Example `Ex:OR`. -/
@[expose]
def thiefSand1 : AttackTree ThiefProp :=
  .node .sand (.leaf (.var .start)) [.leaf fCrossD1]

/-- Attack tree `τ₂ = SAND(start, d₂ ∧ ¬seen)` of Example `Ex:OR`. -/
@[expose]
def thiefSand2 : AttackTree ThiefProp :=
  .node .sand (.leaf (.var .start)) [.leaf fCrossD2]

/-- **Path semantics example** (`main.tex:714-716`): `(o, m)(d₁, d₂)` belongs to
`Paths_G(d₁ ∧ ¬seen)` and to `Paths_G(OR(d₁ ∧ ¬seen, d₂ ∧ ¬seen))`. -/
theorem thief_path_example :
    [(ThiefPos.o, GuardPos.m), (.d1, .d2)] ∈ arenaPathSemantics thiefArena (.leaf fCrossD1) ∧
    [(ThiefPos.o, GuardPos.m), (.d1, .d2)] ∈
      arenaPathSemantics thiefArena (.node .or (.leaf fCrossD1) [.leaf fCrossD2]) := by
  have hpath : thiefArena.toTransitionSystem.IsPath [(.o, .m), (.d1, .d2)] :=
    ⟨⟨.goD1, .towardD2, rfl⟩, trivial⟩
  have hleaf : [(ThiefPos.o, GuardPos.m), (.d1, .d2)] ∈
      arenaPathSemantics thiefArena (.leaf fCrossD1) := by
    refine ⟨hpath, ?_⟩
    simp [thiefArena, GameArena.toTransitionSystem_val, TransitionSystem.satisfies_iff, thiefVal,
      thiefValB, fCrossD1, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
      BoolFormula.satisfies_not]
  refine ⟨hleaf, ?_⟩
  rw [mem_arenaPathSemantics, mem_pathSemantics_or]
  exact ⟨.leaf fCrossD1, List.mem_cons_self .., hleaf⟩

/-- Strategy `μ` of Example `Ex:stratstree` (`main.tex:753-768`): wait on step 1, then if the
guard is at `d1` go to `d2`, if at `d2` go to `d1`, and if at `m` wait. -/
@[expose]
def thiefExampleStrat : thiefArena.Strategy₁ := fun h =>
  if h.1.length = 1 then .wait
  else
    match (h.1.getLast h.2.ne_nil).2 with
    | .d1 => .goD2
    | .d2 => .goD1
    | .m => .wait

/-- S-tree `T_a` of Figure `Fig:prefix` (`main.tex:790-792`). -/
@[expose]
def thiefTreeA : STree (ThiefPos × GuardPos) where
  root := (.o, .d1)
  suffixes := {[], [(.o, .m)], [(.o, .d1)], [(.o, .d1), (.d2, .d1)], [(.o, .d1), (.d2, .m)]}
  nil_mem := by simp
  prefix_closed := by
    intro w hw w' hpref
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      (obtain ⟨r, hr⟩ := hpref; rcases w' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp_all)

/-- S-tree `T_b` of Figure `Fig:prefix` (`main.tex:795-797`). -/
@[expose]
def thiefTreeB : STree (ThiefPos × GuardPos) where
  root := (.o, .d1)
  suffixes := {[], [(.o, .d1)], [(.o, .d1), (.d2, .d1)], [(.o, .d1), (.d2, .m)]}
  nil_mem := by simp
  prefix_closed := by
    intro w hw w' hpref
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl <;>
      (obtain ⟨r, hr⟩ := hpref; rcases w' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp_all)

/-- **Example `Ex:prefix` and Example `Ex:cst`** (`main.tex:781-817`):
`T_a` is a prefix and reachability witness of `T^μ_{(o, d₁)}` for
`W₁ = {(o, m), (d₂, m), (d₂, d₁)}`, whereas `T_b` is NOT a prefix of `T^μ_{(o, d₁)}`. -/
theorem thief_prefix_and_witness_example :
    let W₁ : Set (ThiefPos × GuardPos) := {(.o, .m), (.d2, .m), (.d2, .d1)}
    thiefTreeA.IsPrefix (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)) ∧
    ¬thiefTreeB.IsPrefix (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)) ∧
    IsWitness thiefArena thiefExampleStrat (.o, .d1) W₁ thiefTreeA := by
  intro W₁
  have hroot : [(ThiefPos.o, GuardPos.d1)] ∈
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).words := by
    simpa [stratSTree₁_root] using
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).root_mem_words
  have hch_root : ∀ u, u ∈ (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).children
      [(.o, .d1)] ↔ u = [(.o, .d1), (.o, .d1)] ∨ u = [(.o, .d1), (.o, .m)] := by
    intro u
    rw [mem_children_stratSTree₁_iff thiefArena thiefExampleStrat (.o, .d1) hroot]
    constructor
    · rintro ⟨a₂, rfl⟩
      cases a₂
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨.towardD1, rfl⟩
      · exact ⟨.towardD2, rfl⟩
  have h1m : [(ThiefPos.o, GuardPos.d1), (.o, .m)] ∈
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).words :=
    ((hch_root _).mpr (Or.inr rfl)).2.1
  have h1d : [(ThiefPos.o, GuardPos.d1), (.o, .d1)] ∈
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).words :=
    ((hch_root _).mpr (Or.inl rfl)).2.1
  have hch_1d : ∀ u, u ∈ (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).children
      [(.o, .d1), (.o, .d1)] ↔
      u = [(.o, .d1), (.o, .d1), (.d2, .d1)] ∨ u = [(.o, .d1), (.o, .d1), (.d2, .m)] := by
    intro u
    rw [mem_children_stratSTree₁_iff thiefArena thiefExampleStrat (.o, .d1) h1d]
    constructor
    · rintro ⟨a₂, rfl⟩
      cases a₂
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨.towardD1, rfl⟩
      · exact ⟨.towardD2, rfl⟩
  have h2d1 : [(ThiefPos.o, GuardPos.d1), (.o, .d1), (.d2, .d1)] ∈
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).words :=
    ((hch_1d _).mpr (Or.inl rfl)).2.1
  have h2dm : [(ThiefPos.o, GuardPos.d1), (.o, .d1), (.d2, .m)] ∈
      (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)).words :=
    ((hch_1d _).mpr (Or.inr rfl)).2.1
  have hA_words : ∀ w, w ∈ thiefTreeA.words ↔
      w = [(.o, .d1)] ∨ w = [(.o, .d1), (.o, .m)] ∨ w = [(.o, .d1), (.o, .d1)] ∨
      w = [(.o, .d1), (.o, .d1), (.d2, .d1)] ∨ w = [(.o, .d1), (.o, .d1), (.d2, .m)] := by
    intro w
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [thiefTreeA, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [thiefTreeA]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨[], by simp [thiefTreeA], rfl⟩
      · exact ⟨[(.o, .m)], by simp [thiefTreeA], rfl⟩
      · exact ⟨[(.o, .d1)], by simp [thiefTreeA], rfl⟩
      · exact ⟨[(.o, .d1), (.d2, .d1)], by simp [thiefTreeA], rfl⟩
      · exact ⟨[(.o, .d1), (.d2, .m)], by simp [thiefTreeA], rfl⟩
  have hA_pref : thiefTreeA.IsPrefix (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)) := by
    refine ⟨(stratSTree₁_root ..).symm, fun w hw => ?_, fun w hw hnotleaf => ?_⟩
    · rcases (hA_words w).mp hw with rfl | rfl | rfl | rfl | rfl
      · exact hroot
      · exact h1m
      · exact h1d
      · exact h2d1
      · exact h2dm
    · rcases (hA_words w).mp hw with rfl | rfl | rfl | rfl | rfl
      · ext u
        rw [hch_root]
        constructor
        · rintro ⟨-, hu, a, rfl⟩
          rcases (hA_words _).mp hu with h | h | h | h | h <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨hw, (hA_words _).mpr (Or.inr (Or.inr (Or.inl rfl))), (.o, .d1), rfl⟩
          · exact ⟨hw, (hA_words _).mpr (Or.inr (Or.inl rfl)), (.o, .m), rfl⟩
      · exfalso
        apply hnotleaf
        refine ⟨hw, fun w' hw' hpr => ?_⟩
        rcases (hA_words w').mp hw' with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (obtain ⟨r, hr⟩ := hpr; simp at hr)
      · ext u
        rw [hch_1d]
        constructor
        · rintro ⟨-, hu, a, rfl⟩
          rcases (hA_words _).mp hu with h | h | h | h | h <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨hw, (hA_words _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), (.d2, .d1), rfl⟩
          · exact ⟨hw, (hA_words _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), (.d2, .m), rfl⟩
      · exfalso
        apply hnotleaf
        refine ⟨hw, fun w' hw' hpr => ?_⟩
        rcases (hA_words w').mp hw' with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (obtain ⟨r, hr⟩ := hpr; simp at hr)
      · exfalso
        apply hnotleaf
        refine ⟨hw, fun w' hw' hpr => ?_⟩
        rcases (hA_words w').mp hw' with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (obtain ⟨r, hr⟩ := hpr; simp at hr)
  have hB_not_pref : ¬thiefTreeB.IsPrefix (stratSTree₁ thiefArena thiefExampleStrat (.o, .d1)) := by
    intro hpref
    have hB_root : [(.o, .d1)] ∈ thiefTreeB.words := ⟨[], by simp [thiefTreeB], rfl⟩
    have hB_1d : [(.o, .d1), (.o, .d1)] ∈ thiefTreeB.words :=
      ⟨[(.o, .d1)], by simp [thiefTreeB], rfl⟩
    have hnotleaf : [(.o, .d1)] ∉ thiefTreeB.leaves := by
      intro hl
      have heq := hl.2 [(.o, .d1), (.o, .d1)] hB_1d ⟨[(.o, .d1)], rfl⟩
      simp at heq
    have hch_eq := hpref.2.2 [(.o, .d1)] hB_root hnotleaf
    have hm_in : [(.o, .d1), (.o, .m)] ∈ thiefTreeB.children [(.o, .d1)] := by
      rw [hch_eq, hch_root]
      exact Or.inr rfl
    obtain ⟨u, hu, heq⟩ := hm_in.2.1
    simp only [thiefTreeB, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp at heq
  have hA_fin : thiefTreeA.IsFinite := by
    have hsub : thiefTreeA.words ⊆ {[(.o, .d1)], [(.o, .d1), (.o, .m)],
        [(.o, .d1), (.o, .d1)], [(.o, .d1), (.o, .d1), (.d2, .d1)],
        [(.o, .d1), (.o, .d1), (.d2, .m)]} := by
      intro w hw
      rcases (hA_words w).mp hw with rfl | rfl | rfl | rfl | rfl <;> simp
    exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).subset hsub
  have hA_wit : IsWitness thiefArena thiefExampleStrat (.o, .d1) W₁ thiefTreeA := by
    refine ⟨hA_fin, hA_pref, fun h hl => ?_⟩
    rcases (hA_words h).mp hl.1 with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have heq := hl.2 [(.o, .d1), (.o, .m)] ((hA_words _).mpr (Or.inr (Or.inl rfl)))
        ⟨[(.o, .m)], rfl⟩
      simp at heq
    · exact ⟨List.cons_ne_nil _ _, by simp [W₁]⟩
    · exfalso
      have heq := hl.2 [(.o, .d1), (.o, .d1), (.d2, .d1)]
        ((hA_words _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ⟨[(.d2, .d1)], rfl⟩
      simp at heq
    · exact ⟨List.cons_ne_nil _ _, by simp [W₁]⟩
    · exact ⟨List.cons_ne_nil _ _, by simp [W₁]⟩
  exact ⟨hA_pref, hB_not_pref, hA_wit⟩

/-- **Example `Ex:OR` (Non-Compositionality of Strategy Semantics)** (`main.tex:855-858`):
in the Thief-and-Guard arena `thiefArena`, neither `τ₁ = SAND(start, d₁ ∧ ¬seen)` nor
`τ₂ = SAND(start, d₂ ∧ ¬seen)` has a winning strategy (`Strat_G(τ₁) = ∅` and `Strat_G(τ₂) = ∅`),
yet `Strat_G(OR(τ₁, τ₂))` is non-empty. -/
theorem thief_strategySemantics_noncompositional :
    strategySemantics thiefArena thiefSand1 = ∅ ∧
    strategySemantics thiefArena thiefSand2 = ∅ ∧
    (strategySemantics thiefArena (.node .or thiefSand1 [thiefSand2])).Nonempty := by
  have hmem_sand : ∀ (f : BoolFormula ThiefProp) (h : List (ThiefPos × GuardPos)),
      h ∈ arenaPathSemantics thiefArena (.node .sand (.leaf (.var .start)) [.leaf f]) →
      (ThiefPos.o, GuardPos.m) ∈ h ∧
        ∃ hne : h ≠ [], BoolFormula.Satisfies (thiefVal (h.getLast hne)) f := by
    intro f h hh
    rw [mem_arenaPathSemantics, pathSemantics_sand_cons, pathSemantics_sand_nil] at hh
    obtain ⟨u, s, v, hu, hv, rfl⟩ := hh
    rw [mem_pathSemantics_leaf] at hu hv
    have hs : s = (.o, .m) := by
      have hsat : thiefValB s .start = true := by
        simpa [thiefArena, GameArena.toTransitionSystem_val, TransitionSystem.satisfies_iff,
          thiefVal, BoolFormula.satisfies_var] using hu.2
      rcases s with ⟨s1, s2⟩
      cases s1 <;> cases s2 <;> simp [thiefValB] at hsat
      rfl
    refine ⟨by simp [hs], by simp, ?_⟩
    simpa [thiefArena, GameArena.toTransitionSystem_val, TransitionSystem.satisfies_iff,
      List.getLast_append_of_ne_nil] using hv.2
  have hnot_f1 : ∀ (p : ThiefPos × GuardPos),
      p.2 = .d1 → ¬BoolFormula.Satisfies (thiefVal p) fCrossD1 := by
    rintro ⟨p1, p2⟩ hp2 hsat
    subst hp2
    cases p1 <;> simp [fCrossD1, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
      BoolFormula.satisfies_not, thiefVal, thiefValB] at hsat
  have hnot_f2 : ∀ (p : ThiefPos × GuardPos),
      p.2 = .d2 → ¬BoolFormula.Satisfies (thiefVal p) fCrossD2 := by
    rintro ⟨p1, p2⟩ hp2 hsat
    subst hp2
    cases p1 <;> simp [fCrossD2, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
      BoolFormula.satisfies_not, thiefVal, thiefValB] at hsat
  -- Guard playing `.towardD1` prevents `thiefSand1` from every starting position.
  have hno1 : ∀ k (h : List (ThiefPos × GuardPos)),
      h ∉ arenaPathSemantics thiefArena thiefSand1 →
      ((ThiefPos.o, GuardPos.m) ∈ h →
        ∀ hne : h ≠ [], h.getLast hne = (.o, .m) ∨ (h.getLast hne).2 = .d1) →
      ¬WinningGame thiefArena thiefSand1 k h := by
    intro k
    induction k with
    | zero => intro h hnot _; exact hnot
    | succ k ih =>
      intro h hnot hinv hwin
      rcases hwin with hsem | ⟨a₁, ha₁⟩
      · exact hnot hsem
      · obtain ⟨hne, hnext⟩ := ha₁ .towardD1
        set p := h.getLast hne
        set p' := thiefArena.trans p a₁ .towardD1
        have hnot' : h ++ [p'] ∉ arenaPathSemantics thiefArena thiefSand1 := by
          intro hmem
          obtain ⟨hstart, _, hsat⟩ := hmem_sand fCrossD1 _ hmem
          have hp'_sat : BoolFormula.Satisfies (thiefVal p') fCrossD1 := by
            simpa using hsat
          by_cases hin : (.o, .m) ∈ h
          · refine hnot_f1 p' ?_ hp'_sat
            rcases hinv hin hne with hp_om | hp_d1
            · change guardNext (h.getLast hne).2 .towardD1 = .d1
              rw [hp_om]; rfl
            · change guardNext (h.getLast hne).2 .towardD1 = .d1
              rw [hp_d1]; rfl
          · have hp'_om : p' = (.o, .m) := by
              simp only [List.mem_append, List.mem_singleton] at hstart
              exact (hstart.resolve_left hin).symm
            rw [hp'_om] at hp'_sat
            simp [fCrossD1, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
              BoolFormula.satisfies_not, thiefVal, thiefValB] at hp'_sat
        have hinv' : (ThiefPos.o, GuardPos.m) ∈ h ++ [p'] →
            ∀ hne' : h ++ [p'] ≠ [],
              (h ++ [p']).getLast hne' = (.o, .m) ∨ ((h ++ [p']).getLast hne').2 = .d1 := by
          intro hin' hne'
          rw [List.getLast_append_singleton]
          by_cases hin : (.o, .m) ∈ h
          · right
            rcases hinv hin hne with hp_om | hp_d1
            · change guardNext (h.getLast hne).2 .towardD1 = .d1
              rw [hp_om]; rfl
            · change guardNext (h.getLast hne).2 .towardD1 = .d1
              rw [hp_d1]; rfl
          · left
            simp only [List.mem_append, List.mem_singleton] at hin'
            exact (hin'.resolve_left hin).symm
        exact ih (h ++ [p']) hnot' hinv' hnext
  -- Guard playing `.towardD2` prevents `thiefSand2` from every starting position.
  have hno2 : ∀ k (h : List (ThiefPos × GuardPos)),
      h ∉ arenaPathSemantics thiefArena thiefSand2 →
      ((ThiefPos.o, GuardPos.m) ∈ h →
        ∀ hne : h ≠ [], h.getLast hne = (.o, .m) ∨ (h.getLast hne).2 = .d2) →
      ¬WinningGame thiefArena thiefSand2 k h := by
    intro k
    induction k with
    | zero => intro h hnot _; exact hnot
    | succ k ih =>
      intro h hnot hinv hwin
      rcases hwin with hsem | ⟨a₁, ha₁⟩
      · exact hnot hsem
      · obtain ⟨hne, hnext⟩ := ha₁ .towardD2
        set p := h.getLast hne
        set p' := thiefArena.trans p a₁ .towardD2
        have hnot' : h ++ [p'] ∉ arenaPathSemantics thiefArena thiefSand2 := by
          intro hmem
          obtain ⟨hstart, _, hsat⟩ := hmem_sand fCrossD2 _ hmem
          have hp'_sat : BoolFormula.Satisfies (thiefVal p') fCrossD2 := by
            simpa using hsat
          by_cases hin : (.o, .m) ∈ h
          · refine hnot_f2 p' ?_ hp'_sat
            rcases hinv hin hne with hp_om | hp_d2
            · change guardNext (h.getLast hne).2 .towardD2 = .d2
              rw [hp_om]; rfl
            · change guardNext (h.getLast hne).2 .towardD2 = .d2
              rw [hp_d2]; rfl
          · have hp'_om : p' = (.o, .m) := by
              simp only [List.mem_append, List.mem_singleton] at hstart
              exact (hstart.resolve_left hin).symm
            rw [hp'_om] at hp'_sat
            simp [fCrossD2, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
              BoolFormula.satisfies_not, thiefVal, thiefValB] at hp'_sat
        have hinv' : (ThiefPos.o, GuardPos.m) ∈ h ++ [p'] →
            ∀ hne' : h ++ [p'] ≠ [],
              (h ++ [p']).getLast hne' = (.o, .m) ∨ ((h ++ [p']).getLast hne').2 = .d2 := by
          intro hin' hne'
          rw [List.getLast_append_singleton]
          by_cases hin : (.o, .m) ∈ h
          · right
            rcases hinv hin hne with hp_om | hp_d2
            · change guardNext (h.getLast hne).2 .towardD2 = .d2
              rw [hp_om]; rfl
            · change guardNext (h.getLast hne).2 .towardD2 = .d2
              rw [hp_d2]; rfl
          · left
            simp only [List.mem_append, List.mem_singleton] at hin'
            exact (hin'.resolve_left hin).symm
        exact ih (h ++ [p']) hnot' hinv' hnext
  have hEmpty1 : strategySemantics thiefArena thiefSand1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro T hT
    have hwg := winningGame_of_mem_strategySemantics thiefArena thiefSand1 hT
    refine hno1 (T.depth - 1) [T.root] ?_ ?_ hwg
    · intro hmem
      obtain ⟨hstart, _, hsat⟩ := hmem_sand fCrossD1 _ hmem
      have hrt : T.root = (.o, .m) := (List.mem_singleton.mp hstart).symm
      rw [List.getLast_singleton, hrt] at hsat
      simp [fCrossD1, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
        BoolFormula.satisfies_not, thiefVal, thiefValB] at hsat
    · intro hin _
      left
      exact (List.mem_singleton.mp hin).symm
  have hEmpty2 : strategySemantics thiefArena thiefSand2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro T hT
    have hwg := winningGame_of_mem_strategySemantics thiefArena thiefSand2 hT
    refine hno2 (T.depth - 1) [T.root] ?_ ?_ hwg
    · intro hmem
      obtain ⟨hstart, _, hsat⟩ := hmem_sand fCrossD2 _ hmem
      have hrt : T.root = (.o, .m) := (List.mem_singleton.mp hstart).symm
      rw [List.getLast_singleton, hrt] at hsat
      simp [fCrossD2, BoolFormula.satisfies_and, BoolFormula.satisfies_var,
        BoolFormula.satisfies_not, thiefVal, thiefValB] at hsat
    · intro hin _
      left
      exact (List.mem_singleton.mp hin).symm
  -- Thief waiting 1 step from `(o, m)` and taking the unguarded door wins `OR(τ₁, τ₂)` in 2 steps!
  have hWinOr : WinningGame thiefArena (.node .or thiefSand1 [thiefSand2]) 2 [(.o, .m)] := by
    right
    refine ⟨.wait, fun a₂ => ⟨List.cons_ne_nil _ _, ?_⟩⟩
    cases a₂ with
    | towardD1 =>
      right
      refine ⟨.goD2, fun a₂' => ⟨by simp, ?_⟩⟩
      simp only [winningGame_zero, mem_arenaPathSemantics, mem_pathSemantics_or]
      refine ⟨thiefSand2, by simp, ?_⟩
      rw [thiefSand2, pathSemantics_sand_cons, pathSemantics_sand_nil]
      refine ⟨[], (.o, .m), [(.o, .d1), (.d2, guardNext .d1 a₂')], ?_, ?_,
        by simp [thiefArena, thiefNext, guardNext]⟩
      · exact ⟨IsStepChain.singleton _,
          by simp [thiefArena, GameArena.toTransitionSystem_val, TransitionSystem.satisfies_iff,
            thiefVal, thiefValB, BoolFormula.satisfies_var]⟩
      · refine ⟨⟨⟨.wait, .towardD1, rfl⟩, ⟨.goD2, a₂', rfl⟩, trivial⟩, ?_⟩
        cases a₂' <;> simp [thiefArena, GameArena.toTransitionSystem_val,
          TransitionSystem.satisfies_iff, thiefVal, thiefValB, fCrossD2, guardNext,
          BoolFormula.satisfies_and, BoolFormula.satisfies_var, BoolFormula.satisfies_not]
    | towardD2 =>
      right
      refine ⟨.goD1, fun a₂' => ⟨by simp, ?_⟩⟩
      simp only [winningGame_zero, mem_arenaPathSemantics, mem_pathSemantics_or]
      refine ⟨thiefSand1, by simp, ?_⟩
      rw [thiefSand1, pathSemantics_sand_cons, pathSemantics_sand_nil]
      refine ⟨[], (.o, .m), [(.o, .d2), (.d1, guardNext .d2 a₂')], ?_, ?_,
        by simp [thiefArena, thiefNext, guardNext]⟩
      · exact ⟨IsStepChain.singleton _,
          by simp [thiefArena, GameArena.toTransitionSystem_val, TransitionSystem.satisfies_iff,
            thiefVal, thiefValB, BoolFormula.satisfies_var]⟩
      · refine ⟨⟨⟨.wait, .towardD2, rfl⟩, ⟨.goD1, a₂', rfl⟩, trivial⟩, ?_⟩
        cases a₂' <;> simp [thiefArena, GameArena.toTransitionSystem_val,
          TransitionSystem.satisfies_iff, thiefVal, thiefValB, fCrossD1, guardNext,
          BoolFormula.satisfies_and, BoolFormula.satisfies_var, BoolFormula.satisfies_not]
  obtain ⟨T, hT, -⟩ := exists_mem_strategySemantics_of_winningGame thiefArena
    (.node .or thiefSand1 [thiefSand2]) hWinOr
  exact ⟨hEmpty1, hEmpty2, ⟨T, hT⟩⟩

end ThiefAndGuard

end Papers.arxiv_2209_10322
