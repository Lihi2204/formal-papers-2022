module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2204_11376.Bisimulation

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Running Examples and Structural Counterexamples

Formalization of the concrete running examples and structural remarks in Paul Attie and
William Cocke, *Model Repair via Symmetry* (`arXiv:2204.11376`):

1. **Example Box** (`exbox`, `ex:box_gclosed`, `ex:box_quo`, and Section 5.2 L875):
   4-state bipartite symmetric Kripke structure with exact `G`-closed substructure count `10`,
   exact 2-state quotient, and a concrete counterexample showing `quotientMap` is not a
   meet-homomorphism.
2. **Asymmetric Repair Remark** (Section 5.3, L1131): a 5-state Kripke structure, symmetry
   group `G`, and `G`-invariant CTL formula admitting a repair but no `G`-closed repair.

## Main results

- `Papers.arxiv_2204_11376.BoxExample.box_quotient_states_ncard`: Example `ex:box_quo`.
- `Papers.arxiv_2204_11376.BoxExample.box_gClosed_card`: Example `ex:box_gclosed` (exact
  count `10`).
- `Papers.arxiv_2204_11376.BoxExample.box_quotientMap_not_inf_hom`: Section 5.2 (L875).
- `Papers.arxiv_2204_11376.AsymExample.exists_repair_without_gClosed_repair`: Section 5.3
  remark (L1131).
-/

public section

namespace Papers.arxiv_2204_11376

/-! ### 1. Example Box (`exbox`, `ex:box_gclosed`, `ex:box_quo`, L875) -/

/-- The 4 states `s₁, s₂, t₁, t₂` of Example Box (`exbox`). -/
inductive BoxState : Type
  | s1 | s2 | t1 | t2
  deriving DecidableEq

namespace BoxExample

instance instFintypeBoxState : Fintype BoxState where
  elems := {.s1, .s2, .t1, .t2}
  complete x := by cases x <;> simp

/-- Complete bipartite transition relation of Example Box between `{s₁, s₂}` and `{t₁, t₂}`. -/
def boxRel : BoxState → BoxState → Prop
  | .s1, .t1 | .s1, .t2 | .s2, .t1 | .s2, .t2
  | .t1, .s1 | .t1, .s2 | .t2, .s1 | .t2, .s2 => True
  | _, _ => False

/-- The Box Kripke structure (Example `exbox`, Section 3.1). -/
def boxKripke : KripkeStructure BoxState Unit where
  states := Set.univ
  finite := Set.toFinite _
  nonempty := ⟨.s1, trivial⟩
  init := {.s1, .s2}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨.s1, Or.inl rfl⟩
  edges := { p | boxRel p.1 p.2 }
  rel_left := fun _ _ _ ↦ trivial
  rel_right := fun _ _ _ ↦ trivial
  label := fun _ ↦ Set.univ
  label_outside := fun _ h ↦ False.elim (h trivial)
  total := fun s _ ↦ by
    cases s with
    | s1 | s2 => exact ⟨.t1, trivial, trivial⟩
    | t1 | t2 => exact ⟨.s1, trivial, trivial⟩

/-- Simultaneous index-swapping permutation `s₁ ↔ s₂, t₁ ↔ t₂` (Example `ex:box_gclosed`). -/
def boxSwapPerm : Equiv.Perm BoxState where
  toFun
    | .s1 => .s2
    | .s2 => .s1
    | .t1 => .t2
    | .t2 => .t1
  invFun
    | .s1 => .s2
    | .s2 => .s1
    | .t1 => .t2
    | .t2 => .t1
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The state-mapping `g` of Example Box swapping `s₁ ↔ s₂` and `t₁ ↔ t₂`. -/
def boxSwap : StateMapping boxKripke where
  toEquiv := boxSwapPerm
  mem_states_iff _ := Iff.rfl
  fix_outside _ h := False.elim (h trivial)
  mem_init_iff s := by cases s <;> simp [boxKripke, boxSwapPerm]
  rel_iff s t := by
    change boxRel (boxSwapPerm s) (boxSwapPerm t) ↔ boxRel s t
    cases s <;> cases t <;> simp [boxRel, boxSwapPerm]

private theorem boxSwap_sq : boxSwap * boxSwap = 1 := by
  apply StateMapping.ext
  apply Equiv.ext
  intro x
  cases x <;> rfl

/-- The 2-element symmetry group `G = {1, g}` of Example Box (`ex:box_gclosed`). -/
def boxGroup : Subgroup (StateMapping boxKripke) where
  carrier := {1, boxSwap}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl boxSwap_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · right
      exact inv_eq_of_mul_eq_one_left boxSwap_sq

/-- Representative map `ϑ_G(xᵢ) = x₁` for `x ∈ {s, t}` (Example `ex:box_quo`). -/
def boxRepMap : RepMap boxKripke boxGroup where
  toFun
    | .s1 | .s2 => .s1
    | .t1 | .t2 => .t1
  map_mem _ _ := trivial
  respects_orbits := by
    rintro s s' _ _ ⟨g, rfl | rfl, rfl⟩
    · simp
    · cases s <;> rfl
  separates_orbits := by
    intro s s' _ _ hno
    cases s <;> cases s' <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨boxSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨boxSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨boxSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨boxSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
  idempotent s _ := by cases s <;> rfl

/-- Example `ex:box_quo`: the quotient `Box / (G, ϑ_G)` has state set `{s₁, t₁}` of size `2`. -/
theorem box_quotient_states_eq :
    (boxKripke.quotient boxGroup boxRepMap).states = {.s1, .t1} := by
  rw [KripkeStructure.quotient_states]
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, _, rfl⟩
    cases s <;> simp [boxRepMap, RepMap.coe_apply]
  · rintro (rfl | rfl)
    · exact ⟨.s1, trivial, rfl⟩
    · exact ⟨.t1, trivial, rfl⟩

theorem box_quotient_states_ncard :
    (boxKripke.quotient boxGroup boxRepMap).states.ncard = 2 := by
  rw [box_quotient_states_eq, Set.ncard_pair (by decide)]

/-- Construct the 9 nonempty `G`-closed substructures of Box indexed by `Fin 3 × Fin 3`
(choosing nonempty subsets of the two `s → t` edge orbits and two `t → s` edge orbits). -/
private def boxRelPick (a b : Fin 3) : BoxState → BoxState → Prop
  | .s1, .t1 | .s2, .t2 => a = 0 ∨ a = 2
  | .s1, .t2 | .s2, .t1 => a = 1 ∨ a = 2
  | .t1, .s1 | .t2, .s2 => b = 0 ∨ b = 2
  | .t1, .s2 | .t2, .s1 => b = 1 ∨ b = 2
  | _, _ => False

private def boxNonemptyGClosed (a b : Fin 3) : GClosedSubstructure boxKripke boxGroup :=
  GClosedSubstructure.mkOfIsGClosed
    { states := Set.univ
      states_subset := Set.Subset.rfl
      edges := { p | boxRelPick a b p.1 p.2 }
      rel_subset := fun s t h ↦ by
        cases s <;> cases t <;> first | exact trivial | exact False.elim h
      rel_left := fun _ _ _ ↦ trivial
      rel_right := fun _ _ _ ↦ trivial
      total := fun s _ ↦ by
        cases s with
        | s1 =>
            fin_cases a
            · exact ⟨.t1, trivial, Or.inl rfl⟩
            · exact ⟨.t2, trivial, Or.inl rfl⟩
            · exact ⟨.t1, trivial, Or.inr rfl⟩
        | s2 =>
            fin_cases a
            · exact ⟨.t2, trivial, Or.inl rfl⟩
            · exact ⟨.t1, trivial, Or.inl rfl⟩
            · exact ⟨.t2, trivial, Or.inr rfl⟩
        | t1 =>
            fin_cases b
            · exact ⟨.s1, trivial, Or.inl rfl⟩
            · exact ⟨.s2, trivial, Or.inl rfl⟩
            · exact ⟨.s1, trivial, Or.inr rfl⟩
        | t2 =>
            fin_cases b
            · exact ⟨.s2, trivial, Or.inl rfl⟩
            · exact ⟨.s1, trivial, Or.inl rfl⟩
            · exact ⟨.s2, trivial, Or.inr rfl⟩
      nonempty_init := fun _ ↦ ⟨.s1, Or.inl rfl, trivial⟩ }
    { states_closed := fun _ _ _ _ ↦ trivial
      rel_closed := fun g hg s t hr ↦ by
        rcases hg with rfl | rfl
        · simpa using hr
        · rw [StateMapping.coe_apply, StateMapping.coe_apply]
          cases s <;> cases t <;> exact hr }

private theorem boxNonemptyGClosed_states (a b : Fin 3) :
    (boxNonemptyGClosed a b).1.states = Set.univ := by
  rw [boxNonemptyGClosed, GClosedSubstructure.mkOfIsGClosed_val]

private theorem boxNonemptyGClosed_rel (a b : Fin 3) (u v : BoxState) :
    (boxNonemptyGClosed a b).1.rel u v ↔ boxRelPick a b u v := by
  rw [boxNonemptyGClosed, GClosedSubstructure.mkOfIsGClosed_val]
  rfl

private theorem box_gClosed_cases (N : GClosedSubstructure boxKripke boxGroup) :
    N = ⊥ ∨ ∃ p : Fin 3 × Fin 3, N = boxNonemptyGClosed p.1 p.2 := by
  classical
  by_cases hne : N.1.states.Nonempty
  · right
    have hinit := N.1.nonempty_init hne
    rcases hinit with ⟨s₀, hs₀init, hs₀N⟩
    have hs1 : BoxState.s1 ∈ N.1.states := by
      rcases hs₀init with rfl | rfl
      · exact hs₀N
      · exact N.isGClosed.states_closed boxSwap (Or.inr rfl) hs₀N
    have hs2 : BoxState.s2 ∈ N.1.states := N.isGClosed.states_closed boxSwap (Or.inr rfl) hs1
    obtain ⟨t, htN, hrst⟩ := N.1.total hs1
    have ht1 : BoxState.t1 ∈ N.1.states := by
      have hbox := N.1.rel_subset hrst
      cases t with
      | s1 | s2 => exact False.elim hbox
      | t1 => exact htN
      | t2 => exact N.isGClosed.states_closed boxSwap (Or.inr rfl) htN
    have ht2 : BoxState.t2 ∈ N.1.states := N.isGClosed.states_closed boxSwap (Or.inr rfl) ht1
    have hAll : N.1.states = Set.univ := by
      ext x
      cases x <;> simp [hs1, hs2, ht1, ht2]
    have hs_out : N.1.rel .s1 .t1 ∨ N.1.rel .s1 .t2 := by
      obtain ⟨w, _, hw⟩ := N.1.total hs1
      have hbox := N.1.rel_subset hw
      cases w with
      | s1 | s2 => exact False.elim hbox
      | t1 => exact Or.inl hw
      | t2 => exact Or.inr hw
    have ht_out : N.1.rel .t1 .s1 ∨ N.1.rel .t1 .s2 := by
      obtain ⟨w, _, hw⟩ := N.1.total ht1
      have hbox := N.1.rel_subset hw
      cases w with
      | t1 | t2 => exact False.elim hbox
      | s1 => exact Or.inl hw
      | s2 => exact Or.inr hw
    let a : Fin 3 :=
      if N.1.rel .s1 .t1 then (if N.1.rel .s1 .t2 then 2 else 0) else 1
    let b : Fin 3 :=
      if N.1.rel .t1 .s1 then (if N.1.rel .t1 .s2 then 2 else 0) else 1
    refine ⟨(a, b), ?_⟩
    apply Subtype.ext
    apply Substructure.ext
    · rw [hAll, boxNonemptyGClosed_states]
    · ext ⟨u, v⟩
      simp only [Substructure.mem_edges_iff, boxNonemptyGClosed_rel]
      have hswap_iff : ∀ x y, N.1.rel (boxSwap x) (boxSwap y) ↔ N.1.rel x y := fun x y ↦
        ⟨fun h ↦ by
          have h' := N.isGClosed.rel_closed boxSwap (Or.inr rfl) h
          rw [← StateMapping.mul_apply, ← StateMapping.mul_apply, boxSwap_sq,
            StateMapping.one_apply, StateMapping.one_apply] at h'
          exact h',
          fun h ↦ N.isGClosed.rel_closed boxSwap (Or.inr rfl) h⟩
      have h_s2t2 : N.1.rel .s2 .t2 ↔ N.1.rel .s1 .t1 := hswap_iff .s1 .t1
      have h_s2t1 : N.1.rel .s2 .t1 ↔ N.1.rel .s1 .t2 := hswap_iff .s1 .t2
      have h_t2s2 : N.1.rel .t2 .s2 ↔ N.1.rel .t1 .s1 := hswap_iff .t1 .s1
      have h_t2s1 : N.1.rel .t2 .s1 ↔ N.1.rel .t1 .s2 := hswap_iff .t1 .s2
      cases u <;> cases v <;> simp only [h_s2t2, h_s2t1, h_t2s2, h_t2s1, boxRelPick]
      all_goals
        first
        | exact ⟨fun h ↦ False.elim (N.1.rel_subset h), False.elim⟩
        | (dsimp only [a]; split_ifs <;> simp_all)
        | (dsimp only [b]; split_ifs <;> simp_all)
  · left
    apply Subtype.ext
    apply Substructure.ext
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, GClosedSubstructure.coe_bot,
        Substructure.bot_states]
    · ext ⟨u, v⟩
      simp only [Substructure.mem_edges_iff, GClosedSubstructure.coe_bot]
      exact ⟨fun h ↦ False.elim (hne ⟨u, N.1.rel_left h⟩),
        fun h ↦ False.elim (Substructure.bot_rel u v h)⟩

/-- **Example `ex:box_gclosed`** (Section 5.1, L744): Example Box has exactly 10 `G`-closed
substructures (9 nonempty + 1 empty). -/
theorem box_gClosed_card : Nat.card (GClosedSubstructure boxKripke boxGroup) = 10 := by
  let e : Option (Fin 3 × Fin 3) ≃ GClosedSubstructure boxKripke boxGroup :=
    Equiv.ofBijective
      (fun o ↦ match o with
        | none => ⊥
        | some p => boxNonemptyGClosed p.1 p.2)
      ⟨by
        intro x y hxy
        cases x with
        | none =>
            cases y with
            | none => rfl
            | some p =>
                have hs := congrArg (fun N : GClosedSubstructure boxKripke boxGroup ↦
                  BoxState.s1 ∈ N.1.states) hxy
                have hbot :
                    BoxState.s1 ∉ (⊥ : GClosedSubstructure boxKripke boxGroup).1.states := by
                  simp
                have htop : BoxState.s1 ∈ (boxNonemptyGClosed p.1 p.2).1.states := by
                  rw [boxNonemptyGClosed_states]; trivial
                exact False.elim (hbot (hs.mpr htop))
        | some p =>
            cases y with
            | none =>
                have hs := congrArg (fun N : GClosedSubstructure boxKripke boxGroup ↦
                  BoxState.s1 ∈ N.1.states) hxy
                have hbot :
                    BoxState.s1 ∉ (⊥ : GClosedSubstructure boxKripke boxGroup).1.states := by
                  simp
                have htop : BoxState.s1 ∈ (boxNonemptyGClosed p.1 p.2).1.states := by
                  rw [boxNonemptyGClosed_states]; trivial
                exact False.elim (hbot (hs.mp htop))
            | some q =>
                congr 1
                have hxy' : boxNonemptyGClosed p.1 p.2 = boxNonemptyGClosed q.1 q.2 := hxy
                have hrel : ∀ u v, boxRelPick p.1 p.2 u v ↔ boxRelPick q.1 q.2 u v :=
                  fun u v ↦ by
                    rw [← boxNonemptyGClosed_rel, ← boxNonemptyGClosed_rel, hxy']
                have h1 := hrel .s1 .t1
                have h2 := hrel .s1 .t2
                have h3 := hrel .t1 .s1
                have h4 := hrel .t1 .s2
                simp only [boxRelPick] at h1 h2 h3 h4
                rcases p with ⟨a₁, b₁⟩
                rcases q with ⟨a₂, b₂⟩
                ext <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
                  simp_all,
       by
        intro N
        rcases box_gClosed_cases N with rfl | ⟨p, rfl⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some p, rfl⟩⟩
  rw [← Nat.card_congr e]
  simp

/-- Section 5.2 (L875): the quotient map `Λ_{M, G} → Λ_{M / (G, ϑ_G)}` does **not** in general
preserve binary meets `⊓`. In Example Box, the two disjoint matchings both quotient to `⊤`,
while their meet is `⊥`. -/
theorem box_quotientMap_not_inf_hom :
    ∃ N₁ N₂ : GClosedSubstructure boxKripke boxGroup,
      quotientMap boxGroup boxRepMap (N₁ ⊓ N₂) ≠
        quotientMap boxGroup boxRepMap N₁ ⊓ quotientMap boxGroup boxRepMap N₂ := by
  let N₁ := boxNonemptyGClosed 0 0
  let N₂ := boxNonemptyGClosed 1 1
  refine ⟨N₁, N₂, ?_⟩
  have hinf_bot : N₁ ⊓ N₂ = ⊥ := by
    apply le_antisymm _ bot_le
    change (N₁ ⊓ N₂).1 ≤ (⊥ : GClosedSubstructure boxKripke boxGroup).1
    rw [Substructure.le_iff]
    refine ⟨fun s hs ↦ ?_, fun s t hr ↦ ?_⟩
    · obtain ⟨t, _, hr⟩ := (N₁ ⊓ N₂).1.total hs
      have h1 : boxRelPick 0 0 s t :=
        (boxNonemptyGClosed_rel 0 0 s t).1 ((inf_le_left : N₁ ⊓ N₂ ≤ N₁).2 hr)
      have h2 : boxRelPick 1 1 s t :=
        (boxNonemptyGClosed_rel 1 1 s t).1 ((inf_le_right : N₁ ⊓ N₂ ≤ N₂).2 hr)
      cases s <;> cases t <;> simp_all [boxRelPick]
    · have h1 : boxRelPick 0 0 s t :=
        (boxNonemptyGClosed_rel 0 0 s t).1 ((inf_le_left : N₁ ⊓ N₂ ≤ N₁).2 hr)
      have h2 : boxRelPick 1 1 s t :=
        (boxNonemptyGClosed_rel 1 1 s t).1 ((inf_le_right : N₁ ⊓ N₂ ≤ N₂).2 hr)
      cases s <;> cases t <;> simp_all [boxRelPick]
  have hq1 : quotientMap boxGroup boxRepMap N₁ = ⊤ := by
    apply le_antisymm le_top
    rw [Substructure.le_iff]
    refine ⟨fun q hq ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
    · rw [Substructure.top_states, box_quotient_states_eq] at hq
      rw [quotientMap_states, boxNonemptyGClosed_states]
      rcases hq with rfl | rfl
      · exact ⟨.s1, trivial, rfl⟩
      · exact ⟨.t1, trivial, rfl⟩
    · rw [Substructure.top_rel_iff, KripkeStructure.quotient_rel_iff] at hq
      rcases hq with ⟨u, v, huv, rfl, rfl⟩
      rw [quotientMap_rel_iff]
      cases u <;> cases v
      all_goals first
        | exact False.elim huv
        | exact ⟨.s1, .t1, (boxNonemptyGClosed_rel 0 0 _ _).2 (Or.inl rfl), rfl, rfl⟩
        | exact ⟨.t1, .s1, (boxNonemptyGClosed_rel 0 0 _ _).2 (Or.inl rfl), rfl, rfl⟩
  have hq2 : quotientMap boxGroup boxRepMap N₂ = ⊤ := by
    apply le_antisymm le_top
    rw [Substructure.le_iff]
    refine ⟨fun q hq ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
    · rw [Substructure.top_states, box_quotient_states_eq] at hq
      rw [quotientMap_states, boxNonemptyGClosed_states]
      rcases hq with rfl | rfl
      · exact ⟨.s1, trivial, rfl⟩
      · exact ⟨.t1, trivial, rfl⟩
    · rw [Substructure.top_rel_iff, KripkeStructure.quotient_rel_iff] at hq
      rcases hq with ⟨u, v, huv, rfl, rfl⟩
      rw [quotientMap_rel_iff]
      cases u <;> cases v
      all_goals first
        | exact False.elim huv
        | exact ⟨.s1, .t2, (boxNonemptyGClosed_rel 1 1 _ _).2 (Or.inl rfl), rfl, rfl⟩
        | exact ⟨.t1, .s2, (boxNonemptyGClosed_rel 1 1 _ _).2 (Or.inl rfl), rfl, rfl⟩
  rw [hinf_bot, hq1, hq2, top_inf_eq]
  intro heq
  have hs := congrArg (fun Q : Substructure (boxKripke.quotient boxGroup boxRepMap) ↦
    BoxState.s1 ∈ Q.states) heq
  have hL : BoxState.s1 ∉ (quotientMap boxGroup boxRepMap ⊥).states := by
    rw [quotientMap_states, GClosedSubstructure.coe_bot, Substructure.bot_states]
    rintro ⟨s, hs', _⟩
    exact hs'
  have hR : BoxState.s1 ∈ (⊤ : Substructure (boxKripke.quotient boxGroup boxRepMap)).states := by
    rw [Substructure.top_states, box_quotient_states_eq]
    exact Or.inl rfl
  exact hL (hs.mpr hR)

end BoxExample

/-! ### 2. Asymmetric Repair Remark (Section 5.3, L1131) -/

/-- State type for the 5-state structure witnessing Section 5.3 (L1131). -/
inductive AsymState : Type
  | s0 | a1 | a2 | b1 | b2
  deriving DecidableEq

/-- Atomic propositions `{p, q}` for the Section 5.3 (L1131) witness. -/
inductive AsymAP : Type
  | p | q
  deriving DecidableEq

namespace AsymExample

instance instFintypeAsymState : Fintype AsymState where
  elems := {.s0, .a1, .a2, .b1, .b2}
  complete x := by cases x <;> simp

/-- Transition relation of the 5-state asymmetric-repair witness structure. -/
def asymRel : AsymState → AsymState → Prop
  | .s0, .a1 | .s0, .a2
  | .a1, .a1 | .a2, .a2
  | .a1, .b1 | .a2, .b2
  | .b1, .b1 | .b2, .b2 => True
  | _, _ => False

/-- Atomic-proposition labeling of the 5-state asymmetric-repair witness structure. -/
def asymLabel : AsymState → Set AsymAP
  | .s0 => ∅
  | .a1 | .a2 => {.p}
  | .b1 | .b2 => {.q}

/-- 5-state symmetric Kripke structure witnessing Section 5.3 (L1131). -/
def asymKripke : KripkeStructure AsymState AsymAP where
  states := Set.univ
  finite := Set.toFinite _
  nonempty := ⟨.s0, trivial⟩
  init := {.s0}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨.s0, rfl⟩
  edges := { p | asymRel p.1 p.2 }
  rel_left := fun _ _ _ ↦ trivial
  rel_right := fun _ _ _ ↦ trivial
  label := asymLabel
  label_outside := fun _ h ↦ False.elim (h trivial)
  total := fun s _ ↦ by
    cases s with
    | s0 => exact ⟨.a1, trivial, trivial⟩
    | a1 => exact ⟨.a1, trivial, trivial⟩
    | a2 => exact ⟨.a2, trivial, trivial⟩
    | b1 => exact ⟨.b1, trivial, trivial⟩
    | b2 => exact ⟨.b2, trivial, trivial⟩

/-- Branch-swapping permutation `a₁ ↔ a₂, b₁ ↔ b₂` fixing `s₀`. -/
def asymSwapPerm : Equiv.Perm AsymState where
  toFun
    | .s0 => .s0
    | .a1 => .a2
    | .a2 => .a1
    | .b1 => .b2
    | .b2 => .b1
  invFun
    | .s0 => .s0
    | .a1 => .a2
    | .a2 => .a1
    | .b1 => .b2
    | .b2 => .b1
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Symmetry state-mapping swapping the two symmetric branches of `asymKripke`. -/
def asymSwap : StateMapping asymKripke where
  toEquiv := asymSwapPerm
  mem_states_iff _ := Iff.rfl
  fix_outside _ h := False.elim (h trivial)
  mem_init_iff s := by cases s <;> simp [asymKripke, asymSwapPerm]
  rel_iff s t := by
    change asymRel (asymSwapPerm s) (asymSwapPerm t) ↔ asymRel s t
    cases s <;> cases t <;> simp [asymRel, asymSwapPerm]

private theorem asymSwap_sq : asymSwap * asymSwap = 1 := by
  apply StateMapping.ext; apply Equiv.ext; intro x; cases x <;> rfl

/-- Two-element symmetry group `{1, asymSwap}` of `asymKripke`. -/
def asymGroup : Subgroup (StateMapping asymKripke) where
  carrier := {1, asymSwap}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl asymSwap_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left asymSwap_sq)

/-- Representative map collapsing the two branches of `asymKripke` onto `{s₀, a₁, b₁}`. -/
def asymRepMap : RepMap asymKripke asymGroup where
  toFun
    | .s0 => .s0
    | .a1 | .a2 => .a1
    | .b1 | .b2 => .b1
  map_mem _ _ := trivial
  respects_orbits := by
    rintro s s' _ _ ⟨g, rfl | rfl, rfl⟩
    · simp
    · cases s <;> rfl
  separates_orbits := by
    intro s s' _ _ hno
    cases s <;> cases s' <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨asymSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨asymSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
    · exact False.elim (hno ⟨asymSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨asymSwap, Or.inr rfl, rfl⟩)
    · exact False.elim (hno ⟨1, Or.inl rfl, rfl⟩)
  idempotent s _ := by cases s <;> rfl

/-- The `G`-invariant CTL formula `EX(AG p) ∧ EX(EF q)`. -/
def asymSpec : CTLFormula AsymAP :=
  .and (.EX (.AG (.atom .p))) (.EX (.EF (.atom .q)))

theorem asymSpec_isGInvariant : IsGInvariant asymKripke asymGroup asymSpec := by
  rw [isGInvariant_iff]
  intro P hP s _ g hg
  have hL : asymKripke.label s = asymKripke.label (g s) := by
    rcases hg with rfl | rfl
    · simp
    · cases s <;> rfl
  exact KripkeStructure.satisfies_propositional_of_label_eq hL
    (CTLFormula.isPropositional_of_mem_maxPropSubformulae hP)

/-- Non-`G`-closed substructure repairing `asymKripke` for `EX(AG p) ∧ EX(EF q)`. -/
def asymRepairSub : Substructure asymKripke where
  states := {.s0, .a1, .a2, .b2}
  states_subset := Set.subset_univ _
  edges := { p | match p.1, p.2 with
    | .s0, .a1 | .s0, .a2 | .a1, .a1 | .a2, .b2 | .b2, .b2 => True
    | _, _ => False }
  rel_subset := fun s t h ↦ by
    cases s <;> cases t <;> first | exact trivial | exact False.elim h
  rel_left := fun s t h ↦ by
    cases s <;> cases t <;> first | exact False.elim h | simp
  rel_right := fun s t h ↦ by
    cases s <;> cases t <;> first | exact False.elim h | simp
  total := fun s hs ↦ by
    cases s with
    | s0 => exact ⟨.a1, by simp, trivial⟩
    | a1 => exact ⟨.a1, by simp, trivial⟩
    | a2 => exact ⟨.b2, by simp, trivial⟩
    | b2 => exact ⟨.b2, by simp, trivial⟩
    | b1 => simp at hs
  nonempty_init := fun _ ↦ ⟨.s0, rfl, by simp⟩

/-- **Section 5.3 Remark (L1131)**: there exist a Kripke structure `M`, a symmetry group `G`,
and a `G`-invariant CTL formula `f` such that `M` has a repair for `f`, yet no `G`-closed
substructure of `M` is a repair for `f`. -/
theorem exists_repair_without_gClosed_repair :
    IsGInvariant asymKripke asymGroup asymSpec ∧
      (∃ N : Substructure asymKripke, IsRepair asymKripke asymSpec N) ∧
      (∀ N : GClosedSubstructure asymKripke asymGroup, ¬ IsRepair asymKripke asymSpec N.1) := by
  have hne : asymRepairSub.states.Nonempty := ⟨.s0, Set.mem_insert _ _⟩
  refine ⟨asymSpec_isGInvariant, ⟨asymRepairSub, isRepair_iff.2 ⟨hne, ?_⟩⟩, ?_⟩
  · rw [KripkeStructure.models_iff]
    intro s₀ hs₀
    have hs₀_eq : s₀ = .s0 := by
      rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff] at hs₀
      exact hs₀.1
    subst hs₀_eq
    rw [asymSpec, KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_EX_iff,
      KripkeStructure.satisfies_EX_iff]
    constructor
    · refine ⟨.a1, by rw [Substructure.toKripkeStructure_rel]; exact trivial, ?_⟩
      rw [KripkeStructure.satisfies_AG_iff]
      intro π hπ h0 k
      have hall : ∀ n, π n = .a1 := by
        intro n
        induction n with
        | zero => exact h0
        | succ m ih =>
            have hstep := hπ.step m
            rw [Substructure.toKripkeStructure_rel, ih] at hstep
            cases hnext : π (m + 1) with
            | a1 => rfl
            | _ => rw [hnext] at hstep; exact False.elim hstep
      have ha1 : AsymState.a1 ∈ asymRepairSub.states := by simp [asymRepairSub]
      rw [hall k, KripkeStructure.satisfies_atom_iff,
        asymRepairSub.toKripkeStructure_label_of_mem hne ha1]
      rfl
    · refine ⟨.a2, by rw [Substructure.toKripkeStructure_rel]; exact trivial, ?_⟩
      rw [KripkeStructure.satisfies_EF_iff]
      let π : ℕ → AsymState := fun n ↦ if n = 0 then .a2 else .b2
      refine ⟨π, ?_, rfl, 1, ?_⟩
      · rw [KripkeStructure.isFullpath_iff]
        intro i
        rw [Substructure.toKripkeStructure_rel]
        cases i <;> exact trivial
      · have hb2 : AsymState.b2 ∈ asymRepairSub.states := by simp [asymRepairSub]
        change (asymRepairSub.toKripkeStructure hne).Satisfies .b2 (.atom .q)
        rw [KripkeStructure.satisfies_atom_iff,
          asymRepairSub.toKripkeStructure_label_of_mem hne hb2]
        rfl
  · intro N hrep
    rw [isRepair_quotient_iff asymGroup asymRepMap asymSpec_isGInvariant, isRepair_iff] at hrep
    rcases hrep with ⟨hQne, hQmod⟩
    let Q := quotientMap asymGroup asymRepMap N
    have hs0_init : AsymState.s0 ∈ (Q.toKripkeStructure hQne).init := by
      obtain ⟨q₀, hq₀init, hq₀Q⟩ := Q.nonempty_init hQne
      rw [KripkeStructure.quotient_init] at hq₀init
      rcases hq₀init with ⟨s₀, hs₀, rfl⟩
      have hs₀_eq : s₀ = .s0 := hs₀
      subst hs₀_eq
      rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff]
      exact ⟨by rw [KripkeStructure.quotient_init]; exact ⟨.s0, rfl, rfl⟩, hq₀Q⟩
    rw [KripkeStructure.models_iff] at hQmod
    have hsat := hQmod .s0 hs0_init
    rw [asymSpec, KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_EX_iff,
      KripkeStructure.satisfies_EX_iff] at hsat
    rcases hsat with ⟨⟨t₁, ht₁rel, ht₁AG⟩, ⟨t₂, ht₂rel, ht₂EF⟩⟩
    have hsucc_eq : ∀ t, (Q.toKripkeStructure hQne).rel .s0 t → t = .a1 := by
      intro t ht
      rw [Substructure.toKripkeStructure_rel] at ht
      have hq := Q.rel_subset ht
      rw [KripkeStructure.quotient_rel_iff] at hq
      rcases hq with ⟨u, v, huv, hu, rfl⟩
      rw [RepMap.coe_apply] at hu
      rw [RepMap.coe_apply]
      change asymRel u v at huv
      cases u <;> cases v <;> simp_all [asymRel, asymRepMap]
    have ht₁_eq : t₁ = .a1 := hsucc_eq t₁ ht₁rel
    have ht₂_eq : t₂ = .a1 := hsucc_eq t₂ ht₂rel
    subst ht₁_eq
    rw [ht₂_eq] at ht₂EF
    rw [KripkeStructure.satisfies_AG_iff] at ht₁AG
    rw [KripkeStructure.satisfies_EF_iff] at ht₂EF
    rcases ht₂EF with ⟨π, hπ, hπ0, k, hk_q⟩
    have hk_p := ht₁AG π hπ hπ0 k
    have hmemQ : π k ∈ Q.states :=
      (Substructure.toKripkeStructure_states Q hQne) ▸ hπ.mem_states k
    have hmem : π k ∈ (asymKripke.quotient asymGroup asymRepMap).states :=
      Q.states_subset hmemQ
    have hlbl : (Q.toKripkeStructure hQne).label (π k) = asymLabel (π k) := by
      rw [Q.toKripkeStructure_label_of_mem hQne hmemQ,
        asymKripke.quotient_label_of_mem asymGroup asymRepMap hmem]
      rfl
    rw [KripkeStructure.satisfies_atom_iff, hlbl] at hk_p hk_q
    cases hx : π k <;> simp [hx, asymLabel] at hk_p hk_q

end AsymExample

end Papers.arxiv_2204_11376
