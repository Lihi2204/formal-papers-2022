module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.CongestStages
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# One-Step CONGEST Simulation — Part A (Helpers and Stages 2A–2D)

Subtree-aggregation lemmas, multiset-decoding bridges (`hasFlagTrue_map_fn`, `findNotify_map_fn`,
`findDown_map_fn`), and exact CONGEST state-simulation and `ValidMsg b` proofs for Stages 2A–2D
(`stage2A_sim`, `stage2B_sim`, `stage2C_sim`, `stage2D_sim`).

## Main results

* `Papers.arxiv_2210_11784.subtreeProp_root_eq_proposedWeight`, `subtreeProp_le_card`:
  bottom-up red-tree proposal aggregation agrees with `proposedWeight` and stays `≤ |V|`.
* `Papers.arxiv_2210_11784.stage2A_sim` – `stage2D_sim`: exact state formulas and `ValidMsg b`
  proofs for Stages 2A, 2B, 2C, and 2D.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

/-- Local commutativity instance for `pickMinPair`. -/
local instance instStdCommutativePickMinPairStepA : Std.Commutative pickMinPair :=
  ⟨pickMinPair_comm⟩

/-- Local associativity instance for `pickMinPair`. -/
local instance instStdAssociativePickMinPairStepA : Std.Associative pickMinPair :=
  ⟨pickMinPair_assoc⟩

/-! ### Cardinality, subtree-aggregation, and multiset message helpers -/

/-- Injectivity of `b`-bit identifiers implies `Fintype.card V ≤ 2 ^ b`. -/
theorem card_le_two_pow_of_id {V : Type*} [Fintype V] {b : ℕ} {id : V → ℕ}
    (hid : Function.Injective id) (hbits : ∀ v, id v < 2 ^ b) :
    Fintype.card V ≤ 2 ^ b := by
  have hinj : Function.Injective (fun v : V => (⟨id v, hbits v⟩ : Fin (2 ^ b))) := by
    intro u v h
    exact hid (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective _ hinj

/-- General tree-sum decomposition: the sum of `f` over `subtreeFinset F u` equals `f u` plus the
sum of subtree sums over `childrenFinset F u`. -/
theorem sum_subtreeFinset_eq_add_sum_children {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : ForestState V} (hF : ValidForest G F) (f : V → ℕ)
    {u : V} (hu : F.alive u = true) :
    ∑ x ∈ subtreeFinset F u, f x =
      f u + ∑ c ∈ childrenFinset F u, ∑ x ∈ subtreeFinset F c, f x := by
  classical
  have hdisj : (childrenFinset F u : Set V).PairwiseDisjoint (subtreeFinset F) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_subtreeFinset] at hx₁ hx₂
    rw [Finset.mem_coe, mem_childrenFinset] at hw₁ hw₂
    have hd₁ : F.depth w₁ = F.depth u + 1 := (hF.parent_spec w₁ u hw₁.1 hw₁.2).2.2.2
    have hd₂ : F.depth w₂ = F.depth u + 1 := (hF.parent_spec w₂ u hw₂.1 hw₂.2).2.2.2
    rcases hx₁.total hx₂ with h₁₂ | h₂₁
    · exact hne (h₁₂.eq_of_depth_eq hF (hd₁.trans hd₂.symm))
    · exact hne (h₂₁.eq_of_depth_eq hF (hd₂.trans hd₁.symm)).symm
  have hunion : subtreeFinset F u = insert u ((childrenFinset F u).biUnion (subtreeFinset F)) := by
    ext x
    simp only [mem_subtreeFinset, Finset.mem_insert, Finset.mem_biUnion, mem_childrenFinset]
    constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hex : ∀ y, IsAncestor F u y → y ≠ u →
            ∃ w, (F.alive w = true ∧ F.parent w = some u) ∧ IsAncestor F w y := by
          intro y hy
          induction hy with
          | refl _ => intro hne; exact absurd rfl hne
          | @step z p hz hp hup ih =>
            intro _
            by_cases hpu : p = u
            · subst hpu
              exact ⟨z, ⟨hz, hp⟩, IsAncestor.refl hz⟩
            · obtain ⟨w, hw, hwp⟩ := ih hpu
              exact ⟨w, hw, IsAncestor.step hz hp hwp⟩
        exact hex x hx hxu
    · rintro (rfl | ⟨w, ⟨hw_a, hw_p⟩, hwx⟩)
      · exact IsAncestor.refl hu
      · exact (IsAncestor.step hw_a hw_p (IsAncestor.refl hu)).trans hwx
  have hnotmem : u ∉ (childrenFinset F u).biUnion (subtreeFinset F) := by
    simp only [Finset.mem_biUnion, mem_childrenFinset, mem_subtreeFinset, not_exists, not_and]
    intro w hw hwu
    have hd : F.depth w = F.depth u + 1 := (hF.parent_spec w u hw.1 hw.2).2.2.2
    have hle := (hwu.spec hF).2.2.2
    omega
  rw [hunion, Finset.sum_insert hnotmem, Finset.sum_biUnion hdisj]

/-- Local proposed subtree weight received directly at vertex `w` from adjacent proposers. -/
noncomputable def localProp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (i : ℕ) (F : ForestState V)
    (w : V) : ℕ :=
  ∑ v ∈ (proposerFinset G id i F).filter fun v => bestRedNbr G id i F v = some w,
    (subtreeFinset F v).card

/-- Cumulative proposed subtree weight aggregated over the subtree of `u` in `F`. -/
noncomputable def subtreeProp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (i : ℕ) (F : ForestState V)
    (u : V) : ℕ :=
  ∑ w ∈ subtreeFinset F u, localProp G id i F w

/-- Unfolding formula for `subtreeProp` as a sum of `localProp`. -/
theorem subtreeProp_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    subtreeProp G id i F u = ∑ w ∈ subtreeFinset F u, localProp G id i F w := by rfl

/-- Unfolding formula for `localProp`. -/
theorem localProp_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (i : ℕ) (F : ForestState V) (w : V) :
    localProp G id i F w =
      ∑ v ∈ (proposerFinset G id i F).filter fun v => bestRedNbr G id i F v = some w,
        (subtreeFinset F v).card := by rfl

/-- At any root `r`, `subtreeProp G id i F r` equals `proposedWeight G id i F r`. -/
theorem subtreeProp_root_eq_proposedWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {r : V}
    (hr : F.alive r = true) (hpar : F.parent r = none) :
    subtreeProp G id i F r = proposedWeight G id i F r := by
  classical
  rw [subtreeProp_eq_sum, proposedWeight_eq]
  simp only [localProp_eq_sum]
  have hdisj : (subtreeFinset F r : Set V).PairwiseDisjoint
      (fun w => (proposerFinset G id i F).filter fun v => bestRedNbr G id i F v = some w) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter] at hv₁ hv₂
    exact hne (Option.some.inj (hv₁.2.symm.trans hv₂.2))
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, subtreeFinset_eq_treeFinset hF hr hpar,
    mem_treeFinset, targetRoot_eq_some_iff]
  constructor
  · rintro ⟨w, ⟨_, hwr⟩, hv, hbw⟩
    exact ⟨hv, w, hbw, hwr⟩
  · rintro ⟨hv, w, hbw, hwr⟩
    have hw_red : isRed id i F w = true := ((bestRedNbr_eq_some_iff G hid i F v w).1 hbw).1.2
    have hw_a : F.alive w = true := (isRed_eq_true_iff id i F w).1 hw_red |>.1
    exact ⟨w, ⟨hw_a, hwr⟩, hv, hbw⟩

/-- `subtreeProp G id i F u` is bounded above by `Fintype.card V` for every vertex `u`. -/
theorem subtreeProp_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) (u : V) :
    subtreeProp G id i F u ≤ Fintype.card V := by
  classical
  rw [subtreeProp_eq_sum]
  simp only [localProp_eq_sum]
  have hdisj_w : (subtreeFinset F u : Set V).PairwiseDisjoint
      (fun w => (proposerFinset G id i F).filter fun v => bestRedNbr G id i F v = some w) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter] at hv₁ hv₂
    exact hne (Option.some.inj (hv₁.2.symm.trans hv₂.2))
  rw [← Finset.sum_biUnion hdisj_w]
  set S := (subtreeFinset F u).biUnion
    (fun w => (proposerFinset G id i F).filter fun v => bestRedNbr G id i F v = some w)
  have hS_disj : (S : Set V).PairwiseDisjoint (subtreeFinset F) := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter,
      mem_proposerFinset_iff G hF] at hv₁ hv₂
    obtain ⟨_, _, hp₁, _⟩ := hv₁
    obtain ⟨_, _, hp₂, _⟩ := hv₂
    exact disjoint_subtree_of_isProposer G hp₁ hp₂ hne
  rw [← Finset.card_biUnion hS_disj]
  exact Finset.card_le_univ _

/-- Bridge for `hasFlagTrue (id p)` over a neighbor-mapped `ClusterMsg.flag` multiset. -/
theorem hasFlagTrue_map_fn {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    (s : Finset V) {p : V} (hp : p ∈ s) (f : V → ClusterMsg) (q flagVal : V → Bool)
    (hf : ∀ w ∈ s, f w = if q w then ClusterMsg.flag (id w) (flagVal w) else .silent) :
    hasFlagTrue (id p) (s.val.map f) = (q p && flagVal p) := by
  rw [Bool.eq_iff_iff, hasFlagTrue_eq_true_iff, Multiset.mem_map]
  constructor
  · rintro ⟨w, hw, hfw⟩
    have hws : w ∈ s := hw
    rw [hf w hws] at hfw
    cases hqw : q w with
    | false => simp [hqw] at hfw
    | true =>
      simp only [hqw, ↓reduceIte, ClusterMsg.flag.injEq] at hfw
      have heq : w = p := hid hfw.1
      subst heq
      simp [hqw, hfw.2]
  · intro h
    obtain ⟨hqp, hfp⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨p, hp, by rw [hf p hp, hqp, hfp]; rfl⟩

/-- Bridge for `findNotify (id w₀)` over a neighbor-mapped `notifyAcc`/`notifyDec` multiset. -/
theorem findNotify_map_fn {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    (s : Finset V) {w₀ : V} (hw₀ : w₀ ∈ s) (f : V → ClusterMsg) (q acc : V → Bool)
    (rt dep : V → ℕ)
    (hf : ∀ w ∈ s, f w = if q w then
        (if acc w then ClusterMsg.notifyAcc (id w) (rt w) (dep w) else ClusterMsg.notifyDec (id w))
      else .silent)
    (hq₀ : q w₀ = true) :
    findNotify (id w₀) (s.val.map f) =
      if acc w₀ then some (some (rt w₀, dep w₀)) else some none := by
  cases hacc : acc w₀ with
  | false =>
    have hmem : ClusterMsg.notifyDec (id w₀) ∈ s.val.map f :=
      Multiset.mem_map.2 ⟨w₀, hw₀, by rw [hf w₀ hw₀, hq₀, hacc]; rfl⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using findNotify_of_mem_notifyDec hmem
  | true =>
    have hnotmem : ClusterMsg.notifyDec (id w₀) ∉ s.val.map f := by
      intro hmem
      obtain ⟨w, hw, hfw⟩ := Multiset.mem_map.1 hmem
      have hws : w ∈ s := hw
      rw [hf w hws] at hfw
      cases hqw : q w with
      | false => simp [hqw] at hfw
      | true =>
        cases haw : acc w with
        | true => simp [hqw, haw] at hfw
        | false =>
          simp only [hqw, haw, Bool.false_eq_true, ↓reduceIte, ClusterMsg.notifyDec.injEq] at hfw
          have heq : w = w₀ := hid hfw
          subst heq
          rw [hacc] at haw; cases haw
    rw [findNotify_of_notMem_notifyDec hnotmem, Multiset.map_map]
    simp only [↓reduceIte]
    have hfold : (s.val.map (extractNotifyAcc (id w₀) ∘ f)).fold pickMinPair none =
        some (rt w₀, dep w₀) := by
      refine fold_pickMinPair_unique_some s hw₀ (extractNotifyAcc (id w₀) ∘ f) ?_ ?_
      · simp only [Function.comp_apply, hf w₀ hw₀, hq₀, hacc, ↓reduceIte,
          extractNotifyAcc_notifyAcc_eq]
      · intro w hw hne
        simp only [Function.comp_apply, hf w hw]
        cases hqw : q w with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, extractNotifyAcc_silent]
        | true =>
          cases haw : acc w with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, extractNotifyAcc_notifyDec]
          | true =>
            have hidne : id w ≠ id w₀ := fun h => hne (hid h)
            simp only [↓reduceIte, extractNotifyAcc_notifyAcc_ne hidne]
    rw [hfold]
    rfl

/-- Bridge for `findDown (id w₀)` over a neighbor-mapped `downAcc`/`downDec` multiset. -/
theorem findDown_map_fn {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    (s : Finset V) {w₀ : V} (hw₀ : w₀ ∈ s) (f : V → ClusterMsg) (q : V → Bool)
    (out : V → Option (Option (ℕ × ℕ)))
    (hf : ∀ w ∈ s, f w = if q w then
        match out w with
        | none => .silent
        | some none => ClusterMsg.downDec (id w)
        | some (some (rid, dep)) => ClusterMsg.downAcc (id w) rid dep
      else .silent)
    (hq₀ : q w₀ = true) :
    findDown (id w₀) (s.val.map f) = out w₀ := by
  cases hout : out w₀ with
  | none =>
    have hnotmem : ClusterMsg.downDec (id w₀) ∉ s.val.map f := by
      intro hmem
      obtain ⟨w, hw, hfw⟩ := Multiset.mem_map.1 hmem
      have hws : w ∈ s := hw
      rw [hf w hws] at hfw
      cases hqw : q w with
      | false => simp [hqw] at hfw
      | true =>
        simp only [hqw, ↓reduceIte] at hfw
        cases how : out w with
        | none => simp [how] at hfw
        | some o =>
          cases o with
          | some p => simp [how] at hfw
          | none =>
            simp only [how, ClusterMsg.downDec.injEq] at hfw
            have heq : w = w₀ := hid hfw
            subst heq
            rw [hout] at how; cases how
    rw [findDown_of_notMem_downDec hnotmem, Multiset.map_map]
    have hfold : (s.val.map (extractDownAcc (id w₀) ∘ f)).fold pickMinPair none = none := by
      rw [fold_pickMinPair_eq_none]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      have hws : w ∈ s := hw
      simp only [Function.comp_apply, hf w hws]
      cases hqw : q w with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, extractDownAcc_silent]
      | true =>
        simp only [↓reduceIte]
        cases how : out w with
        | none => exact extractDownAcc_silent (id w₀)
        | some o =>
          cases o with
          | none => exact extractDownAcc_downDec (id w₀) (id w)
          | some p =>
            rcases p with ⟨rid, dep⟩
            have hne : w ≠ w₀ := by
              rintro rfl
              rw [hout] at how; cases how
            have hidne : id w ≠ id w₀ := fun h => hne (hid h)
            exact extractDownAcc_downAcc_ne hidne rid dep
    rw [hfold]
    rfl
  | some o =>
    cases o with
    | none =>
      have hmem : ClusterMsg.downDec (id w₀) ∈ s.val.map f :=
        Multiset.mem_map.2 ⟨w₀, hw₀, by rw [hf w₀ hw₀, hq₀, hout]; rfl⟩
      exact findDown_of_mem_downDec hmem
    | some p =>
      rcases p with ⟨rid, dep⟩
      have hnotmem : ClusterMsg.downDec (id w₀) ∉ s.val.map f := by
        intro hmem
        obtain ⟨w, hw, hfw⟩ := Multiset.mem_map.1 hmem
        have hws : w ∈ s := hw
        rw [hf w hws] at hfw
        cases hqw : q w with
        | false => simp [hqw] at hfw
        | true =>
          simp only [hqw, ↓reduceIte] at hfw
          cases how : out w with
          | none => simp [how] at hfw
          | some o' =>
            cases o' with
            | some _ => simp [how] at hfw
            | none =>
              simp only [how, ClusterMsg.downDec.injEq] at hfw
              have heq : w = w₀ := hid hfw
              subst heq
              rw [hout] at how; cases how
      rw [findDown_of_notMem_downDec hnotmem, Multiset.map_map]
      have hfold : (s.val.map (extractDownAcc (id w₀) ∘ f)).fold pickMinPair none =
          some (rid, dep) := by
        refine fold_pickMinPair_unique_some s hw₀ (extractDownAcc (id w₀) ∘ f) ?_ ?_
        · simp only [Function.comp_apply, hf w₀ hw₀, hq₀, hout, ↓reduceIte,
            extractDownAcc_downAcc_eq]
        · intro w hw hne
          simp only [Function.comp_apply, hf w hw]
          cases hqw : q w with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, extractDownAcc_silent]
          | true =>
            simp only [↓reduceIte]
            cases how : out w with
            | none => exact extractDownAcc_silent (id w₀)
            | some o' =>
              cases o' with
              | none => exact extractDownAcc_downDec (id w₀) (id w)
              | some p' =>
                rcases p' with ⟨rid', dep'⟩
                have hidne : id w ≠ id w₀ := fun h => hne (hid h)
                exact extractDownAcc_downAcc_ne hidne rid' dep'
      rw [hfold]
      rfl

/-! ### `MatchesForest` color helpers and decidable proposer indicator -/

/-- Under `MatchesForest`, local red check matches `isRed id i F u`. -/
theorem matchesForest_isRed {V : Type*} {id : V → ℕ} {i : ℕ} {F : ForestState V}
    {x : V → ClusterNodeState} (hx : MatchesForest id F x) (u : V) :
    ((x u).alive && !((x u).rootId.testBit i)) = isRed id i F u := by
  rw [hx.alive_eq u]
  cases ha : F.alive u with
  | false => rw [isRed_of_not_alive _ _ _ ha]; rfl
  | true => rw [isRed_of_alive _ _ _ ha, hx.rootId_eq u ha]; rfl

/-- Under `MatchesForest`, local blue check matches `isBlue id i F u`. -/
theorem matchesForest_isBlue {V : Type*} {id : V → ℕ} {i : ℕ} {F : ForestState V}
    {x : V → ClusterNodeState} (hx : MatchesForest id F x) (u : V) :
    ((x u).alive && (x u).rootId.testBit i) = isBlue id i F u := by
  rw [hx.alive_eq u]
  cases ha : F.alive u with
  | false => rw [isBlue_of_not_alive _ _ _ ha]; rfl
  | true => rw [isBlue_of_alive _ _ _ ha, hx.rootId_eq u ha]; rfl

/-- Decidable boolean indicator of `IsProposer G id i F u`. -/
def isProposerB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Bool :=
  isBlue id i F u && decide (highestRedAdj G id i F u = some u)

/-- In a valid forest, `isProposerB G id i F u = true ↔ IsProposer G id i F u`. -/
theorem isProposerB_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} {i : ℕ} {F : ForestState V} (hF : ValidForest G F) (u : V) :
    isProposerB G id i F u = true ↔ IsProposer G id i F u := by
  simp only [isProposerB, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact (isProposer_iff_highestRedAdj_eq_self G hF u).symm

/-! ### Protocol `send`/`recv` equation lemmas for Stages 2A–2D -/

private theorem stage2A_send (i r : ℕ) (s : ClusterNodeState) :
    (stage2A i).send r s =
      if s.alive && !(s.rootId.testBit i) then ClusterMsg.pair s.rootId s.nodeId else .silent := rfl

private theorem stage2A_recv (i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2A i).recv r s msgs =
      let best := foldMinPair msgs
      let blue := s.alive && s.rootId.testBit i
      { s with
        wasBlue := blue
        oldDepth := s.depth
        oldParentId := s.parentId
        bestRedNbr := best
        ancHasRedAdj := if s.depth == 0 then best.isSome else false
        isProposer := if s.depth == 0 then best.isSome else false
        subSize := 1
        propOutcome := none } := rfl

private theorem stage2B_send (i r : ℕ) (s : ClusterNodeState) :
    (stage2B i).send r s =
      if s.alive && s.rootId.testBit i && s.depth == r then
        ClusterMsg.flag s.nodeId s.ancHasRedAdj
      else .silent := rfl

private theorem stage2B_recv (i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2B i).recv r s msgs =
      if s.alive && s.rootId.testBit i && s.depth == r + 1 then
        match s.parentId with
        | some pid =>
          let parentAnc := hasFlagTrue pid msgs
          { s with
            isProposer := !parentAnc && s.bestRedNbr.isSome
            ancHasRedAdj := parentAnc || s.bestRedNbr.isSome }
        | none => s
      else s := rfl

private theorem stage2C_send (b i r : ℕ) (s : ClusterNodeState) :
    (stage2C b i).send r s =
      if s.alive && s.rootId.testBit i && s.depth == phaseDepthBound b - r then
        match s.parentId with
        | some pid => ClusterMsg.pair pid s.subSize
        | none => .silent
      else .silent := rfl

private theorem stage2C_recv (b i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2C b i).recv r s msgs =
      if s.alive && s.rootId.testBit i && s.depth + 1 == phaseDepthBound b - r then
        { s with subSize := s.subSize + sumPairsFor s.nodeId msgs }
      else s := rfl

private theorem stage2D_send (i r : ℕ) (s : ClusterNodeState) :
    (stage2D i).send r s =
      if s.alive && s.rootId.testBit i && s.isProposer then
        match s.bestRedNbr with
        | some (_, wid) => ClusterMsg.pair wid s.subSize
        | none => .silent
      else .silent := rfl

private theorem stage2D_recv (i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2D i).recv r s msgs =
      { s with redSubSize := 1, redSubProp := sumPairsFor s.nodeId msgs } := rfl

/-! ### Stage 2A–2D simulation proofs -/

section StagesAD

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Stage 2A (`1` round) exact state formula and message validity. -/
theorem stage2A_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} {x : V → ClusterNodeState}
    (hx : MatchesForest id F x) :
    (∀ u, (stage2A i).state G x 1 u =
      let best := (bestRedNbr G id i F u).map fun w => (id (F.root w), id w)
      { x u with
        wasBlue := isBlue id i F u
        oldDepth := (x u).depth
        oldParentId := (x u).parentId
        bestRedNbr := best
        ancHasRedAdj := if (x u).depth == 0 then best.isSome else false
        isProposer := if (x u).depth == 0 then best.isSome else false
        subSize := 1
        propOutcome := none }) ∧
    (∀ r < 1, ∀ v, ValidMsg b ((stage2A i).send r ((stage2A i).state G x r v))) := by
  have hsend : ∀ w, (stage2A i).send 0 (x w) =
      if isRed id i F w then ClusterMsg.pair (id (F.root w)) (id w) else .silent := by
    intro w
    rw [stage2A_send, matchesForest_isRed hx w]
    cases hr : isRed id i F w with
    | false => rfl
    | true =>
      have ha : F.alive w = true := (isRed_eq_true_iff id i F w).1 hr |>.1
      simp only [↓reduceIte, hx.rootId_eq w ha, hx.nodeId_eq w]
  constructor
  · intro u
    rw [BroadcastProtocol.state_succ]
    change (stage2A i).recv 0 (x u)
      ((G.neighborFinset u).val.map fun w => (stage2A i).send 0 (x w)) = _
    rw [stage2A_recv, matchesForest_isBlue hx u]
    have hmap : ((G.neighborFinset u).val.map fun w => (stage2A i).send 0 (x w)) =
        (G.neighborFinset u).val.map fun w =>
          if isRed id i F w then ClusterMsg.pair (id (F.root w)) (id w) else .silent :=
      Multiset.map_congr rfl fun w _ => hsend w
    rw [hmap, foldMinPair_map_ite_pair hid, ← bestRedNbr_eq]
  · intro r hr v
    have hr0 : r = 0 := by omega
    subst hr0
    change ValidMsg b ((stage2A i).send 0 (x v))
    rw [hsend v]
    split_ifs
    · exact ⟨(hbits (F.root v)).trans (two_pow_lt_two_pow_succ b),
        (hbits v).trans (two_pow_lt_two_pow_succ b)⟩
    · trivial

/-- Stage 2B (`D` rounds) exact state formula and message validity. -/
theorem stage2B_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hbest : ∀ u, (x u).bestRedNbr = (bestRedNbr G id i F u).map fun w => (id (F.root w), id w))
    (hanc0 : ∀ u, isBlue id i F u = true → F.depth u = 0 →
      (x u).ancHasRedAdj = (bestRedNbr G id i F u).isSome)
    (hprop0 : ∀ u, isBlue id i F u = true → F.depth u = 0 →
      (x u).isProposer = (bestRedNbr G id i F u).isSome) :
    let D := phaseDepthBound b
    (∀ u, (stage2B i).state G x D u =
      if isBlue id i F u = true then
        { x u with
          ancHasRedAdj := (highestRedAdj G id i F u).isSome
          isProposer := isProposerB G id i F u }
      else x u) ∧
    (∀ r < D, ∀ v, ValidMsg b ((stage2B i).send r ((stage2B i).state G x r v))) := by
  set D := phaseDepthBound b
  have hinv : ∀ r, ∀ u, (stage2B i).state G x r u =
      if isBlue id i F u = true ∧ F.depth u ≤ r then
        { x u with
          ancHasRedAdj := (highestRedAdj G id i F u).isSome
          isProposer := isProposerB G id i F u }
      else x u := by
    intro r
    induction r with
    | zero =>
      intro u
      change x u = _
      by_cases hcond : isBlue id i F u = true ∧ F.depth u ≤ 0
      · rw [ite_eq_left hcond]
        have hb := hcond.1
        have hd0 : F.depth u = 0 := by omega
        have ha : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hb |>.1
        have hpar : F.parent u = none := (hF.parent_none_iff u ha).2 hd0
        have hanc_only : ∀ a, IsAncestor F a u → a = u := by
          intro a h
          cases h with
          | refl _ => rfl
          | step _ hp _ => rw [hpar] at hp; cases hp
        have hhr_eq : (highestRedAdj G id i F u).isSome = (bestRedNbr G id i F u).isSome := by
          cases hbr : bestRedNbr G id i F u with
          | none =>
            have hnr : hasRedNbr G id i F u = false := (bestRedNbr_eq_none_iff G id i F u).1 hbr
            have hhi : highestRedAdj G id i F u = none :=
              (highestRedAdj_eq_none_iff G hF ha).2 fun a ha' => by rw [hanc_only a ha']; exact hnr
            simp [hhi]
          | some w =>
            have hnr : hasRedNbr G id i F u = true := by
              cases h : hasRedNbr G id i F u with
              | true => rfl
              | false =>
                have := (bestRedNbr_eq_none_iff G id i F u).2 h
                rw [hbr] at this; cases this
            have hpr : IsProposer G id i F u :=
              (isProposer_iff G id i F u).2
                ⟨hb, hnr, fun a ha' hne => absurd (hanc_only a ha') hne⟩
            have hhi : highestRedAdj G id i F u = some u :=
              (highestRedAdj_eq_some_iff G hF hb u).2 ⟨IsAncestor.refl ha, hpr⟩
            simp [hhi]
        have hpr_eq : isProposerB G id i F u = (bestRedNbr G id i F u).isSome := by
          rw [Bool.eq_iff_iff, isProposerB_eq_true_iff G hF u, isProposer_iff]
          cases hbr : bestRedNbr G id i F u with
          | none =>
            have hnr : hasRedNbr G id i F u = false := (bestRedNbr_eq_none_iff G id i F u).1 hbr
            simp [hnr]
          | some w =>
            have hnr : hasRedNbr G id i F u = true := by
              cases h : hasRedNbr G id i F u with
              | true => rfl
              | false =>
                have := (bestRedNbr_eq_none_iff G id i F u).2 h
                rw [hbr] at this; cases this
            simp only [Option.isSome_some, iff_true]
            exact ⟨hb, hnr, fun a ha' hne => absurd (hanc_only a ha') hne⟩
        have h1 : (highestRedAdj G id i F u).isSome = (x u).ancHasRedAdj :=
          hhr_eq.trans (hanc0 u hb hd0).symm
        have h2 : isProposerB G id i F u = (x u).isProposer :=
          hpr_eq.trans (hprop0 u hb hd0).symm
        rw [h1, h2]
      · rw [ite_eq_right hcond]
    | succ r ih =>
      set st := (stage2B i).state G x r
      have hsend : ∀ w, (stage2B i).send r (st w) =
          if isBlue id i F w && decide (F.depth w = r) then
            ClusterMsg.flag (id w) (highestRedAdj G id i F w).isSome
          else .silent := by
        intro w
        rw [stage2B_send]
        cases hbw : isBlue id i F w with
        | false =>
          have hnb : ((x w).alive && (x w).rootId.testBit i) = false :=
            (matchesForest_isBlue hx w).trans hbw
          have hst : st w = x w := by rw [ih w, ite_eq_right (by simp [hbw])]
          rw [hst]
          simp [hnb]
        | true =>
          have haw : F.alive w = true := (isBlue_eq_true_iff id i F w).1 hbw |>.1
          have hbl : ((x w).alive && (x w).rootId.testBit i) = true :=
            (matchesForest_isBlue hx w).trans hbw
          by_cases hdw : F.depth w = r
          · have hst : st w =
                { x w with
                  ancHasRedAdj := (highestRedAdj G id i F w).isSome
                  isProposer := isProposerB G id i F w } := by
              rw [ih w, ite_eq_left ⟨hbw, by omega⟩]
            have hcond_l :
                ((x w).alive && (x w).rootId.testBit i && ((x w).depth == r)) = true := by
              rw [hbl, hx.depth_eq w haw, hdw, beq_self_eq_true]; rfl
            rw [hst]
            change (if ((x w).alive && (x w).rootId.testBit i && ((x w).depth == r)) = true then
              ClusterMsg.flag (x w).nodeId (highestRedAdj G id i F w).isSome else .silent) = _
            rw [ite_eq_left hcond_l, hx.nodeId_eq w]
            simp [hdw]
          · have hbeq : ((x w).depth == r) = false := by
              rw [hx.depth_eq w haw]; exact beq_false_of_ne hdw
            have hcond_f :
                ((x w).alive && (x w).rootId.testBit i && ((x w).depth == r)) = false := by
              rw [hbl, hbeq]; rfl
            by_cases hle : F.depth w ≤ r
            · have hst : st w =
                  { x w with
                    ancHasRedAdj := (highestRedAdj G id i F w).isSome
                    isProposer := isProposerB G id i F w } := by
                rw [ih w, ite_eq_left ⟨hbw, hle⟩]
              rw [hst]
              change (if ((x w).alive && (x w).rootId.testBit i && ((x w).depth == r)) = true
                then _ else _) = _
              rw [hcond_f]; simp [hdw]
            · have hst : st w = x w := by rw [ih w, ite_eq_right (fun h => hle h.2)]
              rw [hst, hcond_f]; simp [hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change (stage2B i).recv r (st u)
        ((G.neighborFinset u).val.map fun w => (stage2B i).send r (st w)) = _
      rw [stage2B_recv]
      cases hbu : isBlue id i F u with
      | false =>
        have hnb : ((x u).alive && (x u).rootId.testBit i) = false :=
          (matchesForest_isBlue hx u).trans hbu
        have hst : st u = x u := by rw [ih u, ite_eq_right (by simp [hbu])]
        rw [hst, hnb]
        simp
      | true =>
        have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
        have hbl : ((x u).alive && (x u).rootId.testBit i) = true :=
          (matchesForest_isBlue hx u).trans hbu
        by_cases hdu : F.depth u = r + 1
        · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => by omega)]
          have hcond_l :
              ((x u).alive && (x u).rootId.testBit i && ((x u).depth == r + 1)) = true := by
            rw [hbl, hx.depth_eq u hau, hdu, beq_self_eq_true]; rfl
          rw [hst, ite_eq_left hcond_l, ite_eq_left ⟨rfl, by omega⟩]
          cases hpar : F.parent u with
          | none =>
            have h0 := (hF.parent_none_iff u hau).1 hpar
            omega
          | some p =>
            obtain ⟨hp_a, hadj, hp_rt, hp_dep⟩ := hF.parent_spec u p hau hpar
            have hp_blue : isBlue id i F p = true := by
              have hbit := (isBlue_eq_true_iff id i F u).1 hbu |>.2
              exact (isBlue_eq_true_iff id i F p).2 ⟨hp_a, hp_rt ▸ hbit⟩
            have hp_mem : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hadj
            have hflag : hasFlagTrue (id p)
                ((G.neighborFinset u).val.map fun w => (stage2B i).send r (st w)) =
                (highestRedAdj G id i F p).isSome := by
              have hfl := hasFlagTrue_map_fn hid (G.neighborFinset u) hp_mem
                (fun w => (stage2B i).send r (st w))
                (fun w => isBlue id i F w && decide (F.depth w = r))
                (fun w => (highestRedAdj G id i F w).isSome)
                (fun w _ => hsend w)
              rw [hfl]
              have hpd : F.depth p = r := by omega
              simp [hp_blue, hpd]
            have hpar_id : (x u).parentId = some (id p) := by
              rw [hx.parentId_eq u hau, hpar]; rfl
            have hbr_some : (x u).bestRedNbr.isSome = hasRedNbr G id i F u := by
              rw [hbest u, Option.isSome_map]
              cases hbr : bestRedNbr G id i F u with
              | none => simp [(bestRedNbr_eq_none_iff G id i F u).1 hbr]
              | some w =>
                cases h : hasRedNbr G id i F u with
                | true => rfl
                | false =>
                  have := (bestRedNbr_eq_none_iff G id i F u).2 h
                  rw [hbr] at this; cases this
            have hprop_eq : (!(highestRedAdj G id i F p).isSome && hasRedNbr G id i F u) =
                isProposerB G id i F u := by
              rw [Bool.eq_iff_iff, Bool.and_eq_true_iff, Bool.not_eq_true',
                Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
                isProposerB_eq_true_iff G hF u, isProposer_iff,
                highestRedAdj_eq_none_iff G hF hp_a]
              constructor
              · rintro ⟨hp_none, hu_red⟩
                exact ⟨hbu, hu_red, fun a ha hne => hp_none a (ha.of_ne_parent hne hpar)⟩
              · rintro ⟨_, hu_red, hu_min⟩
                refine ⟨fun a ha => ?_, hu_red⟩
                have hne : a ≠ u := by
                  rintro rfl
                  have := (ha.spec hF).2.2.2
                  omega
                exact hu_min a (IsAncestor.step hau hpar ha) hne
            have hanc_eq : ((highestRedAdj G id i F p).isSome || hasRedNbr G id i F u) =
                (highestRedAdj G id i F u).isSome := by
              cases hhp : highestRedAdj G id i F p with
              | some v =>
                have hv := (highestRedAdj_eq_some_iff G hF hp_blue v).1 hhp
                have hhu : highestRedAdj G id i F u = some v :=
                  (highestRedAdj_eq_some_iff G hF hbu v).2
                    ⟨IsAncestor.step hau hpar hv.1, hv.2⟩
                simp [hhu]
              | none =>
                have hp_none := (highestRedAdj_eq_none_iff G hF hp_a).1 hhp
                cases hr : hasRedNbr G id i F u with
                | false =>
                  have hhu : highestRedAdj G id i F u = none :=
                    (highestRedAdj_eq_none_iff G hF hau).2 fun a ha => by
                      by_cases hau' : a = u
                      · subst hau'; exact hr
                      · exact hp_none a (ha.of_ne_parent hau' hpar)
                  simp [hhu]
                | true =>
                  have hpr : IsProposer G id i F u :=
                    (isProposer_iff G id i F u).2
                      ⟨hbu, hr, fun a ha hne => hp_none a (ha.of_ne_parent hne hpar)⟩
                  have hhu : highestRedAdj G id i F u = some u :=
                    (highestRedAdj_eq_some_iff G hF hbu u).2 ⟨IsAncestor.refl hau, hpr⟩
                  simp [hhu]
            rw [hpar_id]
            dsimp only
            rw [hflag, hbr_some, hprop_eq, hanc_eq, hpar_id]
        · have hbeq : ((x u).depth == r + 1) = false := by
            rw [hx.depth_eq u hau]; exact beq_false_of_ne hdu
          have hcond_f :
              ((x u).alive && (x u).rootId.testBit i && ((x u).depth == r + 1)) = false := by
            rw [hbl, hbeq]; rfl
          by_cases hle : F.depth u ≤ r
          · have hst : st u =
                { x u with
                  ancHasRedAdj := (highestRedAdj G id i F u).isSome
                  isProposer := isProposerB G id i F u } := by
              rw [ih u, ite_eq_left ⟨hbu, hle⟩]
            rw [hst]
            change (if ((x u).alive && (x u).rootId.testBit i && ((x u).depth == r + 1)) = true
              then _ else _) = _
            rw [hcond_f, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨rfl, by omega⟩]
          · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => hle h.2)]
            rw [hst, hcond_f, ite_eq_right Bool.false_ne_true,
              ite_eq_right (fun h => hle (by omega))]
  refine ⟨fun u => ?_, fun r hr v => ?_⟩
  · rw [hinv D u]
    by_cases hb : isBlue id i F u = true
    · have ha : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hb |>.1
      rw [ite_eq_left ⟨hb, hdep u ha⟩, ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb h.1), ite_eq_right hb]
  · rw [stage2B_send, hinv r v]
    by_cases hc : isBlue id i F v = true ∧ F.depth v ≤ r
    · rw [ite_eq_left hc]
      split_ifs
      · change (x v).nodeId < 2 ^ (b + 1)
        rw [hx.nodeId_eq v]
        exact (hbits v).trans (two_pow_lt_two_pow_succ b)
      · trivial
    · rw [ite_eq_right hc]
      split_ifs
      · rw [hx.nodeId_eq v]
        exact (hbits v).trans (two_pow_lt_two_pow_succ b)
      · trivial

omit [DecidableEq V] in
/-- Stage 2C (`D` rounds) exact state formula and message validity. -/
theorem stage2C_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hsub1 : ∀ u, (x u).subSize = 1) :
    let D := phaseDepthBound b
    (∀ u, (stage2C b i).state G x D u =
      if isBlue id i F u = true then { x u with subSize := (subtreeFinset F u).card } else x u) ∧
    (∀ r < D, ∀ v, ValidMsg b ((stage2C b i).send r ((stage2C b i).state G x r v))) := by
  classical
  set D := phaseDepthBound b with hD_def
  have hcardV : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
  have hinv : ∀ r ≤ D, ∀ u, (stage2C b i).state G x r u =
      if isBlue id i F u = true ∧ D - r ≤ F.depth u then
        { x u with subSize := (subtreeFinset F u).card }
      else x u := by
    intro r hr
    induction r with
    | zero =>
      intro u
      change x u = _
      by_cases hcond : isBlue id i F u = true ∧ D - 0 ≤ F.depth u
      · rw [ite_eq_left hcond]
        have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hcond.1 |>.1
        have hnochild : childrenFinset F u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_childrenFinset] at hw
          have hwd := (hF.parent_spec w u hw.1 hw.2).2.2.2
          have hle := hdep w hw.1
          omega
        have hcard : (subtreeFinset F u).card = (x u).subSize := by
          rw [card_subtreeFinset_eq_one_add_sum_children hF hau, hnochild, hsub1 u]
          simp
        rw [hcard]
      · rw [ite_eq_right hcond]
    | succ r ih =>
      have ih_r := ih (by omega)
      set st := (stage2C b i).state G x r
      set d := D - r with hd_def
      have hd_pos : 1 ≤ d := by omega
      have hsend : ∀ w, (stage2C b i).send r (st w) =
          if isBlue id i F w && decide (F.depth w = d) then
            ClusterMsg.pair (match F.parent w with | some p => id p | none => 0)
              (subtreeFinset F w).card
          else .silent := by
        intro w
        rw [stage2C_send, ← hD_def, ← hd_def]
        cases hbw : isBlue id i F w with
        | false =>
          have hnb : ((x w).alive && (x w).rootId.testBit i) = false :=
            (matchesForest_isBlue hx w).trans hbw
          have hst : st w = x w := by rw [ih_r w, ite_eq_right (by simp [hbw])]
          rw [hst]
          simp [hnb]
        | true =>
          have haw : F.alive w = true := (isBlue_eq_true_iff id i F w).1 hbw |>.1
          have hbl : ((x w).alive && (x w).rootId.testBit i) = true :=
            (matchesForest_isBlue hx w).trans hbw
          by_cases hdw : F.depth w = d
          · have hst : st w = { x w with subSize := (subtreeFinset F w).card } := by
              rw [ih_r w, ite_eq_left ⟨hbw, by omega⟩]
            have hcond_l :
                ((x w).alive && (x w).rootId.testBit i && ((x w).depth == d)) = true := by
              rw [hbl, hx.depth_eq w haw, hdw, beq_self_eq_true]; rfl
            rw [hst]
            change (if ((x w).alive && (x w).rootId.testBit i && ((x w).depth == d)) = true then
              match (x w).parentId with
              | some pid => ClusterMsg.pair pid (subtreeFinset F w).card
              | none => .silent else .silent) = _
            rw [ite_eq_left hcond_l, hx.parentId_eq w haw]
            cases hp : F.parent w with
            | none =>
              have h0 := (hF.parent_none_iff w haw).1 hp
              omega
            | some p => simp [hdw]
          · have hbeq : ((x w).depth == d) = false := by
              rw [hx.depth_eq w haw]; exact beq_false_of_ne hdw
            have hcond_f :
                ((x w).alive && (x w).rootId.testBit i && ((x w).depth == d)) = false := by
              rw [hbl, hbeq]; rfl
            by_cases hle : D - r ≤ F.depth w
            · have hst : st w = { x w with subSize := (subtreeFinset F w).card } := by
                rw [ih_r w, ite_eq_left ⟨hbw, hle⟩]
              rw [hst]
              change (if ((x w).alive && (x w).rootId.testBit i && ((x w).depth == d)) = true
                then _ else _) = _
              rw [hcond_f]; simp [hdw]
            · have hst : st w = x w := by rw [ih_r w, ite_eq_right (fun h => hle h.2)]
              rw [hst, hcond_f]; simp [hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change (stage2C b i).recv r (st u)
        ((G.neighborFinset u).val.map fun w => (stage2C b i).send r (st w)) = _
      rw [stage2C_recv, ← hD_def, ← hd_def]
      cases hbu : isBlue id i F u with
      | false =>
        have hnb : ((x u).alive && (x u).rootId.testBit i) = false :=
          (matchesForest_isBlue hx u).trans hbu
        have hst : st u = x u := by rw [ih_r u, ite_eq_right (by simp [hbu])]
        rw [hst, hnb]
        simp
      | true =>
        have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
        have hbl : ((x u).alive && (x u).rootId.testBit i) = true :=
          (matchesForest_isBlue hx u).trans hbu
        by_cases hdu : F.depth u + 1 = d
        · have hst : st u = x u := by rw [ih_r u, ite_eq_right (fun h => by omega)]
          have hcond_l :
              ((x u).alive && (x u).rootId.testBit i && ((x u).depth + 1 == d)) = true := by
            rw [hbl, hx.depth_eq u hau, hdu, beq_self_eq_true]; rfl
          rw [hst, ite_eq_left hcond_l, ite_eq_left ⟨rfl, by omega⟩]
          have hsum := sumPairsFor_map_fn (G.neighborFinset u) (id u)
            (fun w => (stage2C b i).send r (st w))
            (fun w => isBlue id i F w && decide (F.depth w = d))
            (fun w => match F.parent w with | some p => id p | none => 0)
            (fun w => (subtreeFinset F w).card)
            (fun w _ => hsend w)
          have hfilt : (G.neighborFinset u).filter (fun w =>
              (isBlue id i F w && decide (F.depth w = d)) = true ∧
              (match F.parent w with | some p => id p | none => 0) = id u) =
              childrenFinset F u := by
            ext w
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Bool.and_eq_true_iff,
              decide_eq_true_eq, mem_childrenFinset]
            constructor
            · rintro ⟨_, ⟨hbw, hdw⟩, hpar_id⟩
              have haw : F.alive w = true := (isBlue_eq_true_iff id i F w).1 hbw |>.1
              cases hp : F.parent w with
              | none =>
                have h0 := (hF.parent_none_iff w haw).1 hp
                omega
              | some p =>
                rw [hp] at hpar_id
                exact ⟨haw, by rw [hid hpar_id]⟩
            · rintro ⟨haw, hp⟩
              obtain ⟨_, hadj, hrt, hdepw⟩ := hF.parent_spec w u haw hp
              have hbw : isBlue id i F w = true := by
                have hbit := (isBlue_eq_true_iff id i F u).1 hbu |>.2
                exact (isBlue_eq_true_iff id i F w).2 ⟨haw, hrt.symm ▸ hbit⟩
              exact ⟨hadj.symm, ⟨hbw, by omega⟩, by simp [hp]⟩
          have hval : (x u).subSize +
              sumPairsFor (x u).nodeId
                ((G.neighborFinset u).val.map fun w => (stage2C b i).send r (st w)) =
              (subtreeFinset F u).card := by
            rw [hsub1 u, hx.nodeId_eq u, hsum, hfilt,
              ← card_subtreeFinset_eq_one_add_sum_children hF hau]
          rw [hval]
        · have hbeq : ((x u).depth + 1 == d) = false := by
            rw [hx.depth_eq u hau]; exact beq_false_of_ne hdu
          have hcond_f :
              ((x u).alive && (x u).rootId.testBit i && ((x u).depth + 1 == d)) = false := by
            rw [hbl, hbeq]; rfl
          by_cases hle : D - r ≤ F.depth u
          · have hst : st u = { x u with subSize := (subtreeFinset F u).card } := by
              rw [ih_r u, ite_eq_left ⟨hbu, hle⟩]
            rw [hst]
            change (if ((x u).alive && (x u).rootId.testBit i && ((x u).depth + 1 == d)) = true
              then _ else _) = _
            rw [hcond_f, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨rfl, by omega⟩]
          · have hst : st u = x u := by rw [ih_r u, ite_eq_right (fun h => hle h.2)]
            rw [hst, hcond_f, ite_eq_right Bool.false_ne_true,
              ite_eq_right (fun h => hle (by omega))]
  refine ⟨fun u => ?_, fun r hr v => ?_⟩
  · rw [hinv D le_rfl u]
    by_cases hb : isBlue id i F u = true
    · rw [ite_eq_left ⟨hb, by omega⟩, ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb h.1), ite_eq_right hb]
  · rw [stage2C_send, ← hD_def]
    cases hbv : isBlue id i F v with
    | false =>
      have hnb : ((x v).alive && (x v).rootId.testBit i) = false :=
        (matchesForest_isBlue hx v).trans hbv
      have hst : (stage2C b i).state G x r v = x v := by
        rw [hinv r (Nat.le_of_lt hr) v, ite_eq_right (by simp [hbv])]
      rw [hst]
      simp only [hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      trivial
    | true =>
      have hav : F.alive v = true := (isBlue_eq_true_iff id i F v).1 hbv |>.1
      have hbl : ((x v).alive && (x v).rootId.testBit i) = true :=
        (matchesForest_isBlue hx v).trans hbv
      by_cases hdv : F.depth v = D - r
      · have hst : (stage2C b i).state G x r v = { x v with subSize := (subtreeFinset F v).card } :=
          by rw [hinv r (Nat.le_of_lt hr) v, ite_eq_left ⟨hbv, by omega⟩]
        have hcond_l :
            ((x v).alive && (x v).rootId.testBit i && ((x v).depth == D - r)) = true := by
          rw [hbl, hx.depth_eq v hav, hdv, beq_self_eq_true]; rfl
        rw [hst]
        change ValidMsg b (if ((x v).alive && (x v).rootId.testBit i && ((x v).depth == D - r))
            = true then
          match (x v).parentId with
          | some pid => ClusterMsg.pair pid (subtreeFinset F v).card
          | none => .silent else .silent)
        rw [ite_eq_left hcond_l, hx.parentId_eq v hav]
        cases hp : F.parent v with
        | none => trivial
        | some p =>
          refine ⟨(hbits p).trans (two_pow_lt_two_pow_succ b), ?_⟩
          exact lt_of_le_of_lt ((Finset.card_le_univ _).trans hcardV) (two_pow_lt_two_pow_succ b)
      · have hbeq : ((x v).depth == D - r) = false := by
          rw [hx.depth_eq v hav]; exact beq_false_of_ne hdv
        have hcond_f :
            ((x v).alive && (x v).rootId.testBit i && ((x v).depth == D - r)) = false := by
          rw [hbl, hbeq]; rfl
        by_cases hle : D - r ≤ F.depth v
        · have hst : (stage2C b i).state G x r v =
              { x v with subSize := (subtreeFinset F v).card } := by
            rw [hinv r (Nat.le_of_lt hr) v, ite_eq_left ⟨hbv, hle⟩]
          rw [hst]
          change ValidMsg b (if ((x v).alive && (x v).rootId.testBit i && ((x v).depth == D - r))
            = true then _ else .silent)
          rw [hcond_f]; trivial
        · have hst : (stage2C b i).state G x r v = x v := by
            rw [hinv r (Nat.le_of_lt hr) v, ite_eq_right (fun h => hle h.2)]
          rw [hst, hcond_f]; trivial

/-- Stage 2D (`1` round) exact state formula and message validity. -/
theorem stage2D_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hbest : ∀ u, (x u).bestRedNbr = (bestRedNbr G id i F u).map fun w => (id (F.root w), id w))
    (hprop : ∀ u, isBlue id i F u = true → (x u).isProposer = isProposerB G id i F u)
    (hsub : ∀ u, isBlue id i F u = true → (x u).subSize = (subtreeFinset F u).card) :
    (∀ u, (stage2D i).state G x 1 u =
      { x u with
        redSubSize := 1
        redSubProp := localProp G id i F u }) ∧
    (∀ r < 1, ∀ v, ValidMsg b ((stage2D i).send r ((stage2D i).state G x r v))) := by
  have hcardV : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
  have hsend : ∀ w, (stage2D i).send 0 (x w) =
      if isProposerB G id i F w then
        ClusterMsg.pair (match bestRedNbr G id i F w with | some t => id t | none => 0)
          (subtreeFinset F w).card
      else .silent := by
    intro w
    rw [stage2D_send, matchesForest_isBlue hx w]
    cases hbw : isBlue id i F w with
    | false =>
      have hnp : isProposerB G id i F w = false := by simp [isProposerB, hbw]
      simp [hnp]
    | true =>
      rw [hprop w hbw, hbest w, hsub w hbw]
      cases hpb : isProposerB G id i F w with
      | false => simp
      | true =>
        have hp : IsProposer G id i F w := (isProposerB_eq_true_iff G hF w).1 hpb
        simp only [Bool.and_true, ↓reduceIte]
        cases hbr : bestRedNbr G id i F w with
        | none =>
          have hnr := (bestRedNbr_eq_none_iff G id i F w).1 hbr
          rw [((isProposer_iff G id i F w).1 hp).2.1] at hnr; cases hnr
        | some t => rfl
  constructor
  · intro u
    rw [BroadcastProtocol.state_succ]
    change (stage2D i).recv 0 (x u)
      ((G.neighborFinset u).val.map fun w => (stage2D i).send 0 (x w)) = _
    rw [stage2D_recv]
    have hval : sumPairsFor (x u).nodeId
        ((G.neighborFinset u).val.map fun w => (stage2D i).send 0 (x w)) =
        localProp G id i F u := by
      rw [hx.nodeId_eq u]
      have hsum := sumPairsFor_map_fn (G.neighborFinset u) (id u)
        (fun w => (stage2D i).send 0 (x w))
        (fun w => isProposerB G id i F w)
        (fun w => match bestRedNbr G id i F w with | some t => id t | none => 0)
        (fun w => (subtreeFinset F w).card)
        (fun w _ => hsend w)
      rw [hsum, localProp_eq_sum]
      congr 1
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        isProposerB_eq_true_iff G hF w, mem_proposerFinset_iff G hF]
      constructor
      · rintro ⟨_, hp, htid⟩
        cases hbr : bestRedNbr G id i F w with
        | none =>
          have hnr := (bestRedNbr_eq_none_iff G id i F w).1 hbr
          rw [((isProposer_iff G id i F w).1 hp).2.1] at hnr; cases hnr
        | some t =>
          rw [hbr] at htid
          exact ⟨hp, by rw [hid htid]⟩
      · rintro ⟨hp, hbr⟩
        have hadj : G.Adj w u := ((bestRedNbr_eq_some_iff G hid i F w u).1 hbr).1.1
        exact ⟨hadj.symm, hp, by simp [hbr]⟩
    rw [hval]
  · intro r hr v
    have hr0 : r = 0 := by omega
    subst hr0
    change ValidMsg b ((stage2D i).send 0 (x v))
    rw [hsend v]
    cases hpb : isProposerB G id i F v with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      trivial
    | true =>
      have hp : IsProposer G id i F v := (isProposerB_eq_true_iff G hF v).1 hpb
      simp only [↓reduceIte]
      cases hbr : bestRedNbr G id i F v with
      | none =>
        have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hbr
        rw [((isProposer_iff G id i F v).1 hp).2.1] at hnr; cases hnr
      | some t =>
        exact ⟨(hbits t).trans (two_pow_lt_two_pow_succ b),
          lt_of_le_of_lt ((Finset.card_le_univ _).trans hcardV) (two_pow_lt_two_pow_succ b)⟩

end StagesAD

end Papers.arxiv_2210_11784
