module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Tactic.Linarith

/-!
# Communication complexity, decision tree rank, subcube and parity decision trees

This module formalizes Section 1.1.2 (Observation `obs:cc<D`), Section 6 (Proposition
`proposition:lifting`), Appendix A.1 (Definitions `def:rank`, `def:detparity`, `def:detsubcube`),
Appendix A.3 (communication complexity), and Appendix D (`section-proof-of-lifting`) of
`arXiv:2209.08042`.

## Main definitions

* `mergeBipartition`, `commComplexity`: deterministic communication complexity `CC(f)` with
  respect to a bi-partition `S ⊆ Fin n`.
* `decisionTreeRank`: decision tree rank `rank(f)`.
* `SubcubeDecisionTree`, `subcubeDecisionTreeComplexity`: subcube decision trees and `D^{sc}(f)`.
* `ParityDecisionTree`, `parityDecisionTreeComplexity`: parity decision trees and `PDT(f)`.

## Main results

* `obs_cc_le_D`: `CC(f) ≤ D(f)` for every bi-partition, with both quadratic implications.
* `prop_lifting_cc_subcube_dt`: `CC(f) ≤ 2 * D^{sc}(f) ≤ 2 * D(f)`.
* `prop_lifting_rank_subcube`: `rank(f) ≤ D^{sc}(f) ≤ rank(f) * (⌊log₂ n⌋ + 1)`.
* `commComplexity_le_two_mul_pdt`: `CC(f) ≤ 2 * PDT(f)`.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Cslib.Communication Finset

/-! ### Bi-partition communication complexity and Observation `obs:cc<D` -/

/-- Reassemble a full `n`-bit string from Alice's bits on `S` and Bob's bits outside `S`. -/
def mergeBipartition {n : ℕ} (S : Finset (Fin n))
    (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool) : BitString n :=
  fun i ↦ if h : i ∈ S then xA ⟨i, h⟩ else xB ⟨i, h⟩

/-- On coordinates in `S`, `mergeBipartition` returns Alice's bit. -/
theorem mergeBipartition_apply_of_mem {n : ℕ} {S : Finset (Fin n)}
    (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool) {i : Fin n}
    (hi : i ∈ S) : mergeBipartition S xA xB i = xA ⟨i, hi⟩ := by
  simp [mergeBipartition, hi]

/-- On coordinates outside `S`, `mergeBipartition` returns Bob's bit. -/
theorem mergeBipartition_apply_of_notMem {n : ℕ} {S : Finset (Fin n)}
    (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool) {i : Fin n}
    (hi : i ∉ S) : mergeBipartition S xA xB i = xB ⟨i, hi⟩ := by
  simp [mergeBipartition, hi]

/-- Simulate a decision tree by a two-party protocol under bi-partition `S`: each query is
answered by the party holding that coordinate in `1` bit. -/
private def decisionTreeToProtocol {n : ℕ} (S : Finset (Fin n)) :
    DecisionTree (Fin n) Bool →
      Protocol ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) Bool
  | .leaf b => .output b
  | .node i t₀ t₁ =>
      if hi : i ∈ S then
        .alice (fun xA ↦ xA ⟨i, hi⟩) (decisionTreeToProtocol S t₀) (decisionTreeToProtocol S t₁)
      else
        .bob (fun xB ↦ xB ⟨i, hi⟩) (decisionTreeToProtocol S t₀) (decisionTreeToProtocol S t₁)

private theorem run_decisionTreeToProtocol {n : ℕ} (S : Finset (Fin n))
    (t : DecisionTree (Fin n) Bool) (xA : {i : Fin n // i ∈ S} → Bool)
    (xB : {i : Fin n // i ∉ S} → Bool) :
    (decisionTreeToProtocol S t).run xA xB = t.eval (mergeBipartition S xA xB) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [decisionTreeToProtocol, eval_node, mergeBipartition]
    split_ifs with hi
    · simp only [Protocol.run_alice, ih₀, ih₁]
    · simp only [Protocol.run_bob, ih₀, ih₁]

private theorem depth_decisionTreeToProtocol {n : ℕ} (S : Finset (Fin n))
    (t : DecisionTree (Fin n) Bool) :
    (decisionTreeToProtocol S t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [decisionTreeToProtocol, depth_node]
    split_ifs <;> simp [ih₀, ih₁]

/-- Deterministic communication complexity `CC(f)` of `f : {0,1}^n → {0,1}` with respect to the
bi-partition `(S, Sᶜ)` of input coordinates. -/
noncomputable def commComplexity {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  (Protocol.ecomplexityFun fun xA xB ↦ f (mergeBipartition S xA xB)).toNat

/-- Every Boolean function has finite communication complexity bounded by `D(f)`. -/
theorem ecomplexityFun_bipartition_le_complexity {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) :
    Protocol.ecomplexityFun (fun xA xB ↦ f (mergeBipartition S xA xB)) ≤
      (DecisionTree.complexity f : ℕ∞) := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (Protocol.ecomplexityFun_le_depth (p := decisionTreeToProtocol S t) ?_).trans ?_
  · funext xA xB
    rw [run_decisionTreeToProtocol, ht]
  · exact_mod_cast (depth_decisionTreeToProtocol S t).trans_le hd.le

/-- Cast equality between `commComplexity f S` and `Protocol.ecomplexityFun`. -/
theorem coe_commComplexity {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    (commComplexity f S : ℕ∞) =
      Protocol.ecomplexityFun (fun xA xB ↦ f (mergeBipartition S xA xB)) := by
  have hne : Protocol.ecomplexityFun (fun xA xB ↦ f (mergeBipartition S xA xB)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ecomplexityFun_bipartition_le_complexity f S)
  exact ENat.natCast_toNat hne

/-- Upper-bound rule for `commComplexity f S`: exhibit a computing protocol of depth `≤ d`. -/
theorem commComplexity_le_of_protocol {n : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)}
    {p : Protocol ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) Bool}
    (hp : ∀ xA xB, p.run xA xB = f (mergeBipartition S xA xB)) :
    commComplexity f S ≤ p.depth := by
  have h := Protocol.ecomplexityFun_le_depth (p := p) (funext₂ hp)
  rw [← coe_commComplexity] at h
  exact_mod_cast h

/-- Existence of an optimal protocol attaining `commComplexity f S`. -/
theorem exists_protocol_depth_eq_commComplexity {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) :
    ∃ p : Protocol ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) Bool,
      (∀ xA xB, p.run xA xB = f (mergeBipartition S xA xB)) ∧ p.depth ≤ commComplexity f S := by
  have hle : Protocol.ecomplexityFun (fun xA xB ↦ f (mergeBipartition S xA xB)) ≤
      (commComplexity f S : ℕ∞) := (coe_commComplexity f S).ge
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 hle
  exact ⟨p, fun xA xB ↦ congrFun (congrFun hp xA) xB, hd⟩

/-- **`CC(f) ≤ D(f)`** for every Boolean function `f` and every bi-partition `S`. -/
theorem commComplexity_le_complexity {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    commComplexity f S ≤ DecisionTree.complexity f := by
  have h := ecomplexityFun_bipartition_le_complexity f S
  rw [← coe_commComplexity] at h
  exact_mod_cast h

/-- **Observation `obs:cc<D`**: quadratic upper bounds on `D(f)` in terms of `bs(f)` or `deg(f)`
immediately imply the same bounds on `CC(f)` for every bi-partition `S`. -/
theorem obs_cc_le_D {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) (C : ℝ) :
    ((DecisionTree.complexity f : ℝ) ≤ C * (blockSensitivity f : ℝ) ^ 2 →
      (commComplexity f S : ℝ) ≤ C * (blockSensitivity f : ℝ) ^ 2) ∧
    ((DecisionTree.complexity f : ℝ) ≤ C * (degree f : ℝ) ^ 2 →
      (commComplexity f S : ℝ) ≤ C * (degree f : ℝ) ^ 2) :=
  ⟨fun h ↦ le_trans (by exact_mod_cast commComplexity_le_complexity f S) h,
   fun h ↦ le_trans (by exact_mod_cast commComplexity_le_complexity f S) h⟩

/-! ### Decision tree rank (`def:rank`), subcube decision trees (`def:detsubcube`),
    and Proposition `proposition:lifting` -/

/-- The decision tree rank `rank(f)` of a Boolean function `f` (`def:rank`): the minimum
Ehrenfeucht–Haussler rank over all decision trees computing `f`. -/
noncomputable def decisionTreeRank {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {r : ℕ | ∃ t : DecisionTree (Fin n) Bool, t.Computes f ∧ t.rank ≤ r}

/-- Upper-bound rule for `rank(f)`. -/
theorem decisionTreeRank_le_rank {n : ℕ} {f : BooleanFunction n}
    {t : DecisionTree (Fin n) Bool} (ht : t.Computes f) :
    decisionTreeRank f ≤ t.rank :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `rank(f) ≤ D(f)`. -/
theorem decisionTreeRank_le_complexity {n : ℕ} (f : BooleanFunction n) :
    decisionTreeRank f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact (decisionTreeRank_le_rank ht).trans ((t.rank_le_depth).trans hd.le)

/-- A decision tree is irredundant relative to partial assignment `ρ` when no node queries a
variable already fixed by `ρ` or queried earlier on the path. -/
private def IsIrredundant {n : ℕ} (ρ : BitString.PartialAssignment (Fin n)) :
    DecisionTree (Fin n) Bool → Prop
  | .leaf _ => True
  | .node i t₀ t₁ =>
      ρ i = none ∧
      IsIrredundant (Function.update ρ i (some false)) t₀ ∧
      IsIrredundant (Function.update ρ i (some true)) t₁

/-- Prune redundant queries along a decision tree, preserving correctness and not increasing rank
while ensuring irredundancy and depth at most `#ρ.free`. -/
private def pruneTree {n : ℕ} (ρ : BitString.PartialAssignment (Fin n)) :
    DecisionTree (Fin n) Bool → DecisionTree (Fin n) Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
      match ρ i with
      | some false => pruneTree ρ t₀
      | some true => pruneTree ρ t₁
      | none => .node i (pruneTree (Function.update ρ i (some false)) t₀)
          (pruneTree (Function.update ρ i (some true)) t₁)

private theorem isIrredundant_pruneTree {n : ℕ} (ρ : BitString.PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) : IsIrredundant ρ (pruneTree ρ t) := by
  induction t generalizing ρ with
  | leaf b => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneTree]
    cases hρ : ρ i with
    | some b => cases b <;> [exact ih₀ ρ; exact ih₁ ρ]
    | none => exact ⟨hρ, ih₀ _, ih₁ _⟩

private theorem eval_pruneTree {n : ℕ} (ρ : BitString.PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) {x : BitString n} (hx : ρ.Agrees x) :
    (pruneTree ρ t).eval x = t.eval x := by
  induction t generalizing ρ with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneTree, eval_node]
    cases hρ : ρ i with
    | some b =>
      have hxi : x i = b := hx i b hρ
      cases b <;> simp [hxi, ih₀ ρ hx, ih₁ ρ hx]
    | none =>
      simp only [eval_node]
      cases hxi : x i with
      | false =>
        exact ih₀ _ fun j b hj ↦ by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            exact hxi.trans hj
          · exact hx j b (by simpa [hji] using hj)
      | true =>
        exact ih₁ _ fun j b hj ↦ by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            exact hxi.trans hj
          · exact hx j b (by simpa [hji] using hj)

private theorem rank_pruneTree_le {n : ℕ} (ρ : BitString.PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) :
    (pruneTree ρ t).rank ≤ t.rank := by
  induction t generalizing ρ with
  | leaf b => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneTree]
    cases ρ i with
    | some b =>
      cases b
      · exact (ih₀ ρ).trans (rank_left_le_rank_node i t₀ t₁)
      · exact (ih₁ ρ).trans (rank_right_le_rank_node i t₀ t₁)
    | none =>
      exact rank_node_le_rank_node (ih₀ _) (ih₁ _)

private theorem depth_pruneTree_le {n : ℕ} (ρ : BitString.PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) :
    (pruneTree ρ t).depth ≤ #ρ.free := by
  induction t generalizing ρ with
  | leaf b => exact Nat.zero_le _
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneTree]
    cases hρ : ρ i with
    | some b => cases b <;> [exact ih₀ ρ; exact ih₁ ρ]
    | none =>
      have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρ
      have hcard := card_erase_add_one hi
      have h0 := ih₀ (Function.update ρ i (some false))
      have h1 := ih₁ (Function.update ρ i (some true))
      rw [PartialAssignment.free_update] at h0 h1
      simp only [depth_node]
      omega

/-- A subcube decision tree (`def:detsubcube`): each internal node queries membership in a
subcube represented by a `PartialAssignment ι`. -/
inductive SubcubeDecisionTree (ι β : Type*) where
  /-- Output leaf `b`. -/
  | leaf (b : β)
  /-- Query whether `x` agrees with subcube `C`, branching to `ifNotMem` or `ifMem`. -/
  | node (C : BitString.PartialAssignment ι) (ifNotMem ifMem : SubcubeDecisionTree ι β)

namespace SubcubeDecisionTree

variable {ι β : Type*}

/-- Evaluation of a subcube decision tree on input `x`. -/
def eval [Fintype ι] : SubcubeDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node C t₀ t₁, x => if C.Agrees x then t₁.eval x else t₀.eval x

/-- Worst-case depth of a subcube decision tree. -/
def depth : SubcubeDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- A subcube decision tree computes `f` when it agrees with `f` on every input. -/
def Computes [Fintype ι] (t : SubcubeDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, t.eval x = f x

/-- Embed an ordinary decision tree as a subcube decision tree of the same depth. -/
def ofDecisionTree [DecidableEq ι] : DecisionTree ι β → SubcubeDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
      .node (Function.update PartialAssignment.empty i (some true))
        (ofDecisionTree t₀) (ofDecisionTree t₁)

theorem eval_ofDecisionTree [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hag : PartialAssignment.Agrees
        (Function.update PartialAssignment.empty i (some true)) x ↔ x i = true := by
      constructor
      · intro h; exact h i true (Function.update_self _ _ _)
      · intro hx j b hjb
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Option.some.injEq] at hjb
          exact hx.trans hjb
        · simp [hj] at hjb
    simp only [ofDecisionTree, eval, hag, DecisionTree.eval_node]
    cases hx : x i <;> simp [ih₀, ih₁]

theorem depth_ofDecisionTree [DecidableEq ι] (t : DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, depth, DecisionTree.depth_node, ih₀, ih₁]

end SubcubeDecisionTree

/-- Subcube decision tree complexity `D^{sc}(f)` (`def:detsubcube`). -/
noncomputable def subcubeDecisionTreeComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ t : SubcubeDecisionTree (Fin n) Bool, t.Computes f ∧ t.depth ≤ d}

/-- Upper-bound rule for `D^{sc}(f)`. -/
theorem subcubeDecisionTreeComplexity_le_depth {n : ℕ} {f : BooleanFunction n}
    {t : SubcubeDecisionTree (Fin n) Bool} (ht : t.Computes f) :
    subcubeDecisionTreeComplexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `D^{sc}(f) ≤ D(f)`. -/
theorem subcubeDecisionTreeComplexity_le_complexity {n : ℕ} (f : BooleanFunction n) :
    subcubeDecisionTreeComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (subcubeDecisionTreeComplexity_le_depth
    (t := SubcubeDecisionTree.ofDecisionTree t) fun x ↦ ?_).trans ?_
  · rw [SubcubeDecisionTree.eval_ofDecisionTree, ht]
  · rw [SubcubeDecisionTree.depth_ofDecisionTree, hd]

/-- Existence of an optimal subcube decision tree attaining `D^{sc}(f)`. -/
theorem exists_subcubeDecisionTree_depth_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ t : SubcubeDecisionTree (Fin n) Bool,
      t.Computes f ∧ t.depth = subcubeDecisionTreeComplexity f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  have hne : {d : ℕ | ∃ t : SubcubeDecisionTree (Fin n) Bool,
      t.Computes f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, SubcubeDecisionTree.ofDecisionTree t₀,
      fun x ↦ (SubcubeDecisionTree.eval_ofDecisionTree t₀ x).trans (ht₀ x),
      (SubcubeDecisionTree.depth_ofDecisionTree t₀).le⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (subcubeDecisionTreeComplexity_le_depth ht)⟩

/-- Simulate a subcube decision tree by a communication protocol using `2` bits per subcube
query. -/
private def subcubeTreeToProtocol {n : ℕ} (S : Finset (Fin n)) :
    SubcubeDecisionTree (Fin n) Bool →
      Protocol ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) Bool
  | .leaf b => .output b
  | .node C t₀ t₁ =>
      let p₀ := subcubeTreeToProtocol S t₀
      let p₁ := subcubeTreeToProtocol S t₁
      .alice (fun xA ↦ decide (∀ i : {i : Fin n // i ∈ S}, ∀ b, C i.1 = some b → xA i = b))
        p₀
        (.bob (fun xB ↦ decide (∀ i : {i : Fin n // i ∉ S}, ∀ b, C i.1 = some b → xB i = b))
          p₀ p₁)

private theorem run_subcubeTreeToProtocol {n : ℕ} (S : Finset (Fin n))
    (t : SubcubeDecisionTree (Fin n) Bool) (xA : {i : Fin n // i ∈ S} → Bool)
    (xB : {i : Fin n // i ∉ S} → Bool) :
    (subcubeTreeToProtocol S t).run xA xB = t.eval (mergeBipartition S xA xB) := by
  induction t with
  | leaf b => rfl
  | node C t₀ t₁ ih₀ ih₁ =>
    have hiff : C.Agrees (mergeBipartition S xA xB) ↔
        (∀ i : {i : Fin n // i ∈ S}, ∀ b, C i.1 = some b → xA i = b) ∧
        (∀ i : {i : Fin n // i ∉ S}, ∀ b, C i.1 = some b → xB i = b) := by
      constructor
      · intro h
        exact ⟨fun i b hb ↦ by simpa [mergeBipartition, i.2] using h i.1 b hb,
          fun i b hb ↦ by simpa [mergeBipartition, i.2] using h i.1 b hb⟩
      · rintro ⟨hA, hB⟩ i b hb
        by_cases hi : i ∈ S
        · simpa [mergeBipartition, hi] using hA ⟨i, hi⟩ b hb
        · simpa [mergeBipartition, hi] using hB ⟨i, hi⟩ b hb
    by_cases hA : ∀ i : {i : Fin n // i ∈ S}, ∀ b, C i.1 = some b → xA i = b
    · by_cases hB : ∀ i : {i : Fin n // i ∉ S}, ∀ b, C i.1 = some b → xB i = b
      · have hC : C.Agrees (mergeBipartition S xA xB) := hiff.2 ⟨hA, hB⟩
        simp only [subcubeTreeToProtocol, Protocol.run_alice, Protocol.run_bob,
          SubcubeDecisionTree.eval, decide_eq_true hA, decide_eq_true hB, Bool.cond_true,
          hC, ↓reduceIte, ih₁]
      · have hC : ¬ C.Agrees (mergeBipartition S xA xB) := fun h ↦ hB (hiff.1 h).2
        simp only [subcubeTreeToProtocol, Protocol.run_alice, Protocol.run_bob,
          SubcubeDecisionTree.eval, decide_eq_true hA, decide_eq_false hB, Bool.cond_true,
          Bool.cond_false, hC, ↓reduceIte, ih₀]
    · have hC : ¬ C.Agrees (mergeBipartition S xA xB) := fun h ↦ hA (hiff.1 h).1
      simp only [subcubeTreeToProtocol, Protocol.run_alice,
        SubcubeDecisionTree.eval, decide_eq_false hA, Bool.cond_false, hC, ↓reduceIte, ih₀]

private theorem depth_subcubeTreeToProtocol_le {n : ℕ} (S : Finset (Fin n))
    (t : SubcubeDecisionTree (Fin n) Bool) :
    (subcubeTreeToProtocol S t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf b => exact Nat.zero_le _
  | node C t₀ t₁ ih₀ ih₁ =>
    simp only [subcubeTreeToProtocol, Protocol.depth_alice, Protocol.depth_bob,
      SubcubeDecisionTree.depth]
    omega

/-- **Proposition `proposition:lifting` (1)**: for every Boolean function `f` and every
bi-partition `S`, `CC(f) ≤ 2 * D^{sc}(f) ≤ 2 * D(f)`. -/
theorem prop_lifting_cc_subcube_dt {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    commComplexity f S ≤ 2 * subcubeDecisionTreeComplexity f ∧
    2 * subcubeDecisionTreeComplexity f ≤ 2 * DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_subcubeDecisionTree_depth_eq f
  have h1 : commComplexity f S ≤ 2 * subcubeDecisionTreeComplexity f :=
    (commComplexity_le_of_protocol (p := subcubeTreeToProtocol S t) fun xA xB ↦
      (run_subcubeTreeToProtocol S t xA xB).trans (ht _)).trans
      ((depth_subcubeTreeToProtocol_le S t).trans (by omega))
  exact ⟨h1, Nat.mul_le_mul_left 2 (subcubeDecisionTreeComplexity_le_complexity f)⟩

/-- Convert a list of coordinate-bit constraints into a decision-tree spine branching to `t₀` on
any mismatch and to `t₁` if all constraints match. -/
private def chainDecisionTree {n : ℕ} :
    List (Fin n × Bool) → DecisionTree (Fin n) Bool → DecisionTree (Fin n) Bool →
      DecisionTree (Fin n) Bool
  | [], _, t₁ => t₁
  | (i, b) :: rest, t₀, t₁ =>
      if b then .node i t₀ (chainDecisionTree rest t₀ t₁)
      else .node i (chainDecisionTree rest t₀ t₁) t₀

private theorem eval_chainDecisionTree {n : ℕ} (l : List (Fin n × Bool))
    (t₀ t₁ : DecisionTree (Fin n) Bool) (x : BitString n) :
    (chainDecisionTree l t₀ t₁).eval x =
      if ∀ p ∈ l, x p.1 = p.2 then t₁.eval x else t₀.eval x := by
  induction l with
  | nil => simp [chainDecisionTree]
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [chainDecisionTree, List.mem_cons, forall_eq_or_imp]
    cases b <;> cases hxi : x i <;> simp [hxi, ih]

private theorem rank_chainDecisionTree_le {n : ℕ} (l : List (Fin n × Bool))
    (t₀ t₁ : DecisionTree (Fin n) Bool) {r : ℕ} (h0 : t₀.rank ≤ r) (h1 : t₁.rank ≤ r) :
    (chainDecisionTree l t₀ t₁).rank ≤ r + 1 := by
  induction l with
  | nil => exact h1.trans (Nat.le_succ r)
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [chainDecisionTree]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, rank_node] <;> split_ifs <;> omega

/-- Convert a subcube decision tree of depth `d` into an ordinary decision tree of rank `≤ d`. -/
private noncomputable def subcubeTreeToDecisionTree {n : ℕ} :
    SubcubeDecisionTree (Fin n) Bool → DecisionTree (Fin n) Bool
  | .leaf b => .leaf b
  | .node C t₀ t₁ =>
      let l : List (Fin n × Bool) :=
        C.support.toList.filterMap fun i ↦ (C i).map fun b ↦ (i, b)
      chainDecisionTree l (subcubeTreeToDecisionTree t₀) (subcubeTreeToDecisionTree t₁)

private theorem eval_subcubeTreeToDecisionTree {n : ℕ} (t : SubcubeDecisionTree (Fin n) Bool)
    (x : BitString n) : (subcubeTreeToDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node C t₀ t₁ ih₀ ih₁ =>
    simp only [subcubeTreeToDecisionTree, eval_chainDecisionTree, SubcubeDecisionTree.eval,
      ih₀, ih₁]
    have hiff : (∀ p ∈ C.support.toList.filterMap fun i ↦ (C i).map fun b ↦ (i, b),
        x p.1 = p.2) ↔ C.Agrees x := by
      constructor
      · intro h i b hi
        have hi_mem : (i, b) ∈ C.support.toList.filterMap fun j ↦ (C j).map fun c ↦ (j, c) := by
          refine List.mem_filterMap.2 ⟨i, mem_toList.2 (PartialAssignment.mem_support.2
            (by simp [hi])), by simp [hi]⟩
        exact h (i, b) hi_mem
      · intro h p hp
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hp
        cases hCi : C i with
        | none => simp [hCi] at hi
        | some b =>
          simp only [hCi, Option.map_some, Option.some.injEq] at hi
          subst hi
          exact h i b hCi
    simp only [hiff]

private theorem rank_subcubeTreeToDecisionTree_le {n : ℕ} (t : SubcubeDecisionTree (Fin n) Bool) :
    (subcubeTreeToDecisionTree t).rank ≤ t.depth := by
  induction t with
  | leaf b => exact le_rfl
  | node C t₀ t₁ ih₀ ih₁ =>
    simp only [subcubeTreeToDecisionTree, SubcubeDecisionTree.depth]
    exact rank_chainDecisionTree_le _ _ _
      (ih₀.trans (le_max_left _ _)) (ih₁.trans (le_max_right _ _))

/-- Binary search over a nested list of subcubes `C_0 ⊇ C_1 ⊇ … ⊇ C_{L-1}`: returns the exit
subcube tree paired with the first `C_j` that `x` fails, or `fallback` if `x` agrees with all
of them. -/
private def binarySearchSubcubes {n : ℕ}
    (xs : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool) : SubcubeDecisionTree (Fin n) Bool :=
  if h : xs.length = 0 then
    fallback
  else
    let mid := xs.length / 2
    have hmid : mid < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let p := xs[mid]
    have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
    have hlt2 : (xs.drop (mid + 1)).length < xs.length := by rw [List.length_drop]; omega
    .node p.1
      (binarySearchSubcubes (xs.take mid) p.2)
      (binarySearchSubcubes (xs.drop (mid + 1)) fallback)
termination_by xs.length

/-- Specification of the nested-subcube evaluation of `binarySearchSubcubes`. -/
private def evalNested {n : ℕ}
    (xs : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool) (x : BitString n) : Bool :=
  match xs with
  | [] => fallback.eval x
  | (C, t) :: rest => if C.Agrees x then evalNested rest fallback x else t.eval x

private theorem evalNested_cons {n : ℕ}
    (p : BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool)
    (rest : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool) (x : BitString n) :
    evalNested (p :: rest) fallback x =
      if p.1.Agrees x then evalNested rest fallback x else p.2.eval x := rfl

private theorem evalNested_append {n : ℕ}
    (l₁ l₂ : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool) (x : BitString n) :
    evalNested (l₁ ++ l₂) fallback x =
      if ∀ p ∈ l₁, p.1.Agrees x then evalNested l₂ fallback x
      else evalNested l₁ fallback x := by
  induction l₁ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.cons_append, evalNested_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hp : p.1.Agrees x
    · simp only [hp, ↓reduceIte, true_and, ih]
    · simp only [hp, ↓reduceIte, false_and]

private theorem evalNested_congr_fallback {n : ℕ}
    (l : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (f₁ f₂ : SubcubeDecisionTree (Fin n) Bool) (x : BitString n)
    (h : ¬ ∀ p ∈ l, p.1.Agrees x) :
    evalNested l f₁ x = evalNested l f₂ x := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    simp only [evalNested_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    by_cases hp : p.1.Agrees x
    · simp only [hp, true_and] at h
      simp [hp, ih h]
    · simp [hp]

private theorem eval_binarySearchSubcubes {n : ℕ}
    (xs : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool)
    (hnested : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j →
      (xs[j]).1.Extends (xs[i]).1)
    (x : BitString n) :
    (binarySearchSubcubes xs fallback).eval x = evalNested xs fallback x := by
  unfold binarySearchSubcubes
  split_ifs with h0
  · obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero h0
    rfl
  · set mid := xs.length / 2
    have hmid : mid < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
    have hlt2 : (xs.drop (mid + 1)).length < xs.length := by rw [List.length_drop]; omega
    have hsplit : xs = xs.take mid ++ xs[mid] :: xs.drop (mid + 1) := by
      have h1 := (List.take_append_drop mid xs).symm
      rw [List.drop_eq_getElem_cons hmid] at h1
      exact h1
    have hn1 : ∀ i j (hi : i < (xs.take mid).length) (hj : j < (xs.take mid).length), i ≤ j →
        ((xs.take mid)[j]).1.Extends ((xs.take mid)[i]).1 := by
      intro i j hi hj hij
      rw [List.getElem_take, List.getElem_take]
      exact hnested i j (by rw [List.length_take] at hi; omega)
        (by rw [List.length_take] at hj; omega) hij
    have hn2 : ∀ i j (hi : i < (xs.drop (mid + 1)).length)
        (hj : j < (xs.drop (mid + 1)).length), i ≤ j →
        ((xs.drop (mid + 1))[j]).1.Extends ((xs.drop (mid + 1))[i]).1 := by
      intro i j hi hj hij
      rw [List.getElem_drop, List.getElem_drop]
      exact hnested (mid + 1 + i) (mid + 1 + j) (by rw [List.length_drop] at hi; omega)
        (by rw [List.length_drop] at hj; omega) (by omega)
    have ih1 := eval_binarySearchSubcubes (xs.take mid) (xs[mid]).2 hn1 x
    have ih2 := eval_binarySearchSubcubes (xs.drop (mid + 1)) fallback hn2 x
    simp only [SubcubeDecisionTree.eval]
    rw [ih1, ih2]
    conv_rhs => rw [hsplit]
    rw [evalNested_append]
    change (if (xs[mid]).1.Agrees x then evalNested (xs.drop (mid + 1)) fallback x
      else evalNested (xs.take mid) (xs[mid]).2 x) = _
    by_cases hm : (xs[mid]).1.Agrees x
    · have hall : ∀ p ∈ xs.take mid, p.1.Agrees x := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
        rw [List.getElem_take]
        exact (hnested k mid (by rw [List.length_take] at hk; omega) hmid
          (by rw [List.length_take] at hk; omega)).agrees hm
      simp only [hm, ↓reduceIte, evalNested_cons]
      split_ifs
      rfl
    · simp only [hm, ↓reduceIte]
      by_cases hall : ∀ p ∈ xs.take mid, p.1.Agrees x
      · have hbase : evalNested (xs.take mid) (xs[mid]).2 x = (xs[mid]).2.eval x := by
          have := evalNested_append (xs.take mid) [] (xs[mid]).2 x
          rw [List.append_nil] at this
          rw [this]
          split_ifs
          rfl
        simp only [evalNested_cons, hm, ↓reduceIte, hbase]
        split_ifs
        rfl
      · split_ifs
        exact evalNested_congr_fallback (xs.take mid) (xs[mid]).2 fallback x hall
termination_by xs.length

private theorem clog_half_add_one_le {L : ℕ} (hL : 1 ≤ L) :
    Nat.clog 2 (L / 2 + 1) + 1 ≤ Nat.clog 2 (L + 1) := by
  set k := Nat.clog 2 (L + 1)
  have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hpow : L + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) (L + 1)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hhalf : L / 2 + 1 ≤ 2 ^ (k - 1) := by omega
  have hclog : Nat.clog 2 (L / 2 + 1) ≤ k - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 hhalf
  omega

private theorem depth_binarySearchSubcubes_le {n : ℕ}
    (xs : List (BitString.PartialAssignment (Fin n) × SubcubeDecisionTree (Fin n) Bool))
    (fallback : SubcubeDecisionTree (Fin n) Bool) {D : ℕ}
    (hfb : fallback.depth ≤ D) (hxs : ∀ p ∈ xs, p.2.depth ≤ D) :
    (binarySearchSubcubes xs fallback).depth ≤ Nat.clog 2 (xs.length + 1) + D := by
  unfold binarySearchSubcubes
  split_ifs with h0
  · simp [h0, hfb]
  · let mid := xs.length / 2
    have hmid : mid < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
    have hlt2 : (xs.drop (mid + 1)).length < xs.length := by rw [List.length_drop]; omega
    have ih1 := depth_binarySearchSubcubes_le (xs.take mid) (xs[mid]).2
      (hxs _ (List.getElem_mem hmid)) (fun p hp ↦ hxs p (List.mem_of_mem_take hp))
    have ih2 := depth_binarySearchSubcubes_le (xs.drop (mid + 1)) fallback
      hfb (fun p hp ↦ hxs p (List.mem_of_mem_drop hp))
    have hlen1 : (xs.take mid).length = mid := by rw [List.length_take]; omega
    have hlen2 : (xs.drop (mid + 1)).length ≤ mid := by rw [List.length_drop]; omega
    have hc1 : Nat.clog 2 (mid + 1) + 1 ≤ Nat.clog 2 (xs.length + 1) :=
      clog_half_add_one_le (Nat.pos_of_ne_zero h0)
    have hc2 : Nat.clog 2 ((xs.drop (mid + 1)).length + 1) ≤ Nat.clog 2 (mid + 1) :=
      Nat.clog_mono_right 2 (by omega)
    rw [hlen1] at ih1
    change max (binarySearchSubcubes (xs.take mid) (xs[mid]).2).depth
      (binarySearchSubcubes (xs.drop (mid + 1)) fallback).depth + 1 ≤
        Nat.clog 2 (xs.length + 1) + D
    omega
termination_by xs.length

/-- Extract the maximal-rank spine from an irredundant decision tree `t` starting at partial
assignment `ρ`, yielding a nested list of `(stay-subcube, exit-subtree, exit-ρ)` triples and a
final exit subtree at the deepest rank-`r` node. -/
private def extractSpine {n : ℕ} :
    (t : DecisionTree (Fin n) Bool) → (ρ : BitString.PartialAssignment (Fin n)) →
      List (BitString.PartialAssignment (Fin n) ×
        (BitString.PartialAssignment (Fin n) × DecisionTree (Fin n) Bool)) ×
      (BitString.PartialAssignment (Fin n) × DecisionTree (Fin n) Bool)
  | .leaf b, ρ => ([], (ρ, .leaf b))
  | .node i t₀ t₁, ρ =>
      if t₀.rank = t₁.rank then
        ([(Function.update ρ i (some true), (Function.update ρ i (some false), t₀))],
         (Function.update ρ i (some true), t₁))
      else if t₀.rank < t₁.rank then
        let (rest, fb) := extractSpine t₁ (Function.update ρ i (some true))
        ((Function.update ρ i (some true), (Function.update ρ i (some false), t₀)) :: rest, fb)
      else
        let (rest, fb) := extractSpine t₀ (Function.update ρ i (some false))
        ((Function.update ρ i (some false), (Function.update ρ i (some true), t₁)) :: rest, fb)

private theorem agrees_update_iff_of_agrees {n : ℕ} {ρ : BitString.PartialAssignment (Fin n)}
    {x : BitString n} (hx : ρ.Agrees x) (i : Fin n) (b : Bool) :
    PartialAssignment.Agrees (Function.update ρ i (some b)) x ↔ x i = b := by
  constructor
  · intro h; exact h i b (Function.update_self _ _ _)
  · intro hxi j c hj
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq] at hj
      exact hxi.trans hj
    · exact hx j c (by simpa [hji] using hj)

private theorem exists_subcubeDecisionTree_of_irredundant {n : ℕ} :
    ∀ (r : ℕ) (t : DecisionTree (Fin n) Bool) (ρ : BitString.PartialAssignment (Fin n)),
      IsIrredundant ρ t → t.rank ≤ r → t.depth ≤ n →
      ∃ T : SubcubeDecisionTree (Fin n) Bool,
        (∀ x, ρ.Agrees x → T.eval x = t.eval x) ∧ T.depth ≤ r * (Nat.log 2 n + 1) := by
  intro r
  induction r with
  | zero =>
    intro t ρ _ hrank _
    cases t with
    | leaf b => exact ⟨.leaf b, fun _ _ ↦ rfl, by simp [SubcubeDecisionTree.depth]⟩
    | node i t₀ t₁ =>
      simp only [rank_node] at hrank
      split_ifs at hrank <;> omega
  | succ r ih =>
    intro t ρ hirr hrank hdepth
    by_cases hr0 : t.rank = 0
    · exact (ih t ρ hirr (by omega) hdepth).imp fun T ⟨hT, hd⟩ ↦
        ⟨hT, hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ r))⟩
    · -- Prove the spine specification by structural induction on `t`.
      have hspine : ∀ (s : DecisionTree (Fin n) Bool) (σ : BitString.PartialAssignment (Fin n)),
          IsIrredundant σ s → s.rank ≠ 0 → s.rank ≤ r + 1 → s.depth ≤ n →
          (extractSpine s σ).1.length ≤ s.depth ∧
          (∀ p ∈ (extractSpine s σ).1, p.1.Extends σ) ∧
          (∀ a b (ha : a < (extractSpine s σ).1.length) (hb : b < (extractSpine s σ).1.length),
            a ≤ b → ((extractSpine s σ).1[b]).1.Extends ((extractSpine s σ).1[a]).1) ∧
          (∀ p ∈ (extractSpine s σ).1,
            IsIrredundant p.2.1 p.2.2 ∧ p.2.2.rank ≤ r ∧ p.2.2.depth ≤ n) ∧
          (IsIrredundant (extractSpine s σ).2.1 (extractSpine s σ).2.2 ∧
            (extractSpine s σ).2.2.rank ≤ r ∧ (extractSpine s σ).2.2.depth ≤ n) ∧
          (∀ (f : BitString.PartialAssignment (Fin n) × DecisionTree (Fin n) Bool →
              SubcubeDecisionTree (Fin n) Bool),
            (∀ q, IsIrredundant q.1 q.2 → q.2.rank ≤ r → q.2.depth ≤ n →
              ∀ x, q.1.Agrees x → (f q).eval x = q.2.eval x) →
            ∀ x, σ.Agrees x →
              evalNested ((extractSpine s σ).1.map fun p ↦ (p.1, f p.2))
                (f (extractSpine s σ).2) x = s.eval x) := by
        intro s
        induction s with
        | leaf b => intro _ _ hr; simp at hr
        | node i s₀ s₁ ih₀ ih₁ =>
          intro σ ⟨hσi, hirr₀, hirr₁⟩ hrne hsr hsd
          have hi_free : i ∈ σ.free := PartialAssignment.mem_free.2 hσi
          have hext_t : PartialAssignment.Extends (Function.update σ i (some true)) σ :=
            (PartialAssignment.Extends.refl σ).update_some hi_free true
          have hext_f : PartialAssignment.Extends (Function.update σ i (some false)) σ :=
            (PartialAssignment.Extends.refl σ).update_some hi_free false
          have hsd₀ : s₀.depth ≤ n := by simp only [depth_node] at hsd; omega
          have hsd₁ : s₁.depth ≤ n := by simp only [depth_node] at hsd; omega
          by_cases heq : s₀.rank = s₁.rank
          · have hrk : (DecisionTree.node i s₀ s₁).rank = s₀.rank + 1 := by simp [rank_node, heq]
            have hr₀ : s₀.rank ≤ r := by omega
            have hr₁ : s₁.rank ≤ r := by omega
            simp only [extractSpine, heq, ↓reduceIte]
            refine ⟨by simp [depth_node], ?_, ?_, ?_, ?_, ?_⟩
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hext_t
            · intro a b ha hb _; simp only [List.length_singleton] at ha hb
              have : a = b := by omega
              subst this; exact PartialAssignment.Extends.refl _
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp
              exact ⟨hirr₀, hr₀, hsd₀⟩
            · exact ⟨hirr₁, hr₁, hsd₁⟩
            · intro f hf x hx
              simp only [List.map_cons, List.map_nil, evalNested_cons, evalNested, eval_node]
              have hagt := agrees_update_iff_of_agrees hx i true
              have hagf := agrees_update_iff_of_agrees hx i false
              cases hxi : x i with
              | false =>
                have hnt : ¬ PartialAssignment.Agrees (Function.update σ i (some true)) x := by
                  rw [hagt, hxi]; decide
                simp only [hnt, ↓reduceIte, Bool.cond_false]
                exact hf (Function.update σ i (some false), s₀) hirr₀ hr₀ hsd₀ x (hagf.2 hxi)
              | true =>
                have ht : PartialAssignment.Agrees (Function.update σ i (some true)) x :=
                  hagt.2 hxi
                simp only [ht, ↓reduceIte, Bool.cond_true]
                exact hf (Function.update σ i (some true), s₁) hirr₁ hr₁ hsd₁ x ht
          · by_cases hlt : s₀.rank < s₁.rank
            · have hrk : (DecisionTree.node i s₀ s₁).rank = s₁.rank := by
                simp only [rank_node, heq, ↓reduceIte, max_eq_right hlt.le]
              have hr₀ : s₀.rank ≤ r := by omega
              have hrec := ih₁ (Function.update σ i (some true)) hirr₁ (by omega) (by omega) hsd₁
              obtain ⟨hlen, hext, hnest, hmem, hfb, heval⟩ := hrec
              simp only [extractSpine, heq, ↓reduceIte, hlt]
              refine ⟨by simp only [List.length_cons, depth_node]; omega, ?_, ?_, ?_, hfb, ?_⟩
              · intro p hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact hext_t
                · exact (hext p hp').trans hext_t
              · intro a b ha hb hab
                cases a with
                | zero =>
                  cases b with
                  | zero => exact PartialAssignment.Extends.refl _
                  | succ b' =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                    exact hext _ (List.getElem_mem (by simp at hb; omega))
                | succ a' =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    simp only [List.getElem_cons_succ]
                    exact hnest a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
              · intro p hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact ⟨hirr₀, hr₀, hsd₀⟩
                · exact hmem p hp'
              · intro f hf x hx
                simp only [List.map_cons, evalNested_cons, eval_node]
                have hagt := agrees_update_iff_of_agrees hx i true
                have hagf := agrees_update_iff_of_agrees hx i false
                cases hxi : x i with
                | false =>
                  have hnt : ¬ PartialAssignment.Agrees (Function.update σ i (some true)) x := by
                    rw [hagt, hxi]; decide
                  simp only [hnt, ↓reduceIte, Bool.cond_false]
                  exact hf (Function.update σ i (some false), s₀) hirr₀ hr₀ hsd₀ x (hagf.2 hxi)
                | true =>
                  have ht : PartialAssignment.Agrees (Function.update σ i (some true)) x :=
                    hagt.2 hxi
                  simp only [ht, ↓reduceIte, Bool.cond_true]
                  exact heval f hf x ht
            · have hgt : s₁.rank < s₀.rank := by omega
              have hrk : (DecisionTree.node i s₀ s₁).rank = s₀.rank := by
                simp only [rank_node, heq, ↓reduceIte, max_eq_left hgt.le]
              have hr₁ : s₁.rank ≤ r := by omega
              have hrec := ih₀ (Function.update σ i (some false)) hirr₀ (by omega) (by omega) hsd₀
              obtain ⟨hlen, hext, hnest, hmem, hfb, heval⟩ := hrec
              simp only [extractSpine, heq, ↓reduceIte, hlt]
              refine ⟨by simp only [List.length_cons, depth_node]; omega, ?_, ?_, ?_, hfb, ?_⟩
              · intro p hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact hext_f
                · exact (hext p hp').trans hext_f
              · intro a b ha hb hab
                cases a with
                | zero =>
                  cases b with
                  | zero => exact PartialAssignment.Extends.refl _
                  | succ b' =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                    exact hext _ (List.getElem_mem (by simp at hb; omega))
                | succ a' =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    simp only [List.getElem_cons_succ]
                    exact hnest a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
              · intro p hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact ⟨hirr₁, hr₁, hsd₁⟩
                · exact hmem p hp'
              · intro f hf x hx
                simp only [List.map_cons, evalNested_cons, eval_node]
                have hagt := agrees_update_iff_of_agrees hx i true
                have hagf := agrees_update_iff_of_agrees hx i false
                cases hxi : x i with
                | false =>
                  have hf_ag : PartialAssignment.Agrees (Function.update σ i (some false)) x :=
                    hagf.2 hxi
                  simp only [hf_ag, ↓reduceIte, Bool.cond_false]
                  exact heval f hf x hf_ag
                | true =>
                  have hnf : ¬ PartialAssignment.Agrees (Function.update σ i (some false)) x := by
                    rw [hagf, hxi]; decide
                  simp only [hnf, ↓reduceIte, Bool.cond_true]
                  exact hf (Function.update σ i (some true), s₁) hirr₁ hr₁ hsd₁ x (hagt.2 hxi)
      -- Apply the induction hypothesis to every exit subtree and combine via binary search.
      obtain ⟨hlen, _, hnest, hmem, hfb, heval⟩ := hspine t ρ hirr hr0 hrank hdepth
      set xs := (extractSpine t ρ).1
      set fb := (extractSpine t ρ).2
      classical
      let conv : BitString.PartialAssignment (Fin n) × DecisionTree (Fin n) Bool →
          SubcubeDecisionTree (Fin n) Bool := fun q ↦
        if h : IsIrredundant q.1 q.2 ∧ q.2.rank ≤ r ∧ q.2.depth ≤ n then
          (ih q.2 q.1 h.1 h.2.1 h.2.2).choose
        else .leaf false
      have hconv_eval : ∀ q, IsIrredundant q.1 q.2 → q.2.rank ≤ r → q.2.depth ≤ n →
          ∀ x, q.1.Agrees x → (conv q).eval x = q.2.eval x := fun q h1 h2 h3 ↦ by
        simp only [conv, h1, h2, h3, and_self, ↓reduceDIte]
        exact (ih q.2 q.1 h1 h2 h3).choose_spec.1
      have hconv_depth : ∀ q, IsIrredundant q.1 q.2 → q.2.rank ≤ r → q.2.depth ≤ n →
          (conv q).depth ≤ r * (Nat.log 2 n + 1) := fun q h1 h2 h3 ↦ by
        simp only [conv, h1, h2, h3, and_self, ↓reduceDIte]
        exact (ih q.2 q.1 h1 h2 h3).choose_spec.2
      let xs' := xs.map fun p ↦ (p.1, conv p.2)
      refine ⟨binarySearchSubcubes xs' (conv fb), fun x hx ↦ ?_, ?_⟩
      · rw [eval_binarySearchSubcubes xs' (conv fb) (fun a b ha hb hab ↦ ?_) x]
        · exact heval conv hconv_eval x hx
        · simp only [xs', List.length_map] at ha hb
          simpa only [xs', List.getElem_map] using hnest a b ha hb hab
      · have hclog : Nat.clog 2 (xs'.length + 1) ≤ Nat.log 2 n + 1 := by
          have hlen' : xs'.length ≤ n := by simp only [xs', List.length_map]; omega
          rcases Nat.eq_zero_or_pos n with rfl | hnpos
          · have : xs'.length = 0 := by omega
            simp [this]
          · refine (Nat.clog_le_iff_le_pow (by decide)).2 ?_
            have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
            omega
        have hd := depth_binarySearchSubcubes_le xs' (conv fb)
          (hconv_depth fb hfb.1 hfb.2.1 hfb.2.2) (fun p hp ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            obtain ⟨h1, h2, h3⟩ := hmem q hq
            exact hconv_depth q.2 h1 h2 h3)
        rw [Nat.succ_mul, add_comm]
        omega

/-- **Proposition `proposition:lifting` (2)**: for every Boolean function `f : {0,1}^n → {0,1}`,
`rank(f) ≤ D^{sc}(f) ≤ rank(f) * (⌊log₂ n⌋ + 1)` (hence also `≤ rank(f) * (log₂ n + 1)`). -/
theorem prop_lifting_rank_subcube {n : ℕ} (f : BooleanFunction n) :
    decisionTreeRank f ≤ subcubeDecisionTreeComplexity f ∧
    subcubeDecisionTreeComplexity f ≤ decisionTreeRank f * (Nat.log 2 n + 1) := by
  constructor
  · obtain ⟨T, hT, hTd⟩ := exists_subcubeDecisionTree_depth_eq f
    refine (decisionTreeRank_le_rank (t := subcubeTreeToDecisionTree T) fun x ↦ ?_).trans ?_
    · rw [eval_subcubeTreeToDecisionTree, hT]
    · exact (rank_subcubeTreeToDecisionTree_le T).trans hTd.le
  · obtain ⟨t₀, ht₀, _⟩ := exists_computes f
    have hne : {r : ℕ | ∃ t : DecisionTree (Fin n) Bool, t.Computes f ∧ t.rank ≤ r}.Nonempty :=
      ⟨t₀.rank, t₀, ht₀, le_rfl⟩
    obtain ⟨t, ht, htr⟩ := Nat.sInf_mem hne
    let t' := pruneTree PartialAssignment.empty t
    have hirr : IsIrredundant PartialAssignment.empty t' := isIrredundant_pruneTree _ t
    have hrank' : t'.rank ≤ decisionTreeRank f := (rank_pruneTree_le _ t).trans htr
    have hdepth' : t'.depth ≤ n := by
      simpa [PartialAssignment.free_empty] using depth_pruneTree_le PartialAssignment.empty t
    obtain ⟨T, hT, hTd⟩ := exists_subcubeDecisionTree_of_irredundant (decisionTreeRank f)
      t' PartialAssignment.empty hirr hrank' hdepth'
    refine (subcubeDecisionTreeComplexity_le_depth (t := T) fun x ↦ ?_).trans hTd
    rw [hT x (PartialAssignment.agrees_empty x),
      eval_pruneTree PartialAssignment.empty t (PartialAssignment.agrees_empty x), ht x]

/-! ### Parity decision trees (`def:detparity`) -/

/-- A parity decision tree (`def:detparity`): each internal node queries the parity
`⊕_{i ∈ Q} x_i` of a subset `Q` of coordinates. -/
inductive ParityDecisionTree (ι β : Type*) where
  /-- Output leaf `b`. -/
  | leaf (b : β)
  /-- Query the parity of `Q`, branching to `ifFalse` (parity `0`) or `ifTrue` (parity `1`). -/
  | node (Q : Finset ι) (ifFalse ifTrue : ParityDecisionTree ι β)

namespace ParityDecisionTree

variable {ι β : Type*}

/-- Evaluation of a parity decision tree on input `x`. -/
def eval : ParityDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node Q t₀ t₁, x => cond (parityOn Q x) (t₁.eval x) (t₀.eval x)

/-- Worst-case depth of a parity decision tree. -/
def depth : ParityDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- A parity decision tree computes `f` when it agrees with `f` on every input. -/
def Computes (t : ParityDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, t.eval x = f x

/-- Embed an ordinary decision tree as a parity decision tree of the same depth. -/
def ofDecisionTree : DecisionTree ι β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp [ofDecisionTree, eval, DecisionTree.eval_node, ih₀, ih₁]

theorem depth_ofDecisionTree (t : DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, depth, DecisionTree.depth_node, ih₀, ih₁]

end ParityDecisionTree

/-- Parity decision tree complexity `PDT(f)` (`def:detparity`). -/
noncomputable def parityDecisionTreeComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ t : ParityDecisionTree (Fin n) Bool, t.Computes f ∧ t.depth ≤ d}

/-- Upper-bound rule for `PDT(f)`. -/
theorem parityDecisionTreeComplexity_le_depth {n : ℕ} {f : BooleanFunction n}
    {t : ParityDecisionTree (Fin n) Bool} (ht : t.Computes f) :
    parityDecisionTreeComplexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `PDT(f) ≤ D(f)`. -/
theorem parityDecisionTreeComplexity_le_complexity {n : ℕ} (f : BooleanFunction n) :
    parityDecisionTreeComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (parityDecisionTreeComplexity_le_depth
    (t := ParityDecisionTree.ofDecisionTree t) fun x ↦ ?_).trans ?_
  · rw [ParityDecisionTree.eval_ofDecisionTree, ht]
  · rw [ParityDecisionTree.depth_ofDecisionTree, hd]

/-- Simulate a parity decision tree by a communication protocol using `2` bits per parity
query. -/
private def parityTreeToProtocol {n : ℕ} (S : Finset (Fin n)) :
    ParityDecisionTree (Fin n) Bool →
      Protocol ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) Bool
  | .leaf b => .output b
  | .node Q t₀ t₁ =>
      let p₀ := parityTreeToProtocol S t₀
      let p₁ := parityTreeToProtocol S t₁
      let QA : Finset {i : Fin n // i ∈ S} := univ.filter fun i ↦ i.1 ∈ Q
      let QB : Finset {i : Fin n // i ∉ S} := univ.filter fun i ↦ i.1 ∈ Q
      .alice (fun xA ↦ parityOn QA xA)
        (.bob (fun xB ↦ parityOn QB xB) p₀ p₁)
        (.bob (fun xB ↦ parityOn QB xB) p₁ p₀)

private theorem parityOn_mergeBipartition {n : ℕ} (S Q : Finset (Fin n))
    (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool) :
    parityOn Q (mergeBipartition S xA xB) =
      (parityOn (univ.filter fun i : {i : Fin n // i ∈ S} ↦ i.1 ∈ Q) xA ^^
       parityOn (univ.filter fun i : {i : Fin n // i ∉ S} ↦ i.1 ∈ Q) xB) := by
  have hsplit : Q = (Q.filter (· ∈ S)) ∪ (Q.filter (· ∉ S)) := (filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint (Q.filter (· ∈ S)) (Q.filter (· ∉ S)) :=
    disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
  conv_lhs => rw [hsplit, parityOn_union hdisj]
  congr 1
  · rw [parityOn_eq_sum, parityOn_eq_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).2, j.2⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, (mem_filter.1 hi).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).1⟩, rfl⟩
    · intro j _; simp [mergeBipartition, j.2]
  · rw [parityOn_eq_sum, parityOn_eq_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).2, j.2⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, (mem_filter.1 hi).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).1⟩, rfl⟩
    · intro j _; simp [mergeBipartition, j.2]

private theorem run_parityTreeToProtocol {n : ℕ} (S : Finset (Fin n))
    (t : ParityDecisionTree (Fin n) Bool) (xA : {i : Fin n // i ∈ S} → Bool)
    (xB : {i : Fin n // i ∉ S} → Bool) :
    (parityTreeToProtocol S t).run xA xB = t.eval (mergeBipartition S xA xB) := by
  induction t with
  | leaf b => rfl
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [parityTreeToProtocol, Protocol.run_alice, Protocol.run_bob,
      ParityDecisionTree.eval, parityOn_mergeBipartition]
    cases parityOn (univ.filter fun i : {i : Fin n // i ∈ S} ↦ i.1 ∈ Q) xA <;>
      cases parityOn (univ.filter fun i : {i : Fin n // i ∉ S} ↦ i.1 ∈ Q) xB <;>
      simp [ih₀, ih₁]

private theorem depth_parityTreeToProtocol_le {n : ℕ} (S : Finset (Fin n))
    (t : ParityDecisionTree (Fin n) Bool) :
    (parityTreeToProtocol S t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf b => exact Nat.zero_le _
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [parityTreeToProtocol, Protocol.depth_alice, Protocol.depth_bob,
      ParityDecisionTree.depth]
    omega

/-- **`CC(f) ≤ 2 * PDT(f)`** for every Boolean function `f` and every bi-partition `S`. -/
theorem commComplexity_le_two_mul_pdt {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    commComplexity f S ≤ 2 * parityDecisionTreeComplexity f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  have hne : {d : ℕ | ∃ t : ParityDecisionTree (Fin n) Bool,
      t.Computes f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, ParityDecisionTree.ofDecisionTree t₀,
      fun x ↦ (ParityDecisionTree.eval_ofDecisionTree t₀ x).trans (ht₀ x),
      (ParityDecisionTree.depth_ofDecisionTree t₀).le⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact (commComplexity_le_of_protocol (p := parityTreeToProtocol S t) fun xA xB ↦
    (run_parityTreeToProtocol S t xA xB).trans (ht _)).trans
    ((depth_parityTreeToProtocol_le S t).trans (Nat.mul_le_mul_left 2 hd))

end Papers.arxiv_2209_08042
