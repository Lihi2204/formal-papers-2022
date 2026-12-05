module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Order.WithBot
public import Papers.lipics_mfcs_2022_59.ResolutionPrelims
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered Binary Decision Diagrams and OBDD Proof Systems

Ordered binary decision diagrams (`rank`-OBDDs), computable product and clause constructions,
restriction, `OBDD(∧, ∃)` and `OBDD(∧, weakening)` refutations, soundness, and **Proposition 2**
(polynomial simulation of resolution by `OBDD(∧, ∃)`).
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms

variable {V : Type*}

/-- The step of node `v` in a topological sequence `P` of branching-program nodes. -/
@[expose] def nodesStep : {n : ℕ} → BranchingProgram.Nodes V Bool n → (v : Fin n) →
    BranchingProgram.Step V Bool (Fin v.val)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases step (fun u => nodesStep P u) v

@[simp] theorem nodesStep_castSucc {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) (u : Fin n) :
    nodesStep (.node P step) u.castSucc = nodesStep P u := by
  simp [nodesStep]

@[simp] theorem nodesStep_last {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) :
    nodesStep (.node P step) (Fin.last n) = step := by
  simp [nodesStep]

theorem eval_eq_of_nodesStep_sink {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (x : V → Bool) (v : Fin n) {b : Bool} (hs : nodesStep P v = .sink b) :
    P.eval x v = b := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStep_last] at hs
      rw [hs]
      exact BranchingProgram.Nodes.eval_node_last_sink P b x
    | cast u =>
      rw [nodesStep_castSucc] at hs
      rw [BranchingProgram.Nodes.eval_node_castSucc]
      exact ih u hs

theorem eval_eq_of_nodesStep_branch {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (x : V → Bool) (v : Fin n) {i : V} {next : Bool → Fin v.val}
    (hs : nodesStep P v = .branch i next) :
    P.eval x v = P.eval x ((next (x i)).castLE (Nat.le_of_lt v.isLt)) := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStep_last] at hs
      rw [hs, BranchingProgram.Nodes.eval_node_last_branch]
      have hcast : (next (x i)).castLE (Nat.le_of_lt (Fin.last _).isLt) = (next (x i)).castSucc :=
        Fin.ext rfl
      rw [hcast, BranchingProgram.Nodes.eval_node_castSucc]
    | cast u =>
      rw [nodesStep_castSucc] at hs
      rw [BranchingProgram.Nodes.eval_node_castSucc, ih u hs]
      have hcast : ((next (x i)).castLE (Nat.le_of_lt u.castSucc.isLt)) =
          ((next (x i)).castLE (Nat.le_of_lt u.isLt)).castSucc := Fin.ext rfl
      rw [hcast, BranchingProgram.Nodes.eval_node_castSucc]

/-- Extract the rank of a single step (`⊤` for sinks, `rank i` for a branch on `i`). -/
@[expose] def stepRank {Node : Type*} (rank : V → ℕ) :
    BranchingProgram.Step V Bool Node → WithTop ℕ
  | .sink _ => ⊤
  | .branch i _ => (rank i : WithTop ℕ)

@[simp] theorem stepRank_sink {Node : Type*} (rank : V → ℕ) (b : Bool) :
    stepRank rank (.sink b : BranchingProgram.Step V Bool Node) = ⊤ := rfl

@[simp] theorem stepRank_branch {Node : Type*} (rank : V → ℕ) (i : V) (next : Bool → Node) :
    stepRank rank (.branch i next) = (rank i : WithTop ℕ) := rfl

/-- The rank of a node in `P` under variable ordering `rank : V → ℕ`; sinks have rank `⊤`. -/
@[expose] def nodeRank (rank : V → ℕ) {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (v : Fin n) : WithTop ℕ :=
  stepRank rank (nodesStep P v)

theorem nodeRank_eq (rank : V → ℕ) {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (v : Fin n) : nodeRank rank P v = stepRank rank (nodesStep P v) := rfl

@[simp] theorem nodeRank_castSucc (rank : V → ℕ) {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) (u : Fin n) :
    nodeRank rank (.node P step) u.castSucc = nodeRank rank P u := by
  simp [nodeRank]

@[simp] theorem nodeRank_last (rank : V → ℕ) {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) :
    nodeRank rank (.node P step) (Fin.last n) = stepRank rank step := by
  simp [nodeRank]

/-- A node sequence `P` is ordered with respect to `rank : V → ℕ` if every edge from a query
node goes strictly forward in `rank` (with sinks at `⊤`). -/
@[expose] def NodesOrdered (rank : V → ℕ) : {n : ℕ} → BranchingProgram.Nodes V Bool n → Prop
  | _, .empty => True
  | _, .node P step =>
    NodesOrdered rank P ∧
      match step with
      | .sink _ => True
      | .branch i next => ∀ b : Bool, (rank i : WithTop ℕ) < nodeRank rank P (next b)

/-- A deterministic branching program is a `rank`-OBDD if its node sequence respects `rank`. -/
@[expose] def IsOBDD (rank : V → ℕ) (D : BranchingProgram V Bool) : Prop :=
  NodesOrdered rank D.nodes

theorem isOBDD_iff (rank : V → ℕ) (D : BranchingProgram V Bool) :
    IsOBDD rank D ↔ NodesOrdered rank D.nodes := Iff.rfl

theorem nodesOrdered_step {rank : V → ℕ} {n : ℕ} {P : BranchingProgram.Nodes V Bool n}
    (h : NodesOrdered rank P) (v : Fin n) {i : V} {next : Bool → Fin v.val}
    (hs : nodesStep P v = .branch i next) (b : Bool) :
    (rank i : WithTop ℕ) < nodeRank rank P ((next b).castLE (Nat.le_of_lt v.isLt)) := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStep_last] at hs
      have hlast := h.2
      rw [hs] at hlast
      have hcast : (next b).castLE (Nat.le_of_lt (Fin.last _).isLt) = (next b).castSucc :=
        Fin.ext rfl
      rw [hcast, nodeRank_castSucc]
      exact hlast b
    | cast u =>
      rw [nodesStep_castSucc] at hs
      have hcast : ((next b).castLE (Nat.le_of_lt u.castSucc.isLt)) =
          ((next b).castLE (Nat.le_of_lt u.isLt)).castSucc := Fin.ext rfl
      rw [hcast, nodeRank_castSucc]
      exact ih h.1 u hs

theorem isOBDD_const (rank : V → ℕ) (b : Bool) :
    IsOBDD rank (BranchingProgram.const V Bool b) :=
  ⟨trivial, trivial⟩

theorem nodesStep_ofFn {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step V Bool (Fin k))
    (v : Fin n) :
    nodesStep (BranchingProgram.Nodes.ofFn f) v = f v.val v.isLt := by
  induction n with
  | zero => exact v.elim0
  | succ n ih =>
    induction v using Fin.lastCases with
    | last => simp [BranchingProgram.Nodes.ofFn]
    | cast u =>
      simp only [BranchingProgram.Nodes.ofFn, nodesStep_castSucc]
      exact ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) u

theorem nodesOrdered_ofFn {rank : V → ℕ} {n : ℕ}
    (f : (k : ℕ) → k < n → BranchingProgram.Step V Bool (Fin k))
    (hf : ∀ (k : ℕ) (hk : k < n) (i : V) (next : Bool → Fin k),
      f k hk = .branch i next →
      ∀ b : Bool, (rank i : WithTop ℕ) <
        stepRank rank (f (next b).val ((next b).isLt.trans hk))) :
    NodesOrdered rank (BranchingProgram.Nodes.ofFn f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) (fun k hk i next hs b =>
      hf k (Nat.lt_succ_of_lt hk) i next hs b), ?_⟩
    cases hs : f n (Nat.lt_succ_self n) with
    | sink _ => trivial
    | branch i next =>
      intro b
      unfold nodeRank
      rw [nodesStep_ofFn]
      exact hf n (Nat.lt_succ_self n) i next hs b

/-- Step function for the product `rank`-OBDD on indices `k = i * D₂.size + j`. -/
private def binaryOpStep (rank : V → ℕ) (op : Bool → Bool → Bool)
    (D₁ D₂ : BranchingProgram V Bool) (k : ℕ) (hk : k < D₁.size * D₂.size) :
    BranchingProgram.Step V Bool (Fin k) :=
  have h2pos : 0 < D₂.size := Nat.pos_of_ne_zero (by intro h; rw [h, Nat.mul_zero] at hk; omega)
  let p₁ : Fin D₁.size := ⟨k / D₂.size, (Nat.div_lt_iff_lt_mul h2pos).2 hk⟩
  let p₂ : Fin D₂.size := ⟨k % D₂.size, Nat.mod_lt k h2pos⟩
  have hdiv : p₁.val * D₂.size + p₂.val = k := Nat.div_add_mod' k D₂.size
  match nodesStep D₁.nodes p₁, nodesStep D₂.nodes p₂ with
  | .sink b₁, .sink b₂ => .sink (op b₁ b₂)
  | .branch i next₁, .sink _ =>
    .branch i fun b => ⟨(next₁ b).val * D₂.size + p₂.val, by
      have hmul : (next₁ b).val * D₂.size < p₁.val * D₂.size :=
        Nat.mul_lt_mul_of_pos_right (next₁ b).isLt h2pos
      omega⟩
  | .sink _, .branch j next₂ =>
    .branch j fun b => ⟨p₁.val * D₂.size + (next₂ b).val, by
      have hlt : (next₂ b).val < p₂.val := (next₂ b).isLt
      omega⟩
  | .branch i next₁, .branch j next₂ =>
    if rank i < rank j then
      .branch i fun b => ⟨(next₁ b).val * D₂.size + p₂.val, by
        have hmul : (next₁ b).val * D₂.size < p₁.val * D₂.size :=
          Nat.mul_lt_mul_of_pos_right (next₁ b).isLt h2pos
        omega⟩
    else if rank j < rank i then
      .branch j fun b => ⟨p₁.val * D₂.size + (next₂ b).val, by
        have hlt : (next₂ b).val < p₂.val := (next₂ b).isLt
        omega⟩
    else
      .branch i fun b => ⟨(next₁ b).val * D₂.size + (next₂ b).val, by
        have hmul : (next₁ b).val * D₂.size < p₁.val * D₂.size :=
          Nat.mul_lt_mul_of_pos_right (next₁ b).isLt h2pos
        have hlt2 : (next₂ b).val < p₂.val := (next₂ b).isLt
        omega⟩

/-- Computable product construction for binary Boolean operations on two `rank`-OBDDs. -/
def binaryOpOBDD (rank : V → ℕ) (op : Bool → Bool → Bool)
    (D₁ D₂ : BranchingProgram V Bool) : BranchingProgram V Bool where
  size := D₁.size * D₂.size
  nodes := BranchingProgram.Nodes.ofFn (binaryOpStep rank op D₁ D₂)
  start := ⟨D₁.start.val * D₂.size + D₂.start.val, by
    have h1 : D₁.start.val + 1 ≤ D₁.size := D₁.start.isLt
    have h2 : D₂.start.val < D₂.size := D₂.start.isLt
    calc D₁.start.val * D₂.size + D₂.start.val
        < D₁.start.val * D₂.size + D₂.size := Nat.add_lt_add_left h2 _
      _ = (D₁.start.val + 1) * D₂.size := by rw [Nat.succ_mul]
      _ ≤ D₁.size * D₂.size := Nat.mul_le_mul_right _ h1⟩

@[simp] theorem size_binaryOpOBDD (rank : V → ℕ) (op : Bool → Bool → Bool)
    (D₁ D₂ : BranchingProgram V Bool) :
    (binaryOpOBDD rank op D₁ D₂).size = D₁.size * D₂.size := by
  unfold binaryOpOBDD; rfl

private theorem div_mod_mul_add {m a b : ℕ} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  constructor
  · rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem eval_binaryOpOBDD {rank : V → ℕ} (hrank : Function.Injective rank)
    (op : Bool → Bool → Bool) (D₁ D₂ : BranchingProgram V Bool) (x : V → Bool) :
    (binaryOpOBDD rank op D₁ D₂).eval x = op (D₁.eval x) (D₂.eval x) := by
  have h2pos : 0 < D₂.size := Nat.lt_of_le_of_lt (Nat.zero_le _) D₂.start.isLt
  suffices ∀ (k : ℕ) (hk : k < D₁.size * D₂.size),
      (BranchingProgram.Nodes.ofFn (binaryOpStep rank op D₁ D₂)).eval x ⟨k, hk⟩ =
        op (D₁.nodes.eval x ⟨k / D₂.size, (Nat.div_lt_iff_lt_mul h2pos).2 hk⟩)
          (D₂.nodes.eval x ⟨k % D₂.size, Nat.mod_lt k h2pos⟩) by
    have hstart := this (D₁.start.val * D₂.size + D₂.start.val)
      (binaryOpOBDD rank op D₁ D₂).start.isLt
    obtain ⟨hdiv, hmod⟩ := div_mod_mul_add h2pos D₂.start.isLt
    have hf1 : ∀ h, (⟨(D₁.start.val * D₂.size + D₂.start.val) / D₂.size, h⟩ : Fin D₁.size) =
        D₁.start := fun _ => Fin.ext hdiv
    have hf2 : ∀ h, (⟨(D₁.start.val * D₂.size + D₂.start.val) % D₂.size, h⟩ : Fin D₂.size) =
        D₂.start := fun _ => Fin.ext hmod
    rw [hf1, hf2] at hstart
    exact hstart
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    let p₁ : Fin D₁.size := ⟨k / D₂.size, (Nat.div_lt_iff_lt_mul h2pos).2 hk⟩
    let p₂ : Fin D₂.size := ⟨k % D₂.size, Nat.mod_lt k h2pos⟩
    cases h1 : nodesStep D₁.nodes p₁ with
    | sink b₁ =>
      cases h2 : nodesStep D₂.nodes p₂ with
      | sink b₂ =>
        have hstep : binaryOpStep rank op D₁ D₂ k hk = .sink (op b₁ b₂) := by
          unfold binaryOpStep; simp [p₁, p₂, h1, h2]
        rw [BranchingProgram.Nodes.eval_ofFn_sink x _ k hk hstep,
          eval_eq_of_nodesStep_sink D₁.nodes x p₁ h1,
          eval_eq_of_nodesStep_sink D₂.nodes x p₂ h2]
      | branch j next₂ =>
        have hstep : binaryOpStep rank op D₁ D₂ k hk =
            .branch j (fun b => ⟨k / D₂.size * D₂.size + (next₂ b).val, by
              have h2lt : (next₂ b).val < k % D₂.size := (next₂ b).isLt
              have := Nat.div_add_mod' k D₂.size; omega⟩) := by
          unfold binaryOpStep; simp [p₁, p₂, h1, h2]
        rw [BranchingProgram.Nodes.eval_ofFn_branch x _ k hk hstep]
        simp only [Fin.castLE_mk]
        have hlt : k / D₂.size * D₂.size + (next₂ (x j)).val < k := by
          have h2lt : (next₂ (x j)).val < k % D₂.size := (next₂ (x j)).isLt
          have := Nat.div_add_mod' k D₂.size; omega
        have hnext_lt : (next₂ (x j)).val < D₂.size := (next₂ (x j)).isLt.trans p₂.isLt
        rw [ih _ hlt (hlt.trans hk), eval_eq_of_nodesStep_branch D₂.nodes x p₂ h2]
        obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos hnext_lt
        have hf1 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ (x j)).val) / D₂.size, h⟩ : Fin D₁.size) =
            p₁ := fun _ => Fin.ext hd
        have hf2 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ (x j)).val) % D₂.size, h⟩ : Fin D₂.size) =
            (next₂ (x j)).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
        rw [hf1, hf2]
    | branch i next₁ =>
      cases h2 : nodesStep D₂.nodes p₂ with
      | sink b₂ =>
        have hstep : binaryOpStep rank op D₁ D₂ k hk =
            .branch i (fun b => ⟨(next₁ b).val * D₂.size + k % D₂.size, by
              have h1lt : (next₁ b).val < k / D₂.size := (next₁ b).isLt
              have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
              have := Nat.div_add_mod' k D₂.size; omega⟩) := by
          unfold binaryOpStep; simp [p₁, p₂, h1, h2]
        rw [BranchingProgram.Nodes.eval_ofFn_branch x _ k hk hstep]
        simp only [Fin.castLE_mk]
        have hlt : (next₁ (x i)).val * D₂.size + k % D₂.size < k := by
          have h1lt : (next₁ (x i)).val < k / D₂.size := (next₁ (x i)).isLt
          have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
          have := Nat.div_add_mod' k D₂.size; omega
        rw [ih _ hlt (hlt.trans hk), eval_eq_of_nodesStep_branch D₁.nodes x p₁ h1]
        obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos p₂.isLt
        have hf1 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + k % D₂.size) / D₂.size, h⟩ : Fin D₁.size) =
            (next₁ (x i)).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
        have hf2 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + k % D₂.size) % D₂.size, h⟩ : Fin D₂.size) =
            p₂ := fun _ => Fin.ext hm
        rw [hf1, hf2]
      | branch j next₂ =>
        by_cases hlt1 : rank i < rank j
        · have hstep : binaryOpStep rank op D₁ D₂ k hk =
              .branch i (fun b => ⟨(next₁ b).val * D₂.size + k % D₂.size, by
                have h1lt : (next₁ b).val < k / D₂.size := (next₁ b).isLt
                have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
                have := Nat.div_add_mod' k D₂.size; omega⟩) := by
            unfold binaryOpStep; simp [p₁, p₂, h1, h2, hlt1]
          rw [BranchingProgram.Nodes.eval_ofFn_branch x _ k hk hstep]
          simp only [Fin.castLE_mk]
          have hlt : (next₁ (x i)).val * D₂.size + k % D₂.size < k := by
            have h1lt : (next₁ (x i)).val < k / D₂.size := (next₁ (x i)).isLt
            have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
            have := Nat.div_add_mod' k D₂.size; omega
          rw [ih _ hlt (hlt.trans hk), eval_eq_of_nodesStep_branch D₁.nodes x p₁ h1]
          obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos p₂.isLt
          have hf1 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + k % D₂.size) / D₂.size, h⟩ :
              Fin D₁.size) = (next₁ (x i)).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
          have hf2 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + k % D₂.size) % D₂.size, h⟩ :
              Fin D₂.size) = p₂ := fun _ => Fin.ext hm
          rw [hf1, hf2]
        · by_cases hlt2 : rank j < rank i
          · have hstep : binaryOpStep rank op D₁ D₂ k hk =
                .branch j (fun b => ⟨k / D₂.size * D₂.size + (next₂ b).val, by
                  have h2lt : (next₂ b).val < k % D₂.size := (next₂ b).isLt
                  have := Nat.div_add_mod' k D₂.size; omega⟩) := by
              unfold binaryOpStep; simp [p₁, p₂, h1, h2, hlt1, hlt2]
            rw [BranchingProgram.Nodes.eval_ofFn_branch x _ k hk hstep]
            simp only [Fin.castLE_mk]
            have hlt : k / D₂.size * D₂.size + (next₂ (x j)).val < k := by
              have h2lt : (next₂ (x j)).val < k % D₂.size := (next₂ (x j)).isLt
              have := Nat.div_add_mod' k D₂.size; omega
            have hnext_lt : (next₂ (x j)).val < D₂.size := (next₂ (x j)).isLt.trans p₂.isLt
            rw [ih _ hlt (hlt.trans hk), eval_eq_of_nodesStep_branch D₂.nodes x p₂ h2]
            obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos hnext_lt
            have hf1 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ (x j)).val) / D₂.size, h⟩ :
                Fin D₁.size) = p₁ := fun _ => Fin.ext hd
            have hf2 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ (x j)).val) % D₂.size, h⟩ :
                Fin D₂.size) = (next₂ (x j)).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
            rw [hf1, hf2]
          · have hij : i = j := hrank (by omega)
            subst hij
            have hstep : binaryOpStep rank op D₁ D₂ k hk =
                .branch i (fun b => ⟨(next₁ b).val * D₂.size + (next₂ b).val, by
                  have h1lt : (next₁ b).val < k / D₂.size := (next₁ b).isLt
                  have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
                  have h2lt : (next₂ b).val < k % D₂.size := (next₂ b).isLt
                  have := Nat.div_add_mod' k D₂.size; omega⟩) := by
              unfold binaryOpStep; simp [p₁, p₂, h1, h2]
            rw [BranchingProgram.Nodes.eval_ofFn_branch x _ k hk hstep]
            simp only [Fin.castLE_mk]
            have hlt : (next₁ (x i)).val * D₂.size + (next₂ (x i)).val < k := by
              have h1lt : (next₁ (x i)).val < k / D₂.size := (next₁ (x i)).isLt
              have hmul := Nat.mul_lt_mul_of_pos_right h1lt h2pos
              have h2lt : (next₂ (x i)).val < k % D₂.size := (next₂ (x i)).isLt
              have := Nat.div_add_mod' k D₂.size; omega
            have hnext_lt : (next₂ (x i)).val < D₂.size := (next₂ (x i)).isLt.trans p₂.isLt
            rw [ih _ hlt (hlt.trans hk), eval_eq_of_nodesStep_branch D₁.nodes x p₁ h1,
              eval_eq_of_nodesStep_branch D₂.nodes x p₂ h2]
            obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos hnext_lt
            have hf1 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + (next₂ (x i)).val) / D₂.size, h⟩ :
                Fin D₁.size) = (next₁ (x i)).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
            have hf2 : ∀ h, (⟨((next₁ (x i)).val * D₂.size + (next₂ (x i)).val) % D₂.size, h⟩ :
                Fin D₂.size) = (next₂ (x i)).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
            rw [hf1, hf2]

theorem isOBDD_binaryOpOBDD {rank : V → ℕ} (op : Bool → Bool → Bool)
    {D₁ D₂ : BranchingProgram V Bool} (h₁ : IsOBDD rank D₁) (h₂ : IsOBDD rank D₂) :
    IsOBDD rank (binaryOpOBDD rank op D₁ D₂) := by
  have h2pos : 0 < D₂.size := Nat.lt_of_le_of_lt (Nat.zero_le _) D₂.start.isLt
  apply nodesOrdered_ofFn
  have hstepRank : ∀ (k : ℕ) (hk : k < D₁.size * D₂.size),
      stepRank rank (binaryOpStep rank op D₁ D₂ k hk) =
      min (nodeRank rank D₁.nodes ⟨k / D₂.size, (Nat.div_lt_iff_lt_mul h2pos).2 hk⟩)
          (nodeRank rank D₂.nodes ⟨k % D₂.size, Nat.mod_lt k h2pos⟩) := by
    intro k hk
    unfold binaryOpStep nodeRank
    cases hq1 : nodesStep D₁.nodes ⟨k / D₂.size, _⟩ <;>
      cases hq2 : nodesStep D₂.nodes ⟨k % D₂.size, _⟩
    · simp [hq1, hq2, stepRank]
    · simp [hq1, hq2, stepRank]
    · simp [hq1, hq2, stepRank]
    · rename_i i₁ _ j₂ _
      by_cases hlt1 : rank i₁ < rank j₂
      · simp [hq1, hq2, stepRank, hlt1, min_eq_left (WithTop.coe_le_coe.2 (le_of_lt hlt1))]
      · by_cases hlt2 : rank j₂ < rank i₁
        · simp [hq1, hq2, stepRank, hlt1, hlt2, min_eq_right (WithTop.coe_le_coe.2 (le_of_lt hlt2))]
        · have heq : rank i₁ = rank j₂ := by omega
          simp [hq1, hq2, stepRank, heq]
  intro k hk i next hs b
  rw [hstepRank (next b).val ((next b).isLt.trans hk)]
  let p₁ : Fin D₁.size := ⟨k / D₂.size, (Nat.div_lt_iff_lt_mul h2pos).2 hk⟩
  let p₂ : Fin D₂.size := ⟨k % D₂.size, Nat.mod_lt k h2pos⟩
  unfold binaryOpStep at hs
  cases hq1 : nodesStep D₁.nodes p₁ with
  | sink b₁ =>
    cases hq2 : nodesStep D₂.nodes p₂ with
    | sink b₂ => simp [p₁, p₂, hq1, hq2] at hs
    | branch j next₂ =>
      simp only [p₁, p₂, hq1, hq2, BranchingProgram.Step.branch.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos ((next₂ b).isLt.trans p₂.isLt)
      have hf1 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ b).val) / D₂.size, h⟩ : Fin D₁.size) =
          p₁ := fun _ => Fin.ext hd
      have hf2 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ b).val) % D₂.size, h⟩ : Fin D₂.size) =
          (next₂ b).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
      rw [hf1, hf2]
      refine lt_min ?_ (nodesOrdered_step h₂ p₂ hq2 b)
      simp [nodeRank, stepRank, hq1]
  | branch i₁ next₁ =>
    cases hq2 : nodesStep D₂.nodes p₂ with
    | sink b₂ =>
      simp only [p₁, p₂, hq1, hq2, BranchingProgram.Step.branch.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos p₂.isLt
      have hf1 : ∀ h, (⟨((next₁ b).val * D₂.size + k % D₂.size) / D₂.size, h⟩ : Fin D₁.size) =
          (next₁ b).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
      have hf2 : ∀ h, (⟨((next₁ b).val * D₂.size + k % D₂.size) % D₂.size, h⟩ : Fin D₂.size) =
          p₂ := fun _ => Fin.ext hm
      rw [hf1, hf2]
      refine lt_min (nodesOrdered_step h₁ p₁ hq1 b) ?_
      simp [nodeRank, stepRank, hq2]
    | branch j₂ next₂ =>
      by_cases hlt1 : rank i₁ < rank j₂
      · simp only [p₁, p₂, hq1, hq2, hlt1, ↓reduceIte, BranchingProgram.Step.branch.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos p₂.isLt
        have hf1 : ∀ h, (⟨((next₁ b).val * D₂.size + k % D₂.size) / D₂.size, h⟩ : Fin D₁.size) =
            (next₁ b).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
        have hf2 : ∀ h, (⟨((next₁ b).val * D₂.size + k % D₂.size) % D₂.size, h⟩ : Fin D₂.size) =
            p₂ := fun _ => Fin.ext hm
        rw [hf1, hf2]
        refine lt_min (nodesOrdered_step h₁ p₁ hq1 b) ?_
        simp only [nodeRank, stepRank, hq2]
        exact WithTop.coe_lt_coe.2 hlt1
      · by_cases hlt2 : rank j₂ < rank i₁
        · simp only [p₁, p₂, hq1, hq2, hlt1, hlt2, ↓reduceIte,
            BranchingProgram.Step.branch.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos ((next₂ b).isLt.trans p₂.isLt)
          have hf1 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ b).val) / D₂.size, h⟩ : Fin D₁.size) =
              p₁ := fun _ => Fin.ext hd
          have hf2 : ∀ h, (⟨(k / D₂.size * D₂.size + (next₂ b).val) % D₂.size, h⟩ : Fin D₂.size) =
              (next₂ b).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
          rw [hf1, hf2]
          refine lt_min ?_ (nodesOrdered_step h₂ p₂ hq2 b)
          simp only [nodeRank, stepRank, hq1]
          exact WithTop.coe_lt_coe.2 hlt2
        · simp only [p₁, p₂, hq1, hq2, hlt1, hlt2, ↓reduceIte,
            BranchingProgram.Step.branch.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have heq : rank i₁ = rank j₂ := by omega
          obtain ⟨hd, hm⟩ := div_mod_mul_add h2pos ((next₂ b).isLt.trans p₂.isLt)
          have hf1 : ∀ h, (⟨((next₁ b).val * D₂.size + (next₂ b).val) / D₂.size, h⟩ : Fin D₁.size) =
              (next₁ b).castLE (Nat.le_of_lt p₁.isLt) := fun _ => Fin.ext hd
          have hf2 : ∀ h, (⟨((next₁ b).val * D₂.size + (next₂ b).val) % D₂.size, h⟩ : Fin D₂.size) =
              (next₂ b).castLE (Nat.le_of_lt p₂.isLt) := fun _ => Fin.ext hm
          rw [hf1, hf2]
          refine lt_min (nodesOrdered_step h₁ p₁ hq1 b) ?_
          rw [heq]
          exact nodesOrdered_step h₂ p₂ hq2 b

/-- Build a chain `rank`-OBDD for a list of literals sorted in strictly increasing `rank` order. -/
private def sortedLitsOBDDNodes :
    (lits : List (Literal V)) → BranchingProgram.Nodes V Bool (lits.length + 2)
  | [] => .node (.node .empty (.sink false)) (.sink true)
  | (v, b) :: rest =>
    let P := sortedLitsOBDDNodes rest
    let n := rest.length + 2
    let falseTarget : Fin n :=
      if rest = [] then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩
    let trueTarget : Fin n := ⟨1, by omega⟩
    .node P (.branch v fun val => if val == b then trueTarget else falseTarget)

private theorem eval_sortedLitsOBDDNodes_zero (x : V → Bool) (lits : List (Literal V)) :
    (sortedLitsOBDDNodes lits).eval x ⟨0, Nat.zero_lt_succ _⟩ = false := by
  induction lits with
  | nil =>
    change ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).eval x
      (Fin.castSucc ⟨0, by omega⟩) = false
    rw [BranchingProgram.Nodes.eval_node_castSucc]
    exact BranchingProgram.Nodes.eval_node_last_sink _ false x
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    change (sortedLitsOBDDNodes ((v, b) :: rest)).eval x (Fin.castSucc ⟨0, Nat.zero_lt_succ _⟩) =
      false
    rw [sortedLitsOBDDNodes, BranchingProgram.Nodes.eval_node_castSucc]
    exact ih

private theorem eval_sortedLitsOBDDNodes_one (x : V → Bool) (lits : List (Literal V)) :
    (sortedLitsOBDDNodes lits).eval x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ = true := by
  induction lits with
  | nil => exact BranchingProgram.Nodes.eval_node_last_sink _ true x
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    change (sortedLitsOBDDNodes ((v, b) :: rest)).eval x
      (Fin.castSucc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) = true
    rw [sortedLitsOBDDNodes, BranchingProgram.Nodes.eval_node_castSucc]
    exact ih

private theorem eval_sortedLitsOBDDNodes_top (x : V → Bool) :
    ∀ (lits : List (Literal V)),
      (sortedLitsOBDDNodes lits).eval x
        (if lits = [] then ⟨0, Nat.zero_lt_succ _⟩ else ⟨lits.length + 1, Nat.lt_succ_self _⟩) =
        Clause.eval x lits
  | [] => by
    change (sortedLitsOBDDNodes []).eval x ⟨0, Nat.zero_lt_succ _⟩ = false
    exact eval_sortedLitsOBDDNodes_zero x []
  | (v, b) :: rest => by
    change (sortedLitsOBDDNodes ((v, b) :: rest)).eval x (Fin.last (rest.length + 2)) =
      (x v == b || Clause.eval x rest)
    dsimp only [sortedLitsOBDDNodes]
    erw [BranchingProgram.Nodes.eval_node_last_branch]
    by_cases hvb : (x v == b) = true
    · simp only [hvb, ↓reduceIte, Bool.true_or]
      exact eval_sortedLitsOBDDNodes_one x rest
    · simp only [hvb, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have ih := eval_sortedLitsOBDDNodes_top x rest
      cases rest with
      | nil => simpa using ih
      | cons l' rest' => simpa using ih

private theorem nodeRank_sortedLitsOBDDNodes_zero (rank : V → ℕ) (lits : List (Literal V)) :
    nodeRank rank (sortedLitsOBDDNodes lits) ⟨0, Nat.zero_lt_succ _⟩ = ⊤ := by
  induction lits with
  | nil =>
    change nodeRank rank ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true))
      (Fin.castSucc ⟨0, by omega⟩) = ⊤
    rw [nodeRank_castSucc]
    have h0 : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
    rw [h0, nodeRank_last]; rfl
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    change nodeRank rank (sortedLitsOBDDNodes ((v, b) :: rest))
      (Fin.castSucc ⟨0, Nat.zero_lt_succ _⟩) = ⊤
    rw [sortedLitsOBDDNodes, nodeRank_castSucc]
    exact ih

private theorem nodeRank_sortedLitsOBDDNodes_one (rank : V → ℕ) (lits : List (Literal V)) :
    nodeRank rank (sortedLitsOBDDNodes lits) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ = ⊤ := by
  induction lits with
  | nil =>
    change nodeRank rank ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true))
      (Fin.last 1) = ⊤
    rw [nodeRank_last]; rfl
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    change nodeRank rank (sortedLitsOBDDNodes ((v, b) :: rest))
      (Fin.castSucc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) = ⊤
    rw [sortedLitsOBDDNodes, nodeRank_castSucc]
    exact ih

private theorem nodesOrdered_sortedLitsOBDDNodes (rank : V → ℕ) :
    ∀ (lits : List (Literal V)),
      lits.Pairwise (fun a b => rank a.1 < rank b.1) →
      NodesOrdered rank (sortedLitsOBDDNodes lits)
  | [], _ => ⟨⟨trivial, trivial⟩, trivial⟩
  | (v, b) :: rest, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hpw
    refine ⟨nodesOrdered_sortedLitsOBDDNodes rank rest htail, ?_⟩
    intro val
    by_cases hvb : (val == b) = true
    · simp only [hvb, ↓reduceIte]
      rw [nodeRank_sortedLitsOBDDNodes_one]
      exact WithTop.coe_lt_top _
    · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil =>
        simp only [↓reduceIte]
        rw [nodeRank_sortedLitsOBDDNodes_zero]
        exact WithTop.coe_lt_top _
      | cons l' rest' =>
        rcases l' with ⟨v', b'⟩
        simp only [List.cons_ne_nil, ↓reduceIte]
        have hlt : rank v < rank v' := hhead (v', b') List.mem_cons_self
        have hlast : (⟨((v', b') :: rest').length + 2 - 1, by omega⟩ :
            Fin (((v', b') :: rest').length + 2)) = Fin.last (rest'.length + 2) :=
          Fin.ext (by simp)
        rw [hlast]
        dsimp only [sortedLitsOBDDNodes]
        erw [nodeRank_last]
        exact WithTop.coe_lt_coe.2 hlt

/-- Computable canonical linear-size `rank`-OBDD computing a clause `c`. -/
def clauseOBDD [DecidableEq V] (rank : V → ℕ) (c : Clause V) :
    BranchingProgram V Bool :=
  if c.any (fun l => decide ((l.1, !l.2) ∈ c)) then
    BranchingProgram.const V Bool true
  else
    let sortedVars := (c.map Prod.fst).dedup.mergeSort (fun u v => decide (rank u ≤ rank v))
    let lits : List (Literal V) := sortedVars.map fun v => (v, decide ((v, true) ∈ c))
    { nodes := sortedLitsOBDDNodes lits
      start :=
        if lits = [] then ⟨0, Nat.zero_lt_succ _⟩ else ⟨lits.length + 1, Nat.lt_succ_self _⟩ }

private theorem clause_any_taut_iff [DecidableEq V] (c : Clause V) :
    c.any (fun l => decide ((l.1, !l.2) ∈ c)) = true ↔ ClauseIsTaut c := by
  simp only [List.any_eq_true, decide_eq_true_eq, clauseIsTaut_iff]
  constructor
  · rintro ⟨⟨v, b⟩, h1, h2⟩
    cases b with
    | true => exact ⟨v, h1, h2⟩
    | false => exact ⟨v, h2, h1⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨(v, true), h1, h2⟩

theorem isOBDD_clauseOBDD [DecidableEq V] {rank : V → ℕ} (hrank : Function.Injective rank)
    (c : Clause V) : IsOBDD rank (clauseOBDD rank c) := by
  unfold clauseOBDD
  split_ifs with ht
  · exact isOBDD_const rank true
  · apply nodesOrdered_sortedLitsOBDDNodes
    set sortedVars := (c.map Prod.fst).dedup.mergeSort (fun u v => decide (rank u ≤ rank v))
    have hnd : sortedVars.Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
    have hpw : sortedVars.Pairwise (fun u v => decide (rank u ≤ rank v) = true) :=
      List.pairwise_mergeSort
        (trans := fun a b c hab hbc => by
          simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (total := fun a b => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    rw [List.pairwise_map]
    exact (hpw.and hnd).imp fun {u v} ⟨hle, hne⟩ =>
      lt_of_le_of_ne (of_decide_eq_true hle) fun heq => hne (hrank heq)

theorem eval_clauseOBDD [DecidableEq V] {rank : V → ℕ} (c : Clause V) (x : V → Bool) :
    (clauseOBDD rank c).eval x = c.eval x := by
  unfold clauseOBDD
  split_ifs with ht
  · rw [BranchingProgram.eval_const]
    obtain ⟨v, h1, h2⟩ := (clause_any_taut_iff c).1 ht
    symm
    rw [Clause.eval_eq_true_iff]
    cases hx : x v
    · exact ⟨(v, false), h2, hx⟩
    · exact ⟨(v, true), h1, hx⟩
  · have hnt : ¬ ClauseIsTaut c := fun h => ht ((clause_any_taut_iff c).2 h)
    change (sortedLitsOBDDNodes _).eval x _ = c.eval x
    rw [eval_sortedLitsOBDDNodes_top]
    apply Bool.eq_iff_iff.2
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hev⟩
      rw [List.mem_map] at hl
      obtain ⟨v, hv, rfl⟩ := hl
      have hv' : v ∈ c.map Prod.fst := List.mem_dedup.1 ((List.mem_mergeSort).1 hv)
      rw [List.mem_map] at hv'
      obtain ⟨⟨v', b⟩, hmem, rfl⟩ := hv'
      by_cases htrue : (v', true) ∈ c
      · simp only [htrue, decide_true] at hev
        exact ⟨(v', true), htrue, hev⟩
      · simp only [htrue, decide_false] at hev
        cases b with
        | true => exact (htrue hmem).elim
        | false => exact ⟨(v', false), hmem, hev⟩
    · rintro ⟨⟨v, b⟩, hmem, hev⟩
      have hv : v ∈ (c.map Prod.fst).dedup.mergeSort (fun u w => decide (rank u ≤ rank w)) :=
        List.mem_mergeSort.2 (List.mem_dedup.2 (List.mem_map.2 ⟨(v, b), hmem, rfl⟩))
      refine ⟨(v, decide ((v, true) ∈ c)), List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
      cases b with
      | true => simp [hmem, hev]
      | false =>
        have hntrue : (v, true) ∉ c := fun h1 => hnt ⟨v, h1, hmem⟩
        simp [hntrue, hev]

theorem size_clauseOBDD_le [DecidableEq V] (rank : V → ℕ) (c : Clause V) :
    (clauseOBDD rank c).size ≤ (c.map Prod.fst).toFinset.card + 2 := by
  unfold clauseOBDD
  split_ifs with ht
  · simp [BranchingProgram.size_const]
  · change (List.map _ _).length + 2 ≤ _
    rw [List.length_map, List.length_mergeSort, ← List.toFinset_card_of_nodup (List.nodup_dedup _),
      List.toFinset_dedup]

/-- Helper for `restrictOBDD`: resolves a node index past fixed variables. -/
@[expose] def restrictOBDDResolve (ρ : V → Option Bool) :
    {n : ℕ} → BranchingProgram.Nodes V Bool n → Fin n → Fin n
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => Fin.last _
        | .branch i next =>
          match ρ i with
          | none => Fin.last _
          | some b => (restrictOBDDResolve ρ P (next b)).castSucc)
      (fun u => (restrictOBDDResolve ρ P u).castSucc) v

/-- Helper for `restrictOBDD`: rewrites branching nodes to skip fixed variables. -/
@[expose] def restrictOBDDBuild (ρ : V → Option Bool) :
    {n : ℕ} → BranchingProgram.Nodes V Bool n → BranchingProgram.Nodes V Bool n
  | _, .empty => .empty
  | _, .node P step =>
    .node (restrictOBDDBuild ρ P)
      (match step with
        | .sink b => .sink b
        | .branch i next =>
          match ρ i with
          | none => .branch i (fun b => restrictOBDDResolve ρ P (next b))
          | some _ => .sink false)

@[simp] theorem restrictOBDDBuild_empty (ρ : V → Option Bool) :
    restrictOBDDBuild ρ .empty = .empty := rfl

@[simp] theorem restrictOBDDBuild_node_sink (ρ : V → Option Bool) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (b : Bool) :
    restrictOBDDBuild ρ (.node P (.sink b)) = .node (restrictOBDDBuild ρ P) (.sink b) := rfl

theorem restrictOBDDBuild_node_branch (ρ : V → Option Bool) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (i : V) (next : Bool → Fin n) :
    restrictOBDDBuild ρ (.node P (.branch i next)) =
      .node (restrictOBDDBuild ρ P)
        (match ρ i with
          | none => .branch i (fun b => restrictOBDDResolve ρ P (next b))
          | some _ => .sink false) := rfl

/-- Restrict a `rank`-OBDD by fixing variables assigned by `ρ : V → Option Bool`, producing a
`rank`-OBDD of the same size computing `fun x => D.eval (fun v => (ρ v).getD (x v))`. -/
@[expose] def restrictOBDD (ρ : V → Option Bool) (D : BranchingProgram V Bool) :
    BranchingProgram V Bool where
  nodes := restrictOBDDBuild ρ D.nodes
  start := restrictOBDDResolve ρ D.nodes D.start

private theorem restrictOBDD_resolve_spec (ρ : V → Option Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n) (x : V → Bool),
      (restrictOBDDBuild ρ P).eval x (restrictOBDDResolve ρ P v) =
        P.eval (fun w => (ρ w).getD (x w)) v := by
  intro n P
  induction P with
  | empty => intro v; exact v.elim0
  | node P step ih =>
    intro v x
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [restrictOBDDResolve, restrictOBDDBuild]
      | branch i next =>
        cases hρ : ρ i with
        | none => simp [restrictOBDDResolve, restrictOBDDBuild, hρ, ih]
        | some b => simp [restrictOBDDResolve, restrictOBDDBuild, hρ, ih]
    | cast u =>
      simp [restrictOBDDResolve, restrictOBDDBuild, ih]

theorem eval_restrictOBDD (ρ : V → Option Bool) (D : BranchingProgram V Bool) (x : V → Bool) :
    (restrictOBDD ρ D).eval x = D.eval (fun w => (ρ w).getD (x w)) :=
  restrictOBDD_resolve_spec ρ D.nodes D.start x

@[simp] theorem size_restrictOBDD (ρ : V → Option Bool) (D : BranchingProgram V Bool) :
    (restrictOBDD ρ D).size = D.size := rfl

private theorem restrictOBDD_rank_le (rank : V → ℕ) (ρ : V → Option Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (_ : NodesOrdered rank P) (v : Fin n),
      nodeRank rank P v ≤ nodeRank rank (restrictOBDDBuild ρ P) (restrictOBDDResolve ρ P v) := by
  intro n P
  induction P with
  | empty => intro _ v; exact v.elim0
  | node P step ih =>
    intro h v
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b =>
        simp [restrictOBDDResolve, restrictOBDDBuild, stepRank]
      | branch i next =>
        cases hρ : ρ i with
        | none =>
          simp [restrictOBDDResolve, restrictOBDDBuild, hρ, stepRank]
        | some b =>
          simp only [restrictOBDDResolve, restrictOBDDBuild, Fin.lastCases_last, hρ,
            nodeRank_last, nodeRank_castSucc, stepRank]
          exact (le_of_lt (h.2 b)).trans (ih h.1 (next b))
    | cast u =>
      simp only [restrictOBDDResolve, restrictOBDDBuild, Fin.lastCases_castSucc, nodeRank_castSucc]
      exact ih h.1 u

theorem isOBDD_restrictOBDD {rank : V → ℕ} (ρ : V → Option Bool)
    {D : BranchingProgram V Bool} (h : IsOBDD rank D) :
    IsOBDD rank (restrictOBDD ρ D) := by
  suffices ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n),
      NodesOrdered rank P → NodesOrdered rank (restrictOBDDBuild ρ P) from
    this D.nodes h
  intro n P
  induction P with
  | empty => intro _; trivial
  | node P step ih =>
    intro hP
    refine ⟨ih hP.1, ?_⟩
    cases step with
    | sink b => trivial
    | branch i next =>
      cases hρ : ρ i with
      | some _ => simp [hρ]
      | none =>
        simp only [hρ]
        intro b
        exact (hP.2 b).trans_le (restrictOBDD_rank_le rank ρ P hP.1 (next b))

/-- A `rank`-OBDD proof using conjunction (`∧`) and existential projection (`∃`).
Listed from last line to first. -/
inductive IsOBDDAndExistsProof (rank : V → ℕ) (φ : CNF V) :
    List (BranchingProgram V Bool) → Prop
  | nil : IsOBDDAndExistsProof rank φ []
  | axiomClause {ds : List (BranchingProgram V Bool)} {D : BranchingProgram V Bool} {c : Clause V}
      (h : IsOBDDAndExistsProof rank φ ds) (hord : IsOBDD rank D) (hc : c ∈ φ)
      (heval : ∀ x, D.eval x = c.eval x) :
      IsOBDDAndExistsProof rank φ (D :: ds)
  | conj {ds : List (BranchingProgram V Bool)} {D D₁ D₂ : BranchingProgram V Bool}
      (h : IsOBDDAndExistsProof rank φ ds) (hord : IsOBDD rank D)
      (h₁ : D₁ ∈ ds) (h₂ : D₂ ∈ ds)
      (heval : ∀ x, D.eval x = (D₁.eval x && D₂.eval x)) :
      IsOBDDAndExistsProof rank φ (D :: ds)
  | proj [DecidableEq V] {ds : List (BranchingProgram V Bool)} {D D₁ : BranchingProgram V Bool}
      (v : V) (h : IsOBDDAndExistsProof rank φ ds) (hord : IsOBDD rank D) (h₁ : D₁ ∈ ds)
      (heval : ∀ x, D.eval x =
        (D₁.eval (Function.update x v false) || D₁.eval (Function.update x v true))) :
      IsOBDDAndExistsProof rank φ (D :: ds)

/-- A `rank`-OBDD(`∧`, weakening) proof of `φ`, listed from last line to first. -/
inductive IsOBDDProof (rank : V → ℕ) (φ : CNF V) :
    List (BranchingProgram V Bool) → Prop
  | nil : IsOBDDProof rank φ []
  | axiomClause {ds : List (BranchingProgram V Bool)} {D : BranchingProgram V Bool} {c : Clause V}
      (h : IsOBDDProof rank φ ds) (hord : IsOBDD rank D) (hc : c ∈ φ)
      (heval : ∀ x, D.eval x = c.eval x) :
      IsOBDDProof rank φ (D :: ds)
  | conj {ds : List (BranchingProgram V Bool)} {D D₁ D₂ : BranchingProgram V Bool}
      (h : IsOBDDProof rank φ ds) (hord : IsOBDD rank D)
      (h₁ : D₁ ∈ ds) (h₂ : D₂ ∈ ds)
      (heval : ∀ x, D.eval x = (D₁.eval x && D₂.eval x)) :
      IsOBDDProof rank φ (D :: ds)
  | weaken {ds : List (BranchingProgram V Bool)} {D D₁ : BranchingProgram V Bool}
      (h : IsOBDDProof rank φ ds) (hord : IsOBDD rank D) (h₁ : D₁ ∈ ds)
      (himp : ∀ x, D₁.eval x = true → D.eval x = true) :
      IsOBDDProof rank φ (D :: ds)

/-- The size of an OBDD proof is the sum of sizes of all diagrams in it. -/
@[expose] def obddProofSize (ds : List (BranchingProgram V Bool)) : ℕ :=
  (ds.map BranchingProgram.size).sum

theorem obddProofSize_eq (ds : List (BranchingProgram V Bool)) :
    obddProofSize ds = (ds.map BranchingProgram.size).sum := rfl

@[simp] theorem obddProofSize_nil :
    obddProofSize ([] : List (BranchingProgram V Bool)) = 0 := rfl

@[simp] theorem obddProofSize_cons (D : BranchingProgram V Bool)
    (ds : List (BranchingProgram V Bool)) :
    obddProofSize (D :: ds) = D.size + obddProofSize ds := rfl

@[simp] theorem obddProofSize_append (ds₁ ds₂ : List (BranchingProgram V Bool)) :
    obddProofSize (ds₁ ++ ds₂) = obddProofSize ds₁ + obddProofSize ds₂ := by
  simp [obddProofSize]

/-- A `rank`-OBDD(`∧`, ∃) refutation of `φ`. -/
@[expose] def IsOBDDAndExistsRefutation (rank : V → ℕ) (φ : CNF V)
    (ds : List (BranchingProgram V Bool)) : Prop :=
  IsOBDDAndExistsProof rank φ ds ∧ ∃ D ∈ ds, ∀ x, D.eval x = false

/-- A `rank`-OBDD(`∧`, weakening) refutation of `φ`. -/
@[expose] def IsOBDDRefutation (rank : V → ℕ) (φ : CNF V)
    (ds : List (BranchingProgram V Bool)) : Prop :=
  IsOBDDProof rank φ ds ∧ ∃ D ∈ ds, ∀ x, D.eval x = false

/-- Every `OBDD(∧, ∃)` proof is an `OBDD(∧, weakening)` proof. -/
theorem IsOBDDAndExistsProof.to_isOBDDProof {rank : V → ℕ} {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (h : IsOBDDAndExistsProof rank φ ds) :
    IsOBDDProof rank φ ds := by
  induction h with
  | nil => exact .nil
  | axiomClause _ hord hc heval ih => exact ih.axiomClause hord hc heval
  | conj _ hord h₁ h₂ heval ih => exact ih.conj hord h₁ h₂ heval
  | proj v _ hord h₁ heval ih =>
    refine ih.weaken hord h₁ fun x hx => ?_
    rw [heval x]
    cases hxv : x v with
    | false =>
      have hupd : Function.update x v false = x := by
        funext w; by_cases hw : w = v <;> simp [Function.update, hw, hxv]
      rw [hupd, hx]; rfl
    | true =>
      have hupd : Function.update x v true = x := by
        funext w; by_cases hw : w = v <;> simp [Function.update, hw, hxv]
      rw [hupd, hx]; simp

theorem IsOBDDAndExistsRefutation.to_isOBDDRefutation {rank : V → ℕ} {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (h : IsOBDDAndExistsRefutation rank φ ds) :
    IsOBDDRefutation rank φ ds :=
  ⟨h.1.to_isOBDDProof, h.2⟩

/-- Soundness of `OBDD(∧, weakening)`: every line is true under any satisfying assignment of `φ`. -/
theorem IsOBDDProof.eval_eq_true {rank : V → ℕ} {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (h : IsOBDDProof rank φ ds)
    {x : V → Bool} (hx : φ.eval x = true) :
    ∀ D ∈ ds, D.eval x = true := by
  induction h with
  | nil => intro _ hm; exact (List.not_mem_nil hm).elim
  | axiomClause _ _ hc heval ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · rw [heval x]
      exact (CNF.eval_eq_true_iff x φ).1 hx _ hc
    · exact ih D hD
  | conj _ _ h₁ h₂ heval ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · rw [heval x, ih _ h₁, ih _ h₂]; rfl
    · exact ih D hD
  | weaken _ _ h₁ himp ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact himp x (ih _ h₁)
    · exact ih D hD

theorem IsOBDDRefutation.not_satisfiable {rank : V → ℕ} {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (h : IsOBDDRefutation rank φ ds) :
    ¬ φ.Satisfiable := by
  rintro ⟨x, hx⟩
  obtain ⟨D, hD, hfalse⟩ := h.2
  have ht := h.1.eval_eq_true hx D hD
  rw [hfalse x] at ht
  exact Bool.false_ne_true ht

/-- Exact semantic equivalence between existential projection of `c₁ ∧ c₂` and their resolvent
when `c₁` and `c₂` are non-tautological. -/
theorem eval_resolvent_eq_exists [DecidableEq V] {c₁ c₂ : Clause V} {v : V}
    (hnt₁ : ¬ ClauseIsTaut c₁) (hnt₂ : ¬ ClauseIsTaut c₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) (x : V → Bool) :
    (c₁.resolvent c₂ v).eval x =
      ((c₁.eval (Function.update x v false) && c₂.eval (Function.update x v false)) ||
       (c₁.eval (Function.update x v true) && c₂.eval (Function.update x v true))) := by
  have h1f : (v, false) ∉ c₁ := fun h => hnt₁ ⟨v, hv₁, h⟩
  have h2t : (v, true) ∉ c₂ := fun h => hnt₂ ⟨v, h, hv₂⟩
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hlv⟩
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨hl1, hne⟩ := List.mem_filter.1 hl
      have hne1 : l.1 ≠ v := by
        intro heq
        rcases l with ⟨w, b⟩
        dsimp only at heq
        subst heq
        cases b with
        | true => exact of_decide_eq_true hne rfl
        | false => exact h1f hl1
      left
      refine ⟨⟨l, hl1, by simpa [Function.update, hne1] using hlv⟩,
        ⟨(v, false), hv₂, by simp⟩⟩
    · obtain ⟨hl2, hne⟩ := List.mem_filter.1 hl
      have hne2 : l.1 ≠ v := by
        intro heq
        rcases l with ⟨w, b⟩
        dsimp only at heq
        subst heq
        cases b with
        | false => exact of_decide_eq_true hne rfl
        | true => exact h2t hl2
      right
      refine ⟨⟨(v, true), hv₁, by simp⟩,
        ⟨l, hl2, by simpa [Function.update, hne2] using hlv⟩⟩
  · rintro (⟨⟨l, hl1, hlv⟩, _⟩ | ⟨_, ⟨l, hl2, hlv⟩⟩)
    · have hne1 : l.1 ≠ v := by
        intro heq
        rcases l with ⟨w, b⟩
        dsimp only at heq hlv
        subst heq
        simp only [Function.update_self] at hlv
        subst hlv
        exact h1f hl1
      have hlv' : x l.1 = l.2 := by simpa [Function.update, hne1] using hlv
      exact ⟨l, List.mem_append_left _ (List.mem_filter.2 ⟨hl1, decide_eq_true (by
        intro h; rw [h] at hne1; exact hne1 rfl)⟩), hlv'⟩
    · have hne2 : l.1 ≠ v := by
        intro heq
        rcases l with ⟨w, b⟩
        dsimp only at heq hlv
        subst heq
        simp only [Function.update_self] at hlv
        subst hlv
        exact h2t hl2
      have hlv' : x l.1 = l.2 := by simpa [Function.update, hne2] using hlv
      exact ⟨l, List.mem_append_right _ (List.mem_filter.2 ⟨hl2, decide_eq_true (by
        intro h; rw [h] at hne2; exact hne2 rfl)⟩), hlv'⟩

/-- **Proposition 2 ([4])**: `OBDD(∧, ∃)` (and therefore `OBDD(∧, weakening)`) polynomially
simulates resolution for any variable ordering `rank`. -/
theorem proposition2_obdd_simulates_resolution [DecidableEq V]
    {rank : V → ℕ} (hrank : Function.Injective rank) {φ : CNF V} {s : ℕ}
    (hres : φ.RefutableInSize s) :
    ∃ ds, IsOBDDAndExistsRefutation rank φ ds ∧ obddProofSize ds ≤ 2 * s * (s + 2) ^ 2 := by
  obtain ⟨ls, hp, hnil, hlen⟩ := hres
  obtain ⟨ls', hp', hnil', hlen', hmeta⟩ := exists_pruned_refutation hp hnil
  set B := ls'.length + 2
  suffices hbuild : ∀ {ms : List (Clause V)}, φ.IsProof ms →
      (∀ c ∈ ms, ¬ ClauseIsTaut c ∧ (c.map Prod.fst).toFinset.card ≤ ls'.length) →
      ∃ ds, IsOBDDAndExistsProof rank φ ds ∧
        obddProofSize ds ≤ 2 * ms.length * B ^ 2 ∧
        ∀ c ∈ ms, clauseOBDD rank c ∈ ds by
    obtain ⟨ds, hds, hsize, hmem⟩ :=
      hbuild hp' (fun c hc => ⟨(hmeta c hc).1, (hmeta c hc).2.1⟩)
    refine ⟨ds, ⟨hds, clauseOBDD rank [], hmem [] hnil', fun x => by
      rw [eval_clauseOBDD]; rfl⟩, ?_⟩
    have hle1 : ls'.length ≤ s := hlen'.trans hlen
    have hB : B ≤ s + 2 := Nat.add_le_add_right hle1 2
    calc obddProofSize ds
        ≤ 2 * ls'.length * B ^ 2 := hsize
      _ ≤ 2 * s * (s + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle1) (Nat.pow_le_pow_left hB 2)
  intro ms hms
  induction hms with
  | nil =>
    intro _
    exact ⟨[], .nil, by simp [obddProofSize], fun _ h => (List.not_mem_nil h).elim⟩
  | @mem ms c _ hc ih =>
    intro hinfo
    obtain ⟨ds, hds, hsize, hmem⟩ := ih fun d hd => hinfo d (List.mem_cons_of_mem _ hd)
    have hcs : (clauseOBDD rank c).size ≤ B :=
      (size_clauseOBDD_le rank c).trans (Nat.add_le_add_right (hinfo c List.mem_cons_self).2 2)
    refine ⟨clauseOBDD rank c :: ds,
      hds.axiomClause (isOBDD_clauseOBDD hrank c) hc (eval_clauseOBDD c), ?_, ?_⟩
    · simp only [obddProofSize, List.map_cons, List.sum_cons, List.length_cons] at hsize ⊢
      have hB1 : B ≤ 2 * B ^ 2 := by nlinarith [show 0 < B by omega]
      linarith
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem d hd)
  | @resolvent ms c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    intro hinfo
    obtain ⟨ds, hds, hsize, hmem⟩ := ih fun d hd => hinfo d (List.mem_cons_of_mem _ hd)
    set D₁ := clauseOBDD rank c₁
    set D₂ := clauseOBDD rank c₂
    set Dand := binaryOpOBDD rank (· && ·) D₁ D₂
    set Dr := clauseOBDD rank (c₁.resolvent c₂ v)
    have hD₁ : D₁ ∈ ds := hmem c₁ h₁
    have hD₂ : D₂ ∈ ds := hmem c₂ h₂
    have hnt₁ : ¬ ClauseIsTaut c₁ := (hinfo c₁ (List.mem_cons_of_mem _ h₁)).1
    have hnt₂ : ¬ ClauseIsTaut c₂ := (hinfo c₂ (List.mem_cons_of_mem _ h₂)).1
    have hds1 : IsOBDDAndExistsProof rank φ (Dand :: ds) :=
      hds.conj (isOBDD_binaryOpOBDD (· && ·) (isOBDD_clauseOBDD hrank c₁)
        (isOBDD_clauseOBDD hrank c₂)) hD₁ hD₂ (eval_binaryOpOBDD hrank (· && ·) D₁ D₂)
    have hds2 : IsOBDDAndExistsProof rank φ (Dr :: Dand :: ds) := by
      refine hds1.proj v (isOBDD_clauseOBDD hrank _) List.mem_cons_self fun x => ?_
      rw [eval_clauseOBDD, eval_binaryOpOBDD hrank, eval_binaryOpOBDD hrank,
        eval_clauseOBDD, eval_clauseOBDD, eval_clauseOBDD, eval_clauseOBDD]
      exact eval_resolvent_eq_exists hnt₁ hnt₂ hv₁ hv₂ x
    have hsz₁ : D₁.size ≤ B :=
      (size_clauseOBDD_le rank c₁).trans
        (Nat.add_le_add_right (hinfo c₁ (List.mem_cons_of_mem _ h₁)).2 2)
    have hsz₂ : D₂.size ≤ B :=
      (size_clauseOBDD_le rank c₂).trans
        (Nat.add_le_add_right (hinfo c₂ (List.mem_cons_of_mem _ h₂)).2 2)
    have hszAnd : Dand.size ≤ B ^ 2 := by
      rw [size_binaryOpOBDD, sq]
      exact Nat.mul_le_mul hsz₁ hsz₂
    have hszr : Dr.size ≤ B :=
      (size_clauseOBDD_le rank _).trans (Nat.add_le_add_right (hinfo _ List.mem_cons_self).2 2)
    refine ⟨Dr :: Dand :: ds, hds2, ?_, ?_⟩
    · simp only [obddProofSize, List.map_cons, List.sum_cons, List.length_cons] at hsize ⊢
      have hBsq : B ≤ B ^ 2 := by nlinarith [show 1 ≤ B by omega]
      linarith
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem d hd))

end Papers.lipics_mfcs_2022_59

end
