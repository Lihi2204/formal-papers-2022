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

public import Papers.lipics_mfcs_2022_59.AllOrdersHard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Mathlib.Tactic.Linarith

/-!
# Serializable OBDD Representation and Product-DAG Algorithms

This module defines the concrete serializable representation of `OBDD(∧, weakening)` proofs
(`RawStep`, `RawBP`, `RawRule`, `RawProof`), their binary encodings and decoders, conversion to
`BranchingProgram ℕ Bool` (`rawBPToBP`), and the polynomial-time product-DAG semantic checker
(`rawPairBad`) and conjunction builder (`rawProdBP`).
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms Cslib.Complexity
open Turing.MultiTapeTM

/-- Helper: `List.getD` at an in-bounds index equals `List.getElem`. -/
private theorem list_getD_eq_getElem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: Concrete Serializable Representation of `OBDD(∧, weakening)` Proofs -/

/-- A single node in a serialized OBDD: either a Boolean sink `inl b` or a branch node
`inr (r, lo, hi)` querying `order[r]` with `0`-child `lo` and `1`-child `hi`. -/
abbrev RawStep := Bool ⊕ (ℕ × ℕ × ℕ)

/-- A serialized branching program `(nodes, start)`. -/
abbrev RawBP := List RawStep × ℕ

/-- Justification rule for a line of an `OBDD(∧, weakening)` proof:
- `inl k`: axiom clause `φ[k]`
- `inr (inl (j, k))`: conjunction of earlier lines `j` and `k`
- `inr (inr j)`: semantic weakening of earlier line `j`. -/
abbrev RawRule := ℕ ⊕ ((ℕ × ℕ) ⊕ ℕ)

/-- A serialized `OBDD(∧, weakening)` proof `(order, steps)`. -/
abbrev RawProof := List ℕ × List (RawBP × RawRule)

/-- Binary encoding of `RawStep` (ranks and child indices in unary). -/
abbrev encRawStep : RawStep ↪ List Bool :=
  encSum encBool (encPair encUnary (encPair encUnary encUnary))

theorem encRawStep_eq :
    encRawStep = encSum encBool (encPair encUnary (encPair encUnary encUnary)) := rfl

/-- Binary encoding of `RawBP`. -/
abbrev encRawBP : RawBP ↪ List Bool :=
  encPair (encList encRawStep) encUnary

theorem encRawBP_eq : encRawBP = encPair (encList encRawStep) encUnary := rfl

/-- Binary encoding of `RawRule`. -/
abbrev encRawRule : RawRule ↪ List Bool :=
  encSum encUnary (encSum (encPair encUnary encUnary) encUnary)

theorem encRawRule_eq :
    encRawRule = encSum encUnary (encSum (encPair encUnary encUnary) encUnary) := rfl

/-- Binary encoding of `RawProof`. -/
abbrev encRawProof : RawProof ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encRawBP encRawRule))

theorem encRawProof_eq :
    encRawProof = encPair (encList encNat) (encList (encPair encRawBP encRawRule)) := rfl

/-- Total decoder for `encCNF`. -/
@[expose] def decoderCNF : Decoder encCNF :=
  Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.bool))

/-- Total decoder for `encRawProof`. -/
@[expose] def decoderRawProof : Decoder encRawProof :=
  Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list
      (Decoder.pair
        (Decoder.pair
          (Decoder.list (Decoder.sum Decoder.bool
            (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary))))
          Decoder.unary)
        (Decoder.sum Decoder.unary
          (Decoder.sum (Decoder.pair Decoder.unary Decoder.unary) Decoder.unary))))

/-- Total number of nodes across all diagrams in a `RawProof`. -/
@[expose] def rawProofSize (pf : RawProof) : ℕ :=
  (pf.2.map fun s => s.1.1.length).sum

theorem rawProofSize_eq (pf : RawProof) : rawProofSize pf = (pf.2.map fun s => s.1.1.length).sum :=
  rfl

theorem rawProofSize_le_enc_length (φ : CNF ℕ) (pf : RawProof) :
    rawProofSize pf ≤ (encPair encCNF encRawProof (φ, pf)).length := by
  have hstep_sum : ∀ ls : List (RawBP × RawRule),
      (ls.map fun s => s.1.1.length).sum ≤
        (encList (encPair encRawBP encRawRule) ls).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append]
      have ha : a.1.1.length ≤ (frame (encPair encRawBP encRawRule a)).length := by
        have h1 : a.1.1.length ≤ (encList encRawStep a.1.1).length := by
          induction a.1.1 with
          | nil => simp
          | cons _ _ ih =>
            simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
        have h2 : (encList encRawStep a.1.1).length ≤ (encRawBP a.1).length := by
          simp only [encRawBP, length_encPair]; omega
        have h3 : (encRawBP a.1).length ≤ (encPair encRawBP encRawRule a).length := by
          simp only [length_encPair]; omega
        have h4 : (encPair encRawBP encRawRule a).length ≤
            (frame (encPair encRawBP encRawRule a)).length := by
          simp only [length_frame]; omega
        omega
      omega
  have h1 := hstep_sum pf.2
  have h2 : (encList (encPair encRawBP encRawRule) pf.2).length ≤ (encRawProof pf).length := by
    simp only [encRawProof, length_encPair]; omega
  have h3 : (encRawProof pf).length ≤ (encPair encCNF encRawProof (φ, pf)).length := by
    simp only [length_encPair]; omega
  exact h1.trans (h2.trans h3)

/-! ### Part 2: Converting `RawBP` to `BranchingProgram ℕ Bool` and Order Checking -/

/-- Variable ordering `orderRank order : ℕ → ℕ` assigning each `v ∈ order` its position
`order.idxOf v` and each `v ∉ order` to `order.length + v`. -/
@[expose] def orderRank (order : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ order then order.idxOf v else order.length + v

theorem orderRank_injective (order : List ℕ) :
    Function.Injective (orderRank order) := by
  intro u v huv
  unfold orderRank at huv
  split_ifs at huv with hu hv hv
  · have hlu : order.idxOf u < order.length := List.idxOf_lt_length_iff.2 hu
    have hlv : order.idxOf v < order.length := List.idxOf_lt_length_iff.2 hv
    have heq : order[order.idxOf u]'hlu = order[order.idxOf v]'hlv := by
      congr 1
    simpa [List.getElem_idxOf] using heq
  · have hlu : order.idxOf u < order.length := List.idxOf_lt_length_iff.2 hu
    omega
  · have hlv : order.idxOf v < order.length := List.idxOf_lt_length_iff.2 hv
    omega
  · omega

theorem orderRank_getElem {order : List ℕ} (hnd : order.Nodup) {r : ℕ} (hr : r < order.length) :
    orderRank order (order[r]'hr) = r := by
  have hmem : order[r]'hr ∈ order := List.getElem_mem hr
  simp only [orderRank, hmem, ↓reduceIte]
  exact hnd.idxOf_getElem r hr

/-- Check that `order` has no duplicate variables (poly-time computable). -/
@[expose] def rawOrderDistinct (order : List ℕ) : Bool :=
  order.zipIdx.all fun p => decide (order.idxOf p.1 = p.2)

theorem rawOrderDistinct_eq (order : List ℕ) :
    rawOrderDistinct order = order.zipIdx.all fun p => decide (order.idxOf p.1 = p.2) := rfl

theorem rawOrderDistinct_eq_true_iff (order : List ℕ) :
    rawOrderDistinct order = true ↔ order.Nodup := by
  simp only [rawOrderDistinct, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    apply Fin.ext
    have h1 : order.idxOf (order[i.val]'i.isLt) = i.val :=
      h (order[i.val]'i.isLt, i.val) (by simp [List.mem_zipIdx_iff_getElem?, i.isLt])
    have h2 : order.idxOf (order[j.val]'j.isLt) = j.val :=
      h (order[j.val]'j.isLt, j.val) (by simp [List.mem_zipIdx_iff_getElem?, j.isLt])
    rw [← h1, ← h2]
    exact congrArg order.idxOf heq
  · intro hnd ⟨v, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hi : i < order.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hmem
      cases hmem
    have hv : order[i]'hi = v := by
      rw [List.getElem?_eq_getElem hi] at hmem
      exact Option.some.inj hmem
    subst hv
    exact hnd.idxOf_getElem i hi

/-- Rank of a `RawStep` (`numVars` for sinks, `r` for branch on `order[r]`). -/
@[expose] def rawStepRank (numVars : ℕ) (st : RawStep) : ℕ :=
  st.elim (fun _ => numVars) (fun t => t.1)

theorem rawStepRank_eq (numVars : ℕ) (st : RawStep) :
    rawStepRank numVars st = st.elim (fun _ => numVars) (fun t => t.1) := rfl

@[simp] theorem rawStepRank_inl (numVars : ℕ) (b : Bool) :
    rawStepRank numVars (.inl b) = numVars := rfl

@[simp] theorem rawStepRank_inr (numVars : ℕ) (t : ℕ × ℕ × ℕ) :
    rawStepRank numVars (.inr t) = t.1 := rfl

/-- Check that a `RawBP` is nonempty, has `start < nodes.length`, and every branch node has
valid rank `< numVars`, strictly smaller child indices, and strictly increasing variable rank. -/
@[expose] def rawBPValid (numVars : ℕ) (bp : RawBP) : Bool :=
  decide (bp.2 < bp.1.length) &&
  bp.1.zipIdx.all fun p =>
    p.1.elim (fun _ => true) fun t =>
      decide (t.1 < numVars) &&
      decide (t.2.1 < p.2) &&
      decide (t.2.2 < p.2) &&
      decide (t.1 < rawStepRank numVars (bp.1.getD t.2.1 (.inl false))) &&
      decide (t.1 < rawStepRank numVars (bp.1.getD t.2.2 (.inl false)))

theorem rawBPValid_eq (numVars : ℕ) (bp : RawBP) :
    rawBPValid numVars bp =
      (decide (bp.2 < bp.1.length) &&
      bp.1.zipIdx.all fun p =>
        p.1.elim (fun _ => true) fun t =>
          decide (t.1 < numVars) &&
          decide (t.2.1 < p.2) &&
          decide (t.2.2 < p.2) &&
          decide (t.1 < rawStepRank numVars (bp.1.getD t.2.1 (.inl false))) &&
          decide (t.1 < rawStepRank numVars (bp.1.getD t.2.2 (.inl false)))) := rfl

/-- Convert one `RawStep` at node index `k` into a `BranchingProgram.Step ℕ Bool (Fin k)`. -/
@[expose] def rawStepToStep (order : List ℕ) (k : ℕ) :
    RawStep → BranchingProgram.Step ℕ Bool (Fin k)
  | .inl b => .sink b
  | .inr (r, lo, hi) =>
    if h : lo < k ∧ hi < k then
      .branch (order.getD r 0) fun b => if b then ⟨hi, h.2⟩ else ⟨lo, h.1⟩
    else .sink false

@[simp] theorem rawStepToStep_inl (order : List ℕ) (k : ℕ) (b : Bool) :
    rawStepToStep order k (.inl b) = .sink b := rfl

@[simp] theorem rawStepToStep_inr (order : List ℕ) (k r lo hi : ℕ) :
    rawStepToStep order k (.inr (r, lo, hi)) =
      if h : lo < k ∧ hi < k then
        .branch (order.getD r 0) fun b => if b then ⟨hi, h.2⟩ else ⟨lo, h.1⟩
      else .sink false := rfl

/-- Build `BranchingProgram.Nodes ℕ Bool k` from the first `k` steps of `nodes`. -/
@[expose] def rawBPToNodes (order : List ℕ) (nodes : List RawStep) :
    (k : ℕ) → BranchingProgram.Nodes ℕ Bool k
  | 0 => .empty
  | k + 1 => .node (rawBPToNodes order nodes k) (rawStepToStep order k (nodes.getD k (.inl false)))

/-- Convert a `RawBP` into a `BranchingProgram ℕ Bool` of size `bp.1.length` (when valid). -/
@[expose] def rawBPToBP (order : List ℕ) (bp : RawBP) : BranchingProgram ℕ Bool :=
  if h : bp.2 < bp.1.length then
    { size := bp.1.length
      nodes := rawBPToNodes order bp.1 bp.1.length
      start := ⟨bp.2, h⟩ }
  else
    { size := 1
      nodes := .node .empty (.sink false)
      start := ⟨0, by omega⟩ }

theorem rawBPToBP_of_lt {order : List ℕ} {bp : RawBP} (h : bp.2 < bp.1.length) :
    rawBPToBP order bp =
      { size := bp.1.length
        nodes := rawBPToNodes order bp.1 bp.1.length
        start := ⟨bp.2, h⟩ } := by
  simp [rawBPToBP, h]

theorem size_rawBPToBP {order : List ℕ} {bp : RawBP} (h : bp.2 < bp.1.length) :
    (rawBPToBP order bp).size = bp.1.length := by
  simp [rawBPToBP, h]

private theorem nodesStep_rawBPToNodes (order : List ℕ) (nodes : List RawStep) :
    ∀ (k : ℕ) (u : Fin k),
      nodesStep (rawBPToNodes order nodes k) u =
        rawStepToStep order u.val (nodes.getD u.val (.inl false)) := by
  intro k
  induction k with
  | zero => intro u; exact u.elim0
  | succ k ih =>
    intro u
    induction u using Fin.lastCases with
    | last => simp [rawBPToNodes, nodesStep_last]
    | cast v => simp [rawBPToNodes, nodesStep_castSucc, ih v]

private theorem nodeRank_rawBPToNodes {order : List ℕ} (hnd : order.Nodup)
    {nodes : List RawStep} {k : ℕ}
    (hval : ∀ i < k, match nodes.getD i (.inl false) with
      | .inl _ => True
      | .inr (r, lo, hi) => r < order.length ∧ lo < i ∧ hi < i)
    (u : Fin k) :
    nodeRank (orderRank order) (rawBPToNodes order nodes k) u =
      match nodes.getD u.val (.inl false) with
      | .inl _ => ⊤
      | .inr (r, _, _) => (r : WithTop ℕ) := by
  rw [nodeRank_eq, nodesStep_rawBPToNodes]
  have hu := hval u.val u.isLt
  cases hst : nodes.getD u.val (.inl false) with
  | inl b => simp [rawStepToStep]
  | inr t =>
    rcases t with ⟨r, lo, hi⟩
    rw [hst] at hu
    simp only [rawStepToStep, hu.2.1, hu.2.2, and_self, ↓reduceDIte, stepRank_branch]
    rw [list_getD_eq_getElem _ _ hu.1, orderRank_getElem hnd hu.1]
    rfl

theorem isOBDD_rawBPToBP {order : List ℕ} (hnd : order.Nodup) {bp : RawBP}
    (hvalid : rawBPValid order.length bp = true) :
    IsOBDD (orderRank order) (rawBPToBP order bp) := by
  simp only [rawBPValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  obtain ⟨hst_lt, hnodes⟩ := hvalid
  rw [isOBDD_iff, rawBPToBP, dite_eq_left_of_eq_true (eq_true hst_lt)]
  have hstep_info : ∀ i < bp.1.length,
      match bp.1.getD i (.inl false) with
      | .inl _ => True
      | .inr (r, lo, hi) =>
        r < order.length ∧ lo < i ∧ hi < i ∧
        r < rawStepRank order.length (bp.1.getD lo (.inl false)) ∧
        r < rawStepRank order.length (bp.1.getD hi (.inl false)) := by
    intro i hi
    have hmem : (bp.1[i]'hi, i) ∈ bp.1.zipIdx := by
      simp [List.mem_zipIdx_iff_getElem?, hi]
    have h1 := hnodes _ hmem
    rw [list_getD_eq_getElem _ _ hi]
    cases hs : bp.1[i]'hi with
    | inl _ => trivial
    | inr t =>
      rcases t with ⟨r, lo, hi'⟩
      simp only [hs, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  suffices ∀ k ≤ bp.1.length, NodesOrdered (orderRank order) (rawBPToNodes order bp.1 k) from
    this bp.1.length le_rfl
  intro k
  induction k with
  | zero => intro _; trivial
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    refine ⟨hprev, ?_⟩
    have hinf := hstep_info k hk
    have hvalk : ∀ i < k, match bp.1.getD i (.inl false) with
        | .inl _ => True
        | .inr (r, lo, hi) => r < order.length ∧ lo < i ∧ hi < i := fun i hi => by
      have hi' := hstep_info i (by omega)
      cases h : bp.1.getD i (.inl false) with
      | inl _ => trivial
      | inr t => rcases t with ⟨r, lo, hi''⟩; rw [h] at hi'; exact ⟨hi'.1, hi'.2.1, hi'.2.2.1⟩
    cases hs : bp.1.getD k (.inl false) with
    | inl b => simp [rawStepToStep]
    | inr t =>
      rcases t with ⟨r, lo, hi'⟩
      rw [hs] at hinf
      simp only [rawStepToStep, hinf.2.1, hinf.2.2.1, and_self, ↓reduceDIte]
      intro b
      rw [list_getD_eq_getElem _ _ hinf.1, orderRank_getElem hnd hinf.1]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [nodeRank_rawBPToNodes hnd hvalk ⟨lo, hinf.2.1⟩]
        cases hlo : bp.1.getD lo (.inl false) with
        | inl _ => exact WithTop.coe_lt_top _
        | inr t' =>
          rcases t' with ⟨r', _, _⟩
          have hlt := hinf.2.2.2.1
          simp only [hlo, rawStepRank, Sum.elim_inr] at hlt
          exact WithTop.coe_lt_coe.2 hlt
      | true =>
        simp only [↓reduceIte]
        rw [nodeRank_rawBPToNodes hnd hvalk ⟨hi', hinf.2.2.1⟩]
        cases hhi : bp.1.getD hi' (.inl false) with
        | inl _ => exact WithTop.coe_lt_top _
        | inr t' =>
          rcases t' with ⟨r', _, _⟩
          have hlt := hinf.2.2.2.2
          simp only [hhi, rawStepRank, Sum.elim_inr] at hlt
          exact WithTop.coe_lt_coe.2 hlt

/-- Evaluation step equation for `rawBPToNodes`. -/
theorem eval_rawBPToNodes_step (order : List ℕ) (nodes : List RawStep) (m : ℕ)
    (u : Fin m) (α : ℕ → Bool) :
    (rawBPToNodes order nodes m).eval α u =
      match rawStepToStep order u.val (nodes.getD u.val (.inl false)) with
      | .sink b => b
      | .branch v nxt =>
        (rawBPToNodes order nodes m).eval α ((nxt (α v)).castLE (Nat.le_of_lt u.isLt)) := by
  induction m with
  | zero => exact u.elim0
  | succ k ihk =>
    induction u using Fin.lastCases with
    | last =>
      simp only [rawBPToNodes, BranchingProgram.Nodes.eval, Fin.lastCases_last, Fin.val_last]
      cases rawStepToStep order k (nodes.getD k (.inl false)) with
      | sink b => rfl
      | branch i nxt =>
        change (rawBPToNodes order nodes k).eval α (nxt (α i)) =
          Fin.lastCases _ _ ((nxt (α i)).castSucc)
        rw [Fin.lastCases_castSucc]
    | cast v =>
      simp only [rawBPToNodes, BranchingProgram.Nodes.eval,
        Fin.lastCases_castSucc, Fin.val_castSucc]
      rw [ihk v]
      cases rawStepToStep order v.val (nodes.getD v.val (.inl false)) with
      | sink b => rfl
      | branch i nxt =>
        change (rawBPToNodes order nodes k).eval α ((nxt (α i)).castLE (Nat.le_of_lt v.isLt)) =
          Fin.lastCases _ _ (((nxt (α i)).castLE (Nat.le_of_lt v.isLt)).castSucc)
        rw [Fin.lastCases_castSucc]

/-- Helper: evaluating `rawBPToNodes` at node `u` depends only on variables with rank
`≥ rawStepRank` at `u`! -/
theorem eval_rawBPToNodes_eq_of_rank_lt {order : List ℕ}
    {nodes : List RawStep} {m : ℕ}
    (hvalid : ∀ i < m, match nodes.getD i (.inl false) with
      | .inl _ => True
      | .inr (r, lo, hi) =>
        r < order.length ∧ lo < i ∧ hi < i ∧
        r < rawStepRank order.length (nodes.getD lo (.inl false)) ∧
        r < rawStepRank order.length (nodes.getD hi (.inl false)))
    {α β : ℕ → Bool} {r₀ : ℕ}
    (hagree : ∀ (r : ℕ) (hr : r < order.length), r₀ ≤ r → α (order[r]'hr) = β (order[r]'hr)) :
    ∀ (u : Fin m), r₀ ≤ rawStepRank order.length (nodes.getD u.val (.inl false)) →
      (rawBPToNodes order nodes m).eval α u = (rawBPToNodes order nodes m).eval β u := by
  intro u
  have haux : ∀ (n : ℕ) (u : Fin m), u.val = n →
      r₀ ≤ rawStepRank order.length (nodes.getD u.val (.inl false)) →
      (rawBPToNodes order nodes m).eval α u = (rawBPToNodes order nodes m).eval β u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hun hr₀
      rw [eval_rawBPToNodes_step order nodes m u α, eval_rawBPToNodes_step order nodes m u β]
      have hinf := hvalid u.val u.isLt
      cases hs : nodes.getD u.val (.inl false) with
      | inl b => rfl
      | inr t =>
        rcases t with ⟨r, lo, hi⟩
        rw [hs] at hinf hr₀
        simp only [rawStepRank, Sum.elim_inr] at hr₀
        simp only [rawStepToStep, hinf.2.1, hinf.2.2.1, and_self, ↓reduceDIte]
        have hvar : α (order.getD r 0) = β (order.getD r 0) := by
          rw [list_getD_eq_getElem _ _ hinf.1]
          exact hagree r hinf.1 hr₀
        rw [hvar]
        rcases hinf with ⟨_, hlo_lt, hhi_lt, hlo_rk, hhi_rk⟩
        have hu_lt := u.isLt
        cases β (order.getD r 0) with
        | false =>
          exact ih lo (by omega) ⟨lo, by omega⟩ rfl (by dsimp only; omega)
        | true =>
          exact ih hi (by omega) ⟨hi, by omega⟩ rfl (by dsimp only; omega)
  exact haux u.val u rfl

/-! ### Part 3: Polynomial-Time Product-DAG Semantic Checker & Conjunction -/

/-- One step of the bottom-up DP checking whether `∃ α, bad (A_u(α)) (B_v(α)) = true`. -/
@[expose] def rawPairBadStep (bad : Bool → Bool → Bool) (A B : RawBP) (dp : List Bool) :
    List Bool :=
  let m₂ := B.1.length
  let idx := dp.length
  let u := idx / m₂
  let v := idx % m₂
  let stA := A.1.getD u (.inl false)
  let stB := B.1.getD v (.inl false)
  let bit := stA.elim
    (fun a => stB.elim
      (fun b => bad a b)
      (fun tB => dp.getD (u * m₂ + tB.2.1) false || dp.getD (u * m₂ + tB.2.2) false))
    (fun tA => stB.elim
      (fun _ => dp.getD (tA.2.1 * m₂ + v) false || dp.getD (tA.2.2 * m₂ + v) false)
      (fun tB =>
        if tA.1 == tB.1 then
          dp.getD (tA.2.1 * m₂ + tB.2.1) false || dp.getD (tA.2.2 * m₂ + tB.2.2) false
        else if tA.1 < tB.1 then
          dp.getD (tA.2.1 * m₂ + v) false || dp.getD (tA.2.2 * m₂ + v) false
        else
          dp.getD (u * m₂ + tB.2.1) false || dp.getD (u * m₂ + tB.2.2) false))
  dp ++ [bit]

/-- Bottom-up DP deciding whether `∃ α, bad (A.eval α) (B.eval α) = true` for two valid
`order`-OBDDs `A` and `B`. -/
@[expose] def rawPairBad (bad : Bool → Bool → Bool) (A B : RawBP) : Bool :=
  let m₁ := A.1.length
  let m₂ := B.1.length
  let dp := (rawPairBadStep bad A B)^[m₁ * m₂] []
  dp.getD (A.2 * m₂ + B.2) false

theorem rawPairBad_eq (bad : Bool → Bool → Bool) (A B : RawBP) :
    rawPairBad bad A B =
      ((rawPairBadStep bad A B)^[A.1.length * B.1.length] []).getD
        (A.2 * B.1.length + B.2) false := rfl

theorem length_rawPairBadStep (bad : Bool → Bool → Bool) (A B : RawBP) (dp : List Bool) :
    (rawPairBadStep bad A B dp).length = dp.length + 1 := by
  simp [rawPairBadStep]

private theorem length_iterate_rawPairBadStep (bad : Bool → Bool → Bool) (A B : RawBP) (n : ℕ) :
    ((rawPairBadStep bad A B)^[n] []).length = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', length_rawPairBadStep, ih]

private theorem getD_iterate_rawPairBadStep_lt (bad : Bool → Bool → Bool) (A B : RawBP) :
    ∀ (k n : ℕ), k < n →
      ((rawPairBadStep bad A B)^[n] []).getD k false =
        ((rawPairBadStep bad A B)^[k + 1] []).getD k false := by
  intro k n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkn)
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', rawPairBadStep]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [length_iterate_rawPairBadStep]; omega)]
    simpa only [List.getD_eq_getElem?_getD] using ih (by omega)

theorem rawBPValid_node_info {numVars : ℕ} {bp : RawBP}
    (hvalid : rawBPValid numVars bp = true) :
    bp.2 < bp.1.length ∧
    ∀ i < bp.1.length, match bp.1.getD i (.inl false) with
      | .inl _ => True
      | .inr (r, lo, hi) =>
        r < numVars ∧ lo < i ∧ hi < i ∧
        r < rawStepRank numVars (bp.1.getD lo (.inl false)) ∧
        r < rawStepRank numVars (bp.1.getD hi (.inl false)) := by
  simp only [rawBPValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  refine ⟨hvalid.1, fun i hi => ?_⟩
  have hmem : (bp.1[i]'hi, i) ∈ bp.1.zipIdx := by
    simp [List.mem_zipIdx_iff_getElem?, hi]
  have h1 := hvalid.2 _ hmem
  rw [list_getD_eq_getElem _ _ hi]
  cases hs : bp.1[i]'hi with
  | inl _ => trivial
  | inr t =>
    rcases t with ⟨r, lo, hi'⟩
    simp only [hs, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

/-- Soundness and completeness of `rawPairBad` for any two valid `order`-OBDDs! -/
theorem rawPairBad_eq_true_iff {order : List ℕ} (hnd : order.Nodup)
    (bad : Bool → Bool → Bool) {A B : RawBP}
    (hA : rawBPValid order.length A = true) (hB : rawBPValid order.length B = true) :
    rawPairBad bad A B = true ↔
      ∃ α : ℕ → Bool, bad ((rawBPToBP order A).eval α) ((rawBPToBP order B).eval α) = true := by
  obtain ⟨hA_st, hA_nd⟩ := rawBPValid_node_info hA
  obtain ⟨hB_st, hB_nd⟩ := rawBPValid_node_info hB
  set m₁ := A.1.length
  set m₂ := B.1.length
  have hm₁ : 0 < m₁ := by omega
  have hm₂ : 0 < m₂ := by omega
  have hne_ord : ∀ (a b : ℕ) (ha : a < order.length) (hb : b < order.length),
      a ≠ b → order[a]'ha ≠ order[b]'hb := fun a b ha hb hne heq => by
    have hinj := List.nodup_iff_injective_getElem.1 hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
    exact hne (congrArg Fin.val hinj)
  set NA := rawBPToNodes order A.1 m₁
  set NB := rawBPToNodes order B.1 m₂
  have hdp : ∀ (k : ℕ) (u : Fin m₁) (v : Fin m₂), u.val * m₂ + v.val = k →
      (((rawPairBadStep bad A B)^[m₁ * m₂] []).getD k false = true ↔
        ∃ α : ℕ → Bool, bad (NA.eval α u) (NB.eval α v) = true) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u v hkuv
      have hk_lt : k < m₁ * m₂ := by
        have h1 : (u.val + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ u.isLt
        rw [Nat.succ_mul] at h1; omega
      rw [getD_iterate_rawPairBadStep_lt bad A B k (m₁ * m₂) hk_lt]
      rw [Function.iterate_succ_apply', rawPairBadStep]
      have hlen_k : ((rawPairBadStep bad A B)^[k] []).length = k :=
        length_iterate_rawPairBadStep bad A B k
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_k]), hlen_k,
        Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      have hu_div : k / m₂ = u.val := by
        rw [← hkuv, Nat.mul_comm u.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt v.isLt,
          Nat.add_zero]
      have hv_mod : k % m₂ = v.val := by
        rw [← hkuv, Nat.mul_comm u.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      rw [hu_div, hv_mod]
      have hget : ∀ j < k, ((rawPairBadStep bad A B)^[k] []).getD j false =
          ((rawPairBadStep bad A B)^[m₁ * m₂] []).getD j false := fun j hj => by
        rw [getD_iterate_rawPairBadStep_lt bad A B j k hj,
          getD_iterate_rawPairBadStep_lt bad A B j (m₁ * m₂) (by omega)]
      have hAinf := hA_nd u.val u.isLt
      have hBinf := hB_nd v.val v.isLt
      -- Helper to simplify `NA.eval α u` and `NB.eval α v`.
      cases hstA : A.1.getD u.val (.inl false) with
      | inl a =>
        cases hstB : B.1.getD v.val (.inl false) with
        | inl b =>
          simp only [Sum.elim_inl]
          have heA : ∀ α, NA.eval α u = a := fun α => by
            rw [eval_rawBPToNodes_step, hstA]; rfl
          have heB : ∀ α, NB.eval α v = b := fun α => by
            rw [eval_rawBPToNodes_step, hstB]; rfl
          simp [heA, heB]
        | inr tB =>
          rcases tB with ⟨r₂, lo₂, hi₂⟩
          rw [hstB] at hBinf
          simp only [Sum.elim_inl, Sum.elim_inr]
          have hlo_lt : u.val * m₂ + lo₂ < k := by omega
          have hhi_lt : u.val * m₂ + hi₂ < k := by omega
          rw [hget _ hlo_lt, hget _ hhi_lt, Bool.or_eq_true,
            ih _ hlo_lt u ⟨lo₂, by omega⟩ rfl, ih _ hhi_lt u ⟨hi₂, by omega⟩ rfl]
          have heA : ∀ α, NA.eval α u = a := fun α => by
            rw [eval_rawBPToNodes_step, hstA]; rfl
          have heB : ∀ α, NB.eval α v = if α (order[r₂]'hBinf.1) then
              NB.eval α ⟨hi₂, by omega⟩ else NB.eval α ⟨lo₂, by omega⟩ := fun α => by
            rw [eval_rawBPToNodes_step, hstB]
            simp only [rawStepToStep, hBinf.2.1, hBinf.2.2.1, and_self, ↓reduceDIte,
              list_getD_eq_getElem _ _ hBinf.1]
            cases α (order[r₂]'hBinf.1) <;> rfl
          constructor
          · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
            · refine ⟨Function.update α (order[r₂]'hBinf.1) false, ?_⟩
              rw [heA, heB, Function.update_self]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have heq := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₂ + 1)
                (fun r hr hge => by
                  have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1 (by omega)
                  exact Function.update_of_ne hne false α)
                ⟨lo₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.1; omega)
              rw [heq]; simpa [heA] using hα
            · refine ⟨Function.update α (order[r₂]'hBinf.1) true, ?_⟩
              rw [heA, heB, Function.update_self]
              simp only [↓reduceIte]
              have heq := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₂ + 1)
                (fun r hr hge => by
                  have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1 (by omega)
                  exact Function.update_of_ne hne true α)
                ⟨hi₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.2; omega)
              rw [heq]; simpa [heA] using hα
          · rintro ⟨α, hα⟩
            rw [heA, heB] at hα
            cases hbit : α (order[r₂]'hBinf.1) with
            | false => left; refine ⟨α, ?_⟩; simpa [heA, hbit] using hα
            | true => right; refine ⟨α, ?_⟩; simpa [heA, hbit] using hα
      | inr tA =>
        rcases tA with ⟨r₁, lo₁, hi₁⟩
        rw [hstA] at hAinf
        have heA : ∀ α, NA.eval α u = if α (order[r₁]'hAinf.1) then
            NA.eval α ⟨hi₁, by omega⟩ else NA.eval α ⟨lo₁, by omega⟩ := fun α => by
          rw [eval_rawBPToNodes_step, hstA]
          simp only [rawStepToStep, hAinf.2.1, hAinf.2.2.1, and_self, ↓reduceDIte,
            list_getD_eq_getElem _ _ hAinf.1]
          cases α (order[r₁]'hAinf.1) <;> rfl
        cases hstB : B.1.getD v.val (.inl false) with
        | inl b =>
          simp only [Sum.elim_inl, Sum.elim_inr]
          have hlo_lt : lo₁ * m₂ + v.val < k := by
            have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.1
            rw [Nat.succ_mul] at this; omega
          have hhi_lt : hi₁ * m₂ + v.val < k := by
            have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.2.1
            rw [Nat.succ_mul] at this; omega
          rw [hget _ hlo_lt, hget _ hhi_lt, Bool.or_eq_true,
            ih _ hlo_lt ⟨lo₁, by omega⟩ v rfl, ih _ hhi_lt ⟨hi₁, by omega⟩ v rfl]
          have heB : ∀ α, NB.eval α v = b := fun α => by
            rw [eval_rawBPToNodes_step, hstB]; rfl
          constructor
          · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
            · refine ⟨Function.update α (order[r₁]'hAinf.1) false, ?_⟩
              rw [heA, heB, Function.update_self]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have heq := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                (fun r hr hge => by
                  have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                  exact Function.update_of_ne hne false α)
                ⟨lo₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.1; omega)
              rw [heq]; simpa [heB] using hα
            · refine ⟨Function.update α (order[r₁]'hAinf.1) true, ?_⟩
              rw [heA, heB, Function.update_self]
              simp only [↓reduceIte]
              have heq := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                (fun r hr hge => by
                  have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                  exact Function.update_of_ne hne true α)
                ⟨hi₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.2; omega)
              rw [heq]; simpa [heB] using hα
          · rintro ⟨α, hα⟩
            rw [heA, heB] at hα
            cases hbit : α (order[r₁]'hAinf.1) with
            | false => left; refine ⟨α, ?_⟩; simpa [heB, hbit] using hα
            | true => right; refine ⟨α, ?_⟩; simpa [heB, hbit] using hα
        | inr tB =>
          rcases tB with ⟨r₂, lo₂, hi₂⟩
          rw [hstB] at hBinf
          simp only [Sum.elim_inr]
          have heB : ∀ α, NB.eval α v = if α (order[r₂]'hBinf.1) then
              NB.eval α ⟨hi₂, by omega⟩ else NB.eval α ⟨lo₂, by omega⟩ := fun α => by
            rw [eval_rawBPToNodes_step, hstB]
            simp only [rawStepToStep, hBinf.2.1, hBinf.2.2.1, and_self, ↓reduceDIte,
              list_getD_eq_getElem _ _ hBinf.1]
            cases α (order[r₂]'hBinf.1) <;> rfl
          by_cases hreq : r₁ = r₂
          · simp only [hreq, beq_self_eq_true, ↓reduceIte]
            have hlo_lt : lo₁ * m₂ + lo₂ < k := by
              have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.1
              rw [Nat.succ_mul] at this; omega
            have hhi_lt : hi₁ * m₂ + hi₂ < k := by
              have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.2.1
              rw [Nat.succ_mul] at this; omega
            rw [hget _ hlo_lt, hget _ hhi_lt, Bool.or_eq_true,
              ih _ hlo_lt ⟨lo₁, by omega⟩ ⟨lo₂, by omega⟩ rfl,
              ih _ hhi_lt ⟨hi₁, by omega⟩ ⟨hi₂, by omega⟩ rfl]
            subst hreq
            constructor
            · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
              · refine ⟨Function.update α (order[r₁]'hAinf.1) false, ?_⟩
                rw [heA, heB, Function.update_self]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                  (fun r hr hge => by
                    have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                    exact Function.update_of_ne hne false α)
                  ⟨lo₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.1; omega)
                have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₁ + 1)
                  (fun r hr hge => by
                    have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                    exact Function.update_of_ne hne false α)
                  ⟨lo₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.1; omega)
                rw [heqA, heqB]; exact hα
              · refine ⟨Function.update α (order[r₁]'hAinf.1) true, ?_⟩
                rw [heA, heB, Function.update_self]
                simp only [↓reduceIte]
                have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                  (fun r hr hge => by
                    have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                    exact Function.update_of_ne hne true α)
                  ⟨hi₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.2; omega)
                have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₁ + 1)
                  (fun r hr hge => by
                    have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1 (by omega)
                    exact Function.update_of_ne hne true α)
                  ⟨hi₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.2; omega)
                rw [heqA, heqB]; exact hα
            · rintro ⟨α, hα⟩
              rw [heA, heB] at hα
              cases hbit : α (order[r₁]'hAinf.1) with
              | false => left; refine ⟨α, ?_⟩; simpa [hbit] using hα
              | true => right; refine ⟨α, ?_⟩; simpa [hbit] using hα
          · have hbeq : (r₁ == r₂) = false := beq_false_of_ne hreq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hrlt : r₁ < r₂
            · simp only [hrlt, ↓reduceIte]
              have hlo_lt : lo₁ * m₂ + v.val < k := by
                have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.1
                rw [Nat.succ_mul] at this; omega
              have hhi_lt : hi₁ * m₂ + v.val < k := by
                have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAinf.2.2.1
                rw [Nat.succ_mul] at this; omega
              rw [hget _ hlo_lt, hget _ hhi_lt, Bool.or_eq_true,
                ih _ hlo_lt ⟨lo₁, by omega⟩ v rfl, ih _ hhi_lt ⟨hi₁, by omega⟩ v rfl]
              constructor
              · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
                · refine ⟨Function.update α (order[r₁]'hAinf.1) false, ?_⟩
                  rw [heA, Function.update_self]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1
                        (by omega)
                      exact Function.update_of_ne hne false α)
                    ⟨lo₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.1; omega)
                  have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₁ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1
                        (by omega)
                      exact Function.update_of_ne hne false α)
                    v (by rw [hstB]; simp only [rawStepRank, Sum.elim_inr]; omega)
                  rw [heqA, heqB]; exact hα
                · refine ⟨Function.update α (order[r₁]'hAinf.1) true, ?_⟩
                  rw [heA, Function.update_self]
                  simp only [↓reduceIte]
                  have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₁ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1
                        (by omega)
                      exact Function.update_of_ne hne true α)
                    ⟨hi₁, by omega⟩ (by dsimp only; have := hAinf.2.2.2.2; omega)
                  have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₁ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₁]'hAinf.1 := hne_ord r r₁ hr hAinf.1
                        (by omega)
                      exact Function.update_of_ne hne true α)
                    v (by rw [hstB]; simp only [rawStepRank, Sum.elim_inr]; omega)
                  rw [heqA, heqB]; exact hα
              · rintro ⟨α, hα⟩
                rw [heA] at hα
                cases hbit : α (order[r₁]'hAinf.1) with
                | false => left; refine ⟨α, ?_⟩; simpa [hbit] using hα
                | true => right; refine ⟨α, ?_⟩; simpa [hbit] using hα
            · simp only [hrlt, ↓reduceIte]
              have hlo_lt : u.val * m₂ + lo₂ < k := by omega
              have hhi_lt : u.val * m₂ + hi₂ < k := by omega
              rw [hget _ hlo_lt, hget _ hhi_lt, Bool.or_eq_true,
                ih _ hlo_lt u ⟨lo₂, by omega⟩ rfl, ih _ hhi_lt u ⟨hi₂, by omega⟩ rfl]
              constructor
              · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
                · refine ⟨Function.update α (order[r₂]'hBinf.1) false, ?_⟩
                  rw [heB, Function.update_self]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₂ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1
                        (by omega)
                      exact Function.update_of_ne hne false α)
                    u (by rw [hstA]; simp only [rawStepRank, Sum.elim_inr]; omega)
                  have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₂ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1
                        (by omega)
                      exact Function.update_of_ne hne false α)
                    ⟨lo₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.1; omega)
                  rw [heqA, heqB]; exact hα
                · refine ⟨Function.update α (order[r₂]'hBinf.1) true, ?_⟩
                  rw [heB, Function.update_self]
                  simp only [↓reduceIte]
                  have heqA := eval_rawBPToNodes_eq_of_rank_lt hA_nd (r₀ := r₂ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1
                        (by omega)
                      exact Function.update_of_ne hne true α)
                    u (by rw [hstA]; simp only [rawStepRank, Sum.elim_inr]; omega)
                  have heqB := eval_rawBPToNodes_eq_of_rank_lt hB_nd (r₀ := r₂ + 1)
                    (fun r hr hge => by
                      have hne : order[r]'hr ≠ order[r₂]'hBinf.1 := hne_ord r r₂ hr hBinf.1
                        (by omega)
                      exact Function.update_of_ne hne true α)
                    ⟨hi₂, by omega⟩ (by dsimp only; have := hBinf.2.2.2.2; omega)
                  rw [heqA, heqB]; exact hα
              · rintro ⟨α, hα⟩
                rw [heB] at hα
                cases hbit : α (order[r₂]'hBinf.1) with
                | false => left; refine ⟨α, ?_⟩; simpa [hbit] using hα
                | true => right; refine ⟨α, ?_⟩; simpa [hbit] using hα
  have hA_ev : ∀ α, (rawBPToBP order A).eval α = NA.eval α ⟨A.2, hA_st⟩ := fun α => by
    rw [BranchingProgram.eval, rawBPToBP, dite_eq_left_of_eq_true (eq_true hA_st)]
  have hB_ev : ∀ α, (rawBPToBP order B).eval α = NB.eval α ⟨B.2, hB_st⟩ := fun α => by
    rw [BranchingProgram.eval, rawBPToBP, dite_eq_left_of_eq_true (eq_true hB_st)]
  unfold rawPairBad
  simp only [hA_ev, hB_ev]
  exact hdp (A.2 * m₂ + B.2) ⟨A.2, hA_st⟩ ⟨B.2, hB_st⟩ rfl

/-- Polynomial-time conjunction product OBDD of two valid `RawBP`s. -/
@[expose] def rawProdBP (A B : RawBP) : RawBP :=
  let m₁ := A.1.length
  let m₂ := B.1.length
  let nodes := (List.range (m₁ * m₂)).map fun idx =>
    let u := idx / m₂
    let v := idx % m₂
    let stA := A.1.getD u (.inl false)
    let stB := B.1.getD v (.inl false)
    stA.elim
      (fun a => stB.elim
        (fun b => Sum.inl (a && b))
        (fun tB => Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)))
      (fun tA => stB.elim
        (fun _ => Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v))
        (fun tB =>
          if tA.1 == tB.1 then
            Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
          else if tA.1 < tB.1 then
            Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v)
          else
            Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)))
  (nodes, A.2 * m₂ + B.2)

theorem rawProdBP_eq (A B : RawBP) :
    rawProdBP A B =
      let m₁ := A.1.length
      let m₂ := B.1.length
      ((List.range (m₁ * m₂)).map fun idx =>
        let u := idx / m₂
        let v := idx % m₂
        let stA := A.1.getD u (.inl false)
        let stB := B.1.getD v (.inl false)
        stA.elim
          (fun a => stB.elim
            (fun b => Sum.inl (a && b))
            (fun tB => Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)))
          (fun tA => stB.elim
            (fun _ => Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v))
            (fun tB =>
              if tA.1 == tB.1 then
                Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
              else if tA.1 < tB.1 then
                Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v)
              else
                Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2))),
        A.2 * m₂ + B.2) := rfl

@[simp] theorem rawProdBP_fst_length (A B : RawBP) :
    (rawProdBP A B).1.length = A.1.length * B.1.length := by
  simp [rawProdBP]

theorem rawBPValid_rawProdBP {numVars : ℕ} {A B : RawBP}
    (hA : rawBPValid numVars A = true) (hB : rawBPValid numVars B = true) :
    rawBPValid numVars (rawProdBP A B) = true := by
  obtain ⟨hA_st, hA_nd⟩ := rawBPValid_node_info hA
  obtain ⟨hB_st, hB_nd⟩ := rawBPValid_node_info hB
  set m₁ := A.1.length
  set m₂ := B.1.length
  have hm₂ : 0 < m₂ := by omega
  have hst : A.2 * m₂ + B.2 < m₁ * m₂ := by
    have h1 : (A.2 + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ hA_st
    rw [Nat.succ_mul] at h1; omega
  have hrank_at : ∀ idx < m₁ * m₂,
      rawStepRank numVars ((rawProdBP A B).1.getD idx (.inl false)) =
        min (rawStepRank numVars (A.1.getD (idx / m₂) (.inl false)))
            (rawStepRank numVars (B.1.getD (idx % m₂) (.inl false))) := by
    intro idx hidx
    have hlen : (rawProdBP A B).1.length = m₁ * m₂ := by simp [rawProdBP, m₁, m₂]
    rw [list_getD_eq_getElem _ _ (by omega)]
    simp only [rawProdBP, List.getElem_map, List.getElem_range]
    have hu : idx / m₂ < m₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hv : idx % m₂ < m₂ := Nat.mod_lt _ hm₂
    have hAi := hA_nd (idx / m₂) hu
    have hBi := hB_nd (idx % m₂) hv
    cases h1 : A.1.getD (idx / m₂) (.inl false) with
    | inl a =>
      cases h2 : B.1.getD (idx % m₂) (.inl false) with
      | inl b => simp [rawStepRank]
      | inr tB =>
        rcases tB with ⟨r₂, lo₂, hi₂⟩
        rw [h2] at hBi
        simp only [Sum.elim_inl, Sum.elim_inr, rawStepRank]
        omega
    | inr tA =>
      rcases tA with ⟨r₁, lo₁, hi₁⟩
      rw [h1] at hAi
      cases h2 : B.1.getD (idx % m₂) (.inl false) with
      | inl b =>
        simp only [Sum.elim_inl, Sum.elim_inr, rawStepRank]
        omega
      | inr tB =>
        rcases tB with ⟨r₂, lo₂, hi₂⟩
        rw [h2] at hBi
        simp only [Sum.elim_inr]
        by_cases heq : r₁ = r₂
        · simp [heq, rawStepRank]
        · have hbeq : (r₁ == r₂) = false := beq_false_of_ne heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : r₁ < r₂
          · simp only [hlt, ↓reduceIte, rawStepRank, Sum.elim_inr]; omega
          · simp only [hlt, ↓reduceIte, rawStepRank, Sum.elim_inr]; omega
  simp only [rawBPValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by simp [rawProdBP, m₁, m₂, hst], fun ⟨st, idx⟩ hmem => ?_⟩
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  have hlen : (rawProdBP A B).1.length = m₁ * m₂ := by simp [rawProdBP, m₁, m₂]
  have hidx : idx < m₁ * m₂ := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
  have hst_eq : (rawProdBP A B).1[idx]'(by omega) = st := by
    rw [List.getElem?_eq_getElem (by omega)] at hmem
    exact Option.some.inj hmem
  have hst_val : st =
      (A.1.getD (idx / m₂) (.inl false)).elim
        (fun a => (B.1.getD (idx % m₂) (.inl false)).elim
          (fun b => Sum.inl (a && b))
          (fun tB => Sum.inr (tB.1, (idx / m₂) * m₂ + tB.2.1, (idx / m₂) * m₂ + tB.2.2)))
        (fun tA => (B.1.getD (idx % m₂) (.inl false)).elim
          (fun _ => Sum.inr (tA.1, tA.2.1 * m₂ + (idx % m₂), tA.2.2 * m₂ + (idx % m₂)))
          (fun tB =>
            if tA.1 == tB.1 then
              Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
            else if tA.1 < tB.1 then
              Sum.inr (tA.1, tA.2.1 * m₂ + (idx % m₂), tA.2.2 * m₂ + (idx % m₂))
            else
              Sum.inr (tB.1, (idx / m₂) * m₂ + tB.2.1, (idx / m₂) * m₂ + tB.2.2))) := by
    rw [← hst_eq]; simp [rawProdBP, m₂]
  rw [hst_val]
  set u := idx / m₂
  set v := idx % m₂
  have hu : u < m₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hv : v < m₂ := Nat.mod_lt _ hm₂
  have hkuv : u * m₂ + v = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx m₂
  have hAi := hA_nd u hu
  have hBi := hB_nd v hv
  have hpair_lt : ∀ a b, a < m₁ → b < m₂ → a * m₂ + b < m₁ * m₂ := fun a b ha hb => by
    have h1 : (a + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ ha
    rw [Nat.succ_mul] at h1; omega
  have hdiv_mod : ∀ a b, b < m₂ → (a * m₂ + b) / m₂ = a ∧ (a * m₂ + b) % m₂ = b := fun a b hb =>
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hm₂, Nat.div_eq_of_lt hb, Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  cases h1 : A.1.getD u (.inl false) with
  | inl a =>
    cases h2 : B.1.getD v (.inl false) with
    | inl b => simp
    | inr tB =>
      rcases tB with ⟨r₂, lo₂, hi₂⟩
      rw [h2] at hBi
      simp only [Sum.elim_inl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
      have hlo := hrank_at (u * m₂ + lo₂) (hpair_lt u lo₂ hu (by omega))
      have hhi := hrank_at (u * m₂ + hi₂) (hpair_lt u hi₂ hu (by omega))
      obtain ⟨hd1, hm1⟩ := hdiv_mod u lo₂ (by omega)
      obtain ⟨hd2, hm2'⟩ := hdiv_mod u hi₂ (by omega)
      rw [hd1, hm1, h1] at hlo
      rw [hd2, hm2', h1] at hhi
      simp only [rawStepRank, Sum.elim_inl] at hlo hhi
      rcases hBi with ⟨hB1, hB2, hB3, hB4, hB5⟩
      simp only [rawStepRank] at *; rw [hlo, hhi]
      exact ⟨⟨⟨⟨hB1, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  | inr tA =>
    rcases tA with ⟨r₁, lo₁, hi₁⟩
    rw [h1] at hAi
    cases h2 : B.1.getD v (.inl false) with
    | inl b =>
      simp only [Sum.elim_inl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
      have hlo := hrank_at (lo₁ * m₂ + v) (hpair_lt lo₁ v (by omega) hv)
      have hhi := hrank_at (hi₁ * m₂ + v) (hpair_lt hi₁ v (by omega) hv)
      obtain ⟨hd1, hm1⟩ := hdiv_mod lo₁ v hv
      obtain ⟨hd2, hm2'⟩ := hdiv_mod hi₁ v hv
      rw [hd1, hm1, h2] at hlo
      rw [hd2, hm2', h2] at hhi
      simp only [rawStepRank, Sum.elim_inl] at hlo hhi
      have hlt1 : lo₁ * m₂ + v < idx := by
        have : (lo₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
        rw [Nat.succ_mul] at this; omega
      have hlt2 : hi₁ * m₂ + v < idx := by
        have : (hi₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
        rw [Nat.succ_mul] at this; omega
      rcases hAi with ⟨hA1, _, _, hA4, hA5⟩
      simp only [rawStepRank] at *; rw [hlo, hhi]
      exact ⟨⟨⟨⟨hA1, hlt1⟩, hlt2⟩, by omega⟩, by omega⟩
    | inr tB =>
      rcases tB with ⟨r₂, lo₂, hi₂⟩
      rw [h2] at hBi
      simp only [Sum.elim_inr]
      by_cases heq : r₁ = r₂
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Sum.elim_inr, Bool.and_eq_true,
          decide_eq_true_eq]
        have hlo := hrank_at (lo₁ * m₂ + lo₂) (hpair_lt lo₁ lo₂ (by omega) (by omega))
        have hhi := hrank_at (hi₁ * m₂ + hi₂) (hpair_lt hi₁ hi₂ (by omega) (by omega))
        obtain ⟨hd1, hm1⟩ := hdiv_mod lo₁ lo₂ (by omega)
        obtain ⟨hd2, hm2'⟩ := hdiv_mod hi₁ hi₂ (by omega)
        rw [hd1, hm1] at hlo; rw [hd2, hm2'] at hhi
        have hlt1 : lo₁ * m₂ + lo₂ < idx := by
          have : (lo₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
          rw [Nat.succ_mul] at this; omega
        have hlt2 : hi₁ * m₂ + hi₂ < idx := by
          have : (hi₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
          rw [Nat.succ_mul] at this; omega
        rcases hAi with ⟨hA1, _, _, hA4, hA5⟩
        rcases hBi with ⟨_, _, _, hB4, hB5⟩
        simp only [rawStepRank] at *; rw [hlo, hhi]
        exact ⟨⟨⟨⟨by omega, hlt1⟩, hlt2⟩, by omega⟩, by omega⟩
      · have hbeq : (r₁ == r₂) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : r₁ < r₂
        · simp only [hlt, ↓reduceIte, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
          have hlo := hrank_at (lo₁ * m₂ + v) (hpair_lt lo₁ v (by omega) hv)
          have hhi := hrank_at (hi₁ * m₂ + v) (hpair_lt hi₁ v (by omega) hv)
          obtain ⟨hd1, hm1⟩ := hdiv_mod lo₁ v hv
          obtain ⟨hd2, hm2'⟩ := hdiv_mod hi₁ v hv
          rw [hd1, hm1, h2] at hlo; rw [hd2, hm2', h2] at hhi
          simp only [rawStepRank, Sum.elim_inr] at hlo hhi
          have hlt1 : lo₁ * m₂ + v < idx := by
            have : (lo₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
            rw [Nat.succ_mul] at this; omega
          have hlt2 : hi₁ * m₂ + v < idx := by
            have : (hi₁ + 1) * m₂ ≤ u * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
            rw [Nat.succ_mul] at this; omega
          rcases hAi with ⟨hA1, _, _, hA4, hA5⟩
          simp only [rawStepRank] at *; rw [hlo, hhi]
          exact ⟨⟨⟨⟨hA1, hlt1⟩, hlt2⟩, by omega⟩, by omega⟩
        · simp only [hlt, ↓reduceIte, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
          have hlo := hrank_at (u * m₂ + lo₂) (hpair_lt u lo₂ hu (by omega))
          have hhi := hrank_at (u * m₂ + hi₂) (hpair_lt u hi₂ hu (by omega))
          obtain ⟨hd1, hm1⟩ := hdiv_mod u lo₂ (by omega)
          obtain ⟨hd2, hm2'⟩ := hdiv_mod u hi₂ (by omega)
          rw [hd1, hm1, h1] at hlo; rw [hd2, hm2', h1] at hhi
          simp only [rawStepRank, Sum.elim_inr] at hlo hhi
          rcases hBi with ⟨hB1, hB2, hB3, hB4, hB5⟩
          simp only [rawStepRank] at *; rw [hlo, hhi]
          exact ⟨⟨⟨⟨hB1, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem eval_rawProdBP {order : List ℕ} {A B : RawBP}
    (hA : rawBPValid order.length A = true) (hB : rawBPValid order.length B = true)
    (α : ℕ → Bool) :
    (rawBPToBP order (rawProdBP A B)).eval α =
      ((rawBPToBP order A).eval α && (rawBPToBP order B).eval α) := by
  obtain ⟨hA_st, hA_nd⟩ := rawBPValid_node_info hA
  obtain ⟨hB_st, hB_nd⟩ := rawBPValid_node_info hB
  set m₁ := A.1.length
  set m₂ := B.1.length
  have hm₂ : 0 < m₂ := by omega
  have hst : A.2 * m₂ + B.2 < m₁ * m₂ := by
    have h1 : (A.2 + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ hA_st
    rw [Nat.succ_mul] at h1; omega
  have hlen : (rawProdBP A B).1.length = m₁ * m₂ := by simp [rawProdBP, m₁, m₂]
  have haux : ∀ (k : ℕ) (u : Fin m₁) (v : Fin m₂) (hk : u.val * m₂ + v.val = k),
      (rawBPToNodes order (rawProdBP A B).1 (rawProdBP A B).1.length).eval α
        ⟨k, by
          have h1 : (u.val + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ u.isLt
          rw [Nat.succ_mul] at h1; have := v.isLt; omega⟩ =
        ((rawBPToNodes order A.1 m₁).eval α u && (rawBPToNodes order B.1 m₂).eval α v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u v hkuv
      have hk_lt : k < m₁ * m₂ := by
        have h1 : (u.val + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ u.isLt
        rw [Nat.succ_mul] at h1; omega
      rw [eval_rawBPToNodes_step]
      have hget_prod : (rawProdBP A B).1.getD k (.inl false) =
          (A.1.getD (k / m₂) (.inl false)).elim
            (fun a => (B.1.getD (k % m₂) (.inl false)).elim
              (fun b => Sum.inl (a && b))
              (fun tB => Sum.inr (tB.1, (k / m₂) * m₂ + tB.2.1, (k / m₂) * m₂ + tB.2.2)))
            (fun tA => (B.1.getD (k % m₂) (.inl false)).elim
              (fun _ => Sum.inr (tA.1, tA.2.1 * m₂ + (k % m₂), tA.2.2 * m₂ + (k % m₂)))
              (fun tB =>
                if tA.1 == tB.1 then
                  Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
                else if tA.1 < tB.1 then
                  Sum.inr (tA.1, tA.2.1 * m₂ + (k % m₂), tA.2.2 * m₂ + (k % m₂))
                else
                  Sum.inr (tB.1, (k / m₂) * m₂ + tB.2.1, (k / m₂) * m₂ + tB.2.2))) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp [rawProdBP, m₂]
      rw [hget_prod]
      have hu_div : k / m₂ = u.val := by
        rw [← hkuv, Nat.mul_comm u.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt v.isLt,
          Nat.add_zero]
      have hv_mod : k % m₂ = v.val := by
        rw [← hkuv, Nat.mul_comm u.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      rw [hu_div, hv_mod]
      have hAi := hA_nd u.val u.isLt
      have hBi := hB_nd v.val v.isLt
      rw [eval_rawBPToNodes_step order A.1 m₁ u α, eval_rawBPToNodes_step order B.1 m₂ v α]
      cases h1 : A.1.getD u.val (.inl false) with
      | inl a =>
        cases h2 : B.1.getD v.val (.inl false) with
        | inl b => rfl
        | inr tB =>
          rcases tB with ⟨r₂, lo₂, hi₂⟩
          rw [h2] at hBi
          simp only [Sum.elim_inl, Sum.elim_inr, rawStepToStep, hBi.2.1, hBi.2.2.1, and_self,
            ↓reduceDIte]
          have hlo : u.val * m₂ + lo₂ < k := by omega
          have hhi : u.val * m₂ + hi₂ < k := by omega
          simp only [hlo, hhi, and_self, ↓reduceDIte]
          cases α (order.getD r₂ 0) with
          | false =>
            have hrec := ih _ hlo u ⟨lo₂, by omega⟩ rfl
            rw [eval_rawBPToNodes_step order A.1 m₁ u α, h1] at hrec
            exact hrec
          | true =>
            have hrec := ih _ hhi u ⟨hi₂, by omega⟩ rfl
            rw [eval_rawBPToNodes_step order A.1 m₁ u α, h1] at hrec
            exact hrec
      | inr tA =>
        rcases tA with ⟨r₁, lo₁, hi₁⟩
        rw [h1] at hAi
        cases h2 : B.1.getD v.val (.inl false) with
        | inl b =>
          simp only [Sum.elim_inl, Sum.elim_inr, rawStepToStep, hAi.2.1, hAi.2.2.1, and_self,
            ↓reduceDIte]
          have hlo : lo₁ * m₂ + v.val < k := by
            have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
            rw [Nat.succ_mul] at this; omega
          have hhi : hi₁ * m₂ + v.val < k := by
            have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
            rw [Nat.succ_mul] at this; omega
          simp only [hlo, hhi, and_self, ↓reduceDIte]
          cases α (order.getD r₁ 0) with
          | false =>
            have hrec := ih _ hlo ⟨lo₁, by omega⟩ v rfl
            rw [eval_rawBPToNodes_step order B.1 m₂ v α, h2] at hrec
            exact hrec
          | true =>
            have hrec := ih _ hhi ⟨hi₁, by omega⟩ v rfl
            rw [eval_rawBPToNodes_step order B.1 m₂ v α, h2] at hrec
            exact hrec
        | inr tB =>
          rcases tB with ⟨r₂, lo₂, hi₂⟩
          rw [h2] at hBi
          simp only [Sum.elim_inr]
          by_cases heq : r₁ = r₂
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, rawStepToStep, hAi.2.1, hAi.2.2.1,
              hBi.2.1, hBi.2.2.1, and_self, ↓reduceDIte]
            have hlo : lo₁ * m₂ + lo₂ < k := by
              have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
              rw [Nat.succ_mul] at this; omega
            have hhi : hi₁ * m₂ + hi₂ < k := by
              have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
              rw [Nat.succ_mul] at this; omega
            simp only [hlo, hhi, and_self, ↓reduceDIte]
            cases α (order.getD r₁ 0) with
            | false => exact ih _ hlo ⟨lo₁, by omega⟩ ⟨lo₂, by omega⟩ rfl
            | true => exact ih _ hhi ⟨hi₁, by omega⟩ ⟨hi₂, by omega⟩ rfl
          · have hbeq : (r₁ == r₂) = false := beq_false_of_ne heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : r₁ < r₂
            · simp only [hlt, ↓reduceIte, rawStepToStep, hAi.2.1, hAi.2.2.1, and_self, ↓reduceDIte]
              have hlo : lo₁ * m₂ + v.val < k := by
                have : (lo₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.1
                rw [Nat.succ_mul] at this; omega
              have hhi : hi₁ * m₂ + v.val < k := by
                have : (hi₁ + 1) * m₂ ≤ u.val * m₂ := Nat.mul_le_mul_right m₂ hAi.2.2.1
                rw [Nat.succ_mul] at this; omega
              simp only [hlo, hhi, and_self, ↓reduceDIte]
              cases α (order.getD r₁ 0) with
              | false =>
                have hrec := ih _ hlo ⟨lo₁, by omega⟩ v rfl
                rw [eval_rawBPToNodes_step order B.1 m₂ v α, h2] at hrec
                exact hrec
              | true =>
                have hrec := ih _ hhi ⟨hi₁, by omega⟩ v rfl
                rw [eval_rawBPToNodes_step order B.1 m₂ v α, h2] at hrec
                exact hrec
            · simp only [hlt, ↓reduceIte, rawStepToStep, hBi.2.1, hBi.2.2.1, and_self, ↓reduceDIte]
              have hlo : u.val * m₂ + lo₂ < k := by omega
              have hhi : u.val * m₂ + hi₂ < k := by omega
              simp only [hlo, hhi, and_self, ↓reduceDIte]
              cases α (order.getD r₂ 0) with
              | false =>
                have hrec := ih _ hlo u ⟨lo₂, by omega⟩ rfl
                rw [eval_rawBPToNodes_step order A.1 m₁ u α, h1] at hrec
                exact hrec
              | true =>
                have hrec := ih _ hhi u ⟨hi₂, by omega⟩ rfl
                rw [eval_rawBPToNodes_step order A.1 m₁ u α, h1] at hrec
                exact hrec
  have hst' : (rawProdBP A B).2 < (rawProdBP A B).1.length := by
    simp [rawProdBP, m₁, m₂, hst]
  rw [BranchingProgram.eval, BranchingProgram.eval, BranchingProgram.eval,
    rawBPToBP, dite_eq_left_of_eq_true (eq_true hst'),
    rawBPToBP, dite_eq_left_of_eq_true (eq_true hA_st),
    rawBPToBP, dite_eq_left_of_eq_true (eq_true hB_st)]
  exact haux (A.2 * m₂ + B.2) ⟨A.2, hA_st⟩ ⟨B.2, hB_st⟩ rfl


/-! ### Part 4: Direct OBDD Construction for Any Clause (`rawClauseOBDD`) -/

/-- Build a valid `RawBP` for a clause `c` under variable ordering `order` (assuming every
variable of `c` lies in `order`), of size `order.length + 2`. -/
@[expose] def rawClauseOBDD (order : List ℕ) (c : Clause ℕ) : RawBP :=
  let k := order.length
  let branchNodes := (List.range k).map fun j =>
    let r := k - 1 - j
    let v := order.getD r 0
    let prev := if j = 0 then 0 else 1 + j
    let lo := if (v, false) ∈ c then 1 else prev
    let hi := if (v, true) ∈ c then 1 else prev
    Sum.inr (r, lo, hi)
  (.inl false :: .inl true :: branchNodes, if k = 0 then 0 else 1 + k)

theorem length_rawClauseOBDD (order : List ℕ) (c : Clause ℕ) :
    (rawClauseOBDD order c).1.length = order.length + 2 := by
  simp [rawClauseOBDD]

theorem rawBPValid_rawClauseOBDD (order : List ℕ) (c : Clause ℕ) :
    rawBPValid order.length (rawClauseOBDD order c) = true := by
  set k := order.length
  have hlen : (rawClauseOBDD order c).1.length = k + 2 := length_rawClauseOBDD order c
  simp only [rawBPValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by rw [hlen]; dsimp only [rawClauseOBDD]; split_ifs <;> omega, fun ⟨st, idx⟩ hmem => ?_⟩
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  have hidx : idx < k + 2 := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
  have hst_eq : (rawClauseOBDD order c).1[idx]'(by omega) = st := by
    rw [List.getElem?_eq_getElem (by omega)] at hmem
    exact Option.some.inj hmem
  rcases idx with _ | _ | j
  · have : st = .inl false := by rw [← hst_eq]; rfl
    simp [this]
  · have : st = .inl true := by rw [← hst_eq]; rfl
    simp [this]
  · have hj : j < k := by omega
    have hst_j : st = Sum.inr (k - 1 - j,
        if (order.getD (k - 1 - j) 0, false) ∈ c then 1 else if j = 0 then 0 else 1 + j,
        if (order.getD (k - 1 - j) 0, true) ∈ c then 1 else if j = 0 then 0 else 1 + j) := by
      rw [← hst_eq]
      simp [rawClauseOBDD, k]
    rw [hst_j]
    simp only [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
    have hrank_idx : ∀ p : ℕ, p = 0 ∨ p = 1 ∨ (∃ j' < j, p = j' + 2) →
        k - 1 - j < rawStepRank k ((rawClauseOBDD order c).1.getD p (.inl false)) := by
      intro p hp
      rcases hp with rfl | rfl | ⟨j', hj', rfl⟩
      · simp [rawClauseOBDD, rawStepRank]; omega
      · simp [rawClauseOBDD, rawStepRank]; omega
      · rw [list_getD_eq_getElem _ _ (by rw [hlen]; omega)]
        simp only [rawClauseOBDD, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          rawStepRank, Sum.elim_inr]
        omega
    have hlo_lt : (if (order.getD (k - 1 - j) 0, false) ∈ c then 1 else
        if j = 0 then 0 else 1 + j) < j + 2 := by split_ifs <;> omega
    have hhi_lt : (if (order.getD (k - 1 - j) 0, true) ∈ c then 1 else
        if j = 0 then 0 else 1 + j) < j + 2 := by split_ifs <;> omega
    have hlo_rk : k - 1 - j < rawStepRank k ((rawClauseOBDD order c).1.getD
        (if (order.getD (k - 1 - j) 0, false) ∈ c then 1 else if j = 0 then 0 else 1 + j)
        (.inl false)) := by
      split_ifs
      · exact hrank_idx 1 (Or.inr (Or.inl rfl))
      · exact hrank_idx 0 (Or.inl rfl)
      · exact hrank_idx (1 + j) (Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩))
    have hhi_rk : k - 1 - j < rawStepRank k ((rawClauseOBDD order c).1.getD
        (if (order.getD (k - 1 - j) 0, true) ∈ c then 1 else if j = 0 then 0 else 1 + j)
        (.inl false)) := by
      split_ifs
      · exact hrank_idx 1 (Or.inr (Or.inl rfl))
      · exact hrank_idx 0 (Or.inl rfl)
      · exact hrank_idx (1 + j) (Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩))
    exact ⟨⟨⟨⟨by omega, hlo_lt⟩, hhi_lt⟩, hlo_rk⟩, hhi_rk⟩

theorem eval_rawClauseOBDD {order : List ℕ} {c : Clause ℕ}
    (hvars : ∀ l ∈ c, l.1 ∈ order) (α : ℕ → Bool) :
    (rawBPToBP order (rawClauseOBDD order c)).eval α = c.eval α := by
  set k := order.length
  have hlen : (rawClauseOBDD order c).1.length = k + 2 := length_rawClauseOBDD order c
  set N := rawBPToNodes order (rawClauseOBDD order c).1 (rawClauseOBDD order c).1.length
  have h0 : N.eval α ⟨0, by omega⟩ = false := by
    rw [eval_rawBPToNodes_step]; simp [rawClauseOBDD, rawStepToStep]
  have h1 : N.eval α ⟨1, by omega⟩ = true := by
    rw [eval_rawBPToNodes_step]; simp [rawClauseOBDD, rawStepToStep]
  have hstep : ∀ (j : ℕ) (hj : j < k), N.eval α ⟨j + 2, by omega⟩ = true ↔
      ∃ (r : ℕ) (hr : r < k), k - 1 - j ≤ r ∧ (order[r]'hr, α (order[r]'hr)) ∈ c := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [eval_rawBPToNodes_step]
      have hget : (rawClauseOBDD order c).1.getD 2 (.inl false) =
          Sum.inr (k - 1,
            if (order.getD (k - 1) 0, false) ∈ c then 1 else 0,
            if (order.getD (k - 1) 0, true) ∈ c then 1 else 0) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp [rawClauseOBDD, k]
      rw [hget]
      simp only [rawStepToStep]
      have hlt1 : (if (order.getD (k - 1) 0, false) ∈ c then 1 else 0) < 2 := by
        split_ifs <;> omega
      have hlt2 : (if (order.getD (k - 1) 0, true) ∈ c then 1 else 0) < 2 := by
        split_ifs <;> omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨hlt1, hlt2⟩)]
      have hord : order.getD (k - 1) 0 = order[k - 1]'(by omega) :=
        list_getD_eq_getElem _ _ (by omega)
      simp only [hord]
      cases hv : α (order[k - 1]'(by omega)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hm : (order[k - 1]'(by omega), false) ∈ c
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1, by omega⟩ = true ↔ _
          rw [h1]
          exact ⟨fun _ => ⟨k - 1, by omega, by omega, by rwa [hv]⟩, fun _ => rfl⟩
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨0, by omega⟩ = true ↔ _
          rw [h0]
          constructor
          · intro hc; cases hc
          · rintro ⟨r, h2', h1', hmem⟩
            have hr : r = k - 1 := by omega
            subst hr; rw [hv] at hmem; exact (hm hmem).elim
      | true =>
        simp only [↓reduceIte]
        by_cases hm : (order[k - 1]'(by omega), true) ∈ c
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1, by omega⟩ = true ↔ _
          rw [h1]
          exact ⟨fun _ => ⟨k - 1, by omega, by omega, by rwa [hv]⟩, fun _ => rfl⟩
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨0, by omega⟩ = true ↔ _
          rw [h0]
          constructor
          · intro hc; cases hc
          · rintro ⟨r, h2', h1', hmem⟩
            have hr : r = k - 1 := by omega
            subst hr; rw [hv] at hmem; exact (hm hmem).elim
    | succ j ih =>
      intro hj
      rw [eval_rawBPToNodes_step]
      have hget : (rawClauseOBDD order c).1.getD (j + 1 + 2) (.inl false) =
          Sum.inr (k - 1 - (j + 1),
            if (order.getD (k - 1 - (j + 1)) 0, false) ∈ c then 1 else 1 + (j + 1),
            if (order.getD (k - 1 - (j + 1)) 0, true) ∈ c then 1 else 1 + (j + 1)) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp [rawClauseOBDD, k]
      rw [hget]
      simp only [rawStepToStep]
      have hlt1 : (if (order.getD (k - 1 - (j + 1)) 0, false) ∈ c then 1 else 1 + (j + 1)) <
          j + 1 + 2 := by split_ifs <;> omega
      have hlt2 : (if (order.getD (k - 1 - (j + 1)) 0, true) ∈ c then 1 else 1 + (j + 1)) <
          j + 1 + 2 := by split_ifs <;> omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨hlt1, hlt2⟩)]
      have hord : order.getD (k - 1 - (j + 1)) 0 = order[k - 1 - (j + 1)]'(by omega) :=
        list_getD_eq_getElem _ _ (by omega)
      simp only [hord]
      cases hv : α (order[k - 1 - (j + 1)]'(by omega)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hm : (order[k - 1 - (j + 1)]'(by omega), false) ∈ c
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1, by omega⟩ = true ↔ _
          rw [h1]
          exact ⟨fun _ => ⟨k - 1 - (j + 1), by omega, by omega, by rwa [hv]⟩, fun _ => rfl⟩
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1 + (j + 1), by omega⟩ = true ↔ _
          have hfin : (⟨1 + (j + 1), by omega⟩ : Fin (rawClauseOBDD order c).1.length) =
              ⟨j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, ih (by omega)]
          constructor
          · rintro ⟨r, h2', h1', hmem⟩; exact ⟨r, h2', by omega, hmem⟩
          · rintro ⟨r, h2', h1', hmem⟩
            by_cases hreq : r = k - 1 - (j + 1)
            · subst hreq; rw [hv] at hmem; exact (hm hmem).elim
            · exact ⟨r, h2', by omega, hmem⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hm : (order[k - 1 - (j + 1)]'(by omega), true) ∈ c
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1, by omega⟩ = true ↔ _
          rw [h1]
          exact ⟨fun _ => ⟨k - 1 - (j + 1), by omega, by omega, by rwa [hv]⟩, fun _ => rfl⟩
        · simp only [hm, ↓reduceIte]
          change N.eval α ⟨1 + (j + 1), by omega⟩ = true ↔ _
          have hfin : (⟨1 + (j + 1), by omega⟩ : Fin (rawClauseOBDD order c).1.length) =
              ⟨j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, ih (by omega)]
          constructor
          · rintro ⟨r, h2', h1', hmem⟩; exact ⟨r, h2', by omega, hmem⟩
          · rintro ⟨r, h2', h1', hmem⟩
            by_cases hreq : r = k - 1 - (j + 1)
            · subst hreq; rw [hv] at hmem; exact (hm hmem).elim
            · exact ⟨r, h2', by omega, hmem⟩
  apply Bool.eq_iff_iff.2
  rw [Clause.eval_eq_true_iff]
  by_cases hk0 : k = 0
  · have hst0 : (rawClauseOBDD order c).2 = 0 := by simp [rawClauseOBDD, k, hk0]
    have hlt0 : (rawClauseOBDD order c).2 < (rawClauseOBDD order c).1.length := by omega
    rw [BranchingProgram.eval, rawBPToBP, dite_eq_left_of_eq_true (eq_true hlt0)]
    have hfin0 : (⟨(rawClauseOBDD order c).2, hlt0⟩ : Fin (rawClauseOBDD order c).1.length) =
        ⟨0, by omega⟩ := Fin.ext hst0
    change N.eval α ⟨(rawClauseOBDD order c).2, hlt0⟩ = true ↔ _
    rw [hfin0, h0]
    constructor
    · intro h; cases h
    · rintro ⟨l, hlc, _⟩
      have := hvars l hlc
      rw [List.eq_nil_of_length_eq_zero hk0] at this
      exact (List.not_mem_nil this).elim
  · have hst_eq : (rawClauseOBDD order c).2 = 1 + k := by simp [rawClauseOBDD, k, hk0]
    have hlt1 : (rawClauseOBDD order c).2 < (rawClauseOBDD order c).1.length := by omega
    rw [BranchingProgram.eval, rawBPToBP, dite_eq_left_of_eq_true (eq_true hlt1)]
    have hfin : (⟨(rawClauseOBDD order c).2, hlt1⟩ : Fin (rawClauseOBDD order c).1.length) =
        ⟨(k - 1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    change N.eval α ⟨(rawClauseOBDD order c).2, hlt1⟩ = true ↔ _
    rw [hfin, hstep (k - 1) (by omega)]
    constructor
    · rintro ⟨r, hr, _, hmem⟩
      exact ⟨(order[r]'hr, α (order[r]'hr)), hmem, by simp⟩
    · rintro ⟨⟨v, b⟩, hlc, hev⟩
      have hbv : α v = b := by simpa [Literal.eval] using hev
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (hvars (v, b) hlc)
      exact ⟨r, hr, by omega, by rwa [hbv]⟩

end Papers.lipics_mfcs_2022_59

end
