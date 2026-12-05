module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.NormalForm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Block-Decomposition Engine for `NrNFAwtl` Sweeps

This module provides a run-length block representation of words (`evalBlocks`) and an exact
operational characterization of `NrNFAwtl.Sweep` and `NrNFAwtl.Cycle` on block-encoded words
(`BlockRun`, `BlocksRun`, `BlockCycle`, `BlockCycles`), together with:
- intra-block pumping (`BlockRun.pump_of_gt_card`);
- multi-block shift invariance (`BlocksRun.add_of_pos`, `BlockCycles.add_of_pos`);
- exact deletion (`BlocksRun.exact_delete`) and state-boundary extraction (`BlocksRun.states`);
- the contiguous-interval skipping lemma on alternating two-letter blocks
  (`BlocksRun.alternating_skip_tail`).

This engine powers both Proposition 14 (`L_vee ∉ L(nrDFAwtl)`) and Theorem 15
(`P_2 ∉ L(nrNFAwtl)`).
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-! ## Block Representation of Words -/

/-- Flatten a list of run-length blocks `(c, k)` into a word `c₀^{k₀} c₁^{k₁} ⋯`. -/
def evalBlocks {α : Type*} : List (α × ℕ) → List α
  | [] => []
  | (c, k) :: bs => List.replicate k c ++ evalBlocks bs

/-- `evalBlocks` on the empty block list. -/
theorem evalBlocks_nil {α : Type*} : evalBlocks ([] : List (α × ℕ)) = [] := by rfl

/-- `evalBlocks` on a cons block list. -/
theorem evalBlocks_cons {α : Type*} (c : α) (k : ℕ) (bs : List (α × ℕ)) :
    evalBlocks ((c, k) :: bs) = List.replicate k c ++ evalBlocks bs := by rfl

/-- `evalBlocks` distributes over list append. -/
theorem evalBlocks_append {α : Type*} (bs₁ bs₂ : List (α × ℕ)) :
    evalBlocks (bs₁ ++ bs₂) = evalBlocks bs₁ ++ evalBlocks bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons p bs₁ ih =>
    rcases p with ⟨c, k⟩
    simp only [List.cons_append, evalBlocks, ih, List.append_assoc]

/-- Zeroing all block counts evaluates to the empty word. -/
theorem evalBlocks_map_zero {α : Type*} (bs : List (α × ℕ)) :
    evalBlocks (bs.map fun p => (p.1, 0)) = [] := by
  induction bs with
  | nil => rfl
  | cons p bs ih => simp [evalBlocks, ih]

/-- Letter count of `evalBlocks bs`. -/
theorem evalBlocks_count {α : Type*} [DecidableEq α] (a : α) (bs : List (α × ℕ)) :
    (evalBlocks bs).count a = (bs.map fun p => if p.1 = a then p.2 else 0).sum := by
  induction bs with
  | nil => simp [evalBlocks]
  | cons p bs ih =>
    rcases p with ⟨c, k⟩
    simp only [evalBlocks, List.count_append, List.count_replicate, List.map_cons, List.sum_cons,
      ih, beq_iff_eq]

/-- Add a vector of increments `ds` componentwise to block lengths. -/
def addBlocks {α : Type*} : List (α × ℕ) → List ℕ → List (α × ℕ)
  | [], _ => []
  | (c, k) :: bs, [] => (c, k) :: bs
  | (c, k) :: bs, d :: ds => (c, k + d) :: addBlocks bs ds

/-- `addBlocks` on empty block list. -/
theorem addBlocks_nil {α : Type*} (ds : List ℕ) : addBlocks ([] : List (α × ℕ)) ds = [] := by rfl

/-- `addBlocks` on cons block list and cons increments. -/
theorem addBlocks_cons_cons {α : Type*} (c : α) (k d : ℕ) (bs : List (α × ℕ)) (ds : List ℕ) :
    addBlocks ((c, k) :: bs) (d :: ds) = (c, k + d) :: addBlocks bs ds := by rfl

/-- `addBlocks` preserves list length. -/
theorem addBlocks_length {α : Type*} (bs : List (α × ℕ)) (ds : List ℕ) :
    (addBlocks bs ds).length = bs.length := by
  induction bs generalizing ds with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨c, k⟩
    cases ds with
    | nil => rfl
    | cons d ds => simp [addBlocks, ih]

/-- Indexing into `addBlocks`. -/
theorem addBlocks_getElem {α : Type*} (l : List (α × ℕ)) (d : List ℕ) (k : ℕ)
    (hl : k < l.length) (hd : k < d.length) :
    (addBlocks l d)[k]'(by rw [addBlocks_length]; exact hl) = (l[k].1, l[k].2 + d[k]) := by
  induction l generalizing d k with
  | nil => simp at hl
  | cons p l ih =>
    rcases p with ⟨c, x⟩
    cases d with
    | nil => simp at hd
    | cons v d =>
      cases k with
      | zero => rfl
      | succ k => exact ih d k (by simpa using hl) (by simpa using hd)

/-- `addBlocks` distributes over matching appends. -/
theorem addBlocks_append {α : Type*} (bs₁ bs₂ : List (α × ℕ)) (ds₁ ds₂ : List ℕ)
    (hlen : ds₁.length = bs₁.length) :
    addBlocks (bs₁ ++ bs₂) (ds₁ ++ ds₂) = addBlocks bs₁ ds₁ ++ addBlocks bs₂ ds₂ := by
  induction bs₁ generalizing ds₁ with
  | nil =>
    cases ds₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p bs₁ ih =>
    rcases p with ⟨c, k⟩
    cases ds₁ with
    | nil => simp at hlen
    | cons d ds₁ =>
      simp only [List.cons_append, addBlocks, List.cons.injEq, true_and]
      exact ih ds₁ (by simpa using hlen)

/-! ## Single-Block and Multi-Block Sweep Traversals -/

/-- Traversal of a single homogeneous block `c^k` during an `nrNFAwtl` sweep: from state `q₁`,
the automaton deletes `k - k'` copies of `c` and exits the block in state `q₂`, leaving `c^{k'}`
(with `c ∈ A.tau q₂` whenever `k' > 0`). -/
inductive BlockRun {Q α : Type*} (A : NrNFAwtl Q α) (c : α) : Q → ℕ → Q → ℕ → Prop where
  /-- Skip the remaining `k` copies of `c` (requiring `c ∈ A.tau q` if `k > 0`). -/
  | skip {q : Q} {k : ℕ} : (0 < k → c ∈ A.tau q) → BlockRun A c q k q k
  /-- Read and delete one copy of `c` (requiring `c ∉ A.tau q` and `q' ∈ A.delta q c`). -/
  | read {q q' q'' : Q} {k k' : ℕ} :
      c ∉ A.tau q → q' ∈ A.delta q c → BlockRun A c q' k q'' k' →
      BlockRun A c q (k + 1) q'' k'

/-- Traversal of a list of blocks during an `nrNFAwtl` sweep. -/
inductive BlocksRun {Q α : Type*} (A : NrNFAwtl Q α) :
    Q → List (α × ℕ) → Q → List (α × ℕ) → Prop where
  /-- Empty block list. -/
  | nil {q : Q} : BlocksRun A q [] q []
  /-- One block followed by the remaining blocks. -/
  | cons {c : α} {k k' : ℕ} {q₁ q₂ q₃ : Q} {bs bs' : List (α × ℕ)} :
      BlockRun A c q₁ k q₂ k' →
      BlocksRun A q₂ bs q₃ bs' →
      BlocksRun A q₁ ((c, k) :: bs) q₃ ((c, k') :: bs')

/-- A single-block traversal can only decrease block length. -/
theorem BlockRun.le {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q} {k k' : ℕ}
    (h : BlockRun A c q₁ k q₂ k') : k' ≤ k := by
  induction h with
  | skip _ => exact le_rfl
  | read _ _ _ ih => omega

/-- If a block remains non-empty after traversal, its letter is translucent in the exit state. -/
theorem BlockRun.tau_of_pos {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q}
    {k k' : ℕ} (h : BlockRun A c q₁ k q₂ k') (hk' : 0 < k') : c ∈ A.tau q₂ := by
  induction h with
  | skip hτ => exact hτ hk'
  | read _ _ _ ih => exact ih hk'

/-- An untouched block leaves the state unchanged and makes its letter translucent (if positive). -/
theorem BlockRun.eq_of_eq {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q} {k : ℕ}
    (h : BlockRun A c q₁ k q₂ k) : q₁ = q₂ ∧ (0 < k → c ∈ A.tau q₁) := by
  cases h with
  | skip hτ => exact ⟨rfl, hτ⟩
  | read _ _ hr =>
    have := hr.le
    omega

/-- A translucent letter forces the entire block to be skipped unchanged. -/
theorem BlockRun.skip_of_tau {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q}
    {k k' : ℕ} (hτ : c ∈ A.tau q₁) (h : BlockRun A c q₁ k q₂ k') : q₂ = q₁ ∧ k' = k := by
  cases h with
  | skip _ => exact ⟨rfl, rfl⟩
  | read hc _ _ => exact False.elim (hc hτ)

/-- Adding `d` letters to a block that stayed positive shifts input and output lengths by `d`. -/
theorem BlockRun.add_of_pos {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q}
    {k k' : ℕ} (h : BlockRun A c q₁ k q₂ k') (hk' : 0 < k') (d : ℕ) :
    BlockRun A c q₁ (k + d) q₂ (k' + d) := by
  induction h with
  | skip hτ => exact .skip (fun _ => hτ hk')
  | read hc hδ _ ih =>
    rw [Nat.succ_add]
    exact .read hc hδ (ih hk')

/-- Retaining only the `k - k'` deleted letters yields an exact-erasure `BlockRun`. -/
theorem BlockRun.exact_delete {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q}
    {k k' : ℕ} (h : BlockRun A c q₁ k q₂ k') : BlockRun A c q₁ (k - k') q₂ 0 := by
  induction h with
  | skip _ =>
    rw [Nat.sub_self]
    exact .skip (by omega)
  | @read q q' q'' k₀ k₀' hc hδ hr ih =>
    have hle := hr.le
    have hsub : k₀ + 1 - k₀' = (k₀ - k₀') + 1 := by omega
    rw [hsub]
    exact .read hc hδ ih

/-- Composing an exact-erasure `BlockRun` with a subsequent `BlockRun` on the same letter. -/
theorem BlockRun.trans_zero {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ q₃ : Q}
    {d k₂ k' : ℕ} (h₁ : BlockRun A c q₁ d q₂ 0) (h₂ : BlockRun A c q₂ k₂ q₃ k') :
    BlockRun A c q₁ (d + k₂) q₃ k' := by
  generalize hk0 : (0 : ℕ) = z at h₁
  induction h₁ with
  | skip _ =>
    subst hk0
    simpa using h₂
  | read hc hδ _ ih =>
    rw [Nat.succ_add]
    exact .read hc hδ (ih h₂ hk0)

/-- Iterating an exact-erasure loop `μ` times. -/
theorem BlockRun.pow_zero {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q : Q} {t : ℕ}
    (h : BlockRun A c q t q 0) (μ : ℕ) : BlockRun A c q (μ * t) q 0 := by
  induction μ with
  | zero => simpa using BlockRun.skip (A := A) (c := c) (q := q) (k := 0) (by omega)
  | succ μ ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact h.trans_zero ih

private theorem BlockRun.to_chain {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ : Q} {k k' : ℕ}
    (h : BlockRun A c q₁ k q₂ k') :
    ∃ f : Fin (k - k' + 1) → Q, f 0 = q₁ ∧ f ⟨k - k', Nat.lt_succ_self _⟩ = q₂ ∧
      (0 < k' → c ∈ A.tau q₂) ∧
      ∀ i : Fin (k - k'), c ∉ A.tau (f i.castSucc) ∧ f i.succ ∈ A.delta (f i.castSucc) c := by
  induction h with
  | skip hτ =>
    rw [Nat.sub_self]
    exact ⟨fun _ => _, rfl, rfl, hτ, fun i => Fin.elim0 i⟩
  | @read q q' q'' k₀ k₀' hc hδ hr ih =>
    have hle := hr.le
    have hsub : k₀ + 1 - k₀' = (k₀ - k₀') + 1 := by omega
    obtain ⟨f, hf0, hflast, hτ, hsteps⟩ := ih
    rw [hsub]
    refine ⟨Fin.cons (α := fun _ => Q) q f, rfl, ?_, hτ, fun i => ?_⟩
    · change Fin.cons (α := fun _ => Q) q f (Fin.succ ⟨k₀ - k₀', Nat.lt_succ_self _⟩) = q''
      rw [Fin.cons_succ]; exact hflast
    · refine Fin.cases ?_ ?_ i
      · simpa [hf0] using ⟨hc, hδ⟩
      · intro j
        simpa using hsteps j

private theorem BlockRun.of_chain_slice {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {d : ℕ}
    (f : Fin (d + 1) → Q)
    (hf : ∀ i : Fin d, c ∉ A.tau (f i.castSucc) ∧ f i.succ ∈ A.delta (f i.castSucc) c)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ d) :
    BlockRun A c (f ⟨i, by omega⟩) (j - i) (f ⟨j, by omega⟩) 0 := by
  induction hd : j - i generalizing i with
  | zero =>
    have : i = j := by omega
    subst this
    exact .skip (by omega)
  | succ r ih =>
    have hi : i < d := by omega
    obtain ⟨hc, hδ⟩ := hf ⟨i, hi⟩
    exact .read hc hδ (ih (i + 1) (by omega) (by omega))

/-- Intra-block pumping: if a single-block traversal deletes strictly more than `|Q|` copies of `c`,
then some `1 ≤ t ≤ |Q|` can be pumped arbitrarily many times without changing the exit state or
remaining count. -/
theorem BlockRun.pump_of_gt_card {Q α : Type*} [Fintype Q] {A : NrNFAwtl Q α} {c : α}
    {q₁ q₂ : Q} {k k' : ℕ} (h : BlockRun A c q₁ k q₂ k') (hgt : Fintype.card Q < k - k') :
    ∃ t, 1 ≤ t ∧ t ≤ Fintype.card Q ∧ ∀ μ : ℕ, BlockRun A c q₁ (k + μ * t) q₂ k' := by
  obtain ⟨f, hf0, hflast, hτ, hsteps⟩ := h.to_chain
  let m := Fintype.card Q
  let g : Fin (m + 1) → Q := fun i => f ⟨i.1, by omega⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let t := b.1 - a.1
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ m := by omega
  have hle_k : k' ≤ k := h.le
  refine ⟨t, ht_pos, ht_le, fun μ => ?_⟩
  have hpre : BlockRun A c q₁ a.1 (f ⟨a.1, by omega⟩) 0 := by
    rw [← hf0]
    simpa using BlockRun.of_chain_slice f hsteps 0 a.1 (Nat.zero_le _) (by omega)
  have hloop : BlockRun A c (f ⟨a.1, by omega⟩) t (f ⟨a.1, by omega⟩) 0 := by
    have hraw := BlockRun.of_chain_slice f hsteps a.1 b.1 (by omega) (by omega)
    have heq : f ⟨b.1, by omega⟩ = f ⟨a.1, by omega⟩ := hab.symm
    rwa [heq] at hraw
  have hsuf_del : BlockRun A c (f ⟨b.1, by omega⟩) (k - k' - b.1) q₂ 0 := by
    rw [← hflast]
    exact BlockRun.of_chain_slice f hsteps b.1 (k - k') (by omega) le_rfl
  have hsuf : BlockRun A c (f ⟨a.1, by omega⟩) (k - k' - b.1 + k') q₂ k' := by
    have heq : f ⟨b.1, by omega⟩ = f ⟨a.1, by omega⟩ := hab.symm
    rw [← heq]
    exact hsuf_del.trans_zero (.skip hτ)
  have hcomb := hpre.trans_zero ((hloop.pow_zero (μ + 1)).trans_zero hsuf)
  have hlen : a.1 + ((μ + 1) * t + (k - k' - b.1 + k')) = k + μ * t := by
    have : (μ + 1) * t = μ * t + t := Nat.succ_mul μ t
    omega
  rwa [hlen] at hcomb

/-- Determinism of `BlockRun`. -/
theorem BlockRun.det {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) {c : α}
    {q₁ q₂ q₃ : Q} {k k₂ k₃ : ℕ}
    (h₁ : BlockRun A c q₁ k q₂ k₂) (h₂ : BlockRun A c q₁ k q₃ k₃) : q₂ = q₃ ∧ k₂ = k₃ := by
  induction h₁ generalizing q₃ k₃ with
  | @skip q k hτ =>
    cases h₂ with
    | skip _ => exact ⟨rfl, rfl⟩
    | read hc _ _ => exact False.elim (hc (hτ (Nat.succ_pos _)))
  | @read q q' q'' k k' hc hδ hr ih =>
    cases h₂ with
    | skip hτ => exact False.elim (hc (hτ (Nat.succ_pos _)))
    | read _ hδ₂ hr₂ =>
      have hq' : q' = _ := (NrNFAwtl.isDet_iff.mp hdet).2.1 q c hδ hδ₂
      subst hq'
      exact ih hr₂

/-- `BlocksRun` preserves block count. -/
theorem BlocksRun.length_eq {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') : bs'.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `BlocksRun` preserves block letters. -/
theorem BlocksRun.fst_eq {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') :
    bs'.map Prod.fst = bs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `BlocksRun` is non-increasing on every block length. -/
theorem BlocksRun.snd_le {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs')
    (i : ℕ) (hi : i < bs.length) :
    (bs'[i]'(by rw [h.length_eq]; exact hi)).2 ≤ bs[i].2 := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hb _ ih =>
    cases i with
    | zero => exact hb.le
    | succ i => exact ih i (by simpa using hi)

/-- Concatenation of `BlocksRun`s. -/
theorem BlocksRun.append {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ q₃ : Q}
    {bs₁ bs₁' bs₂ bs₂' : List (α × ℕ)}
    (h₁ : BlocksRun A q₁ bs₁ q₂ bs₁') (h₂ : BlocksRun A q₂ bs₂ q₃ bs₂') :
    BlocksRun A q₁ (bs₁ ++ bs₂) q₃ (bs₁' ++ bs₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons hb _ ih => exact .cons hb (ih h₂)

/-- Splitting a `BlocksRun` over an append. -/
theorem BlocksRun.append_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₃ : Q}
    {bs₁ bs₂ cs : List (α × ℕ)} :
    BlocksRun A q₁ (bs₁ ++ bs₂) q₃ cs ↔
      ∃ q₂ bs₁' bs₂', cs = bs₁' ++ bs₂' ∧
        BlocksRun A q₁ bs₁ q₂ bs₁' ∧ BlocksRun A q₂ bs₂ q₃ bs₂' := by
  constructor
  · intro h
    induction bs₁ generalizing q₁ cs with
    | nil => exact ⟨q₁, [], cs, rfl, .nil, h⟩
    | cons p bs₁ ih =>
      cases h with
      | cons hb hrest =>
        obtain ⟨q₂, bs₁', bs₂', rfl, h₁, h₂⟩ := ih hrest
        exact ⟨q₂, (_, _) :: bs₁', bs₂', rfl, .cons hb h₁, h₂⟩
  · rintro ⟨q₂, bs₁', bs₂', rfl, h₁, h₂⟩
    exact h₁.append h₂

/-- Extracting the complete sequence of intermediate boundary states of a `BlocksRun` (works for
nondeterministic `nrNFAwtl`s without requiring determinism). -/
theorem BlocksRun.states {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') :
    ∃ st : Fin (bs.length + 1) → Q,
      st 0 = q₁ ∧ st ⟨bs.length, Nat.lt_succ_self _⟩ = q₂ ∧
      ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ bs.length),
        BlocksRun A (st ⟨i, by omega⟩) ((bs.drop i).take (j - i))
          (st ⟨j, by omega⟩) ((bs'.drop i).take (j - i)) := by
  induction h with
  | @nil q =>
    refine ⟨fun _ => q, rfl, rfl, fun i j hij hj => ?_⟩
    have hi : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi hj0
    exact .nil
  | @cons c k k' q₁ q_mid q₃ bs bs' hb hrest ih =>
    obtain ⟨st, hst0, hst_end, hslice⟩ := ih
    refine ⟨Fin.cons (α := fun _ => Q) q₁ st, rfl, ?_, fun i j hij hj => ?_⟩
    · change Fin.cons (α := fun _ => Q) q₁ st (Fin.succ ⟨bs.length, Nat.lt_succ_self _⟩) = q₃
      rw [Fin.cons_succ]; exact hst_end
    · cases i with
      | zero =>
        cases j with
        | zero => simpa using BlocksRun.nil (A := A) (q := q₁)
        | succ j =>
          have hj' : j ≤ bs.length := by simp only [List.length_cons] at hj; omega
          have hsub := hslice 0 j (Nat.zero_le j) hj'
          have h0 : st ⟨0, Nat.zero_lt_succ _⟩ = q_mid := hst0
          rw [h0] at hsub
          change BlocksRun A q₁ (List.take (j + 1) ((c, k) :: bs))
            (Fin.cons (α := fun _ => Q) q₁ st (Fin.succ ⟨j, Nat.lt_succ_of_le hj'⟩))
            (List.take (j + 1) ((c, k') :: bs'))
          rw [Fin.cons_succ, List.take_succ_cons, List.take_succ_cons]
          exact BlocksRun.cons hb (by simpa using hsub)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have hj' : j ≤ bs.length := by simp only [List.length_cons] at hj; omega
          have hi' : i ≤ bs.length := by omega
          have hsub := hslice i j (by omega) hj'
          change BlocksRun A
            (Fin.cons (α := fun _ => Q) q₁ st (Fin.succ ⟨i, Nat.lt_succ_of_le hi'⟩))
            ((((c, k) :: bs).drop (i + 1)).take (j + 1 - (i + 1)))
            (Fin.cons (α := fun _ => Q) q₁ st (Fin.succ ⟨j, Nat.lt_succ_of_le hj'⟩))
            ((((c, k') :: bs').drop (i + 1)).take (j + 1 - (i + 1)))
          rw [Fin.cons_succ, Fin.cons_succ]
          simpa [Nat.succ_sub_succ] using hsub

/-- All blocks with translucent letters can be skipped unchanged. -/
theorem BlocksRun.skip_of_all_tau {Q α : Type*} {A : NrNFAwtl Q α} {q : Q}
    {bs : List (α × ℕ)} (hτ : ∀ p ∈ bs, p.1 ∈ A.tau q) :
    BlocksRun A q bs q bs := by
  induction bs with
  | nil => exact .nil
  | cons p bs ih =>
    rcases p with ⟨c, k⟩
    exact .cons (.skip (fun _ => hτ (c, k) List.mem_cons_self))
      (ih fun p hp => hτ p (List.mem_cons_of_mem _ hp))

/-- Any `BlocksRun` over all-translucent blocks leaves state and blocks unchanged. -/
theorem BlocksRun.eq_of_all_tau {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (hτ : ∀ p ∈ bs, p.1 ∈ A.tau q₁) (h : BlocksRun A q₁ bs q₂ bs') :
    q₂ = q₁ ∧ bs' = bs := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hb _ ih =>
    obtain ⟨rfl, rfl⟩ := hb.skip_of_tau (hτ _ List.mem_cons_self)
    obtain ⟨rfl, rfl⟩ := ih (fun p hp => hτ p (List.mem_cons_of_mem _ hp))
    exact ⟨rfl, rfl⟩

/-- Retaining only the exact deleted letters from each block produces an exact-erasure run. -/
theorem BlocksRun.exact_delete {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') :
    BlocksRun A q₁ (List.zipWith (fun p p' => (p.1, p.2 - p'.2)) bs bs')
      q₂ (bs.map fun p => (p.1, 0)) := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih => exact .cons hb.exact_delete ih

/-- Determinism of `BlocksRun`. -/
theorem BlocksRun.det {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet)
    {q₁ q₂ q₃ : Q} {bs bs₂ bs₃ : List (α × ℕ)}
    (h₁ : BlocksRun A q₁ bs q₂ bs₂) (h₂ : BlocksRun A q₁ bs q₃ bs₃) : q₂ = q₃ ∧ bs₂ = bs₃ := by
  induction h₁ generalizing q₃ bs₃ with
  | nil =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | cons hb _ ih =>
    cases h₂ with
    | cons hb₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hb.det hdet hb₂
      obtain ⟨rfl, rfl⟩ := ih hr₂
      exact ⟨rfl, rfl⟩

/-- Shifting all block lengths upward preserves a `BlocksRun` when every block stayed positive. -/
theorem BlocksRun.add_of_pos {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') (hpos : ∀ p ∈ bs', 0 < p.2)
    (ds : List ℕ) : BlocksRun A q₁ (addBlocks bs ds) q₂ (addBlocks bs' ds) := by
  induction h generalizing ds with
  | nil => exact .nil
  | cons hb _ ih =>
    cases ds with
    | nil => exact .cons hb ‹_›
    | cons d ds =>
      exact .cons (hb.add_of_pos (hpos _ List.mem_cons_self) d)
        (ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp)) ds)

/-- Adding `t` to a single block `i` that remained positive preserves `BlocksRun`. -/
theorem BlocksRun.add_at_pos {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs')
    (i t : ℕ) (hi : i < bs.length)
    (hpos : 0 < (bs'[i]'(by rw [h.length_eq]; exact hi)).2) :
    BlocksRun A q₁ (bs.set i (bs[i].1, bs[i].2 + t))
      q₂ (bs'.set i ((bs'[i]'(by rw [h.length_eq]; exact hi)).1,
        (bs'[i]'(by rw [h.length_eq]; exact hi)).2 + t)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hb hr ih =>
    cases i with
    | zero => exact .cons (hb.add_of_pos hpos t) hr
    | succ i => exact .cons hb (ih i (by simpa using hi) hpos)

/-- Inserting a translucent segment `z` at a boundary `idx` preserves `BlocksRun`. -/
theorem BlocksRun.insert_skipped {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ q_mid : Q}
    {bs bs' z : List (α × ℕ)} {idx : ℕ}
    (h1 : BlocksRun A q₁ (bs.take idx) q_mid (bs'.take idx))
    (h2 : BlocksRun A q_mid (bs.drop idx) q₂ (bs'.drop idx))
    (hz : ∀ p ∈ z, p.1 ∈ A.tau q_mid) :
    BlocksRun A q₁ (bs.take idx ++ z ++ bs.drop idx) q₂ (bs'.take idx ++ z ++ bs'.drop idx) := by
  rw [List.append_assoc, List.append_assoc]
  exact h1.append ((BlocksRun.skip_of_all_tau hz).append h2)

/-! ## Equivalence with `NrNFAwtl.Sweep` and `NrNFAwtl.Cycle` -/

/-- Helper: lift `LetterStep` elimination cleanly without dependent pattern-matching on `++`. -/
private theorem letterStep_cases {Q α : Type*} {A : NrNFAwtl Q α}
    {x q w x' q' w'} (h : A.LetterStep (x, q, w) (x', q', w')) :
    ∃ u a v, w = u ++ a :: v ∧ (∀ b ∈ u, b ∈ A.tau q) ∧ a ∉ A.tau q ∧
      q' ∈ A.delta q a ∧ x' = x ++ u ∧ w' = v := by
  cases h with
  | read hu ha hq' => exact ⟨_, _, _, rfl, hu, ha, hq', rfl, rfl⟩

/-- Helper: single-block buffered forward conversion. -/
private theorem blockRun_to_sweepBuf {Q α : Type*} {A : NrNFAwtl Q α} {c : α} {q₁ q₂ q₃ : Q}
    {k k' : ℕ} {bs bs' : List (α × ℕ)} (hb : BlockRun A c q₁ k q₂ k')
    (htail : ∀ (x s : List α), (∀ a ∈ s, a ∈ A.tau q₂) →
      ∃ x' u', A.LetterSteps (x, q₂, s ++ evalBlocks bs) (x', q₃, u') ∧
        (∀ a ∈ u', a ∈ A.tau q₃) ∧ x' ++ u' = x ++ s ++ evalBlocks bs') :
    ∀ (x s : List α), (∀ a ∈ s, a ∈ A.tau q₁) →
      ∃ x' u', A.LetterSteps (x, q₁, s ++ evalBlocks ((c, k) :: bs)) (x', q₃, u') ∧
        (∀ a ∈ u', a ∈ A.tau q₃) ∧ x' ++ u' = x ++ s ++ evalBlocks ((c, k') :: bs') := by
  induction hb with
  | @skip q k hτ =>
    intro x s hs
    have hs' : ∀ a ∈ s ++ List.replicate k c, a ∈ A.tau q := by
      intro a ha
      simp only [List.mem_append, List.mem_replicate] at ha
      rcases ha with ha | ⟨hk, rfl⟩
      · exact hs a ha
      · exact hτ (Nat.pos_of_ne_zero hk)
    obtain ⟨x', u', hl, hu', heq⟩ := htail x (s ++ List.replicate k c) hs'
    refine ⟨x', u', ?_, hu', ?_⟩
    · simpa [evalBlocks, List.append_assoc] using hl
    · simpa [evalBlocks, List.append_assoc] using heq
  | @read q q' q_mid k₀ k' hc hδ _ ihb =>
    intro x s hs
    obtain ⟨x', u', hl, hu', heq⟩ := ihb htail (x ++ s) [] (by simp)
    have hstep : A.LetterStep (x, q, s ++ c :: (List.replicate k₀ c ++ evalBlocks bs))
        (x ++ s, q', List.replicate k₀ c ++ evalBlocks bs) :=
      .read hs hc hδ
    refine ⟨x', u', .head (by simpa [evalBlocks, List.replicate_succ] using hstep)
      (by simpa [evalBlocks] using hl), hu', ?_⟩
    simpa [evalBlocks, List.append_assoc] using heq

/-- Buffered forward conversion from `BlocksRun` to `LetterSteps`. -/
theorem blocksRun_to_sweepBuf {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlocksRun A q₁ bs q₂ bs') :
    ∀ (x s : List α), (∀ a ∈ s, a ∈ A.tau q₁) →
      ∃ x' u', A.LetterSteps (x, q₁, s ++ evalBlocks bs) (x', q₂, u') ∧
        (∀ a ∈ u', a ∈ A.tau q₂) ∧ x' ++ u' = x ++ s ++ evalBlocks bs' := by
  induction h with
  | nil =>
    intro x s hs
    exact ⟨x, s, by simpa [evalBlocks] using Relation.ReflTransGen.refl, hs, by simp [evalBlocks]⟩
  | cons hb _ ih =>
    exact blockRun_to_sweepBuf hb ih

private theorem sweepBuf_to_blocksRun {Q α : Type*} {A : NrNFAwtl Q α}
    (bs : List (α × ℕ)) :
    ∀ (x s : List α) (q₁ q₂ : Q) (x' u' : List α),
      (∀ a ∈ s, a ∈ A.tau q₁) →
      A.LetterSteps (x, q₁, s ++ evalBlocks bs) (x', q₂, u') →
      (∀ a ∈ u', a ∈ A.tau q₂) →
      ∃ bs', BlocksRun A q₁ bs q₂ bs' ∧ x' ++ u' = x ++ s ++ evalBlocks bs' := by
  induction bs with
  | nil =>
    intro x s q₁ q₂ x' u' hs hl _
    simp only [evalBlocks, List.append_nil] at hl
    rcases Relation.ReflTransGen.cases_head hl with hEq | ⟨b, hstep, _⟩
    · injection hEq with hx hq; injection hq with hq hu
      subst hx hq hu
      exact ⟨[], .nil, by simp [evalBlocks]⟩
    · rcases b with ⟨xm, qm, wm⟩
      obtain ⟨u₁, a, v₁, hEq, _, ha, _, _, _⟩ := letterStep_cases hstep
      have ha_mem : a ∈ s := by
        rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
      exact False.elim (ha (hs a ha_mem))
  | cons p bs ih =>
    rcases p with ⟨c, k⟩
    induction k with
    | zero =>
      intro x s q₁ q₂ x' u' hs hl hu'
      obtain ⟨bs', hr, heq⟩ := ih x s q₁ q₂ x' u' hs (by simpa [evalBlocks] using hl) hu'
      exact ⟨(c, 0) :: bs', .cons (.skip (by omega)) hr, by simpa [evalBlocks] using heq⟩
    | succ k₀ ihk =>
      intro x s q₁ q₂ x' u' hs hl hu'
      by_cases hc : c ∈ A.tau q₁
      · have hs' : ∀ a ∈ s ++ List.replicate (k₀ + 1) c, a ∈ A.tau q₁ := by
          intro a ha
          simp only [List.mem_append, List.mem_replicate] at ha
          rcases ha with ha | ⟨_, rfl⟩
          · exact hs a ha
          · exact hc
        obtain ⟨bs', hr, heq⟩ := ih x (s ++ List.replicate (k₀ + 1) c) q₁ q₂ x' u' hs'
          (by simpa [evalBlocks, List.append_assoc] using hl) hu'
        exact ⟨(c, k₀ + 1) :: bs', .cons (.skip (fun _ => hc)) hr,
          by simpa [evalBlocks, List.append_assoc] using heq⟩
      · rcases Relation.ReflTransGen.cases_head hl with hEq | ⟨b, hstep, hrest⟩
        · injection hEq with hx hq; injection hq with hq hu
          subst hx hq hu
          have hc_mem : c ∈ s ++ evalBlocks ((c, k₀ + 1) :: bs) := by
            simp [evalBlocks, List.replicate_succ]
          exact False.elim (hc (hu' c hc_mem))
        · rcases b with ⟨xm, q', wm⟩
          obtain ⟨u₁, a, v₁, hEq, hu₁, ha, hq', hx_eq, hw_eq⟩ := letterStep_cases hstep
          have hEq' : u₁ ++ a :: v₁ = s ++ c :: (List.replicate k₀ c ++ evalBlocks bs) := by
            simpa [evalBlocks, List.replicate_succ] using hEq.symm
          obtain ⟨hu_eq, ha_eq, hv_eq⟩ := NFAwtl.split_unique hu₁ ha hs hc hEq'
          subst hu_eq ha_eq
          obtain ⟨bs', hr, heq⟩ := ihk (x ++ u₁) [] q' q₂ x' u' (by simp)
            (by simpa [evalBlocks, hx_eq, hw_eq, hv_eq] using hrest) hu'
          cases hr with
          | cons hb htail =>
            refine ⟨(a, _) :: _, .cons (.read hc hq' hb) htail, ?_⟩
            simpa [evalBlocks, List.append_assoc] using heq

/-- Exact characterization of `NrNFAwtl.Sweep` on run-length block words. -/
theorem sweep_evalBlocks_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs : List (α × ℕ)} {w' : List α} :
    A.Sweep q₁ (evalBlocks bs) q₂ w' ↔
      ∃ bs', BlocksRun A q₁ bs q₂ bs' ∧ w' = evalBlocks bs' := by
  rw [NrNFAwtl.sweep_iff]
  constructor
  · rintro ⟨x', u', hl, hu', rfl⟩
    obtain ⟨bs', hr, heq⟩ := sweepBuf_to_blocksRun bs [] [] q₁ q₂ x' u' (by simp)
      (by simpa using hl) hu'
    exact ⟨bs', hr, by simpa using heq⟩
  · rintro ⟨bs', hr, rfl⟩
    obtain ⟨x', u', hl, hu', heq⟩ := blocksRun_to_sweepBuf hr [] [] (by simp)
    exact ⟨x', u', by simpa using hl, hu', by simpa using heq⟩

/-- One cycle on block words: a `BlocksRun` followed by an end-of-tape restart. -/
def BlockCycle {Q α : Type*} (A : NrNFAwtl Q α) (q₁ : Q) (bs : List (α × ℕ))
    (q₂ : Q) (bs' : List (α × ℕ)) : Prop :=
  ∃ q_end S, BlocksRun A q₁ bs q_end bs' ∧ A.deltaEnd q_end = .cont S ∧ q₂ ∈ S

/-- Characterization of `BlockCycle`. -/
theorem blockCycle_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q} {bs bs' : List (α × ℕ)} :
    BlockCycle A q₁ bs q₂ bs' ↔
      ∃ q_end S, BlocksRun A q₁ bs q_end bs' ∧ A.deltaEnd q_end = .cont S ∧ q₂ ∈ S := Iff.rfl

/-- Exact characterization of `NrNFAwtl.Cycle` on block words. -/
theorem cycle_evalBlocks_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs : List (α × ℕ)} {w' : List α} :
    A.Cycle q₁ (evalBlocks bs) q₂ w' ↔
      ∃ bs', BlockCycle A q₁ bs q₂ bs' ∧ w' = evalBlocks bs' := by
  rw [NrNFAwtl.cycle_iff]
  constructor
  · rintro ⟨q_end, S, hsw, hEnd, hq₂⟩
    obtain ⟨bs', hr, rfl⟩ := sweep_evalBlocks_iff.mp hsw
    exact ⟨bs', ⟨q_end, S, hr, hEnd, hq₂⟩, rfl⟩
  · rintro ⟨bs', ⟨q_end, S, hr, hEnd, hq₂⟩, rfl⟩
    exact ⟨q_end, S, sweep_evalBlocks_iff.mpr ⟨bs', hr, rfl⟩, hEnd, hq₂⟩

/-- Every `BlockCycle` induces `NrNFAwtl.Steps`. -/
theorem BlockCycle.toSteps {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlockCycle A q₁ bs q₂ bs') :
    A.Steps (.running [] q₁ (evalBlocks bs)) (.running [] q₂ (evalBlocks bs')) :=
  (cycle_evalBlocks_iff.mpr ⟨bs', h, rfl⟩).toSteps

/-- Shifting block counts upward preserves `BlockCycle` when all output blocks stay positive. -/
theorem BlockCycle.add_of_pos {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q}
    {bs bs' : List (α × ℕ)} (h : BlockCycle A q₁ bs q₂ bs') (hpos : ∀ p ∈ bs', 0 < p.2)
    (ds : List ℕ) : BlockCycle A q₁ (addBlocks bs ds) q₂ (addBlocks bs' ds) := by
  rcases h with ⟨q_end, S, hr, hEnd, hq₂⟩
  exact ⟨q_end, S, hr.add_of_pos hpos ds, hEnd, hq₂⟩

/-- Determinism of `BlockCycle`. -/
theorem BlockCycle.det {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet)
    {q₁ q₂ q₃ : Q} {bs bs₂ bs₃ : List (α × ℕ)}
    (h₁ : BlockCycle A q₁ bs q₂ bs₂) (h₂ : BlockCycle A q₁ bs q₃ bs₃) : q₂ = q₃ ∧ bs₂ = bs₃ := by
  rcases h₁ with ⟨qe₁, S₁, hr₁, hEnd₁, hq₂⟩
  rcases h₂ with ⟨qe₂, S₂, hr₂, hEnd₂, hq₃⟩
  obtain ⟨rfl, rfl⟩ := hr₁.det hdet hr₂
  rw [hEnd₁] at hEnd₂
  cases hEnd₂
  exact ⟨(NrNFAwtl.isDet_iff.mp hdet).2.2 qe₁ S₁ hEnd₁ hq₂ hq₃, rfl⟩

/-- `k`-cycle computation on block-encoded words. -/
inductive BlockCycles {Q α : Type*} (A : NrNFAwtl Q α) :
    ℕ → Q → List (α × ℕ) → Q → List (α × ℕ) → Prop where
  /-- Zero cycles. -/
  | zero {q : Q} {bs : List (α × ℕ)} : BlockCycles A 0 q bs q bs
  /-- One cycle followed by `k` cycles. -/
  | succ {k : ℕ} {q₁ q₂ q₃ : Q} {bs₁ bs₂ bs₃ : List (α × ℕ)} :
      BlockCycle A q₁ bs₁ q₂ bs₂ →
      BlockCycles A k q₂ bs₂ q₃ bs₃ →
      BlockCycles A (k + 1) q₁ bs₁ q₃ bs₃

/-- Transitivity of `BlockCycles`. -/
theorem BlockCycles.trans {Q α : Type*} {A : NrNFAwtl Q α} {k₁ k₂ : ℕ}
    {q₁ q₂ q₃ : Q} {bs₁ bs₂ bs₃ : List (α × ℕ)}
    (h₁ : BlockCycles A k₁ q₁ bs₁ q₂ bs₂) (h₂ : BlockCycles A k₂ q₂ bs₂ q₃ bs₃) :
    BlockCycles A (k₁ + k₂) q₁ bs₁ q₃ bs₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hc _ ih =>
    rw [Nat.succ_add]
    exact .succ hc (ih h₂)

/-- Every `BlockCycles` induces `NrNFAwtl.Steps`. -/
theorem BlockCycles.toSteps {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂) :
    A.Steps (.running [] q₁ (evalBlocks bs₁)) (.running [] q₂ (evalBlocks bs₂)) := by
  induction h with
  | zero => exact .refl
  | succ hc _ ih => exact hc.toSteps.trans ih

/-- `BlockCycles` preserves block count. -/
theorem BlockCycles.length_eq {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂) :
    bs₂.length = bs₁.length := by
  induction h with
  | zero => rfl
  | succ hc _ ih =>
    rcases hc with ⟨_, _, hr, _, _⟩
    exact ih.trans hr.length_eq

/-- `BlockCycles` preserves block letters. -/
theorem BlockCycles.fst_eq {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂) :
    bs₂.map Prod.fst = bs₁.map Prod.fst := by
  induction h with
  | zero => rfl
  | succ hc _ ih =>
    rcases hc with ⟨_, _, hr, _, _⟩
    exact ih.trans hr.fst_eq

/-- `BlockCycles` is non-increasing on every block length. -/
theorem BlockCycles.snd_le {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂)
    (i : ℕ) (hi : i < bs₁.length) :
    (bs₂[i]'(by rw [h.length_eq]; exact hi)).2 ≤ bs₁[i].2 := by
  induction h with
  | zero => exact le_rfl
  | succ hc hr ih =>
    rcases hc with ⟨_, _, hrun, _, _⟩
    exact (ih (by rw [hrun.length_eq]; exact hi)).trans (hrun.snd_le i hi)

/-- Positivity at the end of `BlockCycles` implies positivity at the start. -/
theorem BlockCycles.pos_of_end_pos {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂)
    (hpos : ∀ p ∈ bs₂, 0 < p.2) : ∀ p ∈ bs₁, 0 < p.2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hle := h.snd_le i hi
  have hpi := hpos (bs₂[i]'(by rw [h.length_eq]; exact hi)) (List.getElem_mem _)
  omega

/-- Shifting block lengths upward preserves `BlockCycles` when all final blocks remain positive. -/
theorem BlockCycles.add_of_pos {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂)
    (hpos : ∀ p ∈ bs₂, 0 < p.2) (ds : List ℕ) :
    BlockCycles A k q₁ (addBlocks bs₁ ds) q₂ (addBlocks bs₂ ds) := by
  induction h with
  | zero => exact .zero
  | succ hc hr ih =>
    exact .succ (hc.add_of_pos (hr.pos_of_end_pos hpos) ds) (ih hpos)

/-- Shifting a single positive block `i` upward preserves `BlockCycles`. -/
theorem BlockCycles.add_at_pos {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ}
    {q₁ q₂ : Q} {bs₁ bs₂ : List (α × ℕ)} (h : BlockCycles A k q₁ bs₁ q₂ bs₂)
    (i t : ℕ) (hi : i < bs₁.length)
    (hpos : 0 < (bs₂[i]'(by rw [h.length_eq]; exact hi)).2) :
    BlockCycles A k q₁ (bs₁.set i (bs₁[i].1, bs₁[i].2 + t))
      q₂ (bs₂.set i ((bs₂[i]'(by rw [h.length_eq]; exact hi)).1,
        (bs₂[i]'(by rw [h.length_eq]; exact hi)).2 + t)) := by
  induction h with
  | zero => exact .zero
  | @succ k₀ q₁' q₂' q₃' bs₁' bs₂' bs₃' hc hr ih =>
    rcases hc with ⟨qe, S, hrun, hEnd, hq₂⟩
    have hi2 : i < bs₂'.length := by rw [hrun.length_eq]; exact hi
    have hpos2 : 0 < (bs₂'[i]'hi2).2 := by
      have hle := hr.snd_le i hi2
      omega
    have hrun' := hrun.add_at_pos i t hi hpos2
    exact .succ ⟨qe, S, hrun', hEnd, hq₂⟩ (ih hi2 hpos)

/-- Determinism of `BlockCycles`. -/
theorem BlockCycles.det {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) {k : ℕ}
    {q₁ q₂ q₃ : Q} {bs₁ bs₂ bs₃ : List (α × ℕ)}
    (h₁ : BlockCycles A k q₁ bs₁ q₂ bs₂) (h₂ : BlockCycles A k q₁ bs₁ q₃ bs₃) :
    q₂ = q₃ ∧ bs₂ = bs₃ := by
  induction h₁ generalizing q₃ bs₃ with
  | zero =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | succ hc _ ih =>
    cases h₂ with
    | succ hc₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hc.det hdet hc₂
      exact ih hr₂

/-- Splitting a `k`-cycle computation at any intermediate cycle `j ≤ k`. -/
theorem blockCycles_split {Q α : Type*} {A : NrNFAwtl Q α} {k : ℕ} {q₀ q₁ : Q}
    {bs₀ bs₁ : List (α × ℕ)} (h : BlockCycles A k q₀ bs₀ q₁ bs₁) (j : ℕ) (hj : j ≤ k) :
    ∃ qj bsj, BlockCycles A j q₀ bs₀ qj bsj ∧ BlockCycles A (k - j) qj bsj q₁ bs₁ := by
  induction h generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact ⟨_, _, .zero, .zero⟩
  | succ hc hr ih =>
    cases j with
    | zero => exact ⟨_, _, .zero, .succ hc hr⟩
    | succ j =>
      obtain ⟨qj, bsj, h₁, h₂⟩ := ih j (by omega)
      exact ⟨qj, bsj, .succ hc h₁, by simpa using h₂⟩

/-- Lift `LetterSteps` into `NrNFAwtl.Steps`. -/
theorem letterSteps_to_steps {Q α : Type*} {A : NrNFAwtl Q α} {x₁ x₂ u₁ u₂ : List α} {q₁ q₂ : Q}
    (h : A.LetterSteps (x₁, q₁, u₁) (x₂, q₂, u₂)) :
    A.Steps (.running x₁ q₁ u₁) (.running x₂ q₂ u₂) := by
  generalize hp₁ : (x₁, q₁, u₁) = p₁ at h
  generalize hp₂ : (x₂, q₂, u₂) = p₂ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing x₁ q₁ u₁ with
  | refl =>
    rw [← hp₁] at hp₂
    cases hp₂
    exact .refl
  | @head a b hstep _ ih =>
    subst hp₁
    rcases b with ⟨xm, qm, um⟩
    obtain ⟨u, ch, v, rfl, hu, ha, hqm, rfl, rfl⟩ := letterStep_cases hstep
    exact .head (.read hu ha hqm) (ih rfl)

/-- Decompose any accepting computation on `evalBlocks bs` into `k` block cycles followed by an
accepting block sweep. -/
theorem steps_accept_evalBlocks {Q α : Type*} {A : NrNFAwtl Q α} {q₀ : Q}
    {bs : List (α × ℕ)} (h : A.Steps (.running [] q₀ (evalBlocks bs)) .accept) :
    ∃ (k : ℕ) (q₁ qf : Q) (bs₁ bsf : List (α × ℕ)),
      BlockCycles A k q₀ bs q₁ bs₁ ∧
      BlocksRun A q₁ bs₁ qf bsf ∧
      A.deltaEnd qf = .accept := by
  obtain ⟨q₁, w₁, qf, wf, hcycs, hsw, hacc⟩ :=
    (NrNFAwtl.steps_accept_iff_cycles A q₀ (evalBlocks bs)).mp h
  suffices ∀ (q : Q) (w : List α),
      Relation.ReflTransGen (fun p₁ p₂ => A.Cycle p₁.1 p₁.2 p₂.1 p₂.2) (q, w) (q₁, w₁) →
      ∀ bs₀, w = evalBlocks bs₀ →
      ∃ k bs₁, BlockCycles A k q bs₀ q₁ bs₁ ∧ w₁ = evalBlocks bs₁ by
    obtain ⟨k, bs₁, hbc, hw₁⟩ := this q₀ (evalBlocks bs) hcycs bs rfl
    rw [hw₁] at hsw
    obtain ⟨bsf, hrun, _⟩ := sweep_evalBlocks_iff.mp hsw
    exact ⟨k, q₁, qf, bs₁, bsf, hbc, hrun, hacc⟩
  intro q w hrel
  generalize hp₁ : (q, w) = p₁ at hrel
  generalize hp₂ : (q₁, w₁) = p₂ at hrel
  induction hrel using Relation.ReflTransGen.head_induction_on generalizing q w with
  | refl =>
    rw [← hp₁] at hp₂
    cases hp₂
    intro bs₀ hw
    exact ⟨0, bs₀, .zero, hw⟩
  | @head a b hstep hrest ih =>
    subst hp₁
    intro bs₀ hw
    rcases b with ⟨qm, wm⟩
    rw [hw] at hstep
    obtain ⟨bsm, hbc, rfl⟩ := cycle_evalBlocks_iff.mp hstep
    obtain ⟨k, bs₁, hrest_bc, hw₁⟩ := ih qm (evalBlocks bsm) rfl bsm rfl
    exact ⟨k + 1, bs₁, .succ hbc hrest_bc, hw₁⟩

/-- A non-empty `BlockCycles` returning to the same state and block word contradicts
`NoInfiniteComp`. -/
theorem noInfiniteComp_not_self_blockCycles {Q α : Type*} {A : NrNFAwtl Q α}
    (hno : A.NoInfiniteComp) {k : ℕ} (hk : 0 < k) {q : Q} {bs : List (α × ℕ)}
    (h : BlockCycles A k q bs q bs) : False := by
  have hcomp : ∀ {n₁ n₂ c₁ c₂ c₃},
      NrNFAwtl.StepsN A n₁ c₁ c₂ → NrNFAwtl.StepsN A n₂ c₂ c₃ →
      NrNFAwtl.StepsN A (n₁ + n₂) c₁ c₃ := by
    intro n₁ n₂ c₁ c₂ c₃ h₁ h₂
    induction h₁ with
    | zero => simpa using h₂
    | succ hs₁ _ ih₁ => rw [Nat.succ_add]; exact .succ hs₁ (ih₁ h₂)
  obtain ⟨m, hm_pos, hm_steps⟩ : ∃ m, 0 < m ∧
      NrNFAwtl.StepsN A m (.running [] q (evalBlocks bs)) (.running [] q (evalBlocks bs)) := by
    cases h with
    | zero => omega
    | succ hc hrest =>
      rcases hc with ⟨qe, S, hrun, hEnd, hq'⟩
      obtain ⟨x', u', hl, hu', heq⟩ := blocksRun_to_sweepBuf hrun [] [] (by simp)
      simp only [List.nil_append] at hl heq
      obtain ⟨n₁, hn₁⟩ := NrNFAwtl.steps_iff_exists_stepsN.mp (letterSteps_to_steps hl)
      have h2 : A.Step (.running x' qe u') (.running [] _ (x' ++ u')) := .restart hu' hEnd hq'
      rw [heq] at h2
      obtain ⟨n₃, hn₃⟩ := NrNFAwtl.steps_iff_exists_stepsN.mp hrest.toSteps
      exact ⟨n₁ + (n₃ + 1), by omega, hcomp hn₁ (.succ h2 hn₃)⟩
  have hextract : ∀ n c₁ c₂, NrNFAwtl.StepsN A n c₁ c₂ →
      ∃ g : Fin (n + 1) → NrNFAwtl.Config Q α,
        g 0 = c₁ ∧ g ⟨n, Nat.lt_succ_self _⟩ = c₂ ∧
        ∀ i : Fin n, A.Step (g i.castSucc) (g i.succ) := by
    intro n c₁ c₂ hsn
    induction hsn with
    | zero => exact ⟨fun _ => _, rfl, rfl, fun i => Fin.elim0 i⟩
    | @succ n₀ c₁' c₂' c₃' hs _ ih =>
      obtain ⟨g, hg0, hgn, hst⟩ := ih
      refine ⟨Fin.cons (α := fun _ => NrNFAwtl.Config Q α) c₁' g, rfl, ?_, fun i => ?_⟩
      · change Fin.cons (α := fun _ => NrNFAwtl.Config Q α) c₁' g
          (Fin.succ ⟨n₀, Nat.lt_succ_self _⟩) = c₃'
        rw [Fin.cons_succ]; exact hgn
      · refine Fin.cases ?_ ?_ i
        · simpa [hg0] using hs
        · intro j; simpa using hst j
  obtain ⟨g, hg0, hgm, hgst⟩ := hextract m _ _ hm_steps
  apply NrNFAwtl.noInfiniteComp_iff.mp hno
  refine ⟨fun n => g ⟨n % m, Nat.lt_succ_of_lt (Nat.mod_lt n hm_pos)⟩, fun n => ?_⟩
  have hmod_step : (n + 1) % m = (n % m + 1) % m := by
    simp [Nat.add_mod]
  by_cases hwrap : n % m + 1 < m
  · have hmod : (n + 1) % m = n % m + 1 := by
      rw [hmod_step, Nat.mod_eq_of_lt hwrap]
    have hs := hgst ⟨n % m, Nat.mod_lt n hm_pos⟩
    simpa [hmod] using hs
  · have heq_last : n % m + 1 = m := by have := Nat.mod_lt n hm_pos; omega
    have hmod : (n + 1) % m = 0 := by
      rw [hmod_step, heq_last, Nat.mod_self]
    have hs := hgst ⟨n % m, Nat.mod_lt n hm_pos⟩
    have hgn_eq : g ⟨n % m + 1, Nat.succ_lt_succ (Nat.mod_lt n hm_pos)⟩ = g 0 := by
      have h1 : (⟨n % m + 1, Nat.succ_lt_succ (Nat.mod_lt n hm_pos)⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq_last
      rw [h1, hgm, hg0]
    simpa [hmod, hgn_eq] using hs

/-- Contiguous-interval core lemma: on alternating `{x, y}` blocks where every block remains
positive, if block `i + 1` is untouched (`bs'[i+1].2 = bs[i+1].2`), then after traversing
blocks `0..i` the automaton reaches a state `q_mid` with `{x, y} ⊆ A.tau q_mid`, and hence
leaves EVERY block `j ≥ i + 1` untouched. -/
theorem BlocksRun.alternating_skip_tail {Q α : Type*} {A : NrNFAwtl Q α} {x y : α}
    {q₁ q₂ : Q} {bs bs' : List (α × ℕ)}
    (hrun : BlocksRun A q₁ bs q₂ bs')
    (hpos : ∀ p ∈ bs', 0 < p.2)
    (hxy_mem : ∀ p ∈ bs, p.1 = x ∨ p.1 = y)
    (halt : ∀ i (hi : i + 1 < bs.length), bs[i].1 ≠ bs[i + 1].1)
    {i : ℕ} (hi : i + 1 < bs.length)
    (huntouched : (bs'[i + 1]'(by rw [hrun.length_eq]; exact hi)).2 = bs[i + 1].2) :
    ∃ q_mid, x ∈ A.tau q_mid ∧ y ∈ A.tau q_mid ∧
      BlocksRun A q₁ (bs.take (i + 1)) q_mid (bs'.take (i + 1)) ∧
      bs'.drop (i + 1) = bs.drop (i + 1) ∧ q₂ = q_mid := by
  have hsplit : bs = bs.take (i + 1) ++ bs.drop (i + 1) := (List.take_append_drop (i + 1) bs).symm
  have hrun_split : BlocksRun A q₁ (bs.take (i + 1) ++ bs.drop (i + 1)) q₂ bs' := by
    rwa [← hsplit]
  obtain ⟨q_mid, pref', suf', hcs, hpref, hsuf⟩ := BlocksRun.append_iff.mp hrun_split
  have hpref_len : pref'.length = i + 1 := by
    rw [hpref.length_eq, List.length_take]
    omega
  have hpref_eq : pref' = bs'.take (i + 1) := by
    rw [hcs, List.take_left' hpref_len]
  have hsuf_eq : suf' = bs'.drop (i + 1) := by
    rw [hcs, List.drop_left' hpref_len]
  have htake_split : bs.take (i + 1) = bs.take i ++ [bs[i]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  have hpref' : BlocksRun A q₁ (bs.take i ++ [bs[i]'(by omega)]) q_mid pref' := by
    rwa [← htake_split]
  obtain ⟨q_bi, p₁, p₂, hp_eq, hp1_run, hbi⟩ := BlocksRun.append_iff.mp hpref'
  have hbi_eq : bs[i]'(by omega) = ((bs[i]'(by omega)).1, (bs[i]'(by omega)).2) := rfl
  rw [hbi_eq] at hbi
  cases hbi with
  | @cons _ _ k_i' _ _ _ _ _ hbi_run hbi_nil =>
    cases hbi_nil
    have hlen_p1 : p₁.length = i := by
      rw [hp1_run.length_eq, List.length_take]; omega
    have hbi_kpos : 0 < k_i' :=
      hpos ((bs[i]'(by omega)).1, k_i') (by simp [hcs, hp_eq])
    have hτ_i : bs[i].1 ∈ A.tau q_mid := hbi_run.tau_of_pos hbi_kpos
    have hdrop_cons : bs.drop (i + 1) = (bs[i + 1].1, bs[i + 1].2) :: bs.drop (i + 2) :=
      List.drop_eq_getElem_cons hi
    rw [hdrop_cons] at hsuf
    cases hsuf with
    | @cons _ _ k_next' _ q_next _ _ suf_tail hb_next hrest_suf =>
      have hk_eq : k_next' = bs[i + 1].2 := by
        have hidx : (bs'[i + 1]'(by rw [hrun.length_eq]; exact hi)) = (bs[i + 1].1, k_next') := by
          simp only [hcs]
          rw [List.getElem_append_right (by omega)]
          simp [hpref_len]
        have h2 := congrArg Prod.snd hidx
        omega
      have hpos_next : 0 < bs[i + 1].2 := by
        rw [← huntouched]
        exact hpos _ (List.getElem_mem _)
      have hτ_next : bs[i + 1].1 ∈ A.tau q_mid := by
        have hb_eq : BlockRun A bs[i + 1].1 q_mid bs[i + 1].2 q_next bs[i + 1].2 := by
          rwa [hk_eq] at hb_next
        exact (hb_eq.eq_of_eq).2 hpos_next
      have hboth : x ∈ A.tau q_mid ∧ y ∈ A.tau q_mid := by
        have h1 := hxy_mem (bs[i]'(by omega)) (List.getElem_mem _)
        have h2 := hxy_mem (bs[i + 1]'hi) (List.getElem_mem _)
        have hne := halt i hi
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (hne (h1.trans h2.symm))
        · exact ⟨h1 ▸ hτ_i, h2 ▸ hτ_next⟩
        · exact ⟨h2 ▸ hτ_next, h1 ▸ hτ_i⟩
        · exact False.elim (hne (h1.trans h2.symm))
      have hall_drop : ∀ p ∈ bs.drop (i + 1), p.1 ∈ A.tau q_mid := by
        intro p hp
        rcases hxy_mem p (List.mem_of_mem_drop hp) with hpx | hpy
        · exact hpx ▸ hboth.1
        · exact hpy ▸ hboth.2
      have hsuf_orig :
          BlocksRun A q_mid (bs.drop (i + 1)) q₂ ((bs[i + 1].1, k_next') :: suf_tail) := by
        rw [hdrop_cons]
        exact .cons hb_next hrest_suf
      obtain ⟨hq2, hsuf_id⟩ := hsuf_orig.eq_of_all_tau hall_drop
      exact ⟨q_mid, hboth.1, hboth.2, hpref_eq ▸ hpref, hsuf_eq ▸ hsuf_id, hq2⟩

end Papers.arxiv_2208_14729
