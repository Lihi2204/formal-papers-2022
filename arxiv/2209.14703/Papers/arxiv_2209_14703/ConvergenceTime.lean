module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Fully Lattice Linear Algorithms", arXiv:2209.14703v1, https://arxiv.org/abs/2209.14703v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.Termination
public import Papers.arxiv_2209_14703.LatticeLinear
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Convergence Time in Traversing a Lattice of States

This module formalizes Section 5 of Arya Tanmay Gupta and Sandeep S Kulkarni,
*Fully Lattice Linear Algorithms* (`arXiv:2209.14703`):

- **Theorem 2** (`theorem:general-convergence-time`, `main.tex:403-409`): an LLTS on `n`
  processes, each with domain size at most `m`, converges in at most `n * (m - 1)` moves.
- **Corollary 1** (`corollary:convergence-time-ll-multivariable`, `main.tex:411-416`): when
  each of `n` nodes has at most `r` variables `var₁.i, ..., varᵣ.i` (of domain sizes
  `m'₁, ..., m'ᵣ`) contributing independently to the lattice, the LLTS converges in at most
  `n * ∑ j, (m' j - 1)` moves.

We first establish a general pigeonhole move bound (`length_le_sum_card_sub_one_of_no_revisit`)
matching the proof of Theorem 2 (`main.tex:407-409`): in any finite execution where each step
changes at least one coordinate and no coordinate ever revisits an earlier local value, the
number of moves is at most `∑ i, (Fintype.card (D i) - 1)`. This immediately yields Theorem 2,
Corollary 1, and (in `MinimalDominatingSet.lean`, via Lemma 1) Corollary 2.

## Main results

- `Papers.«arxiv-2209.14703».length_le_sum_card_sub_one_of_no_revisit`: pigeonhole upper bound
  on any execution with no coordinate revisits.
- `Papers.«arxiv-2209.14703».theorem_general_convergence_time`: Theorem 2 — every execution
  in a `<`-lattice on `n` processes with domain size `≤ m` takes at most `n * (m - 1)` moves.
- `Papers.«arxiv-2209.14703».theorem_general_convergence_time_boundedUpTo`: `Cslib.LTS.BoundedUpTo`
  form of Theorem 2 (strictly `< n * (m - 1) + 1` moves).
- `Papers.«arxiv-2209.14703».theorem_general_convergence_time_reaches_supremum`: every state
  in a `<`-lattice on `n` processes with domain size `≤ m` reaches the unique supremum
  (terminal state) in at most `n * (m - 1)` moves.
- `Papers.«arxiv-2209.14703».corollary_convergence_time_multivariable`: Corollary 1 —
  multivariable convergence bound `n * ∑ j, (m' j - 1)`.
-/

public section

namespace Papers.arxiv_2209_14703

open Cslib

universe u v w

section PigeonholeBound

variable {V : Type u} {D : V → Type v}

/-- An execution sequence `ss` of global states has *no coordinate revisit* if whenever a
coordinate `i` changes between two indices `a < b`, it never returns to its earlier value
`ss[a] i` at any later index `c > b`. -/
def ExecutionNoRevisit (ss : List (∀ i : V, D i)) : Prop :=
  ∀ (i : V) (a b c : ℕ) (_ : a < b) (_ : b < c) (_ : c < ss.length),
    ss[a] i ≠ ss[b] i → ss[c] i ≠ ss[a] i

/-- Semantic characterization of `ExecutionNoRevisit`. -/
theorem executionNoRevisit_iff (ss : List (∀ i : V, D i)) :
    ExecutionNoRevisit ss ↔
      ∀ (i : V) (a b c : ℕ) (_ : a < b) (_ : b < c) (_ : c < ss.length),
        ss[a] i ≠ ss[b] i → ss[c] i ≠ ss[a] i := by
  rfl

/-- In a sequence `ss` with no coordinate revisits, the indices `k` at which coordinate `i`
changes (`ss[k] i ≠ ss[k + 1] i`) number at most `Fintype.card (D i) - 1`. -/
theorem card_change_steps_le (i : V) [Fintype (D i)] [DecidableEq (D i)]
    {ss : List (∀ j : V, D j)} (hpos : 0 < ss.length) (hnorev : ExecutionNoRevisit ss) :
    (Finset.univ.filter fun k : Fin (ss.length - 1) ↦
      ss[k.val] i ≠ ss[k.val + 1] i).card ≤ Fintype.card (D i) - 1 := by
  set S := Finset.univ.filter fun k : Fin (ss.length - 1) ↦ ss[k.val] i ≠ ss[k.val + 1] i
  let f : Option {k : Fin (ss.length - 1) // k ∈ S} → D i := fun x ↦
    match x with
    | none => ss[0] i
    | some ⟨k, _⟩ => ss[k.val + 1] i
  have hget : ∀ {a b : ℕ} (ha : a < ss.length) (hb : b < ss.length), a = b → ss[a] i = ss[b] i := by
    rintro a b ha hb rfl; rfl
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | ⟨k₁, hk₁⟩) (⟨⟩ | ⟨k₂, hk₂⟩) heq
    · rfl
    · exfalso
      have hk₂' : ss[k₂.val] i ≠ ss[k₂.val + 1] i := (Finset.mem_filter.mp hk₂).2
      rcases Nat.eq_zero_or_pos k₂.val with h0 | hpos2
      · have h0' : ss[k₂.val] i = ss[0] i := hget (by omega) hpos h0
        exact hk₂' (h0'.trans heq)
      · have hne0 : ss[k₂.val + 1] i ≠ ss[0] i := by
          by_cases h0k : ss[0] i = ss[k₂.val] i
          · rw [h0k]
            exact hk₂'.symm
          · exact hnorev i 0 k₂.val (k₂.val + 1) hpos2 (Nat.lt_succ_self _)
              (by omega) h0k
        exact hne0 heq.symm
    · exfalso
      have hk₁' : ss[k₁.val] i ≠ ss[k₁.val + 1] i := (Finset.mem_filter.mp hk₁).2
      rcases Nat.eq_zero_or_pos k₁.val with h0 | hpos1
      · have h0' : ss[k₁.val] i = ss[0] i := hget (by omega) hpos h0
        exact hk₁' (h0'.trans heq.symm)
      · have hne0 : ss[k₁.val + 1] i ≠ ss[0] i := by
          by_cases h0k : ss[0] i = ss[k₁.val] i
          · rw [h0k]
            exact hk₁'.symm
          · exact hnorev i 0 k₁.val (k₁.val + 1) hpos1 (Nat.lt_succ_self _)
              (by omega) h0k
        exact hne0 heq
    · congr 1
      apply Subtype.ext
      by_contra hne
      have hne_val : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
      have hk₁' : ss[k₁.val] i ≠ ss[k₁.val + 1] i := (Finset.mem_filter.mp hk₁).2
      have hk₂' : ss[k₂.val] i ≠ ss[k₂.val + 1] i := (Finset.mem_filter.mp hk₂).2
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : ss[k₂.val + 1] i ≠ ss[k₁.val + 1] i := by
          by_cases hmid : ss[k₁.val + 1] i = ss[k₂.val] i
          · rw [hmid]
            exact hk₂'.symm
          · have hlt' : k₁.val + 1 < k₂.val :=
              lt_of_le_of_ne (Nat.succ_le_of_lt hlt) fun h ↦ hmid (hget (by omega) (by omega) h)
            exact hnorev i (k₁.val + 1) k₂.val (k₂.val + 1)
              hlt' (Nat.lt_succ_self _) (by omega) hmid
        exact h1 heq.symm
      · have h2 : ss[k₁.val + 1] i ≠ ss[k₂.val + 1] i := by
          by_cases hmid : ss[k₂.val + 1] i = ss[k₁.val] i
          · rw [hmid]
            exact hk₁'.symm
          · have hlt' : k₂.val + 1 < k₁.val :=
              lt_of_le_of_ne (Nat.succ_le_of_lt hgt) fun h ↦ hmid (hget (by omega) (by omega) h)
            exact hnorev i (k₂.val + 1) k₁.val (k₁.val + 1)
              hlt' (Nat.lt_succ_self _) (by omega) hmid
        exact h2 heq
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_option, Fintype.card_coe] at hcard
  omega

/-- General pigeonhole convergence bound (proof engine of Theorem 2, `main.tex:407-409`):
if every transition in a finite execution changes at least one coordinate and no coordinate
ever revisits an earlier state, then the number of moves is at most
`∑ i : V, (Fintype.card (D i) - 1)`. -/
theorem length_le_sum_card_sub_one_of_no_revisit [Fintype V] [∀ i, Fintype (D i)]
    {ss : List (∀ i : V, D i)} (hpos : 0 < ss.length)
    (hstep : ∀ k (_ : k < ss.length - 1),
      ∃ i : V, ss[k] i ≠ ss[k + 1] i)
    (hnorev : ExecutionNoRevisit ss) :
    ss.length - 1 ≤ ∑ i : V, (Fintype.card (D i) - 1) := by
  classical
  let stepSet : V → Finset (Fin (ss.length - 1)) := fun i ↦
    Finset.univ.filter fun k : Fin (ss.length - 1) ↦ ss[k.val] i ≠ ss[k.val + 1] i
  have hcov : (Finset.univ : Finset (Fin (ss.length - 1))) ⊆ Finset.univ.biUnion stepSet := by
    intro k _
    obtain ⟨i, hi⟩ := hstep k.val k.isLt
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi⟩⟩
  calc ss.length - 1
      = (Finset.univ : Finset (Fin (ss.length - 1))).card := by simp
    _ ≤ (Finset.univ.biUnion stepSet).card := Finset.card_le_card hcov
    _ ≤ ∑ i : V, (stepSet i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : V, (Fintype.card (D i) - 1) :=
      Finset.sum_le_sum fun i _ ↦ card_change_steps_le i hpos hnorev

/-- Any execution in which every step is nondecreasing in the product partial order
automatically has no coordinate revisits. -/
theorem executionNoRevisit_of_monotone [∀ i, PartialOrder (D i)]
    {ss : List (∀ i : V, D i)}
    (hmono : ∀ k (_ : k + 1 < ss.length), ss[k] ≤ ss[k + 1]) :
    ExecutionNoRevisit ss := by
  have hle : ∀ a b (_ : a ≤ b) (_ : b < ss.length), ss[a] ≤ ss[b] := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hb)) (hmono b hb)
  intro i a b c hab hbc hc hne heq
  have h1 : ss[a] i ≤ ss[b] i := hle a b (le_of_lt hab) (lt_trans hbc hc) i
  have h2 : ss[b] i ≤ ss[c] i := hle b c (le_of_lt hbc) hc i
  have hlt : ss[a] i < ss[b] i := lt_of_le_of_ne h1 hne
  have hlt' : ss[a] i < ss[c] i := lt_of_lt_of_le hlt h2
  exact ne_of_gt hlt' heq

end PigeonholeBound

section TheoremGeneralConvergenceTime

variable {V : Type u} {D : V → Type v} {A : Type w}

/-- **Theorem 2** (`theorem:general-convergence-time`, `main.tex:403-409`):
Given a `<`-lattice (LLTS) on `n = Fintype.card V` processes, where each process has a finite
domain of size at most `m`, every multi-step execution starting inside the `<`-lattice has
length at most `n * (m - 1)` moves. -/
theorem theorem_general_convergence_time [Fintype V] [∀ i, Fintype (D i)]
    {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)}
    (hlat : FormsLtLattice lts S) {m : ℕ} (hm : ∀ i : V, Fintype.card (D i) ≤ m)
    {s₀ s' : ∀ i : V, D i} {μs : List A}
    (hs₀ : s₀ ∈ S) (hmtr : lts.MTr s₀ μs s') :
    μs.length ≤ Fintype.card V * (m - 1) := by
  obtain ⟨ord, hwith⟩ := formsLtLattice_iff.mp hlat
  let _ : ∀ i, LinearOrder (D i) := ord
  obtain ⟨ss, hex⟩ := LTS.Execution.of_mTr hmtr
  have hlen : ss.length = μs.length + 1 := hex.length
  have hmem : ∀ k (hk : k < ss.length), ss[k] ∈ S := by
    intro k hk
    have htake := hex.take k hk
    exact hwith.mTr_mem hs₀ htake.to_mTr
  have htr_lt : ∀ k (hk : k + 1 < ss.length), ss[k] < ss[k + 1] := by
    intro k hk
    have hk' : k < μs.length := by omega
    have htr := hex.trans k hk'
    exact hwith.tr_lt (hmem k (Nat.lt_of_succ_lt hk)) htr
  have hnorev : ExecutionNoRevisit ss :=
    executionNoRevisit_of_monotone fun k hk ↦ le_of_lt (htr_lt k hk)
  have hstep : ∀ k (hk : k < ss.length - 1), ∃ i : V, ss[k] i ≠ ss[k + 1] i := by
    intro k hk
    have hlt := htr_lt k (by omega)
    rw [Pi.lt_def] at hlt
    obtain ⟨_, i, hi⟩ := hlt
    exact ⟨i, ne_of_lt hi⟩
  have hbound := length_le_sum_card_sub_one_of_no_revisit hex.length_ss_pos hstep hnorev
  have hsum : ∑ i : V, (Fintype.card (D i) - 1) ≤ Fintype.card V * (m - 1) := by
    calc ∑ i : V, (Fintype.card (D i) - 1)
        ≤ ∑ _i : V, (m - 1) := Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (hm i) 1
      _ = Fintype.card V * (m - 1) := by simp
  omega

/-- **Theorem 2 (`Cslib.LTS.BoundedUpTo` form)**: when the entire global state space forms a
`<`-lattice on `n` processes with domain sizes `≤ m`, every execution has length strictly less
than `n * (m - 1) + 1` (i.e. at most `n * (m - 1)` moves), so the LTS is bounded and
terminating. -/
theorem theorem_general_convergence_time_boundedUpTo [Fintype V] [∀ i, Fintype (D i)]
    {lts : LTS (∀ i : V, D i) A}
    (hlat : FormsLtLattice lts Set.univ) {m : ℕ} (hm : ∀ i : V, Fintype.card (D i) ≤ m) :
    lts.BoundedUpTo (Fintype.card V * (m - 1) + 1) := by
  intro s₀ μs s' hmtr
  have hbd := theorem_general_convergence_time hlat hm (Set.mem_univ s₀) hmtr
  omega

/-- **Theorem 2 (convergence to the supremum)**: starting from any state `s₀ ∈ S` of a
`<`-lattice on `n` processes with domain size `≤ m`, the acting algorithm converges in at most
`n * (m - 1)` moves to the unique supremum (greatest / terminal state) of `S`. -/
theorem theorem_general_convergence_time_reaches_supremum [Fintype V] [∀ i, Fintype (D i)]
    {ord : ∀ i : V, LinearOrder (D i)} {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)}
    (hwith : IsLtLatticeWith ord lts S) {m : ℕ} (hm : ∀ i : V, Fintype.card (D i) ≤ m)
    {s₀ : ∀ i : V, D i} (hs₀ : s₀ ∈ S) :
    ∃ (μs : List A) (t : ∀ i : V, D i),
      lts.MTr s₀ μs t ∧ μs.length ≤ Fintype.card V * (m - 1) ∧
      lts.IsTerminal t ∧
      @IsGreatest (∀ i : V, D i)
        (@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder).toLE S t := by
  classical
  have hlat : FormsLtLattice lts S := formsLtLattice_iff.mpr ⟨ord, hwith⟩
  have hmax : ∀ (k : ℕ) (s : ∀ i : V, D i) (μs : List A),
      lts.MTr s₀ μs s → k + μs.length = Fintype.card V * (m - 1) →
      ∃ (μs' : List A) (t : ∀ i : V, D i),
        lts.MTr s₀ μs' t ∧ lts.IsTerminal t := by
    intro k
    induction k with
    | zero =>
      intro s μs hmtr hlen
      refine ⟨μs, s, hmtr, ?_⟩
      intro a s' htr
      have hmtr' := LTS.MTr.stepR lts hmtr htr
      have hbd := theorem_general_convergence_time hlat hm hs₀ hmtr'
      simp only [List.length_append, List.length_singleton] at hbd
      omega
    | succ k ih =>
      intro s μs hmtr hlen
      by_cases hterm : lts.IsTerminal s
      · exact ⟨μs, s, hmtr, hterm⟩
      · have hex : ∃ a s', lts.Tr s a s' := by
          by_contra hno
          exact hterm fun a s' htr ↦ hno ⟨a, s', htr⟩
        obtain ⟨a, s', htr⟩ := hex
        have hmtr' := LTS.MTr.stepR lts hmtr htr
        have hlen' : k + (μs ++ [a]).length = Fintype.card V * (m - 1) := by
          simp only [List.length_append, List.length_singleton]
          omega
        exact ih s' (μs ++ [a]) hmtr' hlen'
  obtain ⟨μs, t, hmtr, hterm⟩ :=
    hmax (Fintype.card V * (m - 1)) s₀ [] LTS.MTr.refl (by simp)
  have hbd := theorem_general_convergence_time hlat hm hs₀ hmtr
  have htS : t ∈ S := hwith.mTr_mem hs₀ hmtr
  exact ⟨μs, t, hmtr, hbd, hterm, hwith.isGreatest_of_isTerminal htS hterm⟩

end TheoremGeneralConvergenceTime

section CorollaryMultivariable

variable {V : Type u} {r : ℕ} {Var : V → Fin r → Type v} {Aux : V → Type v} {A : Type w}

/-- Multi-variable node state: each node `i` stores `r` lattice-contributing variables
`var i j : Var i j` together with optional non-contributing auxiliary state `aux i : Aux i`. -/
@[ext]
structure MultiVarState (V : Type u) (r : ℕ) (Var : V → Fin r → Type v)
    (Aux : V → Type v) where
  /-- The `r` variables at each node that contribute independently to the lattice order. -/
  var : ∀ (i : V) (j : Fin r), Var i j
  /-- Optional auxiliary local state that does not contribute to the lattice order. -/
  aux : ∀ i : V, Aux i

/-- An LTS on multi-variable node states respects the independent product order on the `r`
contributing variables if every transition leaves all contributing variables nondecreasing and
strictly increases at least one contributing variable `(i, j)`. -/
def IsIndependentMultiVarLLTS (ord : ∀ (i : V) (j : Fin r), LinearOrder (Var i j))
    (lts : LTS (MultiVarState V r Var Aux) A) (S : Set (MultiVarState V r Var Aux)) : Prop :=
  (∀ ⦃s⦄, s ∈ S → ∀ ⦃a s'⦄, lts.Tr s a s' → s' ∈ S) ∧
  (∀ ⦃s⦄, s ∈ S → ∀ ⦃a s'⦄, lts.Tr s a s' →
    (∀ i j, (ord i j).le (s.var i j) (s'.var i j)) ∧
    ∃ i j, (ord i j).lt (s.var i j) (s'.var i j))

/-- **Corollary 1** (`corollary:convergence-time-ll-multivariable`, `main.tex:411-416`):
When each of `n = Fintype.card V` nodes has `r` variables `var₁.i, ..., varᵣ.i` (with domain
sizes at most `m' j`) contributing independently to the construction of the lattice, every
execution starting in `S` takes at most `n * ∑ j : Fin r, (m' j - 1)` moves. -/
theorem corollary_convergence_time_multivariable [Fintype V] [∀ i j, Fintype (Var i j)]
    {ord : ∀ (i : V) (j : Fin r), LinearOrder (Var i j)}
    {lts : LTS (MultiVarState V r Var Aux) A} {S : Set (MultiVarState V r Var Aux)}
    (hllts : IsIndependentMultiVarLLTS ord lts S)
    {m' : Fin r → ℕ} (hm' : ∀ i j, Fintype.card (Var i j) ≤ m' j)
    {s₀ s' : MultiVarState V r Var Aux} {μs : List A}
    (hs₀ : s₀ ∈ S) (hmtr : lts.MTr s₀ μs s') :
    μs.length ≤ Fintype.card V * ∑ j : Fin r, (m' j - 1) := by
  obtain ⟨hclosed, hinc⟩ := hllts
  let _ : ∀ p : V × Fin r, PartialOrder (Var p.1 p.2) := fun p ↦ (ord p.1 p.2).toPartialOrder
  obtain ⟨ss, hex⟩ := LTS.Execution.of_mTr hmtr
  have hmem_mTr : ∀ ⦃u v : MultiVarState V r Var Aux⦄ {l : List A},
      lts.MTr u l v → u ∈ S → v ∈ S := by
    intro u v l hm hu
    induction hm with
    | refl => exact hu
    | stepL htr _ ih => exact ih (hclosed hu htr)
  have hmem : ∀ k (hk : k < ss.length), ss[k] ∈ S := fun k hk ↦
    hmem_mTr (hex.take k hk).to_mTr hs₀
  let proj : List (∀ p : V × Fin r, Var p.1 p.2) := ss.map fun s p ↦ s.var p.1 p.2
  have hproj_len : proj.length = ss.length := List.length_map _
  have hmono : ∀ k (hk : k + 1 < proj.length), proj[k] ≤ proj[k + 1] := by
    intro k hk
    have hk_ss : k + 1 < ss.length := by omega
    have hk_mu : k < μs.length := by have := hex.length; omega
    have htr := hex.trans k hk_mu
    have ⟨hle, _⟩ := hinc (hmem k (Nat.lt_of_succ_lt hk_ss)) htr
    intro p
    simp only [proj, List.getElem_map]
    exact hle p.1 p.2
  have hnorev : ExecutionNoRevisit proj := executionNoRevisit_of_monotone hmono
  have hstep : ∀ k (hk : k < proj.length - 1),
      ∃ p : V × Fin r, proj[k] p ≠ proj[k + 1] p := by
    intro k hk
    have hk_ss : k + 1 < ss.length := by omega
    have hk_mu : k < μs.length := by have := hex.length; omega
    have htr := hex.trans k hk_mu
    have ⟨_, i, j, hlt⟩ := hinc (hmem k (Nat.lt_of_succ_lt hk_ss)) htr
    refine ⟨(i, j), ?_⟩
    simp only [proj, List.getElem_map]
    exact ne_of_lt hlt
  have hbound := length_le_sum_card_sub_one_of_no_revisit
    (by rw [hproj_len]; exact hex.length_ss_pos) hstep hnorev
  have hsum : ∑ p : V × Fin r, (Fintype.card (Var p.1 p.2) - 1) ≤
      Fintype.card V * ∑ j : Fin r, (m' j - 1) := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : V, ∑ j : Fin r, (Fintype.card (Var i j) - 1)
        ≤ ∑ _i : V, ∑ j : Fin r, (m' j - 1) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ Nat.sub_le_sub_right (hm' i j) 1
      _ = Fintype.card V * ∑ j : Fin r, (m' j - 1) := by simp
  have hlen_eq : ss.length = μs.length + 1 := hex.length
  omega

/-- **Corollary 1 (`Cslib.LTS.BoundedUpTo` form)**: on `Set.univ`, every execution of a
multi-variable independent LLTS has length strictly less than `n * ∑ j, (m' j - 1) + 1`. -/
theorem corollary_convergence_time_multivariable_boundedUpTo
    [Fintype V] [∀ i j, Fintype (Var i j)]
    {ord : ∀ (i : V) (j : Fin r), LinearOrder (Var i j)}
    {lts : LTS (MultiVarState V r Var Aux) A}
    (hllts : IsIndependentMultiVarLLTS ord lts Set.univ)
    {m' : Fin r → ℕ} (hm' : ∀ i j, Fintype.card (Var i j) ≤ m' j) :
    lts.BoundedUpTo (Fintype.card V * ∑ j : Fin r, (m' j - 1) + 1) := by
  intro s₀ μs s' hmtr
  have hbd := corollary_convergence_time_multivariable hllts hm' (Set.mem_univ s₀) hmtr
  omega

end CorollaryMultivariable

end Papers.arxiv_2209_14703
