module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import Papers.arxiv_2207_04321.TarjanDFS

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Subroutines for Algorithm 1 and Augmentation

This module defines the shared memory layout `Algo1Ctx` and the linear-time `Memory.Prog`
subroutines used in the `O(n m)` Word-RAM formalization of Theorem 2.4 and Lemma 2.5 from Raed
Jaberi, *Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`).

## Main definitions

- `Algo1Ctx`, `Algo1Ctx.equiv`, `algo1Scratch`, `Algo1Fits`, `algo1End`: shared scratch memory
  layout and word-width envelope.
- `copyRange`: linear-time array copy primitive.
- `RevCSRSpec`, `transposeCSRProg`: 3-pass `O(n + m)` CSR transposition.

## Main results

- `copyRange_realizes`, `copyRange_spec`, `memoryCost_copyRange_le`, `validHistory_copyRange`.
- `transposeCSRProg_realizes`, `transposeCSRProg_spec`, `memoryCost_transposeCSRProg_le`,
  `validHistory_transposeCSRProg`, `preservesAt_transposeCSRProg`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 1. Shared Scratch Memory Layout (`Algo1Ctx`) and `copyRange` -/

section LayoutAndCopy

/-- Shared memory layout for Algorithm 1 and the augmentation loop: `n` vertices, `m` input arcs,
capacity `evCap` for the maintained arc list `(evSrc, evDst)`, input CSR at `(inOff, inArc)`,
and scratch memory starting at `base`. -/
structure Algo1Ctx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of input CSR arcs `m`. -/
  m : ℕ
  /-- Capacity of the maintained arc-list buffers `evSrc` and `evDst`. -/
  evCap : ℕ
  /-- Base address of the input CSR offset array (`n + 1` words). -/
  inOff : ℕ
  /-- Base address of the input CSR arc-target array (`m` words). -/
  inArc : ℕ
  /-- Base address of the allocated scratch region. -/
  base : ℕ

/-- Equivalence between `Algo1Ctx` and its six `ℕ` fields for `WordEncoding`. -/
@[expose] def Algo1Ctx.equiv : Algo1Ctx ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun c := (c.n, c.m, c.evCap, c.inOff, c.inArc, c.base)
  invFun := fun (n, m, evCap, inOff, inArc, base) => ⟨n, m, evCap, inOff, inArc, base⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Word encoding of `Algo1Ctx`. -/
instance instWordEncodingAlgo1Ctx : WordEncoding Algo1Ctx :=
  .ofEquiv Algo1Ctx.equiv

/-- Address of arc source `i` (`i < c.evCap`). -/
abbrev evSrcAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + i

/-- Address of arc destination `i` (`i < c.evCap`). -/
abbrev evDstAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + c.evCap + i

/-- Address of reverse CSR offset `i` (`i ≤ c.n`). -/
abbrev revOffAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 2 * c.evCap + i

/-- Address of reverse CSR arc `i` (`i < c.m`). -/
abbrev revArcAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 2 * c.evCap + c.n + 1 + i

/-- Address of undirected CSR offset `i` (`i ≤ c.n`). -/
abbrev uOffAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 2 * c.evCap + c.n + 1 + c.m + i

/-- Address of undirected CSR neighbor `i` (`i < 2 * c.evCap`). -/
abbrev uAdjAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 2 * c.evCap + 2 * c.n + 2 + c.m + i

/-- Address of DFS discovery/visited time `i` (`i < c.n`). -/
abbrev discAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 2 * c.n + 2 + c.m + i

/-- Address of Tarjan low-link value `i` (`i < c.n`). -/
abbrev lowAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 3 * c.n + 2 + c.m + i

/-- Address of DFS parent `i` (`i < c.n`). -/
abbrev parAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 4 * c.n + 2 + c.m + i

/-- Address of DFS scan cursor `i` (`i < c.n`). -/
abbrev ptrAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 5 * c.n + 2 + c.m + i

/-- Address of explicit DFS stack slot `i` (`i < c.n`). -/
abbrev stkAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 6 * c.n + 2 + c.m + i

/-- Address of cut-avoiding component flag `i` (`i < c.n`). -/
abbrev compAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 7 * c.n + 2 + c.m + i

/-- Address of DFS root-child counter `i` (`i < c.n`). -/
abbrev childAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 8 * c.n + 2 + c.m + i

/-- Address of counting-sort cursor `i` (`i < c.n`). -/
abbrev curAddr (c : Algo1Ctx) (i : ℕ) : ℕ := c.base + 4 * c.evCap + 9 * c.n + 2 + c.m + i

/-- Total scratch words required by `Algo1Ctx`. -/
abbrev algo1Scratch (n m evCap : ℕ) : ℕ := 4 * evCap + 10 * n + 2 + m

/-- End address of the `Algo1Ctx` scratch region. -/
abbrev algo1End (c : Algo1Ctx) : ℕ := c.base + algo1Scratch c.n c.m c.evCap

/-- Layout separation and word-width fit predicate for `Algo1Ctx`. -/
abbrev Algo1Fits (w : ℕ) (c : Algo1Ctx) : Prop :=
  c.inOff + c.n + 1 ≤ c.inArc ∧ c.inArc + c.m ≤ c.base ∧
    Fits w (c.base + algo1Scratch c.n c.m c.evCap + 16)

/-- Characterization of `evSrcAddr`. -/
theorem evSrcAddr_eq (c : Algo1Ctx) (i : ℕ) : evSrcAddr c i = c.base + i := rfl

/-- Characterization of `evDstAddr`. -/
theorem evDstAddr_eq (c : Algo1Ctx) (i : ℕ) : evDstAddr c i = c.base + c.evCap + i := rfl

/-- Characterization of `revOffAddr`. -/
theorem revOffAddr_eq (c : Algo1Ctx) (i : ℕ) : revOffAddr c i = c.base + 2 * c.evCap + i := rfl

/-- Characterization of `revArcAddr`. -/
theorem revArcAddr_eq (c : Algo1Ctx) (i : ℕ) :
    revArcAddr c i = c.base + 2 * c.evCap + c.n + 1 + i := rfl

/-- Characterization of `uOffAddr`. -/
theorem uOffAddr_eq (c : Algo1Ctx) (i : ℕ) :
    uOffAddr c i = c.base + 2 * c.evCap + c.n + 1 + c.m + i := rfl

/-- Characterization of `uAdjAddr`. -/
theorem uAdjAddr_eq (c : Algo1Ctx) (i : ℕ) :
    uAdjAddr c i = c.base + 2 * c.evCap + 2 * c.n + 2 + c.m + i := rfl

/-- Characterization of `discAddr`. -/
theorem discAddr_eq (c : Algo1Ctx) (i : ℕ) :
    discAddr c i = c.base + 4 * c.evCap + 2 * c.n + 2 + c.m + i := rfl

/-- Characterization of `lowAddr`. -/
theorem lowAddr_eq (c : Algo1Ctx) (i : ℕ) :
    lowAddr c i = c.base + 4 * c.evCap + 3 * c.n + 2 + c.m + i := rfl

/-- Characterization of `parAddr`. -/
theorem parAddr_eq (c : Algo1Ctx) (i : ℕ) :
    parAddr c i = c.base + 4 * c.evCap + 4 * c.n + 2 + c.m + i := rfl

/-- Characterization of `ptrAddr`. -/
theorem ptrAddr_eq (c : Algo1Ctx) (i : ℕ) :
    ptrAddr c i = c.base + 4 * c.evCap + 5 * c.n + 2 + c.m + i := rfl

/-- Characterization of `stkAddr`. -/
theorem stkAddr_eq (c : Algo1Ctx) (i : ℕ) :
    stkAddr c i = c.base + 4 * c.evCap + 6 * c.n + 2 + c.m + i := rfl

/-- Characterization of `compAddr`. -/
theorem compAddr_eq (c : Algo1Ctx) (i : ℕ) :
    compAddr c i = c.base + 4 * c.evCap + 7 * c.n + 2 + c.m + i := rfl

/-- Characterization of `childAddr`. -/
theorem childAddr_eq (c : Algo1Ctx) (i : ℕ) :
    childAddr c i = c.base + 4 * c.evCap + 8 * c.n + 2 + c.m + i := rfl

/-- Characterization of `curAddr`. -/
theorem curAddr_eq (c : Algo1Ctx) (i : ℕ) :
    curAddr c i = c.base + 4 * c.evCap + 9 * c.n + 2 + c.m + i := rfl

/-- Characterization of `algo1Scratch`. -/
theorem algo1Scratch_eq (n m evCap : ℕ) :
    algo1Scratch n m evCap = 4 * evCap + 10 * n + 2 + m := rfl

/-- Characterization of `algo1End`. -/
theorem algo1End_eq (c : Algo1Ctx) :
    algo1End c = c.base + (4 * c.evCap + 10 * c.n + 2 + c.m) := rfl

/-- Characterization of `Algo1Fits`. -/
theorem algo1Fits_iff {w : ℕ} {c : Algo1Ctx} :
    Algo1Fits w c ↔ c.inOff + c.n + 1 ≤ c.inArc ∧ c.inArc + c.m ≤ c.base ∧
      Fits w (c.base + algo1Scratch c.n c.m c.evCap + 16) := Iff.rfl

/-- Generic `ValidHistory` preservation for `Memory.State` invariants across a single write. -/
theorem validHistory_bind_inv_step {α β : Type} {w : ℕ} {Inv : Memory.State → Prop}
    [MonotoneMemInv w Inv] {s : Memory.State} (hinv : Inv s)
    {p : Memory.Prog α} {q : α → Memory.Prog β}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hq : Inv ((Memory.spec 0).clientState s p) →
      (Memory.spec w).ValidHistory ((Memory.spec 0).clientState s p)
        ((Memory.spec w).clientHistory ((Memory.spec 0).clientState s p)
          (q ((Memory.spec 0).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= q)) :=
  validHistory_bind_step hp (hq (MonotoneMemInv.pres hinv hp))

/-- One step of `copyRange`: copy word `src + idx` to `dst + idx`. -/
private def copyStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (d.1.1 + d.2)
  Memory.write (d.1.2 + d.2) v
  pure (d.2 + 1)

/-- Copy `len` consecutive words from `src` to `dst` (`d = ((src, dst), len)`). -/
def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizes :
    Realizes .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Compilation of `copyRange` to `Basis.exact`. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2)) (fun _ _ => 0) := by
  unfold copyRange
  realize [copyStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h.1, h.2⟩
  intro rem idx _ ⟨hsum, hf1, hf2⟩
  dsimp only [copyStep]
  simp only [client_simps]
  exact ⟨⟨hf1.of_le (by omega), hf2.of_le (by omega), hf1.of_le (by omega)⟩, by omega, hf1, hf2⟩

/-- `copyRange ((src, dst), len)` preserves every address outside `[dst, dst + len)`. -/
theorem preservesAt_copyRange {a src dst len : ℕ}
    (hout : a < dst ∨ dst + len ≤ a) : PreservesAt a (copyRange ((src, dst), len)) := fun s => by
  unfold copyRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate copyStep (src, dst) len 0)).mem a = s.mem a
  refine (iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ => ?_) ⟨Nat.zero_add _, rfl⟩).2
  unfold copyStep
  simp only [client_simps]
  exact ⟨by omega, (Function.update_of_ne (by omega) _ t.mem).trans hmem⟩

/-- When `[src, src + len)` and `[dst, dst + len)` are disjoint, `copyRange ((src, dst), len)`
copies `[src, src + len)` to `[dst, dst + len)` and leaves all other addresses unchanged. -/
theorem copyRange_spec {src dst len : ℕ} (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (copyRange ((src, dst), len))
    (∀ i < len, s'.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, (a < dst ∨ dst + len ≤ a) → s'.mem a = s.mem a) := by
  refine ⟨fun i hi => ?_, fun a ha => preservesAt_copyRange ha s⟩
  unfold copyRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate copyStep (src, dst) len 0)).mem (dst + i) =
    s.mem (src + i)
  have hinv := iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t => idx + rem = len ∧
      (∀ j < idx, t.mem (dst + j) = s.mem (src + j)) ∧
      (∀ j < len, t.mem (src + j) = s.mem (src + j)))
    (fun rem idx t ⟨hsum, hprev, hsrc⟩ => by
      unfold copyStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
      · rcases eq_or_ne j idx with rfl | hne
        · simp [hsrc j (by omega)]
        · rw [Function.update_of_ne (by omega)]
          exact hprev j (by omega)
      · rw [Function.update_of_ne (by omega)]
        exact hsrc j hj)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact hinv.2.1 i (by omega)

/-- Memory-cost bound for `copyRange`: `2 * len`. -/
theorem memoryCost_copyRange_le (src dst len : ℕ) (s : Memory.State) :
    memoryCost (copyRange ((src, dst), len)) s ≤ 2 * len := by
  unfold copyRange
  have hstep : ∀ (idx : ℕ) t, memoryCost (copyStep ((src, dst), idx)) t ≤ 2 := fun idx t => by
    unfold copyStep
    exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp
  have h1 := memoryCost_iterate_le_of copyStep 2 (src, dst) hstep len 0 s
  exact (memoryCost_bind_le (k₂ := 0) h1 fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- Admissibility of `copyRange` under frontier bounds and `Memory.WellFormed`. -/
theorem validHistory_copyRange {w src dst len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : src + len ≤ s.frontier)
    (hdst : dst + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRange ((src, dst), len))) := by
  unfold copyRange
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ src + len ≤ t.frontier ∧ dst + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hsrc, hdst⟩)
    (validHistory_pure _ _ _)
  · unfold copyStep
    dsimp only
    refine validHistory_read_bind (by have := ht.2.1; omega) ?_
    exact validHistory_write_bind (by have := ht.2.2; omega)
      (ht.1.mem_fits (src + idx)) (validHistory_pure _ _ _)
  · unfold copyStep; simp only [client_simps]

/-- Helper: decompose any CSR arc index `k < G.m` into its unique source vertex `u` and offset. -/
theorem csrAt_split_arc {G : Cslib.Algorithms.WordRAM.DFS.Graph} {off arc : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSRAt G.adj off arc mem) {k : ℕ} (hk : k < G.m) :
    ∃ u : Fin G.n, mem (off + u.val) ≤ k ∧ k < mem (off + u.val + 1) ∧
      ∃ hk' : k - csrOffset G.adj u.val < (G.adj u).length,
        mem (arc + k) = ((G.adj u)[k - csrOffset G.adj u.val]'hk').val := by
  suffices ∀ m (hm : m ≤ G.n), k < csrOffset G.adj m →
      ∃ u : Fin G.n, u.val < m ∧ csrOffset G.adj u.val ≤ k ∧ k < csrOffset G.adj (u.val + 1) by
    obtain ⟨u, _, hlo, hhi⟩ := this G.n le_rfl hk
    have hsucc := csrOffset_succ G.adj u.isLt
    simp only [Fin.eta] at hsucc
    have hk' : k - csrOffset G.adj u.val < (G.adj u).length := by omega
    refine ⟨u, ?_, ?_, hk', ?_⟩
    · rw [hcsr.1 u.val (by omega)]; exact hlo
    · rw [Nat.add_assoc, hcsr.1 (u.val + 1) (by omega)]; exact hhi
    · have h2 := hcsr.2 u (k - csrOffset G.adj u.val) hk'
      rw [Nat.add_assoc, Nat.add_sub_cancel' hlo] at h2
      exact h2
  intro m hm hlt
  induction m with
  | zero => simp [csrOffset] at hlt
  | succ m ih =>
    by_cases hlt' : k < csrOffset G.adj m
    · obtain ⟨u, hum, h1, h2⟩ := ih (by omega) hlt'
      exact ⟨u, by omega, h1, h2⟩
    · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, by dsimp only; omega, by dsimp only; exact hlt⟩

/-- Characterization of `w ∈ G.adj u` in terms of CSR memory arrays. -/
theorem csrAt_mem_adj_iff {G : Cslib.Algorithms.WordRAM.DFS.Graph} {off arc : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSRAt G.adj off arc mem) (u w : Fin G.n) :
    (∃ k, mem (off + u.val) ≤ k ∧ k < mem (off + u.val + 1) ∧ mem (arc + k) = w.val) ↔
      w ∈ G.adj u := by
  have h1 := hcsr.1 u.val (by omega)
  have h2 := hcsr.1 (u.val + 1) (by omega)
  have hsucc := csrOffset_succ G.adj u.isLt
  simp only [Fin.eta] at hsucc
  constructor
  · rintro ⟨k, hlo, hhi, hval⟩
    rw [h1] at hlo
    rw [Nat.add_assoc, h2, hsucc] at hhi
    have hlt : k - csrOffset G.adj u.val < (G.adj u).length := by omega
    have heq := hcsr.2 u (k - csrOffset G.adj u.val) hlt
    rw [Nat.add_assoc, Nat.add_sub_cancel' hlo] at heq
    have hw : (G.adj u)[k - csrOffset G.adj u.val]'hlt = w := Fin.ext (heq.symm.trans hval)
    rw [← hw]
    exact List.getElem_mem hlt
  · intro hw
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hw
    refine ⟨csrOffset G.adj u.val + r, ?_, ?_, ?_⟩
    · rw [h1]; omega
    · rw [Nat.add_assoc, h2, hsucc]; omega
    · rw [← Nat.add_assoc, hcsr.2 u r hr, hget]

/-- Helper: sum of fiber sizes of a function into `Fin n` on `Finset.range m`. -/
theorem sum_card_filter_range {n m : ℕ} (f : ℕ → ℕ) (hf : ∀ k < m, f k < n) :
    ∑ w : Fin n, ((Finset.range m).filter fun k => f k = w.val).card = m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hn : 0 < n := Nat.zero_lt_of_lt (hf 0 (Nat.pos_of_ne_zero hm))
    have hpart' := Finset.sum_card_fiberwise_eq_card_filter (Finset.range m)
      (Finset.univ : Finset (Fin n)) (fun k => if h : k < m then ⟨f k, hf k h⟩ else ⟨0, hn⟩)
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), Finset.card_range] at hpart'
    refine Eq.trans ?_ hpart'
    refine Finset.sum_congr rfl fun w _ => congrArg Finset.card ?_
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hfk⟩
      exact ⟨hk, by rw [dite_eq_left hk]; exact Fin.ext hfk⟩
    · rintro ⟨hk, heq⟩
      rw [dite_eq_left hk] at heq
      exact ⟨hk, congrArg Fin.val heq⟩

/-- Helper: sum over `w : Fin n` with `w.val < u + 1` splits off `u`. -/
theorem sum_fin_lt_succ {n : ℕ} (g : Fin n → ℕ) {u : ℕ} (hu : u < n) :
    (∑ w : Fin n, if w.val < u + 1 then g w else 0) =
      (∑ w : Fin n, if w.val < u then g w else 0) + g ⟨u, hu⟩ := by
  let fu : Fin n := ⟨u, hu⟩
  have hterm : ∀ w : Fin n,
      (if w.val < u + 1 then g w else 0) =
        (if w.val < u then g w else 0) + (if w = fu then g w else 0) := by
    intro w
    by_cases h1 : w.val < u
    · have hne : w ≠ fu := fun h => by simp [fu, h] at h1
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : w = fu
      · subst h2; simp [fu]
      · have hnot : ¬w.val < u + 1 := fun h => h2 (Fin.ext (by simp [fu]; omega))
        simp [h1, h2, hnot]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Helper: updating one value `f u` from `0` to a nonzero value `val` increases the count of
nonzero entries on `Fin n` by `1`. -/
theorem card_filter_ne_zero_update {n : ℕ} (f : Fin n → ℕ) (w : Fin n) {val : ℕ}
    (hw : f w = 0) (hval : val ≠ 0) :
    (Finset.univ.filter fun v : Fin n => Function.update f w val v ≠ 0).card =
      (Finset.univ.filter fun v : Fin n => f v ≠ 0).card + 1 := by
  have hnot : w ∉ Finset.univ.filter (fun v : Fin n => f v ≠ 0) := by simp [hw]
  have heq : (Finset.univ.filter fun v : Fin n => Function.update f w val v ≠ 0) =
      insert w (Finset.univ.filter fun v : Fin n => f v ≠ 0) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hvw : v = w
    · subst hvw; simp [hval]
    · simp [hvw]
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- Helper: incrementing one entry `g u` by `1` increases `∑ x : Fin n, g x` by `1`. -/
theorem sum_fin_update_succ {n : ℕ} (g : Fin n → ℕ) (u : Fin n) :
    ∑ x : Fin n, Function.update g u (g u + 1) x = (∑ x : Fin n, g x) + 1 := by
  have h1 : ∀ x : Fin n, Function.update g u (g u + 1) x = g x + if x = u then 1 else 0 := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


end LayoutAndCopy

/-! ### 2. Linear-Time CSR Transposition (`transposeCSRProg`) -/

section TransposeCSR

/-- Specification of the reverse CSR `(revOff, revArc)` of `G` stored in `mem`. -/
@[expose] def RevCSRSpec (c : Algo1Ctx) (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (mem : ℕ → ℕ) : Prop :=
  c.n = G.n ∧ c.m = G.m ∧
  mem (revOffAddr c 0) = 0 ∧
  (∀ u < G.n, mem (revOffAddr c u) ≤ mem (revOffAddr c (u + 1))) ∧
  mem (revOffAddr c G.n) = G.m ∧
  (∀ p < G.m, mem (revArcAddr c p) < G.n) ∧
  ∀ u w : Fin G.n,
    (∃ p, mem (revOffAddr c w.val) ≤ p ∧ p < mem (revOffAddr c (w.val + 1)) ∧
      mem (revArcAddr c p) = u.val) ↔ w ∈ G.adj u

/-- Pass 1 step of `transposeCSRProg`: tally in-degree of arc `j`. -/
private def transCountStep (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, j) := d
  let w ← Memory.read (c.inArc + j)
  if w < c.n then
    let cnt ← Memory.read (curAddr c w)
    if cnt < c.m then
      Memory.write (curAddr c w) (cnt + 1)
      pure (j + 1)
    else pure (j + 1)
  else pure (j + 1)

/-- Pass 2 step of `transposeCSRProg`: prefix-sum in-degrees into `revOff` and reset `cur`. -/
private def transPrefStep (d : Algo1Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (u, acc)) := d
  let deg ← Memory.read (curAddr c u)
  if acc ≤ c.m then
    Memory.write (curAddr c u) acc
    if deg ≤ c.m - acc then
      Memory.write (revOffAddr c (u + 1)) (acc + deg)
      pure (u + 1, acc + deg)
    else
      Memory.write (revOffAddr c (u + 1)) c.m
      pure (u + 1, c.m)
  else pure (u + 1, c.m)

/-- Pass 3 step of `transposeCSRProg`: flat `(n + m)`-step scatter of `(u, w)` into `revArc`. -/
private def transScatterStep (d : Algo1Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (u, j)) := d
  let _ ← Memory.read 0
  if u < c.n then
    let hi ← Memory.read (c.inOff + u + 1)
    if j < hi ∧ j < c.m then
      let w ← Memory.read (c.inArc + j)
      if w < c.n then
        let pos ← Memory.read (curAddr c w)
        if pos < c.m then
          Memory.write (revArcAddr c pos) u
          Memory.write (curAddr c w) (pos + 1)
          pure (u, j + 1)
        else pure (u, j + 1)
      else pure (u, j + 1)
    else pure (u + 1, j)
  else pure (u, j)

/-- 3-pass `O(n + m)` CSR transposition program. -/
def transposeCSRProg (c : Algo1Ctx) : Memory.Prog Unit := do
  fillRange ((curAddr c 0, 0), c.n)
  let _ ← iterate transCountStep c c.m 0
  Memory.write (revOffAddr c 0) 0
  let _ ← iterate transPrefStep c c.n (0, 0)
  let _ ← iterate transScatterStep c (c.n + c.m) (0, 0)
  pure ()

private theorem transCountStep_realizes :
    Realizes .exact transCountStep (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 < d.1.m) (fun _ _ => 0) := by
  unfold transCountStep
  realize
  all_goals
    rcases d with ⟨c, j⟩
    obtain ⟨⟨_, _, hw⟩, hj⟩ := h
    dsimp -failIfUnchanged only [curAddr, algo1Scratch] at *
    apply hw.of_le; omega

private theorem transPrefStep_realizes :
    Realizes .exact transPrefStep (WordEncoding.encode (α := Algo1Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.m) (fun _ _ => 0) := by
  unfold transPrefStep
  realize
  all_goals
    rcases d with ⟨c, u, acc⟩
    obtain ⟨⟨_, _, hw⟩, hu, hacc⟩ := h
    dsimp -failIfUnchanged only [curAddr, revOffAddr, algo1Scratch] at *
    first | exact hacc | (apply hw.of_le; omega)

private theorem transScatterStep_realizes :
    Realizes .exact transScatterStep (WordEncoding.encode (α := Algo1Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2.1 ≤ d.1.n ∧ d.2.2 ≤ d.1.m) (fun _ _ => 0) := by
  unfold transScatterStep
  realize
  all_goals
    rcases d with ⟨c, u, j⟩
    obtain ⟨⟨_, _, hw⟩, hu, hj⟩ := h
    dsimp -failIfUnchanged only [curAddr, revArcAddr, algo1Scratch] at *
    apply hw.of_le; omega

/-- Compilation of `transposeCSRProg` to `Basis.exact`. -/
theorem transposeCSRProg_realizes :
    Realizes .exact transposeCSRProg (WordEncoding.encode (α := Algo1Ctx))
      (WordEncoding.encode (α := Unit))
      (fun w c _ => Algo1Fits w c) (fun _ _ => 0) := by
  unfold transposeCSRProg
  realize [fillRange_realizes, transCountStep_realizes, transPrefStep_realizes,
    transScatterStep_realizes]
  all_goals
    try (exact h.2.2.of_le (by dsimp only [curAddr, revOffAddr, algo1Scratch]; omega))
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (j : ℕ) _ => j + rem = d.m) ?_ (Nat.zero_add _)
    intro rem j _ hsum
    dsimp only
    refine ⟨⟨h, by omega⟩, ?_⟩
    unfold transCountStep
    rw [clientResult_bind_read]
    split_ifs <;>
      simp only [client_simps, clientResult_bind_read, clientResult_bind_write, ite_self] <;>
      omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.n ∧ p.2 ≤ d.m) ?_ ⟨Nat.zero_add _, Nat.zero_le _⟩
    intro rem p _ ⟨hsum, hacc⟩
    dsimp only
    refine ⟨⟨h, by omega, hacc⟩, ?_⟩
    unfold transPrefStep
    rw [clientResult_bind_read]
    split_ifs <;> simp only [client_simps, clientResult_bind_write] <;> omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (p : ℕ × ℕ) _ => p.1 ≤ d.n ∧ p.2 ≤ d.m) ?_ ⟨Nat.zero_le _, Nat.zero_le _⟩
    intro _ p _ ⟨hu, hj⟩
    dsimp only
    refine ⟨⟨h, hu, hj⟩, ?_⟩
    unfold transScatterStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
            exact ⟨hu, by omega⟩
          · rw [clientResult_pure]; exact ⟨hu, by omega⟩
        · rw [clientResult_pure]; exact ⟨hu, by omega⟩
      · rw [clientResult_pure]; exact ⟨by omega, hj⟩
    · rw [clientResult_pure]; exact ⟨hu, hj⟩

/-- Memory-cost bound for `transposeCSRProg`: `O(n + m)`. -/
theorem memoryCost_transposeCSRProg_le (c : Algo1Ctx) (s : Memory.State) :
    memoryCost (transposeCSRProg c) s ≤ 11 * c.n + 10 * c.m + 1 := by
  unfold transposeCSRProg
  have h1 : ∀ (j : ℕ) t, memoryCost (transCountStep (c, j)) t ≤ 3 := fun j t => by
    unfold transCountStep
    exact memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp) (by simp))
        (by simp)
  have h2 : ∀ (p : ℕ × ℕ) t, memoryCost (transPrefStep (c, p)) t ≤ 3 := fun p t => by
    unfold transPrefStep
    exact memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le
        (memoryCost_write_bind_le fun _ _ =>
          memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp)
            (memoryCost_write_bind_le fun _ _ => by simp))
        (by simp)
  have h3 : ∀ (p : ℕ × ℕ) t, memoryCost (transScatterStep (c, p)) t ≤ 7 := fun p t => by
    unfold transScatterStep
    exact memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le
            (memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le
                (memoryCost_read_bind_le fun _ _ =>
                  memoryCost_ite_le
                    (memoryCost_write_bind_le fun _ _ =>
                      memoryCost_write_bind_le fun _ _ => by simp)
                    (by simp))
                (by simp))
            (by simp))
        (by simp)
  refine (memoryCost_bind_le (k₂ := 10 * c.n + 10 * c.m + 1)
    (memoryCost_fillRange_le _ _ _ _) fun _ t1 => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 10 * c.n + 7 * c.m + 1)
    (memoryCost_iterate_le_of transCountStep 3 c h1 c.m 0 t1) fun _ t2 => ?_).trans (by omega)
  refine (memoryCost_write_bind_le (k := 10 * c.n + 7 * c.m) fun _ t2' => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 7 * (c.n + c.m))
    (memoryCost_iterate_le_of transPrefStep 3 c h2 c.n (0, 0) t2') fun _ t3 => ?_).trans (by omega)
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of transScatterStep 7 c h3 (c.n + c.m) (0, 0) t3)
    fun _ t4 => (memoryCost_pure () t4).le).trans (by omega)

/-- Admissibility of `transposeCSRProg`. -/
theorem validHistory_transposeCSRProg {w : ℕ} {c : Algo1Ctx} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (transposeCSRProg c)) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold transposeCSRProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_fillRange hwf
      (by dsimp only [curAddr, algo1End, algo1Scratch] at hfr ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv1
    (validHistory_iterate_nat (Inv := Inv) c.m 0 (fun j hj t ht => ⟨?_, ?_⟩) hinv1)
    fun hinv2 => ?_
  · unfold transCountStep
    refine validHistory_read_bind
      (by have h1 := ht.2; have h2 := hfit.2.1; dsimp only [algo1End, algo1Scratch] at h1; omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by have h1 := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at h1 ⊢; omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind
      (by have h1 := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at h1 ⊢; omega)
      (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) (validHistory_pure _ _ _)
  · unfold transCountStep
    rw [clientResult_bind_read]
    split_ifs <;>
      simp only [client_simps, clientResult_bind_read, clientResult_bind_write, ite_self]
  refine validHistory_bind_inv_step (Inv := Inv) hinv2
    (validHistory_write
      (by have h1 := hinv2.2; dsimp only [revOffAddr, algo1End, algo1Scratch] at h1 ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv3 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv3
    (validHistory_iterate_fst (Inv := Inv) c.n 0 0 (fun u hu acc t ht => ⟨?_, ?_⟩) hinv3)
    fun hinv4 => ?_
  · unfold transPrefStep
    refine validHistory_read_bind
      (by have := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at this ⊢; omega) ?_
    refine validHistory_ite (fun hacc => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_write_bind
      (by have := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at this ⊢; omega)
      (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) ?_
    refine validHistory_ite (fun hdeg => ?_) (fun _ => ?_)
    · exact validHistory_write_bind
        (by have := ht.2; dsimp only [revOffAddr, algo1End, algo1Scratch] at this ⊢; omega)
        (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) (validHistory_pure _ _ _)
    · exact validHistory_write_bind
        (by have := ht.2; dsimp only [revOffAddr, algo1End, algo1Scratch] at this ⊢; omega)
        (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) (validHistory_pure _ _ _)
  · unfold transPrefStep
    rw [clientResult_bind_read]
    split_ifs <;> simp only [client_simps, clientResult_bind_write]
  refine validHistory_bind_inv_step (Inv := Inv) hinv4
    (validHistory_iterate_inv Inv transScatterStep c (fun p t ht => ?_) (c.n + c.m) (0, 0) hinv4)
    fun _ => validHistory_pure _ _ _
  unfold transScatterStep
  refine validHistory_read_bind
    (by have := ht.2; dsimp only [algo1End, algo1Scratch] at this; omega) ?_
  refine validHistory_ite (fun hu => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; have h2 := hfit.1; have h3 := hfit.2.1
        dsimp only [algo1End, algo1Scratch] at h1; omega) ?_
  refine validHistory_ite (fun hj => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; have h2 := hfit.2.1; dsimp only [algo1End, algo1Scratch] at h1; omega) ?_
  refine validHistory_ite (fun hw_lt => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at this ⊢; omega) ?_
  refine validHistory_ite (fun hpos => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_write_bind
    (by have := ht.2; dsimp only [revArcAddr, algo1End, algo1Scratch] at this ⊢; omega)
    (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) ?_
  exact validHistory_write_bind
    (by have := ht.2; dsimp only [curAddr, algo1End, algo1Scratch] at this ⊢; omega)
    (hfit.2.2.of_le (by dsimp only [algo1Scratch]; omega)) (validHistory_pure _ _ _)

/-- `transposeCSRProg c` preserves every address below `revOffAddr c 0` (including the input CSR
and the arc-list arrays `evSrc`, `evDst`). -/
theorem preservesAt_transposeCSRProg {a : ℕ} {c : Algo1Ctx} (ha : a < revOffAddr c 0) :
    PreservesAt a (transposeCSRProg c) := fun s => by
  unfold transposeCSRProg
  refine preservesAt_bind ?_ (fun _ => preservesAt_bind ?_ (fun _ =>
    preservesAt_bind ?_ (fun _ => preservesAt_bind ?_ (fun _ =>
      preservesAt_bind ?_ (fun _ => preservesAt_pure a ()))))) s
  · exact fun t => (fillRange_spec (curAddr c 0) 0 c.n t).2 a
      (Or.inl (by dsimp only [revOffAddr, curAddr] at ha ⊢; omega))
  · exact preservesAt_iterate (body := transCountStep) (d := c) (m := c.m) (st₀ := 0) fun j t => by
      unfold transCountStep
      rw [clientState_bind_read]
      split_ifs <;> try rfl
      rw [clientState_bind_read]
      split_ifs <;> try rfl
      rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by dsimp only [revOffAddr, curAddr] at ha ⊢; omega) _ _
  · exact preservesAt_write 0 (by dsimp only [revOffAddr] at ha ⊢; omega)
  · exact preservesAt_iterate (body := transPrefStep) (d := c) (m := c.n) (st₀ := (0, 0))
      fun p t => by
        unfold transPrefStep
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          exact (Function.update_of_ne (by dsimp only [revOffAddr] at ha ⊢; omega) _ _).trans
            (Function.update_of_ne (by dsimp only [revOffAddr, curAddr] at ha ⊢; omega) _ _)
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          exact (Function.update_of_ne (by dsimp only [revOffAddr] at ha ⊢; omega) _ _).trans
            (Function.update_of_ne (by dsimp only [revOffAddr, curAddr] at ha ⊢; omega) _ _)
  · exact preservesAt_iterate (body := transScatterStep) (d := c) (m := c.n + c.m) (st₀ := (0, 0))
      fun p t => by
        unfold transScatterStep
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        rw [clientState_bind_write, clientState_bind_write, clientState_pure]
        exact (Function.update_of_ne (by dsimp only [revOffAddr, curAddr] at ha ⊢; omega) _ _).trans
          (Function.update_of_ne (by dsimp only [revOffAddr, revArcAddr] at ha ⊢; omega) _ _)

/-- Correctness of `transposeCSRProg`: given a CSR graph `G` at `(c.inOff, c.inArc)`, the
resulting memory state satisfies `RevCSRSpec c G`. -/
theorem transposeCSRProg_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph}
    {s : Memory.State} (hn : c.n = G.n) (hm : c.m = G.m)
    (hsep1 : c.inOff + c.n + 1 ≤ c.inArc) (hsep2 : c.inArc + c.m ≤ c.base)
    (hcsr : CSRAt G.adj c.inOff c.inArc s.mem) :
    RevCSRSpec c G ((Memory.spec 0).clientState s (transposeCSRProg c)).mem := by
  have harc_lt : ∀ k < G.m, s.mem (c.inArc + k) < G.n := fun k hk => by
    obtain ⟨u, _, _, hk', hval⟩ := csrAt_split_arc hcsr hk
    rw [hval]
    exact ((G.adj u)[k - csrOffset G.adj u.val]'hk').isLt
  let inDeg : Fin G.n → ℕ → ℕ :=
    fun w j => ((Finset.range j).filter fun k => s.mem (c.inArc + k) = w.val).card
  have hinDeg_le : ∀ w j, j ≤ G.m → inDeg w j ≤ G.m := fun w j hj =>
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hj)
  have hinDeg_sum : ∑ w : Fin G.n, inDeg w G.m = G.m :=
    sum_card_filter_range (fun k => s.mem (c.inArc + k)) harc_lt
  have hinDeg_succ : ∀ (w : Fin G.n) (j : ℕ),
      inDeg w (j + 1) = inDeg w j + if s.mem (c.inArc + j) = w.val then 1 else 0 := fun w j => by
    simp only [inDeg, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  -- Unfold the 5 sequential phases of `transposeCSRProg`
  unfold transposeCSRProg
  rw [clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRange ((curAddr c 0, 0), c.n))
  have hs1 := fillRange_spec (curAddr c 0) 0 c.n s
  rw [clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (iterate transCountStep c c.m 0)
  have hs2_inv := iterate_invariant_of transCountStep c
    (fun rem (j : ℕ) t => j + rem = c.m ∧
      (∀ k < G.m, t.mem (c.inArc + k) = s.mem (c.inArc + k)) ∧
      (∀ u ≤ G.n, t.mem (c.inOff + u) = s.mem (c.inOff + u)) ∧
      ∀ w : Fin G.n, t.mem (curAddr c w.val) = inDeg w j)
    (fun rem j t ⟨hsum, harc_eq, hoff_eq, hcur⟩ => by
      have hj : j < G.m := by omega
      have hval_eq : t.mem (c.inArc + j) = s.mem (c.inArc + j) := harc_eq j hj
      have hw_lt : t.mem (c.inArc + j) < c.n := by rw [hval_eq, hn]; exact harc_lt j hj
      let w0 : Fin G.n := ⟨t.mem (c.inArc + j), by omega⟩
      have hcnt : t.mem (curAddr c w0.val) = inDeg w0 j := hcur w0
      have hcnt_lt : t.mem (curAddr c w0.val) < c.m := by
        rw [hcnt, hm]
        have h1 : inDeg w0 j + 1 = inDeg w0 (j + 1) := by
          rw [hinDeg_succ]; simp [w0, hval_eq]
        have h2 := hinDeg_le w0 (j + 1) (by omega)
        omega
      unfold transCountStep
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hw_lt,
        clientResult_bind_read, clientState_bind_read, ite_eq_left hcnt_lt,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, fun k hk => ?_, fun u hu => ?_, fun w => ?_⟩
      · rw [Function.update_of_ne (by dsimp only [curAddr]; omega)]
        exact harc_eq k hk
      · rw [Function.update_of_ne (by dsimp only [curAddr]; omega)]
        exact hoff_eq u hu
      · rw [hinDeg_succ w j]
        by_cases hweq : w.val = t.mem (c.inArc + j)
        · have hww0 : w = w0 := Fin.ext hweq
          subst hww0
          rw [← hval_eq, ← hweq, Function.update_self, hcnt, hweq, hval_eq]
          simp
        · rw [Function.update_of_ne (by dsimp only [curAddr]; omega)]
          have hne' : s.mem (c.inArc + j) ≠ w.val := by rw [← hval_eq]; exact Ne.symm hweq
          simp [hne', hcur w])
    (n := c.m) (a := 0) (s := s1)
    ⟨Nat.zero_add _,
      fun k hk => hs1.2 _ (Or.inl (by dsimp only [curAddr]; omega)),
      fun u hu => hs1.2 _ (Or.inl (by dsimp only [curAddr]; omega)),
      fun w => by
        have := hs1.1 w.val (by omega)
        simpa [s1, curAddr, Nat.add_zero, inDeg] using this⟩
  have hres2 : (Memory.spec 0).clientResult s1 (iterate transCountStep c c.m 0) = G.m := by
    have := hs2_inv.1; omega
  rw [clientState_bind_write]
  set s3 : Memory.State := ⟨Function.update s2.mem (revOffAddr c 0) 0, s2.frontier⟩
  rw [clientState_bind]
  let pref : ℕ → ℕ := fun u => ∑ w : Fin G.n, if w.val < u then inDeg w G.m else 0
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpref_succ_fin : ∀ w : Fin G.n, pref (w.val + 1) = pref w.val + inDeg w G.m :=
    fun w => by simpa only [Fin.eta] using sum_fin_lt_succ (fun x => inDeg x G.m) w.isLt
  have hpref_succ : ∀ (u : ℕ) (hu : u < G.n), pref (u + 1) = pref u + inDeg ⟨u, hu⟩ G.m :=
    fun u hu => sum_fin_lt_succ (fun w => inDeg w G.m) hu
  have hpref_n : pref G.n = G.m := by
    have : ∀ w : Fin G.n, (if w.val < G.n then inDeg w G.m else 0) = inDeg w G.m :=
      fun w => ite_eq_left w.isLt
    simp only [pref, this]
    exact hinDeg_sum
  have hpref_mono : ∀ u v, u ≤ v → pref u ≤ pref v := fun u v huv =>
    Finset.sum_le_sum fun w _ => by
      split_ifs <;> omega
  have hpref_le : ∀ u ≤ G.n, pref u ≤ G.m := fun u hu => (hpref_mono u G.n hu).trans hpref_n.le
  set s4 := (Memory.spec 0).clientState s3 (iterate transPrefStep c c.n (0, 0))
  have hs4_inv := iterate_invariant_of transPrefStep c
    (fun rem (p : ℕ × ℕ) t => p.1 + rem = c.n ∧ p.2 = pref p.1 ∧
      (∀ k < G.m, t.mem (c.inArc + k) = s.mem (c.inArc + k)) ∧
      (∀ u ≤ G.n, t.mem (c.inOff + u) = s.mem (c.inOff + u)) ∧
      (∀ u ≤ p.1, t.mem (revOffAddr c u) = pref u) ∧
      (∀ w : Fin G.n, w.val < p.1 → t.mem (curAddr c w.val) = pref w.val) ∧
      (∀ w : Fin G.n, p.1 ≤ w.val → t.mem (curAddr c w.val) = inDeg w G.m))
    (fun rem p t ⟨hsum, hacc, harc_eq, hoff_eq, hroff, hcur_lt, hcur_ge⟩ => by
      have hu : p.1 < G.n := by omega
      let fu : Fin G.n := ⟨p.1, hu⟩
      have hdeg : t.mem (curAddr c p.1) = inDeg fu G.m := hcur_ge fu le_rfl
      have hacc_le : p.2 ≤ c.m := by rw [hacc, hm]; exact hpref_le p.1 (by omega)
      have hdeg_le : t.mem (curAddr c p.1) ≤ c.m - p.2 := by
        have h1 := hpref_succ p.1 hu
        have h2 := hpref_le (p.1 + 1) (by omega)
        dsimp only [fu] at hdeg
        rw [hdeg, hacc, hm]; omega
      unfold transPrefStep
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hacc_le,
        clientResult_bind_write, clientState_bind_write, ite_eq_left hdeg_le,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, ?_, fun k hk => ?_, fun u hu' => ?_, fun u hu' => ?_,
        fun w hw => ?_, fun w hw => ?_⟩
      · rw [hacc, hdeg, hpref_succ p.1 hu]
      · rw [Function.update_of_ne (by dsimp only [revOffAddr]; omega),
          Function.update_of_ne (by dsimp only [curAddr]; omega)]
        exact harc_eq k hk
      · rw [Function.update_of_ne (by dsimp only [revOffAddr]; omega),
          Function.update_of_ne (by dsimp only [curAddr]; omega)]
        exact hoff_eq u hu'
      · rcases Nat.lt_or_eq_of_le hu' with hlt | rfl
        · rw [Function.update_of_ne (by dsimp only [revOffAddr]; omega),
            Function.update_of_ne (by dsimp only [revOffAddr, curAddr]; omega)]
          exact hroff u (by omega)
        · rw [Function.update_self, hacc, hdeg, hpref_succ p.1 hu]
      · rw [Function.update_of_ne (by dsimp only [revOffAddr, curAddr]; omega)]
        by_cases hwu : w.val = p.1
        · rw [hwu, Function.update_self, hacc]
        · rw [Function.update_of_ne (by dsimp only [curAddr]; omega)]
          exact hcur_lt w (by omega)
      · rw [Function.update_of_ne (by dsimp only [revOffAddr, curAddr]; omega),
          Function.update_of_ne (by dsimp only [curAddr]; omega)]
        exact hcur_ge w (by omega))
    (n := c.n) (a := (0, 0)) (s := s3)
    ⟨Nat.zero_add _, hpref0.symm,
      fun k hk => (Function.update_of_ne (by dsimp only [revOffAddr]; omega) _ _).trans
        (hs2_inv.2.1 k hk),
      fun u hu => (Function.update_of_ne (by dsimp only [revOffAddr]; omega) _ _).trans
        (hs2_inv.2.2.1 u hu),
      fun u hu => by
        have hu0 : u = 0 := by omega
        subst hu0; simp [s3, hpref0],
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun w _ => (Function.update_of_ne (by dsimp only [revOffAddr, curAddr]; omega) _ _).trans
        (by rw [← hres2]; exact hs2_inv.2.2.2 w)⟩
  have hres4 : ((Memory.spec 0).clientResult s3 (iterate transPrefStep c c.n (0, 0))).1 = G.n := by
    have := hs4_inv.1; omega
  rw [clientState_bind, clientState_pure]
  have hs5_inv := iterate_invariant_of transScatterStep c
    (fun rem (p : ℕ × ℕ) t => p.1 ≤ G.n ∧ p.2 ≤ G.m ∧ p.1 + p.2 + rem = G.n + G.m ∧
      csrOffset G.adj p.1 ≤ p.2 ∧ (p.1 < G.n → p.2 ≤ csrOffset G.adj (p.1 + 1)) ∧
      (∀ k < G.m, t.mem (c.inArc + k) = s.mem (c.inArc + k)) ∧
      (∀ u ≤ G.n, t.mem (c.inOff + u) = s.mem (c.inOff + u)) ∧
      (∀ u ≤ G.n, t.mem (revOffAddr c u) = pref u) ∧
      (∀ w : Fin G.n, t.mem (curAddr c w.val) = pref w.val + inDeg w p.2) ∧
      (∀ w : Fin G.n, ∀ q, pref w.val ≤ q → q < pref w.val + inDeg w p.2 →
        ∃ x : Fin G.n, t.mem (revArcAddr c q) = x.val ∧ w ∈ G.adj x) ∧
      (∀ x w : Fin G.n, ∀ k < p.2, csrOffset G.adj x.val ≤ k → k < csrOffset G.adj (x.val + 1) →
        s.mem (c.inArc + k) = w.val →
        ∃ q, pref w.val ≤ q ∧ q < pref w.val + inDeg w p.2 ∧ t.mem (revArcAddr c q) = x.val))
    (fun rem p t ⟨hu, hj, hsum, hlo, hhi, harc_eq, hoff_eq, hroff, hcur, hrev_fwd, hrev_bwd⟩ => by
      have hlt_n : p.1 < c.n := by
        by_contra hge
        have hpeq : p.1 = G.n := by omega
        rw [hpeq] at hlo
        have : p.2 = G.m := by
          have : csrOffset G.adj G.n = G.m := rfl
          omega
        omega
      have hhi_val : t.mem (c.inOff + p.1 + 1) = csrOffset G.adj (p.1 + 1) := by
        rw [Nat.add_assoc, hoff_eq (p.1 + 1) (by omega), hcsr.1 (p.1 + 1) (by omega)]
      unfold transScatterStep
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hlt_n,
        clientResult_bind_read, clientState_bind_read, hhi_val]
      by_cases hstep : p.2 < csrOffset G.adj (p.1 + 1)
      · have hj_lt : p.2 < c.m := by
          have := csrOffset_mono G.adj (by omega : p.1 + 1 ≤ G.n)
          have : csrOffset G.adj G.n = G.m := rfl
          omega
        rw [ite_eq_left ⟨hstep, hj_lt⟩, clientResult_bind_read, clientState_bind_read]
        have hval_eq : t.mem (c.inArc + p.2) = s.mem (c.inArc + p.2) := harc_eq p.2 (by omega)
        have hw_lt : t.mem (c.inArc + p.2) < c.n := by
          rw [hval_eq, hn]; exact harc_lt p.2 (by omega)
        let w0 : Fin G.n := ⟨s.mem (c.inArc + p.2), harc_lt p.2 (by omega)⟩
        have hpos_eq : t.mem (curAddr c (t.mem (c.inArc + p.2))) = pref w0.val + inDeg w0 p.2 := by
          simpa [w0, hval_eq] using hcur w0
        have hpos_lt : t.mem (curAddr c (t.mem (c.inArc + p.2))) < c.m := by
          rw [hpos_eq, hm]
          have h1 : inDeg w0 (p.2 + 1) = inDeg w0 p.2 + 1 := by
            rw [hinDeg_succ]; simp [w0]
          have h2 : inDeg w0 (p.2 + 1) ≤ inDeg w0 G.m :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
          have h3 := hpref_succ_fin w0
          have h4 := hpref_le (w0.val + 1) (by omega)
          omega
        rw [ite_eq_left hw_lt, clientResult_bind_read, clientState_bind_read,
          ite_eq_left hpos_lt, clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        dsimp only
        have hw0_adj : w0 ∈ G.adj ⟨p.1, by omega⟩ := by
          rw [← csrAt_mem_adj_iff hcsr ⟨p.1, by omega⟩ w0]
          refine ⟨p.2, ?_, ?_, rfl⟩
          · rw [hcsr.1 p.1 (by omega)]; exact hlo
          · rw [Nat.add_assoc, hcsr.1 (p.1 + 1) (by omega)]; exact hstep
        refine ⟨hu, by omega, by omega, by omega, fun _ => by omega,
          fun k hk => ?_, fun u hu' => ?_, fun u hu' => ?_, fun w => ?_,
          fun w q hq1 hq2 => ?_, fun x w k hk hkx1 hkx2 hkw => ?_⟩
        · rw [Function.update_of_ne (by dsimp only [curAddr]; omega),
            Function.update_of_ne (by dsimp only [revArcAddr]; omega)]
          exact harc_eq k hk
        · rw [Function.update_of_ne (by dsimp only [curAddr]; omega),
            Function.update_of_ne (by dsimp only [revArcAddr]; omega)]
          exact hoff_eq u hu'
        · rw [Function.update_of_ne (by dsimp only [revOffAddr, curAddr]; omega),
            Function.update_of_ne (by dsimp only [revOffAddr, revArcAddr]; omega)]
          exact hroff u hu'
        · rw [hinDeg_succ w p.2]
          by_cases hww : w.val = t.mem (c.inArc + p.2)
          · have hweq : w = w0 := Fin.ext (hww.trans hval_eq)
            subst hweq
            rw [← hww, Function.update_self, hww, hpos_eq, hval_eq]
            simp only [w0, ite_true]
            omega
          · rw [Function.update_of_ne (by dsimp only [curAddr]; omega),
              Function.update_of_ne (by dsimp only [curAddr, revArcAddr] at hpos_lt ⊢; omega)]
            have hne' : s.mem (c.inArc + p.2) ≠ w.val := by rw [← hval_eq]; exact Ne.symm hww
            simp [hne', hcur w]
        · rw [hinDeg_succ w p.2] at hq2
          have hqm : q < c.m := by
            have h1 : inDeg w (p.2 + 1) ≤ inDeg w G.m :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
            have h2 := hinDeg_succ w p.2
            have h3 := hpref_succ_fin w
            have h4 := hpref_le (w.val + 1) (by omega)
            omega
          rw [Function.update_of_ne (by dsimp only [revArcAddr, curAddr]; omega)]
          by_cases hq_new : q = t.mem (curAddr c (t.mem (c.inArc + p.2)))
          · rw [hq_new, Function.update_self]
            have hweq : w = w0 := by
              by_contra hne_w
              have hlt_or : w.val < w0.val ∨ w0.val < w.val :=
                Nat.lt_or_gt_of_ne (fun h => hne_w (Fin.ext h))
              rcases hlt_or with hlt_w | hlt_w
              · have h1 := hpref_mono (w.val + 1) w0.val (by omega)
                have h2 := hpref_succ_fin w
                have h3 : inDeg w p.2 ≤ inDeg w G.m :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
                have hne_val : s.mem (c.inArc + p.2) ≠ w.val := fun h => hne_w (Fin.ext h.symm)
                rw [ite_eq_right hne_val] at hq2
                omega
              · have h1 := hpref_mono (w0.val + 1) w.val (by omega)
                have h2 := hpref_succ_fin w0
                have h3 : inDeg w0 (p.2 + 1) ≤ inDeg w0 G.m :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
                have h4 : inDeg w0 (p.2 + 1) = inDeg w0 p.2 + 1 := by
                  rw [hinDeg_succ]; simp [w0]
                omega
            subst hweq
            exact ⟨⟨p.1, by omega⟩, rfl, hw0_adj⟩
          · rw [Function.update_of_ne (by dsimp only [revArcAddr]; omega)]
            have hq2' : q < pref w.val + inDeg w p.2 := by
              by_cases hweq : s.mem (c.inArc + p.2) = w.val
              · have : w = w0 := Fin.ext hweq.symm
                subst this
                rw [hpos_eq] at hq_new
                rw [ite_eq_left hweq] at hq2
                omega
              · simp only [hweq, ite_false] at hq2
                omega
            exact hrev_fwd w q hq1 hq2'
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | rfl
          · obtain ⟨q, hq1, hq2, hqval⟩ := hrev_bwd x w k hk_lt hkx1 hkx2 hkw
            have hqm : q < c.m := by
              have h1 : inDeg w p.2 ≤ inDeg w G.m :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
              have h2 := hpref_succ_fin w
              have h3 := hpref_le (w.val + 1) (by omega)
              omega
            refine ⟨q, hq1, ?_, ?_⟩
            · rw [hinDeg_succ]; omega
            · rw [Function.update_of_ne (by dsimp only [revArcAddr, curAddr]; omega)]
              have hq_ne : q ≠ t.mem (curAddr c (t.mem (c.inArc + p.2))) := by
                intro heq
                rw [hpos_eq] at heq
                by_cases hwk : w = w0
                · subst hwk; omega
                · rcases Nat.lt_or_gt_of_ne (fun h => hwk (Fin.ext h)) with hlt | hlt
                  · have h1 := hpref_mono (w.val + 1) w0.val (by omega)
                    have h2 := hpref_succ_fin w
                    have h3 : inDeg w p.2 ≤ inDeg w G.m :=
                      Finset.card_le_card (Finset.filter_subset_filter _
                        (Finset.range_mono (by omega)))
                    omega
                  · have h1 := hpref_mono (w0.val + 1) w.val (by omega)
                    have h2 := hpref_succ_fin w0
                    have h3 : inDeg w0 (p.2 + 1) ≤ inDeg w0 G.m :=
                      Finset.card_le_card (Finset.filter_subset_filter _
                        (Finset.range_mono (by omega)))
                    have h4 : inDeg w0 (p.2 + 1) = inDeg w0 p.2 + 1 := by
                      rw [hinDeg_succ]; simp [w0]
                    omega
              rw [Function.update_of_ne (by dsimp only [revArcAddr]; omega)]
              exact hqval
          · have hxp1 : x.val = p.1 := by
              by_contra hne_x
              rcases Nat.lt_or_gt_of_ne hne_x with hlt | hlt
              · have := csrOffset_mono G.adj (by omega : x.val + 1 ≤ p.1)
                omega
              · have := csrOffset_mono G.adj (by omega : p.1 + 1 ≤ x.val)
                omega
            have hww0 : w = w0 := Fin.ext hkw.symm
            subst hww0
            refine ⟨pref w0.val + inDeg w0 p.2, Nat.le_add_right _ _, ?_, ?_⟩
            · rw [hinDeg_succ]; simp [w0]
            · have hpm : pref w0.val + inDeg w0 p.2 < c.m := hpos_eq ▸ hpos_lt
              rw [Function.update_of_ne (by dsimp only [revArcAddr, curAddr]; omega),
                ← hpos_eq, Function.update_self, hxp1]
      · rw [ite_eq_right (fun h => hstep h.1), clientResult_pure, clientState_pure]
        dsimp only
        have hpeq : p.2 = csrOffset G.adj (p.1 + 1) := by
          have := hhi (by omega); omega
        refine ⟨by omega, hj, by omega, by omega, fun hlt' => ?_,
          harc_eq, hoff_eq, hroff, hcur, hrev_fwd, hrev_bwd⟩
        have := csrOffset_mono G.adj (by omega : p.1 + 1 ≤ p.1 + 1 + 1)
        omega)
    (n := c.n + c.m) (a := (0, 0)) (s := s4)
    ⟨Nat.zero_le _, Nat.zero_le _, by omega, by simp [csrOffset], fun _ => Nat.zero_le _,
      hs4_inv.2.2.1, hs4_inv.2.2.2.1,
      fun u hu => hs4_inv.2.2.2.2.1 u (by rw [hres4]; exact hu),
      fun w => by simpa [inDeg] using hs4_inv.2.2.2.2.2.1 w (by rw [hres4]; exact w.isLt),
      fun w q hq1 hq2 => by simp [inDeg] at hq2; omega,
      fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  -- Extract final state where `p = (G.n, G.m)`
  obtain ⟨hu, hj, hsum, _, _, _, _, hroff, _, hrev_fwd, hrev_bwd⟩ := hs5_inv
  have hp1 : ((Memory.spec 0).clientResult s4 (iterate transScatterStep c (c.n + c.m) (0, 0))).1 =
      G.n := by omega
  have hp2 : ((Memory.spec 0).clientResult s4 (iterate transScatterStep c (c.n + c.m) (0, 0))).2 =
      G.m := by omega
  refine ⟨hn, hm, ?_, ?_, ?_, ?_, fun u w => ?_⟩
  · rw [hroff 0 (Nat.zero_le _), hpref0]
  · intro u hu'
    rw [hroff u (by omega), hroff (u + 1) (by omega)]
    exact hpref_mono u (u + 1) (Nat.le_succ u)
  · rw [hroff G.n le_rfl, hpref_n]
  · intro q hq
    -- Find unique `w` with `pref w ≤ q < pref (w + 1)`
    have hex_w : ∃ w : Fin G.n, pref w.val ≤ q ∧ q < pref (w.val + 1) := by
      suffices ∀ m ≤ G.n, q < pref m → ∃ w : Fin G.n, w.val < m ∧ pref w.val ≤ q ∧
          q < pref (w.val + 1) by
        obtain ⟨w, _, h1, h2⟩ := this G.n le_rfl (by rwa [hpref_n])
        exact ⟨w, h1, h2⟩
      intro m hm' hqm
      induction m with
      | zero => rw [hpref0] at hqm; omega
      | succ m ih =>
        by_cases hqm' : q < pref m
        · obtain ⟨w, hwm, h1, h2⟩ := ih (by omega) hqm'
          exact ⟨w, by omega, h1, h2⟩
        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, by dsimp only; omega, by dsimp only; exact hqm⟩
    obtain ⟨w, hq1, hq2⟩ := hex_w
    rw [hpref_succ_fin w] at hq2
    obtain ⟨x, hxval, _⟩ := hrev_fwd w q hq1 (by rwa [hp2])
    rw [hxval]
    exact x.isLt
  · rw [hroff w.val (by omega), hroff (w.val + 1) (by omega), hpref_succ_fin w]
    constructor
    · rintro ⟨q, hq1, hq2, hqval⟩
      obtain ⟨x, hxval, hxadj⟩ := hrev_fwd w q hq1 (by rwa [hp2])
      have hxu : x = u := Fin.ext (hxval.symm.trans hqval)
      rwa [← hxu]
    · intro hwadj
      rw [← csrAt_mem_adj_iff hcsr u w] at hwadj
      obtain ⟨k, hk1, hk2, hkval⟩ := hwadj
      rw [hcsr.1 u.val (by omega)] at hk1
      rw [Nat.add_assoc, hcsr.1 (u.val + 1) (by omega)] at hk2
      have hkm : k < G.m := by
        have := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
        have : csrOffset G.adj G.n = G.m := rfl
        omega
      obtain ⟨q, hq1, hq2, hqval⟩ := hrev_bwd u w k (by rwa [hp2]) hk1 hk2 hkval
      rw [hp2] at hq2
      exact ⟨q, hq1, hq2, hqval⟩

end TransposeCSR


end Papers.arxiv_2207_04321
