module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Peng, Xuemin Lin, Michael Yu, Wenjie
   Zhang, Lu Qin, "TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs",
   arXiv:2209.05909, https://arxiv.org/abs/2209.05909. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05909.BottomUp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Lower Bounds and Backward Unblocking (`Unblock`)

This module formalizes the block-value foundations and Algorithm 10 (`Unblock`) from Subsections 5.3
and 5.4 of Peng, Lin, Yu, Zhang, and Qin, *"TDB: Breaking All Hop-Constrained Cycles in
Billion-Scale Directed Graphs"* (`arXiv:2209.05909`, `main.tex:1354-1552`):

## Main definitions

* `Papers.arxiv_2209_05909.BlockCorrect`: Definition 6 (`def:cor_blocks`, `main.tex:1356-1360`),
  correctness of `u.block` relative to the current DFS stack `S`.
* `Papers.arxiv_2209_05909.stackBudget`: Definition 7 (`def:budget`, `main.tex:1532-1538`),
  remaining hop budget `k - (|S| - 1)`.
* `Papers.arxiv_2209_05909.BlockInvariant`: two-part Edge-Lipschitz + Return-Base invariant
  implying `BlockCorrect` globally.
* `Papers.arxiv_2209_05909.BlockState`: block-value map and exact edge-inspection step counter.
* `Papers.arxiv_2209_05909.unblock`: Algorithm 10 (`alg:unblock`, `main.tex:1468-1489`),
  recursive backward relaxation of block values along `adj_in`.

## Main results

* `Papers.arxiv_2209_05909.blockCorrect_iff_le_sdAvoiding`: **Lemma 1 (`lemma:cor_blocks`,
  `main.tex:1520-1523`)**.
* `Papers.arxiv_2209_05909.block_guard_passes_along_path`: **Lemma 2 (`lemm:c`,
  `main.tex:1542-1551`)**, sufficiency of budget and correct blocks to pass every block guard along
  an avoiding path to `s`.
* `Papers.arxiv_2209_05909.BlockInvariant.blockCorrect`: global soundness from `BlockInvariant`.
* `Papers.arxiv_2209_05909.unblockAux_lipschitz`,
  `Papers.arxiv_2209_05909.unblockAux_lowered_path`, and
  `Papers.arxiv_2209_05909.unblockAux_inPot_le`: Edge-Lipschitz restoration, path witnesses for
  lowered vertices, and exact in-degree potential amortization of Algorithm 10 (`Unblock`).
-/

public section

namespace Papers.arxiv_2209_05909

universe u

variable {V : Type u}

/-! ### Definition 6 (`def:cor_blocks`), Lemma 1, Definition 7 (`def:budget`), and Lemma 2 -/

/-- **Definition 6 (`def:cor_blocks`, `main.tex:1356-1360`)**: `block u` is *correct* relative to
start vertex `s` and current DFS stack `S` iff every directed path `p` from `u` to `s` whose
vertices prior to the final `s` avoid `S` has length at least `block u`. (In particular, if
`u ∈ S` and `u ≠ s`, this holds vacuously.) -/
def BlockCorrect (G : Digraph V) (s : V) (S : List V) (block : V → ℕ) (u : V) : Prop :=
  ∀ p, IsDirPath G u s p → (∀ x ∈ p.dropLast, x ∉ S) → block u ≤ pathLen p

/-- Semantic characterization of `BlockCorrect`. -/
theorem blockCorrect_iff {G : Digraph V} {s : V} {S : List V} {block : V → ℕ} {u : V} :
    BlockCorrect G s S block u ↔
      ∀ p, IsDirPath G u s p → (∀ x ∈ p.dropLast, x ∉ S) → block u ≤ pathLen p :=
  Iff.rfl

/-- **Lemma 1 (`lemma:cor_blocks`, `main.tex:1520-1523`)**: `u.block` is correct with respect to
stack `S` iff `u.block ≤ sd(u, s | S)`. -/
theorem blockCorrect_iff_le_sdAvoiding (G : Digraph V) (s : V) (S : List V) (block : V → ℕ)
    (u : V) :
    BlockCorrect G s S block u ↔ (block u : ℕ∞) ≤ sdAvoiding G u s {x | x ∈ S} := by
  rw [BlockCorrect, le_sdAvoiding_iff]
  simp only [Set.mem_ofPred_eq]

/-- **Definition 7 (`def:budget`, `main.tex:1532-1538`)**: remaining hop budget `k - len(S)` where
`len(S) = |S| - 1` (`Table 1`, `main.tex:361-362`). -/
@[expose]
def stackBudget (k : ℕ) (S : List V) : ℕ :=
  k - (S.length - 1)

/-- Pushing a vertex onto the stack preserves `BlockCorrect` for every vertex (`main.tex:1567`). -/
theorem BlockCorrect.push {G : Digraph V} {s : V} {S : List V} {block : V → ℕ} {u v : V}
    (h : BlockCorrect G s S block u) : BlockCorrect G s (v :: S) block u :=
  fun p hp hdisj => h p hp fun x hx hxS => hdisj x hx (List.mem_cons_of_mem v hxS)

/-- **Lemma 2 (`lemm:c`, `main.tex:1542-1551`)**: if `p` is a directed path from `u` to `s` whose
vertices after `u` and before `s` avoid `S`, `pathLen p ≤ stackBudget k S`, and every internal
vertex `x` of `p` has a correct block value w.r.t. `S`, then at every step `i` along `p`
(`1 ≤ i < p.length - 1`), the DFS block guard `(S.length - 1) + i + block p[i] ≤ k` holds. -/
theorem block_guard_passes_along_path {G : Digraph V} {k : ℕ} {s u : V} {S : List V}
    {block : V → ℕ} {p : List V}
    (hSk : S.length - 1 ≤ k)
    (hp : IsDirPath G u s p)
    (hbud : pathLen p ≤ stackBudget k S)
    (havoid : ∀ i (hi : i < p.length), 1 ≤ i → i + 1 < p.length → p[i] ∉ S)
    (hcor : ∀ x, x ∉ S → BlockCorrect G s S block x) :
    ∀ i (hi : i < p.length), 1 ≤ i → i + 1 < p.length →
      (S.length - 1) + i + block p[i] ≤ k := by
  intro i hi hi1 hilt
  have hpi_not : p[i] ∉ S := havoid i hi hi1 hilt
  have htail_path : IsDirPath G p[i] s (p.drop i) := by
    obtain ⟨_, hlast, hch⟩ := isDirPath_iff.1 hp
    refine isDirPath_iff.2 ⟨?_, ?_, hch.drop i⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hi]
    · have hne_drop : p.drop i ≠ [] := by simp; omega
      have hne_p : p ≠ [] := isDirPath_ne_nil hp
      rw [List.getLast?_eq_some_getLast hne_drop, List.getLast_drop hne_drop]
      rw [List.getLast?_eq_some_getLast hne_p] at hlast
      exact hlast
  have htail_avoid : ∀ x ∈ (p.drop i).dropLast, x ∉ S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hlen_dl : (p.drop i).dropLast.length = p.length - i - 1 := by simp
    have hj' : j < p.length - i - 1 := by omega
    have hget : (p.drop i).dropLast[j]'hj = p[i + j]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_drop]
    rw [hget]
    exact havoid (i + j) (by omega) (by omega) (by omega)
  have hble : block p[i] ≤ pathLen (p.drop i) := hcor p[i] hpi_not (p.drop i) htail_path htail_avoid
  have hplen_drop : pathLen (p.drop i) = p.length - 1 - i := by
    rw [pathLen_drop]
    omega
  have hplen : pathLen p = p.length - 1 := rfl
  unfold stackBudget at hbud
  omega

/-! ### Edge-Lipschitz + Return-Base invariant and global soundness -/

/-- Strong 2-part invariant for block correctness on vertices outside `S`:
1. **Edge-Lipschitz**: every arc `(y, z)` with `y ∉ S` and `z ≠ s` has `block y ≤ block z + 1`.
2. **Return-Edge Base**: every vertex `u ∉ S` with `(u, s) ∈ E` has `block u ≤ 1`. -/
def BlockInvariant (G : Digraph V) (s : V) (S : List V) (block : V → ℕ) : Prop :=
  (∀ y z, G.Adj y z → y ∉ S → z ≠ s → block y ≤ block z + 1) ∧
  (∀ u, u ∉ S → G.Adj u s → block u ≤ 1)

/-- Semantic characterization of `BlockInvariant`. -/
theorem blockInvariant_iff {G : Digraph V} {s : V} {S : List V} {block : V → ℕ} :
    BlockInvariant G s S block ↔
      (∀ y z, G.Adj y z → y ∉ S → z ≠ s → block y ≤ block z + 1) ∧
      (∀ u, u ∉ S → G.Adj u s → block u ≤ 1) :=
  Iff.rfl

/-- **Fundamental implication**: `BlockInvariant` implies `BlockCorrect` for every vertex `u`
whenever `block s = 0`. -/
theorem BlockInvariant.blockCorrect {G : Digraph V} {s : V} {S : List V} {block : V → ℕ}
    (hinv : BlockInvariant G s S block) (hs0 : block s = 0) (u : V) :
    BlockCorrect G s S block u := by
  intro p hp hdisj
  obtain ⟨hhead, hlast, hch⟩ := isDirPath_iff.1 hp
  have haux : ∀ (q : List V) (a : V),
      q.head? = some a → q.getLast? = some s → q.IsChain G.Adj →
      (∀ x ∈ q.dropLast, x ∉ S) → block a ≤ q.length - 1 := by
    intro q
    induction q with
    | nil => intro a hh; simp at hh
    | cons a rest ih =>
      intro a' hh hl hch' hd'
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        simp [hs0]
      | cons b rest' =>
        have hab : G.Adj a b := List.isChain_iff_getElem.1 hch' 0 (by simp)
        have ha_not : a ∉ S := hd' a (by simp)
        cases rest' with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          have h1 : block a ≤ 1 := hinv.2 a ha_not hab
          simpa using h1
        | cons c rest'' =>
          by_cases hbs : b = s
          · subst hbs
            have h1 : block a ≤ 1 := hinv.2 a ha_not hab
            simp only [List.length_cons]
            omega
          · have hlip : block a ≤ block b + 1 := hinv.1 a b hab ha_not hbs
            have hih : block b ≤ (b :: c :: rest'').length - 1 := by
              refine ih b rfl ?_ hch'.tail fun x hx => hd' x ?_
              · simpa using hl
              · exact List.mem_cons_of_mem a hx
            simp only [List.length_cons] at hih ⊢
            omega
  exact haux p u hhead hlast hch hdisj

/-! ### Path-shortening and avoiding-suffix helpers -/

/-- Extending a directed path `p` ending at `w` by an arc `(w, v)` yields a directed path ending
at `v`. -/
theorem isDirPath_append_singleton {G : Digraph V} {u w v : V} {p : List V}
    (hp : IsDirPath G u w p) (hwv : G.Adj w v) : IsDirPath G u v (p ++ [v]) := by
  obtain ⟨hh, hl, hch⟩ := isDirPath_iff.1 hp
  have hpne : p ≠ [] := isDirPath_ne_nil hp
  refine isDirPath_iff.2 ⟨?_, by simp, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hpne, hh]
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton v, ?_⟩
    intro x hx y hy
    rw [hl, Option.mem_some_iff] at hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst hx hy
    exact hwv

/-- Every directed walk from `u` to `v` contains a simple (duplicate-free) directed path from `u`
to `v` of no greater hop length using a subset of its vertices. -/
theorem isDirPath_exists_nodup {G : Digraph V} {u v : V} :
    ∀ p, IsDirPath G u v p →
      ∃ q, IsDirPath G u v q ∧ q.Nodup ∧ pathLen q ≤ pathLen p ∧ ∀ x ∈ q, x ∈ p := by
  intro p
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    intro hp
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd, le_rfl, fun _ h => h⟩
    · have hdup : ∃ i j, ∃ (hi : i < p.length) (hj : j < p.length), i < j ∧ p[i] = p[j] := by
        by_contra h
        push Not at h
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (h i j hi hj hlt hij).elim
        · rfl
        · exact (h j i hj hi hgt hij.symm).elim
      obtain ⟨i, j, hi, hj, hij, hpeq⟩ := hdup
      let p' := p.take i ++ p.drop j
      obtain ⟨hh, hl, hch⟩ := isDirPath_iff.1 hp
      have hpne : p ≠ [] := isDirPath_ne_nil hp
      have hdrop_ne : p.drop j ≠ [] := by simp; omega
      have hp'_path : IsDirPath G u v p' := by
        refine isDirPath_iff.2 ⟨?_, ?_, ?_⟩
        · by_cases hi0 : i = 0
          · subst hi0
            simp only [p', List.take_zero, List.nil_append, List.head?_drop,
              List.getElem?_eq_getElem hj, ← hpeq]
            rw [← List.getElem?_eq_getElem hi, ← List.head?_eq_getElem?]
            exact hh
          · have htake_ne : p.take i ≠ [] := by
              simp [List.take_eq_nil_iff, hpne, hi0]
            rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take, ite_eq_right hi0]
            exact hh
        · rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne,
            List.getLast_drop hdrop_ne, ← List.getLast?_eq_some_getLast hpne]
          exact hl
        · rw [List.isChain_append]
          refine ⟨hch.take i, hch.drop j, ?_⟩
          intro x hx y hy
          have hi0 : 0 < i := by
            by_contra h0
            have : i = 0 := by omega
            simp [this] at hx
          have htake_ne : p.take i ≠ [] := by
            simp [List.take_eq_nil_iff, hpne, show i ≠ 0 by omega]
          rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_some_iff] at hx
          have hx_eq : x = p[i - 1]'(by omega) := by
            rw [← hx, List.getLast_eq_getElem, List.getElem_take]
            congr 1
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
          rw [List.head?_drop, List.getElem?_eq_getElem hj, Option.mem_some_iff] at hy
          rw [hx_eq, ← hy, ← hpeq]
          have hstep := List.isChain_iff_getElem.1 hch (i - 1) (by omega)
          simpa [Nat.sub_add_cancel hi0] using hstep
      have hlen_lt : p'.length < n := by
        simp only [p', List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨q, hq_path, hq_nd, hq_len, hq_sub⟩ := ih p'.length hlen_lt p' rfl hp'_path
      refine ⟨q, hq_path, hq_nd, ?_, fun x hx => ?_⟩
      · have : pathLen p' ≤ pathLen p := pathLen_le_of_length_le <| by
          simp only [p', List.length_append, List.length_take, List.length_drop]
          omega
        exact hq_len.trans this
      · rcases List.mem_append.1 (hq_sub x hx) with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2

/-- Any directed path `p` intersecting a list `S'` admits a simple suffix starting at some `x ∈ S'`
whose tail avoids `S'`. -/
theorem exists_suffix_avoiding {G : Digraph V} {S' : List V} {v : V} :
    ∀ (p : List V) (a : V), IsDirPath G a v p → (∃ w ∈ p, w ∈ S') →
      ∃ x ∈ S', ∃ q, IsDirPath G x v q ∧ q.Nodup ∧ pathLen q ≤ pathLen p ∧
        (∀ y ∈ q, y ∈ p) ∧ (∀ y ∈ q.tail, y ∉ S') := by
  intro p
  induction p with
  | nil => intro a hp; exact (isDirPath_ne_nil hp rfl).elim
  | cons a rest ih =>
    intro a' hp hex
    obtain ⟨hh, hl, hch⟩ := isDirPath_iff.1 hp
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a'
    by_cases hrest : ∃ w ∈ rest, w ∈ S'
    · cases rest with
      | nil => obtain ⟨w, hw, _⟩ := hrest; simp at hw
      | cons b rest' =>
        have hbp : IsDirPath G b v (b :: rest') :=
          isDirPath_iff.2 ⟨rfl, by simpa using hl, hch.tail⟩
        obtain ⟨x, hxS, q, hq, hqnd, hqlen, hqsub, hqav⟩ := ih b hbp hrest
        refine ⟨x, hxS, q, hq, hqnd, ?_, fun y hy => List.mem_cons_of_mem a (hqsub y hy), hqav⟩
        rw [pathLen_cons_of_ne_nil (List.cons_ne_nil b rest')]
        omega
    · push Not at hrest
      have haS : a ∈ S' := by
        obtain ⟨w, hw, hwS⟩ := hex
        rcases List.mem_cons.1 hw with rfl | hwr
        · exact hwS
        · exact (hrest w hwr hwS).elim
      obtain ⟨q, hq, hqnd, hqlen, hqsub⟩ := isDirPath_exists_nodup (a :: rest) hp
      refine ⟨a, haS, q, hq, hqnd, hqlen, hqsub, ?_⟩
      intro y hy
      cases q with
      | nil => simp at hy
      | cons hd tl =>
        have hhd : hd = a := by
          have := (isDirPath_iff.1 hq).1
          simpa using this
        subst hd
        simp only [List.tail_cons] at hy
        have hy_ne : y ≠ a := fun h => by
          subst h
          exact (List.nodup_cons.1 hqnd).1 hy
        rcases List.mem_cons.1 (hqsub y (List.mem_cons_of_mem a hy)) with hya | hyr
        · exact (hy_ne hya).elim
        · exact hrest y hyr

/-! ### Algorithm 10 (`alg:unblock`, `main.tex:1468-1489`): Recursive backward unblocking -/

/-- State carried during `NodeNecessary` and `Unblock`: current `block` map and exact
edge-inspection count `steps`. -/
@[ext]
structure BlockState (V : Type u) where
  /-- Current lower bound `u.block` for each vertex `u`. -/
  block : V → ℕ
  /-- Cumulative edge inspections performed so far. -/
  steps : ℕ

/-- Potential function measuring the total block sum `∑ v, block v`. -/
@[expose]
def blockSum [Fintype V] (block : V → ℕ) : ℕ :=
  ∑ v : V, block v

private theorem blockSum_le_of_le [Fintype V] {b₁ b₂ : V → ℕ} (h : ∀ v, b₁ v ≤ b₂ v) :
    blockSum b₁ ≤ blockSum b₂ :=
  Finset.sum_le_sum fun v _ => h v

private theorem blockSum_update_lt [Fintype V] [DecidableEq V] {block : V → ℕ} {u : V} {l : ℕ}
    (hlt : l < block u) :
    blockSum (Function.update block u l) < blockSum block := by
  unfold blockSum
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · by_cases hvu : v = u
    · subst hvu; simp; omega
    · simp [hvu]
  · simp [hlt]

/-- Fuel-indexed auxiliary for Algorithm 10 (`Unblock`, `main.tex:1468-1489`). When invoked with
`fuel ≥ ∑ v, st.block v`, every recursive branch terminates before reaching `fuel = 0`. -/
@[expose]
def unblockAux [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ℕ → V → ℕ → BlockState V → BlockState V
  | 0, _, _, st => st
  | fuel + 1, u, l, st =>
    if l < st.block u then
      let st₁ : BlockState V := ⟨Function.update st.block u l, st.steps⟩
      (G.adjIn u).foldl (fun cur v =>
        let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
        if v ≠ s ∧ l + 1 < cur.block v then
          unblockAux G s fuel v (l + 1) cur₁
        else
          cur₁) st₁
    else
      st

/-- **Algorithm 10 (`Unblock`, `main.tex:1468-1489`)**: lowers `u.block` to `l` (when `l < u.block`)
and recursively relaxes in-neighbors `v ∈ adj_in[u] \ {s}` with `v.block > l + 1` to `l + 1`. -/
@[expose]
def unblock [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) (u : V) (l : ℕ)
    (st : BlockState V) : BlockState V :=
  unblockAux G s (blockSum st.block) u l st

private theorem foldl_unblockStep_preserves [DecidableEq V] (G : AdjDigraph V) (s : V)
    (fuel l : ℕ) (P : BlockState V → Prop)
    (hstep : ∀ w cur, w ≠ s → l + 1 < cur.block w → P cur →
      P (unblockAux G s fuel w (l + 1) ⟨cur.block, cur.steps + 1⟩))
    (hskip : ∀ cur, P cur → P ⟨cur.block, cur.steps + 1⟩) :
    ∀ (ws : List V) (cur : BlockState V), P cur →
      P (ws.foldl (fun cur w =>
        let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
        if w ≠ s ∧ l + 1 < cur.block w then unblockAux G s fuel w (l + 1) cur₁ else cur₁) cur)
  | [], _, hcur => hcur
  | w :: ws, cur, hcur => by
    simp only [List.foldl_cons]
    refine foldl_unblockStep_preserves G s fuel l P hstep hskip ws _ ?_
    by_cases hw : w ≠ s ∧ l + 1 < cur.block w
    · rw [ite_eq_left hw]; exact hstep w cur hw.1 hw.2 hcur
    · rw [ite_eq_right hw]; exact hskip cur hcur

/-- `unblockAux` never increases any vertex's block value. -/
theorem unblockAux_block_le [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st v, (unblockAux G s fuel u l st).block v ≤ st.block v := by
  intro fuel
  induction fuel with
  | zero => intro u l st v; exact le_rfl
  | succ fuel ih =>
    intro u l st v
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      refine foldl_unblockStep_preserves G s fuel l (fun cur => cur.block v ≤ st.block v)
        (fun w cur _ _ hcur => (ih w (l + 1) ⟨cur.block, cur.steps + 1⟩ v).trans hcur)
        (fun _ hcur => hcur) (G.adjIn u) _ ?_
      dsimp only
      by_cases hvu : v = u
      · subst hvu; simp; omega
      · simp [hvu]
    · rw [ite_eq_right hlt]

/-- `unblockAux` never decreases the step counter. -/
theorem unblockAux_steps_ge [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st, st.steps ≤ (unblockAux G s fuel u l st).steps := by
  intro fuel
  induction fuel with
  | zero => intro u l st; exact le_rfl
  | succ fuel ih =>
    intro u l st
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      have hfold : ∀ (ws : List V) (cur : BlockState V),
          cur.steps ≤ (ws.foldl (fun cur w =>
            let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
            if w ≠ s ∧ l + 1 < cur.block w then unblockAux G s fuel w (l + 1) cur₁ else cur₁)
            cur).steps := by
        intro ws
        induction ws with
        | nil => intro cur; exact le_rfl
        | cons w ws ihw =>
          intro cur
          simp only [List.foldl_cons]
          refine le_trans ?_ (ihw _)
          by_cases hw : w ≠ s ∧ l + 1 < cur.block w
          · rw [ite_eq_left hw]
            exact le_trans (Nat.le_succ cur.steps) (ih w (l + 1) ⟨cur.block, cur.steps + 1⟩)
          · rw [ite_eq_right hw]
            exact Nat.le_succ cur.steps
      exact hfold (G.adjIn u) ⟨Function.update st.block u l, st.steps⟩
    · rw [ite_eq_right hlt]

/-- `unblockAux` preserves `block s` whenever `u ≠ s`. -/
theorem unblockAux_block_s [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st, u ≠ s → (unblockAux G s fuel u l st).block s = st.block s := by
  intro fuel
  induction fuel with
  | zero => intro u l st _; rfl
  | succ fuel ih =>
    intro u l st hus
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      refine foldl_unblockStep_preserves G s fuel l (fun cur => cur.block s = st.block s)
        (fun w cur hws _ hcur => (ih w (l + 1) ⟨cur.block, cur.steps + 1⟩ hws).trans hcur)
        (fun _ hcur => hcur) (G.adjIn u) _ ?_
      simp [Function.update, hus.symm]
    · rw [ite_eq_right hlt]

/-- `unblockAux` leaves unchanged any vertex whose block is already strictly below `l`. -/
theorem unblockAux_eq_of_lt [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st w, st.block w < l → (unblockAux G s fuel u l st).block w = st.block w := by
  intro fuel
  induction fuel with
  | zero => intro u l st w _; rfl
  | succ fuel ih =>
    intro u l st w hwl
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      have hwu : w ≠ u := by intro h; subst h; omega
      have hfold : ∀ (ws : List V) (cur : BlockState V), cur.block w < l →
          (ws.foldl (fun cur v =>
            let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
            if v ≠ s ∧ l + 1 < cur.block v then unblockAux G s fuel v (l + 1) cur₁ else cur₁)
            cur).block w = cur.block w := by
        intro ws
        induction ws with
        | nil => intro cur _; rfl
        | cons v vs ihv =>
          intro cur hcur
          simp only [List.foldl_cons]
          by_cases hv : v ≠ s ∧ l + 1 < cur.block v
          · rw [ite_eq_left hv]
            have hstep : (unblockAux G s fuel v (l + 1) ⟨cur.block, cur.steps + 1⟩).block w =
                cur.block w := ih v (l + 1) ⟨cur.block, cur.steps + 1⟩ w (by dsimp only; omega)
            rw [ihv _ (by rw [hstep]; exact hcur), hstep]
          · rw [ite_eq_right hv]
            exact ihv _ hcur
      have hst1 : (Function.update st.block u l) w = st.block w := by simp [hwu]
      rw [hfold _ _ (by dsimp only; rw [hst1]; exact hwl)]
      exact hst1
    · rw [ite_eq_right hlt]

/-- `unblockAux` preserves the lower bound `1 ≤ block v` for `v ≠ s` whenever `1 ≤ l`. -/
theorem unblockAux_ge_one [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st, 1 ≤ l → (∀ v, v ≠ s → 1 ≤ st.block v) →
      ∀ v, v ≠ s → 1 ≤ (unblockAux G s fuel u l st).block v := by
  intro fuel
  induction fuel with
  | zero => intro u l st _ h1 v hvs; exact h1 v hvs
  | succ fuel ih =>
    intro u l st hl1 h1 v hvs
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      have hfold : ∀ (ws : List V) (cur : BlockState V),
          (∀ w, w ≠ s → 1 ≤ cur.block w) →
          ∀ w, w ≠ s → 1 ≤ (ws.foldl (fun cur x =>
            let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
            if x ≠ s ∧ l + 1 < cur.block x then unblockAux G s fuel x (l + 1) cur₁ else cur₁)
            cur).block w := by
        intro ws
        induction ws with
        | nil => intro cur hcur w hws; exact hcur w hws
        | cons x xs ihx =>
          intro cur hcur w hws
          simp only [List.foldl_cons]
          refine ihx _ (fun z hzs => ?_) w hws
          by_cases hx : x ≠ s ∧ l + 1 < cur.block x
          · rw [ite_eq_left hx]
            exact ih x (l + 1) ⟨cur.block, cur.steps + 1⟩ (by omega) hcur z hzs
          · rw [ite_eq_right hx]
            exact hcur z hzs
      refine hfold (G.adjIn u) _ (fun w hws => ?_) v hvs
      dsimp only
      by_cases hwu : w = u
      · subst hwu; simpa using hl1
      · simp [hwu, h1 w hws]
    · rw [ite_eq_right hlt]
      exact h1 v hvs

/-- When given sufficient fuel `blockSum st.block ≤ fuel`, `unblockAux` enforces `block u ≤ l`. -/
theorem unblockAux_self_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st, blockSum st.block ≤ fuel → (unblockAux G s fuel u l st).block u ≤ l := by
  intro fuel u l st hfuel
  cases fuel with
  | zero =>
    have h0 : st.block u = 0 := by
      have hle : st.block u ≤ blockSum st.block :=
        Finset.single_le_sum (fun v _ => Nat.zero_le (st.block v)) (Finset.mem_univ u)
      omega
    simp [unblockAux, h0]
  | succ fuel =>
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      refine foldl_unblockStep_preserves G s fuel l (fun cur => cur.block u ≤ l)
        (fun w cur _ _ hcur =>
          (unblockAux_block_le G s fuel w (l + 1) ⟨cur.block, cur.steps + 1⟩ u).trans hcur)
        (fun _ hcur => hcur) (G.adjIn u) _ (by simp)
    · rw [ite_eq_right hlt]
      omega

/-- Edge-Lipschitz preservation of `unblockAux` modulo an arbitrary set `E₀` of exempt arcs. -/
theorem unblockAux_lipschitz [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel (E₀ : V → V → Prop) u l st,
      u ≠ s → blockSum st.block ≤ fuel →
      (∀ y z, G.toDigraph.Adj y z → y ≠ s → z ≠ s → E₀ y z ∨ st.block y ≤ st.block z + 1) →
      ∀ y z, G.toDigraph.Adj y z → y ≠ s → z ≠ s →
        E₀ y z ∨
          (unblockAux G s fuel u l st).block y ≤ (unblockAux G s fuel u l st).block z + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro E₀ u l st _ _ hlip y z hyz hys hzs
    exact hlip y z hyz hys hzs
  | succ fuel ih =>
    intro E₀ u l st hus hfuel hlip
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      set st₁ : BlockState V := ⟨Function.update st.block u l, st.steps⟩
      have hsum₁ : blockSum st₁.block ≤ fuel := by
        have hlt_sum := blockSum_update_lt hlt
        dsimp only [st₁]
        omega
      have hfold : ∀ (ws : List V) (cur : BlockState V),
          cur.block u = l → blockSum cur.block ≤ fuel →
          (∀ y z, G.toDigraph.Adj y z → y ≠ s → z ≠ s →
            (E₀ y z ∨ (z = u ∧ y ∈ ws)) ∨ cur.block y ≤ cur.block z + 1) →
          ∀ y z, G.toDigraph.Adj y z → y ≠ s → z ≠ s →
            E₀ y z ∨
              (ws.foldl (fun cur w =>
                let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
                if w ≠ s ∧ l + 1 < cur.block w then unblockAux G s fuel w (l + 1) cur₁ else cur₁)
                cur).block y ≤
              (ws.foldl (fun cur w =>
                let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
                if w ≠ s ∧ l + 1 < cur.block w then unblockAux G s fuel w (l + 1) cur₁ else cur₁)
                cur).block z + 1 := by
        intro ws
        induction ws with
        | nil =>
          intro cur _ _ hcur y z hyz hys hzs
          rcases hcur y z hyz hys hzs with (hE | ⟨_, hmem⟩) | hle
          · exact Or.inl hE
          · simp at hmem
          · exact Or.inr hle
        | cons w ws ihw =>
          intro cur hcu hcsum hcur
          simp only [List.foldl_cons]
          by_cases hw : w ≠ s ∧ l + 1 < cur.block w
          · rw [ite_eq_left hw]
            set nxt := unblockAux G s fuel w (l + 1) ⟨cur.block, cur.steps + 1⟩
            have hnxt_u : nxt.block u = l := by
              have hlt' : (⟨cur.block, cur.steps + 1⟩ : BlockState V).block u < l + 1 := by
                dsimp only; omega
              simpa [nxt, hcu] using unblockAux_eq_of_lt G s fuel w (l + 1)
                ⟨cur.block, cur.steps + 1⟩ u hlt'
            have hnxt_w : nxt.block w ≤ l + 1 :=
              unblockAux_self_le G s fuel w (l + 1) ⟨cur.block, cur.steps + 1⟩ hcsum
            have hnxt_sum : blockSum nxt.block ≤ fuel :=
              (blockSum_le_of_le (unblockAux_block_le G s fuel w (l + 1) _)).trans hcsum
            have hnxt_lip := ih (fun y z => E₀ y z ∨ (z = u ∧ y ∈ w :: ws)) w (l + 1)
              ⟨cur.block, cur.steps + 1⟩ hw.1 hcsum hcur
            refine ihw nxt hnxt_u hnxt_sum ?_
            intro y z hyz hys hzs
            rcases hnxt_lip y z hyz hys hzs with (hE | ⟨rfl, hyw⟩) | hle
            · exact Or.inl (Or.inl hE)
            · rcases List.mem_cons.1 hyw with rfl | hyws
              · exact Or.inr (by omega)
              · exact Or.inl (Or.inr ⟨rfl, hyws⟩)
            · exact Or.inr hle
          · rw [ite_eq_right hw]
            refine ihw ⟨cur.block, cur.steps + 1⟩ hcu hcsum ?_
            intro y z hyz hys hzs
            rcases hcur y z hyz hys hzs with (hE | ⟨rfl, hyw⟩) | hle
            · exact Or.inl (Or.inl hE)
            · rcases List.mem_cons.1 hyw with rfl | hyws
              · have : cur.block y ≤ l + 1 := by
                  by_cases hgt : l + 1 < cur.block y
                  · exact (hw ⟨hys, hgt⟩).elim
                  · omega
                exact Or.inr (by dsimp only; omega)
              · exact Or.inl (Or.inr ⟨rfl, hyws⟩)
            · exact Or.inr hle
      refine hfold (G.adjIn u) st₁ (by simp [st₁]) hsum₁ ?_
      intro y z hyz hys hzs
      by_cases hzu : z = u
      · subst hzu
        exact Or.inl (Or.inr ⟨rfl, (G.mem_adjIn_iff y z).2 hyz⟩)
      · rcases hlip y z hyz hys hzs with hE | hle
        · exact Or.inl (Or.inl hE)
        · refine Or.inr ?_
          have hy_le : st₁.block y ≤ st.block y := by
            dsimp only [st₁]
            by_cases hyu : y = u
            · subst hyu; simp; omega
            · simp [hyu]
          have hz_eq : st₁.block z = st.block z := by simp [st₁, hzu]
          omega
    · rw [ite_eq_right hlt]
      exact hlip

/-- Path witness for vertices lowered by `unblockAux`: every `w` whose block strictly drops
admits a directed path from `w` to `u` avoiding `s` of length `≤ block' w - l`. -/
theorem unblockAux_lowered_path [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st w, u ≠ s → (unblockAux G s fuel u l st).block w < st.block w →
      ∃ p, IsDirPath G.toDigraph w u p ∧ (∀ x ∈ p, x ≠ s) ∧
        pathLen p + l ≤ (unblockAux G s fuel u l st).block w := by
  intro fuel
  induction fuel with
  | zero => intro u l st w _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  | succ fuel ih =>
    intro u l st w hus hdrop
    unfold unblockAux at hdrop ⊢
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt] at hdrop ⊢
      set st₁ : BlockState V := ⟨Function.update st.block u l, st.steps⟩
      have hfold : ∀ (ws : List V) (cur : BlockState V),
          (∀ v ∈ ws, G.toDigraph.Adj v u) →
          (∀ z, cur.block z < st.block z →
            ∃ p, IsDirPath G.toDigraph z u p ∧ (∀ x ∈ p, x ≠ s) ∧ pathLen p + l ≤ cur.block z) →
          ∀ z, (ws.foldl (fun cur v =>
            let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
            if v ≠ s ∧ l + 1 < cur.block v then unblockAux G s fuel v (l + 1) cur₁ else cur₁)
            cur).block z < st.block z →
          ∃ p, IsDirPath G.toDigraph z u p ∧ (∀ x ∈ p, x ≠ s) ∧
            pathLen p + l ≤ (ws.foldl (fun cur v =>
              let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
              if v ≠ s ∧ l + 1 < cur.block v then unblockAux G s fuel v (l + 1) cur₁ else cur₁)
              cur).block z := by
        intro ws
        induction ws with
        | nil => intro cur _ hcur z hz; exact hcur z hz
        | cons v vs ihv =>
          intro cur hws hcur z hz
          simp only [List.foldl_cons] at hz ⊢
          have hvu : G.toDigraph.Adj v u := hws v (List.mem_cons_self ..)
          have hvs : ∀ x ∈ vs, G.toDigraph.Adj x u :=
            fun x hx => hws x (List.mem_cons_of_mem v hx)
          by_cases hv : v ≠ s ∧ l + 1 < cur.block v
          · rw [ite_eq_left hv] at hz ⊢
            set nxt := unblockAux G s fuel v (l + 1) ⟨cur.block, cur.steps + 1⟩
            refine ihv nxt hvs (fun y hy => ?_) z hz
            by_cases hydrop : nxt.block y < cur.block y
            · obtain ⟨p, hp, hpns, hplen⟩ := ih v (l + 1) ⟨cur.block, cur.steps + 1⟩ y hv.1 hydrop
              refine ⟨p ++ [u], isDirPath_append_singleton hp hvu, ?_, ?_⟩
              · intro x hx
                rcases List.mem_append.1 hx with hxp | hxu
                · exact hpns x hxp
                · simp only [List.mem_singleton] at hxu
                  subst hxu
                  exact hus
              · have hpne : p ≠ [] := isDirPath_ne_nil hp
                have hlen_app : pathLen (p ++ [u]) = pathLen p + 1 :=
                  pathLen_append_singleton hpne u
                dsimp only [nxt]
                omega
            · have hyeq : nxt.block y = cur.block y :=
                le_antisymm (unblockAux_block_le G s fuel v (l + 1) _ y) (Nat.le_of_not_lt hydrop)
              rw [hyeq] at hy ⊢
              exact hcur y hy
          · rw [ite_eq_right hv] at hz ⊢
            exact ihv ⟨cur.block, cur.steps + 1⟩ hvs hcur z hz
      refine hfold (G.adjIn u) st₁ (fun v hv => (G.mem_adjIn_iff v u).1 hv) (fun z hz => ?_) w hdrop
      by_cases hzu : z = u
      · subst hzu
        refine ⟨[z], isDirPath_singleton G.toDigraph z, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hus
        · simp [pathLen_singleton, st₁]
      · simp [st₁, hzu] at hz
    · rw [ite_eq_right hlt] at hdrop
      exact (Nat.lt_irrefl _ hdrop).elim

/-- In-degree weighted potential `Ψ(block) = ∑_{v ≠ s} block v * |adj_in[v]|`. -/
@[expose]
def inPot [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) (block : V → ℕ) : ℕ :=
  ∑ v : V, if v = s then 0 else block v * (G.adjIn v).length

private theorem inPot_update_add [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V)
    {block : V → ℕ} {u : V} {l : ℕ} (hus : u ≠ s) (hlt : l < block u) :
    (G.adjIn u).length + inPot G s (Function.update block u l) ≤ inPot G s block := by
  unfold inPot
  have hdiff : ∀ v : V,
      (if v = u then (G.adjIn u).length else 0) +
        (if v = s then 0 else Function.update block u l v * (G.adjIn v).length) ≤
      (if v = s then 0 else block v * (G.adjIn v).length) := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte, hus, Function.update_self]
      have h1 : l + 1 ≤ block v := hlt
      calc (G.adjIn v).length + l * (G.adjIn v).length
          = (l + 1) * (G.adjIn v).length := by ring
        _ ≤ block v * (G.adjIn v).length := Nat.mul_le_mul_right _ h1
    · simp only [hvu, ↓reduceIte, zero_add, Function.update_of_ne hvu]
      exact le_rfl
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hdiff v
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u] at hsum
  simpa using hsum

/-- Exact in-degree potential amortization of `unblockAux`: every edge inspection is paid for by a
corresponding drop in `inPot`. -/
theorem unblockAux_inPot_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) :
    ∀ fuel u l st, u ≠ s →
      (unblockAux G s fuel u l st).steps - st.steps +
        inPot G s (unblockAux G s fuel u l st).block ≤ inPot G s st.block := by
  intro fuel
  induction fuel with
  | zero => intro u l st _; simp [unblockAux]
  | succ fuel ih =>
    intro u l st hus
    unfold unblockAux
    by_cases hlt : l < st.block u
    · rw [ite_eq_left hlt]
      let stepFn : BlockState V → V → BlockState V := fun cur v =>
        let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
        if v ≠ s ∧ l + 1 < cur.block v then unblockAux G s fuel v (l + 1) cur₁ else cur₁
      have hfold : ∀ (ws : List V) (cur : BlockState V),
          (ws.foldl stepFn cur).steps - cur.steps + inPot G s (ws.foldl stepFn cur).block ≤
            ws.length + inPot G s cur.block ∧
          cur.steps ≤ (ws.foldl stepFn cur).steps := by
        intro ws
        induction ws with
        | nil => intro cur; simp
        | cons v vs ihv =>
          intro cur
          simp only [List.foldl_cons, List.length_cons]
          have hstep_def : stepFn cur v =
              if v ≠ s ∧ l + 1 < cur.block v then
                unblockAux G s fuel v (l + 1) ⟨cur.block, cur.steps + 1⟩
              else ⟨cur.block, cur.steps + 1⟩ := rfl
          rw [hstep_def]
          by_cases hv : v ≠ s ∧ l + 1 < cur.block v
          · rw [ite_eq_left hv]
            set nxt := unblockAux G s fuel v (l + 1) ⟨cur.block, cur.steps + 1⟩
            have h1 := ih v (l + 1) ⟨cur.block, cur.steps + 1⟩ hv.1
            have h1ge : cur.steps + 1 ≤ nxt.steps :=
              unblockAux_steps_ge G s fuel v (l + 1) ⟨cur.block, cur.steps + 1⟩
            obtain ⟨h2, h2ge⟩ := ihv nxt
            dsimp only [nxt] at h1 h1ge h2 h2ge ⊢
            constructor <;> omega
          · rw [ite_eq_right hv]
            obtain ⟨h2, h2ge⟩ := ihv ⟨cur.block, cur.steps + 1⟩
            dsimp only at h2 h2ge
            constructor <;> omega
      have hupd := inPot_update_add G s hus hlt
      obtain ⟨hf, _⟩ := hfold (G.adjIn u) ⟨Function.update st.block u l, st.steps⟩
      change (List.foldl stepFn ⟨Function.update st.block u l, st.steps⟩ (G.adjIn u)).steps -
          st.steps + inPot G s
            (List.foldl stepFn ⟨Function.update st.block u l, st.steps⟩ (G.adjIn u)).block ≤
          inPot G s st.block
      dsimp only at hf
      omega
    · rw [ite_eq_right hlt]
      simp

/-! ### Stack well-formedness, unblock witness paths, and two-phase potentials -/

/-- Well-formedness predicate for a DFS stack `S` (head = current top, tail ends at `s`). -/
def ValidStack (G : AdjDigraph V) (s : V) (S : List V) : Prop :=
  S ≠ [] ∧ S.Nodup ∧ S.getLast? = some s ∧ S.reverse.IsChain G.toDigraph.Adj

/-- Semantic characterization of `ValidStack`. -/
theorem validStack_iff {G : AdjDigraph V} {s : V} {S : List V} :
    ValidStack G s S ↔ S ≠ [] ∧ S.Nodup ∧ S.getLast? = some s ∧ S.reverse.IsChain G.toDigraph.Adj :=
  Iff.rfl

/-- The singleton stack `[s]` is always valid. -/
theorem validStack_singleton (G : AdjDigraph V) (s : V) : ValidStack G s [s] :=
  ⟨by simp, List.nodup_singleton s, rfl, List.isChain_singleton s⟩

/-- Pushing an unvisited out-neighbor `u` of the stack top preserves `ValidStack`. -/
theorem validStack_push {G : AdjDigraph V} {s u : V} {S : List V}
    (hS : ValidStack G s S) (huS : u ∉ S) (hadj : ∀ h, S.head? = some h → G.toDigraph.Adj h u) :
    ValidStack G s (u :: S) := by
  obtain ⟨hne, hnd, hlast, hch⟩ := hS
  refine ⟨List.cons_ne_nil u S, List.nodup_cons.2 ⟨huS, hnd⟩, ?_, ?_⟩
  · rw [List.getLast?_cons, hlast]; rfl
  · rw [List.reverse_cons, List.isChain_append]
    refine ⟨hch, List.isChain_singleton u, ?_⟩
    intro x hx y hy
    rw [List.getLast?_reverse] at hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst hy
    exact hadj x hx

/-- Ghost invariant tracking the set `L` of vertices ever lowered by `unblock` during completed
depth-1 iterations `Done`: every `v ∈ L` admits a directed path avoiding `s` to some `a₀ ∈ Done`
with `(a₀, s) ∈ E` of length `≤ block v - 1`. -/
def UnblockWitnessInv (G : AdjDigraph V) (s : V) (Done L : Finset V) (block : V → ℕ) : Prop :=
  ∀ v ∈ L, v ≠ s ∧ ∃ a₀ ∈ Done, G.toDigraph.Adj a₀ s ∧
    ∃ p, IsDirPath G.toDigraph v a₀ p ∧ (∀ x ∈ p, x ≠ s) ∧ pathLen p + 1 ≤ block v

/-- Semantic characterization of `UnblockWitnessInv`. -/
theorem unblockWitnessInv_iff {G : AdjDigraph V} {s : V} {Done L : Finset V} {block : V → ℕ} :
    UnblockWitnessInv G s Done L block ↔
      ∀ v ∈ L, v ≠ s ∧ ∃ a₀ ∈ Done, G.toDigraph.Adj a₀ s ∧
        ∃ p, IsDirPath G.toDigraph v a₀ p ∧ (∀ x ∈ p, x ≠ s) ∧ pathLen p + 1 ≤ block v :=
  Iff.rfl

/-- If a vertex `u ∈ L` is pushed during `dfsInner` on a fresh depth-1 branch `a ∉ Done`, then
combining the DFS stack prefix with the `UnblockWitnessInv` path yields a constrained cycle
starting with `s → a`. -/
theorem exists_cycle_path_of_push_L {G : AdjDigraph V} {k : ℕ} {s a u : V}
    {Done L : Finset V} {S : List V} {block : V → ℕ}
    (hS' : ValidStack G s (u :: S))
    (hS'_second : (u :: S).reverse[1]? = some a)
    (haDone : a ∉ Done) (hguard : S.length + block u ≤ k)
    (hwit : UnblockWitnessInv G s Done L block) (huL : u ∈ L) :
    ∃ p, IsDirPath G.toDigraph a s p ∧ p.Nodup ∧ (∀ x ∈ p.dropLast, x ∉ ([s] : List V)) ∧
      1 + pathLen p ≤ k ∧ 2 ≤ pathLen p := by
  obtain ⟨_, a₀, ha₀Done, ha₀s, p₀, hp₀, hp₀ns, hp₀len⟩ := hwit u huL
  set S' := u :: S
  have hq_ex := exists_suffix_avoiding (S' := S') p₀ u hp₀
    ⟨u, List.mem_of_head? (isDirPath_iff.1 hp₀).1, List.mem_cons_self ..⟩
  obtain ⟨x, hxS', q, hq, hqnd, hqlen, hqsub, hqav⟩ := hq_ex
  have hxs : x ≠ s := hp₀ns x (hqsub x (List.mem_of_head? (isDirPath_iff.1 hq).1))
  have hS'_rev_mem : x ∈ S'.reverse := List.mem_reverse.2 hxS'
  obtain ⟨idx, hidx, hget_x⟩ := List.mem_iff_getElem.1 hS'_rev_mem
  have hS'_rev_nd : S'.reverse.Nodup := List.nodup_reverse.2 hS'.2.1
  have hS'_rev_head : S'.reverse.head? = some s := by
    rw [List.head?_reverse]; exact hS'.2.2.1
  have hidx_pos : 1 ≤ idx := by
    by_contra h0
    have hidx0 : idx = 0 := by omega
    subst hidx0
    have : S'.reverse.head? = some x := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hidx, hget_x]
    rw [hS'_rev_head, Option.some.injEq] at this
    exact hxs this.symm
  let pref := (S'.reverse.take (idx + 1)).drop 1
  have hpref_len : pref.length = idx := by
    simp only [pref, List.length_drop, List.length_take]
    omega
  have hpref_ne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpref_head : pref.head? = some a := by
    rw [List.head?_drop, List.getElem?_take_of_lt (by omega)]
    exact hS'_second
  have hpref_last : pref.getLast? = some x := by
    rw [List.getLast?_eq_some_getLast hpref_ne, List.getLast_drop hpref_ne,
      List.getLast_eq_getElem, List.getElem_take]
    congr 1
    have hlt : (S'.reverse.take (idx + 1)).length - 1 = idx := by
      simp only [List.length_take]; omega
    simp only [hlt, hget_x]
  have hpref_ch : pref.IsChain G.toDigraph.Adj := (hS'.2.2.2.take (idx + 1)).drop 1
  have hpref_nd : pref.Nodup := hS'_rev_nd.take.drop
  have hpref_sub_S' : ∀ y ∈ pref, y ∈ S' := fun y hy =>
    List.mem_reverse.1 (List.mem_of_mem_take (List.mem_of_mem_drop hy))
  have hpref_ns : ∀ y ∈ pref, y ≠ s := by
    intro y hy hys
    subst y
    obtain ⟨j, hj, hget_y⟩ := List.mem_iff_getElem.1 hy
    have hj_eq : S'.reverse[j + 1]'(by omega) = s := by
      simpa [pref, List.getElem_drop, List.getElem_take, Nat.add_comm] using hget_y
    have h0_eq : S'.reverse[0]'(by omega) = s := by
      have hhd := hS'_rev_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhd
      exact hhd
    have hinj := List.nodup_iff_injective_getElem.1 hS'_rev_nd
    have h01 : (⟨j + 1, by omega⟩ : Fin S'.reverse.length) = ⟨0, by omega⟩ :=
      hinj (by simp [hj_eq, h0_eq])
    simp at h01
  let mid := pref ++ q.tail
  have hmid_path : IsDirPath G.toDigraph a a₀ mid := by
    obtain ⟨hqh, hql, hqch⟩ := isDirPath_iff.1 hq
    cases q with
    | nil => simp at hqh
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at hqh
      subst hd
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hql
        subst hql
        simpa [mid] using isDirPath_iff.2 ⟨hpref_head, hpref_last, hpref_ch⟩
      | cons b tl' =>
        have hxb : G.toDigraph.Adj x b := List.isChain_iff_getElem.1 hqch 0 (by simp)
        refine isDirPath_iff.2 ⟨?_, ?_, ?_⟩
        · dsimp only [mid]
          rw [List.head?_append_of_ne_nil _ hpref_ne]
          exact hpref_head
        · dsimp only [mid]
          rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b tl')]
          simpa using hql
        · dsimp only [mid]
          rw [List.isChain_append]
          refine ⟨hpref_ch, hqch.tail, ?_⟩
          intro y₁ hy₁ y₂ hy₂
          rw [hpref_last, Option.mem_some_iff] at hy₁
          simp only [List.tail_cons, List.head?_cons, Option.mem_some_iff] at hy₂
          subst hy₁ hy₂
          exact hxb
  have hmid_nd : mid.Nodup := by
    refine List.nodup_append.2 ⟨hpref_nd, hqnd.tail, fun y hyp z hzq => ?_⟩
    intro hyz
    subst hyz
    exact hqav y hzq (hpref_sub_S' y hyp)
  have hmid_ns : ∀ y ∈ mid, y ≠ s := by
    intro y hy
    rcases List.mem_append.1 hy with hp' | hq'
    · exact hpref_ns y hp'
    · exact hp₀ns y (hqsub y (List.mem_of_mem_tail hq'))
  refine ⟨mid ++ [s], isDirPath_append_singleton hmid_path ha₀s, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hmid_nd, List.nodup_singleton s, fun y hym z hzs => ?_⟩
    simp only [List.mem_singleton] at hzs
    subst hzs
    exact hmid_ns y hym
  · intro y hy hy_s
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil s []), List.dropLast_singleton,
      List.append_nil] at hy
    simp only [List.mem_singleton] at hy_s
    exact hmid_ns y hy hy_s
  · have hmid_len : mid.length = idx + pathLen q := by
      simp only [mid, List.length_append, hpref_len, pathLen_eq_length_tail]
    have hidx_le : idx ≤ S.length := by
      have : S'.reverse.length = S.length + 1 := by simp [S']
      omega
    have hplen_app : pathLen (mid ++ [s]) = mid.length :=
      pathLen_append_singleton_eq_length mid s
    omega
  · have hplen_app : pathLen (mid ++ [s]) = idx + pathLen q := by
      rw [pathLen_append_singleton_eq_length]
      simp only [mid, List.length_append, hpref_len, pathLen_eq_length_tail]
    by_cases hidx2 : 2 ≤ idx
    · omega
    · have hidx1 : idx = 1 := by omega
      have hxa : x = a := by
        have h1 : S'.reverse[1]? = some x := by
          rw [← hidx1, List.getElem?_eq_getElem hidx, hget_x]
        rw [hS'_second, Option.some.injEq] at h1
        exact h1.symm
      have hne_aa₀ : x ≠ a₀ := fun h => haDone (hxa ▸ h ▸ ha₀Done)
      have hq_pos : 1 ≤ pathLen q := by
        obtain ⟨hqh, hql, _⟩ := isDirPath_iff.1 hq
        cases q with
        | nil => simp at hqh
        | cons hd tl =>
          cases tl with
          | nil =>
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hqh hql
            exact (hne_aa₀ (hqh.symm.trans hql)).elim
          | cons _ _ => simp [pathLen_cons_cons]
      omega

/-- Out-degree weighted potential `Φ(block) = ∑_{v ≠ s} block v * |adj_out[v]|`. -/
@[expose]
def outPot [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V) (block : V → ℕ) : ℕ :=
  ∑ v : V, if v = s then 0 else block v * (G.adjOut v).length

/-- Strictly increasing `block u` increases `outPot` by at least `|adj_out[u]|`. -/
theorem outPot_update_add [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V)
    {block : V → ℕ} {u : V} {val : ℕ} (hus : u ≠ s) (hlt : block u < val) :
    (G.adjOut u).length + outPot G s block ≤ outPot G s (Function.update block u val) := by
  unfold outPot
  have hdiff : ∀ v : V,
      (if v = u then (G.adjOut u).length else 0) +
        (if v = s then 0 else block v * (G.adjOut v).length) ≤
      (if v = s then 0 else Function.update block u val v * (G.adjOut v).length) := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte, hus, Function.update_self]
      have h1 : block v + 1 ≤ val := hlt
      calc (G.adjOut v).length + block v * (G.adjOut v).length
          = (block v + 1) * (G.adjOut v).length := by ring
        _ ≤ val * (G.adjOut v).length := Nat.mul_le_mul_right _ h1
    · simp only [hvu, ↓reduceIte, zero_add, Function.update_of_ne hvu]
      exact le_rfl
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hdiff v
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u] at hsum
  simpa using hsum

/-- Upper bound `outPot G s block ≤ k * m` whenever `block v ≤ k` for `v ≠ s`. -/
theorem outPot_le_k_mul_edges [Fintype V] [DecidableEq V] (G : AdjDigraph V) (s : V)
    {k : ℕ} {block : V → ℕ} (hb : ∀ v, v ≠ s → block v ≤ k) :
    outPot G s block ≤ k * G.edgeCount := by
  unfold outPot
  have hrewrite : ∀ v : V,
      (if v = s then 0 else block v * (G.adjOut v).length) =
      (if v = s then 0 else block v) * (G.adjOut v).length := fun v => by
    split_ifs <;> simp
  simp_rw [hrewrite]
  exact G.sum_mul_length_adjOut_le fun v => by
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      exact hb v hvs

/-- Phase-1 out-degree potential: once `v ∈ L`, `v` is pinned at its ceiling `k`. -/
@[expose]
def outPotClean [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (L : Finset V) (block : V → ℕ) : ℕ :=
  ∑ v : V, if v = s then 0 else (if v ∈ L then k else block v) * (G.adjOut v).length

/-- Phase-2 in-degree potential: while `v ∉ L`, `v` sits at its ceiling `k`. -/
@[expose]
def inPotClean [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (L : Finset V) (block : V → ℕ) : ℕ :=
  ∑ v : V, if v = s then 0 else (if v ∈ L then block v else k) * (G.adjIn v).length

/-- Upper bound `outPotClean G k s L block ≤ k * m`. -/
theorem outPotClean_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (L : Finset V) {block : V → ℕ} (hb : ∀ v, v ≠ s → block v ≤ k) :
    outPotClean G k s L block ≤ k * G.edgeCount := by
  unfold outPotClean
  have hrewrite : ∀ v : V,
      (if v = s then 0 else (if v ∈ L then k else block v) * (G.adjOut v).length) =
      (if v = s then 0 else if v ∈ L then k else block v) * (G.adjOut v).length := fun v => by
    split_ifs <;> simp
  simp_rw [hrewrite]
  exact G.sum_mul_length_adjOut_le fun v => by
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      by_cases hvL : v ∈ L
      · simp [hvL]
      · simp only [hvL, ↓reduceIte]
        exact hb v hvs

/-- Upper bound `inPotClean G k s L block ≤ k * m`. -/
theorem inPotClean_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (L : Finset V) {block : V → ℕ} (hb : ∀ v, v ≠ s → block v ≤ k) :
    inPotClean G k s L block ≤ k * G.edgeCount := by
  rw [← G.sum_length_adjIn_eq_edgeCount, Finset.mul_sum]
  unfold inPotClean
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hvs : v = s
  · simp [hvs]
  · simp only [hvs, ↓reduceIte]
    by_cases hvL : v ∈ L
    · simp only [hvL, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (hb v hvs)
    · simp [hvL]

/-- Monotone updates that leave `L` unchanged produce equal increases in `outPot` and
`outPotClean`. -/
theorem outPotClean_diff_of_eq_on_L [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (L : Finset V) {b₁ b₂ : V → ℕ} (hge : ∀ v, b₁ v ≤ b₂ v)
    (heqL : ∀ v ∈ L, b₂ v = b₁ v) :
    outPot G s b₂ - outPot G s b₁ = outPotClean G k s L b₂ - outPotClean G k s L b₁ ∧
    outPot G s b₁ ≤ outPot G s b₂ ∧
    outPotClean G k s L b₁ ≤ outPotClean G k s L b₂ := by
  have h1 : outPot G s b₁ ≤ outPot G s b₂ := by
    unfold outPot
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]; exact Nat.mul_le_mul_right _ (hge v)
  have h2 : outPotClean G k s L b₁ ≤ outPotClean G k s L b₂ := by
    unfold outPotClean
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      by_cases hvL : v ∈ L
      · simp [hvL]
      · simp only [hvL, ↓reduceIte]; exact Nat.mul_le_mul_right _ (hge v)
  have hsum : outPot G s b₂ + outPotClean G k s L b₁ = outPot G s b₁ + outPotClean G k s L b₂ := by
    unfold outPot outPotClean
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      by_cases hvL : v ∈ L
      · simp only [hvL, ↓reduceIte, heqL v hvL]
      · simp only [hvL, ↓reduceIte]; ring
  exact ⟨by omega, h1, h2⟩

/-- Updates that leave `L` unchanged leave `inPotClean` invariant. -/
theorem inPotClean_eq_of_eq_on_L [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (L : Finset V) {b₁ b₂ : V → ℕ} (heqL : ∀ v ∈ L, b₂ v = b₁ v) :
    inPotClean G k s L b₂ = inPotClean G k s L b₁ := by
  unfold inPotClean
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvs : v = s
  · simp [hvs]
  · simp only [hvs, ↓reduceIte]
    by_cases hvL : v ∈ L
    · simp [hvL, heqL v hvL]
    · simp [hvL]

/-- Adding newly lowered vertices to `L` never decreases `outPotClean` and drops `inPotClean` by
at least the drop in `inPot`. -/
theorem unblock_clean_potentials [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (L : Finset V) {b₁ b₂ : V → ℕ} (hle : ∀ v, b₂ v ≤ b₁ v)
    (hb₁ : ∀ v, v ≠ s → b₁ v ≤ k) :
    outPotClean G k s L b₁ ≤
      outPotClean G k s (L ∪ Finset.univ.filter fun v => b₂ v < b₁ v) b₂ ∧
    inPotClean G k s (L ∪ Finset.univ.filter fun v => b₂ v < b₁ v) b₂ +
      (inPot G s b₁ - inPot G s b₂) ≤ inPotClean G k s L b₁ ∧
    inPot G s b₂ ≤ inPot G s b₁ := by
  set L' := L ∪ Finset.univ.filter fun v => b₂ v < b₁ v
  have hin_le : inPot G s b₂ ≤ inPot G s b₁ := by
    unfold inPot
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]; exact Nat.mul_le_mul_right _ (hle v)
  have hout_le : outPotClean G k s L b₁ ≤ outPotClean G k s L' b₂ := by
    unfold outPotClean
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      by_cases hvL : v ∈ L
      · have hvL' : v ∈ L' := Finset.mem_union_left _ hvL
        simp [hvL, hvL']
      · by_cases hdrop : b₂ v < b₁ v
        · have hvL' : v ∈ L' :=
            Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdrop⟩)
          simp only [hvL, hvL', ↓reduceIte]
          exact Nat.mul_le_mul_right _ (hb₁ v hvs)
        · have heq : b₂ v = b₁ v := le_antisymm (hle v) (Nat.le_of_not_lt hdrop)
          have hvL' : v ∉ L' := by
            simp only [L', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
            exact ⟨hvL, hdrop⟩
          simp [hvL, hvL', heq]
  have hin_drop : inPotClean G k s L' b₂ + inPot G s b₁ ≤ inPotClean G k s L b₁ + inPot G s b₂ := by
    unfold inPotClean inPot
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvs : v = s
    · simp [hvs]
    · simp only [hvs, ↓reduceIte]
      by_cases hvL : v ∈ L
      · have hvL' : v ∈ L' := Finset.mem_union_left _ hvL
        simp only [hvL, hvL', ↓reduceIte]; omega
      · by_cases hdrop : b₂ v < b₁ v
        · have hvL' : v ∈ L' :=
            Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdrop⟩)
          simp only [hvL, hvL', ↓reduceIte]
          have h1 : b₁ v * (G.adjIn v).length ≤ k * (G.adjIn v).length :=
            Nat.mul_le_mul_right _ (hb₁ v hvs)
          omega
        · have heq : b₂ v = b₁ v := le_antisymm (hle v) (Nat.le_of_not_lt hdrop)
          have hvL' : v ∉ L' := by
            simp only [L', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
            exact ⟨hvL, hdrop⟩
          simp only [hvL, hvL', ↓reduceIte, heq]; omega
  exact ⟨hout_le, by omega, hin_le⟩

end Papers.arxiv_2209_05909
