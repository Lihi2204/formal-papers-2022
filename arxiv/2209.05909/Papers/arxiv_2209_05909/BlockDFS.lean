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

public import Papers.arxiv_2209_05909.Unblock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Node Necessary Validation, Block-Based DFS, and `O(km)` Complexity

This module formalizes Algorithm 9 (`NodeNecessary`) and Theorems 5 and 6 of Peng, Lin, Yu, Zhang,
and Qin, *"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs"*
(`arXiv:2209.05909`, Subsections 5.3 and 5.4, `main.tex:1397-1633`):

## Main definitions

* `Papers.arxiv_2209_05909.dfsInner`: inner block-pruned DFS kernel without mid-DFS unblocking.
* `Papers.arxiv_2209_05909.nodeNecessary`: repaired Algorithm 9 (`alg:node_blocks`,
  `main.tex:1397-1463`), deferring `unblock` to pop time of depth-1 vertices with a return arc to
  `s` (see `literalNodeNecessary_counterexample`).
* `Papers.arxiv_2209_05909.literalNodeNecessary`: model of literal Algorithm 9 executing
  `unblock` immediately upon traversing a 2-cycle return arc at Line 1431.

## Main results

* `Papers.arxiv_2209_05909.nodeNecessary_preserves_blockCorrect`: **Theorem 5 (`the:value`,
  `main.tex:1556-1599`)** for repaired `nodeNecessary` and `unblock`.
* `Papers.arxiv_2209_05909.nodeNecessary_sound`,
  `Papers.arxiv_2209_05909.nodeNecessary_complete`, and
  `Papers.arxiv_2209_05909.nodeNecessary_steps_le`: **Theorem 6 (`main.tex:1611-1629`)**,
  soundness, completeness, and exact `(3 * k + 1) * m` (`O(km)`) edge-inspection bound.
* `Papers.arxiv_2209_05909.literalNodeNecessary_counterexample`: 4-vertex (`k = 4`)
  counterexample proving that immediate `unblock` inside Algorithm 9 Line 1431 violates both
  Theorem 5 (`the:value`) and Theorem 6 (validity).
-/

public section

namespace Papers.arxiv_2209_05909

universe u

variable {V : Type u}

/-! ### Repaired Algorithm 9 (`nodeNecessary`, `main.tex:1397-1463`) -/

/-- Out-neighbor scan step of `dfsInner`. -/
private def dfsInnerGo [DecidableEq V] (step : V → BlockState V → Option (List V) × BlockState V)
    (k : ℕ) (s : V) (S' : List V) (d : ℕ) :
    List V → BlockState V → Option (List V) × BlockState V
  | [], cur => (none, cur)
  | v :: vs, cur =>
    let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
    if v = s then
      if 2 ≤ d then
        (some S'.reverse, cur₁)
      else
        dfsInnerGo step k s S' d vs cur₁
    else if v ∉ S' ∧ d + 1 + cur.block v ≤ k then
      match step v cur₁ with
      | (some c, st₂) => (some c, st₂)
      | (none, st₂) => dfsInnerGo step k s S' d vs st₂
    else
      dfsInnerGo step k s S' d vs cur₁

/-- Inner block-pruned DFS starting from vertex `u` pushed onto stack `S` (with `d = S.length`,
remaining depth `rem + 1 = k - d`), without calling `unblock` inside recursion. -/
def dfsInner [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    ℕ → V → List V → BlockState V → Option (List V) × BlockState V
  | 0, _, _, st => (none, st)
  | rem + 1, u, S, st =>
    let S' := u :: S
    let d := S.length
    let st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d (G.adjOut u) st₁

/-- Outer loop of repaired Algorithm 9 over out-neighbors `a ∈ G.adjOut s`: runs `dfsInner` at
depth `1` and defers `unblock G s a 1` to pop time of `a` whenever `dfsInner` returns `none` and
`(a, s) ∈ E`. -/
private def nodeNecessaryLoop [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    List V → BlockState V → Option (List V) × BlockState V
  | [], st => (none, st)
  | a :: rest, st =>
    let st₁ : BlockState V := ⟨st.block, st.steps + 1⟩
    if a ≠ s ∧ 1 + st.block a ≤ k then
      match dfsInner G k s (k - 1) a [s] st₁ with
      | (some c, st₂) => (some c, st₂)
      | (none, st₂) =>
        let st₃ := if s ∈ G.adjOut a then unblock G s a 1 st₂ else st₂
        nodeNecessaryLoop G k s rest st₃
    else
      nodeNecessaryLoop G k s rest st₁

/-- **Repaired Algorithm 9 (`NodeNecessary`, `main.tex:1397-1463`)**: determines whether `s` lies in
a hop-constrained cycle of length `3 ≤ |c| ≤ k`, initializing `block s = 0` and `block v = 1` for
`v ≠ s`, deferring `unblock` on 2-cycles `(a, s)` until depth-1 vertex `a` is popped, and
recording exact edge inspections in `BlockState.steps`. -/
def nodeNecessary [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    Option (List V) × BlockState V :=
  let init : BlockState V := ⟨fun v => if v = s then 0 else 1, 0⟩
  if k < 3 then
    (none, init)
  else
    nodeNecessaryLoop G k s (G.adjOut s) init

/-! ### Monotonicity and out-degree potential of `dfsInner` -/

private theorem dfsPush_state_spec [DecidableEq V] {k : ℕ} {s u : V} {S : List V}
    {st : BlockState V} (hS1 : 1 ≤ S.length) (hSk : S.length < k) (hus : u ≠ s) (huS : u ∉ S)
    (hguard : S.length + st.block u ≤ k) (hs0 : st.block s = 0)
    (hb : ∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) :
    let st₁ : BlockState V := ⟨Function.update st.block u (k - S.length + 1), st.steps⟩
    st.block u < k - S.length + 1 ∧
    (∀ v, st.block v ≤ st₁.block v) ∧
    (∀ v ∈ S, st₁.block v = st.block v) ∧
    st₁.block s = 0 ∧
    (∀ v, v ≠ s → 1 ≤ st₁.block v ∧ st₁.block v ≤ k) := by
  refine ⟨by omega, fun v => ?_, fun v hv => ?_, by simp [hus.symm, hs0], fun v hvs => ?_⟩
  · by_cases hvu : v = u
    · subst hvu; simp; omega
    · simp [hvu]
  · have hvu : v ≠ u := fun h => huS (h ▸ hv)
    simp [hvu]
  · by_cases hvu : v = u
    · subst hvu; simp; omega
    · simp [hvu, hb v hvs]

/-- Monotonicity, stack invariance, and `[1, k]` bounds for `dfsInner` (no `Fintype` needed). -/
private theorem dfsInner_mono [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    ∀ rem u S st,
      1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      let res := dfsInner G k s rem u S st
      (∀ v, st.block v ≤ res.2.block v) ∧
      (∀ v ∈ S, res.2.block v = st.block v) ∧
      res.2.block s = 0 ∧
      (∀ v, v ≠ s → 1 ≤ res.2.block v ∧ res.2.block v ≤ k) ∧
      (rem = k - S.length → k - S.length + 1 ≤ res.2.block u) := by
  intro rem
  induction rem with
  | zero =>
    intro u S st hS1 hSk _ _ _ hs0 hb
    exact ⟨fun _ => le_rfl, fun _ _ => rfl, hs0, hb, fun h => by omega⟩
  | succ rem ih =>
    intro u S st hS1 hSk hus huS hguard hs0 hb
    dsimp only [dfsInner]
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    obtain ⟨_, hst1_ge, hst1_S, hst1_s, hst1_b⟩ :=
      dfsPush_state_spec hS1 hSk hus huS hguard hs0 hb
    have hst1_u : st₁.block u = k - d + 1 := by simp [st₁]
    have hgo : ∀ (ws : List V) (cur : BlockState V),
        cur.block s = 0 → (∀ v, v ≠ s → 1 ≤ cur.block v ∧ cur.block v ≤ k) →
        let r := dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur
        (∀ v, cur.block v ≤ r.2.block v) ∧
        (∀ v ∈ S', r.2.block v = cur.block v) ∧
        r.2.block s = 0 ∧
        (∀ v, v ≠ s → 1 ≤ r.2.block v ∧ r.2.block v ≤ k) := by
      intro ws
      induction ws with
      | nil =>
        intro cur hcs hcb
        exact ⟨fun _ => le_rfl, fun _ _ => rfl, hcs, hcb⟩
      | cons v vs ihv =>
        intro cur hcs hcb
        simp only [dfsInnerGo]
        by_cases hvs : v = s
        · rw [ite_eq_left hvs]
          by_cases hd2 : 2 ≤ d
          · rw [ite_eq_left hd2]
            exact ⟨fun _ => le_rfl, fun _ _ => rfl, hcs, hcb⟩
          · rw [ite_eq_right hd2]
            exact ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb
        · rw [ite_eq_right hvs]
          by_cases hgd : v ∉ S' ∧ d + 1 + cur.block v ≤ k
          · rw [ite_eq_left hgd]
            have hS'1 : 1 ≤ S'.length := by simp [S']
            have hS'k : S'.length < k := by
              have hv1 := (hcb v hvs).1; simp only [S', List.length_cons]; omega
            obtain ⟨hm1, hS'1_eq, hs1, hb1, _⟩ :=
              ih v S' ⟨cur.block, cur.steps + 1⟩ hS'1 hS'k hvs hgd.1
                (by simpa [S', d] using hgd.2) hcs hcb
            cases hrec : dfsInner G k s rem v S' ⟨cur.block, cur.steps + 1⟩ with
            | mk opt st₂ =>
              rw [hrec] at hm1 hS'1_eq hs1 hb1
              dsimp only at hm1 hS'1_eq hs1 hb1
              cases opt with
              | some _ => exact ⟨hm1, hS'1_eq, hs1, hb1⟩
              | none =>
                obtain ⟨hm2, hS'2_eq, hs2, hb2⟩ := ihv st₂ hs1 hb1
                exact ⟨fun w => (hm1 w).trans (hm2 w),
                  fun w hw => (hS'2_eq w hw).trans (hS'1_eq w hw), hs2, hb2⟩
          · rw [ite_eq_right hgd]
            exact ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb
    obtain ⟨hm, hS'_eq, hs', hb'⟩ := hgo (G.adjOut u) st₁ hst1_s hst1_b
    refine ⟨fun v => (hst1_ge v).trans (hm v),
      fun v hv => (hS'_eq v (List.mem_cons_of_mem u hv)).trans (hst1_S v hv),
      hs', hb', fun _ => ?_⟩
    have hu_eq : (dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d
        (G.adjOut u) st₁).2.block u = st₁.block u := hS'_eq u (List.mem_cons_self ..)
    rw [hu_eq, hst1_u]

/-- Helper extracting monotonicity and stack preservation for `dfsInnerGo`. -/
private theorem dfsInnerGo_mono_and_stack [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (rem : ℕ) (S' : List V) (d : ℕ) (hd : S'.length = d + 1) :
    ∀ (ws : List V) (cur : BlockState V),
      cur.block s = 0 → (∀ v, v ≠ s → 1 ≤ cur.block v ∧ cur.block v ≤ k) →
      let r := dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur
      (∀ z, cur.block z ≤ r.2.block z) ∧ (∀ z ∈ S', r.2.block z = cur.block z) := by
  intro ws
  induction ws with
  | nil => intro cur _ _; exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
  | cons w ws ihw =>
    intro cur hcs hcb
    simp only [dfsInnerGo]
    by_cases hws : w = s
    · rw [ite_eq_left hws]
      by_cases hd2 : 2 ≤ d
      · rw [ite_eq_left hd2]; exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
      · rw [ite_eq_right hd2]; exact ihw ⟨cur.block, cur.steps + 1⟩ hcs hcb
    · rw [ite_eq_right hws]
      by_cases hgdw : w ∉ S' ∧ d + 1 + cur.block w ≤ k
      · rw [ite_eq_left hgdw]
        have hS'1 : 1 ≤ S'.length := by omega
        have hS'kw : S'.length < k := by have := (hcb w hws).1; omega
        obtain ⟨hmw, hS'eq, hsw, hbw, _⟩ :=
          dfsInner_mono G k s rem w S' ⟨cur.block, cur.steps + 1⟩
            hS'1 hS'kw hws hgdw.1 (by dsimp only; omega) hcs hcb
        cases hrw : dfsInner G k s rem w S' ⟨cur.block, cur.steps + 1⟩ with
        | mk o st₃ =>
          rw [hrw] at hmw hS'eq hsw hbw
          dsimp only at hmw hS'eq hsw hbw
          cases o with
          | some _ => exact ⟨hmw, hS'eq⟩
          | none =>
            obtain ⟨hm2, hS'2⟩ := ihw st₃ hsw hbw
            exact ⟨fun z => (hmw z).trans (hm2 z), fun z hz => (hS'2 z hz).trans (hS'eq z hz)⟩
      · rw [ite_eq_right hgdw]; exact ihw ⟨cur.block, cur.steps + 1⟩ hcs hcb

/-- Out-degree potential amortization for `dfsInner`. -/
private theorem dfsInner_outPot_le [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) :
    ∀ rem u S st,
      1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      let res := dfsInner G k s rem u S st
      st.steps ≤ res.2.steps ∧
      res.2.steps - st.steps + outPot G s st.block ≤ outPot G s res.2.block := by
  intro rem
  induction rem with
  | zero => intro u S st _ _ _ _ _ _ _; exact ⟨le_rfl, by simp [dfsInner]⟩
  | succ rem ih =>
    intro u S st hS1 hSk hus huS hguard hs0 hb
    dsimp only [dfsInner]
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    obtain ⟨hlt_u, _, _, hst1_s, hst1_b⟩ := dfsPush_state_spec hS1 hSk hus huS hguard hs0 hb
    have hpot1 := outPot_update_add G s hus hlt_u
    have hgo : ∀ (ws : List V) (cur : BlockState V),
        cur.block s = 0 → (∀ v, v ≠ s → 1 ≤ cur.block v ∧ cur.block v ≤ k) →
        let r := dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur
        cur.steps ≤ r.2.steps ∧
        r.2.steps - cur.steps + outPot G s cur.block ≤ ws.length + outPot G s r.2.block := by
      intro ws
      induction ws with
      | nil => intro cur _ _; exact ⟨le_rfl, by simp [dfsInnerGo]⟩
      | cons v vs ihv =>
        intro cur hcs hcb
        simp only [dfsInnerGo, List.length_cons]
        by_cases hvs : v = s
        · rw [ite_eq_left hvs]
          by_cases hd2 : 2 ≤ d
          · rw [ite_eq_left hd2]
            exact ⟨Nat.le_succ _, by dsimp only; omega⟩
          · rw [ite_eq_right hd2]
            obtain ⟨hst', hpot'⟩ := ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb
            exact ⟨le_trans (Nat.le_succ _) hst', by dsimp only at hpot'; omega⟩
        · rw [ite_eq_right hvs]
          by_cases hgd : v ∉ S' ∧ d + 1 + cur.block v ≤ k
          · rw [ite_eq_left hgd]
            have hS'1 : 1 ≤ S'.length := by simp [S']
            have hS'k : S'.length < k := by
              have := (hcb v hvs).1; simp only [S', List.length_cons]; omega
            obtain ⟨_, _, hs1, hb1, _⟩ :=
              dfsInner_mono G k s rem v S' ⟨cur.block, cur.steps + 1⟩ hS'1 hS'k hvs hgd.1
                (by simpa [S', d] using hgd.2) hcs hcb
            obtain ⟨hst1, hpot1'⟩ :=
              ih v S' ⟨cur.block, cur.steps + 1⟩ hS'1 hS'k hvs hgd.1
                (by simpa [S', d] using hgd.2) hcs hcb
            cases hrec : dfsInner G k s rem v S' ⟨cur.block, cur.steps + 1⟩ with
            | mk opt st₂ =>
              rw [hrec] at hs1 hb1 hst1 hpot1'
              dsimp only at hs1 hb1 hst1 hpot1'
              cases opt with
              | some _ =>
                dsimp only
                exact ⟨le_trans (Nat.le_succ _) hst1, by omega⟩
              | none =>
                dsimp only
                obtain ⟨hst2, hpot2⟩ := ihv st₂ hs1 hb1
                exact ⟨le_trans (Nat.le_succ _) (hst1.trans hst2), by omega⟩
          · rw [ite_eq_right hgd]
            obtain ⟨hst', hpot'⟩ := ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb
            exact ⟨le_trans (Nat.le_succ _) hst', by dsimp only at hpot'; omega⟩
    obtain ⟨hst', hpot'⟩ := hgo (G.adjOut u) st₁ hst1_s hst1_b
    refine ⟨hst', ?_⟩
    dsimp only [st₁, d] at hpot' hst' ⊢
    omega

/-! ### Soundness, Theorem 5 (`BlockInvariant`), and Completeness of `dfsInner` -/

private theorem dfsInner_sound [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    ∀ rem u S st c,
      ValidStack G s S → 1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      (∀ h, S.head? = some h → G.toDigraph.Adj h u) →
      (dfsInner G k s rem u S st).1 = some c →
      IsConstrainedCycle G.toDigraph k c ∧ s ∈ c := by
  intro rem
  induction rem with
  | zero => intro u S st c _ _ _ _ _ _ _ _ _ h; simp [dfsInner] at h
  | succ rem ih =>
    intro u S st c hS hS1 hSk hus huS hguard hs0 hb hadj hsome
    dsimp only [dfsInner] at hsome
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    have hst1_s : st₁.block s = 0 := by simp [st₁, hus.symm, hs0]
    have hst1_b : ∀ v, v ≠ s → 1 ≤ st₁.block v ∧ st₁.block v ≤ k := fun v hvs => by
      dsimp only [st₁]
      by_cases hvu : v = u
      · subst hvu; simp; omega
      · simp [hvu, hb v hvs]
    have hS'_valid : ValidStack G s S' := validStack_push hS huS hadj
    have hgo : ∀ (ws : List V) (cur : BlockState V),
        (∀ v ∈ ws, G.toDigraph.Adj u v) →
        cur.block s = 0 → (∀ v, v ≠ s → 1 ≤ cur.block v ∧ cur.block v ≤ k) →
        (dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur).1 = some c →
        IsConstrainedCycle G.toDigraph k c ∧ s ∈ c := by
      intro ws
      induction ws with
      | nil => intro cur _ _ _ h; simp [dfsInnerGo] at h
      | cons v vs ihv =>
        intro cur hws hcs hcb h
        simp only [dfsInnerGo] at h
        have huv : G.toDigraph.Adj u v := hws v (List.mem_cons_self ..)
        have hvs : ∀ w ∈ vs, G.toDigraph.Adj u w := fun w hw => hws w (List.mem_cons_of_mem v hw)
        by_cases hvs_eq : v = s
        · rw [ite_eq_left hvs_eq] at h
          by_cases hd2 : 2 ≤ d
          · rw [ite_eq_left hd2] at h
            simp only [Option.some.injEq] at h
            subst c v
            obtain ⟨hS'ne, hS'nd, hS'last, hS'ch⟩ := validStack_iff.1 hS'_valid
            have hhead_rev : S'.reverse.head? = some s := by
              rw [List.head?_reverse]; exact hS'last
            have hlast_rev : S'.reverse.getLast? = some u := by
              rw [List.getLast?_reverse]; rfl
            have hcyc : IsSimpleCycle G.toDigraph S'.reverse := by
              cases hrev : S'.reverse with
              | nil => simp [hrev] at hhead_rev
              | cons hd tl =>
                have hhd : hd = s := by simpa [hrev] using hhead_rev
                subst hd
                refine isSimpleCycle_iff.2 ⟨List.cons_ne_nil _ _, ?_, ?_⟩
                · rw [← hrev]; exact List.nodup_reverse.2 hS'nd
                · rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
                  refine ⟨hrev ▸ hS'ch, List.isChain_singleton s, ?_⟩
                  intro x hx y hy
                  rw [← hrev, hlast_rev, Option.mem_some_iff] at hx
                  simp only [List.head?_singleton, Option.mem_some_iff] at hy
                  subst hx hy
                  exact huv
            have hlen : S'.reverse.length = d + 1 := by simp [S', d]
            refine ⟨isConstrainedCycle_iff.2 ⟨hcyc, by omega, by omega⟩, ?_⟩
            rw [List.mem_reverse]
            exact List.mem_of_getLast? hS'last
          · rw [ite_eq_right hd2] at h
            exact ihv ⟨cur.block, cur.steps + 1⟩ hvs hcs hcb h
        · rw [ite_eq_right hvs_eq] at h
          by_cases hgd : v ∉ S' ∧ d + 1 + cur.block v ≤ k
          · rw [ite_eq_left hgd] at h
            have hS'1 : 1 ≤ S'.length := by simp [S']
            have hS'k : S'.length < k := by
              have := (hcb v hvs_eq).1; simp only [S', List.length_cons]; omega
            obtain ⟨_, _, hs2, hb2, _⟩ :=
              dfsInner_mono G k s rem v S' ⟨cur.block, cur.steps + 1⟩
                hS'1 hS'k hvs_eq hgd.1 (by simpa [S', d] using hgd.2) hcs hcb
            cases hrec : dfsInner G k s rem v S' ⟨cur.block, cur.steps + 1⟩ with
            | mk opt st₂ =>
              rw [hrec] at h hs2 hb2
              dsimp only at hs2 hb2
              cases opt with
              | some c' =>
                simp only [Option.some.injEq] at h
                subst c'
                exact ih v S' ⟨cur.block, cur.steps + 1⟩ c hS'_valid hS'1 hS'k hvs_eq hgd.1
                  (by simpa [S', d] using hgd.2) hcs hcb
                  (fun x hx => by
                    simp only [S', List.head?_cons, Option.some.injEq] at hx; subst hx; exact huv)
                  (by rw [hrec])
              | none => exact ihv st₂ hvs hs2 hb2 h
          · rw [ite_eq_right hgd] at h
            exact ihv ⟨cur.block, cur.steps + 1⟩ hvs hcs hcb h
    exact hgo (G.adjOut u) st₁ (fun v hv => (G.mem_adjOut_iff u v).1 hv) hst1_s hst1_b hsome

/-- **Theorem 5 core (`the:value`, `main.tex:1556-1599`)**: whenever `dfsInner` returns `none`,
Edge-Lipschitz holds on `S` (after popping `u`), and Return-Base holds on `S` when `2 ≤ S.length`
(or `¬ G.Adj u s`). -/
private theorem dfsInner_preserves_blockInvariant [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) :
    ∀ rem u S st,
      rem = k - S.length → 1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      (∀ x ∈ S, x ≠ s → k - S.length + 1 ≤ st.block x) →
      BlockInvariant G.toDigraph s S st.block →
      (dfsInner G k s rem u S st).1 = none →
      let b' := (dfsInner G k s rem u S st).2.block
      (∀ y z, G.toDigraph.Adj y z → y ∉ S → z ≠ s → b' y ≤ b' z + 1) ∧
      (∀ w, w ∉ S → G.toDigraph.Adj w s → (2 ≤ S.length ∨ w ≠ u) → b' w ≤ 1) := by
  intro rem
  induction rem with
  | zero => intro u S st hrem _ hSk; omega
  | succ rem ih =>
    intro u S st hrem hS1 hSk hus huS hguard hs0 hb hstack hinv hnone
    dsimp only [dfsInner] at hnone ⊢
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    obtain ⟨_, hst1_ge, _, hst1_s, hst1_b⟩ := dfsPush_state_spec hS1 hSk hus huS hguard hs0 hb
    have hst1_stack : ∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ st₁.block x := by
      intro x hx hxs
      have hlen : S'.length = d + 1 := rfl
      rcases List.mem_cons.1 hx with rfl | hxS
      · simp only [st₁, Function.update_self]; omega
      · have hxu : x ≠ u := fun h => huS (h ▸ hxS)
        have hxold := hstack x hxS hxs
        simp only [st₁, Function.update_of_ne hxu]
        omega
    have hst1_inv : BlockInvariant G.toDigraph s S' st₁.block := by
      refine blockInvariant_iff.2 ⟨fun y z hyz hyS' hzs => ?_, fun w hwS' hws => ?_⟩
      · have hyu : y ≠ u := fun h => hyS' (h ▸ List.mem_cons_self ..)
        have hyS : y ∉ S := fun h => hyS' (List.mem_cons_of_mem u h)
        have h1 := (blockInvariant_iff.1 hinv).1 y z hyz hyS hzs
        have h2 : st.block z ≤ st₁.block z := hst1_ge z
        have hy_eq : st₁.block y = st.block y := by simp [st₁, hyu]
        rw [hy_eq]
        omega
      · have hwu : w ≠ u := fun h => hwS' (h ▸ List.mem_cons_self ..)
        have hwS : w ∉ S := fun h => hwS' (List.mem_cons_of_mem u h)
        simp only [st₁, Function.update_of_ne hwu]
        exact (blockInvariant_iff.1 hinv).2 w hwS hws
    have hgo : ∀ (ws : List V) (cur : BlockState V),
        cur.block s = 0 → (∀ v, v ≠ s → 1 ≤ cur.block v ∧ cur.block v ≤ k) →
        (∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ cur.block x) →
        BlockInvariant G.toDigraph s S' cur.block →
        (dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur).1 = none →
        let b' := (dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d ws cur).2.block
        BlockInvariant G.toDigraph s S' b' ∧
        (∀ z ∈ ws, z ≠ s → k - d ≤ b' z) ∧
        (2 ≤ d → s ∉ ws) := by
      intro ws
      induction ws with
      | nil =>
        intro cur _ _ _ hcur _
        exact ⟨hcur, fun z hz => by simp at hz, fun _ h => by simp at h⟩
      | cons v vs ihv =>
        intro cur hcs hcb hcst hcinv hgn
        simp only [dfsInnerGo] at hgn ⊢
        by_cases hvs : v = s
        · rw [ite_eq_left hvs] at hgn ⊢
          by_cases hd2 : 2 ≤ d
          · rw [ite_eq_left hd2] at hgn; simp at hgn
          · rw [ite_eq_right hd2] at hgn ⊢
            obtain ⟨hinv', hkd, _⟩ := ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb hcst hcinv hgn
            refine ⟨hinv', fun z hz hzs => ?_, fun h => (hd2 h).elim⟩
            rcases List.mem_cons.1 hz with rfl | hzvs
            · exact (hzs hvs).elim
            · exact hkd z hzvs hzs
        · rw [ite_eq_right hvs] at hgn ⊢
          by_cases hgd : v ∉ S' ∧ d + 1 + cur.block v ≤ k
          · rw [ite_eq_left hgd] at hgn ⊢
            have hS'1 : 1 ≤ S'.length := by simp [S']
            have hS'k : S'.length < k := by
              have hv1 := (hcb v hvs).1; simp only [S', List.length_cons]; omega
            have hrem' : rem = k - S'.length := by simp only [S', List.length_cons]; omega
            have hgd' : S'.length + (⟨cur.block, cur.steps + 1⟩ : BlockState V).block v ≤ k := by
              simpa [S', d] using hgd.2
            cases hrec : dfsInner G k s rem v S' ⟨cur.block, cur.steps + 1⟩ with
            | mk opt st₂ =>
              rw [hrec] at hgn
              cases opt with
              | some _ => simp at hgn
              | none =>
                dsimp only at hgn ⊢
                obtain ⟨hm1, _, hs2, hb2, hv_ge⟩ :=
                  dfsInner_mono G k s rem v S' ⟨cur.block, cur.steps + 1⟩
                    hS'1 hS'k hvs hgd.1 hgd' hcs hcb
                rw [hrec] at hm1 hs2 hb2 hv_ge
                dsimp only at hm1 hs2 hb2 hv_ge
                obtain ⟨hinv2_lip, hinv2_ret⟩ :=
                  ih v S' ⟨cur.block, cur.steps + 1⟩ hrem' hS'1 hS'k hvs hgd.1 hgd'
                    hcs hcb hcst hcinv (by rw [hrec])
                rw [hrec] at hinv2_lip hinv2_ret
                dsimp only at hinv2_lip hinv2_ret
                have hinv2 : BlockInvariant G.toDigraph s S' st₂.block :=
                  blockInvariant_iff.2 ⟨hinv2_lip, fun w hwS' hws =>
                    hinv2_ret w hwS' hws (Or.inl (by simp [S']; omega))⟩
                have hst2 : ∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ st₂.block x :=
                  fun x hx hxs => (hcst x hx hxs).trans (hm1 x)
                obtain ⟨hinv3, hkd3, hs3⟩ := ihv st₂ hs2 hb2 hst2 hinv2 hgn
                have hm3 := (dfsInnerGo_mono_and_stack G k s rem S' d rfl vs st₂ hs2 hb2).1
                refine ⟨hinv3, fun z hz hzs => ?_, fun hd2 hmem => ?_⟩
                · rcases List.mem_cons.1 hz with rfl | hzvs
                  · have h1 := hv_ge hrem'
                    have h2 := hm3 z
                    simp only [S', List.length_cons] at h1
                    omega
                  · exact hkd3 z hzvs hzs
                · rcases List.mem_cons.1 hmem with hsv | hsvs
                  · exact hvs hsv.symm
                  · exact hs3 hd2 hsvs
          · rw [ite_eq_right hgd] at hgn ⊢
            obtain ⟨hinv', hkd, hs'⟩ := ihv ⟨cur.block, cur.steps + 1⟩ hcs hcb hcst hcinv hgn
            have hm' := (dfsInnerGo_mono_and_stack G k s rem S' d rfl vs
              ⟨cur.block, cur.steps + 1⟩ hcs hcb).1
            refine ⟨hinv', fun z hz hzs => ?_, fun hd2 hmem => ?_⟩
            · rcases List.mem_cons.1 hz with rfl | hzvs
              · have hz_ge : k - d ≤ cur.block z := by
                  by_cases hzS' : z ∈ S'
                  · have := hcst z hzS' hzs
                    simp only [S', List.length_cons] at this
                    omega
                  · by_cases hle : d + 1 + cur.block z ≤ k
                    · exact (hgd ⟨hzS', hle⟩).elim
                    · omega
                exact hz_ge.trans (hm' z)
              · exact hkd z hzvs hzs
            · rcases List.mem_cons.1 hmem with hsv | hsvs
              · exact hvs hsv.symm
              · exact hs' hd2 hsvs
    obtain ⟨hinv_fin, hkd_fin, hs_fin⟩ :=
      hgo (G.adjOut u) st₁ hst1_s hst1_b hst1_stack hst1_inv hnone
    have hu_val : (dfsInnerGo (fun v cur₁ => dfsInner G k s rem v S' cur₁) k s S' d
        (G.adjOut u) st₁).2.block u = k - d + 1 := by
      have hstay := (dfsInnerGo_mono_and_stack G k s rem S' d rfl (G.adjOut u) st₁ hst1_s hst1_b).2
        u (List.mem_cons_self ..)
      rw [hstay]
      simp [st₁]
    refine ⟨fun y z hyz hyS hzs => ?_, fun w hwS hws hcond => ?_⟩
    · by_cases hyu : y = u
      · subst hyu
        have hkz := hkd_fin z ((G.mem_adjOut_iff y z).2 hyz) hzs
        rw [hu_val]
        omega
      · exact (blockInvariant_iff.1 hinv_fin).1 y z hyz
          (fun h => by rcases List.mem_cons.1 h with rfl | h' <;> tauto) hzs
    · by_cases hwu : w = u
      · subst hwu
        rcases hcond with hd2 | hne
        · exact (hs_fin hd2 ((G.mem_adjOut_iff w s).2 hws)).elim
        · exact (hne rfl).elim
      · exact (blockInvariant_iff.1 hinv_fin).2 w
          (fun h => by rcases List.mem_cons.1 h with rfl | h' <;> tauto) hws

/-- Completeness of `dfsInner`: if there is a simple avoiding path from `u` to `s` within budget
giving cycle length `≥ 3`, then `dfsInner` returns `some c`. -/
private theorem dfsInner_complete [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    ∀ rem u S st p,
      rem = k - S.length → 1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      (∀ x ∈ S, x ≠ s → k - S.length + 1 ≤ st.block x) →
      BlockInvariant G.toDigraph s S st.block →
      IsDirPath G.toDigraph u s p → p.Nodup →
      (∀ x ∈ p.dropLast, x ∉ S) →
      S.length + pathLen p ≤ k →
      (2 ≤ S.length ∨ 2 ≤ pathLen p) →
      (dfsInner G k s rem u S st).1.isSome = true := by
  intro rem
  induction rem with
  | zero => intro u S st p hrem _ hSk; omega
  | succ rem ih =>
    intro u S st p hrem hS1 hSk hus huS hguard hs0 hb hstack hinv hp hpnd hpav hplen hge3
    dsimp only [dfsInner]
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    obtain ⟨_, hst1_ge, _, hst1_s, hst1_b⟩ := dfsPush_state_spec hS1 hSk hus huS hguard hs0 hb
    have hst1_stack : ∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ st₁.block x := by
      intro x hx hxs
      have hlen : S'.length = d + 1 := rfl
      rcases List.mem_cons.1 hx with rfl | hxS
      · simp only [st₁, Function.update_self]; omega
      · have hxu : x ≠ u := fun h => huS (h ▸ hxS)
        have hxold := hstack x hxS hxs
        simp only [st₁, Function.update_of_ne hxu]
        omega
    have hst1_inv : BlockInvariant G.toDigraph s S' st₁.block := by
      refine blockInvariant_iff.2 ⟨fun y z hyz hyS' hzs => ?_, fun w hwS' hws => ?_⟩
      · have hyu : y ≠ u := fun h => hyS' (h ▸ List.mem_cons_self ..)
        have hyS : y ∉ S := fun h => hyS' (List.mem_cons_of_mem u h)
        have h1 := (blockInvariant_iff.1 hinv).1 y z hyz hyS hzs
        have h2 : st.block z ≤ st₁.block z := hst1_ge z
        have hy_eq : st₁.block y = st.block y := by simp [st₁, hyu]
        rw [hy_eq]
        omega
      · have hwu : w ≠ u := fun h => hwS' (h ▸ List.mem_cons_self ..)
        have hwS : w ∉ S := fun h => hwS' (List.mem_cons_of_mem u h)
        simp only [st₁, Function.update_of_ne hwu]
        exact (blockInvariant_iff.1 hinv).2 w hwS hws
    obtain ⟨hh, hl, hch⟩ := isDirPath_iff.1 hp
    cases p with
    | nil => simp at hh
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        exact (hus hl).elim
      | cons v rest' =>
        have huv : G.toDigraph.Adj u v := List.isChain_iff_getElem.1 hch 0 (by simp)
        have hv_mem : v ∈ G.adjOut u := (G.mem_adjOut_iff u v).2 huv
        have hgo : ∀ (ws : List V) (cur : BlockState V),
            v ∈ ws → cur.block s = 0 → (∀ x, x ≠ s → 1 ≤ cur.block x ∧ cur.block x ≤ k) →
            (∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ cur.block x) →
            BlockInvariant G.toDigraph s S' cur.block →
            (dfsInnerGo (fun x cur₁ => dfsInner G k s rem x S' cur₁) k s S' d ws cur).1.isSome =
              true := by
          intro ws
          induction ws with
          | nil => intro cur hv; simp at hv
          | cons w ws ihw =>
            intro cur hv hcs hcb hcst hcinv
            simp only [dfsInnerGo]
            by_cases hvw : v = w
            · subst w
              by_cases hvs : v = s
              · rw [ite_eq_left hvs]
                have hd2 : 2 ≤ d := by
                  rcases hge3 with hd2 | hlen2
                  · exact hd2
                  · subst v
                    cases rest' with
                    | nil => simp at hlen2
                    | cons z zs =>
                      have hl' : (s :: z :: zs).getLast? = some s := by simpa using hl
                      have hvlast : s ∈ z :: zs := List.mem_of_getLast? (by simpa using hl')
                      exact ((List.nodup_cons.1 (List.nodup_cons.1 hpnd).2).1 hvlast).elim
                rw [ite_eq_left hd2]
                rfl
              · rw [ite_eq_right hvs]
                have hvp : IsDirPath G.toDigraph v s (v :: rest') :=
                  isDirPath_iff.2 ⟨rfl, by simpa using hl, hch.tail⟩
                have hvnd : (v :: rest').Nodup := (List.nodup_cons.1 hpnd).2
                have hv_not_S' : v ∉ S' := by
                  intro hmem
                  rcases List.mem_cons.1 hmem with rfl | hvS
                  · exact (List.nodup_cons.1 hpnd).1 (List.mem_cons_self ..)
                  · cases rest' with
                    | nil =>
                      simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                        Option.some.injEq] at hl
                      exact hvs hl
                    | cons z zs =>
                      exact hpav v (by simp) hvS
                have hv_av : ∀ x ∈ (v :: rest').dropLast, x ∉ S' := by
                  intro x hx hmem
                  rcases List.mem_cons.1 hmem with rfl | hxS
                  · exact (List.nodup_cons.1 hpnd).1 (List.mem_of_mem_dropLast hx)
                  · exact hpav x (by
                      have hne : v :: rest' ≠ [] := List.cons_ne_nil _ _
                      rw [List.dropLast_cons_of_ne_nil hne]
                      exact List.mem_cons_of_mem u hx) hxS
                have hcor_v : BlockCorrect G.toDigraph s S' cur.block v :=
                  hcinv.blockCorrect hcs v
                have hv_ble : cur.block v ≤ pathLen (v :: rest') :=
                  blockCorrect_iff.1 hcor_v (v :: rest') hvp hv_av
                have hplen' : S'.length + pathLen (v :: rest') ≤ k := by
                  rw [pathLen_cons_of_ne_nil (List.cons_ne_nil v rest')] at hplen
                  simp only [S', List.length_cons]
                  omega
                have hgd : v ∉ S' ∧ d + 1 + cur.block v ≤ k :=
                  ⟨hv_not_S', by simp only [S', List.length_cons] at hplen'; omega⟩
                rw [ite_eq_left hgd]
                have hS'1 : 1 ≤ S'.length := by simp [S']
                have hS'k : S'.length < k := by
                  have := (hcb v hvs).1; simp only [S', List.length_cons]; omega
                have hrem' : rem = k - S'.length := by simp only [S', List.length_cons]; omega
                have hrec := ih v S' ⟨cur.block, cur.steps + 1⟩ (v :: rest') hrem' hS'1 hS'k hvs
                  hv_not_S' (by simpa [S', d] using hgd.2) hcs hcb hcst hcinv hvp hvnd hv_av
                  hplen' (Or.inl (by simp [S']; omega))
                cases hrun : dfsInner G k s rem v S' ⟨cur.block, cur.steps + 1⟩ with
                | mk opt st₂ =>
                  rw [hrun] at hrec
                  cases opt with
                  | some c => rfl
                  | none => simp at hrec
            · have hv_ws : v ∈ ws := by
                rcases List.mem_cons.1 hv with rfl | h
                · exact (hvw rfl).elim
                · exact h
              by_cases hws : w = s
              · rw [ite_eq_left hws]
                by_cases hd2 : 2 ≤ d
                · rw [ite_eq_left hd2]; rfl
                · rw [ite_eq_right hd2]
                  exact ihw ⟨cur.block, cur.steps + 1⟩ hv_ws hcs hcb hcst hcinv
              · rw [ite_eq_right hws]
                by_cases hgdw : w ∉ S' ∧ d + 1 + cur.block w ≤ k
                · rw [ite_eq_left hgdw]
                  cases hrun : dfsInner G k s rem w S' ⟨cur.block, cur.steps + 1⟩ with
                  | mk opt st₂ =>
                    cases opt with
                    | some c => rfl
                    | none =>
                      have hS'1 : 1 ≤ S'.length := by simp [S']
                      have hS'kw : S'.length < k := by
                        have := (hcb w hws).1; simp only [S', List.length_cons]; omega
                      have hrem' : rem = k - S'.length := by simp only [S', List.length_cons]; omega
                      obtain ⟨hm1, _, hs2, hb2, _⟩ :=
                        dfsInner_mono G k s rem w S' ⟨cur.block, cur.steps + 1⟩
                          hS'1 hS'kw hws hgdw.1 (by simpa [S', d] using hgdw.2) hcs hcb
                      rw [hrun] at hm1 hs2 hb2
                      dsimp only at hm1 hs2 hb2
                      obtain ⟨hlip2, hret2⟩ :=
                        dfsInner_preserves_blockInvariant G k s rem w S' ⟨cur.block, cur.steps + 1⟩
                          hrem' hS'1 hS'kw hws hgdw.1 (by simpa [S', d] using hgdw.2)
                          hcs hcb hcst hcinv (by rw [hrun])
                      rw [hrun] at hlip2 hret2
                      dsimp only at hlip2 hret2
                      have hinv2 : BlockInvariant G.toDigraph s S' st₂.block :=
                        blockInvariant_iff.2 ⟨hlip2, fun z hzS' hzs =>
                          hret2 z hzS' hzs (Or.inl (by simp [S']; omega))⟩
                      have hst2 : ∀ x ∈ S', x ≠ s → k - S'.length + 1 ≤ st₂.block x :=
                        fun x hx hxs => (hcst x hx hxs).trans (hm1 x)
                      exact ihw st₂ hv_ws hs2 hb2 hst2 hinv2
                · rw [ite_eq_right hgdw]
                  exact ihw ⟨cur.block, cur.steps + 1⟩ hv_ws hcs hcb hcst hcinv
        exact hgo (G.adjOut u) st₁ hv_mem hst1_s hst1_b hst1_stack hst1_inv

/-! ### Disjointness of non-terminating `dfsInner` from previously lowered vertices -/

/-- Key disjointness lemma: if `dfsInner` on a vertex `u` with valid stack `S` (starting `s → a`,
`a ∉ Done`) finds NO constrained cycle, then `dfsInner` NEVER modifies `block v` for any `v ∈ L`
under `UnblockWitnessInv`. -/
private theorem dfsInner_none_unchanged_on_L [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s a : V) (Done L : Finset V) (haDone : a ∉ Done) :
    ∀ rem u S st,
      ValidStack G s (u :: S) →
      (u :: S).reverse[1]? = some a →
      rem = k - S.length → 1 ≤ S.length → S.length < k → u ≠ s → u ∉ S →
      S.length + st.block u ≤ k →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      UnblockWitnessInv G s Done L st.block →
      (¬ ∃ p, IsDirPath G.toDigraph a s p ∧ p.Nodup ∧
        (∀ x ∈ p.dropLast, x ∉ ([s] : List V)) ∧ 1 + pathLen p ≤ k ∧ 2 ≤ pathLen p) →
      (dfsInner G k s rem u S st).1 = none →
      ∀ v ∈ L, (dfsInner G k s rem u S st).2.block v = st.block v := by
  intro rem
  induction rem with
  | zero => intro u S st _ _ hrem _ hSk; omega
  | succ rem ih =>
    intro u S st hS' hS'2 hrem hS1 hSk hus huS hguard hs0 hb hwit hnoCyc hnone v hvL
    have hu_not_L : u ∉ L := fun huL =>
      hnoCyc (exists_cycle_path_of_push_L hS' hS'2 haDone hguard hwit huL)
    dsimp only [dfsInner] at hnone ⊢
    set S' := u :: S
    set d := S.length
    set st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    have hlt_u : st.block u < k - d + 1 := by omega
    have hst1_L : ∀ w ∈ L, st₁.block w = st.block w := fun w hwL => by
      have hwu : w ≠ u := fun h => hu_not_L (h ▸ hwL)
      simp [st₁, hwu]
    have hst1_s : st₁.block s = 0 := by simp [st₁, hus.symm, hs0]
    have hst1_b : ∀ w, w ≠ s → 1 ≤ st₁.block w ∧ st₁.block w ≤ k := fun w hws => by
      dsimp only [st₁]
      by_cases hwu : w = u
      · subst hwu; simp; omega
      · simp [hwu, hb w hws]
    have hst1_wit : UnblockWitnessInv G s Done L st₁.block := by
      refine unblockWitnessInv_iff.2 fun w hwL => ?_
      rw [hst1_L w hwL]
      exact unblockWitnessInv_iff.1 hwit w hwL
    have hgo : ∀ (ws : List V) (cur : BlockState V),
        (∀ w ∈ ws, G.toDigraph.Adj u w) →
        cur.block s = 0 → (∀ w, w ≠ s → 1 ≤ cur.block w ∧ cur.block w ≤ k) →
        UnblockWitnessInv G s Done L cur.block →
        (dfsInnerGo (fun w cur₁ => dfsInner G k s rem w S' cur₁) k s S' d ws cur).1 = none →
        ∀ w ∈ L,
          (dfsInnerGo (fun w cur₁ => dfsInner G k s rem w S' cur₁) k s S' d ws cur).2.block w =
          cur.block w := by
      intro ws
      induction ws with
      | nil => intro cur _ _ _ _ _ w _; rfl
      | cons w ws ihw =>
        intro cur hws hcs hcb hcwit hgn z hzL
        simp only [dfsInnerGo] at hgn ⊢
        have huw : G.toDigraph.Adj u w := hws w (List.mem_cons_self ..)
        have hws' : ∀ x ∈ ws, G.toDigraph.Adj u x := fun x hx => hws x (List.mem_cons_of_mem w hx)
        by_cases hws_eq : w = s
        · rw [ite_eq_left hws_eq] at hgn ⊢
          by_cases hd2 : 2 ≤ d
          · rw [ite_eq_left hd2] at hgn; simp at hgn
          · rw [ite_eq_right hd2] at hgn ⊢
            exact ihw ⟨cur.block, cur.steps + 1⟩ hws' hcs hcb hcwit hgn z hzL
        · rw [ite_eq_right hws_eq] at hgn ⊢
          by_cases hgd : w ∉ S' ∧ d + 1 + cur.block w ≤ k
          · rw [ite_eq_left hgd] at hgn ⊢
            cases hrec : dfsInner G k s rem w S' ⟨cur.block, cur.steps + 1⟩ with
            | mk opt st₂ =>
              rw [hrec] at hgn
              cases opt with
              | some _ => simp at hgn
              | none =>
                dsimp only at hgn ⊢
                have hS'1 : 1 ≤ S'.length := by simp [S']
                have hS'k : S'.length < k := by
                  have := (hcb w hws_eq).1; simp only [S', List.length_cons]; omega
                have hrem' : rem = k - S'.length := by simp only [S', List.length_cons]; omega
                have hwS'_valid : ValidStack G s (w :: S') :=
                  validStack_push hS' hgd.1 (fun x hx => by
                    simp only [S', List.head?_cons, Option.some.injEq] at hx; subst hx; exact huw)
                have hwS'_second : (w :: S').reverse[1]? = some a := by
                  rw [List.reverse_cons, List.getElem?_append_left (by simp [S']; omega)]
                  exact hS'2
                obtain ⟨_, _, hs2, hb2, _⟩ :=
                  dfsInner_mono G k s rem w S' ⟨cur.block, cur.steps + 1⟩
                    hS'1 hS'k hws_eq hgd.1 (by simpa [S', d] using hgd.2) hcs hcb
                rw [hrec] at hs2 hb2
                dsimp only at hs2 hb2
                have hst2_L : ∀ y ∈ L, st₂.block y = cur.block y := fun y hyL => by
                  have := ih w S' ⟨cur.block, cur.steps + 1⟩ hwS'_valid hwS'_second hrem'
                    hS'1 hS'k hws_eq hgd.1 (by simpa [S', d] using hgd.2) hcs hcb hcwit hnoCyc
                    (by rw [hrec]) y hyL
                  simpa [hrec] using this
                have hst2_wit : UnblockWitnessInv G s Done L st₂.block :=
                  unblockWitnessInv_iff.2 fun y hyL => by
                    rw [hst2_L y hyL]; exact unblockWitnessInv_iff.1 hcwit y hyL
                rw [ihw st₂ hws' hs2 hb2 hst2_wit hgn z hzL, hst2_L z hzL]
          · rw [ite_eq_right hgd] at hgn ⊢
            exact ihw ⟨cur.block, cur.steps + 1⟩ hws' hcs hcb hcwit hgn z hzL
    rw [hgo (G.adjOut u) st₁ (fun w hw => (G.mem_adjOut_iff u w).1 hw) hst1_s hst1_b hst1_wit
      hnone v hvL, hst1_L v hvL]

/-! ### Main theorems for repaired Algorithm 9 (`Theorem 5` and `Theorem 6`) -/

/-- Master invariant theorem for `nodeNecessaryLoop`, establishing Theorem 5 (`BlockCorrect`),
Theorem 6 soundness, completeness, and the exact `(3 * k + 1) * m` step bound simultaneously. -/
private theorem nodeNecessaryLoop_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (hk : 3 ≤ k) :
    ∀ (ws : List V) (Done L : Finset V) (st : BlockState V),
      ws.Nodup → (∀ a ∈ ws, G.toDigraph.Adj s a ∧ a ∉ Done) →
      st.block s = 0 → (∀ v, v ≠ s → 1 ≤ st.block v ∧ st.block v ≤ k) →
      BlockInvariant G.toDigraph s [s] st.block →
      UnblockWitnessInv G s Done L st.block →
      let res := nodeNecessaryLoop G k s ws st
      (∀ c, res.1 = some c → IsConstrainedCycle G.toDigraph k c ∧ s ∈ c) ∧
      (res.1 = none →
        res.2.block s = 0 ∧ BlockInvariant G.toDigraph s [s] res.2.block ∧
        (∀ a ∈ ws, ¬ ∃ p, IsDirPath G.toDigraph a s p ∧ p.Nodup ∧
          (∀ x ∈ p.dropLast, x ∉ ([s] : List V)) ∧ 1 + pathLen p ≤ k ∧ 2 ≤ pathLen p)) ∧
      res.2.steps - st.steps ≤
        ws.length + (k * G.edgeCount - outPotClean G k s L st.block) +
        inPotClean G k s L st.block + k * G.edgeCount := by
  intro ws
  induction ws with
  | nil =>
    intro Done L st _ _ hs0 _ hinv _
    refine ⟨fun c h => by simp [nodeNecessaryLoop] at h,
      fun _ => ⟨hs0, hinv, fun a ha => by simp at ha⟩, by simp [nodeNecessaryLoop]⟩
  | cons a rest ih =>
    intro Done L st hnd hws hs0 hb hinv hwit
    have ha_info := hws a (List.mem_cons_self ..)
    have hrest_nd : rest.Nodup := (List.nodup_cons.1 hnd).2
    have ha_not_rest : a ∉ rest := (List.nodup_cons.1 hnd).1
    have hrest_ws : ∀ b ∈ rest, G.toDigraph.Adj s b ∧ b ∉ insert a Done := by
      intro b hb_mem
      refine ⟨(hws b (List.mem_cons_of_mem a hb_mem)).1, fun hmem => ?_⟩
      rcases Finset.mem_insert.1 hmem with rfl | hbD
      · exact ha_not_rest hb_mem
      · exact (hws b (List.mem_cons_of_mem a hb_mem)).2 hbD
    simp only [nodeNecessaryLoop, List.length_cons]
    by_cases hgd : a ≠ s ∧ 1 + st.block a ≤ k
    · rw [ite_eq_left hgd]
      set st₁ : BlockState V := ⟨st.block, st.steps + 1⟩
      have hS1 : 1 ≤ ([s] : List V).length := by simp
      have hSk : ([s] : List V).length < k := by simp; omega
      have ha_not_S : a ∉ ([s] : List V) := by simp [hgd.1]
      have hrem : k - 1 = k - ([s] : List V).length := rfl
      have hguard : ([s] : List V).length + st₁.block a ≤ k := by simpa [st₁] using hgd.2
      have hstack : ∀ x ∈ ([s] : List V), x ≠ s → k - ([s] : List V).length + 1 ≤ st₁.block x :=
        fun x hx hxs => (hxs (List.mem_singleton.1 hx)).elim
      have haS_valid : ValidStack G s (a :: [s]) :=
        validStack_push (validStack_singleton G s) ha_not_S
          (fun x hx => by
            simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; exact ha_info.1)
      have haS_second : (a :: [s]).reverse[1]? = some a := rfl
      obtain ⟨hm1, _, hs2, hb2, _⟩ :=
        dfsInner_mono G k s (k - 1) a [s] st₁ hS1 hSk hgd.1 ha_not_S hguard hs0 hb
      obtain ⟨hst1, hpot1⟩ :=
        dfsInner_outPot_le G k s (k - 1) a [s] st₁ hS1 hSk hgd.1 ha_not_S hguard hs0 hb
      cases hrec : dfsInner G k s (k - 1) a [s] st₁ with
      | mk opt st₂ =>
        rw [hrec] at hm1 hs2 hb2 hst1 hpot1
        dsimp only at hm1 hs2 hb2 hst1 hpot1
        cases opt with
        | some c =>
          dsimp only
          have hsound : IsConstrainedCycle G.toDigraph k c ∧ s ∈ c :=
            dfsInner_sound G k s (k - 1) a [s] st₁ c (validStack_singleton G s) hS1 hSk hgd.1
              ha_not_S hguard hs0 hb
              (fun x hx => by
                simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; exact ha_info.1)
              (by rw [hrec])
          have hpot_le : outPot G s st₂.block ≤ k * G.edgeCount :=
            outPot_le_k_mul_edges G s fun v hvs => (hb2 v hvs).2
          have hst1_eq : st₁.steps = st.steps + 1 := rfl
          refine ⟨fun c' hc' => by
              simp only [Option.some.injEq] at hc'; subst hc'; exact hsound,
            fun h => by simp at h, by omega⟩
        | none =>
          dsimp only
          have hnoCyc_a : ¬ ∃ p, IsDirPath G.toDigraph a s p ∧ p.Nodup ∧
              (∀ x ∈ p.dropLast, x ∉ ([s] : List V)) ∧ 1 + pathLen p ≤ k ∧ 2 ≤ pathLen p := by
            rintro ⟨p, hp, hpnd, hpav, hplen, hge2⟩
            have hcomp := dfsInner_complete G k s (k - 1) a [s] st₁ p hrem hS1 hSk hgd.1
              ha_not_S hguard hs0 hb hstack hinv hp hpnd hpav hplen (Or.inr hge2)
            rw [hrec] at hcomp
            simp at hcomp
          obtain ⟨hlip2, hret2⟩ :=
            dfsInner_preserves_blockInvariant G k s (k - 1) a [s] st₁ hrem hS1 hSk hgd.1
              ha_not_S hguard hs0 hb hstack hinv (by rw [hrec])
          rw [hrec] at hlip2 hret2
          dsimp only at hlip2 hret2
          have heqL : ∀ v ∈ L, st₂.block v = st.block v := fun v hvL => by
            have := dfsInner_none_unchanged_on_L G k s a Done L ha_info.2 (k - 1) a [s] st₁
              haS_valid haS_second hrem hS1 hSk hgd.1 ha_not_S hguard hs0 hb hwit hnoCyc_a
              (by rw [hrec]) v hvL
            simpa [hrec, st₁] using this
          obtain ⟨hout_diff, hout_le, houtClean_le⟩ :=
            outPotClean_diff_of_eq_on_L G k s L hm1 heqL
          have hinClean_eq := inPotClean_eq_of_eq_on_L G k s L heqL
          have houtClean_bd : outPotClean G k s L st₂.block ≤ k * G.edgeCount :=
            outPotClean_le G k s L fun v hvs => (hb2 v hvs).2
          by_cases hret_a : s ∈ G.adjOut a
          · rw [ite_eq_left hret_a]
            set st₃ := unblock G s a 1 st₂
            have hst3_def : st₃ = unblockAux G s (blockSum st₂.block) a 1 st₂ := rfl
            have hle₃ : ∀ v, st₃.block v ≤ st₂.block v :=
              unblockAux_block_le G s (blockSum st₂.block) a 1 st₂
            have hs₃ : st₃.block s = 0 := by
              rw [hst3_def, unblockAux_block_s G s _ a 1 st₂ hgd.1, hs2]
            have hb₃ : ∀ v, v ≠ s → 1 ≤ st₃.block v ∧ st₃.block v ≤ k := fun v hvs =>
              ⟨unblockAux_ge_one G s _ a 1 st₂ le_rfl (fun w hws' => (hb2 w hws').1) v hvs,
                (hle₃ v).trans (hb2 v hvs).2⟩
            have hinv₃ : BlockInvariant G.toDigraph s [s] st₃.block := by
              refine blockInvariant_iff.2 ⟨fun y z hyz hyS hzs => ?_, fun w hwS hwas => ?_⟩
              · have hys : y ≠ s := by simpa using hyS
                have h := unblockAux_lipschitz G s (blockSum st₂.block) (fun _ _ => False) a 1 st₂
                  hgd.1 le_rfl (fun y' z' hyz' hy's hz's => Or.inr (hlip2 y' z' hyz'
                    (by simpa using hy's) hz's)) y z hyz hys hzs
                exact h.resolve_left False.elim
              · by_cases hwa : w = a
                · subst hwa
                  exact unblockAux_self_le G s (blockSum st₂.block) w 1 st₂ le_rfl
                · exact (hle₃ w).trans (hret2 w hwS hwas (Or.inr hwa))
            set L' := L ∪ Finset.univ.filter fun v => st₃.block v < st₂.block v
            have hwit₃ : UnblockWitnessInv G s (insert a Done) L' st₃.block := by
              refine unblockWitnessInv_iff.2 fun v hvL' => ?_
              by_cases hdrop : st₃.block v < st₂.block v
              · have hvs : v ≠ s := by intro h; subst h; omega
                obtain ⟨p, hp, hpns, hplen⟩ :=
                  unblockAux_lowered_path G s (blockSum st₂.block) a 1 st₂ v hgd.1 hdrop
                exact ⟨hvs, a, Finset.mem_insert_self a Done, (G.mem_adjOut_iff a s).1 hret_a,
                  p, hp, hpns, hplen⟩
              · have hvL : v ∈ L := by
                  rcases Finset.mem_union.1 hvL' with h | h
                  · exact h
                  · exact (hdrop (Finset.mem_filter.1 h).2).elim
                have hveq : st₃.block v = st₂.block v :=
                  le_antisymm (hle₃ v) (Nat.le_of_not_lt hdrop)
                rw [hveq, heqL v hvL]
                obtain ⟨hvs, a₀, ha₀D, ha₀s, p, hp, hpns, hplen⟩ :=
                  unblockWitnessInv_iff.1 hwit v hvL
                exact ⟨hvs, a₀, Finset.mem_insert_of_mem ha₀D, ha₀s, p, hp, hpns, hplen⟩
            have hst₃_ge : st₂.steps ≤ st₃.steps := by
              rw [hst3_def]; exact unblockAux_steps_ge G s (blockSum st₂.block) a 1 st₂
            have hin₃ : st₃.steps - st₂.steps + inPot G s st₃.block ≤ inPot G s st₂.block := by
              rw [hst3_def]; exact unblockAux_inPot_le G s (blockSum st₂.block) a 1 st₂ hgd.1
            obtain ⟨houtClean_up, hinClean_dn, _⟩ :=
              unblock_clean_potentials G k s L hle₃ (fun v hvs => (hb2 v hvs).2)
            have houtClean_bd₃ : outPotClean G k s L' st₃.block ≤ k * G.edgeCount :=
              outPotClean_le G k s L' fun v hvs => (hb₃ v hvs).2
            obtain ⟨ih_snd, ih_none, ih_steps⟩ :=
              ih (insert a Done) L' st₃ hrest_nd hrest_ws hs₃ hb₃ hinv₃ hwit₃
            refine ⟨ih_snd, fun hnone => ?_, ?_⟩
            · obtain ⟨hsf, hinvf, hnof⟩ := ih_none hnone
              refine ⟨hsf, hinvf, fun b hb_mem => ?_⟩
              rcases List.mem_cons.1 hb_mem with rfl | hbr
              · exact hnoCyc_a
              · exact hnof b hbr
            · have hst1_eq : st₁.steps = st.steps + 1 := rfl
              have hst1_b : st₁.block = st.block := rfl
              rw [hst1_b] at hpot1 hout_diff hout_le houtClean_le
              change outPotClean G k s L st₂.block ≤ outPotClean G k s L' st₃.block at houtClean_up
              change inPotClean G k s L' st₃.block + (inPot G s st₂.block - inPot G s st₃.block) ≤
                inPotClean G k s L st₂.block at hinClean_dn
              omega
          · rw [ite_eq_right hret_a]
            have hinv₂ : BlockInvariant G.toDigraph s [s] st₂.block :=
              blockInvariant_iff.2 ⟨hlip2, fun w hwS hwas => by
                by_cases hwa : w = a
                · subst hwa; exact (hret_a ((G.mem_adjOut_iff w s).2 hwas)).elim
                · exact hret2 w hwS hwas (Or.inr hwa)⟩
            have hwit₂ : UnblockWitnessInv G s (insert a Done) L st₂.block := by
              refine unblockWitnessInv_iff.2 fun v hvL => ?_
              rw [heqL v hvL]
              obtain ⟨hvs, a₀, ha₀D, ha₀s, p, hp, hpns, hplen⟩ := unblockWitnessInv_iff.1 hwit v hvL
              exact ⟨hvs, a₀, Finset.mem_insert_of_mem ha₀D, ha₀s, p, hp, hpns, hplen⟩
            obtain ⟨ih_snd, ih_none, ih_steps⟩ :=
              ih (insert a Done) L st₂ hrest_nd hrest_ws hs2 hb2 hinv₂ hwit₂
            refine ⟨ih_snd, fun hnone => ?_, ?_⟩
            · obtain ⟨hsf, hinvf, hnof⟩ := ih_none hnone
              refine ⟨hsf, hinvf, fun b hb_mem => ?_⟩
              rcases List.mem_cons.1 hb_mem with rfl | hbr
              · exact hnoCyc_a
              · exact hnof b hbr
            · have hst1_eq : st₁.steps = st.steps + 1 := rfl
              have hst1_b : st₁.block = st.block := rfl
              rw [hst1_b] at hpot1 hout_diff hout_le houtClean_le
              omega
    · rw [ite_eq_right hgd]
      set st₁ : BlockState V := ⟨st.block, st.steps + 1⟩
      have hwit₁ : UnblockWitnessInv G s (insert a Done) L st₁.block := by
        refine unblockWitnessInv_iff.2 fun v hvL => ?_
        obtain ⟨hvs, a₀, ha₀D, ha₀s, p, hp, hpns, hplen⟩ := unblockWitnessInv_iff.1 hwit v hvL
        exact ⟨hvs, a₀, Finset.mem_insert_of_mem ha₀D, ha₀s, p, hp, hpns, hplen⟩
      obtain ⟨ih_snd, ih_none, ih_steps⟩ :=
        ih (insert a Done) L st₁ hrest_nd hrest_ws hs0 hb hinv hwit₁
      refine ⟨ih_snd, fun hnone => ?_, ?_⟩
      · obtain ⟨hsf, hinvf, hnof⟩ := ih_none hnone
        refine ⟨hsf, hinvf, fun b hb_mem => ?_⟩
        rcases List.mem_cons.1 hb_mem with rfl | hbr
        · rintro ⟨p, hp, _, hpav, hplen, hge2⟩
          by_cases hbs : b = s
          · subst b
            have hs_in_dl : s ∈ p.dropLast := by
              obtain ⟨hh, _, _⟩ := isDirPath_iff.1 hp
              cases p with
              | nil => simp at hh
              | cons x xs =>
                cases xs with
                | nil => simp [pathLen_singleton] at hge2
                | cons y ys =>
                  simp only [List.head?_cons, Option.some.injEq] at hh
                  subst hh
                  simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys)]
            exact hpav s hs_in_dl (List.mem_singleton_self s)
          · have hcor := hinv.blockCorrect hs0 b
            have hble := blockCorrect_iff.1 hcor p hp hpav
            exact hgd ⟨hbs, by omega⟩
        · exact hnof b hbr
      · have hst1_eq : st₁.steps = st.steps + 1 := rfl
        have hst1_b : st₁.block = st.block := rfl
        rw [hst1_b] at ih_steps
        omega

private theorem nodeNecessary_init_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (hk : 3 ≤ k) (s : V) :
    let init : BlockState V := ⟨fun v => if v = s then 0 else 1, 0⟩
    (∀ c, (nodeNecessaryLoop G k s (G.adjOut s) init).1 = some c →
      IsConstrainedCycle G.toDigraph k c ∧ s ∈ c) ∧
    ((nodeNecessaryLoop G k s (G.adjOut s) init).1 = none →
      (nodeNecessaryLoop G k s (G.adjOut s) init).2.block s = 0 ∧
      BlockInvariant G.toDigraph s [s] (nodeNecessaryLoop G k s (G.adjOut s) init).2.block ∧
      ∀ a ∈ G.adjOut s, ¬ ∃ p, IsDirPath G.toDigraph a s p ∧ p.Nodup ∧
        (∀ x ∈ p.dropLast, x ∉ ([s] : List V)) ∧ 1 + pathLen p ≤ k ∧ 2 ≤ pathLen p) ∧
    (nodeNecessaryLoop G k s (G.adjOut s) init).2.steps ≤
      (G.adjOut s).length + 2 * (k * G.edgeCount) + inPotClean G k s ∅ init.block := by
  intro init
  have hs0 : init.block s = 0 := by simp [init]
  have hb : ∀ v, v ≠ s → 1 ≤ init.block v ∧ init.block v ≤ k := fun v hvs => by
    simp only [init, hvs, ↓reduceIte]; omega
  have hinv : BlockInvariant G.toDigraph s [s] init.block := by
    refine blockInvariant_iff.2 ⟨fun y z _ hyS hzs => ?_, fun w hwS _ => ?_⟩
    · have hys : y ≠ s := by simpa using hyS
      simp [init, hys, hzs]
    · have hws : w ≠ s := by simpa using hwS
      simp [init, hws]
  have hwit : UnblockWitnessInv G s ∅ ∅ init.block :=
    unblockWitnessInv_iff.2 fun v hv => by simp at hv
  have hspec := nodeNecessaryLoop_spec G k s hk (G.adjOut s) ∅ ∅ init
    (G.nodup_adjOut s) (fun a ha => ⟨(G.mem_adjOut_iff s a).1 ha, by simp⟩) hs0 hb hinv hwit
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  have hst0 : init.steps = 0 := rfl
  have := hspec.2.2
  omega

/-- **Theorem 5 (`the:value`, `main.tex:1556-1599`)**: whenever repaired Algorithm 9
(`nodeNecessary`) finishes without early termination (`none`), every vertex `u` retains a correct
block value with respect to stack `[s]`. -/
theorem nodeNecessary_preserves_blockCorrect [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (k : ℕ) (s : V) (hnone : (nodeNecessary G k s).1 = none) (u : V) :
    BlockCorrect G.toDigraph s [s] (nodeNecessary G k s).2.block u := by
  unfold nodeNecessary at hnone ⊢
  set init : BlockState V := ⟨fun v => if v = s then 0 else 1, 0⟩
  by_cases hk : k < 3
  · rw [ite_eq_left hk]
    refine blockCorrect_iff.2 fun p hp _ => ?_
    by_cases hus : u = s
    · simp [init, hus]
    · simp only [init, hus, ↓reduceIte]
      obtain ⟨hh, hl, _⟩ := isDirPath_iff.1 hp
      cases p with
      | nil => simp at hh
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
          exact (hus (hh.symm.trans hl)).elim
        | cons _ _ => simp [pathLen_cons_cons]
  · rw [ite_eq_right hk] at hnone ⊢
    obtain ⟨_, hres_none, _⟩ := nodeNecessary_init_spec G k (by omega) s
    obtain ⟨hsf, hinvf, _⟩ := hres_none hnone
    exact hinvf.blockCorrect hsf u

/-- **Theorem 6 (Soundness, `main.tex:1611-1629`)**: if repaired Algorithm 9 (`nodeNecessary`)
returns `some c`, then `c` is a constrained cycle of `G` (`3 ≤ c.length ≤ k`) containing `s`. -/
theorem nodeNecessary_sound [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    {c : List V} (h : (nodeNecessary G k s).1 = some c) :
    IsConstrainedCycle G.toDigraph k c ∧ s ∈ c := by
  unfold nodeNecessary at h
  by_cases hk : k < 3
  · rw [ite_eq_left hk] at h; simp at h
  · rw [ite_eq_right hk] at h
    exact (nodeNecessary_init_spec G k (by omega) s).1 c h

/-- **Theorem 6 (Completeness, `main.tex:1611-1629`)**: if `G` contains a hop-constrained cycle
passing through `s`, then repaired Algorithm 9 (`nodeNecessary`) returns `some c`. -/
theorem nodeNecessary_complete [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (h : ∃ c, IsConstrainedCycle G.toDigraph k c ∧ s ∈ c) :
    (nodeNecessary G k s).1.isSome = true := by
  obtain ⟨c, hc, hsc⟩ := h
  obtain ⟨hcyc, h3, hk_le⟩ := isConstrainedCycle_iff.1 hc
  have hk3 : 3 ≤ k := h3.trans hk_le
  unfold nodeNecessary
  rw [ite_eq_right (by omega : ¬k < 3)]
  set init : BlockState V := ⟨fun v => if v = s then 0 else 1, 0⟩
  obtain ⟨_, hnone_spec, _⟩ := nodeNecessary_init_spec G k hk3 s
  cases hres : (nodeNecessaryLoop G k s (G.adjOut s) init).1 with
  | some _ => rfl
  | none =>
    obtain ⟨_, _, hno⟩ := hnone_spec hres
    obtain ⟨tail, hc'_nd, hc'_len, hc'_ch, _⟩ := exists_simpleCycle_head_eq hcyc hsc
    cases tail with
    | nil => simp at hc'_len; omega
    | cons a tl =>
      have hsa : G.toDigraph.Adj s a := List.isChain_iff_getElem.1 hc'_ch 0 (by simp)
      have ha_mem : a ∈ G.adjOut s := (G.mem_adjOut_iff s a).2 hsa
      have hp_path : IsDirPath G.toDigraph a s (a :: tl ++ [s]) :=
        isDirPath_iff.2 ⟨rfl,
          by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s [])]; rfl, hc'_ch.tail⟩
      have hs_not_atl : s ∉ a :: tl := (List.nodup_cons.1 hc'_nd).1
      have hp_nd : (a :: tl ++ [s]).Nodup := by
        refine List.nodup_append.2 ⟨(List.nodup_cons.1 hc'_nd).2, List.nodup_singleton s,
          fun y hy z hz => ?_⟩
        simp only [List.mem_singleton] at hz
        subst hz
        exact fun h => hs_not_atl (h ▸ hy)
      have hp_av : ∀ x ∈ (a :: tl ++ [s]).dropLast, x ∉ ([s] : List V) := by
        intro x hx hxs
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil s []), List.dropLast_singleton,
          List.append_nil] at hx
        simp only [List.mem_singleton] at hxs
        exact hs_not_atl (hxs ▸ hx)
      have hplen : pathLen (a :: tl ++ [s]) = c.length - 1 := by
        rw [pathLen_append_singleton_eq_length]
        simp only [List.length_cons] at hc'_len ⊢
        omega
      exact (hno a ha_mem ⟨a :: tl ++ [s], hp_path, hp_nd, hp_av, by omega, by omega⟩).elim

/-- **Theorem 6 (`O(km)` Complexity, `main.tex:1611-1629`)**: repaired Algorithm 9
(`nodeNecessary`) inspects at most `(3 * k + 1) * m` directed edges in total, where
`m = G.edgeCount`. -/
theorem nodeNecessary_steps_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    (nodeNecessary G k s).2.steps ≤ (3 * k + 1) * G.edgeCount := by
  unfold nodeNecessary
  set init : BlockState V := ⟨fun v => if v = s then 0 else 1, 0⟩
  by_cases hk : k < 3
  · rw [ite_eq_left hk]; simp [init]
  · rw [ite_eq_right hk]
    have hsteps := (nodeNecessary_init_spec G k (by omega) s).2.2
    have hdeg : (G.adjOut s).length ≤ G.edgeCount := G.length_adjOut_le_edgeCount s
    have hin_bd : inPotClean G k s ∅ init.block ≤ k * G.edgeCount :=
      inPotClean_le G k s ∅ fun v hvs => by simp only [init, hvs, ↓reduceIte]; omega
    have hmul : (3 * k + 1) * G.edgeCount = 3 * (k * G.edgeCount) + G.edgeCount := by ring
    dsimp only [init] at hsteps hin_bd ⊢
    omega

/-! ### Counterexample to immediate `Unblock` in literal Algorithm 9 (`main.tex:1431`) -/

/-- Literal model of Algorithm 9 (`alg:node_blocks`, `main.tex:1397-1463`) executing
`unblock G s u 1` immediately upon encountering a 2-cycle return arc `(u, s)` at Line 1431
(with all indexing/double-pop typos fixed and `block` initialized to `0`). -/
private def literalDfsGo [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (step : V → BlockState V → Option (List V) × BlockState V)
    (k : ℕ) (s u : V) (S' : List V) (d : ℕ) :
    List V → BlockState V → Option (List V) × BlockState V
  | [], cur => (none, cur)
  | v :: vs, cur =>
    let cur₁ : BlockState V := ⟨cur.block, cur.steps + 1⟩
    if v = s then
      if 2 ≤ d then
        (some S'.reverse, cur₁)
      else
        literalDfsGo G step k s u S' d vs (unblock G s u 1 cur₁)
    else if v ∉ S' ∧ d + 1 + cur.block v ≤ k then
      match step v cur₁ with
      | (some c, st₂) => (some c, st₂)
      | (none, st₂) => literalDfsGo G step k s u S' d vs st₂
    else
      literalDfsGo G step k s u S' d vs cur₁

/-- Recursive DFS kernel of literal Algorithm 9 (immediate `unblock` at Line 1431). -/
private def literalDfs [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    ℕ → V → List V → BlockState V → Option (List V) × BlockState V
  | 0, _, _, st => (none, st)
  | rem + 1, u, S, st =>
    let S' := u :: S
    let d := S.length
    let st₁ : BlockState V := ⟨Function.update st.block u (k - d + 1), st.steps⟩
    literalDfsGo G (fun v cur₁ => literalDfs G k s rem v S' cur₁) k s u S' d (G.adjOut u) st₁

/-- Outer loop of literal Algorithm 9 over `a ∈ G.adjOut s`. -/
private def literalLoop [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    List V → BlockState V → Option (List V) × BlockState V
  | [], st => (none, st)
  | a :: rest, st =>
    let st₁ : BlockState V := ⟨st.block, st.steps + 1⟩
    if a ≠ s ∧ 1 + st.block a ≤ k then
      match literalDfs G k s (k - 1) a [s] st₁ with
      | (some c, st₂) => (some c, st₂)
      | (none, st₂) => literalLoop G k s rest st₂
    else
      literalLoop G k s rest st₁

/-- Faithful model of literal Algorithm 9 (`alg:node_blocks`, `main.tex:1397-1463`) calling
`unblock` immediately upon traversing a 2-cycle edge `(a, s)` at Line 1431. -/
def literalNodeNecessary [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) :
    Option (List V) × BlockState V :=
  literalLoop G k s (G.adjOut s) ⟨fun _ => 0, 0⟩

/-- **Counterexample to immediate `Unblock` in Algorithm 9 (`main.tex:1431`)**: on the 4-vertex
digraph on `Fin 4` with arcs `0 ↔ 1`, `1 ↔ 2`, `0 → 3`, `3 → 2` (`k = 4`, start `s = 0`):
1. `[0, 3, 2, 1]` is a valid constrained 4-cycle containing `0`;
2. Literal Algorithm 9 (`literalNodeNecessary`) immediately runs `unblock(1, [0], 1)` on `(1, 0)`,
   then explores `1 → 2` setting `2.block = 3`, pops `1` leaving `2.block = 3 > 2 = sd(2, 0 | [0])`
   (violating **Theorem 5**, `BlockCorrect`), and consequently prunes `0 → 3 → 2` and returns
   `none` (violating **Theorem 6**);
3. Repaired `nodeNecessary` (deferring `unblock` to pop time of `1`) finds `[0, 3, 2, 1]`. -/
theorem literalNodeNecessary_counterexample :
    ∃ (G : AdjDigraph (Fin 4)),
      IsConstrainedCycle G.toDigraph 4 [0, 3, 2, 1] ∧
      (literalNodeNecessary G 4 0).1 = none ∧
      ¬ BlockCorrect G.toDigraph 0 [0] (literalNodeNecessary G 4 0).2.block 2 ∧
      (nodeNecessary G 4 0).1 = some [0, 3, 2, 1] := by
  let adjOutF : Fin 4 → List (Fin 4) := ![[1, 3], [0, 2], [1], [2]]
  let adjInF : Fin 4 → List (Fin 4) := ![[1], [0, 2], [1, 3], [0]]
  let G : AdjDigraph (Fin 4) :=
    { toDigraph := ⟨fun u v => v ∈ adjOutF u⟩
      adjOut := adjOutF
      adjIn := adjInF
      nodup_adjOut := by decide
      nodup_adjIn := by decide
      mem_adjOut_iff := fun _ _ => Iff.rfl
      mem_adjIn_iff := by decide }
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine isConstrainedCycle_iff.2 ⟨isSimpleCycle_iff.2 ⟨by decide, by decide, ?_⟩,
      by decide, by decide⟩
    rw [Cycle.chain_coe_cons]
    decide
  · simp only [literalNodeNecessary, literalLoop, literalDfs, literalDfsGo, G, adjOutF, adjInF,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    decide
  · have hb2 : (literalNodeNecessary G 4 0).2.block 2 = 3 := by
      simp only [literalNodeNecessary, literalLoop, literalDfs, literalDfsGo, G, adjOutF, adjInF,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      decide
    intro hcor
    have hp : IsDirPath G.toDigraph 2 0 [2, 1, 0] := by
      refine isDirPath_iff.2 ⟨rfl, rfl, ?_⟩
      decide
    have hle := blockCorrect_iff.1 hcor [2, 1, 0] hp (by decide)
    rw [hb2, pathLen_cons_cons] at hle
    simp at hle
  · simp only [nodeNecessary, nodeNecessaryLoop, dfsInner, dfsInnerGo, G, adjOutF, adjInF,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    decide

end Papers.arxiv_2209_05909
