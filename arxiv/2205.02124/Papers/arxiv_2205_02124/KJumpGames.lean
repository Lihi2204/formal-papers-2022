module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.Data.ENat.Lattice

/-!
# $k$-Jump Normal and Misère Combinatorial Games on Ulam–Harris Trees

Deterministic game-theoretic foundations of $k$-jump normal and misère combinatorial games on
rooted Ulam–Harris trees (`ω : List ℕ → ℕ`):

1. **Bounded descendants $\Gamma_i(u)$**: `jumpDescendantsFinset`, concatenation, monotonicity,
   shift invariance, child decomposition, and geodesic distance to `aliveTreeGraph`.
2. **Strategies, plays, compactness, and duration**: `JumpStrategy`, `IsValidJumpStrategy`,
   `playHistory`, `playLength`, outcome sets (`normalWin`, `normalLose`, `normalDraw`, `misereWin`,
   `misereLose`, `misereDraw`, `*In`), `normalDuration`, recursions, compactness, and minimax
   optimality.

## Main declarations

- `jumpDescendantsFinset`, `mem_jumpDescendantsFinset_iff_dist_aliveTreeGraph`,
  `measurableSet_mem_jumpDescendantsFinset`.
- `JumpStrategy`, `IsValidJumpStrategy`, `playHistory`, `normalWin`, `normalLose`, `normalDraw`,
  `normalWinIn`, `normalLoseIn`, `normalDrawIn`, `misereWin`, `misereLose`, `misereDraw`,
  `misereWinIn`, `misereLoseIn`, `misereDrawIn`, `normalWin_iff`, `normalLose_iff`,
  `normalWinIn_succ_iff`, `normalLoseIn_succ_iff`, `misereWin_iff`, `misereLose_iff`,
  `misereWinIn_succ_iff`, `misereLoseIn_succ_iff`, `normalWin_eq_iUnion`,
  `normalLose_eq_iUnion`, `normalDraw_eq_iInter`, `misereWin_eq_iUnion`, `misereLose_eq_iUnion`,
  `misereDraw_eq_iInter`.
- `playLength`, `normalDuration`, `normalDuration_normalWin_minimax`,
  `normalDuration_normalLose_minimax`, `normalDuration_normalDraw_nonlosing`.

## Source correspondence

`Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
`\S 1.1`, `\S 1.3`,
`\eqref{normal_main_recursion_1}`--`\eqref{nl^{(n+1)}_recursion}`,
Lemma `\ref{lem_normal_compactness}`,
`\eqref{misere_main_recursion_1}`--`\eqref{ml^{(n+1)}_recursion}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02124

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Bounded descendants $\Gamma_i(u)$ and geodesic tree-distance bridge -/

section BoundedDescendants

/-- Finite set $\Gamma_i(u)$ of proper descendants of $u$ at distance $\le i$ under $\omega$. -/
def jumpDescendantsFinset (ω : List ℕ → ℕ) : ℕ → List ℕ → Finset (List ℕ)
  | 0, _ => ∅
  | i + 1, u => (Finset.range (ω u)).biUnion fun j ↦
      insert (u ++ [j]) (jumpDescendantsFinset ω i (u ++ [j]))

/-- Definitional recursion for `jumpDescendantsFinset`. -/
theorem jumpDescendantsFinset_def (ω : List ℕ → ℕ) :
    jumpDescendantsFinset ω = fun i u ↦ match i with
      | 0 => ∅
      | i + 1 => (Finset.range (ω u)).biUnion fun j ↦
          insert (u ++ [j]) (jumpDescendantsFinset ω i (u ++ [j])) := by
  ext i u; cases i <;> rfl
@[simp, grind =] theorem jumpDescendantsFinset_zero (ω : List ℕ → ℕ) (u : List ℕ) :
    jumpDescendantsFinset ω 0 u = ∅ := rfl
@[simp, grind =] theorem jumpDescendantsFinset_succ (ω : List ℕ → ℕ) (i : ℕ) (u : List ℕ) :
    jumpDescendantsFinset ω (i + 1) u = (Finset.range (ω u)).biUnion fun j ↦
      insert (u ++ [j]) (jumpDescendantsFinset ω i (u ++ [j])) := rfl

theorem mem_jumpDescendantsFinset {ω : List ℕ → ℕ} {i : ℕ} {u v : List ℕ} :
    v ∈ jumpDescendantsFinset ω i u ↔ ∃ s : List ℕ, s ≠ [] ∧ s.length ≤ i ∧
      v = u ++ s ∧ ulamHarrisAlive (ulamHarrisShift u ω) s = true := by
  induction i generalizing u with | zero => simp | succ i ih =>
    simp only [jumpDescendantsFinset_succ, mem_biUnion, mem_range, mem_insert, ih]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl | ⟨s', hs', hlen, rfl, ha⟩⟩
      · exact ⟨[j], by simp, by simp, rfl, by
          simp [ulamHarrisAlive_cons, ulamHarrisAlive_nil, ulamHarrisShift_apply, hj]⟩
      · exact ⟨j :: s', by simp, by simp [hlen], by simp [List.append_assoc], by
          simpa [ulamHarrisAlive_cons, ulamHarrisShift_apply, ← ulamHarrisShift_append] using
            ⟨hj, ha⟩⟩
    · rintro ⟨s, hs, hlen, rfl, ha⟩; cases s with | nil => exact (hs rfl).elim | cons j s' =>
        simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, ulamHarrisShift_apply,
          List.append_nil, ← ulamHarrisShift_append] at ha
        refine ⟨j, ha.1, ?_⟩
        cases s' with
        | nil => exact Or.inl rfl
        | cons a t =>
          exact Or.inr ⟨a :: t, by simp, by simpa using Nat.le_of_succ_le_succ hlen,
            by simp [List.append_assoc], ha.2⟩
/-- Monotonicity of $\Gamma_i(u)$ in $i$. -/
theorem jumpDescendantsFinset_mono {ω : List ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (u : List ℕ) :
    jumpDescendantsFinset ω i u ⊆ jumpDescendantsFinset ω j u := fun _ hv ↦
  let ⟨s, hs, hlen, eq, ha⟩ := mem_jumpDescendantsFinset.mp hv
  mem_jumpDescendantsFinset.mpr ⟨s, hs, hlen.trans hij, eq, ha⟩
theorem mem_jumpDescendantsFinset_iff_child {ω : List ℕ → ℕ} {k : ℕ} {u v : List ℕ} :
    v ∈ jumpDescendantsFinset ω (k + 1) u ↔
      ∃ m < ω u, v = u ++ [m] ∨ v ∈ jumpDescendantsFinset ω k (u ++ [m]) := by
  simp only [jumpDescendantsFinset_succ, mem_biUnion, mem_range, mem_insert]
theorem jumpDescendantsFinset_eq_empty_iff {ω : List ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) (u : List ℕ) :
    jumpDescendantsFinset ω i u = ∅ ↔ ω u = 0 := by
  cases i with | zero => exact (Nat.not_succ_le_zero 0 hi).elim | succ k =>
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [jumpDescendantsFinset_succ, h]⟩; by_contra hne
    exact absurd (h ▸ mem_jumpDescendantsFinset_iff_child.mpr
      ⟨0, Nat.pos_of_ne_zero hne, Or.inl rfl⟩) (notMem_empty _)
theorem jumpDescendantsFinset_nonempty_iff {ω : List ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) (u : List ℕ) :
    (jumpDescendantsFinset ω i u).Nonempty ↔ 0 < ω u := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, jumpDescendantsFinset_eq_empty_iff hi,
    Nat.pos_iff_ne_zero]
theorem mem_jumpDescendantsFinset_append {ω : List ℕ → ℕ} {i : ℕ} (w u v : List ℕ) :
    w ++ v ∈ jumpDescendantsFinset ω i (w ++ u) ↔
      v ∈ jumpDescendantsFinset (ulamHarrisShift w ω) i u := by
  simp only [mem_jumpDescendantsFinset, List.append_assoc, List.append_cancel_left_eq,
    ulamHarrisShift_append]
/-- Shift invariance of $\Gamma_i(w \mathbin{++} u)$ as an image under $\theta_w \omega$. -/
theorem jumpDescendantsFinset_append (ω : List ℕ → ℕ) (i : ℕ) (w u : List ℕ) :
    jumpDescendantsFinset ω i (w ++ u) =
      (jumpDescendantsFinset (ulamHarrisShift w ω) i u).image (w ++ ·) := by
  ext x; simp only [mem_image]
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ (mem_jumpDescendantsFinset_append w u v).mpr hv⟩
  rcases mem_jumpDescendantsFinset.mp hx with ⟨s, _, _, rfl, _⟩
  exact ⟨u ++ s, (mem_jumpDescendantsFinset_append w u (u ++ s)).mp
    (by simpa [List.append_assoc] using hx), by simp [List.append_assoc]⟩
/-- Any vertex in $\Gamma_i(u)$ lies in $\mathcal{T}(\omega)$ when $u \in \mathcal{T}(\omega)$. -/
theorem ulamHarrisAlive_of_mem_jumpDescendantsFinset {ω : List ℕ → ℕ} {i : ℕ} {u v : List ℕ}
    (hu : u ∈ ulamHarrisAliveSet ω) (hv : v ∈ jumpDescendantsFinset ω i u) :
    v ∈ ulamHarrisAliveSet ω :=
  let ⟨_, _, _, eq, ha⟩ := mem_jumpDescendantsFinset.mp hv
  eq ▸ mem_ulamHarrisAliveSet_append_iff.mpr ⟨hu, ha⟩
private lemma length_le_add_walk_length_alive {ω : List ℕ → ℕ}
    {a b : ulamHarrisAliveSet ω} (p : (aliveTreeGraph ω).Walk a b) :
    b.1.length ≤ a.1.length + p.length := by
  induction p with | nil => simp | @cons x y _ hadj _ ih =>
    rw [aliveTreeGraph_adj, ulamHarrisGraph_adj] at hadj
    have : y.1.length ≤ x.1.length + 1 := by
      rcases hadj with ⟨i, hi⟩ | ⟨i, hi⟩ <;> [simp [hi]; (simp [hi]; omega)]
    rw [SimpleGraph.Walk.length_cons]; omega
/-- Geodesic distance formula in `ProbabilityTheory.aliveTreeGraph` for prefix pairs. -/
theorem dist_aliveTreeGraph_eq_sub_of_prefix {ω : List ℕ → ℕ} {u v : List ℕ}
    (hu : u ∈ ulamHarrisAliveSet ω) (hv : v ∈ ulamHarrisAliveSet ω) (huv : u <+: v) :
    (aliveTreeGraph ω).dist ⟨u, hu⟩ ⟨v, hv⟩ = v.length - u.length := by
  rcases huv with ⟨s, rfl⟩; have hs := (mem_ulamHarrisAliveSet_append_iff.mp hv).2
  let h0 := (aliveRootWalk (ulamHarrisShift u ω) ⟨s, hs⟩).map (subtreeAliveEmb hu).toHom
  let hwalk : (aliveTreeGraph ω).Walk ⟨u, hu⟩ ⟨u ++ s, hv⟩ :=
    h0.copy (subtreeAliveEmb_root hu) (Subtype.ext (subtreeAliveEmb_apply_coe hu ⟨s, hs⟩))
  have hle : (aliveTreeGraph ω).dist ⟨u, hu⟩ ⟨u ++ s, hv⟩ ≤ s.length := by
    simpa [hwalk, h0, length_aliveRootWalk] using SimpleGraph.dist_le hwalk
  obtain ⟨q, hq⟩ := (connected_aliveTreeGraph ω).exists_walk_length_eq_dist ⟨u, hu⟩ ⟨u ++ s, hv⟩
  have hge : s.length ≤ (aliveTreeGraph ω).dist ⟨u, hu⟩ ⟨u ++ s, hv⟩ := by
    have hlen := length_le_add_walk_length_alive q; rw [List.length_append, hq] at hlen
    dsimp at hlen; omega
  simpa [List.length_append] using le_antisymm hle hge
/-- Graph-distance characterization of $\Gamma_i(u)$ in `ProbabilityTheory.aliveTreeGraph`. -/
theorem mem_jumpDescendantsFinset_iff_dist_aliveTreeGraph {ω : List ℕ → ℕ} {i : ℕ}
    {u v : List ℕ} (hu : u ∈ ulamHarrisAliveSet ω) :
    v ∈ jumpDescendantsFinset ω i u ↔ ∃ hv : v ∈ ulamHarrisAliveSet ω,
      u <+: v ∧ u ≠ v ∧ (aliveTreeGraph ω).dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ i := by
  refine ⟨fun hv_mem ↦ ?_, fun ⟨hv, huv, hne, hdist⟩ ↦ ?_⟩
  · have hv := ulamHarrisAlive_of_mem_jumpDescendantsFinset hu hv_mem
    rcases mem_jumpDescendantsFinset.mp hv_mem with ⟨s, hs_ne, hs_len, rfl, _⟩
    exact ⟨hv, ⟨s, rfl⟩, fun h ↦ hs_ne (by simpa using h.symm), by
      rw [dist_aliveTreeGraph_eq_sub_of_prefix hu hv ⟨s, rfl⟩, List.length_append]; omega⟩
  · rcases huv with ⟨s, rfl⟩
    have hs_alive := mem_ulamHarrisAliveSet_iff.mp (mem_ulamHarrisAliveSet_append_iff.mp hv).2
    rw [dist_aliveTreeGraph_eq_sub_of_prefix hu hv ⟨s, rfl⟩, List.length_append] at hdist
    exact mem_jumpDescendantsFinset.mpr ⟨s, fun h ↦ hne (by simp [h]), by omega, rfl, hs_alive⟩
private lemma measurableSet_ulamHarrisAlive (s : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | ulamHarrisAlive ω s = true} := by
  induction s with | nil => simp [ulamHarrisAlive_nil] | cons j t ih =>
    rw [show {ω : List ℕ → ℕ | ulamHarrisAlive ω (j :: t) = true} =
      ((fun ω : List ℕ → ℕ ↦ ω []) ⁻¹' Set.Ioi j) ∩
        ((ulamHarrisShift [j]) ⁻¹' {ω : List ℕ → ℕ | ulamHarrisAlive ω t = true}) by
          ext ω; simp [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]]
    exact ((measurable_pi_apply []) (Set.to_countable _).measurableSet).inter
      (ih.preimage (measurable_ulamHarrisShift [j]))
/-- Product measurability of $\{v \in \Gamma_i(u)\}$ on `List ℕ → ℕ`. -/
theorem measurableSet_mem_jumpDescendantsFinset (i : ℕ) (u v : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | v ∈ jumpDescendantsFinset ω i u} := by
  rw [show {ω : List ℕ → ℕ | v ∈ jumpDescendantsFinset ω i u} =
    ⋃ s : List ℕ, if s ≠ [] ∧ s.length ≤ i ∧ v = u ++ s then
      (ulamHarrisShift u) ⁻¹' {ω | ulamHarrisAlive ω s = true} else ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, mem_jumpDescendantsFinset, Set.mem_iUnion]
    exact ⟨fun ⟨s, h1, h2, h3, ha⟩ ↦ ⟨s, by simp [h1, h2, h3, ha]⟩, fun ⟨s, hs⟩ ↦ by
      split_ifs at hs with h <;> first | exact ⟨s, h.1, h.2.1, h.2.2, hs⟩ | simp at hs⟩]
  exact MeasurableSet.iUnion fun s ↦ by
    split_ifs <;> [exact (measurableSet_ulamHarrisAlive s).preimage (measurable_ulamHarrisShift u);
      exact MeasurableSet.empty]

end BoundedDescendants

/-! ### 2. History-dependent strategies, outcomes, compactness, duration, and measurability -/

section StrategiesAndOutcomes

/-- History-dependent strategy mapping a reversed play history to the next vertex. -/
abbrev JumpStrategy : Type := List (List ℕ) → List ℕ
/-- Valid strategy on $(\omega, k)$: chooses a descendant in $\Gamma_k(\mathrm{hist.head!})$
whenever available. -/
def IsValidJumpStrategy (ω : List ℕ → ℕ) (k : ℕ) (σ : JumpStrategy) : Prop :=
  ∀ hist : List (List ℕ), hist ≠ [] → (jumpDescendantsFinset ω k hist.head!).Nonempty →
    σ hist ∈ jumpDescendantsFinset ω k hist.head!
theorem isValidJumpStrategy_iff (ω : List ℕ → ℕ) (k : ℕ) (σ : JumpStrategy) :
    IsValidJumpStrategy ω k σ ↔ ∀ hist : List (List ℕ), hist ≠ [] →
      (jumpDescendantsFinset ω k hist.head!).Nonempty →
        σ hist ∈ jumpDescendantsFinset ω k hist.head! := Iff.rfl
private noncomputable def canonicalJumpStrategy (ω : List ℕ → ℕ) (k : ℕ) : JumpStrategy :=
  fun hist ↦ by
    classical exact if h : (jumpDescendantsFinset ω k hist.head!).Nonempty then h.choose else []
private lemma isValidJumpStrategy_canonical (ω : List ℕ → ℕ) (k : ℕ) :
    IsValidJumpStrategy ω k (canonicalJumpStrategy ω k) := fun hist _ hne ↦ by
  classical simp [canonicalJumpStrategy, hne, hne.choose_spec]

/-- Reversed play history from $u$ after $r$ moves (`none` on termination). -/
def playHistory (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) :
    ℕ → Option (List (List ℕ))
  | 0 => some [u]
  | r + 1 => match playHistory ω k σ₁ σ₂ u r with
    | none => none
    | some h =>
      let next := if Even r then σ₁ h else σ₂ h
      if next ∈ jumpDescendantsFinset ω k h.head! then some (next :: h) else none
@[simp, grind =] theorem playHistory_zero (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy)
    (u : List ℕ) : playHistory ω k σ₁ σ₂ u 0 = some [u] := rfl
@[simp, grind =] theorem playHistory_succ (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy)
    (u : List ℕ) (r : ℕ) :
    playHistory ω k σ₁ σ₂ u (r + 1) = match playHistory ω k σ₁ σ₂ u r with
      | none => none
      | some h =>
        let next := if Even r then σ₁ h else σ₂ h
        if next ∈ jumpDescendantsFinset ω k h.head! then some (next :: h) else none := rfl

private lemma list_append_head! {α : Type*} [Inhabited α] {p h : List α} (hp : p ≠ []) :
    (p ++ h).head! = p.head! := by cases p with | nil => exact (hp rfl).elim | cons _ _ => rfl
private lemma dropLast_head! {α : Type*} [Inhabited α] {g : List α} (hg : 2 ≤ g.length) :
    g.dropLast.head! = g.head! := by
  cases g with | nil => simp at hg | cons _ xs =>
    cases xs with | nil => simp at hg | cons _ _ => rfl
private lemma playHistory_length_and_last {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} {r : ℕ} {h : List (List ℕ)} (hr : playHistory ω k σ₁ σ₂ u r = some h) :
    ∃ hne : h ≠ [], h.length = r + 1 ∧ h.getLast hne = u := by
  induction r generalizing h with
  | zero =>
    simp only [playHistory_zero, Option.some.injEq] at hr; subst hr; exact ⟨by simp, rfl, rfl⟩
  | succ r ih =>
    rw [playHistory_succ] at hr; cases hp : playHistory ω k σ₁ σ₂ u r with
    | none => simp [hp] at hr | some h' =>
      by_cases hm : (if Even r then σ₁ h' else σ₂ h') ∈ jumpDescendantsFinset ω k h'.head!
      · simp only [hp, hm, ↓reduceIte, Option.some.injEq] at hr; subst hr
        obtain ⟨hne', hlen', hlast'⟩ := ih hp
        exact ⟨List.cons_ne_nil _ _, by simp [hlen'], by simpa [hne'] using hlast'⟩
      · simp [hp, hm] at hr
private lemma playHistory_none_mono {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} {r r' : ℕ} (hr : playHistory ω k σ₁ σ₂ u r = none) (hle : r ≤ r') :
    playHistory ω k σ₁ σ₂ u r' = none := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction t with | zero => exact hr | succ t ih =>
    rw [← Nat.add_assoc, playHistory_succ, ih (Nat.le_add_right r t)]
private lemma playHistory_succ_none_of_empty {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} {r : ℕ} {h : List (List ℕ)} (hr : playHistory ω k σ₁ σ₂ u r = some h)
    (he : jumpDescendantsFinset ω k h.head! = ∅) :
    playHistory ω k σ₁ σ₂ u (r + 1) = none := by simp [playHistory_succ, hr, he]

/-- P1 cannot move at round $r$ (`Even r`). -/
def p1StuckAt (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) (r : ℕ) : Prop :=
  Even r ∧ ∃ h, playHistory ω k σ₁ σ₂ u r = some h ∧ jumpDescendantsFinset ω k h.head! = ∅
/-- P2 cannot move at round $r$ (`Odd r`). -/
def p2StuckAt (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) (r : ℕ) : Prop :=
  Odd r ∧ ∃ h, playHistory ω k σ₁ σ₂ u r = some h ∧ jumpDescendantsFinset ω k h.head! = ∅
/-- P1 wins the normal play from $u$ under $(\sigma_1, \sigma_2)$. -/
def p1NormalWinsPlay (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) : Prop :=
  ∃ r, p2StuckAt ω k σ₁ σ₂ u r
/-- P2 wins the normal play from $u$ under $(\sigma_1, \sigma_2)$. -/
def p2NormalWinsPlay (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) : Prop :=
  ∃ r, p1StuckAt ω k σ₁ σ₂ u r
/-- P1 wins the misère play from $u$ under $(\sigma_1, \sigma_2)$. -/
def p1MisereWinsPlay (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) : Prop :=
  ∃ r, p1StuckAt ω k σ₁ σ₂ u r
/-- P2 wins the misère play from $u$ under $(\sigma_1, \sigma_2)$. -/
def p2MisereWinsPlay (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) : Prop :=
  ∃ r, p2StuckAt ω k σ₁ σ₂ u r
/-- Set $\NW_k$ of P1-winning vertices in the $k$-jump normal game. -/
def normalWin (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧
    ∀ σ₂, IsValidJumpStrategy ω k σ₂ → p1NormalWinsPlay ω k σ₁ σ₂ u}
/-- Set $\NL_k$ of P2-winning vertices in the $k$-jump normal game. -/
def normalLose (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧
    ∀ σ₁, IsValidJumpStrategy ω k σ₁ → p2NormalWinsPlay ω k σ₁ σ₂ u}
/-- Set $\ND_k$ of draw vertices in the $k$-jump normal game. -/
def normalDraw (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | u ∉ normalWin ω k ∧ u ∉ normalLose ω k}
/-- Set $\NW_k^{(n)}$ of vertices where P1 forces a normal win in $< n$ rounds. -/
def normalWinIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧
    ∀ σ₂, IsValidJumpStrategy ω k σ₂ → ∃ r < n, p2StuckAt ω k σ₁ σ₂ u r}
/-- Set $\NL_k^{(n)}$ of vertices where P2 forces a normal win in $< n$ rounds. -/
def normalLoseIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧
    ∀ σ₁, IsValidJumpStrategy ω k σ₁ → ∃ r < n, p1StuckAt ω k σ₁ σ₂ u r}
/-- Set $\ND_k^{(n)}$ of vertices where the normal game can last $\ge n$ rounds. -/
def normalDrawIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | u ∉ normalWinIn ω k n ∧ u ∉ normalLoseIn ω k n}
/-- Set $\MW_k$ of P1-winning vertices in the $k$-jump misère game. -/
def misereWin (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧
    ∀ σ₂, IsValidJumpStrategy ω k σ₂ → p1MisereWinsPlay ω k σ₁ σ₂ u}
/-- Set $\ML_k$ of P2-winning vertices in the $k$-jump misère game. -/
def misereLose (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧
    ∀ σ₁, IsValidJumpStrategy ω k σ₁ → p2MisereWinsPlay ω k σ₁ σ₂ u}
/-- Set $\MD_k$ of draw vertices in the $k$-jump misère game. -/
def misereDraw (ω : List ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {u | u ∉ misereWin ω k ∧ u ∉ misereLose ω k}
/-- Set $\MW_k^{(n)}$ of vertices where P1 forces a misère win in $< n$ rounds. -/
def misereWinIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧
    ∀ σ₂, IsValidJumpStrategy ω k σ₂ → ∃ r < n, p1StuckAt ω k σ₁ σ₂ u r}
/-- Set $\ML_k^{(n)}$ of vertices where P2 forces a misère win in $< n$ rounds. -/
def misereLoseIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧
    ∀ σ₁, IsValidJumpStrategy ω k σ₁ → ∃ r < n, p2StuckAt ω k σ₁ σ₂ u r}
/-- Set $\MD_k^{(n)}$ of vertices where the misère game can last $\ge n$ rounds. -/
def misereDrawIn (ω : List ℕ → ℕ) (k n : ℕ) : Set (List ℕ) :=
  {u | u ∉ misereWinIn ω k n ∧ u ∉ misereLoseIn ω k n}
@[simp, grind =] theorem mem_normalDraw_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ normalDraw ω k ↔ u ∉ normalWin ω k ∧ u ∉ normalLose ω k := Iff.rfl
@[simp, grind =] theorem mem_normalDrawIn_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ normalDrawIn ω k n ↔ u ∉ normalWinIn ω k n ∧ u ∉ normalLoseIn ω k n := Iff.rfl
@[simp, grind =] theorem mem_misereDraw_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ misereDraw ω k ↔ u ∉ misereWin ω k ∧ u ∉ misereLose ω k := Iff.rfl
@[simp, grind =] theorem mem_misereDrawIn_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ misereDrawIn ω k n ↔ u ∉ misereWinIn ω k n ∧ u ∉ misereLoseIn ω k n := Iff.rfl

private lemma not_p1StuckAt_and_p2StuckAt {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} {r₁ r₂ : ℕ} (h1 : p1StuckAt ω k σ₁ σ₂ u r₁) (h2 : p2StuckAt ω k σ₁ σ₂ u r₂) :
    False := by
  rcases h1 with ⟨heven, _, hs₁, hem₁⟩; rcases h2 with ⟨hodd, _, hs₂, hem₂⟩
  have huniq : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd ((playHistory_none_mono (playHistory_succ_none_of_empty hs₁ hem₁) hlt).symm.trans
        hs₂) (Option.some_ne_none _).symm
    · rfl
    · exact absurd ((playHistory_none_mono (playHistory_succ_none_of_empty hs₂ hem₂) hgt).symm.trans
        hs₁) (Option.some_ne_none _).symm
  exact Nat.not_odd_iff_even.mpr (huniq ▸ heven) hodd

/-- Bounded-round win and loss sets in the normal game are disjoint. -/
theorem normalWinIn_disjoint_normalLoseIn (ω : List ℕ → ℕ) (k m n : ℕ) :
    Disjoint (normalWinIn ω k m) (normalLoseIn ω k n) :=
  Set.disjoint_left.mpr fun _ ⟨_, hσ₁, hw⟩ ⟨_, hσ₂, hl⟩ ↦
    let ⟨_, _, h2⟩ := hw _ hσ₂; let ⟨_, _, h1⟩ := hl _ hσ₁; not_p1StuckAt_and_p2StuckAt h1 h2
/-- Normal win and loss sets are disjoint. -/
theorem normalWin_disjoint_normalLose (ω : List ℕ → ℕ) (k : ℕ) :
    Disjoint (normalWin ω k) (normalLose ω k) :=
  Set.disjoint_left.mpr fun _ ⟨_, hσ₁, hw⟩ ⟨_, hσ₂, hl⟩ ↦
    let ⟨_, h2⟩ := hw _ hσ₂; let ⟨_, h1⟩ := hl _ hσ₁; not_p1StuckAt_and_p2StuckAt h1 h2
/-- Bounded-round win and loss sets in the misère game are disjoint. -/
theorem misereWinIn_disjoint_misereLoseIn (ω : List ℕ → ℕ) (k m n : ℕ) :
    Disjoint (misereWinIn ω k m) (misereLoseIn ω k n) :=
  Set.disjoint_left.mpr fun _ ⟨_, hσ₁, hw⟩ ⟨_, hσ₂, hl⟩ ↦
    let ⟨_, _, h1⟩ := hw _ hσ₂; let ⟨_, _, h2⟩ := hl _ hσ₁; not_p1StuckAt_and_p2StuckAt h1 h2
/-- Misère win and loss sets are disjoint. -/
theorem misereWin_disjoint_misereLose (ω : List ℕ → ℕ) (k : ℕ) :
    Disjoint (misereWin ω k) (misereLose ω k) :=
  Set.disjoint_left.mpr fun _ ⟨_, hσ₁, hw⟩ ⟨_, hσ₂, hl⟩ ↦
    let ⟨_, h1⟩ := hw _ hσ₂; let ⟨_, h2⟩ := hl _ hσ₁; not_p1StuckAt_and_p2StuckAt h1 h2
theorem normalWinIn_mono {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    normalWinIn ω k m ⊆ normalWinIn ω k n := fun _ ⟨σ₁, hσ₁, h⟩ ↦
  ⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, hr, hs⟩ := h σ₂ hσ₂; ⟨r, lt_of_lt_of_le hr hmn, hs⟩⟩
theorem normalLoseIn_mono {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    normalLoseIn ω k m ⊆ normalLoseIn ω k n := fun _ ⟨σ₂, hσ₂, h⟩ ↦
  ⟨σ₂, hσ₂, fun σ₁ hσ₁ ↦ let ⟨r, hr, hs⟩ := h σ₁ hσ₁; ⟨r, lt_of_lt_of_le hr hmn, hs⟩⟩
theorem normalDrawIn_antitone {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    normalDrawIn ω k n ⊆ normalDrawIn ω k m := fun _ ⟨hnw, hnl⟩ ↦
  ⟨fun h ↦ hnw (normalWinIn_mono hmn h), fun h ↦ hnl (normalLoseIn_mono hmn h)⟩
theorem misereWinIn_mono {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    misereWinIn ω k m ⊆ misereWinIn ω k n := fun _ ⟨σ₁, hσ₁, h⟩ ↦
  ⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, hr, hs⟩ := h σ₂ hσ₂; ⟨r, lt_of_lt_of_le hr hmn, hs⟩⟩
theorem misereLoseIn_mono {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    misereLoseIn ω k m ⊆ misereLoseIn ω k n := fun _ ⟨σ₂, hσ₂, h⟩ ↦
  ⟨σ₂, hσ₂, fun σ₁ hσ₁ ↦ let ⟨r, hr, hs⟩ := h σ₁ hσ₁; ⟨r, lt_of_lt_of_le hr hmn, hs⟩⟩
theorem misereDrawIn_antitone {ω : List ℕ → ℕ} {k m n : ℕ} (hmn : m ≤ n) :
    misereDrawIn ω k n ⊆ misereDrawIn ω k m := fun _ ⟨hnw, hnl⟩ ↦
  ⟨fun h ↦ hnw (misereWinIn_mono hmn h), fun h ↦ hnl (misereLoseIn_mono hmn h)⟩
theorem normalWinIn_subset_normalWin (ω : List ℕ → ℕ) (k n : ℕ) :
    normalWinIn ω k n ⊆ normalWin ω k := fun _ ⟨σ₁, hσ₁, h⟩ ↦
  ⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, _, hs⟩ := h σ₂ hσ₂; ⟨r, hs⟩⟩
theorem normalLoseIn_subset_normalLose (ω : List ℕ → ℕ) (k n : ℕ) :
    normalLoseIn ω k n ⊆ normalLose ω k := fun _ ⟨σ₂, hσ₂, h⟩ ↦
  ⟨σ₂, hσ₂, fun σ₁ hσ₁ ↦ let ⟨r, _, hs⟩ := h σ₁ hσ₁; ⟨r, hs⟩⟩
theorem misereWinIn_subset_misereWin (ω : List ℕ → ℕ) (k n : ℕ) :
    misereWinIn ω k n ⊆ misereWin ω k := fun _ ⟨σ₁, hσ₁, h⟩ ↦
  ⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, _, hs⟩ := h σ₂ hσ₂; ⟨r, hs⟩⟩
theorem misereLoseIn_subset_misereLose (ω : List ℕ → ℕ) (k n : ℕ) :
    misereLoseIn ω k n ⊆ misereLose ω k := fun _ ⟨σ₂, hσ₂, h⟩ ↦
  ⟨σ₂, hσ₂, fun σ₁ hσ₁ ↦ let ⟨r, _, hs⟩ := h σ₁ hσ₁; ⟨r, hs⟩⟩
@[simp] theorem normalWinIn_zero (ω : List ℕ → ℕ) (k : ℕ) : normalWinIn ω k 0 = ∅ := by
  ext; simp [normalWinIn]
@[simp] theorem normalLoseIn_zero (ω : List ℕ → ℕ) (k : ℕ) : normalLoseIn ω k 0 = ∅ := by
  ext; simp [normalLoseIn]
@[simp] theorem misereWinIn_zero (ω : List ℕ → ℕ) (k : ℕ) : misereWinIn ω k 0 = ∅ := by
  ext; simp [misereWinIn]
@[simp] theorem misereLoseIn_zero (ω : List ℕ → ℕ) (k : ℕ) : misereLoseIn ω k 0 = ∅ := by
  ext; simp [misereLoseIn]
private lemma empty_of_stuck_lt_one {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy} {u : List ℕ}
    (h : ∃ r < 1, p1StuckAt ω k σ₁ σ₂ u r) : jumpDescendantsFinset ω k u = ∅ := by
  obtain ⟨r, hr, _, p, hp, hem⟩ := h; obtain rfl : r = 0 := by omega
  simp only [playHistory_zero, Option.some.injEq] at hp; simpa [← hp] using hem
@[simp] theorem normalWinIn_one (ω : List ℕ → ℕ) (k : ℕ) : normalWinIn ω k 1 = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, _, h⟩
  obtain ⟨r, hr, ⟨t, _⟩, _⟩ := h _ (isValidJumpStrategy_canonical ω k); omega
theorem normalLoseIn_one_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ normalLoseIn ω k 1 ↔ jumpDescendantsFinset ω k u = ∅ :=
  ⟨fun ⟨_, _, h⟩ ↦ empty_of_stuck_lt_one (h _ (isValidJumpStrategy_canonical ω k)),
    fun hem ↦ ⟨canonicalJumpStrategy ω k, isValidJumpStrategy_canonical ω k,
      fun _ _ ↦ ⟨0, Nat.zero_lt_one, by simp, [u], rfl, hem⟩⟩⟩
theorem normalLoseIn_one_iff_eq_zero {k : ℕ} (hk : 1 ≤ k) (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ normalLoseIn ω k 1 ↔ ω u = 0 := by
  rw [normalLoseIn_one_iff, jumpDescendantsFinset_eq_empty_iff hk]
theorem misereWinIn_one_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ misereWinIn ω k 1 ↔ jumpDescendantsFinset ω k u = ∅ :=
  ⟨fun ⟨_, _, h⟩ ↦ empty_of_stuck_lt_one (h _ (isValidJumpStrategy_canonical ω k)),
    fun hem ↦ ⟨canonicalJumpStrategy ω k, isValidJumpStrategy_canonical ω k,
      fun _ _ ↦ ⟨0, Nat.zero_lt_one, by simp, [u], rfl, hem⟩⟩⟩
theorem misereWinIn_one_iff_eq_zero {k : ℕ} (hk : 1 ≤ k) (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ misereWinIn ω k 1 ↔ ω u = 0 := by
  rw [misereWinIn_one_iff, jumpDescendantsFinset_eq_empty_iff hk]
@[simp] theorem misereLoseIn_one (ω : List ℕ → ℕ) (k : ℕ) : misereLoseIn ω k 1 = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, _, h⟩
  obtain ⟨r, hr, ⟨t, _⟩, _⟩ := h _ (isValidJumpStrategy_canonical ω k); omega

/-! #### Unified strategy coupling, recursions, and compactness -/

private def p1Forces (ω : List ℕ → ℕ) (k : ℕ) (P B : ℕ → Prop) (u : List ℕ) : Prop :=
  ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧ ∀ σ₂, IsValidJumpStrategy ω k σ₂ →
    ∃ r, B r ∧ P r ∧ ∃ h, playHistory ω k σ₁ σ₂ u r = some h ∧ jumpDescendantsFinset ω k h.head! = ∅
private def p2Forces (ω : List ℕ → ℕ) (k : ℕ) (P B : ℕ → Prop) (u : List ℕ) : Prop :=
  ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧ ∀ σ₁, IsValidJumpStrategy ω k σ₁ →
    ∃ r, B r ∧ P r ∧ ∃ h, playHistory ω k σ₁ σ₂ u r = some h ∧ jumpDescendantsFinset ω k h.head! = ∅
private lemma playHistory_suffix_map {ω : List ℕ → ℕ} {k m : ℕ} {σ₁ σ₂ τ₁ τ₂ : JumpStrategy}
    {u v : List ℕ} {h : List (List ℕ)} (hm : playHistory ω k σ₁ σ₂ u (m + 1) = some (v :: h))
    (hstep : ∀ s p, playHistory ω k τ₁ τ₂ v s = some p →
      (if Even (m + 1 + s) then σ₁ (p ++ h) else σ₂ (p ++ h)) =
        (if Even s then τ₁ p else τ₂ p)) :
    ∀ s, playHistory ω k σ₁ σ₂ u (m + 1 + s) =
      (playHistory ω k τ₁ τ₂ v s).map (· ++ h) := fun s ↦ by
  induction s with | zero => exact hm | succ s ih =>
    rw [← Nat.add_assoc, playHistory_succ, ih, playHistory_succ]
    cases hs : playHistory ω k τ₁ τ₂ v s with | none => rfl | some p =>
      obtain ⟨hp_ne, _, _⟩ := playHistory_length_and_last hs
      simp only [Option.map_some, list_append_head! hp_ne, hstep s p hs]
      split_ifs <;> simp
private lemma isValidJumpStrategy_appendTail {ω : List ℕ → ℕ} {k : ℕ} {σ : JumpStrategy}
    (hσ : IsValidJumpStrategy ω k σ) (h : List (List ℕ)) :
    IsValidJumpStrategy ω k (fun p ↦ σ (p ++ h)) := fun p hp hne ↦ by
  have hh := list_append_head! hp (h := h)
  rw [← hh]; exact hσ (p ++ h) (List.append_ne_nil_of_left_ne_nil hp h) (hh ▸ hne)
private noncomputable def graftP2Strategy (ω : List ℕ → ℕ) (k m : ℕ)
    (σ₂ : JumpStrategy) (τ₁ : List ℕ → JumpStrategy) : JumpStrategy := fun g ↦
  if g.length < m + 1 then σ₂ g
  else if m + 2 ≤ g.length then τ₁ ((g.take (g.length - (m + 1))).getLast?.getD [])
    (g.take (g.length - (m + 1)))
  else canonicalJumpStrategy ω k g
private lemma isValidJumpStrategy_graftP2 {ω : List ℕ → ℕ} {k m : ℕ} {σ₂ : JumpStrategy}
    {τ₁ : List ℕ → JumpStrategy} (hσ₂ : IsValidJumpStrategy ω k σ₂)
    (hτ₁ : ∀ v, IsValidJumpStrategy ω k (τ₁ v)) :
    IsValidJumpStrategy ω k (graftP2Strategy ω k m σ₂ τ₁) := fun g hg hne ↦ by
  dsimp [graftP2Strategy]; split_ifs with hlt hge
  · exact hσ₂ g hg hne
  · have hh : (g.take (g.length - (m + 1))).head! = g.head! := by
      cases g with | nil => exact (hg rfl).elim | cons _ xs =>
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero
          (show (List.cons _ xs).length - (m + 1) ≠ 0 by simp at hge ⊢; omega)
        rw [ht, List.take_succ_cons]; rfl
    rw [← hh]; exact hτ₁ _ _ (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (hh ▸ hne)
  · exact isValidJumpStrategy_canonical ω k g hg hne
private lemma playHistory_graftP2_prefix {ω : List ℕ → ℕ} {k m : ℕ} {σ₁ σ₂ : JumpStrategy}
    {τ₁ : List ℕ → JumpStrategy} {u : List ℕ} :
    ∀ r ≤ m, playHistory ω k σ₁ (graftP2Strategy ω k m σ₂ τ₁) u r =
      playHistory ω k σ₁ σ₂ u r := fun r hr ↦ by
  induction r with | zero => rfl | succ r ih =>
    rw [playHistory_succ, playHistory_succ, ih (Nat.le_of_succ_le hr)]
    cases hp : playHistory ω k σ₁ σ₂ u r with | none => rfl | some h =>
      obtain ⟨_, hl, _⟩ := playHistory_length_and_last hp
      simp [graftP2Strategy, show h.length < m + 1 by omega]
private lemma playHistory_graftP2_tail {ω : List ℕ → ℕ} {k m : ℕ} {σ₁ σ₂ : JumpStrategy}
    {τ₁ : List ℕ → JumpStrategy} {u : List ℕ} {h : List (List ℕ)} (hm_even : Even m)
    (hm_play : playHistory ω k σ₁ σ₂ u m = some h)
    (hv_mem : σ₁ h ∈ jumpDescendantsFinset ω k h.head!) :
    ∀ s, playHistory ω k σ₁ (graftP2Strategy ω k m σ₂ τ₁) u (m + 1 + s) =
      (playHistory ω k (τ₁ (σ₁ h)) (fun p ↦ σ₁ (p ++ h)) (σ₁ h) s).map (· ++ h) := by
  have hm_eq := (playHistory_graftP2_prefix (ω := ω) (k := k) (m := m) (σ₁ := σ₁) (σ₂ := σ₂)
    (τ₁ := τ₁) (u := u) m le_rfl).trans hm_play
  obtain ⟨_, hlen_h, _⟩ := playHistory_length_and_last hm_play
  refine playHistory_suffix_map (by simp [playHistory_succ, hm_eq, hm_even, hv_mem]) fun s p hp ↦ ?_
  obtain ⟨hp_ne, _, hp_last⟩ := playHistory_length_and_last hp
  have hpar : Even (m + 1 + s) ↔ Odd s := by
    rcases hm_even with ⟨t, ht⟩; rw [ht]; simp only [Nat.even_iff, Nat.odd_iff]; omega
  by_cases hs : Even s
  · simp only [hpar.not.mpr (Nat.not_odd_iff_even.mpr hs), ↓reduceIte, hs]; dsimp [graftP2Strategy]
    split_ifs with hlt hge
    · rw [List.length_append, hlen_h] at hlt; omega
    · rw [show (p ++ h).length - (m + 1) = p.length by rw [List.length_append, hlen_h]; omega,
        List.take_left, List.getLast?_eq_some_getLast hp_ne]; simp [hp_last]
    · exfalso; apply hge; rw [List.length_append, hlen_h]; omega
  · simp [hs, hpar.mpr (Nat.not_even_iff_odd.mp hs)]
private noncomputable def prependedP1Strategy (ω : List ℕ → ℕ) (k : ℕ) (u v : List ℕ)
    (τ₂ : JumpStrategy) : JumpStrategy := fun g ↦
  if g = [u] then v else if 2 ≤ g.length then τ₂ g.dropLast else canonicalJumpStrategy ω k g
private lemma isValidJumpStrategy_prependedP1 {ω : List ℕ → ℕ} {k : ℕ} {u v : List ℕ}
    {τ₂ : JumpStrategy} (hv : v ∈ jumpDescendantsFinset ω k u)
    (hτ₂ : IsValidJumpStrategy ω k τ₂) :
    IsValidJumpStrategy ω k (prependedP1Strategy ω k u v τ₂) := fun g hg hne ↦ by
  dsimp [prependedP1Strategy]; split_ifs with heq hge
  · subst heq; exact hv
  · rw [← dropLast_head! hge]; exact hτ₂ _
      (List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)) (dropLast_head! hge ▸ hne)
  · exact isValidJumpStrategy_canonical ω k g hg hne
private lemma playHistory_prependedP1 {ω : List ℕ → ℕ} {k : ℕ} {u v : List ℕ}
    {σ₂ τ₂ : JumpStrategy} (hv : v ∈ jumpDescendantsFinset ω k u) :
    ∀ s, playHistory ω k (prependedP1Strategy ω k u v τ₂) σ₂ u (s + 1) =
      (playHistory ω k (fun p ↦ σ₂ (p ++ [u])) τ₂ v s).map (· ++ [u]) := fun s ↦ by
  rw [Nat.add_comm s 1]; refine playHistory_suffix_map
    (by simp [playHistory_succ, prependedP1Strategy, hv]) (fun t p hp ↦ ?_) s
  obtain ⟨_, hp_len, _⟩ := playHistory_length_and_last hp
  have hpar : Even (1 + t) ↔ Odd t := by rw [Nat.add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
  by_cases ht : Even t
  · simp [ht, hpar.not.mpr (Nat.not_odd_iff_even.mpr ht)]
  · simp only [ht, ↓reduceIte, hpar.mpr (Nat.not_even_iff_odd.mp ht)]; dsimp [prependedP1Strategy]
    split_ifs with heq hge
    · have := congrArg List.length heq; simp [hp_len] at this
    · simp
    · exfalso; apply hge; simp [hp_len]
private lemma forces_zero_of_empty {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy} {u : List ℕ}
    {P B : ℕ → Prop} (hem : jumpDescendantsFinset ω k u = ∅)
    (h : ∃ r, B r ∧ P r ∧ ∃ g, playHistory ω k σ₁ σ₂ u r = some g ∧
      jumpDescendantsFinset ω k g.head! = ∅) : P 0 := by
  obtain ⟨r₀, _, hPr₀, g₀, hg₀, _⟩ := h; cases r₀ with | zero => exact hPr₀ | succ r =>
    exact absurd ((playHistory_none_mono (playHistory_succ_none_of_empty
      (playHistory_zero ω k σ₁ σ₂ u) hem) (Nat.le_add_left 1 r)).symm.trans hg₀)
      (Option.some_ne_none _).symm
private lemma playHistory_map_head!_eq {ω : List ℕ → ℕ} {k : ℕ} {σ₁ σ₂ : JumpStrategy}
    {v : List ℕ} {h : List (List ℕ)} {s : ℕ} {g : List (List ℕ)}
    (hs : (playHistory ω k σ₁ σ₂ v s).map (· ++ h) = some g) :
    ∃ p, playHistory ω k σ₁ σ₂ v s = some p ∧ p ++ h = g ∧ p.head! = g.head! := by
  cases hp : playHistory ω k σ₁ σ₂ v s with | none => simp [hp] at hs | some p =>
    simp only [hp, Option.map_some, Option.some.injEq] at hs
    obtain ⟨hp_ne, _, _⟩ := playHistory_length_and_last hp
    exact ⟨p, rfl, hs, by rw [← hs, list_append_head! hp_ne]⟩
private lemma p1Forces_from_history {ω : List ℕ → ℕ} {k m : ℕ} {P B B' : ℕ → Prop}
    {σ₁ σ₂ : JumpStrategy} {u : List ℕ} {h : List (List ℕ)}
    (hσ₁ : IsValidJumpStrategy ω k σ₁) (hσ₂ : IsValidJumpStrategy ω k σ₂)
    (hm_even : Even m) (hm_play : playHistory ω k σ₁ σ₂ u m = some h)
    (hne_h : (jumpDescendantsFinset ω k h.head!).Nonempty) (hB_shift : ∀ s, B (m + 1 + s) → B' s) :
    (∀ σ₂', IsValidJumpStrategy ω k σ₂' → ∃ r, B r ∧ P r ∧ ∃ g,
      playHistory ω k σ₁ σ₂' u r = some g ∧ jumpDescendantsFinset ω k g.head! = ∅) →
      p2Forces ω k (fun s ↦ P (m + 1 + s)) B' (σ₁ h) := fun hw ↦ by
  obtain ⟨_, hlen, _⟩ := playHistory_length_and_last hm_play
  refine ⟨fun p ↦ σ₁ (p ++ h), isValidJumpStrategy_appendTail hσ₁ h, fun τ₁ hτ₁ ↦ ?_⟩
  obtain ⟨r₀, hBr₀, hPr₀, g₀, hg₀, hem₀⟩ := hw _ (isValidJumpStrategy_graftP2 hσ₂ (fun _ ↦ hτ₁))
  have hr₀_ge : m + 1 ≤ r₀ := by
    by_contra hlt; have hle : r₀ ≤ m := by omega
    have heq' := (playHistory_graftP2_prefix (ω := ω) (k := k) (m := m) (σ₁ := σ₁) (σ₂ := σ₂)
      (τ₁ := fun _ ↦ τ₁) (u := u) r₀ hle).symm.trans hg₀
    rcases eq_or_lt_of_le hle with rfl | hlt_m
    · rw [hm_play, Option.some.injEq] at heq'; subst heq'; exact hne_h.ne_empty hem₀
    · exact absurd ((playHistory_none_mono (playHistory_succ_none_of_empty heq' hem₀)
        hlt_m).symm.trans hm_play) (Option.some_ne_none _).symm
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr₀_ge
  obtain ⟨p, hp, _, hhd⟩ := playHistory_map_head!_eq ((playHistory_graftP2_tail (τ₁ := fun _ ↦ τ₁)
    hm_even hm_play (hσ₁ h (List.ne_nil_of_length_pos (by omega)) hne_h) s).symm.trans hg₀)
  exact ⟨s, hB_shift s hBr₀, hPr₀, p, hp, hhd.symm ▸ hem₀⟩
private lemma p1Forces_step {ω : List ℕ → ℕ} {k : ℕ} {P B B' : ℕ → Prop} {u : List ℕ}
    (hB0 : B 0) (hB_succ : ∀ s, B (s + 1) ↔ B' s) :
    p1Forces ω k P B u ↔ (P 0 ∧ jumpDescendantsFinset ω k u = ∅) ∨
      ∃ v ∈ jumpDescendantsFinset ω k u, p2Forces ω k (fun s ↦ P (s + 1)) B' v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ₁, hσ₁, hw⟩; by_cases hem : jumpDescendantsFinset ω k u = ∅
    · exact Or.inl ⟨forces_zero_of_empty hem (hw _ (isValidJumpStrategy_canonical ω k)), hem⟩
    · have hne := Finset.nonempty_iff_ne_empty.mpr hem
      have hres := p1Forces_from_history (ω := ω) (k := k) (m := 0) (P := P) (B := B) (B' := B')
        hσ₁ (isValidJumpStrategy_canonical ω k) (by simp) (playHistory_zero _ _ _ _ _) hne
        (fun s hs ↦ (hB_succ s).mp (by simpa [Nat.add_comm] using hs)) hw
      exact Or.inr ⟨σ₁ [u], hσ₁ [u] (by simp) hne, by simpa [Nat.add_comm] using hres⟩
  · rintro (⟨hP0, hem⟩ | ⟨v, hv, τ₂, hτ₂, hl⟩)
    · exact ⟨canonicalJumpStrategy ω k, isValidJumpStrategy_canonical ω k,
        fun _ _ ↦ ⟨0, hB0, hP0, [u], rfl, hem⟩⟩
    · refine ⟨prependedP1Strategy ω k u v τ₂, isValidJumpStrategy_prependedP1 hv hτ₂,
        fun σ₂ hσ₂ ↦ ?_⟩
      obtain ⟨s, hBs, hPs, p, hp, hem_p⟩ := hl _ (isValidJumpStrategy_appendTail hσ₂ [u])
      obtain ⟨hp_ne, _, _⟩ := playHistory_length_and_last hp
      exact ⟨s + 1, (hB_succ s).mpr hBs, hPs, p ++ [u],
        (playHistory_prependedP1 hv s).trans (by simp [hp]), (list_append_head! hp_ne).symm ▸ hem_p⟩
private lemma p2Forces_step {ω : List ℕ → ℕ} {k : ℕ} {P B B' : ℕ → Prop} {u : List ℕ}
    (hB0 : B 0) (hB_succ : ∀ s, B (s + 1) ↔ B' s) :
    p2Forces ω k P B u ↔ (jumpDescendantsFinset ω k u = ∅ → P 0) ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, p1Forces ω k (fun s ↦ P (s + 1)) B' v := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨σ₂, hσ₂, hl⟩
    refine ⟨fun hem ↦ forces_zero_of_empty hem (hl _ (isValidJumpStrategy_canonical ω k)),
      fun v hv ↦ ⟨fun p ↦ σ₂ (p ++ [u]), isValidJumpStrategy_appendTail hσ₂ [u], fun τ₂ hτ₂ ↦ ?_⟩⟩
    obtain ⟨r₀, hBr₀, hPr₀, g₀, hg₀, hem₀⟩ :=
      hl (prependedP1Strategy ω k u v τ₂) (isValidJumpStrategy_prependedP1 hv hτ₂)
    cases r₀ with
    | zero => simp only [playHistory_zero, Option.some.injEq] at hg₀; subst hg₀
              exact absurd hv (by rw [show jumpDescendantsFinset ω k u = ∅ from hem₀]; simp)
    | succ s =>
      obtain ⟨p, hp, _, hhd⟩ :=
        playHistory_map_head!_eq ((playHistory_prependedP1 hv s).symm.trans hg₀)
      exact ⟨s, (hB_succ s).mp hBr₀, hPr₀, p, hp, hhd.symm ▸ hem₀⟩
  · rintro ⟨h0, h⟩
    let τ₁ : List ℕ → JumpStrategy := fun v ↦
      if hv : v ∈ jumpDescendantsFinset ω k u then (h v hv).choose else canonicalJumpStrategy ω k
    have hτ₁ : ∀ v, IsValidJumpStrategy ω k (τ₁ v) := fun v ↦ by
      dsimp [τ₁]; split_ifs with hv
      · exact (h v hv).choose_spec.1
      · exact isValidJumpStrategy_canonical ω k
    refine ⟨graftP2Strategy ω k 0 (canonicalJumpStrategy ω k) τ₁,
      isValidJumpStrategy_graftP2 (isValidJumpStrategy_canonical ω k) hτ₁, fun σ₁ hσ₁ ↦ ?_⟩
    by_cases hem : jumpDescendantsFinset ω k u = ∅
    · exact ⟨0, hB0, h0 hem, [u], rfl, hem⟩
    · have hv : σ₁ [u] ∈ jumpDescendantsFinset ω k u :=
        hσ₁ [u] (by simp) (Finset.nonempty_iff_ne_empty.mpr hem)
      obtain ⟨s, hBs, hPs, p, hp, hem_p⟩ :=
        (h (σ₁ [u]) hv).choose_spec.2 _ (isValidJumpStrategy_appendTail hσ₁ [u])
      obtain ⟨hp_ne, _, _⟩ := playHistory_length_and_last hp
      have hcoup := playHistory_graftP2_tail (m := 0) (σ₂ := canonicalJumpStrategy ω k)
        (τ₁ := τ₁) (⟨0, rfl⟩ : Even 0) rfl hv s
      rw [show 0 + 1 + s = s + 1 by omega, show τ₁ (σ₁ [u]) = (h (σ₁ [u]) hv).choose by
        simp [τ₁, hv], hp, Option.map_some] at hcoup
      exact ⟨s + 1, (hB_succ s).mpr hBs, hPs, p ++ [u], hcoup,
        (list_append_head! hp_ne).symm ▸ hem_p⟩
private lemma odd_add_one_eq_even : (fun s ↦ Odd (s + 1)) = Even := by
  ext s; rw [Nat.odd_add_one, Nat.not_odd_iff_even]
private lemma even_add_one_eq_odd : (fun s ↦ Even (s + 1)) = Odd := by
  ext s; rw [Nat.even_add_one, Nat.not_even_iff_odd]
private lemma p1Forces_true_step {ω : List ℕ → ℕ} {k : ℕ} {P : ℕ → Prop} {u : List ℕ} :
    p1Forces ω k P (fun _ ↦ True) u ↔ (P 0 ∧ jumpDescendantsFinset ω k u = ∅) ∨
      ∃ v ∈ jumpDescendantsFinset ω k u, p2Forces ω k (fun s ↦ P (s + 1)) (fun _ ↦ True) v :=
  p1Forces_step trivial fun _ ↦ Iff.rfl
private lemma p2Forces_true_step {ω : List ℕ → ℕ} {k : ℕ} {P : ℕ → Prop} {u : List ℕ} :
    p2Forces ω k P (fun _ ↦ True) u ↔ (jumpDescendantsFinset ω k u = ∅ → P 0) ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, p1Forces ω k (fun s ↦ P (s + 1)) (fun _ ↦ True) v :=
  p2Forces_step trivial fun _ ↦ Iff.rfl
private lemma p1Forces_lt_step {ω : List ℕ → ℕ} {k n : ℕ} {P : ℕ → Prop} {u : List ℕ} :
    p1Forces ω k P (· < n + 1) u ↔ (P 0 ∧ jumpDescendantsFinset ω k u = ∅) ∨
      ∃ v ∈ jumpDescendantsFinset ω k u, p2Forces ω k (fun s ↦ P (s + 1)) (· < n) v :=
  p1Forces_step (Nat.zero_lt_succ n) fun _ ↦ Nat.succ_lt_succ_iff
private lemma p2Forces_lt_step {ω : List ℕ → ℕ} {k n : ℕ} {P : ℕ → Prop} {u : List ℕ} :
    p2Forces ω k P (· < n + 1) u ↔ (jumpDescendantsFinset ω k u = ∅ → P 0) ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, p1Forces ω k (fun s ↦ P (s + 1)) (· < n) v :=
  p2Forces_step (Nat.zero_lt_succ n) fun _ ↦ Nat.succ_lt_succ_iff

/-- Normal-game win recursion: $u \in \NW_k$ iff $\exists v \in \Gamma_k(u)$ with $v \in \NL_k$. -/
theorem normalWin_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ normalWin ω k ↔ ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ normalLose ω k := by
  have h := p1Forces_true_step (ω := ω) (k := k) (P := Odd) (u := u); rw [odd_add_one_eq_even] at h
  simpa [normalWin, normalLose, p1NormalWinsPlay, p2NormalWinsPlay, p1StuckAt, p2StuckAt,
    p1Forces, p2Forces, Nat.not_odd_zero] using h
/-- Bounded-round normal win recursion (\eqref{nw^{(n+1)}_recursion}). -/
theorem normalWinIn_succ_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ normalWinIn ω k (n + 1) ↔ ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ normalLoseIn ω k n := by
  have h := p1Forces_lt_step (ω := ω) (k := k) (n := n) (P := Odd) (u := u)
  rw [odd_add_one_eq_even] at h
  simpa [normalWinIn, normalLoseIn, p1StuckAt, p2StuckAt, p1Forces, p2Forces,
    Nat.not_odd_zero] using h
/-- Normal-game loss recursion: $u \in \NL_k$ iff $\forall v \in \Gamma_k(u)$, $v \in \NW_k$. -/
theorem normalLose_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ normalLose ω k ↔ ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ normalWin ω k := by
  have h := p2Forces_true_step (ω := ω) (k := k) (P := Even) (u := u)
  rw [even_add_one_eq_odd] at h
  simpa [normalWin, normalLose, p1NormalWinsPlay, p2NormalWinsPlay, p1StuckAt, p2StuckAt,
    p1Forces, p2Forces] using h
/-- Bounded-round normal loss recursion (\eqref{nl^{(n+1)}_recursion}). -/
theorem normalLoseIn_succ_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ normalLoseIn ω k (n + 1) ↔ ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ normalWinIn ω k n := by
  have h := p2Forces_lt_step (ω := ω) (k := k) (n := n) (P := Even) (u := u)
  rw [even_add_one_eq_odd] at h
  simpa [normalWinIn, normalLoseIn, p1StuckAt, p2StuckAt, p1Forces, p2Forces] using h
/-- Misère-game win recursion: $u \in \MW_k$ iff $\Gamma_k(u) = \emptyset$ or
$\exists v \in \Gamma_k(u)$ with $v \in \ML_k$. -/
theorem misereWin_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ misereWin ω k ↔
      jumpDescendantsFinset ω k u = ∅ ∨ ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ misereLose ω k := by
  have h := p1Forces_true_step (ω := ω) (k := k) (P := Even) (u := u)
  rw [even_add_one_eq_odd] at h
  simpa [misereWin, misereLose, p1MisereWinsPlay, p2MisereWinsPlay, p1StuckAt, p2StuckAt,
    p1Forces, p2Forces] using h
/-- Bounded-round misère win recursion (\eqref{mw^{(n+1)}_recursion}). -/
theorem misereWinIn_succ_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ misereWinIn ω k (n + 1) ↔ jumpDescendantsFinset ω k u = ∅ ∨
      ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ misereLoseIn ω k n := by
  have h := p1Forces_lt_step (ω := ω) (k := k) (n := n) (P := Even) (u := u)
  rw [even_add_one_eq_odd] at h
  simpa [misereWinIn, misereLoseIn, p1StuckAt, p2StuckAt, p1Forces, p2Forces] using h
/-- Misère-game loss recursion: $u \in \ML_k$ iff $\Gamma_k(u)$ is nonempty and
$\forall v \in \Gamma_k(u)$, $v \in \MW_k$. -/
theorem misereLose_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    u ∈ misereLose ω k ↔ (jumpDescendantsFinset ω k u).Nonempty ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ misereWin ω k := by
  have h := p2Forces_true_step (ω := ω) (k := k) (P := Odd) (u := u); rw [odd_add_one_eq_even] at h
  simpa [misereWin, misereLose, p1MisereWinsPlay, p2MisereWinsPlay, p1StuckAt, p2StuckAt,
    p1Forces, p2Forces, Nat.not_odd_zero, Finset.nonempty_iff_ne_empty] using h
/-- Bounded-round misère loss recursion (\eqref{ml^{(n+1)}_recursion}). -/
theorem misereLoseIn_succ_iff (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    u ∈ misereLoseIn ω k (n + 1) ↔ (jumpDescendantsFinset ω k u).Nonempty ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ misereWinIn ω k n := by
  have h := p2Forces_lt_step (ω := ω) (k := k) (n := n) (P := Odd) (u := u)
  rw [odd_add_one_eq_even] at h
  simpa [misereWinIn, misereLoseIn, p1StuckAt, p2StuckAt, p1Forces, p2Forces, Nat.not_odd_zero,
    Finset.nonempty_iff_ne_empty] using h

private noncomputable def avoidTermStrategy (ω : List ℕ → ℕ) (k : ℕ)
    (W_inf : Set (List ℕ)) : JumpStrategy := fun g ↦ by
  classical exact if h : ∃ w ∈ jumpDescendantsFinset ω k g.head!, w ∈ W_inf then h.choose
    else canonicalJumpStrategy ω k g
private lemma isValidJumpStrategy_avoidTerm (ω : List ℕ → ℕ) (k : ℕ)
    (W_inf : Set (List ℕ)) : IsValidJumpStrategy ω k (avoidTermStrategy ω k W_inf) := by
  intro g hg hne; classical dsimp [avoidTermStrategy]; split_ifs with h
  · exact h.choose_spec.1
  · exact isValidJumpStrategy_canonical ω k g hg hne
private lemma avoidTermStrategy_spec {ω : List ℕ → ℕ} {k : ℕ} {W_inf : Set (List ℕ)}
    {g : List (List ℕ)} (hg : ∃ w ∈ jumpDescendantsFinset ω k g.head!, w ∈ W_inf) :
    avoidTermStrategy ω k W_inf g ∈ jumpDescendantsFinset ω k g.head! ∧
      avoidTermStrategy ω k W_inf g ∈ W_inf := by
  classical suffices h : avoidTermStrategy ω k W_inf g = hg.choose from h ▸ hg.choose_spec
  dsimp [avoidTermStrategy]; split_ifs; rfl
private lemma avoidTerm_infinite_play {ω : List ℕ → ℕ} {k : ℕ} {σ₁ : JumpStrategy}
    {W_inf L_inf : Set (List ℕ)} {u : List ℕ} (hσ₁ : IsValidJumpStrategy ω k σ₁)
    (hW_ne : ∀ x ∈ W_inf, (jumpDescendantsFinset ω k x).Nonempty)
    (hWL : ∀ m h, Even m → playHistory ω k σ₁ (avoidTermStrategy ω k W_inf) u m = some h →
      h.head! ∈ W_inf → σ₁ h ∈ L_inf)
    (hLW : ∀ y ∈ L_inf, ∃ w ∈ jumpDescendantsFinset ω k y, w ∈ W_inf) (hu : u ∈ W_inf) :
    ∀ r : ℕ, ∃ h, playHistory ω k σ₁ (avoidTermStrategy ω k W_inf) u r = some h ∧
      (jumpDescendantsFinset ω k h.head!).Nonempty := by
  classical
  let σ₂ := avoidTermStrategy ω k W_inf
  have htwo : ∀ t : ℕ, ∃ h, playHistory ω k σ₁ σ₂ u (2 * t) = some h ∧ h.head! ∈ W_inf := fun t ↦ by
    induction t with | zero => exact ⟨[u], rfl, hu⟩ | succ t ih =>
      obtain ⟨h, hh, hhW⟩ := ih; obtain ⟨_, hlen_h, _⟩ := playHistory_length_and_last hh
      have hv := hσ₁ h (List.ne_nil_of_length_pos (by omega)) (hW_ne _ hhW)
      have hodd : ¬ Even (2 * t + 1) := by rw [Nat.even_add_one, not_not]; exact ⟨t, by omega⟩
      have hstep := avoidTermStrategy_spec (ω := ω) (k := k) (W_inf := W_inf) (g := σ₁ h :: h)
        (hLW _ (hWL (2 * t) h ⟨t, by omega⟩ hh hhW))
      change σ₂ (σ₁ h :: h) ∈ jumpDescendantsFinset ω k (σ₁ h) ∧ σ₂ (σ₁ h :: h) ∈ W_inf at hstep
      exact ⟨σ₂ (σ₁ h :: h) :: σ₁ h :: h, by
        rw [Nat.mul_succ, playHistory_succ, show playHistory ω k σ₁ σ₂ u (2 * t + 1) =
          some (σ₁ h :: h) by simp [playHistory_succ, hh, hv]]; simp [hodd, hstep.1], hstep.2⟩
  intro r; rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨h, hh, hhW⟩ := htwo t; exact ⟨h, (show t + t = 2 * t by omega) ▸ hh, hW_ne _ hhW⟩
  · obtain ⟨h, hh, hhW⟩ := htwo t; obtain ⟨_, hlen_h, _⟩ := playHistory_length_and_last hh
    have hv := hσ₁ h (List.ne_nil_of_length_pos (by omega)) (hW_ne _ hhW)
    obtain ⟨w, hw, _⟩ := hLW _ (hWL (2 * t) h ⟨t, by omega⟩ hh hhW)
    exact ⟨σ₁ h :: h, by change playHistory ω k σ₁ σ₂ u (2 * t + 1) = _; simp [playHistory_succ,
      hh, hv], ⟨w, hw⟩⟩
private lemma exists_sup_bound_finset {ω : List ℕ → ℕ} {k : ℕ} {y : List ℕ}
    {S : ℕ → Set (List ℕ)} (hmono : ∀ {m n}, m ≤ n → S m ⊆ S n)
    (hcov : ∀ w ∈ jumpDescendantsFinset ω k y, ∃ n, w ∈ S n) :
    ∃ N, ∀ w ∈ jumpDescendantsFinset ω k y, w ∈ S N := by
  classical
  let f : List ℕ → ℕ :=
    fun w ↦ if hw : w ∈ jumpDescendantsFinset ω k y then (hcov w hw).choose else 0
  refine ⟨(jumpDescendantsFinset ω k y).sup f, fun w hw ↦ hmono (Finset.le_sup (f := f) hw) ?_⟩
  simp only [f, hw, ↓reduceDIte]; exact (hcov w hw).choose_spec
private lemma p1Forces_compactness {ω : List ℕ → ℕ} {k : ℕ} {P : ℕ → Prop}
    (hP_two : ∀ s, P (s + 2) ↔ P s)
    (hW_ne : ∀ x, p1Forces ω k P (fun _ ↦ True) x → x ∉ (⋃ n, {z | p1Forces ω k P (· < n) z}) →
      (jumpDescendantsFinset ω k x).Nonempty)
    (hL_fin : ∀ y, p2Forces ω k (fun s ↦ P (s + 1)) (fun _ ↦ True) y →
      (∀ w ∈ jumpDescendantsFinset ω k y, ∃ n, p1Forces ω k P (· < n) w) →
        ∃ n, p2Forces ω k (fun s ↦ P (s + 1)) (· < n) y) :
    {u | p1Forces ω k P (fun _ ↦ True) u} = ⋃ n, {u | p1Forces ω k P (· < n) u} := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion_subset fun n x ⟨σ₁, hσ₁, h⟩ ↦
    ⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, _, hP, g, hg, he⟩ := h σ₂ hσ₂; ⟨r, trivial, hP, g, hg, he⟩⟩)
  by_contra hu_not
  let W_inf := {x | p1Forces ω k P (fun _ ↦ True) x} \ ⋃ n, {x | p1Forces ω k P (· < n) x}
  let L_inf := {y | p2Forces ω k (fun s ↦ P (s + 1)) (fun _ ↦ True) y} \
    ⋃ n, {y | p2Forces ω k (fun s ↦ P (s + 1)) (· < n) y}
  let σ₂ := avoidTermStrategy ω k W_inf; have hu_copy := hu; rcases hu_copy with ⟨σ₁, hσ₁, hw⟩
  have hP_even : ∀ m, Even m → (fun s ↦ P (m + 1 + s)) = (fun s ↦ P (s + 1)) := by
    rintro m ⟨t, rfl⟩; ext s; rw [show t + t + 1 + s = s + 1 + 2 * t by omega]
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, hP_two]; exact ih
  have hWL : ∀ m h, Even m → playHistory ω k σ₁ σ₂ u m = some h →
      h.head! ∈ W_inf → σ₁ h ∈ L_inf := fun m h hm_even hm_play hhW ↦ by
    have hwin := p1Forces_from_history (ω := ω) (k := k) (m := m) (P := P) (B := fun _ ↦ True)
      (B' := fun _ ↦ True) hσ₁ (isValidJumpStrategy_avoidTerm ω k W_inf) hm_even hm_play
      (hW_ne _ hhW.1 hhW.2) (fun _ _ ↦ trivial) hw
    rw [hP_even m hm_even] at hwin; refine ⟨hwin, fun hmem ↦ hhW.2 ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨_, hlen, _⟩ := playHistory_length_and_last hm_play
    exact Set.mem_iUnion.mpr ⟨n + 1, p1Forces_lt_step.mpr
      (Or.inr ⟨σ₁ h, hσ₁ h (List.ne_nil_of_length_pos (by omega)) (hW_ne _ hhW.1 hhW.2), hn⟩)⟩
  have hLW : ∀ y ∈ L_inf, ∃ w ∈ jumpDescendantsFinset ω k y, w ∈ W_inf := fun y hy ↦ by
    by_contra hnone; push Not at hnone
    obtain ⟨n, hn⟩ := hL_fin y hy.1 fun w hw ↦ by
      have hw1 := (p2Forces_true_step.mp hy.1).2 w hw
      rw [show (fun s ↦ P (s + 1 + 1)) = P from funext fun s ↦ propext (hP_two s)] at hw1
      by_contra hnot; exact hnone w hw ⟨hw1, fun hm ↦ hnot (Set.mem_iUnion.mp hm)⟩
    exact hy.2 (Set.mem_iUnion.mpr ⟨n, hn⟩)
  obtain ⟨r, _, _, h, hh, hem⟩ := hw σ₂ (isValidJumpStrategy_avoidTerm ω k W_inf)
  obtain ⟨h', hh', hne'⟩ := avoidTerm_infinite_play hσ₁
    (fun x (hx : x ∈ W_inf) ↦ hW_ne x hx.1 hx.2) hWL hLW ⟨hu, hu_not⟩ r
  rw [hh, Option.some.injEq] at hh'; subst hh'; exact hne'.ne_empty hem
private lemma draw_eq_iInter_of_iUnion {W L : Set (List ℕ)} {Wn Ln : ℕ → Set (List ℕ)}
    (hW : W = ⋃ n, Wn n) (hL : L = ⋃ n, Ln n) :
    {u | u ∉ W ∧ u ∉ L} = ⋂ n : ℕ, {u | u ∉ Wn n ∧ u ∉ Ln n} := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hW, hL, Set.mem_iUnion, not_exists]
  exact ⟨fun ⟨hw, hl⟩ n ↦ ⟨hw n, hl n⟩, fun h ↦ ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩⟩
private lemma lose_eq_iUnion_of_win {ω : List ℕ → ℕ} {k : ℕ} {L W : Set (List ℕ)}
    {Ln Wn : ℕ → Set (List ℕ)} (hsub : ∀ n, Ln n ⊆ L) (hW : W = ⋃ n, Wn n)
    (hL_iff : ∀ u, u ∈ L → ∀ w ∈ jumpDescendantsFinset ω k u, w ∈ W)
    (hmono : ∀ {m n}, m ≤ n → Wn m ⊆ Wn n)
    (hsucc : ∀ N u, (∀ w ∈ jumpDescendantsFinset ω k u, w ∈ Wn N) → u ∈ L → u ∈ Ln (N + 1)) :
    L = ⋃ n, Ln n := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion_subset hsub)
  obtain ⟨N, hN⟩ := exists_sup_bound_finset hmono fun w hw ↦
    Set.mem_iUnion.mp (hW ▸ hL_iff u hu w hw)
  exact Set.mem_iUnion.mpr ⟨N + 1, hsucc N u hN hu⟩

/-- Compactness of $\NW_k$: $\NW_k = \bigcup_{n=0}^{\infty} \NW_k^{(n)}$. -/
theorem normalWin_eq_iUnion (ω : List ℕ → ℕ) (k : ℕ) :
    normalWin ω k = ⋃ n : ℕ, normalWinIn ω k n := by
  have hp1 : ∀ n u, u ∈ normalWinIn ω k n ↔ p1Forces ω k Odd (· < n) u := fun _ _ ↦ by
    simp [normalWinIn, p2StuckAt, p1Forces]
  have hp1' : ∀ u, u ∈ normalWin ω k ↔ p1Forces ω k Odd (fun _ ↦ True) u := fun _ ↦ by
    simp [normalWin, p1NormalWinsPlay, p2StuckAt, p1Forces]
  have h := p1Forces_compactness (ω := ω) (k := k) (P := Odd)
    (fun s ↦ by simp only [Nat.odd_iff]; omega)
    (fun x hx _ ↦ let h := (normalWin_iff ω k x).mp ((hp1' x).mpr hx); ⟨h.choose, h.choose_spec.1⟩)
    fun y _ hcov ↦ by
      obtain ⟨N, hN⟩ := exists_sup_bound_finset (ω := ω) (k := k) (y := y)
        (fun h ↦ normalWinIn_mono h) fun w hw ↦ let ⟨n, hn⟩ := hcov w hw; ⟨n, (hp1 n w).mpr hn⟩
      refine ⟨N + 1, ?_⟩
      have hs := (normalLoseIn_succ_iff ω k N y).mpr hN
      rw [show (fun s ↦ Odd (s + 1)) = Even from odd_add_one_eq_even]
      simpa [normalLoseIn, p1StuckAt, p2Forces] using hs
  ext u; simpa [hp1', hp1] using Set.ext_iff.mp h u
/-- Compactness of $\NL_k$: $\NL_k = \bigcup_{n=0}^{\infty} \NL_k^{(n)}$. -/
theorem normalLose_eq_iUnion (ω : List ℕ → ℕ) (k : ℕ) :
    normalLose ω k = ⋃ n : ℕ, normalLoseIn ω k n :=
  lose_eq_iUnion_of_win (normalLoseIn_subset_normalLose ω k) (normalWin_eq_iUnion ω k)
    (fun u hu ↦ (normalLose_iff ω k u).mp hu) (fun h ↦ normalWinIn_mono h)
    (fun N u hN _ ↦ (normalLoseIn_succ_iff ω k N u).mpr hN)
/-- Compactness of $\ND_k$: $\ND_k = \bigcap_{n=0}^{\infty} \ND_k^{(n)}$. -/
theorem normalDraw_eq_iInter (ω : List ℕ → ℕ) (k : ℕ) :
    normalDraw ω k = ⋂ n : ℕ, normalDrawIn ω k n :=
  draw_eq_iInter_of_iUnion (normalWin_eq_iUnion ω k) (normalLose_eq_iUnion ω k)
/-- Compactness of $\MW_k$: $\MW_k = \bigcup_{n=0}^{\infty} \MW_k^{(n)}$. -/
theorem misereWin_eq_iUnion (ω : List ℕ → ℕ) (k : ℕ) :
    misereWin ω k = ⋃ n : ℕ, misereWinIn ω k n := by
  have hp1 : ∀ n u, u ∈ misereWinIn ω k n ↔ p1Forces ω k Even (· < n) u := fun _ _ ↦ by
    simp [misereWinIn, p1StuckAt, p1Forces]
  have hp1' : ∀ u, u ∈ misereWin ω k ↔ p1Forces ω k Even (fun _ ↦ True) u := fun _ ↦ by
    simp [misereWin, p1MisereWinsPlay, p1StuckAt, p1Forces]
  have h := p1Forces_compactness (ω := ω) (k := k) (P := Even)
    (fun s ↦ by simp only [Nat.even_iff]; omega)
    (fun x _ hx_not ↦ by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      exact hx_not (Set.mem_iUnion.mpr ⟨1, (hp1 1 x).mp ((misereWinIn_one_iff ω k x).mpr hem)⟩))
    fun y hy hcov ↦ by
      rw [even_add_one_eq_odd] at hy
      obtain ⟨hne_y, _⟩ := (misereLose_iff ω k y).mp (by
        simpa [misereLose, p2MisereWinsPlay, p2StuckAt, p2Forces] using hy)
      obtain ⟨N, hN⟩ := exists_sup_bound_finset (ω := ω) (k := k) (y := y)
        (fun h ↦ misereWinIn_mono h) fun w hw ↦ let ⟨n, hn⟩ := hcov w hw; ⟨n, (hp1 n w).mpr hn⟩
      refine ⟨N + 1, ?_⟩
      have hs := (misereLoseIn_succ_iff ω k N y).mpr ⟨hne_y, hN⟩
      rw [show (fun s ↦ Even (s + 1)) = Odd from even_add_one_eq_odd]
      simpa [misereLoseIn, p2StuckAt, p2Forces] using hs
  ext u; simpa [hp1', hp1] using Set.ext_iff.mp h u
/-- Compactness of $\ML_k$: $\ML_k = \bigcup_{n=0}^{\infty} \ML_k^{(n)}$. -/
theorem misereLose_eq_iUnion (ω : List ℕ → ℕ) (k : ℕ) :
    misereLose ω k = ⋃ n : ℕ, misereLoseIn ω k n :=
  lose_eq_iUnion_of_win (misereLoseIn_subset_misereLose ω k) (misereWin_eq_iUnion ω k)
    (fun u hu ↦ ((misereLose_iff ω k u).mp hu).2) (fun h ↦ misereWinIn_mono h)
    (fun N u hN hu ↦ (misereLoseIn_succ_iff ω k N u).mpr ⟨((misereLose_iff ω k u).mp hu).1, hN⟩)
/-- Compactness of $\MD_k$: $\MD_k = \bigcap_{n=0}^{\infty} \MD_k^{(n)}$. -/
theorem misereDraw_eq_iInter (ω : List ℕ → ℕ) (k : ℕ) :
    misereDraw ω k = ⋂ n : ℕ, misereDrawIn ω k n :=
  draw_eq_iInter_of_iUnion (misereWin_eq_iUnion ω k) (misereLose_eq_iUnion ω k)

/-! #### Optimal game duration and minimax play-length optimality -/

/-- Play length (completed moves before termination) in $\mathbb{N}_\infty$. -/
noncomputable def playLength (ω : List ℕ → ℕ) (k : ℕ) (σ₁ σ₂ : JumpStrategy) (u : List ℕ) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ r : ℕ, d = r ∧ playHistory ω k σ₁ σ₂ u (r + 1) = none}
/-- Optimal duration of the $k$-jump normal game from $u$ in $\mathbb{N}_\infty$. -/
noncomputable def normalDuration (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ r : ℕ, d = r ∧ (u ∈ normalWinIn ω k (r + 1) ∨ u ∈ normalLoseIn ω k (r + 1))}
theorem normalDuration_def (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    normalDuration ω k u = sInf {d : ℕ∞ | ∃ r : ℕ, d = r ∧
      (u ∈ normalWinIn ω k (r + 1) ∨ u ∈ normalLoseIn ω k (r + 1))} := rfl
theorem le_normalDuration_iff_mem_normalDrawIn (ω : List ℕ → ℕ) (k n : ℕ) (u : List ℕ) :
    (n : ℕ∞) ≤ normalDuration ω k u ↔ u ∈ normalDrawIn ω k n := by
  refine ⟨fun hn ↦ ⟨fun hw ↦ ?_, fun hl ↦ ?_⟩, fun hd ↦ le_sInf fun d ⟨r, hdr, hr⟩ ↦ ?_⟩
  · cases n with | zero => simp at hw | succ r =>
    exact absurd (hn.trans (sInf_le ⟨r, rfl, Or.inl hw⟩)) (by exact_mod_cast Nat.not_succ_le_self r)
  · cases n with | zero => simp at hl | succ r =>
    exact absurd (hn.trans (sInf_le ⟨r, rfl, Or.inr hl⟩)) (by exact_mod_cast Nat.not_succ_le_self r)
  · subst hdr; exact_mod_cast show n ≤ r by
      by_contra hlt; exact hr.elim (fun hw ↦ hd.1 (normalWinIn_mono (by omega) hw))
        (fun hl ↦ hd.2 (normalLoseIn_mono (by omega) hl))
theorem normalDuration_eq_top_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    normalDuration ω k u = ⊤ ↔ u ∈ normalDraw ω k := by
  rw [ENat.eq_top_iff_forall_ge, normalDraw_eq_iInter, Set.mem_iInter]
  exact forall_congr' fun n ↦ le_normalDuration_iff_mem_normalDrawIn ω k n u
theorem normalDuration_eq_zero_iff (ω : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    normalDuration ω k u = 0 ↔ jumpDescendantsFinset ω k u = ∅ := by
  have h1 : normalDuration ω k u = 0 ↔ ¬ ((1 : ℕ) : ℕ∞) ≤ normalDuration ω k u :=
    ⟨fun h0 hle ↦ by rw [h0] at hle; exact absurd hle (by decide),
     fun hn ↦ by by_contra hne; exact hn (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))⟩
  rw [h1, le_normalDuration_iff_mem_normalDrawIn, mem_normalDrawIn_iff, not_and_or,
    not_not, not_not, normalWinIn_one, Set.mem_empty_iff_false, false_or, normalLoseIn_one_iff]
theorem normalDuration_eq_zero_iff_eq_zero {k : ℕ} (hk : 1 ≤ k) (ω : List ℕ → ℕ) (u : List ℕ) :
    normalDuration ω k u = 0 ↔ ω u = 0 := by
  rw [normalDuration_eq_zero_iff, jumpDescendantsFinset_eq_empty_iff hk]
private lemma playLength_le_of_stuck {ω : List ℕ → ℕ} {k r : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} {h : List (List ℕ)} (hr : playHistory ω k σ₁ σ₂ u r = some h)
    (hem : jumpDescendantsFinset ω k h.head! = ∅) : playLength ω k σ₁ σ₂ u ≤ (r : ℕ∞) :=
  sInf_le ⟨r, rfl, playHistory_succ_none_of_empty hr hem⟩
private lemma le_playLength_of_valid {ω : List ℕ → ℕ} {k n : ℕ} {σ₁ σ₂ : JumpStrategy}
    {u : List ℕ} (hσ₁ : IsValidJumpStrategy ω k σ₁) (hσ₂ : IsValidJumpStrategy ω k σ₂)
    (h1 : ∀ r < n, ¬ p1StuckAt ω k σ₁ σ₂ u r) (h2 : ∀ r < n, ¬ p2StuckAt ω k σ₁ σ₂ u r) :
    (n : ℕ∞) ≤ playLength ω k σ₁ σ₂ u := by
  have hsome : ∀ r ≤ n, (playHistory ω k σ₁ σ₂ u r).isSome := fun r hr ↦ by
    induction r with | zero => simp | succ r ih =>
      obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_of_succ_le hr))
      have hne : (jumpDescendantsFinset ω k h.head!).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        fun hem ↦ (Nat.even_or_odd r).elim (fun e ↦ h1 r hr ⟨e, h, hh, hem⟩)
          fun o ↦ h2 r hr ⟨o, h, hh, hem⟩
      obtain ⟨_, hlen, _⟩ := playHistory_length_and_last hh
      have hmem : (if Even r then σ₁ h else σ₂ h) ∈ jumpDescendantsFinset ω k h.head! := by
        split_ifs <;> [exact hσ₁ _ (List.ne_nil_of_length_pos (by omega)) hne;
                       exact hσ₂ _ (List.ne_nil_of_length_pos (by omega)) hne]
      simp [playHistory_succ, hh, hmem]
  refine le_sInf fun d ⟨r, hdr, hnone⟩ ↦ ?_; subst hdr; exact_mod_cast show n ≤ r by
    by_contra hlt; have hs := hsome (r + 1) (by omega); rw [hnone] at hs; simp at hs
private lemma normalDuration_mem_of_ne_top {ω : List ℕ → ℕ} {k : ℕ} {u : List ℕ}
    (hne : normalDuration ω k u ≠ ⊤) : ∃ d : ℕ, normalDuration ω k u = d ∧
      (u ∈ normalWinIn ω k (d + 1) ∨ u ∈ normalLoseIn ω k (d + 1)) := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  have hnot : u ∉ normalDrawIn ω k (d + 1) := by
    rw [← le_normalDuration_iff_mem_normalDrawIn, ← hd]
    exact by exact_mod_cast Nat.not_succ_le_self d
  rw [mem_normalDrawIn_iff, not_and_or, not_not, not_not] at hnot
  exact ⟨d, hd.symm, hnot⟩
/-- Minimax play-length optimality of `normalDuration` on $\NW_k$. -/
theorem normalDuration_normalWin_minimax {ω : List ℕ → ℕ} {k : ℕ} {u : List ℕ}
    (hu : u ∈ normalWin ω k) :
    (∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧ ∀ σ₂, IsValidJumpStrategy ω k σ₂ →
      p1NormalWinsPlay ω k σ₁ σ₂ u ∧ playLength ω k σ₁ σ₂ u ≤ normalDuration ω k u) ∧
    (∀ σ₁, IsValidJumpStrategy ω k σ₁ →
      (∀ σ₂, IsValidJumpStrategy ω k σ₂ → p1NormalWinsPlay ω k σ₁ σ₂ u) →
      ∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧ normalDuration ω k u ≤ playLength ω k σ₁ σ₂ u) := by
  obtain ⟨d, hd_eq, ⟨σ₁, hσ₁, hw⟩ | hlose⟩ := normalDuration_mem_of_ne_top
    (mt (normalDuration_eq_top_iff ω k u).mp fun hd ↦ hd.1 hu)
  · refine ⟨⟨σ₁, hσ₁, fun σ₂ hσ₂ ↦ let ⟨r, hr, hodd, h, hh, hem⟩ := hw σ₂ hσ₂
      ⟨⟨r, hodd, h, hh, hem⟩, (playLength_le_of_stuck hh hem).trans
        (hd_eq ▸ by exact_mod_cast Nat.le_of_lt_succ hr)⟩⟩, fun σ₁ hσ₁ hw ↦ ?_⟩
    have hnw : u ∉ normalWinIn ω k d :=
      ((le_normalDuration_iff_mem_normalDrawIn ω k d u).mp (hd_eq ▸ le_rfl)).1
    simp only [normalWinIn, Set.mem_ofPred_eq, not_exists, not_and, not_forall] at hnw
    obtain ⟨σ₂, hσ₂, hnot⟩ := hnw σ₁ hσ₁
    exact ⟨σ₂, hσ₂, hd_eq ▸ le_playLength_of_valid hσ₁ hσ₂
      (fun _ _ h1s ↦ not_p1StuckAt_and_p2StuckAt h1s (hw σ₂ hσ₂).choose_spec) hnot⟩
  · exact absurd (normalLoseIn_subset_normalLose ω k (d + 1) hlose)
      (Set.disjoint_left.mp (normalWin_disjoint_normalLose ω k) hu)
/-- Minimax play-length optimality of `normalDuration` on $\NL_k$. -/
theorem normalDuration_normalLose_minimax {ω : List ℕ → ℕ} {k : ℕ} {u : List ℕ}
    (hu : u ∈ normalLose ω k) :
    (∃ σ₂, IsValidJumpStrategy ω k σ₂ ∧ ∀ σ₁, IsValidJumpStrategy ω k σ₁ →
      p2NormalWinsPlay ω k σ₁ σ₂ u ∧ playLength ω k σ₁ σ₂ u ≤ normalDuration ω k u) ∧
    (∀ σ₂, IsValidJumpStrategy ω k σ₂ →
      (∀ σ₁, IsValidJumpStrategy ω k σ₁ → p2NormalWinsPlay ω k σ₁ σ₂ u) →
      ∃ σ₁, IsValidJumpStrategy ω k σ₁ ∧ normalDuration ω k u ≤ playLength ω k σ₁ σ₂ u) := by
  obtain ⟨d, hd_eq, hwin | ⟨σ₂, hσ₂, hl⟩⟩ := normalDuration_mem_of_ne_top
    (mt (normalDuration_eq_top_iff ω k u).mp fun hd ↦ hd.2 hu)
  · exact absurd (normalWinIn_subset_normalWin ω k (d + 1) hwin)
      (Set.disjoint_right.mp (normalWin_disjoint_normalLose ω k) hu)
  · refine ⟨⟨σ₂, hσ₂, fun σ₁ hσ₁ ↦ let ⟨r, hr, hev, h, hh, hem⟩ := hl σ₁ hσ₁
      ⟨⟨r, hev, h, hh, hem⟩, (playLength_le_of_stuck hh hem).trans
        (hd_eq ▸ by exact_mod_cast Nat.le_of_lt_succ hr)⟩⟩, fun σ₂ hσ₂ hl ↦ ?_⟩
    have hnl : u ∉ normalLoseIn ω k d :=
      ((le_normalDuration_iff_mem_normalDrawIn ω k d u).mp (hd_eq ▸ le_rfl)).2
    simp only [normalLoseIn, Set.mem_ofPred_eq, not_exists, not_and, not_forall] at hnl
    obtain ⟨σ₁, hσ₁, hnot⟩ := hnl σ₂ hσ₂
    exact ⟨σ₁, hσ₁, hd_eq ▸ le_playLength_of_valid hσ₁ hσ₂ hnot
      (fun _ _ h2s ↦ not_p1StuckAt_and_p2StuckAt (hl σ₁ hσ₁).choose_spec h2s)⟩
/-- On $\ND_k$, both players have non-losing strategies, yielding play length $\top$. -/
theorem normalDuration_normalDraw_nonlosing {ω : List ℕ → ℕ} {k : ℕ} {u : List ℕ}
    (hu : u ∈ normalDraw ω k) :
    ∃ σ₁ σ₂, IsValidJumpStrategy ω k σ₁ ∧ IsValidJumpStrategy ω k σ₂ ∧
      (∀ σ₂', IsValidJumpStrategy ω k σ₂' → ¬ p2NormalWinsPlay ω k σ₁ σ₂' u) ∧
      (∀ σ₁', IsValidJumpStrategy ω k σ₁' → ¬ p1NormalWinsPlay ω k σ₁' σ₂ u) ∧
      playLength ω k σ₁ σ₂ u = ⊤ := by
  classical
  have hdc : ∀ x ∈ normalDraw ω k, ∃ v ∈ jumpDescendantsFinset ω k x, v ∈ normalDraw ω k :=
    fun x hx ↦ by
      have hn : ¬ ∀ v ∈ jumpDescendantsFinset ω k x, v ∈ normalWin ω k := by
        rw [← normalLose_iff]; exact hx.2
      push Not at hn; obtain ⟨v, hv, hnw⟩ := hn
      exact ⟨v, hv, hnw, fun hl ↦ hx.1 ((normalWin_iff ω k x).mpr ⟨v, hv, hl⟩)⟩
  let σ : JumpStrategy := fun g ↦
    if hx : g.head! ∈ normalDraw ω k then (hdc _ hx).choose
    else if hxw : g.head! ∈ normalWin ω k then ((normalWin_iff ω k _).mp hxw).choose
    else canonicalJumpStrategy ω k g
  have hσ_v : IsValidJumpStrategy ω k σ := fun g hg hne ↦ by
    dsimp [σ]; split_ifs with hx hxw
    · exact (hdc _ hx).choose_spec.1
    · exact ((normalWin_iff ω k _).mp hxw).choose_spec.1
    · exact isValidJumpStrategy_canonical ω k g hg hne
  have hinv : ∀ (b : Bool) (τ : JumpStrategy) (r : ℕ) (h : List (List ℕ)),
      playHistory ω k (if b then σ else τ) (if b then τ else σ) u r = some h →
      ((Even r ↔ b = true) → h.head! ∈ normalDraw ω k ∨ h.head! ∈ normalWin ω k) ∧
      ((Odd r ↔ b = true) → h.head! ∈ normalDraw ω k ∨ h.head! ∈ normalLose ω k) := fun b τ r ↦ by
    induction r with
    | zero => intro h hh; simp only [playHistory_zero, Option.some.injEq] at hh; subst hh
              exact ⟨fun _ ↦ Or.inl hu, fun _ ↦ Or.inl hu⟩
    | succ r ih =>
      intro h hh; rw [playHistory_succ] at hh
      cases h0 : playHistory ω k (if b then σ else τ) (if b then τ else σ) u r with
      | none => simp [h0] at hh | some g0 =>
        have ih0 := ih g0 h0; simp only [h0] at hh; by_cases hturn : Even r ↔ b = true
        · have hs : σ g0 ∈ jumpDescendantsFinset ω k g0.head! ∧
              (σ g0 ∈ normalDraw ω k ∨ σ g0 ∈ normalLose ω k) := by
            rcases ih0.1 hturn with hx | hxw
            · have hspec := (hdc _ hx).choose_spec
              have hσ_eq : σ g0 = (hdc _ hx).choose := by dsimp [σ]; split_ifs; rfl
              rw [hσ_eq]; exact ⟨hspec.1, Or.inl hspec.2⟩
            · dsimp [σ]; simp [show g0.head! ∉ normalDraw ω k from (·.1 hxw), hxw,
                ((normalWin_iff ω k _).mp hxw).choose_spec.1,
                ((normalWin_iff ω k _).mp hxw).choose_spec.2]
          have hch : (if Even r then (if b then σ else τ) g0 else (if b then τ else σ) g0) =
              σ g0 := by cases b <;> simp at hturn <;> simp [hturn]
          simp only [hch, hs.1, ↓reduceIte, Option.some.injEq] at hh; subst hh
          exact ⟨fun he ↦ absurd he (by cases b <;> simp_all [Nat.even_add_one]), fun _ ↦ hs.2⟩
        · have hturn' : Odd r ↔ b = true := by cases b <;> simp_all [← Nat.not_even_iff_odd]
          let nxt := if Even r then (if b then σ else τ) g0 else (if b then τ else σ) g0
          have hmem : nxt ∈ jumpDescendantsFinset ω k g0.head! := by
            by_contra hn; simp [nxt, hn] at hh
          have hh' : h = nxt :: g0 := Eq.symm (by simpa [nxt, hmem] using hh); subst hh'
          exact ⟨fun _ ↦ (ih0.2 hturn').elim
              (fun hd ↦ if hw : nxt ∈ normalWin ω k then Or.inr hw else
                Or.inl ⟨hw, fun hl' ↦ hd.1 ((normalWin_iff ω k _).mpr ⟨nxt, hmem, hl'⟩)⟩)
              (fun hl ↦ Or.inr ((normalLose_iff ω k _).mp hl nxt hmem)),
            fun ho ↦ absurd ho (by cases b <;> simp_all [Nat.odd_add_one, Nat.not_odd_iff_even])⟩
  have hboth : ∀ r, ∃ h, playHistory ω k σ σ u r = some h ∧ h.head! ∈ normalDraw ω k := fun r ↦ by
    induction r with | zero => exact ⟨[u], rfl, hu⟩ | succ r ih =>
      obtain ⟨h, hh, hd⟩ := ih
      have hs := (hdc _ hd).choose_spec
      have hσh : σ h = (hdc _ hd).choose := by dsimp [σ]; split_ifs; rfl
      exact ⟨σ h :: h,
        by rw [playHistory_succ, hh]; dsimp only; rw [ite_self, hσh]
           split_ifs with hmem; · rfl
           exact absurd hs.1 hmem,
        by rw [hσh]; exact hs.2⟩
  have hne : ∀ x, x ∈ normalDraw ω k ∨ x ∈ normalWin ω k → (jumpDescendantsFinset ω k x).Nonempty :=
    fun x ↦ (Or.elim · (fun hx ↦ ⟨_, (hdc x hx).choose_spec.1⟩)
      fun hx ↦ ⟨_, ((normalWin_iff ω k x).mp hx).choose_spec.1⟩)
  refine ⟨σ, σ, hσ_v, hσ_v, fun σ₂' _ ⟨r, hr, h, hh, hem⟩ ↦
      (hne _ ((hinv true σ₂' r h (by simpa using hh)).1 (by simp [hr]))).ne_empty hem,
    fun σ₁' _ ⟨r, hr, h, hh, hem⟩ ↦ (hne _ ((hinv false σ₁' r h (by simpa using hh)).1
      (by simp [Nat.not_even_iff_odd.mpr hr]))).ne_empty hem,
    eq_top_iff.mpr (le_sInf fun d ⟨r, _, hnone⟩ ↦
      let ⟨_, hh, _⟩ := hboth (r + 1); absurd (hh ▸ hnone) (Option.some_ne_none _))⟩

end StrategiesAndOutcomes

end Papers.arxiv_2205_02124
