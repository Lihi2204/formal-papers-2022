module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Topology.Order.Compact

/-!
# Preliminaries for Dynamic Time Warping Under Translation

This module formalizes Section 2 (`sec:prelims`, `main.tex:238-274`) of Karl Bringmann,
Sándor Kisfaludi-Bak, Marvin Künnemann, Dániel Marx, and André Nusser,
*Dynamic Time Warping Under Translation: Approximation Guided by Space-Filling Curves*
(`arXiv:2203.07898`).

## Main definitions

* `Papers.arxiv_2203_07898.Curve`, `Papers.arxiv_2203_07898.LpPoint`:
  polygonal curves in a normed space and in `ℝ^d` under the `L_p` norm (`PiLp p`).
* `Papers.arxiv_2203_07898.Traversal`:
  valid DTW traversals `T ∈ 𝒯_{n,m}` from `(0, 0)` to `(n - 1, m - 1)`.
* `Papers.arxiv_2203_07898.dtw`, `Papers.arxiv_2203_07898.dtwt`:
  the Dynamic Time Warping distance and Dynamic Time Warping under translation.
* `Papers.arxiv_2203_07898.gridGraphDist`, `Papers.arxiv_2203_07898.dtwDP`,
  `Papers.arxiv_2203_07898.GridEdge`, `Papers.arxiv_2203_07898.gridEdgeDist`:
  the node-weighted and edge-weighted directed grid graph `G_DTW` and its `O(nm)` DP evaluator.

## Main results

* `Papers.arxiv_2203_07898.dtw_lipschitzWith` (`lem:lipschitz`, `main.tex:255-257`):
  `dtw π (translateCurve σ τ)` is `(n + m - 1)`-Lipschitz in `τ`.
* `Papers.arxiv_2203_07898.dtw_tauStart_le` (`lem:2n-approx`, `main.tex:260-262`):
  `dtw π (translateCurve σ (tauStart π σ)) ≤ (n + m) * dtwt π σ`.
* `Papers.arxiv_2203_07898.exists_optimal_translation`:
  attainment of the minimum in `dtwt` in proper normed spaces (including `ℝ^d` under `L_p`).
* `Papers.arxiv_2203_07898.dtwDP_eq_gridGraphDist`,
  `Papers.arxiv_2203_07898.gridEdgeDist_eq_gridGraphDist`,
  `Papers.arxiv_2203_07898.gridGraphDist_approx_weights`:
  exact DP and edge-weighted shortest-path equivalences for `G_DTW` and `(1 + ε)`-weight stability.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal NNReal

/-! ### Curves and `L_p` spaces -/

/-- A polygonal curve of complexity `n` in an ambient space `E`. -/
abbrev Curve (E : Type*) (n : ℕ) : Type _ := Fin n → E

/-- `ℝ^d` equipped with the `L_p` norm (`1 ≤ p ≤ ∞`) via Mathlib's `PiLp`. -/
abbrev LpPoint (d : ℕ) (p : ℝ≥0∞) : Type := PiLp p (fun _ : Fin d => ℝ)

/-- Translate every vertex of a curve `σ` by `τ`. -/
@[expose] def translateCurve {E : Type*} [Add E] {m : ℕ} (σ : Curve E m) (τ : E) : Curve E m :=
  fun j => σ j + τ

@[simp] theorem translateCurve_apply {E : Type*} [Add E] {m : ℕ}
    (σ : Curve E m) (τ : E) (j : Fin m) :
    translateCurve σ τ j = σ j + τ := rfl

@[simp] theorem translateCurve_zero {E : Type*} [AddZeroClass E] {m : ℕ} (σ : Curve E m) :
    translateCurve σ 0 = σ := by
  funext j
  simp [translateCurve]

theorem translateCurve_add {E : Type*} [AddSemigroup E] {m : ℕ}
    (σ : Curve E m) (τ₁ τ₂ : E) :
    translateCurve (translateCurve σ τ₁) τ₂ = translateCurve σ (τ₁ + τ₂) := by
  funext j
  simp [translateCurve, add_assoc]

/-! ### Elementary `L_p` norm inequalities -/

/-- For `1 ≤ p ≤ ∞`, every coordinate is bounded in absolute value by the `L_p` norm. -/
theorem abs_apply_le_norm_lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : LpPoint d p) (k : Fin d) :
    |x k| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k

/-- For `1 ≤ p ≤ ∞`, the `L_p` norm is bounded above by the `L_1` sum of coordinates. -/
theorem norm_lp_le_sum_abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : LpPoint d p) :
    ‖x‖ ≤ ∑ k : Fin d, |x k| := by
  let f : Fin d → LpPoint d p := fun k => PiLp.single p k (x k)
  have hx : x = ∑ k : Fin d, f k := by
    ext k
    simp [f]
  calc
    ‖x‖ = ‖∑ k : Fin d, f k‖ := by rw [← hx]
    _ ≤ ∑ k : Fin d, ‖f k‖ := norm_sum_le Finset.univ f
    _ = ∑ k : Fin d, |x k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f]
      rw [PiLp.norm_single, Real.norm_eq_abs]

/-- For `1 ≤ p ≤ ∞`, if every coordinate satisfies `|x k| ≤ r`, then `‖x‖ ≤ d * r`. -/
theorem norm_lp_le_mul_of_forall_abs_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : LpPoint d p} {r : ℝ} (hr : ∀ k : Fin d, |x k| ≤ r) :
    ‖x‖ ≤ (d : ℝ) * r := by
  calc
    ‖x‖ ≤ ∑ k : Fin d, |x k| := norm_lp_le_sum_abs x
    _ ≤ ∑ _k : Fin d, r := Finset.sum_le_sum fun k _ => hr k
    _ = (d : ℝ) * r := by simp

/-- Monotonicity of the `L_p` norm with respect to coordinatewise absolute values. -/
theorem norm_lp_le_of_forall_abs_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : LpPoint d p} (h : ∀ k : Fin d, |x k| ≤ |y k|) :
    ‖x‖ ≤ ‖y‖ := by
  by_cases hp : p = ⊤
  · subst hp
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    by_cases hd : d = 0
    · subst hd
      simp
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      refine ciSup_le fun k => ?_
      calc
        ‖x k‖ = |x k| := Real.norm_eq_abs _
        _ ≤ |y k| := h k
        _ = ‖y k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ⨆ j : Fin d, ‖y j‖ :=
          le_ciSup (f := fun j : Fin d => ‖y j‖) (Set.finite_range _).bddAbove k
  · have hp1 : 1 ≤ p := Fact.out
    have hp_pos : 0 < p.toReal := by
      have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
      exact ENNReal.toReal_pos hp0 hp
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => by positivity) ?_ (by positivity)
    refine Finset.sum_le_sum fun k _ => ?_
    exact Real.rpow_le_rpow (by positivity) (by simpa [Real.norm_eq_abs] using h k) hp_pos.le

/-- In `L_1`, the norm equals the sum of coordinate absolute values. -/
theorem norm_lp_one_eq_sum {d : ℕ} (x : LpPoint d 1) :
    ‖x‖ = ∑ k : Fin d, |x k| := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [PiLp.norm_eq_sum hp]
  simp [Real.norm_eq_abs]

/-! ### Traversals `𝒯_{n,m}` -/

/-- One valid step in a DTW traversal: horizontal `(i+1, j)`, vertical `(i, j+1)`,
or diagonal `(i+1, j+1)`. -/
@[expose] def IsDTWStep {n m : ℕ} (u v : Fin n × Fin m) : Prop :=
  (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val) ∨
  (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1) ∨
  (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val + 1)

theorem isDTWStep_iff {n m : ℕ} {u v : Fin n × Fin m} :
    IsDTWStep u v ↔
      (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val) ∨
      (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1) ∨
      (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val + 1) := Iff.rfl

instance {n m : ℕ} : DecidableRel (@IsDTWStep n m) := fun u v => by
  unfold IsDTWStep
  infer_instance

theorem IsDTWStep.fst_le {n m : ℕ} {u v : Fin n × Fin m} (h : IsDTWStep u v) :
    u.1.val ≤ v.1.val ∧ v.1.val ≤ u.1.val + 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem IsDTWStep.snd_le {n m : ℕ} {u v : Fin n × Fin m} (h : IsDTWStep u v) :
    u.2.val ≤ v.2.val ∧ v.2.val ≤ u.2.val + 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem IsDTWStep.sum_lt {n m : ℕ} {u v : Fin n × Fin m} (h : IsDTWStep u v) :
    u.1.val + u.2.val < v.1.val + v.2.val := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- A list of index pairs is a valid DTW traversal of curves of lengths `n` and `m`
(`main.tex:242-243`). -/
structure IsTraversal (n m : ℕ) (l : List (Fin n × Fin m)) : Prop where
  /-- The traversal is nonempty. -/
  nonempty : l ≠ []
  /-- The traversal starts at `(0, 0)` (corresponding to `(1, 1)` in 1-indexed notation). -/
  head_eq : l.head nonempty = ⟨⟨0, by have := (l.head nonempty).1.isLt; omega⟩,
    ⟨0, by have := (l.head nonempty).2.isLt; omega⟩⟩
  /-- The traversal ends at `(n - 1, m - 1)` (corresponding to `(n, m)` in 1-indexed notation). -/
  last_eq : l.getLast nonempty = ⟨⟨n - 1, by have := (l.getLast nonempty).1.isLt; omega⟩,
    ⟨m - 1, by have := (l.getLast nonempty).2.isLt; omega⟩⟩
  /-- Consecutive index pairs satisfy the DTW step condition. -/
  chain : l.IsChain IsDTWStep

/-- A bundled DTW traversal `T ∈ 𝒯_{n,m}`. -/
@[ext]
structure Traversal (n m : ℕ) where
  /-- The sequence of index pairs `((i_1, j_1), ..., (i_L, j_L))`. -/
  cells : List (Fin n × Fin m)
  /-- Proof that `cells` is a valid traversal. -/
  valid : IsTraversal n m cells

/-- Build a valid chain from `(i, j)` to `(n - 1, m - 1)` by taking diagonal steps until reaching
an edge and then straight steps; its length is `max (n - i) (m - j)`. -/
private def canonicalPath (n m : ℕ) (i : Fin n) (j : Fin m) : List (Fin n × Fin m) :=
  if hi : i.val + 1 < n then
    if hj : j.val + 1 < m then
      (i, j) :: canonicalPath n m ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
    else
      (i, j) :: canonicalPath n m ⟨i.val + 1, hi⟩ j
  else
    if hj : j.val + 1 < m then
      (i, j) :: canonicalPath n m i ⟨j.val + 1, hj⟩
    else
      [(i, j)]
termination_by (n - 1 - i.val) + (m - 1 - j.val)
decreasing_by all_goals omega

private theorem canonicalPath_ne_nil (n m : ℕ) (i : Fin n) (j : Fin m) :
    canonicalPath n m i j ≠ [] := by
  unfold canonicalPath
  split_ifs <;> simp

private theorem canonicalPath_head (n m : ℕ) (i : Fin n) (j : Fin m) :
    (canonicalPath n m i j).head (canonicalPath_ne_nil n m i j) = (i, j) := by
  unfold canonicalPath
  split_ifs <;> rfl

private theorem canonicalPath_getLast (n m : ℕ) (i : Fin n) (j : Fin m) :
    (canonicalPath n m i j).getLast (canonicalPath_ne_nil n m i j) =
      (⟨n - 1, by have := i.isLt; omega⟩, ⟨m - 1, by have := j.isLt; omega⟩) := by
  fun_induction canonicalPath n m i j with
  | case1 i j hi hj ih =>
    have heq : canonicalPath n m i j =
        (i, j) :: canonicalPath n m ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ := by
      conv_lhs => unfold canonicalPath
      simp [hi, hj]
    simp only [heq, List.getLast_cons (canonicalPath_ne_nil n m _ _)]
    exact ih
  | case2 i j hi hj ih =>
    have heq : canonicalPath n m i j = (i, j) :: canonicalPath n m ⟨i.val + 1, hi⟩ j := by
      conv_lhs => unfold canonicalPath
      simp [hi, hj]
    simp only [heq, List.getLast_cons (canonicalPath_ne_nil n m _ _)]
    exact ih
  | case3 i j hi hj ih =>
    have heq : canonicalPath n m i j = (i, j) :: canonicalPath n m i ⟨j.val + 1, hj⟩ := by
      conv_lhs => unfold canonicalPath
      simp [hi, hj]
    simp only [heq, List.getLast_cons (canonicalPath_ne_nil n m _ _)]
    exact ih
  | case4 i j hi hj =>
    have heq : canonicalPath n m i j = [(i, j)] := by
      conv_lhs => unfold canonicalPath
      simp [hi, hj]
    simp only [heq, List.getLast_singleton]
    ext <;> simp <;> omega

private theorem canonicalPath_chain (n m : ℕ) (i : Fin n) (j : Fin m) :
    (canonicalPath n m i j).IsChain IsDTWStep := by
  fun_induction canonicalPath n m i j with
  | case1 i j hi hj ih =>
    rw [List.isChain_cons]
    refine ⟨?_, ih⟩
    intro y hy
    have hhead : y = (⟨i.val + 1, hi⟩, ⟨j.val + 1, hj⟩) := by
      have hne := canonicalPath_ne_nil n m ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
      rw [List.head?_eq_some_head hne] at hy
      exact Option.some.inj hy.symm |>.trans (canonicalPath_head n m _ _)
    subst hhead
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | case2 i j hi hj ih =>
    rw [List.isChain_cons]
    refine ⟨?_, ih⟩
    intro y hy
    have hhead : y = (⟨i.val + 1, hi⟩, j) := by
      have hne := canonicalPath_ne_nil n m ⟨i.val + 1, hi⟩ j
      rw [List.head?_eq_some_head hne] at hy
      exact Option.some.inj hy.symm |>.trans (canonicalPath_head n m _ _)
    subst hhead
    exact Or.inl ⟨rfl, rfl⟩
  | case3 i j hi hj ih =>
    rw [List.isChain_cons]
    refine ⟨?_, ih⟩
    intro y hy
    have hhead : y = (i, ⟨j.val + 1, hj⟩) := by
      have hne := canonicalPath_ne_nil n m i ⟨j.val + 1, hj⟩
      rw [List.head?_eq_some_head hne] at hy
      exact Option.some.inj hy.symm |>.trans (canonicalPath_head n m _ _)
    subst hhead
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | case4 i j hi hj =>
    exact List.isChain_singleton _

private theorem canonicalPath_length (n m : ℕ) (i : Fin n) (j : Fin m) :
    (canonicalPath n m i j).length = max (n - i.val) (m - j.val) := by
  fun_induction canonicalPath n m i j with
  | case1 i j hi hj ih =>
    simp only [List.length_cons, ih]
    omega
  | case2 i j hi hj ih =>
    simp only [List.length_cons, ih]
    omega
  | case3 i j hi hj ih =>
    simp only [List.length_cons, ih]
    omega
  | case4 i j hi hj =>
    simp only [List.length_singleton]
    omega

/-- The canonical shortest-length DTW traversal of curves of lengths `n` and `m` (`0 < n, 0 < m`),
having length `max n m`. -/
def canonicalTraversal {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : Traversal n m where
  cells := canonicalPath n m ⟨0, hn⟩ ⟨0, hm⟩
  valid := {
    nonempty := canonicalPath_ne_nil n m ⟨0, hn⟩ ⟨0, hm⟩
    head_eq := canonicalPath_head n m ⟨0, hn⟩ ⟨0, hm⟩
    last_eq := canonicalPath_getLast n m ⟨0, hn⟩ ⟨0, hm⟩
    chain := canonicalPath_chain n m ⟨0, hn⟩ ⟨0, hm⟩
  }

/-- The canonical traversal has length `max n m`. -/
theorem canonicalTraversal_length {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (canonicalTraversal hn hm).cells.length = max n m := by
  simpa [canonicalTraversal] using canonicalPath_length n m ⟨0, hn⟩ ⟨0, hm⟩

private theorem chain_bounds {n m : ℕ} :
    ∀ (l : List (Fin n × Fin m)) (hne : l ≠ []), l.IsChain IsDTWStep →
      let u := l.head hne
      let v := l.getLast hne
      u.1.val ≤ v.1.val ∧ u.2.val ≤ v.2.val ∧
      v.1.val - u.1.val + 1 ≤ l.length ∧
      v.2.val - u.2.val + 1 ≤ l.length ∧
      l.length ≤ (v.1.val - u.1.val) + (v.2.val - u.2.val) + 1
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by simp
  | x :: y :: t, _, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hxy, hrest⟩ := hc
    have hne' : y :: t ≠ [] := List.cons_ne_nil _ _
    have ih := chain_bounds (y :: t) hne' hrest
    have hlast : (x :: y :: t).getLast (List.cons_ne_nil _ _) = (y :: t).getLast hne' := rfl
    have h1 := hxy.fst_le
    have h2 := hxy.snd_le
    have hsum := hxy.sum_lt
    simp only [List.head_cons, hlast, List.length_cons] at ih ⊢
    omega

/-- Every DTW traversal has at least `max n m` steps (`main.tex:248`). -/
theorem Traversal.max_le_length {n m : ℕ} (T : Traversal n m) :
    max n m ≤ T.cells.length := by
  have hb := chain_bounds T.cells T.valid.nonempty T.valid.chain
  rw [T.valid.head_eq, T.valid.last_eq] at hb
  have hn : 0 < n := (T.cells.head T.valid.nonempty).1.isLt |> Nat.pos_of_ne_zero ∘ fun h => by
    have := (T.cells.head T.valid.nonempty).1.isLt; omega
  have hm : 0 < m := by
    have := (T.cells.head T.valid.nonempty).2.isLt; omega
  simp only at hb
  omega

/-- Every DTW traversal has at most `n + m - 1` steps (`main.tex:248`). -/
theorem Traversal.length_le {n m : ℕ} (T : Traversal n m) :
    T.cells.length ≤ n + m - 1 := by
  have hb := chain_bounds T.cells T.valid.nonempty T.valid.chain
  rw [T.valid.head_eq, T.valid.last_eq] at hb
  have hn : 0 < n := by have := (T.cells.head T.valid.nonempty).1.isLt; omega
  have hm : 0 < m := by have := (T.cells.head T.valid.nonempty).2.isLt; omega
  simp only at hb
  omega

/-- Consecutive sum of coordinates strictly increases along any `IsDTWStep` chain,
so the list is pairwise ordered by coordinate sum. -/
private theorem chain_pairwise_sum_lt {n m : ℕ} :
    ∀ {l : List (Fin n × Fin m)}, l.IsChain IsDTWStep →
      l.Pairwise (fun u v => u.1.val + u.2.val < v.1.val + v.2.val)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_pairwise_sum_lt hc.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hc.1.sum_lt
    · exact lt_trans hc.1.sum_lt (ih.1 z hzt)

/-- Every index pair occurs at most once in a DTW traversal. -/
theorem Traversal.nodup {n m : ℕ} (T : Traversal n m) : T.cells.Nodup :=
  (chain_pairwise_sum_lt T.valid.chain).imp fun h hEq => by subst hEq; exact lt_irrefl _ h

/-- Every traversal contains `(0, 0)`. -/
theorem Traversal.mem_start {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (T : Traversal n m) :
    (⟨0, hn⟩, ⟨0, hm⟩) ∈ T.cells := by
  have h := List.head_mem T.valid.nonempty
  rwa [T.valid.head_eq] at h

/-- Every traversal contains `(n - 1, m - 1)`. -/
theorem Traversal.mem_end {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (T : Traversal n m) :
    (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) ∈ T.cells := by
  have h := List.getLast_mem T.valid.nonempty
  rwa [T.valid.last_eq] at h

/-- Any traversal of curves of lengths `n` and `m` has `0 < n` and `0 < m`. -/
theorem Traversal.pos_left {n m : ℕ} (T : Traversal n m) : 0 < n :=
  Nat.pos_of_ne_zero fun h => by
    have := (T.cells.head T.valid.nonempty).1.isLt; omega

/-- Any traversal of curves of lengths `n` and `m` has `0 < m`. -/
theorem Traversal.pos_right {n m : ℕ} (T : Traversal n m) : 0 < m :=
  Nat.pos_of_ne_zero fun h => by
    have := (T.cells.head T.valid.nonempty).2.isLt; omega

/-- The set of all valid traversals `𝒯_{n,m}` is finite. -/
instance instFiniteTraversal (n m : ℕ) : Finite (Traversal n m) := by
  let f : Traversal n m → Σ k : Fin (n + m), Fin k.val → Fin n × Fin m :=
    fun T => ⟨⟨T.cells.length, Nat.lt_of_le_of_lt T.length_le (by
      have := T.pos_left; have := T.pos_right; omega)⟩, fun idx => T.cells.get idx⟩
  refine Finite.of_injective f fun T₁ T₂ h => ?_
  have h1 : (f T₁).1 = (f T₂).1 := congrArg Sigma.fst h
  have hlen : T₁.cells.length = T₂.cells.length := congrArg Fin.val h1
  ext1
  refine List.ext_get hlen fun k hk1 hk2 => ?_
  have hheq : (f T₁).2 ≍ (f T₂).2 := (Sigma.mk.inj_iff.mp h).2
  have hget : ∀ (a b : Fin (n + m)) (fa : Fin a.val → Fin n × Fin m)
      (fb : Fin b.val → Fin n × Fin m), a = b → fa ≍ fb →
      ∀ (k : ℕ) (hka : k < a.val) (hkb : k < b.val), fa ⟨k, hka⟩ = fb ⟨k, hkb⟩ := by
    rintro a _ fa fb rfl hfab k hka _
    exact congrFun (eq_of_heq hfab) ⟨k, hka⟩
  exact hget (f T₁).1 (f T₂).1 (f T₁).2 (f T₂).2 h1 hheq k hk1 hk2

/-! ### DTW distance and DTW under translation -/

/-- The cost of a traversal `T` for curves `π` and `σ` in a normed additive group. -/
@[expose] noncomputable def traversalCost {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (T : Traversal n m) : ℝ :=
  (T.cells.map fun p => ‖π p.1 - σ p.2‖).sum

/-- Sum expression for `traversalCost`. -/
theorem traversalCost_eq_sum {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (T : Traversal n m) :
    traversalCost π σ T = (T.cells.map fun p => ‖π p.1 - σ p.2‖).sum := rfl

theorem traversalCost_nonneg {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (T : Traversal n m) :
    0 ≤ traversalCost π σ T :=
  List.sum_nonneg fun _ hx => by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact norm_nonneg _

/-- Any single pair visited by `T` has distance bounded by the total traversal cost. -/
theorem norm_le_traversalCost_of_mem {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (T : Traversal n m) {p : Fin n × Fin m} (hp : p ∈ T.cells) :
    ‖π p.1 - σ p.2‖ ≤ traversalCost π σ T := by
  exact List.single_le_sum (fun _ hx => by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
    _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- The Dynamic Time Warping distance `d_DTW(π, σ)` (`main.tex:244-246`). -/
noncomputable def dtw {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) : ℝ :=
  sInf (Set.range (traversalCost π σ))

/-- Because `𝒯_{n,m}` is finite and nonempty for `0 < n, 0 < m`, `d_DTW(π, σ)` is attained by
an optimal traversal. -/
theorem exists_optimal_traversal {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    ∃ T : Traversal n m, traversalCost π σ T = dtw π σ := by
  have hne : (Set.range (traversalCost π σ)).Nonempty :=
    ⟨traversalCost π σ (canonicalTraversal hn hm), canonicalTraversal hn hm, rfl⟩
  have hfin : (Set.range (traversalCost π σ)).Finite := Set.finite_range _
  have hmem : dtw π σ ∈ Set.range (traversalCost π σ) :=
    hfin.isClosed.csInf_mem hne hfin.bddBelow
  exact hmem

theorem dtw_le_traversalCost {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (T : Traversal n m) :
    dtw π σ ≤ traversalCost π σ T :=
  csInf_le (Set.finite_range _).bddBelow ⟨T, rfl⟩

theorem dtw_nonneg {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    0 ≤ dtw π σ := by
  obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π σ
  rw [← hT]
  exact traversalCost_nonneg π σ T

/-- The distance between the first vertices bounds `d_DTW(π, σ)` from below. -/
theorem norm_start_le_dtw {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    ‖π ⟨0, hn⟩ - σ ⟨0, hm⟩‖ ≤ dtw π σ := by
  obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π σ
  rw [← hT]
  exact norm_le_traversalCost_of_mem π σ T (T.mem_start hn hm)

/-- Dynamic Time Warping under translation `d_DTW^T(π, σ) = inf_{τ} d_DTW(π, σ + τ)`
(`main.tex:251`). -/
noncomputable def dtwt {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) : ℝ :=
  sInf (Set.range fun τ : E => dtw π (translateCurve σ τ))

theorem dtwt_le_dtw {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) (τ : E) :
    dtwt π σ ≤ dtw π (translateCurve σ τ) := by
  refine csInf_le ?_ ⟨τ, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨τ', rfl⟩
  exact dtw_nonneg hn hm π (translateCurve σ τ')

theorem dtwt_nonneg {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    0 ≤ dtwt π σ := by
  refine le_csInf ⟨dtw π (translateCurve σ 0), 0, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  exact dtw_nonneg hn hm π (translateCurve σ τ)

theorem le_dtwt_of_forall {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) {c : ℝ}
    (h : ∀ τ : E, c ≤ dtw π (translateCurve σ τ)) :
    c ≤ dtwt π σ := by
  refine le_csInf ⟨dtw π (translateCurve σ 0), 0, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  exact h τ

/-- Translation invariance of `dtwt` in the second argument. -/
theorem dtwt_translateCurve_right {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (τ₀ : E) :
    dtwt π (translateCurve σ τ₀) = dtwt π σ := by
  unfold dtwt
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ₀ + τ, by rw [translateCurve_add]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨-τ₀ + τ, by rw [translateCurve_add, add_neg_cancel_left]⟩

/-! ### Lemma `lem:lipschitz` (`main.tex:255-257`) and Lemma `lem:2n-approx` (`main.tex:260-262`) -/

private theorem traversalCost_translate_le {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) (τ₁ τ₂ : E) (T : Traversal n m) :
    traversalCost π (translateCurve σ τ₁) T ≤
      traversalCost π (translateCurve σ τ₂) T + ((n + m - 1 : ℕ) : ℝ) * ‖τ₁ - τ₂‖ := by
  have hstep : ∀ p : Fin n × Fin m,
      ‖π p.1 - (σ p.2 + τ₁)‖ ≤ ‖π p.1 - (σ p.2 + τ₂)‖ + ‖τ₁ - τ₂‖ := fun p => by
    have heq : π p.1 - (σ p.2 + τ₁) = (π p.1 - (σ p.2 + τ₂)) - (τ₁ - τ₂) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hsum : (T.cells.map fun p => ‖π p.1 - (σ p.2 + τ₁)‖).sum ≤
      (T.cells.map fun p => ‖π p.1 - (σ p.2 + τ₂)‖).sum +
        (T.cells.length : ℝ) * ‖τ₁ - τ₂‖ := by
    induction T.cells with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hp := hstep p
      linarith
  have hlen : (T.cells.length : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) := by exact_mod_cast T.length_le
  have hmul : (T.cells.length : ℝ) * ‖τ₁ - τ₂‖ ≤ ((n + m - 1 : ℕ) : ℝ) * ‖τ₁ - τ₂‖ :=
    mul_le_mul_of_nonneg_right hlen (norm_nonneg _)
  unfold traversalCost translateCurve
  linarith

/-- **Lemma 1 (`lem:lipschitz`, `main.tex:255-257`)**, explicit inequality form:
`|d_DTW(π, σ + τ₁) - d_DTW(π, σ + τ₂)| ≤ (n + m - 1) * ‖τ₁ - τ₂‖`. -/
theorem abs_dtw_translate_sub_le {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) (τ₁ τ₂ : E) :
    |dtw π (translateCurve σ τ₁) - dtw π (translateCurve σ τ₂)| ≤
      ((n + m - 1 : ℕ) : ℝ) * ‖τ₁ - τ₂‖ := by
  have hone : ∀ a b : E,
      dtw π (translateCurve σ a) ≤
        dtw π (translateCurve σ b) + ((n + m - 1 : ℕ) : ℝ) * ‖a - b‖ := fun a b => by
    obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π (translateCurve σ b)
    calc
      dtw π (translateCurve σ a) ≤ traversalCost π (translateCurve σ a) T :=
        dtw_le_traversalCost _ _ T
      _ ≤ traversalCost π (translateCurve σ b) T + ((n + m - 1 : ℕ) : ℝ) * ‖a - b‖ :=
        traversalCost_translate_le π σ a b T
      _ = dtw π (translateCurve σ b) + ((n + m - 1 : ℕ) : ℝ) * ‖a - b‖ := by rw [hT]
  rw [abs_le]
  constructor
  · have h2 := hone τ₂ τ₁
    rw [norm_sub_rev] at h2
    linarith
  · have h1 := hone τ₁ τ₂
    linarith

/-- **Lemma 1 (`lem:lipschitz`, `main.tex:255-257`)**:
`τ ↦ d_DTW(π, σ + τ)` is `(n + m - 1)`-Lipschitz. -/
theorem dtw_lipschitzWith {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    LipschitzWith ((n + m - 1 : ℕ) : ℝ≥0) (fun τ : E => dtw π (translateCurve σ τ)) := by
  refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  exact abs_dtw_translate_sub_le hn hm π σ τ₁ τ₂

/-- The initial alignment translation `τ_start = π_1 - σ_1` (`main.tex:261`). -/
@[expose] def tauStart {E : Type*} [Sub E] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve E n) (σ : Curve E m) : E :=
  π ⟨0, hn⟩ - σ ⟨0, hm⟩

/-- Evaluation formula for `tauStart`. -/
theorem tauStart_eq {E : Type*} [Sub E] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve E n) (σ : Curve E m) :
    tauStart hn hm π σ = π ⟨0, hn⟩ - σ ⟨0, hm⟩ := rfl

/-- **Lemma 2 (`lem:2n-approx`, `main.tex:260-262`)**:
`d_DTW(π, σ + τ_start) ≤ (n + m) * d_DTW^T(π, σ)`. -/
theorem dtw_tauStart_le {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    dtw π (translateCurve σ (tauStart hn hm π σ)) ≤ ((n + m : ℕ) : ℝ) * dtwt π σ := by
  have hforall : ∀ τ : E,
      dtw π (translateCurve σ (tauStart hn hm π σ)) ≤
        ((n + m : ℕ) : ℝ) * dtw π (translateCurve σ τ) := fun τ => by
    have hfirst : ‖tauStart hn hm π σ - τ‖ ≤ dtw π (translateCurve σ τ) := by
      have heq : tauStart hn hm π σ - τ = π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ) := by
        simp [tauStart, sub_sub]
      rw [heq]
      exact norm_start_le_dtw hn hm π (translateCurve σ τ)
    have hlip := abs_dtw_translate_sub_le hn hm π σ (tauStart hn hm π σ) τ
    have hsub : dtw π (translateCurve σ (tauStart hn hm π σ)) - dtw π (translateCurve σ τ) ≤
        ((n + m - 1 : ℕ) : ℝ) * ‖tauStart hn hm π σ - τ‖ := (abs_le.mp hlip).2
    have hcast : (((n + m - 1 : ℕ) : ℝ)) + 1 = ((n + m : ℕ) : ℝ) := by
      have h1 : 1 ≤ n + m := by omega
      rw [Nat.cast_sub h1]
      simp
    have hmul : ((n + m - 1 : ℕ) : ℝ) * ‖tauStart hn hm π σ - τ‖ ≤
        ((n + m - 1 : ℕ) : ℝ) * dtw π (translateCurve σ τ) :=
      mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)
    have hcomb : ((n + m - 1 : ℕ) : ℝ) * dtw π (translateCurve σ τ) +
        dtw π (translateCurve σ τ) = ((n + m : ℕ) : ℝ) * dtw π (translateCurve σ τ) := by
      rw [← hcast]; ring
    linarith
  have hpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
  rw [← div_le_iff₀' hpos]
  refine le_csInf ⟨dtw π (translateCurve σ 0), 0, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  rw [div_le_iff₀' hpos]
  exact hforall τ

/-- In any proper normed space (such as `ℝ^d` with an `L_p` norm), the infimum defining
`d_DTW^T(π, σ)` is attained by an optimal translation `τ*`. -/
theorem exists_optimal_translation {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    ∃ τ : E, dtw π (translateCurve σ τ) = dtwt π σ := by
  let f : E → ℝ := fun τ => dtw π (translateCurve σ τ)
  let τ₀ : E := tauStart hn hm π σ
  let R : ℝ := f τ₀
  have hR_nonneg : 0 ≤ R := dtw_nonneg hn hm π (translateCurve σ τ₀)
  have hcomp : IsCompact (Metric.closedBall τ₀ R) := isCompact_closedBall τ₀ R
  have hne : (Metric.closedBall τ₀ R).Nonempty := ⟨τ₀, Metric.mem_closedBall_self hR_nonneg⟩
  have hcont : Continuous f := (dtw_lipschitzWith hn hm π σ).continuous
  obtain ⟨τstar, hτstar_mem, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨τstar, le_antisymm ?_ (dtwt_le_dtw hn hm π σ τstar)⟩
  refine le_csInf ⟨f 0, 0, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  by_cases hball : τ ∈ Metric.closedBall τ₀ R
  · exact hmin hball
  · have hgt : R < ‖τ - τ₀‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hfirst : ‖τ - τ₀‖ ≤ f τ := by
      have heq : ‖τ - τ₀‖ = ‖π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ)‖ := by
        rw [norm_sub_rev]
        congr 1
        simp [τ₀, tauStart, sub_sub]
      rw [heq]
      exact norm_start_le_dtw hn hm π (translateCurve σ τ)
    have hτ₀_in : τ₀ ∈ Metric.closedBall τ₀ R := Metric.mem_closedBall_self hR_nonneg
    exact (hmin hτ₀_in).trans (hgt.le.trans hfirst)

/-- Specialization of `exists_optimal_translation` to `LpPoint d p = PiLp p (Fin d → ℝ)`. -/
theorem exists_optimal_translation_lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    ∃ τ : LpPoint d p, dtw π (translateCurve σ τ) = dtwt π σ :=
  exists_optimal_translation hn hm π σ

/-- Every pair `(i, j)` visited by a traversal of cost at most `δ` satisfies
`‖(π i - σ j) - τ_start‖ ≤ δ`. -/
theorem norm_pair_sub_tauStart_le_of_traversalCost_le {E : Type*} [SeminormedAddCommGroup E]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) (τ : E)
    (T : Traversal n m) {δ : ℝ} (hcost : traversalCost π (translateCurve σ τ) T ≤ δ)
    {p : Fin n × Fin m} (hp : p ∈ T.cells) :
    ‖(π p.1 - σ p.2) - tauStart hn hm π σ‖ ≤ δ := by
  by_cases hp0 : p = (⟨0, hn⟩, ⟨0, hm⟩)
  · subst hp0
    have hδ : 0 ≤ δ := (traversalCost_nonneg π (translateCurve σ τ) T).trans hcost
    simpa [tauStart] using hδ
  · have hstart : (⟨0, hn⟩, ⟨0, hm⟩) ∈ T.cells := T.mem_start hn hm
    have htwo : ‖π p.1 - (σ p.2 + τ)‖ + ‖π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ)‖ ≤
        traversalCost π (translateCurve σ τ) T := by
      have hsub :
          ({p, (⟨0, hn⟩, ⟨0, hm⟩)} : Finset (Fin n × Fin m)) ⊆ T.cells.toFinset := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact List.mem_toFinset.mpr hp
        · exact List.mem_toFinset.mpr hstart
      have hsum_eq : traversalCost π (translateCurve σ τ) T =
          ∑ q ∈ T.cells.toFinset, ‖π q.1 - (σ q.2 + τ)‖ := by
        unfold traversalCost translateCurve
        rw [← List.sum_toFinset _ T.nodup]
      rw [hsum_eq]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun q _ _ => norm_nonneg (π q.1 - (σ q.2 + τ))
      rw [Finset.sum_pair hp0] at hle
      exact hle
    have htri : ‖(π p.1 - σ p.2) - tauStart hn hm π σ‖ ≤
        ‖π p.1 - (σ p.2 + τ)‖ + ‖π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ)‖ := by
      have heq : (π p.1 - σ p.2) - tauStart hn hm π σ =
          (π p.1 - (σ p.2 + τ)) - (π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ)) := by
        simp only [tauStart]; abel
      rw [heq]
      exact norm_sub_le _ _
    exact htri.trans (htwo.trans hcost)

/-! ### Node-weighted directed grid graph `G_DTW` (`main.tex:265-273`) -/

/-- The cost of a traversal `T` in the node-weighted directed grid graph `G_DTW` with weights
`w`. -/
@[expose] def nodePathCost {n m : ℕ} (w : Fin n × Fin m → ℝ) (T : Traversal n m) : ℝ :=
  (T.cells.map w).sum

/-- Sum expression for `nodePathCost`. -/
theorem nodePathCost_eq_sum {n m : ℕ} (w : Fin n × Fin m → ℝ) (T : Traversal n m) :
    nodePathCost w T = (T.cells.map w).sum := rfl

/-- Shortest node-weighted path distance from `(0, 0)` to `(n - 1, m - 1)` in `G_DTW`. -/
noncomputable def gridGraphDist {n m : ℕ} (w : Fin n × Fin m → ℝ) : ℝ :=
  sInf (Set.range (nodePathCost w))

theorem exists_optimal_gridPath {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (w : Fin n × Fin m → ℝ) :
    ∃ T : Traversal n m, nodePathCost w T = gridGraphDist w := by
  have hne : (Set.range (nodePathCost w)).Nonempty :=
    ⟨nodePathCost w (canonicalTraversal hn hm), canonicalTraversal hn hm, rfl⟩
  have hfin : (Set.range (nodePathCost w)).Finite := Set.finite_range _
  exact hfin.isClosed.csInf_mem hne hfin.bddBelow

theorem gridGraphDist_le_nodePathCost {n m : ℕ} (w : Fin n × Fin m → ℝ) (T : Traversal n m) :
    gridGraphDist w ≤ nodePathCost w T :=
  csInf_le (Set.finite_range _).bddBelow ⟨T, rfl⟩

/-- `d_DTW(π, σ)` equals the shortest node-weighted path distance in `G_DTW` with
`w(i, j) = ‖π_i - σ_j‖` (`main.tex:272-273`). -/
theorem gridGraphDist_eq_dtw {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (π : Curve E n) (σ : Curve E m) :
    gridGraphDist (fun p : Fin n × Fin m => ‖π p.1 - σ p.2‖) = dtw π σ := by
  unfold gridGraphDist dtw nodePathCost traversalCost
  rfl

/-- Monotonicity of `gridGraphDist` in node weights. -/
theorem gridGraphDist_mono {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {w₁ w₂ : Fin n × Fin m → ℝ} (h : ∀ p, w₁ p ≤ w₂ p) :
    gridGraphDist w₁ ≤ gridGraphDist w₂ := by
  obtain ⟨T, hT⟩ := exists_optimal_gridPath hn hm w₂
  rw [← hT]
  refine (gridGraphDist_le_nodePathCost w₁ T).trans ?_
  unfold nodePathCost
  exact List.sum_le_sum fun p _ => h p

/-- Scaling invariance of `gridGraphDist` by a nonnegative scalar `c`. -/
theorem gridGraphDist_smul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (w : Fin n × Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    gridGraphDist (fun p => c * w p) = c * gridGraphDist w := by
  have hcost : ∀ T : Traversal n m, nodePathCost (fun p => c * w p) T = c * nodePathCost w T := by
    intro T
    unfold nodePathCost
    induction T.cells with
    | nil => simp
    | cons p l ih => simp [ih, mul_add]
  obtain ⟨T₁, hT₁⟩ := exists_optimal_gridPath hn hm (fun p => c * w p)
  obtain ⟨T₂, hT₂⟩ := exists_optimal_gridPath hn hm w
  apply le_antisymm
  · calc
      gridGraphDist (fun p => c * w p) ≤ nodePathCost (fun p => c * w p) T₂ :=
        gridGraphDist_le_nodePathCost _ T₂
      _ = c * nodePathCost w T₂ := hcost T₂
      _ = c * gridGraphDist w := by rw [hT₂]
  · calc
      c * gridGraphDist w ≤ c * nodePathCost w T₁ :=
        mul_le_mul_of_nonneg_left (gridGraphDist_le_nodePathCost w T₁) hc
      _ = nodePathCost (fun p => c * w p) T₁ := (hcost T₁).symm
      _ = gridGraphDist (fun p => c * w p) := hT₁

/-- Approximate node-weight stability (`main.tex:367-370`):
if `w(p) / (1 + ε) ≤ w'(p) ≤ (1 + ε) * w(p)` for all nodes `p`, then the shortest path distance
changes by at most a factor `1 + ε`. -/
theorem gridGraphDist_approx_weights {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {w w' : Fin n × Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlo : ∀ p, w p / (1 + ε) ≤ w' p) (hhi : ∀ p, w' p ≤ (1 + ε) * w p) :
    gridGraphDist w / (1 + ε) ≤ gridGraphDist w' ∧
      gridGraphDist w' ≤ (1 + ε) * gridGraphDist w := by
  have h1 : 0 < 1 + ε := by linarith
  constructor
  · have hinv : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr h1.le
    have hm1 := gridGraphDist_mono hn hm (w₁ := fun p => (1 + ε)⁻¹ * w p) (w₂ := w')
      fun p => by simpa [div_eq_inv_mul] using hlo p
    rw [gridGraphDist_smul hn hm w hinv, ← div_eq_inv_mul] at hm1
    exact hm1
  · have hm2 := gridGraphDist_mono hn hm (w₁ := w') (w₂ := fun p => (1 + ε) * w p) hhi
    rw [gridGraphDist_smul hn hm w h1.le] at hm2
    exact hm2

/-! ### Exact `O(nm)` dynamic programming on `G_DTW` -/

/-- Dynamic programming table entry `dp(i, j)` equal to the minimum node-weighted path cost from
`(0, 0)` to `(i, j)` in `G_DTW`. -/
def dtwDPVal {n m : ℕ} (w : Fin n × Fin m → ℝ) : (i : ℕ) → (j : ℕ) → i < n → j < m → ℝ
  | 0, 0, hi, hj => w (⟨0, hi⟩, ⟨0, hj⟩)
  | i' + 1, 0, hi, hj => w (⟨i' + 1, hi⟩, ⟨0, hj⟩) + dtwDPVal w i' 0 (by omega) hj
  | 0, j' + 1, hi, hj => w (⟨0, hi⟩, ⟨j' + 1, hj⟩) + dtwDPVal w 0 j' hi (by omega)
  | i' + 1, j' + 1, hi, hj =>
    w (⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩) +
      min (dtwDPVal w i' (j' + 1) (by omega) hj)
        (min (dtwDPVal w (i' + 1) j' hi (by omega))
          (dtwDPVal w i' j' (by omega) (by omega)))

/-- The DP value at `(n - 1, m - 1)` for `0 < n, 0 < m`. -/
def dtwDP {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : Fin n × Fin m → ℝ) : ℝ :=
  dtwDPVal w (n - 1) (m - 1) (by omega) (by omega)

/-- Timed `O(nm)` DP computation returning `dtwDP hn hm w` with explicit step count `3 * n * m`. -/
def dtwDPTimed {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : Fin n × Fin m → ℝ) : TimeM ℕ ℝ :=
  ⟨dtwDP hn hm w, 3 * n * m⟩

/-- A valid DTW prefix path from `(0, 0)` to `(i, j)`. -/
private structure IsPrefixPath (n m : ℕ) (i : Fin n) (j : Fin m)
    (l : List (Fin n × Fin m)) : Prop where
  nonempty : l ≠ []
  head_eq : l.head nonempty = (⟨0, by have := i.isLt; omega⟩, ⟨0, by have := j.isLt; omega⟩)
  last_eq : l.getLast nonempty = (i, j)
  chain : l.IsChain IsDTWStep

private theorem dtwDPVal_le_prefixPath {n m : ℕ} (w : Fin n × Fin m → ℝ) :
    ∀ (l : List (Fin n × Fin m)) (i : Fin n) (j : Fin m),
      IsPrefixPath n m i j l → dtwDPVal w i.val j.val i.isLt j.isLt ≤ (l.map w).sum := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro i j h; exact absurd rfl h.nonempty
  | append_singleton l p ih =>
    intro i j h
    have hlast : p = (i, j) := by
      have := h.last_eq
      rwa [List.getLast_append_singleton] at this
    subst hlast
    cases l with
    | nil =>
      have hhead : (i, j) = (⟨0, by have := i.isLt; omega⟩, ⟨0, by have := j.isLt; omega⟩) := by
        simpa using h.head_eq
      rcases i with ⟨iv, hi⟩
      rcases j with ⟨jv, hj⟩
      have hi0 : iv = 0 := congrArg (fun x => x.1.val) hhead
      have hj0 : jv = 0 := congrArg (fun x => x.2.val) hhead
      subst hi0; subst hj0
      simp [dtwDPVal]
    | cons a t =>
      have hne_pre : a :: t ≠ [] := List.cons_ne_nil _ _
      let prev := (a :: t).getLast hne_pre
      have hchain_split : (a :: t).IsChain IsDTWStep ∧ IsDTWStep prev (i, j) := by
        have hch := h.chain
        rw [List.isChain_append] at hch
        refine ⟨hch.1, ?_⟩
        exact hch.2.2 prev (List.getLast?_eq_some_getLast hne_pre) (i, j) rfl
      have hpre : IsPrefixPath n m prev.1 prev.2 (a :: t) := {
        nonempty := hne_pre
        head_eq := by
          have := h.head_eq
          rwa [List.head_append_of_ne_nil hne_pre] at this
        last_eq := rfl
        chain := hchain_split.1
      }
      have ih_prev := ih prev.1 prev.2 hpre
      have hsum : (((a :: t) ++ [(i, j)]).map w).sum = ((a :: t).map w).sum + w (i, j) := by
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hsum]
      rcases i with ⟨iv, hi⟩
      rcases j with ⟨jv, hj⟩
      rcases prev with ⟨⟨pv1, hpv1⟩, ⟨pv2, hpv2⟩⟩
      simp only at ih_prev ⊢
      rcases hchain_split.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1; subst h2
        cases jv with
        | zero =>
          simp only [dtwDPVal]
          linarith
        | succ j' =>
          simp only [dtwDPVal]
          have hmin := min_le_left (dtwDPVal w pv1 (j' + 1) (by omega) hj)
            (min (dtwDPVal w (pv1 + 1) j' hi (by omega))
              (dtwDPVal w pv1 j' (by omega) (by omega)))
          linarith
      · simp only at h1 h2
        subst h1; subst h2
        cases iv with
        | zero =>
          simp only [dtwDPVal]
          linarith
        | succ i' =>
          simp only [dtwDPVal]
          have hmin := (min_le_right (dtwDPVal w i' (pv2 + 1) (by omega) hj)
            (min (dtwDPVal w (i' + 1) pv2 hi (by omega))
              (dtwDPVal w i' pv2 (by omega) (by omega)))).trans (min_le_left _ _)
          linarith
      · simp only at h1 h2
        subst h1; subst h2
        simp only [dtwDPVal]
        have hmin := (min_le_right (dtwDPVal w pv1 (pv2 + 1) (by omega) hj)
          (min (dtwDPVal w (pv1 + 1) pv2 hi (by omega))
            (dtwDPVal w pv1 pv2 (by omega) (by omega)))).trans (min_le_right _ _)
        linarith

private theorem exists_prefixPath_eq_dtwDPVal {n m : ℕ} (w : Fin n × Fin m → ℝ) :
    ∀ (iv jv : ℕ) (hi : iv < n) (hj : jv < m),
      ∃ l : List (Fin n × Fin m),
        IsPrefixPath n m ⟨iv, hi⟩ ⟨jv, hj⟩ l ∧ (l.map w).sum = dtwDPVal w iv jv hi hj
  | 0, 0, hi, hj =>
    ⟨[(⟨0, hi⟩, ⟨0, hj⟩)],
      ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩, by simp [dtwDPVal]⟩
  | i' + 1, 0, hi, hj => by
    obtain ⟨l, hl, hsum⟩ := exists_prefixPath_eq_dtwDPVal w i' 0 (by omega) hj
    refine ⟨l ++ [(⟨i' + 1, hi⟩, ⟨0, hj⟩)], ?_, ?_⟩
    · exact {
        nonempty := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _)
        head_eq := by rw [List.head_append_of_ne_nil hl.nonempty]; exact hl.head_eq
        last_eq := List.getLast_append_singleton l
        chain := by
          rw [List.isChain_append]
          refine ⟨hl.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hl.nonempty, hl.last_eq] at hx
          obtain rfl : x = (⟨i', by omega⟩, ⟨0, hj⟩) := Option.some.inj hx.symm
          obtain rfl : y = (⟨i' + 1, hi⟩, ⟨0, hj⟩) := Option.some.inj hy.symm
          exact Or.inl ⟨rfl, rfl⟩
      }
    · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hsum,
        dtwDPVal, add_comm]
  | 0, j' + 1, hi, hj => by
    obtain ⟨l, hl, hsum⟩ := exists_prefixPath_eq_dtwDPVal w 0 j' hi (by omega)
    refine ⟨l ++ [(⟨0, hi⟩, ⟨j' + 1, hj⟩)], ?_, ?_⟩
    · exact {
        nonempty := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _)
        head_eq := by rw [List.head_append_of_ne_nil hl.nonempty]; exact hl.head_eq
        last_eq := List.getLast_append_singleton l
        chain := by
          rw [List.isChain_append]
          refine ⟨hl.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hl.nonempty, hl.last_eq] at hx
          obtain rfl : x = (⟨0, hi⟩, ⟨j', by omega⟩) := Option.some.inj hx.symm
          obtain rfl : y = (⟨0, hi⟩, ⟨j' + 1, hj⟩) := Option.some.inj hy.symm
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      }
    · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hsum,
        dtwDPVal, add_comm]
  | i' + 1, j' + 1, hi, hj => by
    obtain ⟨l1, hl1, hs1⟩ := exists_prefixPath_eq_dtwDPVal w i' (j' + 1) (by omega) hj
    obtain ⟨l2, hl2, hs2⟩ := exists_prefixPath_eq_dtwDPVal w (i' + 1) j' hi (by omega)
    obtain ⟨l3, hl3, hs3⟩ := exists_prefixPath_eq_dtwDPVal w i' j' (by omega) (by omega)
    have mkStep : ∀ {u1 : Fin n} {u2 : Fin m} {l : List (Fin n × Fin m)},
        IsPrefixPath n m u1 u2 l → IsDTWStep (u1, u2) (⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩) →
        IsPrefixPath n m ⟨i' + 1, hi⟩ ⟨j' + 1, hj⟩ (l ++ [(⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩)]) :=
      fun {u1 u2 l} hl hstep => {
        nonempty := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _)
        head_eq := by rw [List.head_append_of_ne_nil hl.nonempty]; exact hl.head_eq
        last_eq := List.getLast_append_singleton l
        chain := by
          rw [List.isChain_append]
          refine ⟨hl.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hl.nonempty, hl.last_eq] at hx
          obtain rfl : x = (u1, u2) := Option.some.inj hx.symm
          obtain rfl : y = (⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩) := Option.some.inj hy.symm
          exact hstep
      }
    let v1 := dtwDPVal w i' (j' + 1) (by omega) hj
    let v2 := dtwDPVal w (i' + 1) j' hi (by omega)
    let v3 := dtwDPVal w i' j' (by omega) (by omega)
    have hmin_cases : min v1 (min v2 v3) = v1 ∨ min v1 (min v2 v3) = v2 ∨
        min v1 (min v2 v3) = v3 := by
      rcases min_choice v1 (min v2 v3) with h | h
      · exact Or.inl h
      · rcases min_choice v2 v3 with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmin_cases with hm1 | hm2 | hm3
    · refine ⟨l1 ++ [(⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩)], mkStep hl1 (Or.inl ⟨rfl, rfl⟩), ?_⟩
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hs1,
        dtwDPVal]
      change v1 + w _ = w _ + min v1 (min v2 v3)
      rw [hm1, add_comm]
    · refine ⟨l2 ++ [(⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩)], mkStep hl2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hs2,
        dtwDPVal]
      change v2 + w _ = w _ + min v1 (min v2 v3)
      rw [hm2, add_comm]
    · refine ⟨l3 ++ [(⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩)], mkStep hl3 (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hs3,
        dtwDPVal]
      change v3 + w _ = w _ + min v1 (min v2 v3)
      rw [hm3, add_comm]

/-- The `O(nm)` DP algorithm computes the exact shortest path distance in `G_DTW`
(`main.tex:273`). -/
theorem dtwDP_eq_gridGraphDist {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (w : Fin n × Fin m → ℝ) :
    dtwDP hn hm w = gridGraphDist w := by
  unfold dtwDP
  apply le_antisymm
  · obtain ⟨T, hT⟩ := exists_optimal_gridPath hn hm w
    rw [← hT]
    exact dtwDPVal_le_prefixPath w T.cells ⟨n - 1, by omega⟩ ⟨m - 1, by omega⟩
      ⟨T.valid.nonempty, T.valid.head_eq, T.valid.last_eq, T.valid.chain⟩
  · obtain ⟨l, hl, hsum⟩ :=
      exists_prefixPath_eq_dtwDPVal w (n - 1) (m - 1) (by omega) (by omega)
    let T : Traversal n m := ⟨l, ⟨hl.nonempty, hl.head_eq, hl.last_eq, hl.chain⟩⟩
    rw [← hsum]
    exact gridGraphDist_le_nodePathCost w T

/-- Exact DP computation of `d_DTW(π, σ)`. -/
theorem dtwDP_eq_dtw {E : Type*} [SeminormedAddCommGroup E] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (π : Curve E n) (σ : Curve E m) :
    dtwDP hn hm (fun p => ‖π p.1 - σ p.2‖) = dtw π σ :=
  dtwDP_eq_gridGraphDist hn hm _

/-! ### Edge-weighted directed grid graph reduction (`main.tex:230, 458`) -/

/-- Vertices of the edge-weighted directed grid graph `G_DTW^E`: `none` is a dedicated source `s`
with a single outgoing edge to `(0, 0)`, and `some p` is grid node `p ∈ [n] × [m]`. -/
abbrev GridVertex (n m : ℕ) : Type := Option (Fin n × Fin m)

/-- Valid directed edges in `G_DTW^E`: `s → (0, 0)` and the horizontal, vertical, and diagonal
grid edges. -/
@[expose] def IsGridEdge {n m : ℕ} (u v : GridVertex n m) : Prop :=
  match u, v with
  | none, some (i, j) => i.val = 0 ∧ j.val = 0
  | some p, some q => IsDTWStep p q
  | _, none => False

/-- The type of directed edges in `G_DTW^E`. -/
@[ext]
structure GridEdge (n m : ℕ) where
  /-- Source vertex of the directed edge. -/
  src : GridVertex n m
  /-- Target vertex of the directed edge. -/
  dst : GridVertex n m
  /-- Proof that `(src, dst)` is a valid directed grid edge. -/
  valid : IsGridEdge src dst

/-- Every node `v ∈ [n] × [m]` has at most `3` incoming edges in `G_DTW^E`. -/
def incomingEdges {n m : ℕ} (v : Fin n × Fin m) : List (GridEdge n m) :=
  (if h : v.1.val = 0 ∧ v.2.val = 0 then
    [⟨none, some v, h⟩]
  else []) ++
  (if hi : 0 < v.1.val then
    [⟨some (⟨v.1.val - 1, by omega⟩, v.2), some v, Or.inl ⟨by dsimp; omega, rfl⟩⟩]
  else []) ++
  (if hj : 0 < v.2.val then
    [⟨some (v.1, ⟨v.2.val - 1, by omega⟩), some v, Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)⟩]
  else []) ++
  (if hij : 0 < v.1.val ∧ 0 < v.2.val then
    [⟨some (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩), some v,
      Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩]
  else [])

/-- Every node `(i, j)` has at least `1` and at most `3` incoming edges. -/
theorem incomingEdges_length_le_three {n m : ℕ} (v : Fin n × Fin m) :
    (incomingEdges v).length ≤ 3 := by
  unfold incomingEdges
  by_cases h0 : v.1.val = 0 ∧ v.2.val = 0
  · rcases h0 with ⟨h1, h2⟩
    simp [h1, h2]
  · simp only [h0, ↓reduceDIte, List.nil_append, List.length_append]
    split_ifs <;> simp

/-- Every incoming edge in `incomingEdges v` targets `some v`. -/
theorem incomingEdges_dst {n m : ℕ} (v : Fin n × Fin m) {e : GridEdge n m}
    (he : e ∈ incomingEdges v) : e.dst = some v := by
  unfold incomingEdges at he
  simp only [List.mem_append] at he
  rcases he with ((h | h) | h) | h <;> split_ifs at h <;> simp_all

/-- Every directed edge targeting `some v` belongs to `incomingEdges v`. -/
theorem mem_incomingEdges_of_dst {n m : ℕ} (v : Fin n × Fin m) (e : GridEdge n m)
    (he : e.dst = some v) : e ∈ incomingEdges v := by
  rcases e with ⟨u, d, hvalid⟩
  simp only at he
  subst he
  unfold incomingEdges
  simp only [List.mem_append]
  cases u with
  | none =>
    left; left; left
    have h0 : v.1.val = 0 ∧ v.2.val = 0 := hvalid
    simp [h0]
  | some p =>
    rcases hvalid with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; right
      have hi : 0 < v.1.val := by omega
      rw [dite_eq_left hi, List.mem_singleton]
      refine GridEdge.ext ?_ rfl
      dsimp only
      congr 1
      ext <;> simp [h1, h2]
    · left; right
      have hj : 0 < v.2.val := by omega
      rw [dite_eq_left hj, List.mem_singleton]
      refine GridEdge.ext ?_ rfl
      dsimp only
      congr 1
      ext <;> simp [h1, h2]
    · right
      have hij : 0 < v.1.val ∧ 0 < v.2.val := ⟨by omega, by omega⟩
      rw [dite_eq_left hij, List.mem_singleton]
      refine GridEdge.ext ?_ rfl
      dsimp only
      congr 1
      ext <;> simp [h1, h2]

/-- Convert node weights `w : Fin n × Fin m → ℝ` into edge weights on `G_DTW^E` by assigning
every incoming edge `(u, some v)` the weight `w v`. -/
@[expose] def nodeToEdgeWeights {n m : ℕ} (w : Fin n × Fin m → ℝ) (e : GridEdge n m) : ℝ :=
  match e.dst with
  | none => 0
  | some v => w v

/-- `nodeToEdgeWeights` assigns `0` to any edge whose target is `none`. -/
theorem nodeToEdgeWeights_none {n m : ℕ} (w : Fin n × Fin m → ℝ) {e : GridEdge n m}
    (he : e.dst = none) : nodeToEdgeWeights w e = 0 := by
  unfold nodeToEdgeWeights; rw [he]

/-- `nodeToEdgeWeights` assigns `w v` to any edge targeting `some v`. -/
theorem nodeToEdgeWeights_some {n m : ℕ} (w : Fin n × Fin m → ℝ) {e : GridEdge n m}
    {v : Fin n × Fin m} (he : e.dst = some v) : nodeToEdgeWeights w e = w v := by
  unfold nodeToEdgeWeights; rw [he]

/-- The edge list of a traversal `T` in `G_DTW^E`, starting with `s → (0, 0)`. -/
private def traversalEdgesAux {n m : ℕ} :
    ∀ (l : List (Fin n × Fin m)), l.IsChain IsDTWStep → List (GridEdge n m)
  | [], _ => []
  | [_], _ => []
  | u :: v :: t, hc =>
    ⟨some u, some v, (List.isChain_cons_cons.mp hc).1⟩ ::
      traversalEdgesAux (v :: t) (List.isChain_cons_cons.mp hc).2

/-- The full list of directed edges traversed by `T` in `G_DTW^E`, starting from `s = none`. -/
def traversalEdges {n m : ℕ} (T : Traversal n m) : List (GridEdge n m) :=
  let hstart := T.valid.head_eq
  ⟨none, some (T.cells.head T.valid.nonempty), by rw [hstart]; exact ⟨rfl, rfl⟩⟩ ::
    traversalEdgesAux T.cells T.valid.chain

/-- The edge-weighted cost of a traversal `T` under edge weights `ew`. -/
@[expose] def edgePathCost {n m : ℕ} (ew : GridEdge n m → ℝ) (T : Traversal n m) : ℝ :=
  (traversalEdges T |>.map ew).sum

/-- Shortest `s`-`t` edge-weighted path distance in `G_DTW^E`. -/
noncomputable def gridEdgeDist {n m : ℕ} (ew : GridEdge n m → ℝ) : ℝ :=
  sInf (Set.range (edgePathCost ew))

private theorem traversalEdgesAux_nodeToEdge {n m : ℕ} (w : Fin n × Fin m → ℝ) :
    ∀ (l : List (Fin n × Fin m)) (hc : l.IsChain IsDTWStep) (hne : l ≠ []),
      w (l.head hne) + ((traversalEdgesAux l hc).map (nodeToEdgeWeights w)).sum = (l.map w).sum
  | [], _, hne => absurd rfl hne
  | [u], _, _ => by simp [traversalEdgesAux]
  | u :: v :: t, hc, _ => by
    have ih := traversalEdgesAux_nodeToEdge w (v :: t) (List.isChain_cons_cons.mp hc).2
      (List.cons_ne_nil _ _)
    simp only [traversalEdgesAux, List.map_cons, List.sum_cons, nodeToEdgeWeights,
      List.head_cons] at ih ⊢
    linarith

/-- Under `nodeToEdgeWeights w`, the edge-weighted path cost equals the node-weighted path cost. -/
theorem edgePathCost_nodeToEdgeWeights {n m : ℕ} (w : Fin n × Fin m → ℝ) (T : Traversal n m) :
    edgePathCost (nodeToEdgeWeights w) T = nodePathCost w T := by
  unfold edgePathCost traversalEdges nodePathCost
  simp only [List.map_cons, List.sum_cons, nodeToEdgeWeights]
  exact traversalEdgesAux_nodeToEdge w T.cells T.valid.chain T.valid.nonempty

/-- Shortest `s`-`t` path distance in the edge-weighted grid graph `G_DTW^E` equals
the shortest node-weighted path distance in `G_DTW` (`main.tex:230, 458`). -/
theorem gridEdgeDist_eq_gridGraphDist {n m : ℕ} (w : Fin n × Fin m → ℝ) :
    gridEdgeDist (nodeToEdgeWeights w) = gridGraphDist w := by
  unfold gridEdgeDist gridGraphDist
  congr 1
  ext x
  simp only [Set.mem_range, edgePathCost_nodeToEdgeWeights]

/-- There exists an optimal traversal achieving `gridEdgeDist ew`. -/
theorem exists_optimal_edgePath {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ew : GridEdge n m → ℝ) :
    ∃ T : Traversal n m, edgePathCost ew T = gridEdgeDist ew := by
  have hne : (Set.range (edgePathCost ew)).Nonempty :=
    ⟨edgePathCost ew (canonicalTraversal hn hm), canonicalTraversal hn hm, rfl⟩
  have hfin : (Set.range (edgePathCost ew)).Finite := Set.finite_range _
  exact hfin.isClosed.csInf_mem hne hfin.bddBelow

/-- Every traversal has edge-weighted cost at least `gridEdgeDist ew`. -/
theorem gridEdgeDist_le_edgePathCost {n m : ℕ} (ew : GridEdge n m → ℝ) (T : Traversal n m) :
    gridEdgeDist ew ≤ edgePathCost ew T :=
  csInf_le (Set.finite_range _).bddBelow ⟨T, rfl⟩

/-- Exact edge-weighted dynamic programming table on the DAG `G_DTW^E`. -/
private def gridEdgeDPVal {n m : ℕ} (ew : GridEdge n m → ℝ) :
    (i j : ℕ) → i < n → j < m → ℝ
  | 0, 0, hi, hj =>
    ew ⟨none, some (⟨0, hi⟩, ⟨0, hj⟩), ⟨rfl, rfl⟩⟩
  | i + 1, 0, hi, hj =>
    gridEdgeDPVal ew i 0 (by omega) hj +
      ew ⟨some (⟨i, by omega⟩, ⟨0, hj⟩), some (⟨i + 1, hi⟩, ⟨0, hj⟩), Or.inl ⟨rfl, rfl⟩⟩
  | 0, j + 1, hi, hj =>
    gridEdgeDPVal ew 0 j hi (by omega) +
      ew ⟨some (⟨0, hi⟩, ⟨j, by omega⟩), some (⟨0, hi⟩, ⟨j + 1, hj⟩),
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | i + 1, j + 1, hi, hj =>
    min (gridEdgeDPVal ew i (j + 1) (by omega) hj +
          ew ⟨some (⟨i, by omega⟩, ⟨j + 1, hj⟩), some (⟨i + 1, hi⟩, ⟨j + 1, hj⟩),
            Or.inl ⟨rfl, rfl⟩⟩)
      (min (gridEdgeDPVal ew (i + 1) j hi (by omega) +
              ew ⟨some (⟨i + 1, hi⟩, ⟨j, by omega⟩), some (⟨i + 1, hi⟩, ⟨j + 1, hj⟩),
                Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        (gridEdgeDPVal ew i j (by omega) (by omega) +
          ew ⟨some (⟨i, by omega⟩, ⟨j, by omega⟩), some (⟨i + 1, hi⟩, ⟨j + 1, hj⟩),
            Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))

/-- Exact `O(nm)` DP computation of the `s`-`t` shortest-path distance in `G_DTW^E` for arbitrary
edge weights `ew`. -/
def gridEdgeDP {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (ew : GridEdge n m → ℝ) : ℝ :=
  gridEdgeDPVal ew (n - 1) (m - 1) (by omega) (by omega)

private theorem traversalEdgesAux_append_singleton {n m : ℕ} (ew : GridEdge n m → ℝ) :
    ∀ (l : List (Fin n × Fin m)) (a : Fin n × Fin m) (hne : l ≠ [])
      (hc : l.IsChain IsDTWStep) (hca : (l ++ [a]).IsChain IsDTWStep)
      (hstep : IsDTWStep (l.getLast hne) a),
      ((traversalEdgesAux (l ++ [a]) hca).map ew).sum =
        ((traversalEdgesAux l hc).map ew).sum + ew ⟨some (l.getLast hne), some a, hstep⟩
  | [], _, hne, _, _, _ => absurd rfl hne
  | [b], a, _, _, _, _ => by
    simp [traversalEdgesAux]
  | b :: c :: cs, a, _, hc, hca, hstep => by
    have ih := traversalEdgesAux_append_singleton ew (c :: cs) a (List.cons_ne_nil c cs)
      (List.isChain_cons_cons.mp hc).2 (List.isChain_cons_cons.mp hca).2 hstep
    simp only [List.cons_append, traversalEdgesAux, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hgl : (b :: c :: cs).getLast (List.cons_ne_nil b (c :: cs)) =
        (c :: cs).getLast (List.cons_ne_nil c cs) := rfl
    simp only [hgl]
    ring

private def prefixEdgeCost {n m : ℕ} (ew : GridEdge n m → ℝ)
    (l : List (Fin n × Fin m)) (hne : l ≠ []) (hc : l.IsChain IsDTWStep)
    (h0 : (l.head hne).1.val = 0 ∧ (l.head hne).2.val = 0) : ℝ :=
  ew ⟨none, some (l.head hne), h0⟩ + ((traversalEdgesAux l hc).map ew).sum

private theorem prefixEdgeCost_append_singleton {n m : ℕ} (ew : GridEdge n m → ℝ)
    (l : List (Fin n × Fin m)) (a : Fin n × Fin m) (hne : l ≠ [])
    (hc : l.IsChain IsDTWStep) (hca : (l ++ [a]).IsChain IsDTWStep)
    (h0 : (l.head hne).1.val = 0 ∧ (l.head hne).2.val = 0)
    (h0a : ((l ++ [a]).head (List.append_ne_nil_of_left_ne_nil hne [a])).1.val = 0 ∧
      ((l ++ [a]).head (List.append_ne_nil_of_left_ne_nil hne [a])).2.val = 0)
    (hstep : IsDTWStep (l.getLast hne) a) :
    prefixEdgeCost ew (l ++ [a]) (List.append_ne_nil_of_left_ne_nil hne [a]) hca h0a =
      prefixEdgeCost ew l hne hc h0 + ew ⟨some (l.getLast hne), some a, hstep⟩ := by
  unfold prefixEdgeCost
  rw [traversalEdgesAux_append_singleton ew l a hne hc hca hstep]
  have hh : (l ++ [a]).head (List.append_ne_nil_of_left_ne_nil hne [a]) = l.head hne :=
    List.head_append_of_ne_nil hne
  have he : ew ⟨none, some ((l ++ [a]).head (List.append_ne_nil_of_left_ne_nil hne [a])), h0a⟩ =
      ew ⟨none, some (l.head hne), h0⟩ := by
    congr 1; exact GridEdge.ext rfl (congrArg some hh)
  rw [he]; ring

private theorem gridEdgeDPVal_le_prefixEdgeCost {n m : ℕ} (ew : GridEdge n m → ℝ) :
    ∀ (l : List (Fin n × Fin m)) (hne : l ≠ []) (hc : l.IsChain IsDTWStep)
      (h0 : (l.head hne).1.val = 0 ∧ (l.head hne).2.val = 0),
      gridEdgeDPVal ew (l.getLast hne).1.val (l.getLast hne).2.val
        (l.getLast hne).1.isLt (l.getLast hne).2.isLt ≤
        prefixEdgeCost ew l hne hc h0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton l a ih =>
    intro hne hc h0
    cases l with
    | nil =>
      simp only [List.nil_append, List.getLast_singleton, prefixEdgeCost, traversalEdgesAux,
        List.map_nil, List.sum_nil, add_zero]
      have ha1 : a.1.val = 0 := h0.1
      have ha2 : a.2.val = 0 := h0.2
      rcases a with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      dsimp only at ha1 ha2
      subst ha1; subst ha2
      simp only [gridEdgeDPVal]
      exact le_rfl
    | cons x xs =>
      have hlne : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hcs := List.isChain_append.mp hc
      have hhead : ((x :: xs) ++ [a]).head hne = (x :: xs).head hlne :=
        List.head_append_of_ne_nil hlne
      have h0' : ((x :: xs).head hlne).1.val = 0 ∧ ((x :: xs).head hlne).2.val = 0 := by
        rwa [← hhead]
      have hstep : IsDTWStep ((x :: xs).getLast hlne) a :=
        hcs.2.2 _ (List.getLast?_eq_some_getLast hlne) a rfl
      rw [prefixEdgeCost_append_singleton ew (x :: xs) a hlne hcs.1 hc h0' h0 hstep]
      have hih := ih hlne hcs.1 h0'
      simp only [List.getLast_append_singleton]
      generalize (x :: xs).getLast hlne = u at hih hstep ⊢
      rcases a with ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩
      rcases u with ⟨⟨ui, hui⟩, ⟨uj, huj⟩⟩
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1; subst h2
        dsimp only at hih ⊢
        cases aj with
        | zero => simp only [gridEdgeDPVal]; linarith
        | succ aj' => simp only [gridEdgeDPVal]; exact (min_le_left _ _).trans (by linarith)
      · simp only at h1 h2
        subst h1; subst h2
        dsimp only at hih ⊢
        cases ai with
        | zero => simp only [gridEdgeDPVal]; linarith
        | succ ai' =>
          simp only [gridEdgeDPVal]
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
      · simp only at h1 h2
        subst h1; subst h2
        dsimp only at hih ⊢
        simp only [gridEdgeDPVal]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

private theorem extend_prefixEdge {n m : ℕ} (ew : GridEdge n m → ℝ)
    (l : List (Fin n × Fin m)) (hne : l ≠ []) (hc : l.IsChain IsDTWStep)
    (h0 : (l.head hne).1.val = 0 ∧ (l.head hne).2.val = 0)
    (a : Fin n × Fin m) (hstep : IsDTWStep (l.getLast hne) a) :
    ∃ (l' : List (Fin n × Fin m)) (hne' : l' ≠ []) (hc' : l'.IsChain IsDTWStep)
      (h0' : (l'.head hne').1.val = 0 ∧ (l'.head hne').2.val = 0),
      l'.getLast hne' = a ∧
      prefixEdgeCost ew l' hne' hc' h0' =
        prefixEdgeCost ew l hne hc h0 + ew ⟨some (l.getLast hne), some a, hstep⟩ := by
  have hc' : (l ++ [a]).IsChain IsDTWStep :=
    List.isChain_append.mpr ⟨hc, List.isChain_singleton _, fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast hne] at hx
      obtain rfl := Option.some.inj hx.symm
      obtain rfl := Option.some.inj hy.symm
      exact hstep⟩
  have hne' : l ++ [a] ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
  have h0' : ((l ++ [a]).head hne').1.val = 0 ∧ ((l ++ [a]).head hne').2.val = 0 := by
    rwa [List.head_append_of_ne_nil hne]
  exact ⟨l ++ [a], hne', hc', h0', List.getLast_append_singleton l,
    prefixEdgeCost_append_singleton ew l a hne hc hc' h0 h0' hstep⟩

private theorem exists_prefixEdge_eq_gridEdgeDPVal {n m : ℕ} (ew : GridEdge n m → ℝ) :
    ∀ (i j : ℕ) (hi : i < n) (hj : j < m),
      ∃ (l : List (Fin n × Fin m)) (hne : l ≠ []) (hc : l.IsChain IsDTWStep)
        (h0 : (l.head hne).1.val = 0 ∧ (l.head hne).2.val = 0),
        l.getLast hne = (⟨i, hi⟩, ⟨j, hj⟩) ∧
        prefixEdgeCost ew l hne hc h0 = gridEdgeDPVal ew i j hi hj := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      intro hi hj
      exact ⟨[(⟨0, hi⟩, ⟨0, hj⟩)], List.cons_ne_nil _ _, List.isChain_singleton _, ⟨rfl, rfl⟩,
        rfl, by simp [prefixEdgeCost, traversalEdgesAux, gridEdgeDPVal]⟩
    | succ j ihj =>
      intro hi hj
      obtain ⟨l, hne, hc, h0, hlast, hcost⟩ := ihj hi (by omega)
      have hs : IsDTWStep (l.getLast hne) (⟨0, hi⟩, ⟨j + 1, hj⟩) := by
        rw [hlast]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨l', hne', hc', h0', hgl', hpc'⟩ :=
        extend_prefixEdge ew l hne hc h0 (⟨0, hi⟩, ⟨j + 1, hj⟩) hs
      refine ⟨l', hne', hc', h0', hgl', ?_⟩
      rw [hpc', hcost]
      simp only [gridEdgeDPVal]
      congr 1; congr 1; exact GridEdge.ext (congrArg some hlast) rfl
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro hi hj
      obtain ⟨l, hne, hc, h0, hlast, hcost⟩ := ihi 0 (by omega) hj
      have hs : IsDTWStep (l.getLast hne) (⟨i + 1, hi⟩, ⟨0, hj⟩) := by
        rw [hlast]; exact Or.inl ⟨rfl, rfl⟩
      obtain ⟨l', hne', hc', h0', hgl', hpc'⟩ :=
        extend_prefixEdge ew l hne hc h0 (⟨i + 1, hi⟩, ⟨0, hj⟩) hs
      refine ⟨l', hne', hc', h0', hgl', ?_⟩
      rw [hpc', hcost]
      simp only [gridEdgeDPVal]
      congr 1; congr 1; exact GridEdge.ext (congrArg some hlast) rfl
    | succ j ihj =>
      intro hi hj
      obtain ⟨l1, hne1, hc1, h01, hlast1, hcost1⟩ := ihi (j + 1) (by omega) hj
      obtain ⟨l2, hne2, hc2, h02, hlast2, hcost2⟩ := ihj hi (by omega)
      obtain ⟨l3, hne3, hc3, h03, hlast3, hcost3⟩ := ihi j (by omega) (by omega)
      let a : Fin n × Fin m := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
      let v1 := gridEdgeDPVal ew i (j + 1) (by omega) hj +
        ew ⟨some (⟨i, by omega⟩, ⟨j + 1, hj⟩), some a, Or.inl ⟨rfl, rfl⟩⟩
      let v2 := gridEdgeDPVal ew (i + 1) j hi (by omega) +
        ew ⟨some (⟨i + 1, hi⟩, ⟨j, by omega⟩), some a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      let v3 := gridEdgeDPVal ew i j (by omega) (by omega) +
        ew ⟨some (⟨i, by omega⟩, ⟨j, by omega⟩), some a, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      have hmin : min v1 (min v2 v3) = v1 ∨ min v1 (min v2 v3) = v2 ∨
          min v1 (min v2 v3) = v3 := by
        rcases min_choice v1 (min v2 v3) with h | h
        · exact Or.inl h
        · rcases min_choice v2 v3 with h' | h'
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      simp only [gridEdgeDPVal]
      rcases hmin with h | h | h
      · have hs : IsDTWStep (l1.getLast hne1) a := by rw [hlast1]; exact Or.inl ⟨rfl, rfl⟩
        obtain ⟨l', hne', hc', h0', hgl', hpc'⟩ := extend_prefixEdge ew l1 hne1 hc1 h01 a hs
        refine ⟨l', hne', hc', h0', hgl', ?_⟩
        rw [hpc', hcost1, h]; dsimp only [v1]
        congr 1; congr 1; exact GridEdge.ext (congrArg some hlast1) rfl
      · have hs : IsDTWStep (l2.getLast hne2) a := by
          rw [hlast2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨l', hne', hc', h0', hgl', hpc'⟩ := extend_prefixEdge ew l2 hne2 hc2 h02 a hs
        refine ⟨l', hne', hc', h0', hgl', ?_⟩
        rw [hpc', hcost2, h]; dsimp only [v2]
        congr 1; congr 1; exact GridEdge.ext (congrArg some hlast2) rfl
      · have hs : IsDTWStep (l3.getLast hne3) a := by
          rw [hlast3]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        obtain ⟨l', hne', hc', h0', hgl', hpc'⟩ := extend_prefixEdge ew l3 hne3 hc3 h03 a hs
        refine ⟨l', hne', hc', h0', hgl', ?_⟩
        rw [hpc', hcost3, h]; dsimp only [v3]
        congr 1; congr 1; exact GridEdge.ext (congrArg some hlast3) rfl

/-- The `O(nm)` edge-weighted DP computes the exact shortest `s`-`t` path distance in `G_DTW^E`. -/
theorem gridEdgeDP_eq_gridEdgeDist {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ew : GridEdge n m → ℝ) :
    gridEdgeDP hn hm ew = gridEdgeDist ew := by
  unfold gridEdgeDP
  apply le_antisymm
  · obtain ⟨T, hT⟩ := exists_optimal_edgePath hn hm ew
    rw [← hT]
    have hle := gridEdgeDPVal_le_prefixEdgeCost ew T.cells T.valid.nonempty T.valid.chain
      (by rw [T.valid.head_eq]; exact ⟨rfl, rfl⟩)
    have hpc : prefixEdgeCost ew T.cells T.valid.nonempty T.valid.chain
        (by rw [T.valid.head_eq]; exact ⟨rfl, rfl⟩) = edgePathCost ew T := by
      unfold prefixEdgeCost edgePathCost traversalEdges
      simp only [List.map_cons, List.sum_cons]
    rw [hpc] at hle
    have hgl : T.cells.getLast T.valid.nonempty = (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) :=
      T.valid.last_eq
    have h1 : (T.cells.getLast T.valid.nonempty).1.val = n - 1 := congrArg (fun x => x.1.val) hgl
    have h2 : (T.cells.getLast T.valid.nonempty).2.val = m - 1 := congrArg (fun x => x.2.val) hgl
    simpa only [h1, h2] using hle
  · obtain ⟨l, hne, hc, h0, hlast, hcost⟩ :=
      exists_prefixEdge_eq_gridEdgeDPVal ew (n - 1) (m - 1) (by omega) (by omega)
    have hhead : l.head hne = (⟨0, hn⟩, ⟨0, hm⟩) := by
      ext <;> [exact h0.1; exact h0.2]
    let T : Traversal n m := ⟨l, ⟨hne, hhead, hlast, hc⟩⟩
    have hpc : prefixEdgeCost ew l hne hc h0 = edgePathCost ew T := by
      unfold prefixEdgeCost edgePathCost traversalEdges
      simp only [List.map_cons, List.sum_cons]
      rfl
    rw [← hcost, hpc]
    exact gridEdgeDist_le_edgePathCost ew T

end Papers.arxiv_2203_07898
