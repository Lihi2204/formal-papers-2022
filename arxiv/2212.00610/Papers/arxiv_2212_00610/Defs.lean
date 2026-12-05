module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.TToneColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Shared Definitions and Combinatorial Helpers for `arXiv:2212.00610v1`

Paper-specific graph constructions, path-chromatic sum formulas, shortest-path distance formulas for
`pathGraph`, `cycleGraph`, and `pathGraph m □ pathGraph n`, and $\ell$-thread predicates used across
the formalization of Cranston–LaFayette (`arXiv:2212.00610v1`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Path Coloring Sum Formula $K_t(n) = \sum_{i=0}^{n-1} \max(0, t - \binom{i}{2})$ -/

/-- Exact $t$-tone chromatic number formula for the path `pathGraph n`:
`∑ i ∈ Finset.range n, (t - i.choose 2)`. -/
@[expose] def pathBound (t n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (t - i.choose 2)

lemma pathBound_def (t n : ℕ) :
    pathBound t n = ∑ i ∈ Finset.range n, (t - i.choose 2) := rfl

/-- Integer `max 0 (t - binom(i, 2))` characterization of `pathBound t n`. -/
theorem pathBound_eq_sum_max_zero (t n : ℕ) :
    (pathBound t n : ℤ) = ∑ i ∈ Finset.range n, max (0 : ℤ) ((t : ℤ) - (i.choose 2 : ℤ)) := by
  rw [pathBound_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.choose 2 ≤ t
  · have hz : (0 : ℤ) ≤ (t : ℤ) - (i.choose 2 : ℤ) := by omega
    rw [max_eq_right hz]
    omega
  · have hz : (t : ℤ) - (i.choose 2 : ℤ) ≤ 0 := by omega
    rw [max_eq_left hz]
    have h0 : t - i.choose 2 = 0 := by omega
    simp [h0]

@[simp]
lemma pathBound_zero (t : ℕ) : pathBound t 0 = 0 := by simp [pathBound_def]

lemma pathBound_succ (t n : ℕ) : pathBound t (n + 1) = pathBound t n + (t - n.choose 2) := by
  simp [pathBound_def, Finset.sum_range_succ]

lemma pathBound_mono_n (t : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    pathBound t n₁ ≤ pathBound t n₂ := by
  rw [pathBound_def, pathBound_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma pathBound_stabilizes (t : ℕ) {m n : ℕ} (hm : t ≤ m.choose 2) (hmn : m ≤ n) :
    pathBound t n = pathBound t m := by
  rw [pathBound_def, pathBound_def]
  refine (Finset.sum_subset (Finset.range_mono hmn) fun i hi hn ↦ ?_).symm
  rw [Finset.mem_range] at hi hn
  have him : m ≤ i := by omega
  have hle : m.choose 2 ≤ i.choose 2 := Nat.choose_le_choose 2 him
  omega

private lemma le_choose_two_self_succ (t : ℕ) : t ≤ (t + 1).choose 2 := by
  rcases t with _ | k
  · simp
  · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le zero_lt_two]
    have hmul : 2 * (k + 1) ≤ (k + 1 + 1) * (k + 1 + 1 - 1) := by
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      exact Nat.mul_le_mul_right (k + 1) (by omega)
    linarith

/-- Computable auxiliary search for `pathThreshold t`, starting at `m`. -/
@[expose] def pathThresholdFrom (t m : ℕ) : ℕ :=
  if t ≤ (m + 1).choose 2 then m
  else if m < t then pathThresholdFrom t (m + 1)
  else m
termination_by t - m

private lemma le_choose_two_pathThresholdFrom_succ {t m : ℕ} (hm : m ≤ t) :
    t ≤ (pathThresholdFrom t m + 1).choose 2 := by
  unfold pathThresholdFrom
  split_ifs with h1 h2
  · exact h1
  · exact le_choose_two_pathThresholdFrom_succ (t := t) (m := m + 1) (by omega)
  · have hmt : m = t := by omega
    rw [hmt]
    exact le_choose_two_self_succ t
termination_by t - m

private lemma choose_two_pathThresholdFrom_lt {t m : ℕ} (hmlt : m.choose 2 < t) :
    (pathThresholdFrom t m).choose 2 < t := by
  unfold pathThresholdFrom
  split_ifs with h1 h2
  · exact hmlt
  · exact choose_two_pathThresholdFrom_lt (t := t) (m := m + 1) (by omega)
  · exact hmlt
termination_by t - m

/-- Threshold parameter `m` satisfying `m.choose 2 < t ≤ (m + 1).choose 2` (and `0` for `t = 0`).
-/
@[expose] def pathThreshold (t : ℕ) : ℕ :=
  pathThresholdFrom t 0

lemma le_choose_two_pathThreshold_succ (t : ℕ) : t ≤ (pathThreshold t + 1).choose 2 :=
  le_choose_two_pathThresholdFrom_succ (Nat.zero_le t)

lemma choose_two_pathThreshold_lt {t : ℕ} (ht : 1 ≤ t) :
    (pathThreshold t).choose 2 < t :=
  choose_two_pathThresholdFrom_lt (by simp; omega)

lemma pathThreshold_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ pathThreshold t := by
  by_contra h0
  have hz : pathThreshold t = 0 := by omega
  have := le_choose_two_pathThreshold_succ t
  rw [hz] at this
  norm_num at this
  omega

lemma pathThreshold_ge_two {t : ℕ} (ht : 2 ≤ t) : 2 ≤ pathThreshold t := by
  by_contra hlt
  have hle : pathThreshold t ≤ 1 := by omega
  have := le_choose_two_pathThreshold_succ t
  have h2 : (pathThreshold t + 1).choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
  norm_num at h2
  omega

/-- The stabilized path chromatic bound `K_t = pathBound t (pathThreshold t + 1)`. -/
@[expose] def K_t (t : ℕ) : ℕ := pathBound t (pathThreshold t + 1)

lemma K_t_def (t : ℕ) : K_t t = pathBound t (pathThreshold t + 1) := rfl

lemma pathBound_eq_K_t {t n : ℕ} (hn : pathThreshold t + 1 ≤ n) :
    pathBound t n = K_t t :=
  pathBound_stabilizes t (le_choose_two_pathThreshold_succ t) hn

lemma pathBound_le_K_t (t n : ℕ) : pathBound t n ≤ K_t t := by
  rcases le_or_gt (pathThreshold t + 1) n with h | h
  · exact (pathBound_eq_K_t h).le
  · exact pathBound_mono_n t h.le

/-- Half-open integer interval list `[a, b)` as `List.range' a (b - a)`. -/
@[expose] def listIco (a b : ℕ) : List ℕ :=
  List.range' a (b - a)

lemma listIco_def (a b : ℕ) : listIco a b = List.range' a (b - a) := rfl

@[simp]
lemma mem_listIco {a b x : ℕ} : x ∈ listIco a b ↔ a ≤ x ∧ x < b := by
  simp only [listIco_def, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩

lemma nodup_listIco (a b : ℕ) : (listIco a b).Nodup :=
  List.nodup_range'

/-! ### 2. Exact Graph Distances on Paths, Cycles, and Grids -/

private lemma pathGraph_adj_diff_eq_one {n : ℕ} {u v : Fin n} (h : (pathGraph n).Adj u v) :
    ((u.val : ℤ) - v.val).natAbs = 1 := by
  rw [pathGraph_adj] at h
  rcases h with h | h <;> omega

private lemma walk_diff_le_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) :
    ((u.val : ℤ) - v.val).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    have h1 := pathGraph_adj_diff_eq_one h
    rw [Walk.length_cons]
    omega

private lemma exists_walk_pathGraph {n : ℕ} :
    ∀ d : ℕ, ∀ u v : Fin n, ((u.val : ℤ) - v.val).natAbs = d →
      ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, hd => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, hd => by
    rcases lt_or_gt_of_ne (by omega : u.val ≠ v.val) with hlt | hgt
    · let u' : Fin n := ⟨u.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj u u' := by rw [pathGraph_adj]; left; rfl
      obtain ⟨w, hw⟩ := exists_walk_pathGraph d u' v (by simp only [u']; omega)
      exact ⟨.cons hadj w, by simp [hw]⟩
    · let u' : Fin n := ⟨u.val - 1, by omega⟩
      have hadj : (pathGraph n).Adj u u' := by rw [pathGraph_adj]; right; simp [u']; omega
      obtain ⟨w, hw⟩ := exists_walk_pathGraph d u' v (by simp only [u']; omega)
      exact ⟨.cons hadj w, by simp [hw]⟩

/-- Exact extended distance on `SimpleGraph.pathGraph n`. -/
theorem pathGraph_edist {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v = (((u.val : ℤ) - v.val).natAbs : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_pathGraph _ u v rfl
    exact w.edist_le.trans_eq (by simp [hw])
  · refine le_iInf fun w ↦ ?_
    exact_mod_cast walk_diff_le_length_pathGraph w

/-- Cyclic shortest-arc distance on `Fin n`: `min (u - v).val (v - u).val`. -/
@[expose] def cycDist {n : ℕ} (u v : Fin n) : ℕ :=
  min (u - v).val (v - u).val

lemma cycDist_def {n : ℕ} (u v : Fin n) :
    cycDist u v = min (u - v).val (v - u).val := rfl

lemma cycDist_comm {n : ℕ} (u v : Fin n) : cycDist u v = cycDist v u := by
  simp [cycDist_def, min_comm]

private lemma cycNorm_succ_le {m : ℕ} (x : Fin (m + 2)) :
    min (x + 1).val (-(x + 1)).val ≤ 1 + min x.val (-x).val := by
  have h1 : (1 : Fin (m + 2)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hx1 : x + 1 = 0
  · rw [hx1]
    simp
  · by_cases hx2 : x = 0
    · rw [hx2, zero_add, h1]
      omega
    · have h_add : (x + 1).val = x.val + 1 := by
        rw [Fin.val_add, h1]
        have hxlt := x.isLt
        rcases lt_or_ge (x.val + 1) (m + 2) with hlt | hge
        · exact Nat.mod_eq_of_lt hlt
        · exfalso
          have hxm : x.val = m + 1 := by omega
          have hzero : (x + 1).val = 0 := by
            rw [Fin.val_add, h1, hxm, show m + 1 + 1 = m + 2 by omega, Nat.mod_self]
          exact hx1 (Fin.ext hzero)
      have hneg_add : (-x).val = (-(x + 1)).val + 1 := by
        have heq : -(x + 1) + 1 = -x := by abel
        have hv := congrArg Fin.val heq
        rw [Fin.val_add, h1] at hv
        have hnlt := (-(x + 1)).isLt
        rcases lt_or_ge ((-(x + 1)).val + 1) (m + 2) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; exact hv.symm
        · exfalso
          have hnm : (-(x + 1)).val = m + 1 := by omega
          have hzero : (-x).val = 0 := by
            rw [← hv, hnm, show m + 1 + 1 = m + 2 by omega, Nat.mod_self]
          exact hx2 (neg_eq_zero.mp (Fin.ext hzero))
      omega

private lemma cycDist_triangle_adj {m : ℕ} {a b c : Fin (m + 2)}
    (h : (cycleGraph (m + 2)).Adj a b) : cycDist a c ≤ 1 + cycDist b c := by
  have hcyc : ∀ x : Fin (m + 2), cycDist x c = min (x - c).val (-(x - c)).val := fun x ↦ by
    simp [cycDist, neg_sub]
  rw [hcyc a, hcyc b]
  rcases cycleGraph_adj.mp h with hab | hba
  · have ha : a - c = (b - c) + 1 := by rw [← hab]; abel
    rw [ha]
    exact cycNorm_succ_le (b - c)
  · have hb : b - c = (a - c) + 1 := by rw [← hba]; abel
    have hstep := cycNorm_succ_le (-(b - c))
    have hneg' : -(b - c) + 1 = -(a - c) := by
      calc -(b - c) + 1 = -(a - c + 1) + 1 := by rw [hb]
        _ = -(a - c) := by abel
    calc min (a - c).val (-(a - c)).val
        = min (-(a - c)).val (a - c).val := min_comm _ _
      _ = min (-(b - c) + 1).val (-(-(b - c) + 1)).val := by rw [hneg', neg_neg]
      _ ≤ 1 + min (-(b - c)).val (-(-(b - c))).val := hstep
      _ = 1 + min (b - c).val (-(b - c)).val := by rw [neg_neg, min_comm]

private lemma cycDist_le_walk_length_cycleGraph {m : ℕ} {u v : Fin (m + 2)}
    (w : (cycleGraph (m + 2)).Walk u v) : cycDist u v ≤ w.length := by
  induction w with
  | nil => simp [cycDist]
  | @cons a b c h p ih =>
    have htri := cycDist_triangle_adj (c := c) h
    rw [Walk.length_cons]
    omega

private lemma fin_ofNat_succ {m : ℕ} (k : ℕ) :
    Fin.ofNat (m + 2) (k + 1) = Fin.ofNat (m + 2) k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  simp only [Fin.val_ofNat]
  simp [Nat.add_mod]

private lemma fin_ofNat_val {m : ℕ} (x : Fin (m + 2)) : Fin.ofNat (m + 2) x.val = x := by
  apply Fin.ext
  simp

private lemma exists_walk_cycleGraph_step_add {m : ℕ} :
    ∀ k : ℕ, ∀ u : Fin (m + 2),
      ∃ w : (cycleGraph (m + 2)).Walk u (u + Fin.ofNat (m + 2) k), w.length = k
  | 0, u => ⟨Walk.copy .nil rfl (by simp), by simp⟩
  | k + 1, u => by
    have h1 : (cycleGraph (m + 2)).Adj u (u + 1) := by
      rw [cycleGraph_adj]; right; abel
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_step_add k (u + 1)
    have heq : (u + 1) + Fin.ofNat (m + 2) k = u + Fin.ofNat (m + 2) (k + 1) := by
      rw [fin_ofNat_succ]; abel
    exact ⟨.cons h1 (w.copy rfl heq), by simp [hw]⟩

private lemma exists_walk_cycleGraph {m : ℕ} (u v : Fin (m + 2)) :
    ∃ w : (cycleGraph (m + 2)).Walk u v, w.length = cycDist u v := by
  by_cases hle : (v - u).val ≤ (u - v).val
  · have hcyc : cycDist u v = (v - u).val := by simp [cycDist, hle]
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_step_add (m := m) (v - u).val u
    have heq : u + Fin.ofNat (m + 2) (v - u).val = v := by
      rw [fin_ofNat_val]; abel
    exact ⟨w.copy rfl heq, by simp [hw, hcyc]⟩
  · have hcyc : cycDist u v = (u - v).val := by simp [cycDist]; omega
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_step_add (m := m) (u - v).val v
    have heq : v + Fin.ofNat (m + 2) (u - v).val = u := by
      rw [fin_ofNat_val]; abel
    exact ⟨(w.copy rfl heq).reverse, by simp [hw, hcyc]⟩

/-- Exact extended distance on `SimpleGraph.cycleGraph n` for `2 ≤ n`. -/
theorem cycleGraph_edist {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).edist u v = (cycDist u v : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_cycleGraph u v
    exact w.edist_le.trans_eq (by simp [hw])
  · refine le_iInf fun w ↦ ?_
    exact_mod_cast cycDist_le_walk_length_cycleGraph w

/-- Exact extended distance on the rectangular grid graph `pathGraph m □ pathGraph n`. -/
theorem boxProd_pathGraph_edist {m n : ℕ} (u v : Fin m × Fin n) :
    (pathGraph m □ pathGraph n).edist u v =
      (Combinatorics.Grid.rectGridDist u v : ℕ∞) := by
  rw [← Combinatorics.Grid.rectGridGraph_eq_boxProd, Combinatorics.Grid.rectGridGraph_edist]

/-! ### 3. The Fat Triangle Graph $H_t$ (Lemma 2.9) -/

/-- Vertex type of the fat triangle graph $H_t$: `3` high-degree branch vertices `Fin 3` plus
`3 * t` degree-$2$ subdivision vertices `Fin 3 × Fin t` grouped along the `3` sides of $K_3$. -/
abbrev FatTriangleV (t : ℕ) : Type := Fin 3 ⊕ (Fin 3 × Fin t)

/-- Adjacency predicate for `fatTriangle t`: vertex `Sum.inr (b, i)` is adjacent precisely to the
two triangle endpoints `Sum.inl b` and `Sum.inl (b + 1)`. -/
@[expose] def fatTriangleAdj (t : ℕ) : FatTriangleV t → FatTriangleV t → Prop
  | Sum.inl a, Sum.inr (b, _) => a = b ∨ a = b + 1
  | Sum.inr (b, _), Sum.inl a => a = b ∨ a = b + 1
  | _, _ => False

/-- The **fat triangle** $H_t$, formed from $K_3$ by replacing each edge with $K_{2, t}$
sharing its high-degree endpoints with the triangle vertices. -/
@[expose] def fatTriangle (t : ℕ) : SimpleGraph (FatTriangleV t) where
  Adj := fatTriangleAdj t
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [fatTriangleAdj] at h ⊢ <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [fatTriangleAdj] at h⟩

instance instDecidableRelFatTriangleAdj (t : ℕ) : DecidableRel (fatTriangle t).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [fatTriangle, fatTriangleAdj] <;> infer_instance

lemma fatTriangle_adj_inl_inr {t : ℕ} (a b : Fin 3) (i : Fin t) :
    (fatTriangle t).Adj (Sum.inl a) (Sum.inr (b, i)) ↔ a = b ∨ a = b + 1 := Iff.rfl

/-- Every degree-$2$ vertex `Sum.inr (b, i)` in `fatTriangle t` has degree `2`. -/
theorem fatTriangle_degree_inr {t : ℕ} (b : Fin 3) (i : Fin t) :
    (fatTriangle t).degree (Sum.inr (b, i)) = 2 := by
  have heq : (fatTriangle t).neighborFinset (Sum.inr (b, i)) =
      {Sum.inl b, Sum.inl (b + 1)} := by
    ext x
    rw [mem_neighborFinset]
    rcases x with a | ⟨b', i'⟩
    · simp [fatTriangle, fatTriangleAdj]
    · simp [fatTriangle, fatTriangleAdj]
  have hne : (Sum.inl b : FatTriangleV t) ≠ Sum.inl (b + 1) := by
    intro h
    have h1 := Sum.inl.inj h
    have h0 : (0 : Fin 3) = 1 := by
      calc (0 : Fin 3) = b - b := (sub_self b).symm
      _ = (b + 1) - b := by rw [← h1]
      _ = 1 := by abel
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_pair hne]

/-- Every high-degree vertex `Sum.inl a` in `fatTriangle t` has degree `2 * t`. -/
theorem fatTriangle_degree_inl {t : ℕ} (a : Fin 3) :
    (fatTriangle t).degree (Sum.inl a) = 2 * t := by
  have heq : (fatTriangle t).neighborFinset (Sum.inl a) =
      (Finset.univ : Finset (Fin t)).image (fun i ↦ (Sum.inr (a, i) : FatTriangleV t)) ∪
        (Finset.univ : Finset (Fin t)).image (fun i ↦ (Sum.inr (a - 1, i) : FatTriangleV t)) := by
    ext x
    rw [mem_neighborFinset]
    rcases x with a' | ⟨b, i⟩
    · simp [fatTriangle, fatTriangleAdj]
    · simp only [fatTriangle, fatTriangleAdj, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro (rfl | rfl)
        · left; exact ⟨i, rfl, rfl⟩
        · right; exact ⟨i, by abel, rfl⟩
      · rintro (⟨j, rfl, rfl⟩ | ⟨j, hba, rfl⟩)
        · left; rfl
        · right; rw [← hba]; abel
  have hne_a : a ≠ a - 1 := by
    intro h
    have h1 : (0 : Fin 3) = 1 := by
      have : a - (a - 1) = 0 := by rw [← h]; abel
      calc (0 : Fin 3) = a - (a - 1) := this.symm
      _ = 1 := by abel
    exact (by decide : (0 : Fin 3) ≠ 1) h1
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin t)).image (fun i ↦ (Sum.inr (a, i) : FatTriangleV t)))
      ((Finset.univ : Finset (Fin t)).image (fun i ↦ (Sum.inr (a - 1, i) : FatTriangleV t))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact hne_a (Prod.mk.inj (Sum.inr.inj hj)).1.symm
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
    Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
    Finset.card_univ, Fintype.card_fin, two_mul]

/-- The maximum degree of `fatTriangle t` is `2 * t` for all `t ≥ 1`. -/
theorem fatTriangle_maxDegree {t : ℕ} (ht : 1 ≤ t) :
    (fatTriangle t).maxDegree = 2 * t := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rcases v with a | ⟨b, i⟩
    · rw [fatTriangle_degree_inl]
    · rw [fatTriangle_degree_inr]; omega
  · have h := (fatTriangle t).degree_le_maxDegree (Sum.inl 0)
    rwa [fatTriangle_degree_inl] at h

/-- Any two distinct degree-$2$ vertices of `fatTriangle t` have extended distance at most `2`. -/
theorem fatTriangle_edist_inr_le_two {t : ℕ} (b₁ b₂ : Fin 3) (i₁ i₂ : Fin t) :
    (fatTriangle t).edist (Sum.inr (b₁, i₁)) (Sum.inr (b₂, i₂)) ≤ 2 := by
  have hcommon : ∃ a : Fin 3,
      (fatTriangle t).Adj (Sum.inr (b₁, i₁)) (Sum.inl a) ∧
      (fatTriangle t).Adj (Sum.inl a) (Sum.inr (b₂, i₂)) := by
    have hadj : ∀ (x y : Fin 3) (j : Fin t),
        (fatTriangle t).Adj (Sum.inr (x, j)) (Sum.inl y) ↔ y = x ∨ y = x + 1 :=
      fun _ _ _ ↦ Iff.rfl
    fin_cases b₁ <;> fin_cases b₂
    all_goals
      first
      | exact ⟨0, (hadj _ 0 i₁).mpr (by decide), (fatTriangle_adj_inl_inr 0 _ i₂).mpr (by decide)⟩
      | exact ⟨1, (hadj _ 1 i₁).mpr (by decide), (fatTriangle_adj_inl_inr 1 _ i₂).mpr (by decide)⟩
      | exact ⟨2, (hadj _ 2 i₁).mpr (by decide), (fatTriangle_adj_inl_inr 2 _ i₂).mpr (by decide)⟩
  obtain ⟨a, h1, h2⟩ := hcommon
  exact (Walk.cons h1 (.cons h2 .nil)).edist_le

/-! ### 4. $\ell$-Threads for Discharging and Reducibility (Lemma 3.4, Theorem 3.5) -/

/-- An **$\ell$-thread** in `G` between endpoints `x` and `y` (`x` and `y` need not be distinct)
is a trail `w : G.Walk x y` of length `ℓ + 1` whose `ℓ` internal vertices `w.getVert 1, ...,
w.getVert ℓ` all have degree `2` in `G`. -/
@[expose] def IsLThread {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) {x y : V} (w : G.Walk x y) : Prop :=
  w.IsTrail ∧ w.length = ℓ + 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ ℓ → G.degree (w.getVert i) = 2

lemma isLThread_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) {x y : V} (w : G.Walk x y) :
    IsLThread G ℓ w =
      (w.IsTrail ∧ w.length = ℓ + 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ ℓ → G.degree (w.getVert i) = 2) :=
  rfl

end Papers.arxiv_2212_00610
