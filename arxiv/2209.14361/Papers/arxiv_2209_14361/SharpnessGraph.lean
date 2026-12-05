module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vašek Chvátal, Ida Kantor, "Metric spaces
   in which many triangles are degenerate", arXiv:2209.14361, https://arxiv.org/abs/2209.14361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2209_14361.AnchorsAndClosure

/-!
# Sharpness Graph Construction for the $\binom{n}{3} - n + 4$ Threshold

Formalization of the graph sharpness construction following Theorem  (`main.tex`,
`lines 129–130` and `line 224`) of Vašek Chvátal and Ida Kantor,
*Metric spaces in which many triangles are degenerate* (`arXiv:2209.14361`):

For every $n \ge 4$, the graph on `Fin n` (`0`-indexed vertices `0, ..., n - 1`) with edges
`{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` and `{i, i + 1}` for `3 ≤ i` and `i + 1 < n` is
connected and induces a finite metric space whose only nondegenerate triangles are `{0, 1, i}`
for `4 ≤ i < n`. Consequently, its degenerate triangles form a `3`-uniform hypergraph (and
set family) on `Fin n` with $\binom{n}{3} - n + 4$ triangles that is neither an anchor nor (for
$n \ge 5$) weakly $K^3_6$-saturated.

## Main declarations

* `Papers.arxiv_2209_14361.sharpnessGraph`,
  `Papers.arxiv_2209_14361.sharpnessGraph_adj_iff`,
  `Papers.arxiv_2209_14361.sharpnessGraph_connected`,
  `Papers.arxiv_2209_14361.sharpnessDist`,
  `Papers.arxiv_2209_14361.sharpnessGraph_dist_eq`,
  `Papers.arxiv_2209_14361.sharpnessGraphMetricSpace`,
  `Papers.arxiv_2209_14361.sharpnessGraphMetricSpace_dist`.
* `Papers.arxiv_2209_14361.not_isDegenerateTriangle_sharpnessGraph_iff`,
  `Papers.arxiv_2209_14361.isDegenerateTriangle_sharpnessGraph_iff`,
  `Papers.arxiv_2209_14361.sharpnessGraphDegenerateHypergraph`,
  `Papers.arxiv_2209_14361.card_edges_sharpnessGraphDegenerateHypergraph`,
  `Papers.arxiv_2209_14361.card_edges_sharpnessGraphDegenerateHypergraph_int`,
  `Papers.arxiv_2209_14361.sharpnessGraphDegenerateSet`,
  `Papers.arxiv_2209_14361.ncard_sharpnessGraphDegenerateSet`,
  `Papers.arxiv_2209_14361.ncard_sharpnessGraphDegenerateSet_int`,
  `Papers.arxiv_2209_14361.not_isMetricAnchor_sharpnessGraphDegenerateHypergraph`,
  `Papers.arxiv_2209_14361.not_isAnchor_sharpnessGraphDegenerateSet`,
  `Papers.arxiv_2209_14361.not_isWeaklyCliqueSaturated_sharpnessGraphDegenerateHypergraph`.
* Arbitrary-carrier sharpness theorems (in `Papers.arxiv_2209_14361`):
  `exists_not_isMetricAnchor_card_edges_eq_choose_sub_add_four`,
  `exists_not_isAnchor_ncard_eq_choose_sub_add_four`,
  `exists_not_isWeaklyCliqueSaturated_six_card_edges_eq_choose_sub_add_four`.

## Source correspondence

`main.tex` (`arXiv:2209.14361`):
* Sharpness remark following Theorem  (`lines 129–130`, `line 224`):
  `sharpnessGraph`, `sharpnessGraph_adj_iff`, `sharpnessGraph_connected`, `sharpnessDist`,
  `sharpnessGraph_dist_eq`, `sharpnessGraphMetricSpace`, `sharpnessGraphMetricSpace_dist`,
  `not_isDegenerateTriangle_sharpnessGraph_iff`, `isDegenerateTriangle_sharpnessGraph_iff`,
  `sharpnessGraphDegenerateHypergraph`, `card_edges_sharpnessGraphDegenerateHypergraph`,
  `card_edges_sharpnessGraphDegenerateHypergraph_int`, `sharpnessGraphDegenerateSet`,
  `ncard_sharpnessGraphDegenerateSet`, `ncard_sharpnessGraphDegenerateSet_int`,
  `not_isMetricAnchor_sharpnessGraphDegenerateHypergraph`,
  `not_isAnchor_sharpnessGraphDegenerateSet`,
  `not_isWeaklyCliqueSaturated_sharpnessGraphDegenerateHypergraph`,
  `exists_not_isMetricAnchor_card_edges_eq_choose_sub_add_four`,
  `exists_not_isAnchor_ncard_eq_choose_sub_add_four`,
  `exists_not_isWeaklyCliqueSaturated_six_card_edges_eq_choose_sub_add_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_14361

open Finset
open Metric
open TauCeti
open TauCeti.UniformHypergraph

section SharpnessGraph

/-- The `n`-vertex sharpness graph on `Fin n` (`0`-indexed vertices `0, ..., n - 1`): edges
`{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` (a four-cycle) together with the path `{i, i + 1}` for
`3 ≤ i` and `i + 1 < n`. -/
def sharpnessGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val ≤ 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
    ((u.val = 2 ∨ u.val = 3) ∧ v.val ≤ 1) ∨
    (3 ≤ u.val ∧ u.val + 1 = v.val) ∨
    (3 ≤ v.val ∧ v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma pair_finset_eq_iff {a b c d : ℕ} (hcd : c ≠ d) :
    ({a, b} : Finset ℕ) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ by simp
    have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ by simp
    have hc : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ by simp
    have hd : d ∈ ({a, b} : Finset ℕ) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b

/-- Unordered-edge characterization of adjacency in `sharpnessGraph n`: `(u, v)` is an edge iff
`{u.val, v.val}` is `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}`, or `{i, i + 1}` with `3 ≤ i` and
`i + 1 < n` (matching `main.tex`, `lines 129–130`, under `0`-indexed vertices). -/
theorem sharpnessGraph_adj_iff {n : ℕ} (u v : Fin n) :
    (sharpnessGraph n).Adj u v ↔
      ({u.val, v.val} : Finset ℕ) = {0, 2} ∨
      ({u.val, v.val} : Finset ℕ) = {0, 3} ∨
      ({u.val, v.val} : Finset ℕ) = {1, 2} ∨
      ({u.val, v.val} : Finset ℕ) = {1, 3} ∨
      ∃ i : ℕ, 3 ≤ i ∧ i + 1 < n ∧ ({u.val, v.val} : Finset ℕ) = {i, i + 1} := by
  have hu := u.isLt
  have hv := v.isLt
  change ((u.val ≤ 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
    ((u.val = 2 ∨ u.val = 3) ∧ v.val ≤ 1) ∨
    (3 ≤ u.val ∧ u.val + 1 = v.val) ∨
    (3 ≤ v.val ∧ v.val + 1 = u.val)) ↔ _
  rw [pair_finset_eq_iff (by decide : (0 : ℕ) ≠ 2),
    pair_finset_eq_iff (by decide : (0 : ℕ) ≠ 3),
    pair_finset_eq_iff (by decide : (1 : ℕ) ≠ 2),
    pair_finset_eq_iff (by decide : (1 : ℕ) ≠ 3)]
  constructor
  · rintro (⟨hu1, hv23⟩ | ⟨hu23, hv1⟩ | ⟨hu3, huv⟩ | ⟨hv3, hvu⟩) <;>
      [omega; omega;
       exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u.val, hu3, by omega,
         (pair_finset_eq_iff (by omega)).mpr (Or.inl ⟨rfl, huv.symm⟩)⟩)));
       exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v.val, hv3, by omega,
         (pair_finset_eq_iff (by omega)).mpr (Or.inr ⟨hvu.symm, rfl⟩)⟩)))]
  · rintro (h02 | h03 | h12 | h13 | ⟨i, hi3, _, hip⟩)
    · omega
    · omega
    · omega
    · omega
    · rw [pair_finset_eq_iff (by omega)] at hip
      omega

private def sharpnessCoord (a : ℕ) : ℕ :=
  if a ≤ 1 then 1 else if a = 2 then 0 else a - 1

private def sharpnessDistVal (a b : ℕ) : ℕ :=
  if a = b then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 2
  else (sharpnessCoord a - sharpnessCoord b) + (sharpnessCoord b - sharpnessCoord a)

/-- Closed-form graph distance in `sharpnessGraph n` (`n ≥ 4`). -/
def sharpnessDist (n : ℕ) (u v : Fin n) : ℕ :=
  sharpnessDistVal u.val v.val

private lemma sharpnessDist_self (n : ℕ) (u : Fin n) : sharpnessDist n u u = 0 := by
  simp [sharpnessDist, sharpnessDistVal]

private lemma sharpnessDistVal_comm (a b : ℕ) :
    sharpnessDistVal a b = sharpnessDistVal b a := by
  simp only [sharpnessDistVal]
  split_ifs <;> omega

private lemma sharpnessDist_comm (n : ℕ) (u v : Fin n) :
    sharpnessDist n u v = sharpnessDist n v u :=
  sharpnessDistVal_comm u.val v.val

private lemma sharpnessGraph_adj_sharpnessDist_le_one {n : ℕ} {x y : Fin n}
    (hxy : (sharpnessGraph n).Adj x y) : sharpnessDist n x y ≤ 1 := by
  change (_ ∨ _ ∨ _ ∨ _) at hxy
  have hx := x.isLt
  have hy := y.isLt
  simp only [sharpnessDist, sharpnessDistVal, sharpnessCoord]
  split_ifs <;> omega

private lemma sharpnessDistVal_triangle (a b c : ℕ) :
    sharpnessDistVal a c ≤ sharpnessDistVal a b + sharpnessDistVal b c := by
  set ca := sharpnessCoord a
  set cb := sharpnessCoord b
  set cc := sharpnessCoord c
  have htri : (ca - cc) + (cc - ca) ≤
      ((ca - cb) + (cb - ca)) + ((cb - cc) + (cc - cb)) := by omega
  have hlb_ab : (ca - cb) + (cb - ca) ≤ sharpnessDistVal a b := by
    dsimp [ca, cb, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
  have hlb_bc : (cb - cc) + (cc - cb) ≤ sharpnessDistVal b c := by
    dsimp [cb, cc, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
  by_cases hac : (a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0)
  · have hval : sharpnessDistVal a c = 2 := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sharpnessDistVal]
    rw [hval]
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hb3
    · have : sharpnessDistVal a 0 + sharpnessDistVal 0 c = 2 := by
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sharpnessDistVal]
      omega
    · have : sharpnessDistVal a 1 + sharpnessDistVal 1 c = 2 := by
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sharpnessDistVal]
      omega
    · have : 1 ≤ sharpnessDistVal a 2 ∧ 1 ≤ sharpnessDistVal 2 c := by
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sharpnessDistVal, sharpnessCoord]
      omega
    · have : 1 ≤ sharpnessDistVal a b ∧ 1 ≤ sharpnessDistVal b c := by
        rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [sharpnessDistVal, sharpnessCoord] <;> split_ifs <;> omega
      omega
  · have hub_ac : sharpnessDistVal a c ≤ (ca - cc) + (cc - ca) := by
      dsimp [ca, cc, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
    omega

private lemma sharpnessDist_triangle (n : ℕ) (x y z : Fin n) :
    sharpnessDist n x z ≤ sharpnessDist n x y + sharpnessDist n y z :=
  sharpnessDistVal_triangle x.val y.val z.val

private lemma sharpnessDist_le_walk_length {n : ℕ} {u v : Fin n}
    (p : (sharpnessGraph n).Walk u v) : sharpnessDist n u v ≤ p.length := by
  induction p with
  | nil => simp [sharpnessDist_self]
  | @cons a b c hadj q ih =>
    calc sharpnessDist n a c
        ≤ sharpnessDist n a b + sharpnessDist n b c := sharpnessDist_triangle n a b c
      _ ≤ 1 + q.length := Nat.add_le_add (sharpnessGraph_adj_sharpnessDist_le_one hadj) ih
      _ = q.length + 1 := Nat.add_comm 1 _

private lemma sharpnessGraph_adj_dist_le_one {n : ℕ} {u v : Fin n}
    (h : (sharpnessGraph n).Adj u v) : (sharpnessGraph n).dist u v ≤ 1 := by
  simpa using SimpleGraph.dist_le h.toWalk

private lemma sharpnessGraph_dist_triangle_of_reachable {n : ℕ} {u v w : Fin n}
    (huv : (sharpnessGraph n).Reachable u v) (hvw : (sharpnessGraph n).Reachable v w) :
    (sharpnessGraph n).dist u w ≤ (sharpnessGraph n).dist u v + (sharpnessGraph n).dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  calc (sharpnessGraph n).dist u w
      ≤ (p.append q).length := SimpleGraph.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = (sharpnessGraph n).dist u v + (sharpnessGraph n).dist v w := by rw [hp, hq]

private lemma sharpnessGraph_reach_three_add {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : 3 + k < n) :
    (sharpnessGraph n).Reachable ⟨3, by omega⟩ ⟨3 + k, hk⟩ ∧
      (sharpnessGraph n).dist ⟨3, by omega⟩ ⟨3 + k, hk⟩ ≤ k := by
  induction k with
  | zero => exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  | succ k ih =>
    obtain ⟨hr, hd⟩ := ih (by omega)
    have hadj : (sharpnessGraph n).Adj ⟨3 + k, by omega⟩ ⟨3 + (k + 1), hk⟩ := by
      change (_ ∨ _ ∨ _ ∨ _); right; right; left; dsimp; omega
    exact ⟨hr.trans hadj.reachable,
      (sharpnessGraph_dist_triangle_of_reachable hr hadj.reachable).trans
        (Nat.add_le_add hd (sharpnessGraph_adj_dist_le_one hadj))⟩

private lemma sharpnessGraph_reach_from_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (sharpnessGraph n).Reachable ⟨0, by omega⟩ v ∧
      (sharpnessGraph n).dist ⟨0, by omega⟩ v ≤ sharpnessDist n ⟨0, by omega⟩ v := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h02 : (sharpnessGraph n).Adj v0 v2 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v0, v2]; omega
  have h03 : (sharpnessGraph n).Adj v0 v3 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v0, v3]; omega
  have h21 : (sharpnessGraph n).Adj v2 v1 := by
    change (_ ∨ _ ∨ _ ∨ _); right; left; dsimp [v2, v1]; omega
  rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ 3 ≤ v.val) with
    hv0 | hv1 | hv2 | hv3
  · have hv : v = v0 := Fin.ext hv0
    rw [hv]; dsimp [v0]; exact ⟨SimpleGraph.Reachable.refl _, by simp [sharpnessDist_self]⟩
  · have hv : v = v1 := Fin.ext hv1
    rw [hv]
    have hd : sharpnessDist n v0 v1 = 2 := by
      dsimp [v0, v1]; simp [sharpnessDist, sharpnessDistVal]
    exact ⟨h02.reachable.trans h21.reachable,
      hd ▸ (sharpnessGraph_dist_triangle_of_reachable h02.reachable h21.reachable).trans
        (Nat.add_le_add (sharpnessGraph_adj_dist_le_one h02) (sharpnessGraph_adj_dist_le_one h21))⟩
  · have hv : v = v2 := Fin.ext hv2
    rw [hv]
    have hd : sharpnessDist n v0 v2 = 1 := by
      dsimp [v0, v2]; simp [sharpnessDist, sharpnessDistVal, sharpnessCoord]
    exact ⟨h02.reachable, hd ▸ sharpnessGraph_adj_dist_le_one h02⟩
  · have hv : v = ⟨3 + (v.val - 3), by omega⟩ := Fin.ext (by dsimp; omega)
    obtain ⟨hr3, hd3⟩ := sharpnessGraph_reach_three_add hn (v.val - 3) (by omega)
    have hd : sharpnessDist n v0 v = v.val - 2 := by
      dsimp [v0]; simp only [sharpnessDist, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
    refine ⟨h03.reachable.trans (hv ▸ hr3), ?_⟩
    rw [hd]
    calc (sharpnessGraph n).dist v0 v
        = (sharpnessGraph n).dist v0 ⟨3 + (v.val - 3), by omega⟩ := by rw [← hv]
      _ ≤ (sharpnessGraph n).dist v0 v3 +
            (sharpnessGraph n).dist v3 ⟨3 + (v.val - 3), by omega⟩ :=
          sharpnessGraph_dist_triangle_of_reachable h03.reachable hr3
      _ ≤ 1 + (v.val - 3) := Nat.add_le_add (sharpnessGraph_adj_dist_le_one h03) hd3
      _ = v.val - 2 := by omega

/-- Connectivity of `sharpnessGraph n` for `4 ≤ n`. -/
theorem sharpnessGraph_connected {n : ℕ} (hn : 4 ≤ n) : (sharpnessGraph n).Connected where
  preconnected u v :=
    ((sharpnessGraph_reach_from_zero hn u).1.symm).trans (sharpnessGraph_reach_from_zero hn v).1
  nonempty := ⟨⟨0, by omega⟩⟩

private lemma sharpnessGraph_dist_le_sharpnessDist {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    (sharpnessGraph n).dist u v ≤ sharpnessDist n u v := by
  have hconn := sharpnessGraph_connected hn
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h02 : (sharpnessGraph n).Adj v0 v2 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v0, v2]; omega
  have h03 : (sharpnessGraph n).Adj v0 v3 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v0, v3]; omega
  have h12 : (sharpnessGraph n).Adj v1 v2 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v1, v2]; omega
  have h13 : (sharpnessGraph n).Adj v1 v3 := by
    change (_ ∨ _ ∨ _ ∨ _); left; dsimp [v1, v3]; omega
  suffices hle : ∀ a b : Fin n, a.val ≤ b.val → (sharpnessGraph n).dist a b ≤ sharpnessDist n a b by
    rcases le_total u.val v.val with hab | hba
    · exact hle u v hab
    · rw [SimpleGraph.dist_comm, sharpnessDist_comm]; exact hle v u hba
  intro a b hab
  by_cases heq : a = b
  · subst heq; simp [sharpnessDist_self]
  rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ 3 ≤ a.val) with ha0 | ha1 | ha2 | ha3
  · have ha : a = v0 := Fin.ext ha0; rw [ha]; exact (sharpnessGraph_reach_from_zero hn b).2
  · have ha : a = v1 := Fin.ext ha1; rw [ha]
    rcases (by omega : b.val = 2 ∨ 3 ≤ b.val) with hb2 | hb3
    · have hb : b = v2 := Fin.ext hb2; rw [hb]
      have hd : sharpnessDist n v1 v2 = 1 := by
        dsimp [v1, v2]; simp [sharpnessDist, sharpnessDistVal, sharpnessCoord]
      exact hd ▸ sharpnessGraph_adj_dist_le_one h12
    · have hb : b = ⟨3 + (b.val - 3), by omega⟩ := Fin.ext (by dsimp; omega)
      obtain ⟨_, hd3⟩ := sharpnessGraph_reach_three_add hn (b.val - 3) (by omega)
      have hd : sharpnessDist n v1 b = b.val - 2 := by
        dsimp [v1]; simp only [sharpnessDist, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
      rw [hd]
      calc (sharpnessGraph n).dist v1 b
          = (sharpnessGraph n).dist v1 ⟨3 + (b.val - 3), by omega⟩ := by rw [← hb]
        _ ≤ (sharpnessGraph n).dist v1 v3 +
              (sharpnessGraph n).dist v3 ⟨3 + (b.val - 3), by omega⟩ :=
            hconn.dist_triangle
        _ ≤ 1 + (b.val - 3) := Nat.add_le_add (sharpnessGraph_adj_dist_le_one h13) hd3
        _ = b.val - 2 := by omega
  · have ha : a = v2 := Fin.ext ha2; rw [ha]
    have hb : b = ⟨3 + (b.val - 3), by omega⟩ := Fin.ext (by dsimp; omega)
    obtain ⟨_, hd3⟩ := sharpnessGraph_reach_three_add hn (b.val - 3) (by omega)
    have hd : sharpnessDist n v2 b = b.val - 1 := by
      dsimp [v2]; simp only [sharpnessDist, sharpnessDistVal, sharpnessCoord]; split_ifs <;> omega
    have hd23 : (sharpnessGraph n).dist v2 v3 ≤ 2 := by
      calc (sharpnessGraph n).dist v2 v3
          ≤ (sharpnessGraph n).dist v2 v0 + (sharpnessGraph n).dist v0 v3 :=
            hconn.dist_triangle
        _ ≤ 1 + 1 := Nat.add_le_add (sharpnessGraph_adj_dist_le_one h02.symm)
            (sharpnessGraph_adj_dist_le_one h03)
        _ = 2 := rfl
    rw [hd]
    calc (sharpnessGraph n).dist v2 b
        = (sharpnessGraph n).dist v2 ⟨3 + (b.val - 3), by omega⟩ := by rw [← hb]
      _ ≤ (sharpnessGraph n).dist v2 v3 +
            (sharpnessGraph n).dist v3 ⟨3 + (b.val - 3), by omega⟩ :=
          hconn.dist_triangle
      _ ≤ 2 + (b.val - 3) := Nat.add_le_add hd23 hd3
      _ = b.val - 1 := by omega
  · have hd : sharpnessDist n a b = b.val - a.val := by
      simp only [sharpnessDist, sharpnessDistVal, sharpnessCoord,
        Fin.val_ne_of_ne heq,
        show ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) by omega,
        show ¬ a.val ≤ 1 by omega, show ¬ a.val = 2 by omega,
        show ¬ b.val ≤ 1 by omega, show ¬ b.val = 2 by omega, ↓reduceIte]
      omega
    rw [hd]
    suffices hstep : ∀ (d : ℕ) (hd_lt : a.val + d < n),
        (sharpnessGraph n).dist a ⟨a.val + d, hd_lt⟩ ≤ d by
      have hbd : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext (by dsimp; omega)
      calc (sharpnessGraph n).dist a b
          = (sharpnessGraph n).dist a ⟨a.val + (b.val - a.val), by omega⟩ := by rw [← hbd]
        _ ≤ b.val - a.val := hstep (b.val - a.val) (by omega)
    intro d hd_lt
    induction d with
    | zero =>
      have h0 : (⟨a.val + 0, hd_lt⟩ : Fin n) = a := Fin.ext (by dsimp)
      rw [h0]; simp
    | succ d ih =>
      have hadj : (sharpnessGraph n).Adj ⟨a.val + d, by omega⟩ ⟨a.val + (d + 1), hd_lt⟩ := by
        change (_ ∨ _ ∨ _ ∨ _); right; right; left; dsimp; omega
      exact hconn.dist_triangle.trans
        (Nat.add_le_add (ih (by omega)) (sharpnessGraph_adj_dist_le_one hadj))

/-- Exact formula for the graph distance in `sharpnessGraph n` (`4 ≤ n`). -/
theorem sharpnessGraph_dist_eq {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    (sharpnessGraph n).dist u v = sharpnessDist n u v := by
  refine le_antisymm (sharpnessGraph_dist_le_sharpnessDist hn u v) ?_
  obtain ⟨p, hp⟩ := (sharpnessGraph_connected hn u v).exists_walk_length_eq_dist
  exact hp ▸ sharpnessDist_le_walk_length p

/-- The finite metric space induced on `Fin n` (`4 ≤ n`) by the graph distance of
`sharpnessGraph n`. -/
@[instance_reducible]
noncomputable def sharpnessGraphMetricSpace (n : ℕ) (hn : 4 ≤ n) : MetricSpace (Fin n) :=
  (sharpnessGraph_connected hn).metricSpace

/-- Distance formula for `sharpnessGraphMetricSpace n hn`. -/
@[simp]
theorem sharpnessGraphMetricSpace_dist (n : ℕ) (hn : 4 ≤ n) (u v : Fin n) :
    @Dist.dist (Fin n) (sharpnessGraphMetricSpace n hn).toDist u v =
      ((sharpnessGraph n).dist u v : ℝ) :=
  (sharpnessGraph_connected hn).metricSpace_dist_eq u v

private lemma sharpnessGraph_strictBetween_iff {n : ℕ} (hn : 4 ≤ n) (a b c : Fin n) :
    @StrictBetween (Fin n) (sharpnessGraphMetricSpace n hn).toDist a b c ↔
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        sharpnessDist n a b + sharpnessDist n b c = sharpnessDist n a c := by
  rw [@strictBetween_iff (Fin n) (sharpnessGraphMetricSpace n hn).toDist]
  simp only [sharpnessGraphMetricSpace_dist, sharpnessGraph_dist_eq hn]
  exact_mod_cast Iff.rfl

private lemma sharpnessDistVal_triple_iff {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    (sharpnessDistVal x y + sharpnessDistVal y z = sharpnessDistVal x z ∨
      sharpnessDistVal x y + sharpnessDistVal x z = sharpnessDistVal y z ∨
      sharpnessDistVal x z + sharpnessDistVal y z = sharpnessDistVal x y) ↔
      ¬ (x = 0 ∧ y = 1 ∧ 4 ≤ z) := by
  have hxz_eq : sharpnessDistVal x z =
      (sharpnessCoord x - sharpnessCoord z) + (sharpnessCoord z - sharpnessCoord x) := by
    simp only [sharpnessDistVal, show x ≠ z by omega,
      show ¬ ((x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)) by omega, ↓reduceIte]
  have hyz_eq : sharpnessDistVal y z =
      (sharpnessCoord y - sharpnessCoord z) + (sharpnessCoord z - sharpnessCoord y) := by
    simp only [sharpnessDistVal, show y ≠ z by omega,
      show ¬ ((y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0)) by omega, ↓reduceIte]
  rw [hxz_eq, hyz_eq]
  simp only [sharpnessDistVal, show x ≠ y by omega, show ¬ (x = 1 ∧ y = 0) by omega,
    or_false, ↓reduceIte, sharpnessCoord]
  split_ifs <;> omega

private lemma sharpnessGraph_triple_degenerate_iff {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n}
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    @IsDegenerateTriangle (Fin n) (sharpnessGraphMetricSpace n hn).toDist {a, b, c} ↔
      ¬ (a.val = 0 ∧ b.val = 1 ∧ 4 ≤ c.val) := by
  have hab_ne : a ≠ b := Fin.ne_of_val_ne (by omega)
  have hbc_ne : b ≠ c := Fin.ne_of_val_ne (by omega)
  have hac_ne : a ≠ c := Fin.ne_of_val_ne (by omega)
  rw [@isDegenerateTriangle_triple_iff (Fin n) (sharpnessGraphMetricSpace n hn) a b c
    hab_ne hbc_ne hac_ne,
    sharpnessGraph_strictBetween_iff hn, sharpnessGraph_strictBetween_iff hn,
    sharpnessGraph_strictBetween_iff hn]
  simp only [hab_ne, hbc_ne, hac_ne, hab_ne.symm, hbc_ne.symm, ne_eq, not_false_eq_true,
    true_and, sharpnessDist, sharpnessDistVal_comm b.val a.val, sharpnessDistVal_comm c.val b.val]
  exact sharpnessDistVal_triple_iff hab hbc

private lemma fin_triple_sort {n : ℕ} {T : Finset (Fin n)} (hT : #T = 3) :
    ∃ p q r : Fin n, p.val < q.val ∧ q.val < r.val ∧ T = {p, q, r} := by
  obtain ⟨a, b, c, hab, hac, hbc, hT_eq⟩ := Finset.card_eq_three.mp hT
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  rcases lt_or_gt_of_ne hab' with h1 | h1
  · rcases lt_or_gt_of_ne hbc' with h2 | h2
    · exact ⟨a, b, c, h1, h2, hT_eq⟩
    · rcases lt_or_gt_of_ne hac' with h3 | h3
      · exact ⟨a, c, b, h3, h2, hT_eq.trans (by ext w; simp; tauto)⟩
      · exact ⟨c, a, b, h3, h1, hT_eq.trans (by ext w; simp; tauto)⟩
  · rcases lt_or_gt_of_ne hac' with h3 | h3
    · exact ⟨b, a, c, h1, h3, hT_eq.trans (by ext w; simp; tauto)⟩
    · rcases lt_or_gt_of_ne hbc' with h2 | h2
      · exact ⟨b, c, a, h2, h3, hT_eq.trans (by ext w; simp; tauto)⟩
      · exact ⟨c, b, a, h2, h1, hT_eq.trans (by ext w; simp; tauto)⟩

/-- **Exact Nondegenerate-Triangle Classification in `sharpnessGraphMetricSpace`**: for `4 ≤ n`,
a three-element subset `T : Finset (Fin n)` is nondegenerate if and only if `T = {0, 1, i}` for
some vertex `i` with `4 ≤ i.val`. -/
theorem not_isDegenerateTriangle_sharpnessGraph_iff {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)}
    (hT : #T = 3) :
    ¬ @IsDegenerateTriangle (Fin n) (sharpnessGraphMetricSpace n hn).toDist (T : Set (Fin n)) ↔
      ∃ i : Fin n, 4 ≤ i.val ∧ T = {⟨0, by omega⟩, ⟨1, by omega⟩, i} := by
  obtain ⟨p, q, r, hpq, hqr, hTpqr⟩ := fin_triple_sort hT
  have hTset : (T : Set (Fin n)) = {p, q, r} := by rw [hTpqr]; simp
  rw [hTset, sharpnessGraph_triple_degenerate_iff hn hpq hqr, not_not]
  refine ⟨fun ⟨hp0, hq1, hr4⟩ ↦ ⟨r, hr4, ?_⟩, fun ⟨i, hi4, hTi⟩ ↦ ?_⟩
  · have hp : p = ⟨0, by omega⟩ := Fin.ext hp0
    have hq : q = ⟨1, by omega⟩ := Fin.ext hq1
    rw [hTpqr, hp, hq]
  · have hp_mem : p ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)) :=
      hTi ▸ hTpqr ▸ by simp
    have hq_mem : q ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)) :=
      hTi ▸ hTpqr ▸ by simp
    have hr_mem : r ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)) :=
      hTi ▸ hTpqr ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem hr_mem
    have hp_val : p.val = 0 ∨ p.val = 1 ∨ p.val = i.val := by
      rcases hp_mem with h | h | h <;> simp [congrArg Fin.val h]
    have hq_val : q.val = 0 ∨ q.val = 1 ∨ q.val = i.val := by
      rcases hq_mem with h | h | h <;> simp [congrArg Fin.val h]
    have hr_val : r.val = 0 ∨ r.val = 1 ∨ r.val = i.val := by
      rcases hr_mem with h | h | h <;> simp [congrArg Fin.val h]
    omega

/-- The `3`-uniform hypergraph of degenerate triangles of `sharpnessGraphMetricSpace n hn`. -/
noncomputable def sharpnessGraphDegenerateHypergraph (n : ℕ) (hn : 4 ≤ n) :
    UniformHypergraph 3 (Fin n) where
  edges := @Finset.filter (Finset (Fin n))
    (fun T ↦
      @IsDegenerateTriangle (Fin n) (sharpnessGraphMetricSpace n hn).toDist (T : Set (Fin n)))
    (Classical.decPred _) (univ.powersetCard 3)
  edge_card _ he := (mem_powersetCard.1 ((@mem_filter _ _ (Classical.decPred _) _ _).1 he).1).2

/-- Exact count of degenerate triangles in `sharpnessGraphMetricSpace n hn`:
`#(sharpnessGraphDegenerateHypergraph n hn).edges = n.choose 3 + 4 - n`. -/
theorem card_edges_sharpnessGraphDegenerateHypergraph (n : ℕ) (hn : 4 ≤ n) :
    #(sharpnessGraphDegenerateHypergraph n hn).edges = n.choose 3 + 4 - n := by
  classical
  let nondeg : Finset (Finset (Fin n)) :=
    (univ.filter fun i : Fin n ↦ 4 ≤ i.val).image fun i ↦ ({⟨0, by omega⟩, ⟨1, by omega⟩, i})
  have hnondeg_card : #nondeg = n - 4 := by
    have hinj : Set.InjOn (fun i : Fin n ↦ ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)))
        (univ.filter fun i : Fin n ↦ 4 ≤ i.val) := by
      intro i hi j hj hij
      dsimp only at hij
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      have hi_mem : i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, j} : Finset (Fin n)) :=
        hij ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with hi0 | hi1 | hij'
      · have := congrArg Fin.val hi0; dsimp at *; omega
      · have := congrArg Fin.val hi1; dsimp at *; omega
      · exact hij'
    rw [Finset.card_image_of_injOn hinj]
    have hbij : (univ.filter fun i : Fin n ↦ 4 ≤ i.val) =
        (Finset.Ico 4 n).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ico.1 x.2).2⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        Finset.mem_Ico]
      refine ⟨fun hi ↦ ⟨i.val, ⟨hi, i.isLt⟩, Fin.ext rfl⟩, ?_⟩
      rintro ⟨k, ⟨hk4, hkn⟩, rfl⟩; exact hk4
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  have hsplit : (sharpnessGraphDegenerateHypergraph n hn).edges =
      univ.powersetCard 3 \ nondeg := by
    ext T
    simp only [sharpnessGraphDegenerateHypergraph, @mem_filter _ _ (Classical.decPred _),
      mem_sdiff, mem_powersetCard, subset_univ, true_and, nondeg, mem_image]
    refine ⟨fun ⟨hT3, hdeg⟩ ↦ ⟨hT3, ?_⟩, fun ⟨hT3, hnot⟩ ↦ ⟨hT3, ?_⟩⟩
    · rintro ⟨i, hi, rfl⟩
      have hi4 : 4 ≤ i.val := (mem_filter.1 hi).2
      exact ((not_isDegenerateTriangle_sharpnessGraph_iff hn hT3).2 ⟨i, hi4, rfl⟩) hdeg
    · by_contra hndeg
      obtain ⟨i, hi4, hTi⟩ := (not_isDegenerateTriangle_sharpnessGraph_iff hn hT3).1 hndeg
      exact hnot ⟨i, mem_filter.2 ⟨mem_univ i, hi4⟩, hTi.symm⟩
  have hsub : nondeg ⊆ univ.powersetCard 3 := by
    intro T hT
    rcases mem_image.1 hT with ⟨i, hi, rfl⟩
    have hi4 : 4 ≤ i.val := (mem_filter.1 hi).2
    rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      card_insert_of_notMem (by simp [Fin.ext_iff]; omega), card_singleton]
  have hle : n - 4 ≤ n.choose 3 := by
    have hcard_le := card_le_card hsub
    rw [hnondeg_card, card_powersetCard, card_univ, Fintype.card_fin] at hcard_le
    exact hcard_le
  rw [hsplit, card_sdiff_of_subset hsub, card_powersetCard, card_univ, Fintype.card_fin,
    hnondeg_card]
  omega

/-- **Exact Degenerate-Triangle Classification in `sharpnessGraphMetricSpace`**: for `4 ≤ n`,
a three-element subset `T : Finset (Fin n)` is degenerate if and only if `T` is not of the
form `{0, 1, i}` with `4 ≤ i.val`. -/
theorem isDegenerateTriangle_sharpnessGraph_iff {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)}
    (hT : #T = 3) :
    @IsDegenerateTriangle (Fin n) (sharpnessGraphMetricSpace n hn).toDist (T : Set (Fin n)) ↔
      ¬ ∃ i : Fin n, 4 ≤ i.val ∧ T = {⟨0, by omega⟩, ⟨1, by omega⟩, i} :=
  (not_iff_comm.mp (not_isDegenerateTriangle_sharpnessGraph_iff hn hT)).symm

/-- Exact count of degenerate triangles in `sharpnessGraphMetricSpace n hn` (`ℤ` form):
`(#(sharpnessGraphDegenerateHypergraph n hn).edges : ℤ) = (n.choose 3 : ℤ) - n + 4`. -/
theorem card_edges_sharpnessGraphDegenerateHypergraph_int (n : ℕ) (hn : 4 ≤ n) :
    (#(sharpnessGraphDegenerateHypergraph n hn).edges : ℤ) = (n.choose 3 : ℤ) - n + 4 := by
  have hle : n - 4 ≤ n.choose 3 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk2 : 4 ≤ k.choose 2 := by
        have : (4 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk
        exact le_trans (by decide : 4 ≤ (4 : ℕ).choose 2) this
      have hsucc : (k + 1).choose 3 = k.choose 3 + k.choose 2 :=
        (Nat.choose_succ_succ k 2).trans (Nat.add_comm _ _)
      omega
  have hnat := card_edges_sharpnessGraphDegenerateHypergraph n hn
  omega

/-- The set family of three-point degenerate triangles of `sharpnessGraphMetricSpace n hn`. -/
noncomputable def sharpnessGraphDegenerateSet (n : ℕ) (hn : 4 ≤ n) : Set (Set (Fin n)) :=
  (fun T : Finset (Fin n) ↦ (T : Set (Fin n))) ''
    ((sharpnessGraphDegenerateHypergraph n hn).edges : Set (Finset (Fin n)))

/-- Exact cardinality of `sharpnessGraphDegenerateSet n hn` (`ℕ` form):
`(sharpnessGraphDegenerateSet n hn).ncard = n.choose 3 + 4 - n`. -/
theorem ncard_sharpnessGraphDegenerateSet (n : ℕ) (hn : 4 ≤ n) :
    (sharpnessGraphDegenerateSet n hn).ncard = n.choose 3 + 4 - n := by
  rw [sharpnessGraphDegenerateSet, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset, card_edges_sharpnessGraphDegenerateHypergraph]

/-- Exact cardinality of `sharpnessGraphDegenerateSet n hn` (`ℤ` form):
`((sharpnessGraphDegenerateSet n hn).ncard : ℤ) = (n.choose 3 : ℤ) - n + 4`. -/
theorem ncard_sharpnessGraphDegenerateSet_int (n : ℕ) (hn : 4 ≤ n) :
    ((sharpnessGraphDegenerateSet n hn).ncard : ℤ) = (n.choose 3 : ℤ) - n + 4 := by
  rw [ncard_sharpnessGraphDegenerateSet, ← card_edges_sharpnessGraphDegenerateHypergraph n hn,
    card_edges_sharpnessGraphDegenerateHypergraph_int n hn]

/-- **Sharpness of Theorem **: for every `n ≥ 4`, the `n.choose 3 + 4 - n`
degenerate triangles of `sharpnessGraphMetricSpace n hn` do **not** form a metric anchor. -/
theorem not_isMetricAnchor_sharpnessGraphDegenerateHypergraph (n : ℕ) (hn : 4 ≤ n) :
    ¬ IsMetricAnchor (sharpnessGraphDegenerateHypergraph n hn) := by
  rw [isMetricAnchor_iff]; intro hanc
  obtain ⟨l, hl⟩ := hanc (sharpnessGraphMetricSpace n hn) fun T hT ↦ by
    simp only [sharpnessGraphDegenerateHypergraph, @mem_filter _ _ (Classical.decPred _)] at hT
    exact hT.2
  have hcycle :
      IsBetweennessFourCycle (@StrictBetween (Fin n) (sharpnessGraphMetricSpace n hn).toDist)
        ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [sharpnessGraph_strictBetween_iff hn]
      refine ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], ?_⟩
      simp [sharpnessDist, sharpnessDistVal, sharpnessCoord]
  exact not_exists_isBetweennessLinearOrder_of_isBetweennessFourCycle hcycle
    ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦ hl r s t hrs hst⟩

/-- **Set-Family Sharpness of Theorem **: for every `n ≥ 4`, the set family
`sharpnessGraphDegenerateSet n hn` of size `n.choose 3 + 4 - n` is **not** an anchor in
`Fin n`. -/
theorem not_isAnchor_sharpnessGraphDegenerateSet (n : ℕ) (hn : 4 ≤ n) :
    ¬ IsAnchor (sharpnessGraphDegenerateSet n hn) := by
  rw [sharpnessGraphDegenerateSet, isAnchor_image_coe_edges_iff]
  exact not_isMetricAnchor_sharpnessGraphDegenerateHypergraph n hn

/-- **Sharpness of Lemma  (`line 224`)**: for every `n ≥ 5`,
`sharpnessGraphDegenerateHypergraph n hn` has `n.choose 3 + 4 - n` edges and is **not** weakly
$K^3_6$-saturated. -/
theorem not_isWeaklyCliqueSaturated_sharpnessGraphDegenerateHypergraph (n : ℕ) (hn : 5 ≤ n) :
    ¬ (sharpnessGraphDegenerateHypergraph n (by omega)).IsWeaklyCliqueSaturated 6 :=
  fun hsat ↦ not_isMetricAnchor_sharpnessGraphDegenerateHypergraph n (by omega)
    (isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le (by rw [Fintype.card_fin]; exact hn) hsat)

/-- Arbitrary-carrier sharpness of the metric-anchor threshold: for any finite vertex type `V`
of cardinality `n ≥ 4`, there is a `3`-uniform hypergraph on `V` with
`(n.choose 3 : ℤ) - n + 4` edges that is not a metric anchor. -/
theorem exists_not_isMetricAnchor_card_edges_eq_choose_sub_add_four
    {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) (hge : 4 ≤ n) :
    ∃ H : UniformHypergraph 3 V,
      (#H.edges : ℤ) = (n.choose 3 : ℤ) - n + 4 ∧ ¬ IsMetricAnchor H := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨map e.toEmbedding (sharpnessGraphDegenerateHypergraph n hge), ?_, ?_⟩
  · rw [card_edges_map]
    exact card_edges_sharpnessGraphDegenerateHypergraph_int n hge
  · rw [isMetricAnchor_map_equiv_iff]
    exact not_isMetricAnchor_sharpnessGraphDegenerateHypergraph n hge

/-- Arbitrary-carrier set-family sharpness of the anchor threshold: for any finite vertex type `V`
of cardinality `n ≥ 4`, there is a family of `3`-element subsets of `V` with `ℤ`-cardinality
`(n.choose 3 : ℤ) - n + 4` that is not an anchor. -/
theorem exists_not_isAnchor_ncard_eq_choose_sub_add_four
    {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) (hge : 4 ≤ n) :
    ∃ E : Set (Set V),
      (∀ T ∈ E, T.ncard = 3) ∧ (E.ncard : ℤ) = (n.choose 3 : ℤ) - n + 4 ∧ ¬ IsAnchor E := by
  obtain ⟨H, hcard, hnot⟩ := exists_not_isMetricAnchor_card_edges_eq_choose_sub_add_four hn hge
  refine ⟨(fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V)), ?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    rw [Set.ncard_coe_finset]
    exact H.edge_card T hT
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    exact hcard
  · rw [isAnchor_image_coe_edges_iff]
    exact hnot

/-- Arbitrary-carrier sharpness of the weak $K^3_6$-saturation threshold: for any finite vertex
type `V` of cardinality `n ≥ 5`, there is a `3`-uniform hypergraph on `V` with
`(n.choose 3 : ℤ) - n + 4` edges that is not weakly $K^3_6$-saturated. -/
theorem exists_not_isWeaklyCliqueSaturated_six_card_edges_eq_choose_sub_add_four
    {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) (hge : 5 ≤ n) :
    ∃ H : UniformHypergraph 3 V,
      (#H.edges : ℤ) = (n.choose 3 : ℤ) - n + 4 ∧ ¬ H.IsWeaklyCliqueSaturated 6 := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨map e.toEmbedding (sharpnessGraphDegenerateHypergraph n (by omega)), ?_, ?_⟩
  · rw [card_edges_map]
    exact card_edges_sharpnessGraphDegenerateHypergraph_int n (by omega)
  · rw [isWeaklyCliqueSaturated_map_equiv_iff]
    exact not_isWeaklyCliqueSaturated_sharpnessGraphDegenerateHypergraph n hge

end SharpnessGraph

end Papers.arxiv_2209_14361
