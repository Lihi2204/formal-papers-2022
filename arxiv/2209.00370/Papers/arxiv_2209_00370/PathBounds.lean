module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00370.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortcutting a Path with Matching Edges (Section 3 of `arXiv:2209.00370`)

This module formalizes Section 3 of Florian Adriaens and Aristides Gionis,
*"Diameter Minimization by Shortcutting with Degree Constraints"* (`arXiv:2209.00370`):

* **Theorem 1 (`thm:lbpath`, `eq:lb`, `main.tex:327–334`)**: `pathMatchingOpt_lower_bound` —
  for all `1 ≤ k ≤ n / 2`,
  `M(n, k) ≥ n / (2 * (k + 1)) + log₂(k + 1) - 2`.
* **Theorem 2 (`thm:ubpath`, `eq:ub`, `main.tex:401–407`)**: `pathMatchingOpt_upper_bound` —
  for all `1 ≤ k ≤ n / 2`,
  `M(n, k) ≤ n / (k + 1) + 4 * log₂(k + 1) + 1`.
-/

public section

namespace Papers.arxiv_2209_00370

open SimpleGraph

/-! ## Helper lemmas for `pathGraph n` -/

section PathHelpers

/-- Every vertex in `pathGraph n` has degree at most `2`. -/
theorem pathGraph_neighborSet_ncard_le_two (n : ℕ) (v : Fin n) :
    ((pathGraph n).neighborSet v).ncard ≤ 2 := by
  classical
  let s : Finset (Fin n) :=
    (if h : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅) ∪
    (if h : v.val + 1 < n then {⟨v.val + 1, h⟩} else ∅)
  have hsub : (pathGraph n).neighborSet v ⊆ (s : Set (Fin n)) := by
    intro u hu
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hu
    simp only [Finset.mem_coe, s, Finset.mem_union]
    rcases hu with h1 | h2
    · right
      have hlt : v.val + 1 < n := by omega
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by simp; omega)
    · left
      have hpos : 0 < v.val := by omega
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by simp; omega)
  have hcard : s.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if h : 0 < v.val then ({⟨v.val - 1, by omega⟩} : Finset (Fin n)) else ∅).card
        ≤ 1 := by split <;> simp
    have h2 : (if h : v.val + 1 < n then ({⟨v.val + 1, h⟩} : Finset (Fin n)) else ∅).card
        ≤ 1 := by split <;> simp
    omega
  calc ((pathGraph n).neighborSet v).ncard
      ≤ (s : Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ 2 := hcard

/-- Extended distance in `pathGraph n` is at most the coordinate difference. -/
theorem pathGraph_edist_le_abs_sub {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v ≤ (((u.val - v.val) + (v.val - u.val) : ℕ) : ℕ∞) := by
  suffices h : ∀ (d : ℕ) (a b : Fin n), a.val ≤ b.val → b.val - a.val = d →
      (pathGraph n).edist a b ≤ d by
    rcases le_total u.val v.val with huv | hvu
    · have h0 : u.val - v.val = 0 := Nat.sub_eq_zero_of_le huv
      rw [h0, zero_add]
      exact h (v.val - u.val) u v huv rfl
    · rw [SimpleGraph.edist_comm]
      have h0 : v.val - u.val = 0 := Nat.sub_eq_zero_of_le hvu
      rw [h0, add_zero]
      exact h (u.val - v.val) v u hvu rfl
  intro d
  induction d with
  | zero =>
    intro a b hab hsub
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    intro a b hab hsub
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj a a' := by
      rw [SimpleGraph.pathGraph_adj]; left; rfl
    have hstep : (pathGraph n).edist a a' ≤ 1 := by
      simpa using (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).edist_le
    have hih := ih a' b (by simp [a']; omega) (by simp [a']; omega)
    calc (pathGraph n).edist a b
        ≤ (pathGraph n).edist a a' + (pathGraph n).edist a' b := SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add hstep hih
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- The diameter of `pathGraph n` is at most `n - 1`. -/
theorem pathGraph_diam_le (n : ℕ) : (pathGraph n).diam ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub, Nat.le_zero, SimpleGraph.diam_eq_zero]
    exact Or.inr inferInstance
  · have hediam : (pathGraph n).ediam ≤ (n - 1 : ℕ) := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      refine (pathGraph_edist_le_abs_sub u v).trans ?_
      exact ENat.natCast_le_natCast.mpr (by omega)
    exact ENat.toNat_le_of_le_natCast hediam

end PathHelpers

/-! ## Theorem 1: Lower bound on shortcutting a path with matching edges -/

section LowerBound

/-- Real helper inequality: for `θ ∈ [1, 2]`, `θ - log₂(θ) ≤ 1`. -/
private theorem sub_logb_two_le_one {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 2) :
    θ - Real.logb 2 θ ≤ 1 := by
  have hθpos : 0 < θ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (show (0 : ℝ) ≤ 2 - θ by linarith) (show (0 : ℝ) ≤ θ - 1 by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hexp : Real.exp ((θ - 1) * Real.log 2) ≤ θ := by linarith
  have hrpow : (2 : ℝ) ^ (θ - 1) ≤ θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact hexp
  have hlog : θ - 1 ≤ Real.logb 2 θ :=
    (Real.le_logb_iff_rpow_le (by norm_num) hθpos).mpr hrpow
  linarith

/-- BFS layer growth lemma: in a connected finite graph `G'` where every vertex has degree `≤ 3`
and `S₃ = {v | deg(v) = 3}`, the layer sizes `a j = |{u | dist v₀ u = j}|` and
`b j = |{u ∈ S₃ | dist v₀ u = j}|` satisfy `a 0 = 1`, `a 1 ≤ 2 + b 0`, and
`a (j + 1) ≤ a j + b j` for all `j ≥ 1`. -/
private theorem bfs_layer_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] (hconn : G'.Connected)
    (hdeg : ∀ v : V, G'.degree v ≤ 3) (v₀ : V) :
    let S₃ : Finset V := Finset.univ.filter (fun v => G'.degree v = 3)
    let L : ℕ → Finset V := fun j => Finset.univ.filter (fun u => G'.dist v₀ u = j)
    (L 0).card = 1 ∧
    (L 1).card ≤ 2 + (L 0 ∩ S₃).card ∧
    (∀ j : ℕ, 1 ≤ j → (L (j + 1)).card ≤ (L j).card + (L j ∩ S₃).card) := by
  intro S₃ L
  have hL0 : L 0 = {v₀} := by
    ext u
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hconn.dist_eq_zero_iff]
    exact eq_comm
  refine ⟨by rw [hL0, Finset.card_singleton], ?_, ?_⟩
  · have hsub : L 1 ⊆ G'.neighborFinset v₀ := by
      intro u hu
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [SimpleGraph.mem_neighborFinset]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ u
      rw [hu] at hp
      exact SimpleGraph.Walk.exists_length_eq_one_iff.mp ⟨p, hp⟩
    have hle : (L 1).card ≤ G'.degree v₀ :=
      (Finset.card_le_card hsub).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree])
    by_cases h3 : G'.degree v₀ = 3
    · have hv0 : v₀ ∈ L 0 ∩ S₃ := by
        rw [hL0]; simp [S₃, h3]
      have hpos : 1 ≤ (L 0 ∩ S₃).card := Finset.card_pos.mpr ⟨v₀, hv0⟩
      have := hdeg v₀
      omega
    · have := hdeg v₀
      omega
  · intro j hj
    have hcover : L (j + 1) ⊆ (L j).biUnion (fun u => G'.neighborFinset u ∩ L (j + 1)) := by
      intro w hw
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ w
      rw [hw] at hp
      cases hrev : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          exact this
        omega
      | @cons _ u _ hwu q =>
        have hqlen : q.length = j := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          omega
        have hu_le : G'.dist v₀ u ≤ j := by
          have := SimpleGraph.dist_le q.reverse
          rw [SimpleGraph.Walk.length_reverse, hqlen] at this
          exact this
        have hu_ge : j ≤ G'.dist v₀ u := by
          have hetri : G'.edist v₀ w ≤ G'.edist v₀ u + G'.edist u w := SimpleGraph.edist_triangle
          rw [← (hconn v₀ w).coe_dist_eq_edist, ← (hconn v₀ u).coe_dist_eq_edist,
            ← (hconn u w).coe_dist_eq_edist] at hetri
          have htri : G'.dist v₀ w ≤ G'.dist v₀ u + G'.dist u w := by exact_mod_cast hetri
          have h1 : G'.dist u w ≤ 1 := by
            have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hwu.symm SimpleGraph.Walk.nil)
            simpa using this
          omega
        have huL : u ∈ L j := by
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        refine Finset.mem_biUnion.mpr ⟨u, huL, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · rw [SimpleGraph.mem_neighborFinset]; exact hwu.symm
        · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hw]
    have hbound : ∀ u ∈ L j,
        (G'.neighborFinset u ∩ L (j + 1)).card ≤ 1 + (if u ∈ S₃ then 1 else 0) := by
      intro u hu
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ u
      rw [hu] at hp
      have hex_prev : ∃ prev : V, G'.Adj u prev ∧ prev ∉ L (j + 1) := by
        cases hrev : p.reverse with
        | nil =>
          have hlen0 : p.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
            exact this
          omega
        | @cons _ prev _ hup q =>
          refine ⟨prev, hup, ?_⟩
          have hqlen : q.length = j - 1 := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have hprev_le : G'.dist v₀ prev ≤ j - 1 := by
            have := SimpleGraph.dist_le q.reverse
            rw [SimpleGraph.Walk.length_reverse, hqlen] at this
            exact this
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      obtain ⟨prev, hup, hnot⟩ := hex_prev
      have hssub : G'.neighborFinset u ∩ L (j + 1) ⊆ (G'.neighborFinset u).erase prev := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxN, hxL⟩
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hxL), hxN⟩
      have hcard : (G'.neighborFinset u ∩ L (j + 1)).card ≤ G'.degree u - 1 := by
        calc (G'.neighborFinset u ∩ L (j + 1)).card
            ≤ ((G'.neighborFinset u).erase prev).card := Finset.card_le_card hssub
          _ = (G'.neighborFinset u).card - 1 :=
              Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hup)
          _ = G'.degree u - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hd := hdeg u
      by_cases h3 : u ∈ S₃
      · simp only [h3, ↓reduceIte]
        have : G'.degree u = 3 := (Finset.mem_filter.mp h3).2
        omega
      · simp only [h3, ↓reduceIte]
        have : G'.degree u ≠ 3 := by simpa [S₃] using h3
        omega
    calc (L (j + 1)).card
        ≤ ((L j).biUnion (fun u => G'.neighborFinset u ∩ L (j + 1))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ u ∈ L j, (G'.neighborFinset u ∩ L (j + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ L j, (1 + if u ∈ S₃ then 1 else 0) := Finset.sum_le_sum hbound
      _ = (L j).card + (L j ∩ S₃).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]

/-- Pure arithmetic bound from the BFS layer recurrence: given sequences `a, b : ℕ → ℕ` with
`a 0 = 1`, `a 1 ≤ 2 + b 0`, `a (j + 1) ≤ a j + b j`, `b j ≤ a j`, `∑_{j ≤ h} b j ≤ 2k`,
`∑_{j ≤ h} a j = n`, and `1 ≤ k`, `2k ≤ n`, we obtain
`n / (2 * (k + 1)) + log₂(k + 1) - 2 ≤ h`. -/
private theorem lower_bound_of_layer_recurrence {n k h : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {a b : ℕ → ℕ}
    (ha0 : a 0 = 1) (ha1 : a 1 ≤ 2 + b 0)
    (hstep : ∀ j, 1 ≤ j → a (j + 1) ≤ a j + b j)
    (hba : ∀ j, b j ≤ a j)
    (hsumB : ∑ j ∈ Finset.range (h + 1), b j ≤ 2 * k)
    (hsumA : ∑ j ∈ Finset.range (h + 1), a j = n) :
    (n : ℝ) / (2 * (k + 1)) + Real.logb 2 (k + 1) - 2 ≤ (h : ℝ) := by
  have ha_exp : ∀ j, 1 ≤ j → a j ≤ 3 * 2 ^ (j - 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : b 0 ≤ 1 := ha0 ▸ hba 0
        simp only [zero_add, Nat.sub_self, pow_zero, mul_one]
        omega
      · have ih' := ih hm
        have h1 := hstep m hm
        have h2 := hba m
        have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        simp only [Nat.add_sub_cancel]
        rw [hpow]
        linarith
  have ha_cap : ∀ j, 1 ≤ j → j ≤ h → a j ≤ 2 * (k + 1) := by
    have hpre : ∀ j, 1 ≤ j → a j ≤ 2 + ∑ r ∈ Finset.range j, b r := by
      intro j hj
      induction j with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa using ha1
        · have ih' := ih hm
          have h1 := hstep m hm
          rw [Finset.sum_range_succ]
          omega
    intro j hj hjh
    have hsub : ∑ r ∈ Finset.range j, b r ≤ ∑ r ∈ Finset.range (h + 1), b r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => Nat.zero_le _)
    have := hpre j hj
    omega
  have hex_t : ∃ m : ℕ, 2 * (k + 1) < 3 * 2 ^ m := by
    refine ⟨2 * (k + 1), ?_⟩
    have := Nat.lt_two_pow_self (n := 2 * (k + 1))
    omega
  classical
  let t := Nat.find hex_t
  have ht_spec : 2 * (k + 1) < 3 * 2 ^ t := Nat.find_spec hex_t
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    rw [this] at ht_spec
    omega
  have ht_min : 3 * 2 ^ (t - 1) ≤ 2 * (k + 1) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex_t (show t - 1 < t by omega) hlt
  have hprefix_sum : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (if j = 0 then 1 else 3 * 2 ^ (j - 1)) = 3 * 2 ^ m - 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']
      omega
  have hkpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  by_cases hht : h < t
  · have hn_le : n ≤ 3 * 2 ^ h - 2 := by
      rw [← hsumA, ← hprefix_sum h]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [ha0]
      · simp only [Nat.ne_of_gt hj, ↓reduceIte]
        exact ha_exp j hj
    have hpow_le : 3 * 2 ^ h ≤ 3 * 2 ^ (t - 1) :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by omega))
    have hn_lt : n < 2 * (k + 1) := by omega
    have hfrac : (n : ℝ) / (2 * ((k : ℝ) + 1)) < 1 := by
      rw [div_lt_one hkpos]
      exact_mod_cast hn_lt
    have h2pow : (k + 1 : ℝ) < (2 : ℝ) ^ ((h : ℝ) + 1) := by
      have hnat : 2 * (k + 1) ≤ 3 * 2 ^ h := by omega
      have hnat' : k + 1 < 2 ^ (h + 1) := by rw [pow_succ']; omega
      have hcast : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; rfl
      rw [← hcast, Real.rpow_natCast]
      exact_mod_cast hnat'
    have hlog : Real.logb 2 ((k : ℝ) + 1) < (h : ℝ) + 1 :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr h2pow
    linarith
  · push Not at hht
    have hn_le : n ≤ 3 * 2 ^ t - 2 + (h - t) * (2 * (k + 1)) := by
      rw [← hsumA]
      have hsplit : Finset.range (h + 1) =
          Finset.range (t + 1) ∪ Finset.Ico (t + 1) (h + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) (h + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1
        simp only [Finset.mem_Ico] at hj2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpart1 : ∑ j ∈ Finset.range (t + 1), a j ≤ 3 * 2 ^ t - 2 := by
        rw [← hprefix_sum t]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [ha0]
        · simp only [Nat.ne_of_gt hj, ↓reduceIte]
          exact ha_exp j hj
      have hpart2 : ∑ j ∈ Finset.Ico (t + 1) (h + 1), a j ≤ (h - t) * (2 * (k + 1)) := by
        have hIco : (Finset.Ico (t + 1) (h + 1)).card = h - t := by
          have : (Finset.range (t + 1)).card + (Finset.Ico (t + 1) (h + 1)).card =
              (Finset.range (h + 1)).card := by
            rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
          simp only [Finset.card_range] at this
          omega
        calc ∑ j ∈ Finset.Ico (t + 1) (h + 1), a j
            ≤ ∑ _j ∈ Finset.Ico (t + 1) (h + 1), (2 * (k + 1)) :=
              Finset.sum_le_sum fun j hj => by
                simp only [Finset.mem_Ico] at hj
                exact ha_cap j (by omega) (by omega)
          _ = (Finset.Ico (t + 1) (h + 1)).card * (2 * (k + 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (h - t) * (2 * (k + 1)) := by rw [hIco]
      exact add_le_add hpart1 hpart2
    have hn_le_real : (n : ℝ) ≤ 3 * (2 : ℝ) ^ t + ((h : ℝ) - (t : ℝ)) * (2 * ((k : ℝ) + 1)) := by
      have h1 : n ≤ 3 * 2 ^ t + (h - t) * (2 * (k + 1)) := by omega
      have hcast : ((h - t : ℕ) : ℝ) = (h : ℝ) - (t : ℝ) := Nat.cast_sub hht
      have h2 : (n : ℝ) ≤ ((3 * 2 ^ t + (h - t) * (2 * (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      rw [hcast] at h2
      exact h2
    set θ : ℝ := 3 * (2 : ℝ) ^ t / (2 * ((k : ℝ) + 1))
    have hθ1 : 1 ≤ θ := by
      rw [one_le_div hkpos]
      exact_mod_cast le_of_lt ht_spec
    have hθ2 : θ ≤ 2 := by
      rw [div_le_iff₀ hkpos]
      have hnat : 3 * 2 ^ t ≤ 2 * (2 * (k + 1)) := by
        have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ']
        rw [hpow]; omega
      have hr : (3 : ℝ) * (2 : ℝ) ^ t ≤ 2 * (2 * ((k : ℝ) + 1)) := by exact_mod_cast hnat
      linarith
    have hdiv : (n : ℝ) / (2 * ((k : ℝ) + 1)) ≤ θ + ((h : ℝ) - (t : ℝ)) := by
      rw [div_le_iff₀ hkpos]
      have hθmul : θ * (2 * ((k : ℝ) + 1)) = 3 * (2 : ℝ) ^ t := div_mul_cancel₀ _ (ne_of_gt hkpos)
      linarith
    have hlogθ : Real.logb 2 θ = (t : ℝ) - Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (3 / 2) := by
      have hθeq : θ = (2 : ℝ) ^ t * ((3 / 2 : ℝ) / ((k : ℝ) + 1)) := by
        simp only [θ]; field_simp
      have hlogpow : Real.logb 2 ((2 : ℝ) ^ t) = (t : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [hθeq, Real.logb_mul (by positivity) (by positivity), hlogpow,
        Real.logb_div (by norm_num) (by positivity)]
      ring
    have hlog32 : Real.logb 2 (3 / 2 : ℝ) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have hsub := sub_logb_two_le_one hθ1 hθ2
    linarith

/-- **Theorem 1 (`thm:lbpath`, `eq:lb`, `main.tex:327–334`)**: For all `1 ≤ k ≤ n / 2`, the
smallest achievable diameter `M(n, k)` after adding at most `k` matching non-edges to the
`n`-vertex path `P_n` satisfies
`M(n, k) ≥ n / (2 * (k + 1)) + log₂(k + 1) - 2`. -/
theorem pathMatchingOpt_lower_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n : ℝ) / (2 * ((k : ℝ) + 1)) + Real.logb 2 ((k : ℝ) + 1) - 2 ≤ (pathMatchingOpt n k : ℝ) := by
  classical
  obtain ⟨M, hM, hdiam⟩ := exists_isValidShortcut_diam_eq (pathGraph n) k 1
  rw [pathMatchingOpt_eq, ← hdiam]
  let G' := pathGraph n ⊔ M
  have hconn : G'.Connected :=
    (SimpleGraph.connected_pathGraph.mpr (by omega)).mono le_sup_left
  have hdeg : ∀ v : Fin n, G'.degree v ≤ 3 := by
    intro v
    have hnc : (G'.neighborSet v).ncard =
        ((pathGraph n).neighborSet v).ncard + (M.neighborSet v).ncard :=
      neighborSet_ncard_sup_eq_add hM.disjoint v
    have hP := pathGraph_neighborSet_ncard_le_two n v
    have hMv := hM.degree_le v
    have hcard : (G'.neighborSet v).ncard = G'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        SimpleGraph.coe_neighborFinset]
    omega
  let S₃ : Finset (Fin n) := Finset.univ.filter (fun v => G'.degree v = 3)
  have hS3 : S₃.card ≤ 2 * k := by
    have hMdeg : ∀ v ∈ S₃, 1 ≤ M.degree v := by
      intro v hv
      have hv3 : G'.degree v = 3 := (Finset.mem_filter.mp hv).2
      have hnc : (G'.neighborSet v).ncard =
          ((pathGraph n).neighborSet v).ncard + (M.neighborSet v).ncard :=
        neighborSet_ncard_sup_eq_add hM.disjoint v
      have hP := pathGraph_neighborSet_ncard_le_two n v
      have hGcard : (G'.neighborSet v).ncard = G'.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
          SimpleGraph.coe_neighborFinset]
      have hMcard : (M.neighborSet v).ncard = M.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
          SimpleGraph.coe_neighborFinset]
      omega
    have hsum1 : S₃.card ≤ ∑ v ∈ S₃, M.degree v := by
      calc S₃.card = ∑ _v ∈ S₃, 1 := by simp
        _ ≤ ∑ v ∈ S₃, M.degree v := Finset.sum_le_sum hMdeg
    have hsum2 : ∑ v ∈ S₃, M.degree v ≤ ∑ v : Fin n, M.degree v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hhand := M.sum_degrees_eq_twice_card_edges
    have hEcard : M.edgeFinset.card = M.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hMk := hM.card_le
    omega
  let v₀ : Fin n := ⟨0, by omega⟩
  let L : ℕ → Finset (Fin n) := fun j => Finset.univ.filter (fun u => G'.dist v₀ u = j)
  have hrec := bfs_layer_recurrence hconn hdeg v₀
  have hediam : G'.ediam ≠ ⊤ := by
    have : Nonempty (Fin n) := ⟨v₀⟩
    exact SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hdisj : Set.PairwiseDisjoint (Finset.range (G'.diam + 1) : Set ℕ) L := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun u hui huj => by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
      exact hij (hui.symm.trans huj)
  have hunion : (Finset.range (G'.diam + 1)).biUnion L = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, L, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    refine ⟨G'.dist v₀ u, ?_, rfl⟩
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le_diam hediam)
  have hsumA : ∑ j ∈ Finset.range (G'.diam + 1), (L j).card = n := by
    rw [← Finset.card_biUnion (fun i hi j hj hij => hdisj hi hj hij), hunion,
      Finset.card_univ, Fintype.card_fin]
  have hdisjB : Set.PairwiseDisjoint (Finset.range (G'.diam + 1) : Set ℕ) (fun j => L j ∩ S₃) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsumB : ∑ j ∈ Finset.range (G'.diam + 1), (L j ∩ S₃).card ≤ 2 * k := by
    rw [← Finset.card_biUnion (fun i hi j hj hij => hdisjB hi hj hij)]
    have hsub : (Finset.range (G'.diam + 1)).biUnion (fun j => L j ∩ S₃) ⊆ S₃ := by
      intro u hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_inter.mp hj).2
    exact (Finset.card_le_card hsub).trans hS3
  exact lower_bound_of_layer_recurrence hk hkn hrec.1 hrec.2.1 hrec.2.2
    (fun j => Finset.card_le_card Finset.inter_subset_left) hsumB hsumA

end LowerBound

/-! ## Theorem 2: Upper bound on shortcutting a path with matching edges -/

section UpperBound

/-- Start index of the `i`-th balanced interval when partitioning `n` vertices into `r` intervals.
-/
private def intervalStart (n r i : ℕ) : ℕ :=
  i * (n / r) + min i (n % r)

/-- Length of the `i`-th balanced interval (`⌊n/r⌋` or `⌈n/r⌉`). -/
private def intervalLen (n r i : ℕ) : ℕ :=
  n / r + if i < n % r then 1 else 0

/-- Center vertex index of the `i`-th balanced interval. -/
private def intervalCenter (n r i : ℕ) : ℕ :=
  intervalStart n r i + intervalLen n r i / 2

private theorem intervalStart_succ (n r i : ℕ) :
    intervalStart n r (i + 1) = intervalStart n r i + intervalLen n r i := by
  unfold intervalStart intervalLen
  by_cases h : i < n % r
  · simp only [h, ↓reduceIte]
    have h1 : min i (n % r) = i := Nat.min_eq_left (le_of_lt h)
    have h2 : min (i + 1) (n % r) = i + 1 := Nat.min_eq_left (by omega)
    rw [h1, h2]; ring
  · simp only [h, ↓reduceIte, add_zero]
    have h1 : min i (n % r) = n % r := Nat.min_eq_right (by omega)
    have h2 : min (i + 1) (n % r) = n % r := Nat.min_eq_right (by omega)
    rw [h1, h2]; ring

private theorem intervalStart_mono (n r : ℕ) : Monotone (intervalStart n r) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [intervalStart_succ]; omega

private theorem intervalStart_self (n r : ℕ) (hr : 0 < r) :
    intervalStart n r r = n := by
  unfold intervalStart
  have hmod : n % r < r := Nat.mod_lt n hr
  rw [Nat.min_eq_right (le_of_lt hmod), mul_comm]
  exact Nat.div_add_mod' n r

/-- Every vertex `x < n` belongs to some balanced interval `i < r`. -/
private theorem exists_interval_mem {n r x : ℕ} (hr : 0 < r) (hx : x < n) :
    ∃ i < r, intervalStart n r i ≤ x ∧ x < intervalStart n r (i + 1) := by
  have hex : ∃ m : ℕ, x < intervalStart n r m := ⟨r, by rwa [intervalStart_self n r hr]⟩
  classical
  let m := Nat.find hex
  have hm_spec : x < intervalStart n r m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hm_spec
    simp [intervalStart] at hm_spec
  have hm_le : m ≤ r := Nat.find_min' hex (by rwa [intervalStart_self n r hr])
  have hprev : intervalStart n r (m - 1) ≤ x := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (show m - 1 < m by omega) hgt
  refine ⟨m - 1, by omega, hprev, ?_⟩
  rwa [Nat.sub_add_cancel hm_pos]

/-- Attachment vertex inside segment `p` for child slot `s` in the full `3`-tree embedding:
at root `p = 0`, slots `0, 1, 2` map to `c₀ - 1, c₀, c₀ + 1`;
at non-root `p > 0`, slots `0, 1` map to `c_p - 1, c_p + 1` (since `c_p` connects to parent). -/
private def pathTreeAttach (n r p s : ℕ) : ℕ :=
  if p = 0 then intervalCenter n r 0 - 1 + s
  else if s = 0 then intervalCenter n r p - 1 else intervalCenter n r p + 1

/-- Case 1 of Theorem 2: when `3 * (k + 1) ≤ n`, embedding the `k + 1` balanced interval
3-segments into the canonical full `3`-tree yields a valid matching shortcut with diameter at most
`n / (k + 1) + 4 * log₂(k + 1) + 1`. -/
private theorem pathMatchingOpt_upper_bound_small_k {n k : ℕ} (hk : 1 ≤ k)
    (h3 : 3 * (k + 1) ≤ n) :
    (pathMatchingOpt n k : ℝ) ≤
      (n : ℝ) / ((k : ℝ) + 1) + 4 * Real.logb 2 ((k : ℝ) + 1) + 1 := by
  classical
  set r := k + 1 with hr_def
  have hr2 : 2 ≤ r := by omega
  have hrpos : 0 < r := by omega
  have hq3 : 3 ≤ n / r := (Nat.le_div_iff_mul_le hrpos).mpr (by linarith)
  have hlen3 : ∀ i, 3 ≤ intervalLen n r i := fun i => by
    unfold intervalLen; omega
  have hcen_bounds : ∀ i < r,
      intervalStart n r i + 1 ≤ intervalCenter n r i ∧
      intervalCenter n r i + 1 < intervalStart n r (i + 1) := by
    intro i hi
    have hli := hlen3 i
    unfold intervalCenter
    rw [intervalStart_succ]
    omega
  have hcen_lt : ∀ i < r, intervalCenter n r i < n := fun i hi => by
    have h1 := (hcen_bounds i hi).2
    have h2 : intervalStart n r (i + 1) ≤ intervalStart n r r :=
      intervalStart_mono n r (by omega)
    rw [intervalStart_self n r hrpos] at h2
    omega
  have hattach_bounds : ∀ i, 0 < i → i < r →
      intervalStart n r (mooreParent 3 i) ≤
        pathTreeAttach n r (mooreParent 3 i) (mooreSlot 3 i) ∧
      pathTreeAttach n r (mooreParent 3 i) (mooreSlot 3 i) <
        intervalStart n r (mooreParent 3 i + 1) := by
    intro i hi hir
    set p := mooreParent 3 i
    set s := mooreSlot 3 i
    have hplt : p < i := mooreParent_lt hi
    have hpr : p < r := lt_trans hplt hir
    have hcb := hcen_bounds p hpr
    unfold pathTreeAttach
    rcases Nat.eq_zero_or_pos p with hp0 | hppos
    · simp only [hp0, ↓reduceIte]
      have hs : s < 3 := mooreSlot_lt_of_parent_zero (by omega) hi hp0
      have hcb0 := hcen_bounds 0 hrpos
      omega
    · have hpne : p ≠ 0 := Nat.ne_of_gt hppos
      simp only [hpne, ↓reduceIte]
      split <;> omega
  have hattach_lt : ∀ i, 0 < i → i < r →
      pathTreeAttach n r (mooreParent 3 i) (mooreSlot 3 i) < n := fun i hi hir => by
    have h1 := (hattach_bounds i hi hir).2
    have hplt : mooreParent 3 i < r := lt_trans (mooreParent_lt hi) hir
    have h2 : intervalStart n r (mooreParent 3 i + 1) ≤ intervalStart n r r :=
      intervalStart_mono n r (by omega)
    rw [intervalStart_self n r hrpos] at h2
    omega
  -- Define the matching M of k edges joining each non-root center i to its parent's attachment
  let src : Fin k → Fin n := fun j =>
    ⟨pathTreeAttach n r (mooreParent 3 (j.val + 1)) (mooreSlot 3 (j.val + 1)),
      hattach_lt (j.val + 1) (Nat.succ_pos j.val) (by omega)⟩
  let dst : Fin k → Fin n := fun j =>
    ⟨intervalCenter n r (j.val + 1), hcen_lt (j.val + 1) (by omega)⟩
  have hinterval_disj : ∀ a b : ℕ, a ≠ b → ∀ x y : ℕ,
      intervalStart n r a ≤ x → x < intervalStart n r (a + 1) →
      intervalStart n r b ≤ y → y < intervalStart n r (b + 1) → x ≠ y := by
    intro a b hab x y hax1 hax2 hby1 hby2 hxy
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have := intervalStart_mono n r (show a + 1 ≤ b by omega)
      omega
    · have := intervalStart_mono n r (show b + 1 ≤ a by omega)
      omega
  -- All 2k endpoints are distinct: src is injective, dst is injective, and ranges are disjoint
  have hsrc_ne_dst : ∀ j₁ j₂ : Fin k, src j₁ ≠ dst j₂ := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    simp only [src, dst] at hval
    set i₁ := j₁.val + 1
    set i₂ := j₂.val + 1
    set p₁ := mooreParent 3 i₁
    have hb1 := hattach_bounds i₁ (Nat.succ_pos _) (by omega)
    have hb2 := hcen_bounds i₂ (by omega)
    by_cases hpeq : p₁ = i₂
    · have hi₂ne : i₂ ≠ 0 := Nat.succ_ne_zero _
      rw [hpeq] at hval
      simp only [pathTreeAttach, hi₂ne, ↓reduceIte] at hval
      split at hval <;> omega
    · exact hinterval_disj p₁ i₂ hpeq _ _ hb1.1 hb1.2 (by omega) (by omega) hval
  have hdst_inj : Function.Injective dst := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    simp only [dst] at hval
    by_contra hne
    have hne' : j₁.val + 1 ≠ j₂.val + 1 := fun h => hne (Fin.ext (by omega))
    have hb1 := hcen_bounds (j₁.val + 1) (by omega)
    have hb2 := hcen_bounds (j₂.val + 1) (by omega)
    exact hinterval_disj _ _ hne' _ _ (by omega) (by omega) (by omega) (by omega) hval
  have hsrc_inj : Function.Injective src := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    simp only [src] at hval
    set i₁ := j₁.val + 1
    set i₂ := j₂.val + 1
    set p₁ := mooreParent 3 i₁
    set p₂ := mooreParent 3 i₂
    have hb1 := hattach_bounds i₁ (Nat.succ_pos _) (by omega)
    have hb2 := hattach_bounds i₂ (Nat.succ_pos _) (by omega)
    have hpeq : p₁ = p₂ := by
      by_contra hne
      exact hinterval_disj p₁ p₂ hne _ _ hb1.1 hb1.2 hb2.1 hb2.2 hval
    have hseq : mooreSlot 3 i₁ = mooreSlot 3 i₂ := by
      simp only [pathTreeAttach, hpeq] at hval
      rcases Nat.eq_zero_or_pos p₂ with hp0 | hppos
      · simp only [hp0, ↓reduceIte] at hval
        have hcb0 := hcen_bounds 0 hrpos
        omega
      · have hpne : p₂ ≠ 0 := Nat.ne_of_gt hppos
        simp only [hpne, ↓reduceIte] at hval
        have hs1 := mooreSlot_lt_sub_one_of_parent_pos (d := 3) (by omega) (hpeq ▸ hppos)
        have hs2 := mooreSlot_lt_sub_one_of_parent_pos (d := 3) (by omega) hppos
        split at hval <;> split at hval <;> omega
    have hi := eq_of_mooreParent_eq_of_mooreSlot_eq (d := 3) (by omega)
      (Nat.succ_pos _) (Nat.succ_pos _) hpeq hseq
    exact Fin.ext (by omega)
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ j : Fin k, (u = src j ∧ v = dst j) ∨ (u = dst j ∧ v = src j)
      symm := ⟨fun _ _ ⟨j, hj⟩ => by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩
      loopless := ⟨fun u ⟨j, hj⟩ => by
        rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hsrc_ne_dst j j h
        · exact hsrc_ne_dst j j h.symm⟩ }
  -- Verify validity of M
  have hMvalid : IsValidShortcut (pathGraph n) k 1 M := by
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro u v ⟨hP, ⟨j, hj⟩⟩
      have hsep : ∀ j : Fin k, ¬ (pathGraph n).Adj (src j) (dst j) := by
        intro j hadj
        rw [SimpleGraph.pathGraph_adj] at hadj
        set i := j.val + 1
        set p := mooreParent 3 i
        have hplt : p < i := mooreParent_lt (Nat.succ_pos _)
        have hbp : intervalStart n r p ≤ pathTreeAttach n r p (mooreSlot 3 i) ∧
            pathTreeAttach n r p (mooreSlot 3 i) < intervalStart n r (p + 1) :=
          hattach_bounds i (Nat.succ_pos _) (by omega)
        have hbi := hcen_bounds i (by omega)
        have hmono : intervalStart n r (p + 1) ≤ intervalStart n r i :=
          intervalStart_mono n r (by omega)
        have hsrc_v : (src j).val = pathTreeAttach n r p (mooreSlot 3 i) := rfl
        have hdst_v : (dst j).val = intervalCenter n r i := rfl
        rw [hsrc_v, hdst_v] at hadj
        omega
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep j hP
      · exact hsep j hP.symm
    · let ef : Fin k → Sym2 (Fin n) := fun j => s(src j, dst j)
      have hsub : M.edgeSet ⊆ Set.range ef := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨j, rfl⟩
          · exact ⟨j, Sym2.eq_swap⟩
      have hrange : (Set.range ef).ncard ≤ k := by
        rw [← Set.image_univ]
        calc (ef '' Set.univ).ncard
            ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le (Set.toFinite _)
          _ = k := by simp [Set.ncard_univ]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange
    · intro v
      have hsub : Set.Subsingleton (M.neighborSet v) := by
        intro w₁ ⟨j₁, hj₁⟩ w₂ ⟨j₂, hj₂⟩
        rcases hj₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rw [hsrc_inj h1]
        · exact absurd h1 (hsrc_ne_dst j₁ j₂)
        · exact absurd h1.symm (hsrc_ne_dst j₂ j₁)
        · rw [hdst_inj h1]
      rcases (M.neighborSet v).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
      · simp [hemp]
      · have heq : M.neighborSet v = {w} :=
          Set.Subset.antisymm (fun x hx => hsub hx hw) (Set.singleton_subset_iff.mpr hw)
        simp [heq]
  -- Now bound the diameter of G' := pathGraph n ⊔ M
  let G' := pathGraph n ⊔ M
  have hcenter_dist : ∀ i : ℕ, (hi : i < r) →
      G'.edist ⟨intervalCenter n r i, hcen_lt i hi⟩ ⟨intervalCenter n r 0, hcen_lt 0 hrpos⟩ ≤
        (2 * mooreLevel 3 i : ℕ∞) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · set p := mooreParent 3 i
        have hplt : p < i := mooreParent_lt hipos
        have hpr : p < r := lt_trans hplt hi
        let j : Fin k := ⟨i - 1, by omega⟩
        have hj_dst : dst j = ⟨intervalCenter n r i, hcen_lt i hi⟩ :=
          Fin.ext (by simp [dst, j, Nat.sub_add_cancel hipos])
        have hadjM : G'.Adj (dst j) (src j) := Or.inr ⟨j, Or.inr ⟨rfl, rfl⟩⟩
        have hstep1 : G'.edist (dst j) (src j) ≤ 1 := by
          simpa using (SimpleGraph.Walk.cons hadjM SimpleGraph.Walk.nil).edist_le
        have hstep2 : G'.edist (src j) ⟨intervalCenter n r p, hcen_lt p hpr⟩ ≤ 1 := by
          refine (SimpleGraph.edist_anti le_sup_left).trans
            ((pathGraph_edist_le_abs_sub _ _).trans ?_)
          have hdist1 :
              ((src j).val - intervalCenter n r p) + (intervalCenter n r p - (src j).val) ≤ 1 := by
            have hsrc_val : (src j).val = pathTreeAttach n r p (mooreSlot 3 i) := by
              simp [src, j, p, Nat.sub_add_cancel hipos]
            rw [hsrc_val]
            unfold pathTreeAttach
            rcases Nat.eq_zero_or_pos p with hp0 | hppos
            · simp only [hp0, ↓reduceIte]
              have hs : mooreSlot 3 i < 3 := mooreSlot_lt_of_parent_zero (by omega) hipos hp0
              have hcb0 := hcen_bounds 0 hrpos
              omega
            · have hpne : p ≠ 0 := Nat.ne_of_gt hppos
              simp only [hpne, ↓reduceIte]
              have hcbp := hcen_bounds p hpr
              split <;> omega
          exact ENat.natCast_le_natCast.mpr hdist1
        have hih := ih p hplt hpr
        have hlev : mooreLevel 3 i = mooreLevel 3 p + 1 := mooreLevel_of_pos (by omega) hipos
        calc G'.edist ⟨intervalCenter n r i, hcen_lt i hi⟩
              ⟨intervalCenter n r 0, hcen_lt 0 hrpos⟩
            = G'.edist (dst j) ⟨intervalCenter n r 0, hcen_lt 0 hrpos⟩ := by rw [hj_dst]
          _ ≤ G'.edist (dst j) (src j) +
              (G'.edist (src j) ⟨intervalCenter n r p, hcen_lt p hpr⟩ +
                G'.edist ⟨intervalCenter n r p, hcen_lt p hpr⟩
                  ⟨intervalCenter n r 0, hcen_lt 0 hrpos⟩) :=
              SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ 1 + (1 + (2 * mooreLevel 3 p : ℕ∞)) :=
              add_le_add hstep1 (add_le_add hstep2 hih)
          _ = (2 * mooreLevel 3 i : ℕ∞) := by
              rw [hlev]; push_cast; ring
  have hmax_lev : ∀ u v : Fin n, ∃ i < r, ∃ j < r,
      G'.edist u v ≤
        ((intervalLen n r i / 2 + intervalLen n r j / 2 +
          2 * mooreLevel 3 i + 2 * mooreLevel 3 j : ℕ) : ℕ∞) := by
    intro u v
    obtain ⟨i, hir, hui1, hui2⟩ := exists_interval_mem hrpos u.isLt
    obtain ⟨j, hjr, hvj1, hvj2⟩ := exists_interval_mem hrpos v.isLt
    refine ⟨i, hir, j, hjr, ?_⟩
    let ci : Fin n := ⟨intervalCenter n r i, hcen_lt i hir⟩
    let cj : Fin n := ⟨intervalCenter n r j, hcen_lt j hjr⟩
    let c0 : Fin n := ⟨intervalCenter n r 0, hcen_lt 0 hrpos⟩
    have hu_ci : G'.edist u ci ≤ ((intervalLen n r i / 2 : ℕ) : ℕ∞) := by
      refine (SimpleGraph.edist_anti le_sup_left).trans
        ((pathGraph_edist_le_abs_sub u ci).trans ?_)
      refine ENat.natCast_le_natCast.mpr ?_
      simp only [ci, intervalCenter]
      rw [intervalStart_succ] at hui2
      omega
    have hv_cj : G'.edist cj v ≤ ((intervalLen n r j / 2 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      refine (SimpleGraph.edist_anti le_sup_left).trans
        ((pathGraph_edist_le_abs_sub v cj).trans ?_)
      refine ENat.natCast_le_natCast.mpr ?_
      simp only [cj, intervalCenter]
      rw [intervalStart_succ] at hvj2
      omega
    have hci_c0 := hcenter_dist i hir
    have hcj_c0 : G'.edist c0 cj ≤ (2 * mooreLevel 3 j : ℕ∞) := by
      rw [SimpleGraph.edist_comm]; exact hcenter_dist j hjr
    calc G'.edist u v
        ≤ G'.edist u ci + G'.edist ci v := SimpleGraph.edist_triangle
      _ ≤ G'.edist u ci + (G'.edist ci c0 + G'.edist c0 v) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ G'.edist u ci + (G'.edist ci c0 + (G'.edist c0 cj + G'.edist cj v)) :=
          add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle)
      _ ≤ ((intervalLen n r i / 2 : ℕ) : ℕ∞) +
            ((2 * mooreLevel 3 i : ℕ∞) +
              ((2 * mooreLevel 3 j : ℕ∞) + ((intervalLen n r j / 2 : ℕ) : ℕ∞))) :=
          add_le_add hu_ci (add_le_add hci_c0 (add_le_add hcj_c0 hv_cj))
      _ = ((intervalLen n r i / 2 + intervalLen n r j / 2 +
            2 * mooreLevel 3 i + 2 * mooreLevel 3 j : ℕ) : ℕ∞) := by
          push_cast; ring
  have hconnP : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hopt_le : pathMatchingOpt n k ≤ G'.diam := by
    rw [pathMatchingOpt_eq]
    exact optDiamDeg_le_of_connected hconnP hMvalid
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G')
  obtain ⟨i, hir, j, hjr, hbound⟩ := hmax_lev u v
  have hconnG' : G'.Connected := hconnP.mono le_sup_left
  have huv_nat : G'.diam ≤ intervalLen n r i / 2 + intervalLen n r j / 2 +
      2 * mooreLevel 3 i + 2 * mooreLevel 3 j := by
    rw [← huv]
    have hcast : (G'.dist u v : ℕ∞) = G'.edist u v := (hconnG' u v).coe_dist_eq_edist
    rw [← hcast] at hbound
    exact ENat.natCast_le_natCast.mp hbound
  have hlen_sum : intervalLen n r i / 2 + intervalLen n r j / 2 ≤ n / r + 1 := by
    have hli : intervalLen n r i ≤ n / r + 1 := by unfold intervalLen; split <;> omega
    have hlj : intervalLen n r j ≤ n / r + 1 := by unfold intervalLen; split <;> omega
    omega
  have hdiv_real : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : (n / r) * r ≤ n := Nat.div_mul_le_self n r
    have hcast : (r : ℝ) = (k : ℝ) + 1 := by simp [hr_def]
    rw [← hcast]
    exact_mod_cast this
  have hlev_i : (mooreLevel 3 i : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    simpa [hr_def] using mooreLevel_three_le_logb hr2 hir
  have hlev_j : (mooreLevel 3 j : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    simpa [hr_def] using mooreLevel_three_le_logb hr2 hjr
  have htotal_nat : pathMatchingOpt n k ≤
      n / r + 1 + 2 * mooreLevel 3 i + 2 * mooreLevel 3 j := by omega
  have htotal_real : (pathMatchingOpt n k : ℝ) ≤
      ((n / r : ℕ) : ℝ) + 1 + 2 * (mooreLevel 3 i : ℝ) + 2 * (mooreLevel 3 j : ℝ) := by
    exact_mod_cast htotal_nat
  linarith

/-- Monotonicity of `x ↦ n / x + 4 * log₂ x + 1` for `x ≥ n * ln(2) / 4`. -/
private theorem ub_func_mono {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcrit : (n : ℝ) * Real.log 2 / 4 ≤ a) :
    (n : ℝ) / a + 4 * Real.logb 2 a + 1 ≤ (n : ℝ) / b + 4 * Real.logb 2 b + 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ineq : 1 - a / b ≤ Real.log (b / a) := by
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hdiff : Real.logb 2 b - Real.logb 2 a = Real.log (b / a) / Real.log 2 := by
    rw [← Real.logb_div (ne_of_gt hb) (ne_of_gt ha), Real.logb]
  have h1 : (n : ℝ) / a - (n : ℝ) / b = (n : ℝ) / a * (1 - a / b) := by
    field_simp
  have hnonneg : 0 ≤ 1 - a / b := by
    rw [sub_nonneg, div_le_one hb]; exact hab
  have hcoeff : (n : ℝ) / a ≤ 4 / Real.log 2 := by
    rw [div_le_div_iff₀ ha hlog2]
    linarith
  have h2 : (n : ℝ) / a * (1 - a / b) ≤ 4 / Real.log 2 * Real.log (b / a) :=
    mul_le_mul hcoeff hlog_ineq hnonneg (by positivity)
  have h3 : 4 / Real.log 2 * Real.log (b / a) = 4 * (Real.logb 2 b - Real.logb 2 a) := by
    rw [hdiff]; ring
  linarith

/-- **Theorem 2 (`thm:ubpath`, `eq:ub`, `main.tex:401–407`)**: For all `1 ≤ k ≤ n / 2`, the
smallest achievable diameter `M(n, k)` after adding at most `k` matching non-edges to the
`n`-vertex path `P_n` satisfies
`M(n, k) ≤ n / (k + 1) + 4 * log₂(k + 1) + 1`. -/
theorem pathMatchingOpt_upper_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (pathMatchingOpt n k : ℝ) ≤
      (n : ℝ) / ((k : ℝ) + 1) + 4 * Real.logb 2 ((k : ℝ) + 1) + 1 := by
  by_cases h3 : 3 * (k + 1) ≤ n
  · exact pathMatchingOpt_upper_bound_small_k hk h3
  · by_cases hn5 : n ≤ 5
    · have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
      have hle : pathMatchingOpt n k ≤ n - 1 := by
        have h1 : pathMatchingOpt n k ≤ (pathGraph n).diam := by
          rw [pathMatchingOpt_eq]
          simpa using optDiamDeg_le_of_connected hconn (isValidShortcut_bot (pathGraph n) k 1)
        exact h1.trans (pathGraph_diam_le n)
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
        exact_mod_cast (show 2 ≤ k + 1 by omega)
      have hfrac : (0 : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) := by positivity
      have hnat : (pathMatchingOpt n k : ℝ) ≤ 4 := by
        exact_mod_cast (show pathMatchingOpt n k ≤ 4 by omega)
      linarith
    · let k' := n / 3 - 1
      have hk'1 : 1 ≤ k' := by omega
      have hk'le : k' ≤ k := by omega
      have h3' : 3 * (k' + 1) ≤ n := by omega
      have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
      have hmono_opt : pathMatchingOpt n k ≤ pathMatchingOpt n k' := by
        rw [pathMatchingOpt_eq, pathMatchingOpt_eq, optDiamDeg_eq_toNat, optDiamDeg_eq_toNat]
        exact ENat.toNat_le_toNat (optEdiamDeg_anti (pathGraph n) hk'le le_rfl)
          (optEdiamDeg_ne_top_of_connected hconn k' 1)
      have hub' := pathMatchingOpt_upper_bound_small_k hk'1 h3'
      have hcrit : (n : ℝ) * Real.log 2 / 4 ≤ (k' : ℝ) + 1 := by
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hnat : n ≤ 3 * (k' + 1) + 2 := by omega
        have hr : (n : ℝ) ≤ 3 * ((k' : ℝ) + 1) + 2 := by exact_mod_cast hnat
        have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
        nlinarith
      have hmono_f := ub_func_mono (n := n) (a := (k' : ℝ) + 1) (b := (k : ℝ) + 1)
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hk'le 1) hcrit
      exact le_trans (by exact_mod_cast hmono_opt) (hub'.trans hmono_f)

end UpperBound

end Papers.arxiv_2209_00370
