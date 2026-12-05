module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Combinatorial Proof of
   the Existence of Dense subsets in R without the "Steinhaus" like Property", arXiv:2201.03735,
   https://arxiv.org/abs/2201.03735, DOI: https://doi.org/10.1080/00029890.2022.2144665.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Triadic Difference Graph for Dense Non-Steinhaus Sets

This module formalizes the dense subset `S ⊆ ℝ` of triadic rationals with odd numerator away from
even integers and the associated Cayley-type difference graph `G` on `ℝ` from Sadhukhan's paper
(arXiv:2201.03735).

## Main declarations

* `Papers.arxiv_2201_03735.triadicOddSet`: the set
  `{2N + (2k + 1) / 3^n | |2k + 1| < 3^n, N, k ∈ ℤ, n ∈ ℕ}`.
* `Papers.arxiv_2201_03735.dense_triadicOddSet`: `triadicOddSet` is dense in `ℝ`.
* `Papers.arxiv_2201_03735.triadicDiffGraph`: the simple graph on `ℝ` where `a` and `b` are
  adjacent iff `|a - b| ∈ triadicOddSet`.
* `Papers.arxiv_2201_03735.walk_sub_repr` and
  `Papers.arxiv_2201_03735.odd_closed_walk_zero_eq_triadic`: algebraic parity invariant along
  walks in `triadicDiffGraph`, showing any odd closed walk yields `0 = 2N' + (2k' + 1) / 3^n'`.
* `Papers.arxiv_2201_03735.no_odd_cycle_triadicDiffGraph` and
  `Papers.arxiv_2201_03735.isBipartite_triadicDiffGraph`: `triadicDiffGraph` contains no odd
  cycles and is therefore bipartite.

## Source correspondence

* `main.tex` (proof of Theorem, lines 55–56):
  * Definition and density of `S`: `triadicOddSet`, `dense_triadicOddSet`,
    `exists_mem_triadicOddSet_Ioo`.
  * Graph `G` on `ℝ` with `|a - b| ∈ S`: `triadicDiffGraph`.
  * Absence of odd cycles and bipartiteness of `G`: `odd_closed_walk_zero_eq_triadic`,
    `no_odd_cycle_triadicDiffGraph`, `isBipartite_triadicDiffGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_03735

open Filter Set Topology

/-- The subset `S ⊆ ℝ` consisting of real numbers `2 * N + (2 * k + 1) / 3^n` with `N, k : ℤ`,
`n : ℕ`, and `|2 * k + 1| < 3^n`. -/
def triadicOddSet : Set ℝ :=
  {x : ℝ | ∃ (N k : ℤ) (n : ℕ),
    |2 * k + 1| < (3 : ℤ) ^ n ∧ x = 2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n}

/-- Definitional unfolding of `triadicOddSet`. -/
theorem triadicOddSet_def :
    triadicOddSet =
      {x : ℝ | ∃ (N k : ℤ) (n : ℕ),
        |2 * k + 1| < (3 : ℤ) ^ n ∧ x = 2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n} :=
  (rfl)

/-- Membership characterization for `triadicOddSet`. -/
theorem mem_triadicOddSet_iff {x : ℝ} :
    x ∈ triadicOddSet ↔
      ∃ (N k : ℤ) (n : ℕ),
        |2 * k + 1| < (3 : ℤ) ^ n ∧ x = 2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n :=
  Iff.rfl

/-- Any number of the form `2 * N + (2 * k + 1) / 3^n` (`N, k : ℤ`, `n : ℕ`) is nonzero. -/
theorem triadic_odd_ne_zero (N k : ℤ) (n : ℕ) :
    2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n ≠ 0 := by
  intro h0
  have hpow : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hreal : (2 * (N * (3 : ℤ) ^ n + k) + 1 : ℤ) = (0 : ℤ) := by
    have hmul : (2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n) * (3 : ℝ) ^ n = 0 := by
      rw [h0, zero_mul]
    rw [add_mul, div_mul_cancel₀ _ hpow] at hmul
    exact_mod_cast (show ((2 * (N * (3 : ℤ) ^ n + k) + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
  omega

/-- Zero does not belong to `triadicOddSet`. -/
theorem zero_notMem_triadicOddSet : (0 : ℝ) ∉ triadicOddSet := by
  rintro ⟨N, k, n, _, hx⟩
  exact triadic_odd_ne_zero N k n hx.symm

/-- `triadicOddSet` is closed under negation. -/
theorem neg_mem_triadicOddSet {x : ℝ} (hx : x ∈ triadicOddSet) : -x ∈ triadicOddSet := by
  rcases hx with ⟨N, k, n, hk, rfl⟩
  refine ⟨-N, -k - 1, n, ?_, ?_⟩
  · have : 2 * (-k - 1) + 1 = -(2 * k + 1) := by ring
    rwa [this, abs_neg]
  · push_cast
    ring

/-- Negation invariance of membership in `triadicOddSet`. -/
@[simp]
theorem neg_mem_triadicOddSet_iff {x : ℝ} : -x ∈ triadicOddSet ↔ x ∈ triadicOddSet :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_triadicOddSet h, neg_mem_triadicOddSet⟩

/-- Absolute value invariance of membership in `triadicOddSet`. -/
@[simp]
theorem abs_mem_triadicOddSet_iff {x : ℝ} : |x| ∈ triadicOddSet ↔ x ∈ triadicOddSet := by
  rcases abs_choice x with h | h <;> rw [h]
  exact neg_mem_triadicOddSet_iff

private lemma exists_odd_int_near_unit_interval {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    ∃ k : ℤ, |2 * k + 1| < (3 : ℤ) ^ n ∧
      |t - (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n| ≤ 2 / (3 : ℝ) ^ n := by
  have hoddM : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide : Odd (3 : ℤ))
  obtain ⟨h, hM⟩ := hoddM
  let M : ℤ := (3 : ℤ) ^ n
  have hM3 : 3 ≤ M := by
    calc (3 : ℤ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hh1 : 1 ≤ h := by omega
  let k₀ : ℤ := ⌊(M : ℝ) * t / 2⌋
  let k : ℤ := max (-h) (min (h - 1) k₀)
  have hk_lo : -h ≤ k := le_max_left _ _
  have hk_hi : k ≤ h - 1 := max_le (by omega) (min_le_left _ _)
  have hk_abs : |2 * k + 1| < M := by
    rw [abs_lt]
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < M)
  have hM_real : (M : ℝ) = 2 * (h : ℝ) + 1 := by exact_mod_cast hM
  have hMt_lo : -(2 * (h : ℝ) + 1) ≤ (M : ℝ) * t := by
    rw [← hM_real]
    nlinarith
  have hMt_hi : (M : ℝ) * t ≤ 2 * (h : ℝ) + 1 := by
    rw [← hM_real]
    nlinarith
  have hk₀_lo : 2 * (k₀ : ℝ) ≤ (M : ℝ) * t := by
    have := Int.floor_le ((M : ℝ) * t / 2)
    linarith
  have hk₀_hi : (M : ℝ) * t < 2 * (k₀ : ℝ) + 2 := by
    have := Int.lt_floor_add_one ((M : ℝ) * t / 2)
    linarith
  have hdist : |(M : ℝ) * t - (2 * (k : ℝ) + 1)| ≤ 2 := by
    by_cases h1 : k₀ < -h
    · have hk_eq : k = -h := by
        dsimp [k]
        rw [min_eq_right (by omega), max_eq_left (by omega)]
      have hk₀_real : (k₀ : ℝ) ≤ -(h : ℝ) - 1 := by exact_mod_cast (by omega : k₀ ≤ -h - 1)
      rw [hk_eq]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · by_cases h2 : h - 1 < k₀
      · have hk_eq : k = h - 1 := by
          dsimp [k]
          rw [min_eq_left (by omega), max_eq_right (by omega)]
        have hk₀_real : (h : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : h ≤ k₀)
        rw [hk_eq]
        push_cast
        rw [abs_le]
        constructor <;> linarith
      · have hk_eq : k = k₀ := by
          dsimp [k]
          rw [min_eq_right (by omega), max_eq_right (by omega)]
        rw [hk_eq, abs_le]
        constructor <;> linarith
  refine ⟨k, hk_abs, ?_⟩
  have hM_eq : (M : ℝ) = (3 : ℝ) ^ n := by dsimp [M]; norm_cast
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
  have hmul : (t - (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n) * (3 : ℝ) ^ n =
      (M : ℝ) * t - (2 * (k : ℝ) + 1) := by
    rw [hM_eq]
    field_simp [h3pos.ne']
  have hdiv : |t - (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n| =
      |(M : ℝ) * t - (2 * (k : ℝ) + 1)| / (3 : ℝ) ^ n := by
    rw [← hmul, abs_mul, abs_of_pos h3pos, mul_div_cancel_right₀ _ h3pos.ne']
  rw [hdiv]
  exact div_le_div_of_nonneg_right hdist h3pos.le

/-- Every real number is arbitrarily close to an element of `triadicOddSet`. -/
theorem exists_mem_triadicOddSet_dist_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ triadicOddSet, |x - s| < ε := by
  let N : ℤ := ⌊(x + 1) / 2⌋
  let t : ℝ := x - 2 * (N : ℝ)
  have ht_lo : -1 ≤ t := by
    have := Int.floor_le ((x + 1) / 2)
    dsimp [t, N]
    linarith
  have ht_hi : t ≤ 1 := by
    have := Int.lt_floor_add_one ((x + 1) / 2)
    dsimp [t, N]
    linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 3)
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 m
  have hpow_gt : 2 / ε < (3 : ℝ) ^ n := by
    have h3m : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]
    exact lt_of_lt_of_le hm h3m
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
  have hbound : 2 / (3 : ℝ) ^ n < ε := by
    rw [div_lt_iff₀ hpow_pos]
    rw [div_lt_iff₀ hε] at hpow_gt
    linarith
  obtain ⟨k, hk, hdist⟩ := exists_odd_int_near_unit_interval hn1 ht_lo ht_hi
  refine ⟨2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n, ⟨N, k, n, hk, rfl⟩, ?_⟩
  have hsub : x - (2 * (N : ℝ) + (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n) =
      t - (2 * (k : ℝ) + 1) / (3 : ℝ) ^ n := by
    dsimp [t]
    ring
  rw [hsub]
  exact lt_of_le_of_lt hdist hbound

/-- Every nonempty open interval `(a, b)` intersects `triadicOddSet`. -/
theorem exists_mem_triadicOddSet_Ioo {a b : ℝ} (hab : a < b) :
    ∃ s ∈ triadicOddSet, s ∈ Set.Ioo a b := by
  obtain ⟨s, hs, hdist⟩ :=
    exists_mem_triadicOddSet_dist_lt ((a + b) / 2) (by linarith : 0 < (b - a) / 2)
  rw [abs_lt] at hdist
  exact ⟨s, hs, ⟨by linarith, by linarith⟩⟩

/-- For every `ε > 0`, `triadicOddSet` contains an element in `(0, ε)`. -/
theorem exists_mem_triadicOddSet_Ioo_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ triadicOddSet, s ∈ Set.Ioo 0 ε :=
  exists_mem_triadicOddSet_Ioo hε

/-- The set `triadicOddSet` is dense in `ℝ`. -/
theorem dense_triadicOddSet : Dense triadicOddSet := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨s, hs, hdist⟩ := exists_mem_triadicOddSet_dist_lt x hr
  refine ⟨s, ?_, hs⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
  exact hdist

/-- The infinite graph `G` on vertex set `ℝ` in which `a` and `b` are adjacent iff
`|a - b| ∈ triadicOddSet`. -/
def triadicDiffGraph : SimpleGraph ℝ where
  Adj a b := |a - b| ∈ triadicOddSet
  symm.symm _ _ h := by simpa only [abs_sub_comm] using h
  loopless := ⟨fun _ h ↦ zero_notMem_triadicOddSet (by simpa only [sub_self, abs_zero] using h)⟩

/-- Definitional unfolding of `triadicDiffGraph`. -/
theorem triadicDiffGraph_def :
    triadicDiffGraph =
      { Adj := fun a b ↦ |a - b| ∈ triadicOddSet
        symm := ⟨fun _ _ h ↦ by simpa only [abs_sub_comm] using h⟩
        loopless := ⟨fun _ h ↦
          zero_notMem_triadicOddSet (by simpa only [sub_self, abs_zero] using h)⟩ } :=
  (rfl)

/-- Adjacency characterization for `triadicDiffGraph`. -/
@[simp]
theorem triadicDiffGraph_adj {a b : ℝ} :
    triadicDiffGraph.Adj a b ↔ |a - b| ∈ triadicOddSet :=
  Iff.rfl

/-- Adjacent vertices in `triadicDiffGraph` have difference in `triadicOddSet`. -/
theorem sub_mem_triadicOddSet_of_adj {a b : ℝ} (h : triadicDiffGraph.Adj a b) :
    b - a ∈ triadicOddSet := by
  rw [triadicDiffGraph_adj, abs_mem_triadicOddSet_iff] at h
  simpa only [neg_sub] using neg_mem_triadicOddSet h

/-- Along any walk `p` from `u` to `v` in `triadicDiffGraph`, the displacement `v - u` has the
form `2 * N + r / 3^n` with `r ≡ p.length (mod 2)`. -/
theorem walk_sub_repr {u v : ℝ} (p : triadicDiffGraph.Walk u v) :
    ∃ (N r : ℤ) (n : ℕ),
      v - u = 2 * (N : ℝ) + (r : ℝ) / (3 : ℝ) ^ n ∧ r % 2 = (p.length : ℤ) % 2 := by
  induction p with
  | nil =>
    exact ⟨0, 0, 0, by norm_num, by simp⟩
  | @cons u x v hux pxv ih =>
    obtain ⟨N₁, k₁, n₁, _, hx⟩ := sub_mem_triadicOddSet_of_adj hux
    obtain ⟨N₂, r₂, n₂, hvx, hr₂⟩ := ih
    let n : ℕ := max n₁ n₂
    have hn₁ : n₁ ≤ n := le_max_left n₁ n₂
    have hn₂ : n₂ ≤ n := le_max_right n₁ n₂
    let r : ℤ := (2 * k₁ + 1) * (3 : ℤ) ^ (n - n₁) + r₂ * (3 : ℤ) ^ (n - n₂)
    refine ⟨N₁ + N₂, r, n, ?_, ?_⟩
    · have h3_1 : (3 : ℝ) ^ n₁ ≠ 0 := pow_ne_zero n₁ (by norm_num)
      have h3_2 : (3 : ℝ) ^ n₂ ≠ 0 := pow_ne_zero n₂ (by norm_num)
      have hpow1 : (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n - n₁) = (3 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hn₁]
      have hpow2 : (3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n - n₂) = (3 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hn₂]
      have hterm1 : (2 * (k₁ : ℝ) + 1) / (3 : ℝ) ^ n₁ =
          ((2 * (k₁ : ℝ) + 1) * (3 : ℝ) ^ (n - n₁)) / (3 : ℝ) ^ n := by
        rw [← hpow1]
        field_simp [h3_1, pow_ne_zero (n - n₁) (by norm_num : (3 : ℝ) ≠ 0)]
      have hterm2 : (r₂ : ℝ) / (3 : ℝ) ^ n₂ =
          ((r₂ : ℝ) * (3 : ℝ) ^ (n - n₂)) / (3 : ℝ) ^ n := by
        rw [← hpow2]
        field_simp [h3_2, pow_ne_zero (n - n₂) (by norm_num : (3 : ℝ) ≠ 0)]
      have hvu : v - u = (x - u) + (v - x) := by ring
      rw [hvu, hx, hvx, hterm1, hterm2]
      push_cast [r]
      ring
    · have hodd₁ : (3 : ℤ) ^ (n - n₁) % 2 = 1 :=
        Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
      have hodd₂ : (3 : ℤ) ^ (n - n₂) % 2 = 1 :=
        Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
      have hmod_r : r % 2 = (1 + r₂ % 2) % 2 := by
        dsimp [r]
        rw [Int.add_emod, Int.mul_emod, Int.mul_emod r₂, hodd₁, hodd₂]
        omega
      rw [hmod_r, hr₂, SimpleGraph.Walk.length_cons]
      omega

/-- Any odd closed walk in `triadicDiffGraph` forces `0 = 2 * N' + (2 * k' + 1) / 3^n'`
for integers `N', k'` and natural number `n'`. -/
theorem odd_closed_walk_zero_eq_triadic {u : ℝ} {w : triadicDiffGraph.Walk u u}
    (hw : Odd w.length) :
    ∃ (N' k' : ℤ) (n' : ℕ), (0 : ℝ) = 2 * (N' : ℝ) + (2 * (k' : ℝ) + 1) / (3 : ℝ) ^ n' := by
  obtain ⟨N, r, n, hsub, hmod⟩ := walk_sub_repr w
  have hwmod : (w.length : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hw
  have hrmod : r % 2 = 1 := hmod.trans hwmod
  let k' : ℤ := (r - 1) / 2
  have hr_eq : r = 2 * k' + 1 := by omega
  refine ⟨N, k', n, ?_⟩
  rw [sub_self, hr_eq] at hsub
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using hsub

/-- Every closed walk in `triadicDiffGraph` has even length. -/
theorem even_length_closed_walk_triadicDiffGraph (u : ℝ) (w : triadicDiffGraph.Walk u u) :
    Even w.length := by
  by_contra hnot
  obtain ⟨N', k', n', h0⟩ := odd_closed_walk_zero_eq_triadic (Nat.not_even_iff_odd.mp hnot)
  exact triadic_odd_ne_zero N' k' n' h0.symm

/-- `triadicDiffGraph` contains no simple cycle of odd length. -/
theorem no_odd_cycle_triadicDiffGraph :
    ¬ ∃ (u : ℝ) (c : triadicDiffGraph.Walk u u), c.IsCycle ∧ Odd c.length := by
  rintro ⟨u, c, _, hodd⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (even_length_closed_walk_triadicDiffGraph u c)

/-- `triadicDiffGraph` is bipartite. -/
theorem isBipartite_triadicDiffGraph : triadicDiffGraph.IsBipartite :=
  SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mpr no_odd_cycle_triadicDiffGraph

end Papers.arxiv_2201_03735
