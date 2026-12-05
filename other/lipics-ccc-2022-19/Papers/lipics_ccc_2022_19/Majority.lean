/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2022_19.BranchingProgram
public import Papers.lipics_ccc_2022_19.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2022_19.BinomialBoundary
import Papers.lipics_ccc_2022_19.KeyLemma
import Papers.lipics_ccc_2022_19.LocalityAndRegularization

/-!
# Composition Complexity Lower Bounds for Majority

This module completes the main lower-bound arguments of Lecomte, Ramakrishnan, and Tan (CCC 2022):

## Main results

* `Papers.«lipics-ccc-2022-19».theorem_28_majority_lower_bound` and
  `Papers.«lipics-ccc-2022-19».theorem_28_majority_asymptotic`: Section 4.2, Theorem 28,
  showing `CC_k(MAJ_n) ≥ (1 / 123) * (n / k) * min (log₂ k) (log₂ (n / k))` for all `n ≥ 2` and
  `k ≥ 1`.
* `Papers.«lipics-ccc-2022-19».theorem_2_main_majority_lower_bound` and
  `Papers.«lipics-ccc-2022-19».theorem_2_main_asymptotic`: Section 1.1, Theorem 2, deducing
  `CC_k(MAJ_n) = Ω_ε((n / k) * log₂ k)` whenever `k ≤ n ^ (1 - ε)`.
* `Papers.«lipics-ccc-2022-19».theorem_3_bounded_width_branching_program_majority`: Section 1.2.1,
  Theorem 3, showing that every width-`W` decision branching program computing `MAJ_n` requires time
  `Ω_W(n * log₂ n)`.
* `Papers.«lipics-ccc-2022-19».nonvacuity_majority_composition` and
  `Papers.«lipics-ccc-2022-19».nonvacuity_majority_branchingProgram`: unconditional non-degenerate
  witnesses inhabiting the composition and bounded-width branching-program hypotheses.
-/

public section

namespace Papers.lipics_ccc_2022_19

/-! ### Analytic and combinatorial helpers for Theorem 28 -/

/-- For `x ≥ 2 ^ 38`, `4 * log₂(x + 1) ≤ 2 ^ (log₂ x / 2)`. -/
private theorem four_mul_logb_succ_le_rpow_half {x : ℝ} (hx : (2 : ℝ) ^ (38 : ℕ) ≤ x) :
    4 * Real.logb 2 (x + 1) ≤ (2 : ℝ) ^ (Real.logb 2 x / 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set L : ℝ := Real.logb 2 x
  have hL_ge : (38 : ℝ) ≤ L := by
    have hlog : Real.logb 2 ((2 : ℝ) ^ (38 : ℕ)) ≤ Real.logb 2 x :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hx
    simpa [L, Real.logb_pow] using hlog
  have hlog_succ : Real.logb 2 (x + 1) ≤ L + 1 := by
    have hle : x + 1 ≤ 2 * x := by
      have : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
      linarith
    have h1 : Real.logb 2 (x + 1) ≤ Real.logb 2 (2 * x) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    rw [Real.logb_mul (by norm_num) hx_pos.ne', Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  set t : ℝ := Real.log 2 * (L / 2)
  have ht_ge : L / 3 ≤ t := by
    dsimp [t]
    nlinarith
  have ht_nonneg : 0 ≤ t := by linarith
  have hexp_ge : t ^ 3 / 6 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nonneg 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, zero_add] at hsum
    have h1 : 0 ≤ 1 + t / 1 + t ^ 2 / 2 := by positivity
    linarith
  have hrpow_eq : (2 : ℝ) ^ (L / 2) = Real.exp t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcube_ge : (L / 3) ^ 3 / 6 ≤ t ^ 3 / 6 := by
    have hpow : (L / 3) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by linarith) ht_ge 3
    linarith
  have hpoly : 4 * (L + 1) ≤ (L / 3) ^ 3 / 6 := by
    have hL2 : (1444 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL3 : (1444 : ℝ) * L ≤ L ^ 3 := by nlinarith
    nlinarith
  rw [hrpow_eq]
  linarith

private theorem nat_le_two_pow_real (q : ℕ) : (q : ℝ) ≤ (2 : ℝ) ^ q := by
  exact_mod_cast (Nat.lt_two_pow_self (n := q)).le

private theorem card_filter_fin_lt {m t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun a : Fin m => a.val < t).card = t := by
  have hbij :
      (Finset.univ.filter fun a : Fin m => a.val < t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ heq
      exact Fin.ext heq
    · intro b hb
      have hbt : b < t := Finset.mem_range.mp hb
      refine ⟨⟨b, lt_of_lt_of_le hbt ht⟩, ?_, rfl⟩
      simp [hbt]
  rw [hbij, Finset.card_range]

private theorem two_mul_logb_rpow_half_eq {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (Real.logb 2 x / 2) * (2 : ℝ) ^ (Real.logb 2 x / 2) = x := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves,
    Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- Case 2 of Theorem 28: when `n' ≥ 16 * 2 ^ (34 * q) * q * k`, the partial-function reduction
from `MAJ_{n'}` to `HW_{n_free}` on the central window forces `log₂ k ≤ 36 * q`. -/
private theorem theorem_28_case2_logb_k_le {n' k m₀ q : ℕ}
    (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (g : Fin m₀ → (Fin n' → Bool) → Bool) (h : (Fin m₀ → Bool) → Bool)
    (hcomp : ∀ x : Fin n' → Bool, majority x = h (fun j => g j x))
    (hloc : ∀ j, IsKLocal k (g j))
    (hq_le : ∀ i, queryCount g i ≤ q)
    (hm₀_ub : (m₀ : ℝ) ≤ 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ))
    (hbig : 16 * 2 ^ (34 * q) * q * k ≤ n') :
    Real.logb 2 (k : ℝ) ≤ 34 * (q : ℝ) + 2 := by
  classical
  set R : ℕ := 2 ^ (34 * q)
  have hR_ge : 2 ^ 34 ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR1 : 1 ≤ R := by omega
  have h2R_le_n' : 2 * R ≤ (Finset.univ : Finset (Fin n')).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ q * k := Nat.mul_pos hq1 hk
    have h2 : 16 * R ≤ 16 * R * (q * k) := Nat.le_mul_of_pos_right _ h1
    have h3 : 16 * R * (q * k) = 16 * R * q * k := by ring
    omega
  obtain ⟨I_control, _, hI_ctrl_card⟩ := Finset.exists_subset_card_eq h2R_le_n'
  let J : Finset (Fin m₀) :=
    Finset.univ.filter fun j => ∃ i ∈ I_control, DependsOn (g j) i
  have hJ_card : J.card ≤ 2 * R * q := by
    have hJ_sub :
        J ⊆ I_control.biUnion fun i => Finset.univ.filter fun j : Fin m₀ => DependsOn (g j) i := by
      intro j hj
      obtain ⟨i, hi, hdep⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdep⟩⟩
    calc
      J.card
        ≤ (I_control.biUnion fun i =>
            Finset.univ.filter fun j : Fin m₀ => DependsOn (g j) i).card :=
          Finset.card_le_card hJ_sub
      _ ≤ ∑ i ∈ I_control, (Finset.univ.filter fun j : Fin m₀ => DependsOn (g j) i).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ I_control, queryCount g i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [queryCount_eq_card]
          congr 1
          ext j
          simp [mem_essentialVars_iff]
      _ ≤ ∑ _i ∈ I_control, q := Finset.sum_le_sum fun i _ => hq_le i
      _ = I_control.card * q := by simp
      _ = 2 * R * q := by rw [hI_ctrl_card]
  let I₀ : Finset (Fin n') := I_control ∪ J.biUnion fun j => essentialVars (g j)
  have hI₀_card : I₀.card ≤ 4 * R * q * k := by
    have hbi : (J.biUnion fun j => essentialVars (g j)).card ≤ J.card * k := by
      calc
        (J.biUnion fun j => essentialVars (g j)).card
          ≤ ∑ j ∈ J, (essentialVars (g j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, k := Finset.sum_le_sum fun j _ =>
            (isKLocal_iff_card_essentialVars_le k (g j)).mp (hloc j)
        _ = J.card * k := by simp
    have h2R_le : 2 * R ≤ 2 * R * q * k := by
      have h1 : 1 ≤ q * k := Nat.mul_pos hq1 hk
      have h2 : 2 * R ≤ 2 * R * (q * k) := Nat.le_mul_of_pos_right _ h1
      have h3 : 2 * R * (q * k) = 2 * R * q * k := by ring
      omega
    have hJk : J.card * k ≤ 2 * R * q * k := Nat.mul_le_mul_right k hJ_card
    have h4eq : 2 * R * q * k + 2 * R * q * k = 4 * R * q * k := by ring
    calc
      I₀.card ≤ I_control.card + (J.biUnion fun j => essentialVars (g j)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * R + J.card * k := by rw [hI_ctrl_card]; exact Nat.add_le_add_left hbi _
      _ ≤ 4 * R * q * k := by omega
  let target : ℕ := max I₀.card (4 * R + 1)
  have htarget_le_half : target ≤ n' / 2 := by
    have h1 : I₀.card ≤ n' / 2 := by
      have h16eq : 4 * (4 * R * q * k) = 16 * R * q * k := by ring
      omega
    have h2 : 4 * R + 1 ≤ n' / 2 := by
      have hqk : 1 ≤ q * k := Nat.mul_pos hq1 hk
      have hmul : 16 * R ≤ 16 * R * q * k := by
        have := Nat.le_mul_of_pos_right (16 * R) hqk
        have heq : 16 * R * (q * k) = 16 * R * q * k := by ring
        omega
      omega
    exact max_le h1 h2
  have hext_le : target - I₀.card ≤ (Finset.univ \ I₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S_ext, hS_ext_sub, hS_ext_card⟩ := Finset.exists_subset_card_eq hext_le
  let I' : Finset (Fin n') := I₀ ∪ S_ext
  have hI₀_sub_I' : I₀ ⊆ I' := Finset.subset_union_left
  have hI_ctrl_sub_I' : I_control ⊆ I' := Finset.subset_union_left.trans hI₀_sub_I'
  have hI'_card : I'.card = target := by
    have hdisj : Disjoint I₀ S_ext := Finset.disjoint_sdiff.mono_right hS_ext_sub
    rw [Finset.card_union_of_disjoint hdisj, hS_ext_card]
    have : I₀.card ≤ target := le_max_left _ _
    omega
  have hI'_ge : 4 * R + 1 ≤ I'.card := hI'_card ▸ le_max_right _ _
  have hI'_le_half : I'.card ≤ n' / 2 := hI'_card ▸ htarget_le_half
  let I_free : Finset (Fin n') := Finset.univ \ I'
  let I_buffer : Finset (Fin n') := I' \ I_control
  let n_free : ℕ := I_free.card
  have hn_free_eq : n_free + I'.card = n' := by
    dsimp [n_free, I_free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I'), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ I'
    rw [Fintype.card_fin] at this
    omega
  have hn_free_ge_half : n' / 2 ≤ n_free := by omega
  have h2n_free_ge : n' ≤ 2 * n_free := by omega
  have hn_free_ge_8R : 8 * R ≤ n_free := by
    have hqk : 1 ≤ q * k := Nat.mul_pos hq1 hk
    have hmul : 16 * R ≤ 16 * R * q * k := by
      have := Nat.le_mul_of_pos_right (16 * R) hqk
      have heq : 16 * R * (q * k) = 16 * R * q * k := by ring
      omega
    omega
  have hI_buf_card : I_buffer.card = I'.card - 2 * R := by
    dsimp [I_buffer]
    rw [Finset.card_sdiff_of_subset hI_ctrl_sub_I', hI_ctrl_card]
  let w_buf : ℕ := (n' + 1) / 2 - (n_free + 1) / 2 - R
  have hw_buf_exact : (n_free + 1) / 2 + R + w_buf = (n' + 1) / 2 := by omega
  have hw_buf_le : w_buf ≤ I_buffer.card := by omega
  obtain ⟨S_buf, hS_buf_sub, hS_buf_card⟩ := Finset.exists_subset_card_eq hw_buf_le
  let x_buf : Fin n' → Bool := fun i => decide (i ∈ S_buf)
  let g' : Fin m₀ → (Fin n_free → Bool) → Bool := fun j y => g j (extendBy I_free x_buf y)
  have hq'_le : ∀ r : Fin n_free, queryCount g' r ≤ q := by
    intro r
    have hle : queryCount g' r ≤ queryCount g (I_free.orderEmbOfFin rfl r) := by
      simp only [queryCount_eq_card]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_essentialVars_iff,
        dependsOn_iff] at hj ⊢
      obtain ⟨y, hy⟩ := hj
      refine ⟨extendBy I_free x_buf y, ?_⟩
      simpa [g', extendBy_flipBit] using hy
    exact hle.trans (hq_le _)
  let S_ctrl (t : ℕ) : Finset (Fin n') :=
    (Finset.univ.filter fun a : Fin I_control.card => a.val < t).image
      (I_control.orderEmbOfFin rfl)
  have hS_ctrl_sub : ∀ t, S_ctrl t ⊆ I_control := by
    intro t i hi
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    exact Finset.orderEmbOfFin_mem I_control rfl a
  have hS_ctrl_card : ∀ t ≤ 2 * R, (S_ctrl t).card = t := by
    intro t ht
    rw [Finset.card_image_of_injective _ (I_control.orderEmbOfFin rfl).injective]
    exact card_filter_fin_lt (hI_ctrl_card.symm ▸ ht)
  let bg (t : ℕ) : Fin n' → Bool := fun i => decide (i ∈ S_buf ∪ S_ctrl t)
  let merge (y : Fin n_free → Bool) (t : ℕ) : Fin n' → Bool := extendBy I_free (bg t) y
  have hhw_merge : ∀ (y : Fin n_free → Bool) (t : ℕ), t ≤ 2 * R →
      hammingWeight (merge y t) = hammingWeight y + w_buf + t := by
    intro y t ht
    rw [hammingWeight_extendBy]
    have hfilt :
        ((Finset.univ \ I_free).filter fun i => bg t i = true) = S_buf ∪ S_ctrl t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, bg,
        decide_eq_true_eq, I_free, not_not]
      refine ⟨fun h => h.2, fun hi => ⟨?_, hi⟩⟩
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_sdiff.mp (hS_buf_sub h1)).1
      · exact hI_ctrl_sub_I' (hS_ctrl_sub t h2)
    have hdisj : Disjoint S_buf (S_ctrl t) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      exact (Finset.mem_sdiff.mp (hS_buf_sub h1)).2 (hS_ctrl_sub t h2)
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hS_buf_card, hS_ctrl_card t ht]
    omega
  have hg_notJ : ∀ (j : Fin m₀), j ∉ J → ∀ (y : Fin n_free → Bool) (t : ℕ),
      g j (merge y t) = g' j y := by
    intro j hj y t
    refine apply_eq_of_eq_on_essentialVars (g j) fun i hi => ?_
    have hi_not_ctrl : i ∉ I_control := by
      intro hctrl
      apply hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hctrl, (mem_essentialVars_iff _ _).mp hi⟩
    by_cases hfree : i ∈ I_free
    · let r := (I_free.orderIsoOfFin rfl).symm ⟨i, hfree⟩
      have hi_eq : i = I_free.orderEmbOfFin rfl r := by
        change i = (I_free.orderIsoOfFin rfl r).val
        simp [r]
      dsimp only [merge]
      rw [hi_eq, extendBy_mem, extendBy_mem]
    · dsimp only [merge]
      rw [extendBy_notMem _ _ _ hfree, extendBy_notMem _ _ _ hfree]
      have hnot_sc : i ∉ S_ctrl t := fun h => hi_not_ctrl (hS_ctrl_sub t h)
      simp [bg, x_buf, hnot_sc]
  have hg_J : ∀ (j : Fin m₀), j ∈ J → ∀ (y : Fin n_free → Bool) (t : ℕ),
      g j (merge y t) = g j (merge (fun _ => false) t) := by
    intro j hj y t
    refine apply_eq_of_eq_on_essentialVars (g j) fun i hi => ?_
    have hi_I' : i ∈ I' := by
      refine hI₀_sub_I' (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
    have hi_not_free : i ∉ I_free := by simp [I_free, hi_I']
    dsimp only [merge]
    rw [extendBy_notMem _ _ _ hi_not_free, extendBy_notMem _ _ _ hi_not_free]
  let evalAt (u : Fin m₀ → Bool) (t : ℕ) : Bool :=
    h fun j => if j ∈ J then g j (merge (fun _ => false) t) else u j
  have hevalAt : ∀ (y : Fin n_free → Bool) (t : ℕ), t ≤ 2 * R →
      evalAt (fun j => g' j y) t = decide ((n_free + 1) / 2 + R ≤ hammingWeight y + t) := by
    intro y t ht
    have hinner :
        (fun j => if j ∈ J then g j (merge (fun _ => false) t) else g' j y) =
          fun j => g j (merge y t) := by
      ext j
      split_ifs with hj
      · exact (hg_J j hj y t).symm
      · exact (hg_notJ j hj y t).symm
    change h (fun j => if j ∈ J then g j (merge (fun _ => false) t) else g' j y) = _
    rw [hinner, ← hcomp (merge y t)]
    rw [Bool.eq_iff_iff, majority_eq_true_iff_ceil, hhw_merge y t ht, decide_eq_true_eq]
    omega
  let h' (u : Fin m₀ → Bool) : ℕ :=
    (n_free + 1) / 2 + R -
      ((Finset.range (2 * R + 1)).filter fun t => evalAt u t = false).card
  let f' (y : Fin n_free → Bool) : ℕ := h' (fun j => g' j y)
  have hf'_window : ∀ y ∈ centralWindow n_free R, f' y = hammingWeight y := by
    intro y hy
    rw [mem_centralWindow_iff] at hy
    set d : ℕ := (n_free + 1) / 2 + R - hammingWeight y
    have hd_le : d ≤ 2 * R + 1 := by omega
    have hfilt :
        ((Finset.range (2 * R + 1)).filter fun t => evalAt (fun j => g' j y) t = false) =
          Finset.range d := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ht, hfalse⟩
        rw [hevalAt y t (by omega)] at hfalse
        simp only [decide_eq_false_iff_not, not_le] at hfalse
        omega
      · intro htd
        have ht : t < 2 * R + 1 := lt_of_lt_of_le htd hd_le
        refine ⟨ht, ?_⟩
        rw [hevalAt y t (by omega)]
        simp only [decide_eq_false_iff_not, not_le]
        omega
    change (n_free + 1) / 2 + R -
      ((Finset.range (2 * R + 1)).filter fun t => evalAt (fun j => g' j y) t = false).card = _
    rw [hfilt, Finset.card_range]
    omega
  have hbdry : ∀ r : Fin n_free,
      probFlipOut (centralWindow n_free R) r ≤ ((2 : ℝ) ^ (17 * q))⁻¹ := by
    intro r
    have h1 : probFlipOut (centralWindow n_free R) r ≤ (R : ℝ)⁻¹ :=
      probFlipOut_centralWindow_le_inv hR1 (by omega) (by omega) r
    have h2 : (R : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (17 * q))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hnat : 2 ^ (17 * q) ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    exact h1.trans h2
  have hcor27 :=
    corollary_27_partial_bounded_queryCount (centralWindow n_free R)
      (centralWindow_nonempty n_free R) f' hf'_window g' h' (fun _ => rfl) hq1 hq'_le hbdry
  have hdef := sub_logb_card_centralWindow_le n_free R
  have hn_free_le_n' : n_free ≤ n' := by omega
  have hlog_mono : Real.logb 2 (n_free + 1 : ℝ) ≤ Real.logb 2 (n' + 1 : ℝ) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have : (n_free : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn_free_le_n'
    linarith
  have hn'_half_le : (n' : ℝ) / 2 ≤ (n_free : ℝ) := by
    have : (n' : ℝ) ≤ 2 * (n_free : ℝ) := by exact_mod_cast h2n_free_ge
    linarith
  have hmain_ineq :
      ((n' : ℝ) / 2) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤
        2 * (n' : ℝ) * (q : ℝ) / (k : ℝ) + Real.logb 2 (n' + 1 : ℝ) := by
    have hstep1 :
        ((n' : ℝ) / 2) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ (n_free : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ :=
      mul_le_mul_of_nonneg_right hn'_half_le (by positivity)
    linarith
  have hn'_ge_2_38 : (2 : ℝ) ^ (38 : ℕ) ≤ (n' : ℝ) := by
    have hnat : 2 ^ 38 ≤ n' := by
      have hqk : 1 ≤ q * k := Nat.mul_pos hq1 hk
      have h1 : 16 * R ≤ 16 * R * q * k := by
        have := Nat.le_mul_of_pos_right (16 * R) hqk
        have heq : 16 * R * (q * k) = 16 * R * q * k := by ring
        omega
      have h2 : 2 ^ 38 ≤ 16 * R := by
        calc
          2 ^ 38 = 16 * 2 ^ 34 := by norm_num
          _ ≤ 16 * R := Nat.mul_le_mul_left 16 hR_ge
      omega
    exact_mod_cast hnat
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := lt_of_lt_of_le (by positivity) hn'_ge_2_38
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hsub :
      ((n' : ℝ) / 4) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ)
  · have hcancel : (1 / 4 : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ 2 * (q : ℝ) / (k : ℝ) := by
      have hmul : (n' : ℝ) * ((1 / 4 : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹) ≤
          (n' : ℝ) * (2 * (q : ℝ) / (k : ℝ)) := by
        linarith [show (n' : ℝ) * ((1 / 4 : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹) =
            ((n' : ℝ) / 4) * ((2 : ℝ) ^ (17 * q))⁻¹ by ring,
          show (n' : ℝ) * (2 * (q : ℝ) / (k : ℝ)) = 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ) by ring]
      exact le_of_mul_le_mul_left hmul hn'_pos
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (18 * q + 3) := by
      have h1 : (k : ℝ) ≤ 8 * (q : ℝ) * (2 : ℝ) ^ (17 * q) := by
        have hmul := mul_le_mul_of_nonneg_right hcancel hk_pos.le
        rw [div_mul_cancel₀ _ hk_pos.ne'] at hmul
        have hpos2 : (0 : ℝ) < 4 * (2 : ℝ) ^ (17 * q) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_right hmul hpos2.le
        have hlhs : (1 / 4 : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ * (k : ℝ) * (4 * (2 : ℝ) ^ (17 * q)) =
            (k : ℝ) := by field_simp
        have hrhs : 2 * (q : ℝ) * (4 * (2 : ℝ) ^ (17 * q)) =
            8 * (q : ℝ) * (2 : ℝ) ^ (17 * q) := by ring
        linarith
      have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := nat_le_two_pow_real q
      calc
        (k : ℝ) ≤ 8 * (q : ℝ) * (2 : ℝ) ^ (17 * q) := h1
        _ ≤ 8 * (2 : ℝ) ^ q * (2 : ℝ) ^ (17 * q) := by gcongr
        _ = (2 : ℝ) ^ (18 * q + 3) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, ← pow_add]
            congr 1; omega
    have hlogk : Real.logb 2 (k : ℝ) ≤ (18 * q + 3 : ℕ) := by
      calc
        Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (18 * q + 3)) :=
          Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le
        _ = (18 * q + 3 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    push_cast at hlogk
    linarith
  · have hsub2 : ((n' : ℝ) / 4) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ Real.logb 2 (n' + 1 : ℝ) := by
      linarith
    have h4log := four_mul_logb_succ_le_rpow_half hn'_ge_2_38
    have hn'_le : (n' : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) * (2 : ℝ) ^ (17 * q) := by
      have hmul : (n' : ℝ) ≤ 4 * Real.logb 2 (n' + 1 : ℝ) * (2 : ℝ) ^ (17 * q) := by
        have hpos : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (17 * q) := by positivity
        have := mul_le_mul_of_nonneg_right hsub2 hpos
        have hlhs : ((n' : ℝ) / 4) * ((2 : ℝ) ^ (17 * q))⁻¹ * (4 * (2 : ℝ) ^ (17 * q)) =
            (n' : ℝ) := by field_simp
        have hrhs : Real.logb 2 (n' + 1 : ℝ) * (4 * (2 : ℝ) ^ (17 * q)) =
            4 * Real.logb 2 (n' + 1 : ℝ) * (2 : ℝ) ^ (17 * q) := by ring
        linarith
      exact hmul.trans (mul_le_mul_of_nonneg_right h4log (by positivity))
    have hhalf_le : (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) ≤ (2 : ℝ) ^ (17 * q) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) := by positivity
      have hn'_le' :
          (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) * (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) ≤
            (2 : ℝ) ^ (Real.logb 2 (n' : ℝ) / 2) * (2 : ℝ) ^ (17 * q) :=
        (two_mul_logb_rpow_half_eq hn'_pos).le.trans hn'_le
      exact le_of_mul_le_mul_left hn'_le' hpos
    have hlogn' : Real.logb 2 (n' : ℝ) ≤ 34 * (q : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (17 * q),
        Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at hhalf_le
      push_cast at hhalf_le
      linarith
    have hk_le_n' : (k : ℝ) ≤ (n' : ℝ) := by
      have hnat : k ≤ n' := by
        have h1 : 1 ≤ 16 * R * q := Nat.mul_pos (Nat.mul_pos (by norm_num) hR1) hq1
        have h2 : k ≤ 16 * R * q * k := Nat.le_mul_of_pos_left k h1
        omega
      exact_mod_cast hnat
    have hlogk : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n' : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le_n'
    linarith

/-! ### Section 4.2: Theorem 28 -/

/-- **Theorem 28** (explicit constant `1 / 123`): For all `n ≥ 2` and `k ≥ 1`,
`CC_k(MAJ_n) ≥ (1 / 123) * (n / k) * min (log₂ k) (log₂ (n / k))`. -/
theorem theorem_28_majority_lower_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) *
        min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) ≤
      (compositionComplexity k (majority (n := n)) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hnk : n < k
  · have hdiv_le_one : (n : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast hnk.le
    have hlog_nonpos : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by positivity) hdiv_le_one
    have hmin_nonpos :
        min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) ≤ 0 :=
      (min_le_right _ _).trans hlog_nonpos
    have hlhs_nonpos :
        (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) *
          min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_nonpos
    exact hlhs_nonpos.trans (Nat.cast_nonneg _)
  · set n' : ℕ := n / 2
    have hn'1 : 1 ≤ n' := by omega
    have h2n'_le : 2 * n' ≤ n := by omega
    have hn_le_3n' : n ≤ 3 * n' := by omega
    set m₀ : ℕ := compositionComplexity k (majority (n := 2 * n'))
    have hm₀_le : m₀ ≤ compositionComplexity k (majority (n := n)) :=
      compositionComplexity_mono_of_selfContaining isSelfContaining_majority h2n'_le hk
    have hc₀ : HasComposition k (majority (n := 2 * n')) m₀ :=
      hasComposition_compositionComplexity hk (majority (n := 2 * n'))
    obtain ⟨g, h, hcomp, hloc, hq_le⟩ :=
      lemma_11_bounded_queryCount isSelfContaining_majority hn'1 hc₀
    set q : ℕ := m₀ * k / n'
    have hdep_le : n' ≤ m₀ * k :=
      le_mul_of_hasComposition_of_forall_dependsOn dependsOn_majority
        ((hasComposition_iff _ _ _).mpr ⟨g, h, hcomp, hloc⟩)
    have hq1 : 1 ≤ q := Nat.div_pos hdep_le hn'1
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hm₀_lb : (n' : ℝ) * (q : ℝ) / (k : ℝ) ≤ (m₀ : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      have hnat : n' * q ≤ m₀ * k := by
        dsimp [q]
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self (m₀ * k) n'
      exact_mod_cast hnat
    have hm₀_ub : (m₀ : ℝ) ≤ 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hdiv : n' * q + m₀ * k % n' = m₀ * k := Nat.div_add_mod (m₀ * k) n'
      have hmod : m₀ * k % n' < n' := Nat.mod_lt _ hn'1
      have hnat : m₀ * k ≤ 2 * n' * q := by nlinarith
      exact_mod_cast hnat
    have hmin_le_41q :
        min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) ≤ 41 * (q : ℝ) := by
      by_cases hcase : n' < 16 * 2 ^ (34 * q) * q * k
      · have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := nat_le_two_pow_real q
        have hn'_lt : (n' : ℝ) < (2 : ℝ) ^ (35 * q + 4) * (k : ℝ) := by
          have hcast : (n' : ℝ) < 16 * (2 : ℝ) ^ (34 * q) * (q : ℝ) * (k : ℝ) := by
            exact_mod_cast hcase
          have hbound : 16 * (2 : ℝ) ^ (34 * q) * (q : ℝ) * (k : ℝ) ≤
              (2 : ℝ) ^ (35 * q + 4) * (k : ℝ) := by
            calc
              16 * (2 : ℝ) ^ (34 * q) * (q : ℝ) * (k : ℝ)
                ≤ 16 * (2 : ℝ) ^ (34 * q) * (2 : ℝ) ^ q * (k : ℝ) := by gcongr
              _ = (2 : ℝ) ^ (35 * q + 4) * (k : ℝ) := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add]
                  congr 2; omega
          linarith
        have hdiv_le : (n : ℝ) / (k : ℝ) ≤ (2 : ℝ) ^ (35 * q + 6) := by
          rw [div_le_iff₀ hk_pos]
          have hn_le_4n' : (n : ℝ) ≤ 4 * (n' : ℝ) := by
            have : n ≤ 4 * n' := by omega
            exact_mod_cast this
          calc
            (n : ℝ) ≤ 4 * (n' : ℝ) := hn_le_4n'
            _ ≤ 4 * ((2 : ℝ) ^ (35 * q + 4) * (k : ℝ)) := by linarith
            _ = (2 : ℝ) ^ (35 * q + 6) * (k : ℝ) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_assoc, ← pow_add]
                congr 2; omega
        have hlog_div : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ 35 * (q : ℝ) + 6 := by
          have h1 : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 ((2 : ℝ) ^ (35 * q + 6)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
          push_cast at h1
          exact h1
        exact (min_le_right _ _).trans (by linarith)
      · have hbig : 16 * 2 ^ (34 * q) * q * k ≤ n' := not_lt.mp hcase
        have hlogk := theorem_28_case2_logb_k_le hk hq1 g h hcomp hloc hq_le hm₀_ub hbig
        exact (min_le_left _ _).trans (by linarith)
    have hn_div3 : (n : ℝ) / 3 ≤ (n' : ℝ) := by
      have : (n : ℝ) ≤ 3 * (n' : ℝ) := by exact_mod_cast hn_le_3n'
      linarith
    calc
      (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) *
          min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ)))
        ≤ (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) * (41 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin_le_41q (by positivity)
      _ = ((n : ℝ) / 3) * (q : ℝ) / (k : ℝ) := by ring
      _ ≤ (n' : ℝ) * (q : ℝ) / (k : ℝ) := by gcongr
      _ ≤ (m₀ : ℝ) := hm₀_lb
      _ ≤ (compositionComplexity k (majority (n := n)) : ℝ) := by exact_mod_cast hm₀_le

/-- **Theorem 28** (asymptotic form): There exists a universal constant `c > 0` such that
`CC_k(MAJ_n) ≥ c * (n / k) * min (log₂ k) (log₂ (n / k))` for all `n ≥ 2` and `k ≥ 1`. -/
theorem theorem_28_majority_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
      c * ((n : ℝ) / (k : ℝ)) *
          min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) ≤
        (compositionComplexity k (majority (n := n)) : ℝ) :=
  ⟨1 / 123, by norm_num, fun _ _ hn hk => theorem_28_majority_lower_bound hn hk⟩

/-! ### Section 1.1: Theorem 2 -/

/-- **Theorem 2** (explicit constant): For any `ε > 0`, `n ≥ 2`, and `1 ≤ k ≤ n ^ (1 - ε)`,
`CC_k(MAJ_n) ≥ ((1 / 123) * min 1 ε) * (n / k) * log₂ k`. -/
theorem theorem_2_main_majority_lower_bound {ε : ℝ} (hε : 0 < ε)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε)) :
    ((1 / 123 : ℝ) * min 1 ε) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
      (compositionComplexity k (majority (n := n)) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hε1 : 1 ≤ ε
  · have hpow_le : (n : ℝ) ^ (1 - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hk_le_one : (k : ℝ) ≤ 1 := hkn.trans hpow_le
    have hk_eq_one : (k : ℝ) = 1 := le_antisymm hk_le_one (by exact_mod_cast hk)
    rw [hk_eq_one, Real.logb_one]
    simp
  · have hε_lt : ε < 1 := not_le.mp hε1
    have hlogk_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    have hlogk_le : Real.logb 2 (k : ℝ) ≤ (1 - ε) * Real.logb 2 (n : ℝ) := by
      calc
        Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (1 - ε)) :=
          Real.logb_le_logb_of_le (by norm_num) hk_pos hkn
        _ = (1 - ε) * Real.logb 2 (n : ℝ) := Real.logb_rpow_eq_mul_logb_of_pos hn_pos
    have hlog_div : Real.logb 2 ((n : ℝ) / (k : ℝ)) = Real.logb 2 (n : ℝ) - Real.logb 2 (k : ℝ) :=
      Real.logb_div hn_pos.ne' hk_pos.ne'
    have hlogn_ge_k : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      nlinarith
    have hmin_ge : min 1 ε * Real.logb 2 (k : ℝ) ≤
        min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) := by
      refine le_min ?_ ?_
      · have : min 1 ε ≤ 1 := min_le_left _ _
        nlinarith
      · rw [hlog_div]
        have : min 1 ε ≤ ε := min_le_right _ _
        nlinarith
    have h28 := theorem_28_majority_lower_bound (n := n) (k := k) hn hk
    calc
      ((1 / 123 : ℝ) * min 1 ε) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ)
        = (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) * (min 1 ε * Real.logb 2 (k : ℝ)) := by ring
      _ ≤ (1 / 123 : ℝ) * ((n : ℝ) / (k : ℝ)) *
            min (Real.logb 2 (k : ℝ)) (Real.logb 2 ((n : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hmin_ge (by positivity)
      _ ≤ (compositionComplexity k (majority (n := n)) : ℝ) := h28

/-- **Theorem 2** (asymptotic form): For every `ε > 0`, there exists `c > 0` such that
`CC_k(MAJ_n) ≥ c * (n / k) * log₂ k` for all `n ≥ 2` and `1 ≤ k ≤ n ^ (1 - ε)`. -/
theorem theorem_2_main_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      c * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
        (compositionComplexity k (majority (n := n)) : ℝ) :=
  ⟨(1 / 123 : ℝ) * min 1 ε, by positivity,
    fun _ _ hn hk hkn => theorem_2_main_majority_lower_bound hε hn hk hkn⟩

/-! ### Section 1.2.1: Theorem 3 -/

private theorem majority_false_ne_true {n : ℕ} (hn : 2 ≤ n) :
    majority (fun _ : Fin n => false) ≠ majority (fun _ : Fin n => true) := by
  have h0 : majority (fun _ : Fin n => false) = false := by
    rw [Bool.eq_false_iff, ne_eq, majority_eq_true_iff, hammingWeight_const_false]
    omega
  have h1 : majority (fun _ : Fin n => true) = true := by
    rw [majority_eq_true_iff, hammingWeight_const_true]
    omega
  rw [h0, h1]
  decide

private theorem bp_time_pos_of_majority {n : ℕ} (hn : 2 ≤ n)
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (hP : ∀ x, P.eval x = majority x) : 1 ≤ P.time := by
  by_contra h0
  have ht0 : P.time = 0 := by omega
  have hlast : Fin.last P.time = (0 : Fin (P.time + 1)) := by
    ext
    simp [Fin.val_last, ht0]
  have hcast : ∀ (x : Fin n → Bool) {i j : Fin (P.time + 1)}, i = j →
      (P.stateAt x i).val = (P.stateAt x j).val := by
    rintro x i _ rfl; rfl
  have hst_eq :
      P.stateAt (fun _ => false) (Fin.last P.time) =
        P.stateAt (fun _ => true) (Fin.last P.time) := by
    apply Fin.ext
    rw [hcast _ hlast, hcast _ hlast, PaperLib.TerminalBranchingProgram.stateAt_zero,
      PaperLib.TerminalBranchingProgram.stateAt_zero]
  have heq : P.eval (fun _ => false) = P.eval (fun _ => true) := by
    change P.output (P.stateAt (fun _ => false) (Fin.last P.time)) =
      P.output (P.stateAt (fun _ => true) (Fin.last P.time))
    rw [hst_eq]
  rw [hP, hP] at heq
  exact majority_false_ne_true hn heq

private theorem bp_width_ge_two_of_majority {n W : ℕ} (hn : 2 ≤ n)
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (hW : HasBoundedWidth P W) (hP : ∀ x, P.eval x = majority x) : 2 ≤ W := by
  by_contra hlt
  have hlast_le : P.width (Fin.last P.time) ≤ 1 := by
    have := (hasBoundedWidth_iff P W).mp hW (Fin.last P.time)
    omega
  have hst_eq :
      P.stateAt (fun _ => false) (Fin.last P.time) =
        P.stateAt (fun _ => true) (Fin.last P.time) := by
    apply Fin.ext
    have h1 := (P.stateAt (fun _ => false) (Fin.last P.time)).isLt
    have h2 := (P.stateAt (fun _ => true) (Fin.last P.time)).isLt
    omega
  have heq : P.eval (fun _ => false) = P.eval (fun _ => true) := by
    change P.output (P.stateAt (fun _ => false) (Fin.last P.time)) =
      P.output (P.stateAt (fun _ => true) (Fin.last P.time))
    rw [hst_eq]
  rw [hP, hP] at heq
  exact majority_false_ne_true hn heq

/-- **Theorem 3**: For every width bound `W ≥ 1`, there exists `c > 0` such that any width-`W`
decision branching program computing `MAJ_n` (`n ≥ 2`) has time at least `c * n * log₂ n`. -/
theorem theorem_3_bounded_width_branching_program_majority (W : ℕ) (hW1 : 1 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (P : PaperLib.DecisionBranchingProgram (Fin n) Bool),
      HasBoundedWidth P W → (∀ x, P.eval x = majority x) →
      c * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (P.time : ℝ) := by
  by_cases hW2 : W < 2
  · refine ⟨1, by norm_num, fun n hn P hW hP => ?_⟩
    have := bp_width_ge_two_of_majority hn P hW hP
    omega
  · have hW_ge2 : 2 ≤ W := not_lt.mp hW2
    set B : ℕ := Nat.clog 2 W
    have hB1 : 1 ≤ B := by
      have hlt : 2 ^ 0 < W := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
    set K : ℕ := 492 * W * B
    set N₀ : ℕ := K * K
    have hK_ge : 2 ≤ K := by
      dsimp [K]
      nlinarith
    have hN₀_ge4 : 4 ≤ N₀ := by
      dsimp [N₀]
      nlinarith
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hlogN₀_pos : 0 < Real.logb 2 (N₀ : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show 2 ≤ N₀ by omega)
      have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (N₀ : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    set c₁ : ℝ := (3936 * (W : ℝ) ^ 2 * (B : ℝ))⁻¹
    set c₂ : ℝ := ((N₀ : ℝ) * Real.logb 2 (N₀ : ℝ))⁻¹
    refine ⟨min c₁ c₂, by positivity, fun n hn P hW hP => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    by_cases hsmall : n < N₀
    · have htime1 : (1 : ℝ) ≤ (P.time : ℝ) := by exact_mod_cast bp_time_pos_of_majority hn P hP
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall.le
      have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N₀ : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le
      calc
        min c₁ c₂ * (n : ℝ) * Real.logb 2 (n : ℝ)
          ≤ c₂ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
            have hc : min c₁ c₂ ≤ c₂ := min_le_right _ _
            have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := mul_nonneg hn_pos.le hlogn_nonneg
            nlinarith
        _ ≤ c₂ * ((N₀ : ℝ) * Real.logb 2 (N₀ : ℝ)) := by
            have hmul : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (N₀ : ℝ) * Real.logb 2 (N₀ : ℝ) :=
              mul_le_mul hn_le hlog_le hlogn_nonneg hN₀_pos.le
            have hc2 : 0 ≤ c₂ := by positivity
            nlinarith
        _ = 1 := inv_mul_cancel₀ (mul_pos hN₀_pos hlogN₀_pos).ne'
        _ ≤ (P.time : ℝ) := htime1
    · have hN₀_le : N₀ ≤ n := not_lt.mp hsmall
      set k : ℕ := Nat.sqrt n
      have hk_ge_K : K ≤ k := by
        have hsq : K ≤ Nat.sqrt (K * K) := by rw [Nat.sqrt_eq]
        exact hsq.trans (Nat.sqrt_le_sqrt hN₀_le)
      have hk_ge2 : 2 ≤ k := le_trans hK_ge hk_ge_K
      have h2W_le_k : 2 * W ≤ k := by
        have : 2 * W ≤ K := by
          dsimp [K]
          have : 1 ≤ B := hB1
          nlinarith
        exact this.trans hk_ge_K
      have hWk : W ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_sq_le : k * k ≤ n := Nat.sqrt_le n
      have hkn_rpow : (k : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        rw [Real.le_sqrt hk_pos.le hn_pos.le]
        have : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_sq_le
        linarith [sq (k : ℝ)]
      have h2_lb :=
        theorem_2_main_majority_lower_bound (ε := 1 / 2) (by norm_num) hn hk1 hkn_rpow
      have hmin_half : min (1 : ℝ) (1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hmin_half] at h2_lb
      have hP_eval : P.eval = majority := funext hP
      have hbp_ub := compositionComplexity_le_of_decisionBranchingProgram_real P hW hW1 hWk
      rw [hP_eval] at hbp_ub
      have hdiv_ge : (k : ℝ) / (2 * (W : ℝ)) ≤ ((k / W : ℕ) : ℝ) := by
        have hq_ge : 1 ≤ k / W := Nat.div_pos hWk hW1
        have hdiv := Nat.div_add_mod k W
        have hmod : k % W < W := Nat.mod_lt k hW1
        have hnat : k ≤ 2 * W * (k / W) := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        have hcast : (k : ℝ) ≤ 2 * (W : ℝ) * ((k / W : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hdiv_pos : (0 : ℝ) < ((k / W : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos hWk hW1)
      have htime_div :
          (P.time : ℝ) / ((k / W : ℕ) : ℝ) ≤ (P.time : ℝ) * (2 * (W : ℝ)) / (k : ℝ) := by
        calc
          (P.time : ℝ) / ((k / W : ℕ) : ℝ)
            ≤ (P.time : ℝ) / ((k : ℝ) / (2 * (W : ℝ))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdiv_ge
          _ = (P.time : ℝ) * (2 * (W : ℝ)) / (k : ℝ) := by field_simp
      have hcomb :
          (1 / 246 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
            (2 * (W : ℝ) ^ 2 * (B : ℝ)) * ((P.time : ℝ) / (k : ℝ)) + (W : ℝ) * (B : ℝ) := by
        have hwb_nn : (0 : ℝ) ≤ (W : ℝ) * (B : ℝ) := by positivity
        have hbp2 :
            ((P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1) * (W : ℝ) * (B : ℝ) ≤
              (2 * (W : ℝ) ^ 2 * (B : ℝ)) * ((P.time : ℝ) / (k : ℝ)) + (W : ℝ) * (B : ℝ) := by
          have h1 :
              ((P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1) * ((W : ℝ) * (B : ℝ)) ≤
                ((P.time : ℝ) * (2 * (W : ℝ)) / (k : ℝ) + 1) * ((W : ℝ) * (B : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hwb_nn
          have hlhs :
              ((P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1) * (W : ℝ) * (B : ℝ) =
                ((P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1) * ((W : ℝ) * (B : ℝ)) := by ring
          have hrhs :
              ((P.time : ℝ) * (2 * (W : ℝ)) / (k : ℝ) + 1) * ((W : ℝ) * (B : ℝ)) =
                (2 * (W : ℝ) ^ 2 * (B : ℝ)) * ((P.time : ℝ) / (k : ℝ)) + (W : ℝ) * (B : ℝ) := by
            ring
          linarith
        linarith
      have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
        have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk_ge2)
        rwa [Real.logb_self_eq_one (by norm_num)] at h1
      have hk_le_ndivk : (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast hk_sq_le
      have habsorb :
          (W : ℝ) * (B : ℝ) ≤ (1 / 492 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) := by
        have hK_real : 492 * (W : ℝ) * (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_K
        have hk_le_prod : (k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) := by
          calc
            (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
            _ ≤ ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul hk_le_ndivk hlogk_ge1 (by norm_num) (by positivity)
        linarith
      have hhalf_lb :
          (1 / 492 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
            (2 * (W : ℝ) ^ 2 * (B : ℝ)) * ((P.time : ℝ) / (k : ℝ)) := by
        linarith
      have hmul_k :
          (1 / 492 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) ≤
            (2 * (W : ℝ) ^ 2 * (B : ℝ)) * (P.time : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hhalf_lb hk_pos.le
        have hlhs :
            (1 / 492 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) * (k : ℝ) =
              (1 / 492 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) := by field_simp
        have hrhs :
            (2 * (W : ℝ) ^ 2 * (B : ℝ)) * ((P.time : ℝ) / (k : ℝ)) * (k : ℝ) =
              (2 * (W : ℝ) ^ 2 * (B : ℝ)) * (P.time : ℝ) := by field_simp
        linarith
      have hlogn_le_4logk : Real.logb 2 (n : ℝ) ≤ 4 * Real.logb 2 (k : ℝ) := by
        have hn_le_k4 : (n : ℝ) ≤ (k : ℝ) ^ 4 := by
          have hlt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
          have h1 : k + 1 ≤ 2 * k := by omega
          have h2 : (k + 1) * (k + 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul h1 h1
          have h3 : (2 * k) * (2 * k) ≤ (k * k) * (k * k) := by
            have hk2 : 2 * k ≤ k * k := by nlinarith
            exact Nat.mul_le_mul hk2 hk2
          have h4 : n ≤ k ^ 4 := by
            have : (k * k) * (k * k) = k ^ 4 := by ring
            omega
          exact_mod_cast h4
        calc
          Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((k : ℝ) ^ 4) :=
            Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le_k4
          _ = 4 * Real.logb 2 (k : ℝ) := by rw [Real.logb_pow]; norm_num
      have hfinal_mul :
          (1 / 1968 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
            (2 * (W : ℝ) ^ 2 * (B : ℝ)) * (P.time : ℝ) := by
        have hstep :
            (1 / 1968 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
              (1 / 492 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) := by
          nlinarith
        exact hstep.trans hmul_k
      have hc1_le : c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (P.time : ℝ) := by
        have hden_pos : (0 : ℝ) < 2 * (W : ℝ) ^ 2 * (B : ℝ) := by positivity
        have hdiv := (div_le_iff₀ hden_pos).mpr
          (by linarith : (1 / 1968 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
            (P.time : ℝ) * (2 * (W : ℝ) ^ 2 * (B : ℝ)))
        have heq :
            (1 / 1968 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) / (2 * (W : ℝ) ^ 2 * (B : ℝ)) =
              c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
          dsimp [c₁]
          field_simp
          ring
        linarith
      have hmin_le : min c₁ c₂ ≤ c₁ := min_le_left _ _
      have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := mul_nonneg hn_pos.le hlogn_nonneg
      nlinarith

/-! ### Non-vacuity witnesses -/

/-- Unconditional non-degenerate witness for `HasComposition` and `compositionComplexity` on
`MAJ_4` with locality `k = 2`. -/
theorem nonvacuity_majority_composition :
    HasComposition 2 (majority (n := 4)) 4 ∧
      2 ≤ compositionComplexity 2 (majority (n := 4)) ∧
      compositionComplexity 2 (majority (n := 4)) ≤ 4 := by
  have hc : HasComposition 2 (majority (n := 4)) 4 :=
    hasComposition_self (by norm_num) (majority (n := 4))
  have hlb : 4 ≤ compositionComplexity 2 (majority (n := 4)) * 2 :=
    le_mul_compositionComplexity_of_forall_dependsOn (by norm_num) (dependsOn_majority (n := 4))
  exact ⟨hc, by omega, compositionComplexity_le hc⟩

/-- Unconditional non-degenerate witness for `HasBoundedWidth` and `DecisionBranchingProgram`
computing `MAJ_4` in time `4` and width at most `5`. -/
theorem nonvacuity_majority_branchingProgram :
    ∃ P : PaperLib.DecisionBranchingProgram (Fin 4) Bool,
      HasBoundedWidth P 5 ∧ (∀ x, P.eval x = majority x) ∧ P.time = 4 :=
  ⟨majorityBranchingProgram 4, majorityBranchingProgram_hasBoundedWidth 4,
    majorityBranchingProgram_eval 4, rfl⟩

end Papers.lipics_ccc_2022_19
