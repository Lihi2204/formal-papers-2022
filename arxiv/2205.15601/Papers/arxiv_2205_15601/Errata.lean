/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2205_15601.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Unbounded-Coefficient and Finite-Subset Variants

This module establishes counterexamples showing that three omitted regularity hypotheses in the
base-$b$ lacunary linear independence statements are essential for every integer base $b \ge 2$:
uniform coefficient boundedness for prime-progression series, index-set infinitude for sparse
lacunary series, and uniform coefficient boundedness for sparse lacunary series.

## Main declarations

* `Papers.arxiv_2205_15601.erratum_thm1_unbounded_counterexample`: counterexample with
  $S_{i,j} = \mathbb{N}_{\ge 1}$, $a_{1,2}(n) = 2(b^{2n-1} - 1)$, and $a_{i,j} \equiv 1$
  otherwise, satisfying all prime-progression, infinitude, nonzero-coefficient, and open-unit-disk
  convergence conditions while evaluating at $z = 1/b$ to $f_{1,2}(1/b) = 2$.
* `Papers.arxiv_2205_15601.erratum_thm3_finite_subset_counterexample`: counterexample on
  $A = \{(1, 2)\}$ with finite index set $T_{1,2} = \{1\}$ and $a_{1,2} \equiv 1$, yielding
  $f_{1,2}(1/b) = b^{-1} \in \mathbb{Q}$.
* `Papers.arxiv_2205_15601.erratum_thm3_unbounded_counterexample`: counterexample on
  $A = \{(1, 2)\}$ with infinite index set $T_{1,2} = \mathbb{N}_{\ge 1}$ and unbounded
  coefficients $a_{1,2}(n) = 2(b^{2n-1} - 1)$, converging on $|z| < 1$ and evaluating to
  $f_{1,2}(1/b) = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_15601

private def shiftOneEquiv : ℕ ≃ Set.Ici (1 : ℕ) where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun k := k.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

private lemma ici_one_infinite : (Set.Ici (1 : ℕ)).Infinite :=
  Set.infinite_of_injective_forall_mem Nat.succ_injective fun n ↦ Nat.succ_pos n

private lemma telescoping_coeff_ne_zero {b n : ℕ} (hb : 2 ≤ b) (hn : n ∈ Set.Ici (1 : ℕ)) :
    2 * ((b : ℤ) ^ (2 * n - 1) - 1) ≠ 0 := by
  rw [Set.mem_Ici] at hn
  have h1 : 1 ≤ 2 * n - 1 := by omega
  have hpow : (2 : ℤ) ≤ (b : ℤ) ^ (2 * n - 1) :=
    (by exact_mod_cast hb : (2 : ℤ) ≤ b).trans (le_self_pow₀ (by omega) (by omega))
  omega

private lemma summable_telescoping_lacunaryPowerSeries {b : ℕ} (hb : 2 ≤ b) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun n : Set.Ici (1 : ℕ) ↦
      ((2 * ((b : ℤ) ^ (2 * n.1 - 1) - 1) : ℤ) : ℂ) * z ^ (1 * n.1 ^ 2) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖z‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz
  have hbound_pos : (0 : ℝ) < (1 / 2 : ℝ) / ((b : ℝ) ^ 2) := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hbound_pos)
  rw [← shiftOneEquiv.summable_iff, ← summable_nat_add_iff N₀]
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
      (1 / 2 : ℝ) < 1)).mul_left 2) fun m ↦ ?_
  set n := m + N₀ + 1
  have han : ‖((2 * ((b : ℤ) ^ (2 * n - 1) - 1) : ℤ) : ℂ)‖ ≤ 2 * (b : ℝ) ^ (2 * n) := by
    rw [Complex.norm_intCast]
    have hpos : (0 : ℤ) ≤ 2 * ((b : ℤ) ^ (2 * n - 1) - 1) := by
      have hp : (1 : ℤ) ≤ (b : ℤ) ^ (2 * n - 1) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      omega
    have hleZ : |2 * ((b : ℤ) ^ (2 * n - 1) - 1)| ≤ 2 * (b : ℤ) ^ (2 * n) := by
      rw [abs_of_nonneg hpos]
      have hle_pow : (b : ℤ) ^ (2 * n - 1) ≤ (b : ℤ) ^ (2 * n) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
      linarith
    exact_mod_cast hleZ
  have hpow_le : (b : ℝ) ^ (2 * n) * ‖z‖ ^ (1 * n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
    have hzn : ‖z‖ ^ n < (1 / 2 : ℝ) / (b : ℝ) ^ 2 := hN₀ n (by omega)
    have hstep : (b : ℝ) ^ 2 * ‖z‖ ^ n ≤ 1 / 2 := by
      calc (b : ℝ) ^ 2 * ‖z‖ ^ n
          ≤ (b : ℝ) ^ 2 * ((1 / 2 : ℝ) / (b : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hzn.le (by positivity)
        _ = 1 / 2 := by field_simp
    calc (b : ℝ) ^ (2 * n) * ‖z‖ ^ (1 * n ^ 2)
        = ((b : ℝ) ^ 2 * ‖z‖ ^ n) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, one_mul, sq]
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hstep n
  have hgeom_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ n)
  have he_val : (shiftOneEquiv (m + N₀)).1 = n := rfl
  calc ‖((2 * ((b : ℤ) ^ (2 * (shiftOneEquiv (m + N₀)).1 - 1) - 1) : ℤ) : ℂ) *
          z ^ (1 * (shiftOneEquiv (m + N₀)).1 ^ 2)‖
      = ‖((2 * ((b : ℤ) ^ (2 * n - 1) - 1) : ℤ) : ℂ)‖ * ‖z‖ ^ (1 * n ^ 2) := by
        rw [he_val, norm_mul, norm_pow]
    _ ≤ (2 * (b : ℝ) ^ (2 * n)) * ‖z‖ ^ (1 * n ^ 2) :=
        mul_le_mul_of_nonneg_right han (pow_nonneg (norm_nonneg z) _)
    _ = 2 * ((b : ℝ) ^ (2 * n) * ‖z‖ ^ (1 * n ^ 2)) := by ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ ≤ 2 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hgeom_le (by norm_num)

private lemma lacunaryBaseSeries_telescoping_eq_two {b : ℕ} (hb : 2 ≤ b) :
    lacunaryBaseSeries b (Set.Ici 1) (fun n ↦ 2 * ((b : ℤ) ^ (2 * n - 1) - 1)) 1 2 = 2 := by
  rw [lacunaryBaseSeries_def, ← shiftOneEquiv.tsum_eq]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have htele : ∀ n : ℕ,
      ((2 * ((b : ℤ) ^ (2 * (n + 1) - 1) - 1) : ℤ) : ℝ) / (b : ℝ) ^ (1 * (n + 1) ^ 2) =
        2 * (1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2)) := by
    intro n
    push_cast
    have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hsq : n ^ 2 + (2 * n + 1) = (n + 1) ^ 2 := by ring
    rw [hexp, one_mul, ← hsq, pow_add, pow_add]
    have hbn : (b : ℝ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ hb_pos.ne'
    have hb2n1 : (b : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hb_pos.ne'
    field_simp [hbn, hb2n1]
    ring
  have hdiff_nn : ∀ n : ℕ, 0 ≤ 1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2) := by
    intro n
    have hle : (b : ℝ) ^ (n ^ 2) ≤ (b : ℝ) ^ ((n + 1) ^ 2) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b))
        (Nat.pow_le_pow_left (Nat.le_succ n) 2)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hb_pos _) hle)
  have hlim_zero :
      Filter.Tendsto (fun K : ℕ ↦ 1 / (b : ℝ) ^ (K ^ 2)) Filter.atTop (nhds 0) := by
    have hinv_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
    have hinv_lt : (b : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
    refine squeeze_zero (fun K ↦ by positivity) (fun K ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt)
    rw [one_div, ← inv_pow]
    exact pow_le_pow_of_le_one hinv_nn hinv_lt.le (Nat.le_self_pow (by norm_num : 2 ≠ 0) K)
  have hpartial : Filter.Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, (1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2)))
      Filter.atTop (nhds 1) := by
    have hsum_eq : ∀ K : ℕ,
        ∑ n ∈ Finset.range K, (1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2)) =
          1 - 1 / (b : ℝ) ^ (K ^ 2) := by
      intro K
      rw [Finset.sum_range_sub' (fun m ↦ 1 / (b : ℝ) ^ (m ^ 2)) K]
      norm_num
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub hlim_zero
  have hhas : HasSum (fun n : ℕ ↦ 1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2)) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg hdiff_nn 1).mpr hpartial
  have hhas2 :
      HasSum (fun n : ℕ ↦
        ((2 * ((b : ℤ) ^ (2 * (shiftOneEquiv n).1 - 1) - 1) : ℤ) : ℝ) /
          (b : ℝ) ^ (1 * (shiftOneEquiv n).1 ^ 2)) 2 := by
    have h2 := hhas.mul_left 2
    rw [mul_one] at h2
    have hfun : (fun n : ℕ ↦ 2 * (1 / (b : ℝ) ^ (n ^ 2) - 1 / (b : ℝ) ^ ((n + 1) ^ 2))) =
        fun n : ℕ ↦
          ((2 * ((b : ℤ) ^ (2 * (shiftOneEquiv n).1 - 1) - 1) : ℤ) : ℝ) /
            (b : ℝ) ^ (1 * (shiftOneEquiv n).1 ^ 2) :=
      funext fun n ↦ (htele n).symm
    rwa [hfun] at h2
  exact hhas2.tsum_eq

private lemma singleton_12_subset : ({(1, 2)} : Set (ℕ × ℕ)) ⊆ Set.Ici 1 ×ˢ Set.Ici 2 := by
  rintro _ rfl
  exact ⟨show (1 : ℕ) ≤ 1 from le_rfl, show (2 : ℕ) ≤ 2 from le_rfl⟩

private lemma singleton_12_cond_i :
    ∀ p₁ ∈ ({(1, 2)} : Set (ℕ × ℕ)), ∀ p₂ ∈ ({(1, 2)} : Set (ℕ × ℕ)), p₁ ≠ p₂ →
      ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2 := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Set.mem_singleton_iff.mp hp₁, Set.mem_singleton_iff.mp hp₂] at hne
  exact (hne rfl).elim

private lemma singleton_12_cond_ii :
    {p ∈ ({(1, 2)} : Set (ℕ × ℕ)) | p.2 = 2}.Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  exact (Set.mem_singleton_iff.mp hp₁.1).trans (Set.mem_singleton_iff.mp hp₂.1).symm

private lemma not_linearIndependent_option_of_eq {ι : Type*} (p₀ : ι) (f : ι → ℝ) {q : ℚ}
    (hq : q ≠ 0) (hf : f p₀ = (q : ℝ)) :
    ¬ LinearIndependent ℚ (Option.elim · (1 : ℝ) f) := by
  classical
  intro hli
  rw [linearIndependent_iff'] at hli
  let s : Finset (Option ι) := {none, some p₀}
  let g : Option ι → ℚ
    | none => q
    | some _ => -1
  have hne : (none : Option ι) ≠ some p₀ := by simp
  have hg0 : ∑ x ∈ s, g x • Option.elim x (1 : ℝ) f = 0 := by
    rw [Finset.sum_pair hne]
    simp only [g, Option.elim_none, Option.elim_some, hf, Rat.smul_def, Rat.cast_neg, Rat.cast_one]
    ring
  exact hq (hli s g hg0 none (by simp [s]))

private lemma not_linearIndepOn_insert_of_eq {ι : Type*} (p₀ : ι) (f : ι → ℝ) {q : ℚ}
    (hq : q ≠ 0) (hq1 : (q : ℝ) ≠ 1) (hf : f p₀ = (q : ℝ)) :
    ¬ LinearIndepOn ℚ id (insert (1 : ℝ) (Set.range f)) := by
  intro hli
  rw [linearIndepOn_iff'] at hli
  let s : Finset ℝ := {1, (q : ℝ)}
  let g : ℝ → ℚ := fun x ↦ if x = 1 then q else -1
  have hs_sub : (s : Set ℝ) ⊆ insert (1 : ℝ) (Set.range f) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · exact Set.mem_insert 1 _
    · rw [Finset.mem_singleton.mp hxq]
      exact Set.mem_insert_of_mem 1 ⟨p₀, hf⟩
  have hg0 : ∑ x ∈ s, g x • id x = 0 := by
    rw [Finset.sum_pair hq1.symm]
    simp only [g, id_eq, ↓reduceIte, hq1, Rat.smul_def, Rat.cast_neg, Rat.cast_one]
    ring
  have hg1 := hli s g hs_sub hg0 1 (by simp [s])
  simp only [g, ↓reduceIte] at hg1
  exact hq hg1

/-- **Counterexample demonstrating the need for uniform coefficient boundedness**: for every integer
`b ≥ 2`, choosing `S_{i,j} = Set.Ici 1` and `a_{1,2}(n) = 2 (b^{2n-1} - 1)` (with `a_{i,j} ≡ 1`
otherwise) satisfies every prime-progression, infinitude, nonzero-integer, and open-unit-disk
convergence hypothesis, yet evaluates to `2` at `z = 1/b`, rendering `{1, f_{i,j}(1/b)}` linearly
dependent over `ℚ` both as an indexed family and as a subset of `ℝ`. -/
theorem erratum_thm1_unbounded_counterexample (b : ℕ) (hb : 2 ≤ b) :
    let S : ℕ → ℕ → Set ℕ := fun _ _ ↦ Set.Ici 1
    let a : ℕ → ℕ → ℕ → ℤ := fun i j n ↦
      if (i, j) = (1, 2) then 2 * ((b : ℤ) ^ (2 * n - 1) - 1) else 1
    (∀ i j, 1 ≤ i → 2 ≤ j → S i j ⊆ Set.Ici 1 ∧ (S i j).Infinite ∧
      (∀ q : ℕ, q.Prime → q ≡ 1 [MOD 1] → q ∈ S i j) ∧
      (∀ n ∈ S i j, a i j n ≠ 0)) ∧
    (∀ i j, 1 ≤ i → 2 ≤ j → ∀ z : ℂ, ‖z‖ < 1 →
      Summable fun n : S i j ↦ (a i j n.1 : ℂ) * z ^ (i * n.1 ^ j)) ∧
    lacunaryBaseSeries b (S 1 2) (a 1 2) 1 2 = 2 ∧
    ¬ LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
        lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2) ∧
    ¬ LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ)) ↦
          lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2)) := by
  intro S a
  have hhyps : ∀ i j, 1 ≤ i → 2 ≤ j → S i j ⊆ Set.Ici 1 ∧ (S i j).Infinite ∧
      (∀ q : ℕ, q.Prime → q ≡ 1 [MOD 1] → q ∈ S i j) ∧
      (∀ n ∈ S i j, a i j n ≠ 0) := by
    intro i j _ _
    refine ⟨Set.Subset.rfl, ici_one_infinite, fun q hq _ ↦ hq.one_le, fun n hn ↦ ?_⟩
    dsimp [a]
    split_ifs
    · exact telescoping_coeff_ne_zero hb hn
    · exact one_ne_zero
  have hconv : ∀ i j, 1 ≤ i → 2 ≤ j → ∀ z : ℂ, ‖z‖ < 1 →
      Summable fun n : S i j ↦ (a i j n.1 : ℂ) * z ^ (i * n.1 ^ j) := by
    intro i j hi hj z hz
    by_cases hij : (i, j) = (1, 2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      simpa [S, a] using summable_telescoping_lacunaryPowerSeries hb hz
    · refine summable_lacunaryPowerSeries (C := 1) hi (by omega) (fun n _ ↦ ?_) hz
      dsimp [a]
      split_ifs
      norm_num
  have hval : lacunaryBaseSeries b (S 1 2) (a 1 2) 1 2 = 2 := by
    simpa [S, a] using lacunaryBaseSeries_telescoping_eq_two hb
  let ι := ↥(Set.Ici 1 ×ˢ Set.Ici 2 : Set (ℕ × ℕ))
  let p₁₂ : ι := ⟨(1, 2), ⟨show (1 : ℕ) ≤ 1 from le_rfl, show (2 : ℕ) ≤ 2 from le_rfl⟩⟩
  refine ⟨hhyps, hconv, hval, ?_, ?_⟩
  · exact not_linearIndependent_option_of_eq p₁₂
      (fun p : ι ↦ lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2)
      (by norm_num : (2 : ℚ) ≠ 0) (by simpa [p₁₂] using hval)
  · exact not_linearIndepOn_insert_of_eq p₁₂
      (fun p : ι ↦ lacunaryBaseSeries b (S p.1.1 p.1.2) (a p.1.1 p.1.2) p.1.1 p.1.2)
      (by norm_num : (2 : ℚ) ≠ 0) (by norm_num) (by simpa [p₁₂] using hval)

/-- **Counterexample demonstrating the need for subset infinitude**: for every integer `b ≥ 2`,
the singleton `A = {(1, 2)}` satisfies both conditions `(i)` and `(ii)`, and `T _ = {1}` is a
nonempty subset of `Set.Ici 1` with constant coefficient `a ≡ 1`, yet
`lacunaryBaseSeries b {1} (fun _ ↦ 1) 1 2 = (b : ℝ)⁻¹ ∈ ℚ`, rendering `{1, f_{1,2}(1/b)}`
linearly dependent over `ℚ` both as an indexed family and as a subset of `ℝ`. -/
theorem erratum_thm3_finite_subset_counterexample (b : ℕ) (hb : 2 ≤ b) :
    let A : Set (ℕ × ℕ) := {(1, 2)}
    let T : ℕ × ℕ → Set ℕ := fun _ ↦ {1}
    let a : ℕ × ℕ → ℕ → ℤ := fun _ _ ↦ 1
    A ⊆ Set.Ici 1 ×ˢ Set.Ici 2 ∧
    (∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2) ∧
    {p ∈ A | p.2 = 2}.Subsingleton ∧
    (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Nonempty ∧ ∀ n ∈ T p, a p n ≠ 0 ∧ |a p n| ≤ 1) ∧
    lacunaryBaseSeries b (T (1, 2)) (a (1, 2)) 1 2 = (b : ℝ)⁻¹ ∧
    ¬ LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) ∧
    ¬ LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)) := by
  intro A T a
  have hTa : ∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Nonempty ∧ ∀ n ∈ T p, a p n ≠ 0 ∧ |a p n| ≤ 1 := by
    intro p _
    refine ⟨by rintro _ rfl; exact show (1 : ℕ) ≤ 1 from le_rfl,
      ⟨1, rfl⟩, fun _ _ ↦ ⟨one_ne_zero, by norm_num [a]⟩⟩
  have hval : lacunaryBaseSeries b (T (1, 2)) (a (1, 2)) 1 2 = (b : ℝ)⁻¹ := by
    rw [lacunaryBaseSeries_def]
    simp [T, a]
  let p₁₂ : A := ⟨(1, 2), rfl⟩
  have hq_ne : ((b : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hinv_ne1 : (((b : ℚ)⁻¹ : ℚ) : ℝ) ≠ 1 := by
    rw [Rat.cast_inv, Rat.cast_natCast]
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    exact (inv_lt_one_of_one_lt₀ hb_gt1).ne
  have hvalQ : lacunaryBaseSeries b (T p₁₂.1) (a p₁₂.1) p₁₂.1.1 p₁₂.1.2 =
      (((b : ℚ)⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv, Rat.cast_natCast]
    exact hval
  refine ⟨singleton_12_subset, singleton_12_cond_i, singleton_12_cond_ii, hTa, hval, ?_, ?_⟩
  · exact not_linearIndependent_option_of_eq p₁₂
      (fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) hq_ne hvalQ
  · exact not_linearIndepOn_insert_of_eq p₁₂
      (fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) hq_ne hinv_ne1 hvalQ

/-- **Counterexample demonstrating the need for uniform coefficient boundedness on sparse subsets**:
for every integer `b ≥ 2`, the singleton `A = {(1, 2)}` satisfies both conditions `(i)` and `(ii)`,
and `T _ = Set.Ici 1` with `a _ n = 2 (b^{2n-1} - 1)` has nonzero integer coefficients and
converges on `|z| < 1`, yet evaluates to `2` at `z = 1/b`, rendering `{1, f_{1,2}(1/b)}` linearly
dependent over `ℚ` both as an indexed family and as a subset of `ℝ`. -/
theorem erratum_thm3_unbounded_counterexample (b : ℕ) (hb : 2 ≤ b) :
    let A : Set (ℕ × ℕ) := {(1, 2)}
    let T : ℕ × ℕ → Set ℕ := fun _ ↦ Set.Ici 1
    let a : ℕ × ℕ → ℕ → ℤ := fun _ n ↦ 2 * ((b : ℤ) ^ (2 * n - 1) - 1)
    A ⊆ Set.Ici 1 ×ˢ Set.Ici 2 ∧
    (∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2) ∧
    {p ∈ A | p.2 = 2}.Subsingleton ∧
    (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite ∧ ∀ n ∈ T p, a p n ≠ 0) ∧
    (∀ p ∈ A, ∀ z : ℂ, ‖z‖ < 1 →
      Summable fun n : T p ↦ (a p n.1 : ℂ) * z ^ (p.1 * n.1 ^ p.2)) ∧
    lacunaryBaseSeries b (T (1, 2)) (a (1, 2)) 1 2 = 2 ∧
    ¬ LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) ∧
    ¬ LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)) := by
  intro A T a
  have hTa : ∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite ∧ ∀ n ∈ T p, a p n ≠ 0 := by
    intro p _
    exact ⟨Set.Subset.rfl, ici_one_infinite, fun n hn ↦ telescoping_coeff_ne_zero hb hn⟩
  have hconv : ∀ p ∈ A, ∀ z : ℂ, ‖z‖ < 1 →
      Summable fun n : T p ↦ (a p n.1 : ℂ) * z ^ (p.1 * n.1 ^ p.2) := by
    intro p hp z hz
    rw [Set.mem_singleton_iff.mp hp]
    simpa [T, a] using summable_telescoping_lacunaryPowerSeries hb hz
  have hval : lacunaryBaseSeries b (T (1, 2)) (a (1, 2)) 1 2 = 2 := by
    simpa [T, a] using lacunaryBaseSeries_telescoping_eq_two hb
  let p₁₂ : A := ⟨(1, 2), rfl⟩
  refine ⟨singleton_12_subset, singleton_12_cond_i, singleton_12_cond_ii, hTa, hconv, hval, ?_, ?_⟩
  · exact not_linearIndependent_option_of_eq p₁₂
      (fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)
      (by norm_num : (2 : ℚ) ≠ 0) (by simpa [p₁₂] using hval)
  · exact not_linearIndepOn_insert_of_eq p₁₂
      (fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)
      (by norm_num : (2 : ℚ) ≠ 0) (by norm_num) (by simpa [p₁₂] using hval)

end Papers.arxiv_2205_15601

end
