module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13576.Defs

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2209_13576.ClassicalAndEmbeddings
import Papers.arxiv_2209_13576.MultiDimLevitan

/-!
# Nawrocki Function, Products, and Zero-Recurrence Examples (Example 2.10(iii)–(v))

Formalization of parts (iii)–(v) of Example 2.10 from Section 2 of
B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`): Nawrocki's unbounded continuous
Levitan `N`-almost periodic function, finite products of bounded uniformly Poisson stable
functions with a common shift sequence, and a continuous non-vanishing function that is Bebutov
`(x, 1, 0)`-uniformly recurrent.

## Main declarations

- `nawrockiBand`, `disjoint_nawrockiBand`, `nawrockiFun`, `continuous_nawrockiFun`,
  `unbounded_nawrockiFun`, `isLevitanNAlmostPeriodic_nawrockiFun`,
  `isUniformlyPoissonStable_nawrockiFun`: Example 2.10(iii).
- `prod_isUniformlyPoissonStable_of_common_seq`: Example 2.10(iv).
- `nonVanishingZeroRecurrentFun`, `continuous_nonVanishingZeroRecurrentFun`,
  `not_tendsto_zero_nonVanishingZeroRecurrentFun`,
  `bebutovUniformlyRecurrent_zeroRel_nonVanishing`: Example 2.10(v).

## Source correspondence

- `main.tex` lines 421–431.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter Metric Set Topology
open scoped ENNReal NNReal

section Helpers

private def euclidOne (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private lemma euclidOne_apply (s : ℝ) (j : Fin 1) : euclidOne s j = s := rfl
private lemma norm_euclidOne (s : ℝ) : ‖euclidOne s‖ = |s| := by
  rw [EuclideanSpace.norm_eq]; simp [euclidOne, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma compact_proj_coord_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) : ∃ R : ℝ, 0 < R ∧ ∀ t ∈ K, ∀ j, |t j| ≤ R := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 1, by positivity, fun t ht j ↦ ?_⟩
  have hnorm : ‖t‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hR₀ ht)).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t j).trans hnorm

private lemma nat_add_one_le_pow (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (n : ℝ) + 1 ≤ (b : ℝ) ^ (n + 1) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  induction n with
  | zero => norm_num; linarith
  | succ m ih =>
    have hpos : (1 : ℝ) ≤ (b : ℝ) ^ (m + 1) := one_le_pow₀ (by linarith)
    push_cast; rw [pow_succ _ (m + 1)]; nlinarith

private lemma two_mul_nat_add_one_le_four_pow (k : ℕ) :
    2 * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hpos : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ _ (m + 1)]; nlinarith

private lemma pseudonorm_congr {α : Type*} (P : NonnegPseudometricSpace α) {g₁ g₂ : α → ℝ≥0}
    (h : g₁ = g₂) (hg₁ : g₁ ∈ P.carrier) (hg₂ : g₂ ∈ P.carrier) :
    pseudonorm P g₁ hg₁ = pseudonorm P g₂ hg₂ := by subst h; rfl

end Helpers

/-! ### 1. Example 2.10(iii): Nawrocki's Function (`main.tex:422`) -/

section NawrockiExample

/-- Band `[3^(n+1) + 2·3^(n+2) k, 3^(n+1) + 1 + 2·3^(n+2) k]` for Nawrocki's function
(`Example 2.10(iii)`, `main.tex:422`). -/
def nawrockiBand (n : ℕ) (k : ℤ) : Set ℝ :=
  Set.Icc ((3 : ℝ) ^ (n + 1) + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ))
    ((3 : ℝ) ^ (n + 1) + 1 + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ))

theorem nawrockiBand_def (n : ℕ) (k : ℤ) :
    nawrockiBand n k = Set.Icc ((3 : ℝ) ^ (n + 1) + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ))
      ((3 : ℝ) ^ (n + 1) + 1 + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ)) := by rfl

@[simp] theorem mem_nawrockiBand_iff {n : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ nawrockiBand n k ↔
      (3 : ℝ) ^ (n + 1) + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ) ≤ x ∧
        x ≤ (3 : ℝ) ^ (n + 1) + 1 + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ) := by rfl

private lemma abs_ge_of_mem_nawrockiBand {n : ℕ} {k : ℤ} {x : ℝ} (hx : x ∈ nawrockiBand n k) :
    (3 : ℝ) ^ (n + 1) ≤ |x| := by
  rcases mem_nawrockiBand_iff.mp hx with ⟨hlo, hhi⟩
  have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos n)
  rcases le_or_gt 0 k with hk | hk
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact (show (3 : ℝ) ^ (n + 1) ≤ x by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n + 2)]).trans (le_abs_self x)
  · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hpow2 : (3 : ℝ) ^ (n + 2) = 3 * (3 : ℝ) ^ (n + 1) := by rw [pow_succ _ (n + 1)]; ring
    have : x ≤ -(3 : ℝ) ^ (n + 1) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n + 1)]
    exact (le_neg.mpr this).trans (neg_le_abs x)

theorem disjoint_nawrockiBand {n₁ n₂ : ℕ} {k₁ k₂ : ℤ} (h : (n₁, k₁) ≠ (n₂, k₂)) :
    Disjoint (nawrockiBand n₁ k₁) (nawrockiBand n₂ k₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  wlog hn : n₁ ≤ n₂ generalizing n₁ n₂ k₁ k₂
  · exact this (fun heq ↦ h heq.symm) hx₂ hx₁ (le_of_not_ge hn)
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · have hk : k₁ ≠ k₂ := fun heq ↦ h (by rw [heq])
    rcases mem_nawrockiBand_iff.mp hx₁ with ⟨h1l, h1u⟩
    rcases mem_nawrockiBand_iff.mp hx₂ with ⟨h2l, h2u⟩
    have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (n₁ + 2) :=
      (show (9 : ℝ) = 3 ^ (0 + 2) by norm_num) ▸
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Int.add_one_le_of_lt hlt
      nlinarith
    · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  · let d : ℕ := n₂ - (n₁ + 1)
    let q : ℤ := (3 : ℤ) ^ d + 2 * (3 : ℤ) ^ (d + 1) * k₂ - 2 * k₁
    have hnd : n₂ + 1 = (n₁ + 2) + d := by omega
    have hnd2 : n₂ + 2 = (n₁ + 2) + (d + 1) := by omega
    rcases mem_nawrockiBand_iff.mp hx₁ with ⟨h1l, h1u⟩
    rcases mem_nawrockiBand_iff.mp hx₂ with ⟨h2l, h2u⟩
    have hrew1 : (3 : ℝ) ^ (n₂ + 1) + 2 * (3 : ℝ) ^ (n₂ + 2) * (k₂ : ℝ) -
        2 * (3 : ℝ) ^ (n₁ + 2) * (k₁ : ℝ) = (3 : ℝ) ^ (n₁ + 2) * (q : ℝ) := by
      rw [hnd, hnd2, pow_add, pow_add]; push_cast [q]; ring
    have hpow1 : (3 : ℝ) ≤ (3 : ℝ) ^ (n₁ + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos n₁)
    have hpow2 : (3 : ℝ) ^ (n₁ + 2) = 3 * (3 : ℝ) ^ (n₁ + 1) := by rw [pow_succ _ (n₁ + 1)]; ring
    rcases le_or_gt q 0 with hq | hq
    · have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n₁ + 2)]
    · have hqr : (1 : ℝ) ≤ q := by exact_mod_cast Int.add_one_le_of_lt hq
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n₁ + 2)]

/-- Nawrocki's function (`Example 2.10(iii)`, `main.tex:422`). -/
noncomputable def nawrockiFun (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, ∃ k : ℤ, x ∈ nawrockiBand n k then
    ((h.choose : ℝ) + 1) * (3 : ℝ) ^ (h.choose + 2) * Real.sin (2 * Real.pi * x)
  else 0

private noncomputable def nawrockiTerm (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ k : ℤ, x ∈ nawrockiBand n k then
    ((n : ℝ) + 1) * (3 : ℝ) ^ (n + 2) * Real.sin (2 * Real.pi * x)
  else 0

theorem nawrockiFun_eq_of_mem {n : ℕ} {k : ℤ} {x : ℝ} (hx : x ∈ nawrockiBand n k) :
    nawrockiFun x = ((n : ℝ) + 1) * (3 : ℝ) ^ (n + 2) * Real.sin (2 * Real.pi * x) := by
  classical
  dsimp only [nawrockiFun]; split_ifs with h
  · rcases h.choose_spec with ⟨k', hk'⟩
    have hn : h.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_nawrockiBand fun heq ↦ hne (Prod.ext_iff.mp heq).1) hk' hx
    rw [hn]
  · exact False.elim (h ⟨n, k, hx⟩)

theorem nawrockiFun_eq_zero_of_not_mem {x : ℝ} (hx : ¬ ∃ n : ℕ, ∃ k : ℤ, x ∈ nawrockiBand n k) :
    nawrockiFun x = 0 := by
  classical
  dsimp only [nawrockiFun]; split_ifs; rfl

private lemma nawrockiFun_eq_sum_range {N : ℕ} {x : ℝ} (hx : |x| < (3 : ℝ) ^ (N + 1)) :
    nawrockiFun x = ∑ n ∈ Finset.range N, nawrockiTerm n x := by
  classical
  by_cases h : ∃ n : ℕ, ∃ k : ℤ, x ∈ nawrockiBand n k
  · rcases h with ⟨n₀, k₀, hn₀⟩
    have hlt : n₀ < N := by
      by_contra hge
      have hle : (3 : ℝ) ^ (N + 1) ≤ (3 : ℝ) ^ (n₀ + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      linarith [abs_ge_of_mem_nawrockiBand hn₀]
    rw [nawrockiFun_eq_of_mem hn₀]
    have hsum : ∑ n ∈ Finset.range N, nawrockiTerm n x = nawrockiTerm n₀ x :=
      Finset.sum_eq_single_of_mem n₀ (Finset.mem_range.mpr hlt) fun n _ hne ↦ by
        dsimp only [nawrockiTerm]; split_ifs with h'
        · rcases h' with ⟨k, hk⟩
          exact False.elim (Set.disjoint_left.mp
            (disjoint_nawrockiBand fun heq ↦ hne (Prod.ext_iff.mp heq).1) hk hn₀)
        · rfl
    rw [hsum]; dsimp only [nawrockiTerm]; split_ifs with h'
    · rfl
    · exact False.elim (h' ⟨k₀, hn₀⟩)
  · rw [nawrockiFun_eq_zero_of_not_mem h]; symm
    exact Finset.sum_eq_zero fun n _ ↦ by
      dsimp only [nawrockiTerm]; split_ifs with h'
      · rcases h' with ⟨k, hk⟩; exact False.elim (h ⟨n, k, hk⟩)
      · rfl

private noncomputable def nawrockiBandFun (n : ℕ) (k : ℤ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ nawrockiBand n k then
    ((n : ℝ) + 1) * (3 : ℝ) ^ (n + 2) * Real.sin (2 * Real.pi * x)
  else 0

private lemma continuous_nawrockiBandFun (n : ℕ) (k : ℤ) : Continuous (nawrockiBandFun n k) := by
  classical
  change Continuous (fun x ↦ if x ∈ nawrockiBand n k then
    ((n : ℝ) + 1) * (3 : ℝ) ^ (n + 2) * Real.sin (2 * Real.pi * x) else 0)
  refine Continuous.if (fun a ha ↦ ?_) (by fun_prop) continuous_const
  let L : ℝ := (3 : ℝ) ^ (n + 1) + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ)
  have hset : {x : ℝ | x ∈ nawrockiBand n k} = Set.Icc L (L + 1) := by
    ext x; rw [mem_ofPred_eq, mem_nawrockiBand_iff, mem_Icc]; dsimp [L]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, frontier_eq_closure_inter_closure, (isClosed_Icc (a := L) (b := L + 1)).closure_eq,
    closure_compl, interior_Icc] at ha
  have ha_end : a = L ∨ a = L + 1 := by
    rcases ha with ⟨⟨h1, h2⟩, h3⟩; rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at h3
    rcases h3 with h3 | h3 <;> [left; right] <;> linarith
  let z : ℤ := (3 : ℤ) ^ (n + 1) + 2 * (3 : ℤ) ^ (n + 2) * k
  have hL_eq : L = (z : ℝ) := by simp [L, z]
  rcases ha_end with rfl | rfl
  · rw [hL_eq, show 2 * Real.pi * (z : ℝ) = 0 + (z : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]
  · rw [hL_eq, show 2 * Real.pi * ((z : ℝ) + 1) = 0 + ((z + 1 : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]

private lemma continuous_nawrockiTerm (n : ℕ) : Continuous (nawrockiTerm n) := by
  classical
  rw [continuous_iff_continuousAt]; intro x₀
  let B : ℤ := ⌈|x₀| + (3 : ℝ) ^ (n + 1) + 2⌉
  have heq : EqOn (nawrockiTerm n)
      (fun x ↦ ∑ k ∈ Finset.Icc (-B) B, nawrockiBandFun n k x) (ball x₀ 1) := by
    intro x hx
    have hxx0 : |x| ≤ |x₀| + 1 := by
      have : |x - x₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    by_cases h : ∃ k : ℤ, x ∈ nawrockiBand n k
    · rcases h with ⟨k₀, hk₀⟩
      have hk₀_mem : k₀ ∈ Finset.Icc (-B) B := by
        rcases mem_nawrockiBand_iff.mp hk₀ with ⟨hl, hu⟩
        have h3 : (18 : ℝ) ≤ 2 * (3 : ℝ) ^ (n + 2) := by
          have : (9 : ℝ) ≤ (3 : ℝ) ^ (n + 2) :=
            (show (9 : ℝ) = 3 ^ (0 + 2) by norm_num) ▸
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
          linarith
        have hB : |x₀| + (3 : ℝ) ^ (n + 1) + 2 ≤ (B : ℝ) := Int.le_ceil _
        have hk_abs : |(k₀ : ℝ)| ≤ (B : ℝ) := by
          have hx_le := (abs_le.mp hxx0).2
          have hx_ge := (abs_le.mp hxx0).1
          have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
          rcases le_or_gt 0 k₀ with hk0 | hk0
          · have hk0r : (0 : ℝ) ≤ k₀ := by exact_mod_cast hk0
            have hscaled : (k₀ : ℝ) ≤ 2 * (3 : ℝ) ^ (n + 2) * (k₀ : ℝ) := by nlinarith
            rw [abs_of_nonneg hk0r]; linarith
          · have hk0r : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk0.le
            have hscaled : -(k₀ : ℝ) ≤ 2 * (3 : ℝ) ^ (n + 2) * (-(k₀ : ℝ)) := by nlinarith
            rw [abs_of_nonpos hk0r]; linarith
        rw [Finset.mem_Icc, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ), Int.cast_neg]
        exact abs_le.mp hk_abs
      have hsum : ∑ k ∈ Finset.Icc (-B) B, nawrockiBandFun n k x = nawrockiBandFun n k₀ x :=
        Finset.sum_eq_single_of_mem k₀ hk₀_mem fun k _ hne ↦ by
          dsimp only [nawrockiBandFun]; split_ifs with hk
          · exact False.elim (Set.disjoint_left.mp
              (disjoint_nawrockiBand fun heq' ↦ hne (Prod.ext_iff.mp heq').2) hk hk₀)
          · rfl
      dsimp only; rw [hsum]; dsimp only [nawrockiTerm, nawrockiBandFun]
      split_ifs with h1
      · rfl
      · exact False.elim (h1 ⟨k₀, hk₀⟩)
    · dsimp only [nawrockiTerm]; split_ifs
      symm; exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [nawrockiBandFun]; split_ifs with hk
        · exact False.elim (h ⟨k, hk⟩)
        · rfl
  have hcont_sum : Continuous (fun x ↦ ∑ k ∈ Finset.Icc (-B) B, nawrockiBandFun n k x) :=
    continuous_finsetSum _ fun k _ ↦ continuous_nawrockiBandFun n k
  exact hcont_sum.continuousAt.congr (eventually_nhds_iff.mpr
    ⟨ball x₀ 1, fun _ hx ↦ (heq hx).symm, isOpen_ball, mem_ball_self zero_lt_one⟩)

theorem continuous_nawrockiFun : Continuous nawrockiFun := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨N, hN⟩ :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_gt_atTop
      (|x₀| + 1) |>.exists
  have heq : EqOn nawrockiFun (fun x ↦ ∑ n ∈ Finset.range N, nawrockiTerm n x) (ball x₀ 1) := by
    intro x hx
    have hx_lt : |x| < (3 : ℝ) ^ (N + 1) := by
      have : |x - x₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hx
      have h1 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      linarith [abs_sub_abs_le_abs_sub x x₀]
    exact nawrockiFun_eq_sum_range hx_lt
  have hcont : Continuous (fun x ↦ ∑ n ∈ Finset.range N, nawrockiTerm n x) :=
    continuous_finsetSum _ fun n _ ↦ continuous_nawrockiTerm n
  exact hcont.continuousAt.congr (eventually_nhds_iff.mpr
    ⟨ball x₀ 1, fun _ hx ↦ (heq hx).symm, isOpen_ball, mem_ball_self zero_lt_one⟩)

theorem unbounded_nawrockiFun : ∀ M : ℝ, ∃ x : ℝ, M < nawrockiFun x := by
  intro M; obtain ⟨n, hn⟩ := exists_nat_gt M
  let x : ℝ := (3 : ℝ) ^ (n + 1) + 1 / 4
  have hx : x ∈ nawrockiBand n 0 := by simp [mem_nawrockiBand_iff, x]; norm_num
  have hsin : Real.sin (2 * Real.pi * x) = 1 := by
    rw [show 2 * Real.pi * x = Real.pi / 2 + ((3 ^ (n + 1) : ℕ) : ℝ) * (2 * Real.pi) by
      simp only [x, Nat.cast_pow, Nat.cast_ofNat]; ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_two]
  refine ⟨x, ?_⟩
  rw [nawrockiFun_eq_of_mem hx, hsin, mul_one]
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
  nlinarith [show (M : ℝ) < (n : ℝ) from hn]

theorem isLevitanNAlmostPeriodic_nawrockiFun :
    IsLevitanNAlmostPeriodic (fun t : EuclideanSpace ℝ (Fin 1) ↦ nawrockiFun (t 0)) := by
  classical
  refine isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
    ⟨continuous_nawrockiFun.comp (PiLp.continuous_apply 2 _ 0),
      fun _ l ↦ Real.pi / (3 : ℝ) ^ (l + 2), fun N hN ε hε ↦ ?_⟩)
  obtain ⟨N₀, hN₀⟩ :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_gt_atTop
      (N + 2) |>.exists
  have hN₀_pow : N + 2 < (3 : ℝ) ^ (N₀ + 1) :=
    hN₀.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega))
  let G : ℝ → ℝ := fun u ↦ ∑ n ∈ Finset.range N₀, nawrockiTerm n u
  have hG_cont : Continuous G := continuous_finsetSum _ fun n _ ↦ continuous_nawrockiTerm n
  rcases Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG_cont.continuousOn) ε hε with
    ⟨η, hη, hG_uc⟩
  let r_max : ℝ := min (1 / 2) η
  let δ : ℝ := r_max * Real.pi / (3 : ℝ) ^ (N₀ + 2)
  refine ⟨N₀ + 1, Nat.succ_pos N₀, δ, by positivity, fun τ hτ ↦
    mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  rcases hτ 0 N₀ (Nat.lt_succ_self N₀) with ⟨m, hm⟩
  let r : ℝ := τ 0 - 2 * (3 : ℝ) ^ (N₀ + 2) * (m : ℝ)
  have hr_le : |r| ≤ r_max := by
    have hrw : r = (3 : ℝ) ^ (N₀ + 2) / Real.pi *
        (Real.pi / (3 : ℝ) ^ (N₀ + 2) * τ 0 - 2 * Real.pi * (m : ℝ)) := by
      dsimp [r]; field_simp [Real.pi_ne_zero]
    rw [hrw, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (N₀ + 2) / Real.pi)]
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by
      dsimp [δ]; field_simp [Real.pi_ne_zero])
  have hr_half : |r| ≤ 1 / 2 := hr_le.trans (min_le_left _ _)
  have hr_eta : |r| ≤ η := hr_le.trans (min_le_right _ _)
  let x : ℝ := t 0
  have hx_le : |x| ≤ N := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t 0).trans ht
  have hx_mem : x ∈ Icc (-N - 1) (N + 1) := by
    rcases abs_le.mp hx_le with ⟨h1, h2⟩; constructor <;> linarith
  have hxr_mem : x + r ∈ Icc (-N - 1) (N + 1) := by
    rcases abs_le.mp hx_le with ⟨h1, h2⟩; rcases abs_le.mp hr_half with ⟨h3, h4⟩
    constructor <;> linarith
  have hG_diff : |G (x + r) - G x| ≤ ε := by
    simpa [Real.dist_eq, add_sub_cancel_left] using hG_uc (x + r) hxr_mem x hx_mem
      (by simpa [Real.dist_eq, add_sub_cancel_left] using hr_eta)
  have hx_lt : |x| < (3 : ℝ) ^ (N₀ + 1) := by linarith
  have hfx : nawrockiFun x = G x := nawrockiFun_eq_sum_range hx_lt
  have hper_term : ∀ n ∈ Finset.range N₀, nawrockiTerm n (x + τ 0) = nawrockiTerm n (x + r) := by
    intro n hn
    have hn_lt : n < N₀ := Finset.mem_range.mp hn
    let q : ℤ := (3 : ℤ) ^ (N₀ - n) * m
    have hshift : x + τ 0 = (x + r) + 2 * (3 : ℝ) ^ (n + 2) * (q : ℝ) := by
      have hpow : (3 : ℝ) ^ (N₀ + 2) = (3 : ℝ) ^ (n + 2) * (3 : ℝ) ^ (N₀ - n) := by
        rw [← pow_add]; congr 1; omega
      dsimp [r, q]; rw [hpow]; push_cast; ring
    have hband : (∃ k, x + τ 0 ∈ nawrockiBand n k) ↔ (∃ k, x + r ∈ nawrockiBand n k) := by
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k - q, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + q, ?_⟩⟩
      · rw [hshift] at hk; rcases mem_nawrockiBand_iff.mp hk with ⟨h1, h2⟩
        rw [mem_nawrockiBand_iff]; push_cast; rw [mul_sub]; constructor <;> linarith
      · rw [hshift]; rcases mem_nawrockiBand_iff.mp hk with ⟨h1, h2⟩
        rw [mem_nawrockiBand_iff]; push_cast; rw [mul_add]; constructor <;> linarith
    have hsin : Real.sin (2 * Real.pi * (x + τ 0)) = Real.sin (2 * Real.pi * (x + r)) := by
      rw [hshift, show 2 * Real.pi * ((x + r) + 2 * (3 : ℝ) ^ (n + 2) * (q : ℝ)) =
        2 * Real.pi * (x + r) + ((2 * (3 : ℤ) ^ (n + 2) * q : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi]
    dsimp only [nawrockiTerm]; rw [hsin]; simp only [hband]
  have hG_shift : G (x + τ 0) = G (x + r) := Finset.sum_congr rfl hper_term
  have hf_shift : nawrockiFun (x + τ 0) = G (x + τ 0) := by
    by_cases h : ∃ n : ℕ, ∃ k : ℤ, x + τ 0 ∈ nawrockiBand n k
    · rcases h with ⟨n, k, hnk⟩
      have hn_lt : n < N₀ := by
        by_contra hge
        have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hge
        let d : ℕ := n - N₀
        have hd : (3 ^ d : ℕ) % 2 = 1 := by
          induction d with | zero => norm_num | succ k' ih => rw [pow_succ]; omega
        let a : ℤ := ((3 ^ d : ℕ) : ℤ) / 2
        have ha : ((3 ^ d : ℕ) : ℤ) = 2 * a + 1 := by omega
        let w : ℤ := a + (3 ^ (d + 1) : ℕ) * k - 3 * m
        have hnd1 : n + 1 = (N₀ + 1) + d := by omega
        have hnd2 : n + 2 = (N₀ + 1) + (d + 1) := by omega
        have hrew : (3 : ℝ) ^ (n + 1) + 2 * (3 : ℝ) ^ (n + 2) * (k : ℝ) -
            2 * (3 : ℝ) ^ (N₀ + 2) * (m : ℝ) = (3 : ℝ) ^ (N₀ + 1) * (2 * (w : ℝ) + 1) := by
          rw [hnd1, hnd2, pow_add, pow_add, show (3 : ℝ) ^ (N₀ + 2) = (3 : ℝ) ^ (N₀ + 1) * 3 by
            rw [pow_succ]]
          have ha_r : (3 : ℝ) ^ d = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
          dsimp [w]; push_cast; rw [ha_r]; ring
        rcases mem_nawrockiBand_iff.mp hnk with ⟨hlo, hhi⟩
        have hxr_eq : x + τ 0 = (x + r) + 2 * (3 : ℝ) ^ (N₀ + 2) * (m : ℝ) := by dsimp [r]; ring
        rw [hxr_eq] at hlo hhi
        have h1 : (3 : ℝ) ^ (N₀ + 1) * (2 * (w : ℝ) + 1) ≤ x + r := by linarith
        have h2 : x + r ≤ (3 : ℝ) ^ (N₀ + 1) * (2 * (w : ℝ) + 1) + 1 := by linarith
        rcases le_or_gt 0 w with hw | hw
        · have hwr : (1 : ℝ) ≤ 2 * (w : ℝ) + 1 := by
            have : (0 : ℝ) ≤ w := by exact_mod_cast hw
            linarith
          have hpow_le : (3 : ℝ) ^ (N₀ + 1) ≤ x + r := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (N₀ + 1)]
          linarith [(abs_le.mp hx_le).2, (abs_le.mp hr_half).2]
        · have hwr : 2 * (w : ℝ) + 1 ≤ -1 := by
            have : (w : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hw
            linarith
          have hpow_le : x + r ≤ -(3 : ℝ) ^ (N₀ + 1) + 1 := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (N₀ + 1)]
          linarith [(abs_le.mp hx_le).1, (abs_le.mp hr_half).1]
      rw [nawrockiFun_eq_of_mem hnk]; symm
      have hsum : ∑ i ∈ Finset.range N₀, nawrockiTerm i (x + τ 0) = nawrockiTerm n (x + τ 0) :=
        Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn_lt) fun i _ hne ↦ by
          dsimp only [nawrockiTerm]; split_ifs with h'
          · rcases h' with ⟨k', hk'⟩
            exact False.elim (Set.disjoint_left.mp
              (disjoint_nawrockiBand fun heq ↦ hne (Prod.ext_iff.mp heq).1) hk' hnk)
          · rfl
      dsimp only [G]; rw [hsum]; dsimp only [nawrockiTerm]; split_ifs with h'
      · rfl
      · exact False.elim (h' ⟨k, hnk⟩)
    · rw [nawrockiFun_eq_zero_of_not_mem h]; symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [nawrockiTerm]; split_ifs with h'
        · rcases h' with ⟨k, hk⟩; exact False.elim (h ⟨i, k, hk⟩)
        · rfl
  change |nawrockiFun (t 0 + τ 0) - nawrockiFun (t 0)| ≤ ε
  dsimp only [x] at hf_shift hfx hG_diff
  rwa [hf_shift, hG_shift, hfx]

theorem isUniformlyPoissonStable_nawrockiFun :
    IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦ nawrockiFun (t 0)) :=
  isLevitanNAlmostPeriodic_nawrockiFun.isUniformlyPoissonStable

end NawrockiExample

/-! ### 2. Example 2.10(iv)–(v): Products and Non-Vanishing Zero-Recurrence (`main.tex:423–431`)
-/

section ProductsAndZeroRecurrence
variable {n : ℕ}

private lemma norm_prod_sub_prod_le {ι 𝕜 : Type*} [NormedField 𝕜] (s : Finset ι)
    (a b : ι → 𝕜) {C : ℝ} (hC : 1 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C) (hb : ∀ i ∈ s, ‖b i‖ ≤ C) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ C ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      Finset.sum_insert hx]
    have hPs : ‖∏ i ∈ s, a i‖ ≤ C ^ s.card := by
      calc ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := Finset.norm_prod_le s a
        _ ≤ ∏ _i ∈ s, C := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        _ = C ^ s.card := Finset.prod_const C
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    have hid : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        (a x - b x) * (∏ i ∈ s, a i) + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hid]
    calc ‖(a x - b x) * (∏ i ∈ s, a i) + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ ≤
          ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ ‖a x - b x‖ * C ^ s.card + C * (C ^ s.card * ∑ i ∈ s, ‖a i - b i‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hPs (norm_nonneg _))
          (mul_le_mul (hb x (Finset.mem_insert_self x s)) hih (norm_nonneg _) (by positivity))
      _ ≤ C ^ (s.card + 1) * ‖a x - b x‖ + C ^ (s.card + 1) * ∑ i ∈ s, ‖a i - b i‖ := by
        have hpow : C ^ s.card ≤ C ^ (s.card + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hC
        rw [← mul_assoc, mul_comm C (C ^ s.card), ← pow_succ, mul_comm ‖a x - b x‖ (C ^ s.card)]
        exact add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) le_rfl
      _ = C ^ (s.card + 1) * (‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖) := by ring

/-- Part (iv): finite product of bounded continuous uniformly Poisson stable functions sharing a
common shift sequence `(α_k)` is bounded, uniformly Poisson stable, and converges uniformly on
compacts along `β_k = (α_k, ..., α_k)` (`Example 2.10(iv)`, `main.tex:423–427`). -/
theorem prod_isUniformlyPoissonStable_of_common_seq [NeZero n] {f : Fin n → ℝ → ℂ}
    (hf_cont : ∀ i, Continuous (f i)) (hf_bdd : ∀ i, ∃ M : ℝ, ∀ t, ‖f i t‖ ≤ M)
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hf_conv : ∀ i (K : Set ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖f i (t + α k) - f i t‖ ≤ ε) :
    let F : EuclideanSpace ℝ (Fin n) → ℂ := fun t ↦ ∏ i, f i (t i)
    let β : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 fun _ ↦ α k
    (∃ M : ℝ, ∀ t, ‖F t‖ ≤ M) ∧ Tendsto (fun k ↦ ‖β k‖) atTop atTop ∧
      (∀ K, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + β k) - F t‖ ≤ ε) ∧
      IsUniformlyPoissonStable F := by
  intro F β
  choose M hM using hf_bdd
  let C : ℝ := 1 + ∑ i : Fin n, max (M i) 0
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hfi_le : ∀ i t, ‖f i t‖ ≤ C := fun i t ↦ (hM i t).trans
    ((le_max_left _ _).trans ((Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)))
  have hF_bdd : ∃ M₀ : ℝ, ∀ t, ‖F t‖ ≤ M₀ := ⟨C ^ n, fun t ↦ by
    calc ‖F t‖ ≤ ∏ i : Fin n, ‖f i (t i)‖ := Finset.norm_prod_le Finset.univ fun i ↦ f i (t i)
      _ ≤ ∏ _i : Fin n, C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hfi_le i (t i)
      _ = C ^ n := by rw [Finset.prod_const, Finset.card_fin]⟩
  have hβ_norm : Tendsto (fun k ↦ ‖β k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_abs_self (α k)).trans
      (by simpa [β, Real.norm_eq_abs] using PiLp.norm_apply_le (β k) ⟨0, NeZero.pos n⟩)) hα
  have hF_conv : ∀ K, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + β k) - F t‖ ≤ ε := fun K hK ε hε ↦ by
    rcases compact_proj_coord_le hK with ⟨R, _, hKR⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    choose k_i hk_i using fun i ↦ hf_conv i (Icc (-R) R) isCompact_Icc
      (ε / ((n : ℝ) * C ^ n)) (div_pos hε (by positivity))
    refine ⟨Finset.univ.sup k_i, fun k hk t ht ↦ ?_⟩
    refine (norm_prod_sub_prod_le Finset.univ (fun i ↦ f i ((t + β k) i)) (fun i ↦ f i (t i))
      hC1 (fun i _ ↦ hfi_le i _) (fun i _ ↦ hfi_le i _)).trans ?_
    simp only [Finset.card_fin]
    have hsum : ∑ i : Fin n, ‖f i ((t + β k) i) - f i (t i)‖ ≤
        ∑ _ : Fin n, ε / ((n : ℝ) * C ^ n) := Finset.sum_le_sum fun i _ ↦ by
      simpa [β, PiLp.add_apply] using hk_i i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
        (t i) (abs_le.mp (hKR t ht i))
    have hsum' : ∑ i : Fin n, ‖f i ((t + β k) i) - f i (t i)‖ ≤ ε / C ^ n := by
      refine hsum.trans_eq ?_; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne', (pow_pos (by positivity : 0 < C) n).ne']
    exact (mul_le_mul_of_nonneg_left hsum' (by positivity)).trans_eq
      (mul_div_cancel₀ ε (pow_pos (by positivity : 0 < C) n).ne')
  exact ⟨hF_bdd, hβ_norm, hF_conv, isUniformlyPoissonStable_iff.mpr
    ⟨continuous_finsetProd Finset.univ fun i _ ↦ (hf_cont i).comp (PiLp.continuous_apply 2 _ i),
      β, hβ_norm, hF_conv⟩⟩

/-- Non-vanishing function `f(t) = ∑' k, max 0 (1 - |t - 4^(k+1)|)` that is Bebutov
`(x, 1, 0)`-uniformly recurrent (`Example 2.10(v)`, `main.tex:428`). -/
noncomputable def nonVanishingZeroRecurrentFun (t : ℝ) : ℝ :=
  ∑' k : ℕ, max 0 (1 - |t - (4 : ℝ) ^ (k + 1)|)

theorem nonVanishingZeroRecurrentFun_def : nonVanishingZeroRecurrentFun =
    fun t : ℝ ↦ ∑' k : ℕ, max 0 (1 - |t - (4 : ℝ) ^ (k + 1)|) := by rfl

@[simp] theorem nonVanishingZeroRecurrentFun_apply (t : ℝ) :
    nonVanishingZeroRecurrentFun t = ∑' k : ℕ, max 0 (1 - |t - (4 : ℝ) ^ (k + 1)|) := by rfl

theorem continuous_nonVanishingZeroRecurrentFun : Continuous nonVanishingZeroRecurrentFun := by
  rw [continuous_iff_continuousAt]; intro t₀
  let K₀ : ℕ := Nat.ceil (|t₀| + 2)
  have heq : EqOn nonVanishingZeroRecurrentFun
      (fun t ↦ ∑ k ∈ Finset.range K₀, max 0 (1 - |t - (4 : ℝ) ^ (k + 1)|)) (ball t₀ 1) := by
    intro t ht
    have ht_abs : |t| < |t₀| + 1 := by
      have : |t - t₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [nonVanishingZeroRecurrentFun_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hk_ge : K₀ ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have hpow : (4 : ℝ) ^ (k + 1) ≥ (k : ℝ) + 1 := nat_add_one_le_pow 4 (by norm_num) k
    have hK₀ : |t₀| + 2 ≤ (K₀ : ℝ) := Nat.le_ceil _
    have hgap : 1 ≤ |t - (4 : ℝ) ^ (k + 1)| := by
      have hk_r : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr hk_ge
      linarith [abs_sub_abs_le_abs_sub ((4 : ℝ) ^ (k + 1)) t, abs_of_pos
        (pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)), abs_sub_comm t ((4 : ℝ) ^ (k + 1))]
    exact max_eq_left (by linarith)
  have hcont : Continuous (fun t ↦ ∑ k ∈ Finset.range K₀, max 0 (1 - |t - (4 : ℝ) ^ (k + 1)|)) :=
    continuous_finsetSum _ fun _ _ ↦ by fun_prop
  exact hcont.continuousAt.congr (eventually_nhds_iff.mpr
    ⟨ball t₀ 1, fun _ hx ↦ (heq hx).symm, isOpen_ball, mem_ball_self zero_lt_one⟩)

theorem not_tendsto_zero_nonVanishingZeroRecurrentFun :
    ∀ M : ℝ, ∃ t > M, nonVanishingZeroRecurrentFun t = 1 := by
  intro M; obtain ⟨l, hl⟩ := exists_nat_gt M
  let t : ℝ := (4 : ℝ) ^ (l + 1)
  have htM : M < t := (show (M : ℝ) < (l : ℝ) from hl).trans_le
    ((le_add_of_nonneg_right zero_le_one).trans (nat_add_one_le_pow 4 (by norm_num) l))
  refine ⟨t, htM, ?_⟩
  rw [nonVanishingZeroRecurrentFun_apply, tsum_eq_single l (fun k hne ↦ ?_)]
  · simp [t]
  · have hsep : 1 ≤ |t - (4 : ℝ) ^ (k + 1)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ l :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hlt
        have h2 : (4 : ℝ) ^ (l + 1) = 4 * (4 : ℝ) ^ l := by rw [pow_succ]; ring
        have hpos : (1 : ℝ) ≤ (4 : ℝ) ^ l := one_le_pow₀ (by norm_num)
        dsimp [t]; rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : (4 : ℝ) ^ (l + 1) ≤ (4 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hgt
        have h2 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
        have hpos : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        dsimp [t]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    exact max_eq_left (by linarith)

theorem bebutovUniformlyRecurrent_zeroRel_nonVanishing :
    IsBebutovUniformlyRecurrent (univ : Set (EuclideanSpace ℝ (Fin 1))) univ id
      (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit)) (smulRel (0 : ℝ))
      (fun K _ ↦ supContinuousPseudometric univ K)
      (fun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) ↦ nonVanishingZeroRecurrentFun (t 0)) := by
  refine isBebutovUniformlyRecurrent_iff.mpr fun B hB K hK ↦ ?_; subst hB
  rcases compact_proj_coord_le hK.isCompact with ⟨R, hR, hKR⟩
  let τ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ euclidOne ((4 : ℝ) ^ (k + 1) + R + 2)
  have hnorm : Tendsto (fun k ↦ ‖τ k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    rw [norm_euclidOne, abs_of_pos (by positivity)]
    have hpow : (k : ℝ) + 1 ≤ (4 : ℝ) ^ (k + 1) := by
      simpa using nat_add_one_le_pow 4 (by norm_num) k
    linarith
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmem : ∀ k, ∀ _x ∈ (univ : Set PUnit),
      weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ nonVanishingZeroRecurrentFun ((t + τ k) 0)) (fun _ ↦ (0 : ℝ)) ∈
        (supContinuousPseudometric univ K).carrier := fun k _ _ ↦
    mem_supContinuousPseudometric_of_compact.mpr (by
      have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
          (fun t ↦ nonVanishingZeroRecurrentFun ((t + τ k) 0)) (fun _ ↦ (0 : ℝ)) =
          fun t ↦ ‖nonVanishingZeroRecurrentFun ((t.1 + τ k) 0)‖₊ := by
        funext t; simp
      rw [heq]
      exact continuous_nnNorm.comp (continuous_nonVanishingZeroRecurrentFun.comp
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.add continuous_const))))
  refine ⟨τ, fun _ ↦ trivial, hnorm, fun _ _ ↦ (0 : ℝ), bebutovConvergesOn_iff.mpr
    ⟨fun _ _ _ _ _ ↦ by rw [relImage_smulRel, mem_singleton_iff, zero_smul], hmem,
      tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (R + 2)
  refine ⟨k₀, fun k hk x hx ↦ ?_⟩
  have hzero : ∀ t : ↥(K ∩ univ), nonVanishingZeroRecurrentFun ((t.1 + τ k) 0) = 0 := fun t ↦ by
    rw [nonVanishingZeroRecurrentFun_apply]
    refine (tsum_congr fun m ↦ max_eq_left ?_).trans tsum_zero
    have htR := abs_le.mp (hKR t.1 t.2.1 0)
    have ht_shift : (4 : ℝ) ^ (k + 1) + 2 ≤ (t.1 + τ k) 0 ∧
        (t.1 + τ k) 0 ≤ (4 : ℝ) ^ (k + 1) + 2 * R + 2 := by
      simp only [τ, PiLp.add_apply, euclidOne_apply]; constructor <;> linarith
    have hk_pow : 2 * R + 3 < (4 : ℝ) ^ (k + 1) := by
      have : R + 2 < (k : ℝ) := (show (R + 2 : ℝ) < k₀ from hk₀).trans_le (Nat.cast_le.mpr hk)
      linarith [two_mul_nat_add_one_le_four_pow k]
    rcases le_or_gt m k with hm | hm
    · have hm_pow : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      have : 1 ≤ |(t.1 + τ k) 0 - (4 : ℝ) ^ (m + 1)| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · have hm_pow : 4 * (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (m + 1) := by
        calc 4 * (4 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
          _ ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      have : 1 ≤ |(t.1 + τ k) 0 - (4 : ℝ) ^ (m + 1)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      linarith
  have hdiff_zero : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ nonVanishingZeroRecurrentFun ((t + τ k) 0)) (fun _ ↦ (0 : ℝ)) = 0 := by
    ext t; rw [weightedPhiDiff_apply, hzero t]; simp
  rw [pseudonorm_congr (supContinuousPseudometric univ K) hdiff_zero (hmem k x hx)
    (supContinuousPseudometric univ K).zero_mem, pseudonorm_zero]
  exact hε

end ProductsAndZeroRecurrence
end Papers.arxiv_2209_13576
