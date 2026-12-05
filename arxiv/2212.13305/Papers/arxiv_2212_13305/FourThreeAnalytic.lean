module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13305.FourThreeCarlson
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic Continuation and the Three-Parameter `₄F₃(-1)` Theorem

This module completes the analytic continuation in `a`, `b`, and `n` from the Carlson base region
(`FourThreeCarlson.lean`) to the full non-resonant convergence domain `0 < Re(2b - a + 2n)`,
proving Theorem `\label{threereal}`, Equation `\label{generalizedZeilberger}`, and the complex
paired-sum form of Equation `\label{Levriegeneralization}` from John M. Campbell,
*"Applications of a class of transformations of complex sequences"* (`arXiv:2212.13305`).

## Main declarations

* `Papers.arxiv_2212_13305.fourThreePairSum_eq_rhs_complex`: identity `fourThreePairSum a b n
  = fourThreeRHS a b n` on the full non-resonant convergence domain `0 < Re(2b - a + 2n)`.
* `Papers.arxiv_2212_13305.theorem_threereal_complex`,
  `Papers.arxiv_2212_13305.theorem_threereal_hasSum`,
  `Papers.arxiv_2212_13305.theorem_threereal_real`: Theorem `\label{threereal}` in complex,
  absolute-convergence (`HasSum`), and real forms.
* `Papers.arxiv_2212_13305.generalizedZeilberger_complex`,
  `Papers.arxiv_2212_13305.generalizedZeilberger_real`: Equation `\label{generalizedZeilberger}`
  (`b = 1` specialization).
* `Papers.arxiv_2212_13305.levrie_generalization_pairSum_complex`: complex paired-sum form of
  Equation `\label{Levriegeneralization}` for `3 / 4 < b.re`.

## Source correspondence

Formalizes `ComplexV8.tex` (`arXiv:2212.13305`), Equation
`\label{generalizedZeilberger}`, Theorem `\label{threereal}`, and the complex analytic form of
Equation `\label{Levriegeneralization}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology Metric Set

/-! ### 1. Three-Step Analytic Continuation in `a`, `b`, and `n` -/

private lemma convex_re_lt (c : ℝ) : Convex ℝ {z : ℂ | z.re < c} := by
  intro x hx y hy s t hs ht hst
  change (s • x + t • y).re < c
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : x.re < c := hx
  have hy' : y.re < c := hy
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have h1 : s * x.re < s * c := mul_lt_mul_of_pos_left hx' hs_pos
    have h2 : t * y.re ≤ t * c := mul_le_mul_of_nonneg_left hy'.le ht
    linarith [show s * c + t * c = c by linear_combination c * hst]

private lemma convex_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  intro x hx y hy s t hs ht hst
  change c < (s • x + t • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : c < x.re := hx
  have hy' : c < y.re := hy
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have h1 : s * c < s * x.re := mul_lt_mul_of_pos_left hx' hs_pos
    have h2 : t * c ≤ t * y.re := mul_le_mul_of_nonneg_left hy'.le ht
    linarith [show s * c + t * c = c by linear_combination c * hst]

private lemma mem_closure_of_seq {S : Set ℂ} {z₀ : ℂ} {u : ℕ → ℂ}
    (hu_mem : ∀ k : ℕ, u k ∈ S) (hu_ne : ∀ k : ℕ, u k ≠ z₀)
    (hu_lim : Tendsto u atTop (𝓝 z₀)) :
    z₀ ∈ closure (S \ {z₀}) :=
  mem_closure_of_tendsto hu_lim (Eventually.of_forall fun k ↦ ⟨hu_mem k, hu_ne k⟩)

private lemma fourThreePairSum_eq_rhs_step1_a {b : ℝ} (hb2 : 2 < b) {n : ℂ} (hn : 0 ≤ n.re)
    {a : ℂ} (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : 0 < (2 * (b : ℂ) - a + 2 * n).re) :
    fourThreePairSum a (b : ℂ) n = fourThreeRHS a (b : ℂ) n := by
  let H : Set ℂ := {z : ℂ | z.re < 2 * b + 2 * n.re}
  let S : Set ℂ := (Set.range fun m : ℕ ↦ -(2 * (m : ℂ))) ∪
    (Set.range fun m : ℕ ↦ -(1 + n + (m : ℂ)))
  have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hH_conv : Convex ℝ H := convex_re_lt _
  have hS_cnt : S.Countable := (countable_range _).union (countable_range _)
  have hU_eq : H \ S = {z : ℂ | z.re < 2 * b + 2 * n.re} ∩
      ({z : ℂ | ∀ m : ℕ, z / 2 + (m : ℂ) ≠ 0} ∩
        {z : ℂ | ∀ m : ℕ, 1 + z + n + (m : ℂ) ≠ 0}) := by
    ext z
    simp only [H, S, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_range, not_or, not_exists]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · constructor
      · intro h m hm; exact h m (by linear_combination -2 * hm)
      · intro h m hm; exact h m (by rw [← hm]; ring)
    · constructor
      · intro h m hm; exact h m (by linear_combination -hm)
      · intro h m hm; exact h m (by rw [← hm]; ring)
  have hU_open : IsOpen (H \ S) := by
    rw [hU_eq]
    refine hH_open.inter ((isOpen_forall_add_nat_ne_zero (f := fun z ↦ z / 2)
      (continuous_id.div_const 2)).inter ?_)
    exact isOpen_forall_add_nat_ne_zero (f := fun z ↦ 1 + z + n)
      ((continuous_const.add continuous_id).add continuous_const)
  have hU_pre : IsPreconnected (H \ S) :=
    isPreconnected_open_convex_diff_countable hH_open hH_conv hS_cnt
  have hb_ne : ∀ m : ℕ, (b : ℂ) + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hU_ha2 : ∀ z ∈ H \ S, ∀ m : ℕ, z / 2 + (m : ℂ) ≠ 0 := fun z hz ↦ by
    rw [hU_eq] at hz; exact hz.2.1
  have hU_han : ∀ z ∈ H \ S, ∀ m : ℕ, 1 + z + n + (m : ℂ) ≠ 0 := fun z hz ↦ by
    rw [hU_eq] at hz; exact hz.2.2
  have hU_conv : ∀ z ∈ H \ S, 0 < (2 * (b : ℂ) - z + 2 * n).re := fun z hz ↦ by
    rw [hU_eq] at hz
    have hlt : z.re < 2 * b + 2 * n.re := hz.1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ fourThreePairSum z (b : ℂ) n) (H \ S) :=
    (differentiableOn_fourThreePairSum_a hU_open hb_ne hU_ha2 hU_han hU_conv).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ fourThreeRHS z (b : ℂ) n) (H \ S) :=
    (differentiableOn_fourThreeRHS_a hU_han).analyticOnNhd hU_open
  let a₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have ha₀_mem : a₀ ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨by simp only [a₀, Complex.ofReal_re]; linarith, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hre := congrArg Complex.re hm
      simp only [a₀, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · have hre := congrArg Complex.re hm
      simp only [a₀, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  let seq : ℕ → ℂ := fun k ↦ ((1 / 2 + 1 / (2 * ((k : ℝ) + 2)) : ℝ) : ℂ)
  have hseq_eq : ∀ k : ℕ, fourThreePairSum (seq k) (b : ℂ) n = fourThreeRHS (seq k) (b : ℂ) n := by
    intro k
    have h1 : (0 : ℝ) < 1 / 2 + 1 / (2 * ((k : ℝ) + 2)) := by positivity
    have h2 : 1 / 2 + 1 / (2 * ((k : ℝ) + 2)) + 1 < b := by
      have : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    exact fourThreePairSum_eq_rhs_of_real_pos h1 h2 hn
  have hseq_ne : ∀ k : ℕ, seq k ≠ a₀ := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [seq, a₀, Complex.ofReal_re] at hre
    have : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 2)) := by positivity
    linarith
  have hseq_lim : Tendsto seq atTop (𝓝 a₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * ((k : ℝ) + 2))) atTop (𝓝 (1 / 2)) := by
      simpa [add_zero] using tendsto_const_nhds.add h0
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hclos : a₀ ∈ closure ({z : ℂ | fourThreePairSum z (b : ℂ) n = fourThreeRHS z (b : ℂ) n} \
      {a₀}) :=
    mem_closure_of_seq hseq_eq hseq_ne hseq_lim
  have ha_mem : a ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ha2, han⟩
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hconv
    linarith
  exact hf_an.eqOn_of_preconnected_of_mem_closure hg_an hU_pre ha₀_mem hclos ha_mem

private lemma fourThreePairSum_eq_rhs_step2_b {a n : ℂ} (hn : 0 ≤ n.re)
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    {b : ℂ} (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    fourThreePairSum a b n = fourThreeRHS a b n := by
  let H : Set ℂ := {z : ℂ | (a.re - 2 * n.re) / 2 < z.re}
  let S : Set ℂ := Set.range fun m : ℕ ↦ -(m : ℂ)
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conv : Convex ℝ H := convex_re_gt _
  have hU_eq : H \ S = {z : ℂ | (a.re - 2 * n.re) / 2 < z.re} ∩
      {z : ℂ | ∀ m : ℕ, z + (m : ℂ) ≠ 0} := by
    ext z
    simp only [H, S, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
      not_exists]
    refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ h m (by linear_combination -hm),
      fun h m hm ↦ h m (by rw [← hm]; ring)⟩
  have hU_open : IsOpen (H \ S) := by
    rw [hU_eq]
    exact hH_open.inter (isOpen_forall_add_nat_ne_zero (f := fun z ↦ z) continuous_id)
  have hU_pre : IsPreconnected (H \ S) :=
    isPreconnected_open_convex_diff_countable hH_open hH_conv (countable_range _)
  have hU_hb : ∀ z ∈ H \ S, ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun z hz ↦ by
    rw [hU_eq] at hz; exact hz.2
  have hU_conv : ∀ z ∈ H \ S, 0 < (2 * z - a + 2 * n).re := fun z hz ↦ by
    rw [hU_eq] at hz
    have hlt : (a.re - 2 * n.re) / 2 < z.re := hz.1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ fourThreePairSum a z n) (H \ S) :=
    (differentiableOn_fourThreePairSum_b hU_open hU_hb ha2 han hU_conv).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ fourThreeRHS a z n) (H \ S) :=
    (differentiableOn_fourThreeRHS_b hU_hb).analyticOnNhd hU_open
  set r₀ : ℝ := max 3 (a.re / 2 + 2)
  let b₀ : ℂ := (r₀ : ℂ)
  have hr₀_ge3 : 3 ≤ r₀ := le_max_left _ _
  have hr₀_gea : a.re / 2 + 2 ≤ r₀ := le_max_right _ _
  have hb₀_mem : b₀ ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨by simp only [b₀, Complex.ofReal_re]; linarith, fun m hm ↦ ?_⟩
    have hre := congrArg Complex.re hm
    simp only [b₀, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let seq : ℕ → ℂ := fun k ↦ ((r₀ + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_eq : ∀ k : ℕ, fourThreePairSum a (seq k) n = fourThreeRHS a (seq k) n := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hgt2 : 2 < r₀ + 1 / ((k : ℝ) + 2) := by linarith
    have hcv : 0 < (2 * ((r₀ + 1 / ((k : ℝ) + 2) : ℝ) : ℂ) - a + 2 * n).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    exact fourThreePairSum_eq_rhs_step1_a hgt2 hn ha2 han hcv
  have hseq_ne : ∀ k : ℕ, seq k ≠ b₀ := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [seq, b₀, Complex.ofReal_re] at hre
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hseq_lim : Tendsto seq atTop (𝓝 b₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ r₀ + 1 / ((k : ℝ) + 2)) atTop (𝓝 r₀) := by
      simpa [add_zero] using tendsto_const_nhds.add h0
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hclos : b₀ ∈ closure ({z : ℂ | fourThreePairSum a z n = fourThreeRHS a z n} \ {b₀}) :=
    mem_closure_of_seq hseq_eq hseq_ne hseq_lim
  have hb_mem : b ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, hb⟩
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hconv
    linarith
  exact hf_an.eqOn_of_preconnected_of_mem_closure hg_an hU_pre hb₀_mem hclos hb_mem

/-- **Complex three-parameter `₄F₃(-1)` paired-sum identity**: on the entire non-resonant
convergence domain `0 < Re(2b - a + 2n)`, `fourThreePairSum a b n = fourThreeRHS a b n`. -/
theorem fourThreePairSum_eq_rhs_complex {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    fourThreePairSum a b n = fourThreeRHS a b n := by
  let H : Set ℂ := {z : ℂ | (a.re - 2 * b.re) / 2 < z.re}
  let S : Set ℂ := Set.range fun m : ℕ ↦ -(1 + a + (m : ℂ))
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conv : Convex ℝ H := convex_re_gt _
  have hU_eq : H \ S = {z : ℂ | (a.re - 2 * b.re) / 2 < z.re} ∩
      {z : ℂ | ∀ m : ℕ, 1 + a + z + (m : ℂ) ≠ 0} := by
    ext z
    simp only [H, S, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
      not_exists]
    refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ h m (by linear_combination -hm),
      fun h m hm ↦ h m (by rw [← hm]; ring)⟩
  have hU_open : IsOpen (H \ S) := by
    rw [hU_eq]
    exact hH_open.inter (isOpen_forall_add_nat_ne_zero (f := fun z ↦ 1 + a + z)
      (continuous_const.add continuous_id))
  have hU_pre : IsPreconnected (H \ S) :=
    isPreconnected_open_convex_diff_countable hH_open hH_conv (countable_range _)
  have hU_han : ∀ z ∈ H \ S, ∀ m : ℕ, 1 + a + z + (m : ℂ) ≠ 0 := fun z hz ↦ by
    rw [hU_eq] at hz; exact hz.2
  have hU_conv : ∀ z ∈ H \ S, 0 < (2 * b - a + 2 * z).re := fun z hz ↦ by
    rw [hU_eq] at hz
    have hlt : (a.re - 2 * b.re) / 2 < z.re := hz.1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ fourThreePairSum a b z) (H \ S) :=
    (differentiableOn_fourThreePairSum_n hU_open hb ha2 hU_han hU_conv).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ fourThreeRHS a b z) (H \ S) :=
    (differentiableOn_fourThreeRHS_n hU_han).analyticOnNhd hU_open
  set r₀ : ℝ := max 1 (max ((a.re - 2 * b.re) / 2 + 1) (-a.re))
  let n₀ : ℂ := (r₀ : ℂ)
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_ge2 : (a.re - 2 * b.re) / 2 + 1 ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr₀_ge3 : -a.re ≤ r₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn₀_mem : n₀ ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨by simp only [n₀, Complex.ofReal_re]; linarith, fun m hm ↦ ?_⟩
    have hre := congrArg Complex.re hm
    simp only [n₀, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let seq : ℕ → ℂ := fun k ↦ ((r₀ + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_eq : ∀ k : ℕ, fourThreePairSum a b (seq k) = fourThreeRHS a b (seq k) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hre_nn : 0 ≤ (seq k).re := by simp only [seq, Complex.ofReal_re]; linarith
    have han_k : ∀ m : ℕ, 1 + a + seq k + (m : ℂ) ≠ 0 := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [seq, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcv_k : 0 < (2 * b - a + 2 * seq k).re := by
      simp only [seq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    exact fourThreePairSum_eq_rhs_step2_b hre_nn ha2 han_k hb hcv_k
  have hseq_ne : ∀ k : ℕ, seq k ≠ n₀ := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [seq, n₀, Complex.ofReal_re] at hre
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hseq_lim : Tendsto seq atTop (𝓝 n₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ r₀ + 1 / ((k : ℝ) + 2)) atTop (𝓝 r₀) := by
      simpa [add_zero] using tendsto_const_nhds.add h0
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hclos : n₀ ∈ closure ({z : ℂ | fourThreePairSum a b z = fourThreeRHS a b z} \ {n₀}) :=
    mem_closure_of_seq hseq_eq hseq_ne hseq_lim
  have hn_mem : n ∈ H \ S := by
    rw [hU_eq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, han⟩
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hconv
    linarith
  exact hf_an.eqOn_of_preconnected_of_mem_closure hg_an hU_pre hn₀_mem hclos hn_mem

/-! ### 2. Main Three-Parameter Theorem and Specializations -/

/-- **Theorem `\label{threereal}` (complex partial-sum form)**: for complex `a, b, n` avoiding the
lower-parameter poles and satisfying `0 < Re(2b - a + 2n)`,
`₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1] = Γ(a + 1 + n) Γ(b) / (Γ(a + 1) Γ(b + n))`.
-/
theorem theorem_threereal_complex {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1 : ℂ) k)
      atTop
      (𝓝 (Complex.Gamma (a + 1 + n) * Complex.Gamma b /
        (Complex.Gamma (a + 1) * Complex.Gamma (b + n)))) := by
  rw [← fourThreeRHS_def, ← fourThreePairSum_eq_rhs_complex hb ha2 han hconv]
  exact tendsto_sum_range_fourThree_eq_pairSum hb ha2 han hconv

/-- **Theorem `\label{threereal}` (absolute-convergence `HasSum` form)**: when
`1 < Re(2b - a + 2n)`, the `₄F₃(-1)` series converges unconditionally to
`Γ(a + 1 + n) Γ(b) / (Γ(a + 1) Γ(b + n))`. -/
theorem theorem_threereal_hasSum {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 1 < (2 * b - a + 2 * n).re) :
    HasSum (Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1 : ℂ))
      (Complex.Gamma (a + 1 + n) * Complex.Gamma b /
        (Complex.Gamma (a + 1) * Complex.Gamma (b + n))) := by
  rw [← fourThreeRHS_def, ← fourThreePairSum_eq_rhs_complex hb ha2 han (by linarith)]
  exact hasSum_fourThree_of_one_lt hb ha2 han hconv

private lemma ascPochhammer_ofReal (x : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast; rfl

/-- **Theorem `\label{threereal}` (real form)**: for real `a, b, n` avoiding the lower-parameter
poles and satisfying `0 < 2b - a + 2n`,
`₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1] = Γ(a + 1 + n) Γ(b) / (Γ(a + 1) Γ(b + n))`.
-/
theorem theorem_threereal_real {a b n : ℝ}
    (hb : ∀ m : ℕ, b + (m : ℝ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℝ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℝ) ≠ 0) (hconv : 0 < 2 * b - a + 2 * n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1 : ℝ) k)
      atTop
      (𝓝 (Real.Gamma (a + 1 + n) * Real.Gamma b /
        (Real.Gamma (a + 1) * Real.Gamma (b + n)))) := by
  have hbC : ∀ m : ℕ, (b : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦ hb m (by exact_mod_cast h)
  have ha2C : ∀ m : ℕ, (a : ℂ) / 2 + (m : ℂ) ≠ 0 := fun m h ↦
    ha2 m (by exact_mod_cast (show ((a / 2 + (m : ℝ) : ℝ) : ℂ) = 0 by push_cast; exact h))
  have hanC : ∀ m : ℕ, 1 + (a : ℂ) + (n : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦
    han m (by exact_mod_cast (show ((1 + a + n + (m : ℝ) : ℝ) : ℂ) = 0 by push_cast; exact h))
  have hconvC : 0 < (2 * (b : ℂ) - (a : ℂ) + 2 * (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact hconv
  have hc := theorem_threereal_complex hbC ha2C hanC hconvC
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hlim_eq :
      (Complex.Gamma ((a : ℂ) + 1 + (n : ℂ)) * Complex.Gamma (b : ℂ) /
        (Complex.Gamma ((a : ℂ) + 1) * Complex.Gamma ((b : ℂ) + (n : ℂ)))).re =
      Real.Gamma (a + 1 + n) * Real.Gamma b / (Real.Gamma (a + 1) * Real.Gamma (b + n)) := by
    rw [show (a : ℂ) + 1 + (n : ℂ) = ((a + 1 + n : ℝ) : ℂ) by push_cast; rfl,
      show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (b : ℂ) + (n : ℂ) = ((b + n : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast
  rw [hlim_eq] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp]
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hterm_eq :
      Hypergeometric.generalizedCoeff
          ![(a : ℂ), -(n : ℂ), (a : ℂ) / 2 + 1, (a : ℂ) - (b : ℂ) + 1]
          ![(b : ℂ), (a : ℂ) / 2, 1 + (a : ℂ) + (n : ℂ)] (-1 : ℂ) k =
        ((Hypergeometric.generalizedCoeff
          ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1 : ℝ) k : ℝ) : ℂ) := by
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    simp only [ascPochhammer_ofReal]
    push_cast; rfl
  rw [hterm_eq, Complex.ofReal_re]

/-- **Equation `\label{generalizedZeilberger}` (complex form)**: setting `b = 1` in Theorem
`\label{threereal}` yields
`₄F₃[a, a, -n, 1 + a/2; 1, a/2, n + a + 1; -1] = Γ(a + 1 + n) / (Γ(a + 1) Γ(n + 1))`. -/
theorem generalizedZeilberger_complex {a n : ℂ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : 0 < (2 - a + 2 * n).re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, a, -n, 1 + a / 2] ![1, a / 2, n + a + 1] (-1 : ℂ) k)
      atTop
      (𝓝 (Complex.Gamma (a + 1 + n) / (Complex.Gamma (a + 1) * Complex.Gamma (1 + n)))) := by
  have hb : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := fun m ↦ by
    rw [add_comm]; exact Nat.cast_add_one_ne_zero m
  have h := theorem_threereal_complex hb ha2 han (by simpa using hconv)
  rw [Complex.Gamma_one, mul_one] at h
  refine h.congr fun N ↦ sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show a - 1 + 1 = a by ring, show a / 2 + 1 = 1 + a / 2 by ring,
    show 1 + a + n = n + a + 1 by ring]
  ring

/-- **Equation `\label{generalizedZeilberger}` (real form)**: for real `a, n` avoiding lower poles
with `0 < 2 - a + 2n`,
`₄F₃[a, a, -n, 1 + a/2; 1, a/2, n + a + 1; -1] = Γ(a + 1 + n) / (Γ(a + 1) Γ(n + 1))`. -/
theorem generalizedZeilberger_real {a n : ℝ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℝ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℝ) ≠ 0)
    (hconv : 0 < 2 - a + 2 * n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, a, -n, 1 + a / 2] ![1, a / 2, n + a + 1] (-1 : ℝ) k)
      atTop
      (𝓝 (Real.Gamma (a + 1 + n) / (Real.Gamma (a + 1) * Real.Gamma (1 + n)))) := by
  have hb : ∀ m : ℕ, (1 : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by positivity
  have h := theorem_threereal_real hb ha2 han (by linarith)
  rw [Real.Gamma_one, mul_one] at h
  refine h.congr fun N ↦ sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show a - 1 + 1 = a by ring, show a / 2 + 1 = 1 + a / 2 by ring,
    show 1 + a + n = n + a + 1 by ring]
  ring

/-- **Complex Equation `\label{Levriegeneralization}`** in paired-sum form: for `b : ℂ` with
`3 / 4 < b.re`,
`fourThreePairSum (1/2) b (-1/2) = 2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_pairSum_complex {b : ℂ} (hb : (3 / 4 : ℝ) < b.re) :
    fourThreePairSum (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) =
      2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)) := by
  have hb_ne : ∀ m : ℕ, b + (m : ℂ) ≠ 0 := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha2_ne : ∀ m : ℕ, (1 / 2 : ℂ) / 2 + (m : ℂ) ≠ 0 := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have han_ne : ∀ m : ℕ, 1 + (1 / 2 : ℂ) + -(1 / 2 : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv : 0 < (2 * b - (1 / 2 : ℂ) + 2 * -(1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  rw [fourThreePairSum_eq_rhs_complex hb_ne ha2_ne han_ne hconv, fourThreeRHS_def]
  rw [show (1 / 2 : ℂ) + 1 + -(1 / 2 : ℂ) = 1 by ring, Complex.Gamma_one, one_mul,
    show b + -(1 / 2 : ℂ) = b - 1 / 2 by ring]
  have hg32 : Complex.Gamma ((1 / 2 : ℂ) + 1) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    push_cast; ring
  rw [hg32]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Papers.arxiv_2212_13305
