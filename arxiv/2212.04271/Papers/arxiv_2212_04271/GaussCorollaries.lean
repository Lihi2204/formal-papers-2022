module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayato Motohashi, "Differentiation
   identities for hypergeometric functions", arXiv:2212.04271 (v1),
   https://arxiv.org/abs/2212.04271, DOI: https://doi.org/10.1016/j.exmath.2022.07.005. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2212_04271.GeneralizedDeriv

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Gauss Hypergeometric Differentiation Corollaries via Euler and Pfaff Transformations

Formalization of the Kummer-type `{}_2F_1` transformations `\eqref{K2}` and `\eqref{K3}`,
Halphen's iterated derivative identity (line 404), and Corollary 2
(`\eqref{Co2-1}`–`\eqref{Co2-10}`) of Hayato Motohashi, *Differentiation identities for
hypergeometric functions*, Expo. Math. 40 (2022) 894–909 (`arXiv:2212.04271v1`).

## Main declarations

* `Papers.«arxiv-2212.04271».gauss_euler_transform`,
  `Papers.«arxiv-2212.04271».gauss_euler_transform_mul`,
  `Papers.«arxiv-2212.04271».gauss_pfaff_transform`,
  `Papers.«arxiv-2212.04271».halphen_iteratedDeriv_aux`,
  `Papers.«arxiv-2212.04271».halphen_iteratedDeriv`.
* `Papers.«arxiv-2212.04271».gaussDeriv_euler_branch1`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_branch2`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_branch3`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_overlap_eq`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_of_int`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_upper`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_upper_of_neg_natCast`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_plain`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower_generic`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower_exceptional`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower_overlap_eq`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower_of_nat`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_diff_one_nonneg`,
  `Papers.«arxiv-2212.04271».gaussDeriv_euler_diff_one_neg`.
* `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_branch1`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_branch2`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_branch3`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_plain`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_lower_generic`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_lower_exceptional`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_diff_one_nonneg`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_diff_one_neg`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_one_nonneg`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_one_neg`.
* `Papers.«arxiv-2212.04271».gaussDeriv_euler_lower_witness`,
  `Papers.«arxiv-2212.04271».gaussDeriv_pfaff_lower_witness`.

## Source correspondence

* `draft_arXiv.tex` (`arXiv:2212.04271v1`): `\eqref{K2}`,
  `\eqref{K3}`, line 404, and Corollary 2 (`\eqref{Co2-1}`–`\eqref{Co2-10}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2212_04271

open Hypergeometric
open Filter Finset Polynomial
open scoped Nat Topology

/-! ### Private Shared Helpers -/

private lemma nonResonantLower_singleton (c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) :
    NonResonantLower (![c] : Fin 1 → ℂ) := fun j m ↦ by fin_cases j; exact hc m

private lemma nonResonantLower_cons_two {b₁ b₂ : ℂ} (h₁ : ∀ k : ℕ, b₁ + k ≠ 0)
    (h₂ : ∀ k : ℕ, b₂ + k ≠ 0) : NonResonantLower (![b₁, b₂] : Fin 2 → ℂ) := fun j m ↦ by
  fin_cases j <;> [exact h₁ m; exact h₂ m]

private lemma nonResonantLower_shift_nat {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (d : ℕ) :
    ∀ k : ℕ, (c + d) + k ≠ 0 := fun k h ↦ hc (d + k) (by push_cast; linear_combination h)

private lemma nonResonantLower_sub_nat {c : ℂ} (n : ℕ) (hc : ∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) :
    ∀ k : ℕ, (c - n) + k ≠ 0 := fun k h ↦
  hc ((n : ℤ) - k) (by omega) (by push_cast; linear_combination h)

private lemma nonResonantLower_natCast_pos {d : ℕ} (hd : 1 ≤ d) :
    ∀ k : ℕ, (d : ℂ) + k ≠ 0 := fun k h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd, Nat.cast_nonneg (α := ℝ) k]

private lemma nonResonantLower_natCast_succ (d : ℕ) : ∀ k : ℕ, ((d : ℂ) + 1) + k ≠ 0 := by
  simpa using nonResonantLower_natCast_pos (d := d + 1) (by omega)

private lemma nonResonantLower_of_not_int_lt {n : ℕ} {r : ℂ} (hr : ∀ k : ℤ, k < n → r ≠ k) :
    ∀ k : ℕ, (r - n + 1) + k ≠ 0 := fun k h ↦
  hr ((n : ℤ) - 1 - k) (by omega) (by push_cast; linear_combination h)

private lemma ascPochhammer_eval_ne_zero_of_nr {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (d : ℕ) :
    (ascPochhammer ℂ d).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
  exact hc j (by linear_combination hj)

private lemma neg_one_zpow_sq (a : ℤ) : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by
  rw [zpow_neg, inv_eq_of_mul_eq_one_left (neg_one_zpow_sq a)]

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), neg_one_zpow_neg]

private lemma cpow_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (r : ℂ) :
    (x / y) ^ r = x ^ r * y ^ (-r) := by
  have hx0 := Complex.slitPlane_ne_zero (Or.inl hx)
  have hy0 := Complex.slitPlane_ne_zero (Or.inl hy)
  have hx_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hy_arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  have hyi_arg := abs_lt.mp (Complex.abs_arg_inv y ▸ hy_arg)
  have hlog : Complex.log (x / y) = Complex.log x - Complex.log y := by
    rw [div_eq_mul_inv, Complex.log_mul hx0 (inv_ne_zero hy0) ⟨by linarith, by linarith⟩,
      Complex.log_inv y (by linarith [(abs_lt.mp hy_arg).2, Real.pi_pos]), sub_eq_add_neg]
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hx0 hy0), Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, hlog, sub_mul, sub_eq_add_neg, mul_neg, Complex.exp_add]

private lemma cpow_intCast_mul_one_sub_neg_eq (r : ℤ) (w : ℂ) :
    w ^ (r : ℂ) * (1 - w) ^ (-(r : ℂ)) = (-1 : ℂ) ^ r * (w / (w - 1)) ^ (r : ℂ) := by
  rw [← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast,
    zpow_neg, ← div_eq_mul_inv, ← div_zpow,
    show w / (1 - w) = (-1 : ℂ) * (w / (w - 1)) by rw [neg_one_mul, ← div_neg, neg_sub],
    mul_zpow]

private lemma cons1 (x y : ℂ) : Fin.cons x ![y] = ![x, y] := by funext i; fin_cases i <;> rfl
private lemma cons2 (x y z : ℂ) : Fin.cons x ![y, z] = ![x, y, z] := by ext i; fin_cases i <;> rfl
private lemma cons_add1 (x b d : ℂ) :
    Fin.cons x (fun j : Fin 1 ↦ ![b] j + d) = ![x, b + d] := by funext i; fin_cases i <;> rfl
private lemma cons_add2 (x a₁ a₂ d : ℂ) :
    Fin.cons x (fun i : Fin 2 ↦ ![a₁, a₂] i + d) = ![x, a₁ + d, a₂ + d] := by
  funext i; fin_cases i <;> rfl
private lemma map_add1 (b d : ℂ) : (fun j : Fin 1 ↦ ![b] j + d) = ![b + d] := by
  funext i; fin_cases i; rfl

private lemma generalized_swap_lower_two (a : Fin 3 → ℂ) (x y w : ℂ) :
    generalized a ![x, y] w = generalized a ![y, x] w := by
  rw [show (![x, y] : Fin 2 → ℂ) = ![y, x] ∘ Equiv.swap 0 1 by
    funext i; fin_cases i <;> rfl, generalized_perm_lower]

private lemma generalized_cancel_three_two_head (x a₁ a₂ b₁ w : ℂ) (hx : ∀ k : ℕ, x + k ≠ 0) :
    generalized ![x, a₁, a₂] ![x, b₁] w = ordinaryHypergeometric a₁ a₂ b₁ w := by
  rw [show (![x, a₁, a₂] : Fin 3 → ℂ) = Fin.cons x ![a₁, a₂] by funext i; fin_cases i <;> rfl,
    show (![x, b₁] : Fin 2 → ℂ) = Fin.cons x ![b₁] by funext i; fin_cases i <;> rfl,
    generalized_cancel_nonresonant x ![a₁, a₂] ![b₁] w (ascPochhammer_eval_ne_zero_of_nr hx),
    generalized_two_one_eq]

private lemma mem_ball_of_re_im_sq_lt_one {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) :
    (⟨x, y⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq]
  simpa [Complex.normSq_apply, ← sq] using h

private lemma isPreconnected_slitPlane_ball_re_lt {b : ℝ} (hb : 0 < b) :
    IsPreconnected (Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < b}) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < b}
  let hcv : ∀ p : Set ℂ, Convex ℝ p → IsPreconnected (B ∩ p) := fun p hp ↦
    (((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt b)).inter hp).isPreconnected
  let S₁ : Set ℂ := B ∩ {w : ℂ | 0 < w.re}
  let S₂ : Set ℂ := B ∩ {w : ℂ | 0 < w.im}
  let S₃ : Set ℂ := B ∩ {w : ℂ | w.im < 0}
  let t : ℝ := min (b / 2) (1 / 4)
  have ht0 : 0 < t := lt_min (half_pos hb) (by norm_num)
  have htb : t < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have ht1 : t ≤ 1 / 4 := min_le_right _ _
  have hbp : (⟨t, t⟩ : ℂ) ∈ B := ⟨mem_ball_of_re_im_sq_lt_one (by nlinarith), htb⟩
  have hbm : (⟨t, -t⟩ : ℂ) ∈ B := ⟨mem_ball_of_re_im_sq_lt_one (by nlinarith), htb⟩
  have h12 : IsPreconnected (S₁ ∪ S₂) := IsPreconnected.union (s := S₁) (t := S₂)
    ⟨t, t⟩ ⟨hbp, ht0⟩ ⟨hbp, ht0⟩
    (hcv _ (convex_halfSpace_re_gt 0)) (hcv _ (convex_halfSpace_im_gt 0))
  have hpre : IsPreconnected (S₁ ∪ S₂ ∪ S₃) := IsPreconnected.union (s := S₁ ∪ S₂) (t := S₃)
    ⟨t, -t⟩ (Or.inl ⟨hbm, ht0⟩) ⟨hbm, neg_lt_zero.mpr ht0⟩ h12 (hcv _ (convex_halfSpace_im_lt 0))
  rwa [show Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < b} = S₁ ∪ S₂ ∪ S₃ by
    ext w; simp only [Set.mem_inter_iff, Complex.mem_slitPlane_iff, Set.mem_ofPred_eq,
      Set.mem_union, B, S₁, S₂, S₃, ne_iff_lt_or_gt]; tauto]

private lemma isPreconnected_slitPlane_ball :
    IsPreconnected (Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1) := by
  rw [show Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 =
      Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1} by
    ext w; refine ⟨fun ⟨hs, hb⟩ ↦ ⟨⟨hs, hb⟩, ?_⟩, fun ⟨⟨hs, hb⟩, _⟩ ↦ ⟨hs, hb⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hb; exact lt_of_le_of_lt (Complex.re_le_norm w) hb]
  exact isPreconnected_slitPlane_ball_re_lt one_pos

private lemma isPreconnected_ball_diff_zero :
    IsPreconnected (Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)) := by
  let S₁ : Set ℂ := Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1
  let S₂ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 0}
  have hpt : (⟨-(1 / 4), 1 / 4⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_of_re_im_sq_lt_one (by norm_num)
  have hpre : IsPreconnected (S₁ ∪ S₂) := IsPreconnected.union (s := S₁) (t := S₂)
    ⟨-(1 / 4), 1 / 4⟩ ⟨Or.inr (by norm_num), hpt⟩ ⟨hpt, by norm_num⟩
    isPreconnected_slitPlane_ball
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt 0)).isPreconnected
  rwa [show Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ) = S₁ ∪ S₂ by
    ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Complex.mem_slitPlane_iff, Set.mem_ofPred_eq, S₁, S₂]
    refine ⟨fun ⟨hb, h0⟩ ↦ ?_, ?_⟩
    · by_cases him : w.im = 0
      · rcases lt_or_gt_of_ne (fun hre ↦ h0 (Complex.ext hre him)) with hlt | hgt
        exacts [Or.inr ⟨hb, hlt⟩, Or.inl ⟨Or.inl hgt, hb⟩]
      · exact Or.inl ⟨Or.inr him, hb⟩
    · rintro (⟨hs, hb⟩ | ⟨hb, hlt⟩)
      exacts [⟨hb, Complex.slitPlane_ne_zero hs⟩, ⟨hb, fun h0 ↦ by subst h0; norm_num at hlt⟩]]

private lemma ball_quarter_re_bounds {w : ℂ} (hw : w ∈ Metric.ball (1 / 4 : ℂ) (1 / 8)) :
    (1 / 8 : ℝ) < w.re ∧ w.re < 1 / 2 ∧ ‖w‖ < 1 ∧ 0 < (1 - w).re ∧
      ‖w / (w - 1)‖ < 1 ∧ w / (1 - w) ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h1 : ‖w‖ < 1 := calc
    ‖w‖ = ‖(w - 1 / 4) + 1 / 4‖ := by congr 1; ring
    _ ≤ ‖w - 1 / 4‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
    _ < 1 := by norm_num at *; linarith
  have hre_lb : 1 / 8 < w.re := by
    have h := lt_of_le_of_lt (neg_le_abs _) (lt_of_le_of_lt (Complex.abs_re_le_norm _) hw)
    rw [Complex.sub_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num] at h; linarith
  have hre_ub : w.re < 1 / 2 := by
    have h := lt_of_le_of_lt (Complex.re_le_norm _) hw
    rw [Complex.sub_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num] at h; linarith
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at h1; exact lt_irrefl 1 h1
  have h1w : 0 < (1 - w).re := Complex.re_one_sub_pos_of_norm_lt_one h1
  have hslit : w / (1 - w) ∈ Complex.slitPlane := by
    refine Or.inl ?_; rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inl h1w)))
    have hnsq : Complex.normSq (w - 1 / 4) < (1 / 8) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (w - 1 / 4)]) hw
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num,
      sub_zero, ← sq, Complex.one_re, Complex.one_im, zero_sub] at hnsq ⊢
    nlinarith
  exact ⟨hre_lb, hre_ub, h1, h1w, (Complex.norm_div_sub_one_lt_one_iff hw1).mpr hre_ub, hslit⟩

private lemma analyticAt_zpow_of_ne_zero (r : ℤ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (fun u : ℂ ↦ u ^ r) w :=
  (differentiableOn_zpow r ({0}ᶜ : Set ℂ) (Or.inl (by simp))).analyticOnNhd
    isOpen_compl_singleton w (by simpa using hw)

private lemma analyticOnNhd_one_sub_cpow_ball (α : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - w) ^ α) (Metric.ball 0 1) := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
    (Complex.slitPlane_one_sub_of_norm_lt_one hw)

private lemma analyticOnNhd_cpow_mul_one_sub_mul_hg_slit (r α a b c : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ r * (1 - w) ^ α * ordinaryHypergeometric a b c w)
      (Complex.slitPlane ∩ Metric.ball 0 1) := fun w ⟨hw_slit, hw_ball⟩ ↦
  ((analyticAt_id.cpow analyticAt_const hw_slit).mul
    (analyticOnNhd_one_sub_cpow_ball α w hw_ball)).mul
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c w hw_ball)

private lemma analyticOnNhd_generalized_div_sub_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ generalized a b (w / (w - 1)))
      (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1 / 2}) := fun w ⟨hw_ball, hw_re⟩ ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw_ball
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw_ball; exact lt_irrefl 1 hw_ball
  exact AnalyticAt.comp (g := generalized a b)
    (analyticOnNhd_generalized_ball_of_le hpq a hb (w / (w - 1))
      (by simpa [Metric.mem_ball, dist_zero_right] using
        (Complex.norm_div_sub_one_lt_one_iff hw1).mpr hw_re))
    (analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))

private lemma analyticContinue_from_ball_quarter {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (h14 : (1 / 4 : ℂ) ∈ U) (hball : ∀ w ∈ Metric.ball (1 / 4 : ℂ) (1 / 8), f w = g w) :
    ∀ z ∈ U, f z = g z :=
  fun _ hz ↦ hf.eqOn_of_preconnected_of_eventuallyEq hg hU h14
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (1 / 4 : ℂ) (1 / 8),
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)), hball⟩) hz

private lemma pfaff_ball_analyticContinue (n r : ℕ) (α A B C K β A' B' C' : ℂ)
    (hball : ∀ w ∈ Metric.ball (1 / 4 : ℂ) (1 / 8),
      iteratedDeriv n (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
        ordinaryHypergeometric A B C u) w =
      K * (1 - w) ^ β * ordinaryHypergeometric A' B' C' w) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
      ordinaryHypergeometric A B C u) z = K * (1 - z) ^ β * ordinaryHypergeometric A' B' C' z := by
  have hLHS : AnalyticOnNhd ℂ (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
      ordinaryHypergeometric A B C u) (Metric.ball 0 1) := fun w hw ↦ by
    rw [show (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α * ordinaryHypergeometric A B C u) =
        fun u : ℂ ↦ u ^ r * (1 - u) ^ α * ordinaryHypergeometric A B C u from
      funext fun u ↦ by rw [Complex.cpow_natCast]]
    exact ((analyticAt_id.pow r).mul (analyticOnNhd_one_sub_cpow_ball α w hw)).mul
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ A B C w hw)
  have hRHS : AnalyticOnNhd ℂ (fun w : ℂ ↦ K * (1 - w) ^ β *
      ordinaryHypergeometric A' B' C' w) (Metric.ball 0 1) := fun w hw ↦
    (analyticAt_const.mul (analyticOnNhd_one_sub_cpow_ball β w hw)).mul
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ A' B' C' w hw)
  exact analyticContinue_from_ball_quarter
    (by rw [iteratedDeriv_eq_iterate]; exact hLHS.iterated_deriv n)
    hRHS (convex_ball (0 : ℂ) 1).isPreconnected
    (by simpa using (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)) hball z (by simpa using hz)

private lemma pfaff_punctured_ball_analyticContinue (n : ℕ) (r : ℤ) (hr : r < 0)
    (α A B C K β A' B' C' D₃ E₃ : ℂ)
    (hball : ∀ w ∈ Metric.ball (1 / 4 : ℂ) (1 / 8),
      iteratedDeriv n (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
        ordinaryHypergeometric A B C u) w =
      K * (1 - w) ^ β * ordinaryHypergeometric A' B' C' w +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * w ^ ((r : ℂ) - n) *
          (1 - w) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, 1, D₃] ![(r : ℂ) - n + 1, E₃] (w / (w - 1)))
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
      ordinaryHypergeometric A B C u) z =
      K * (1 - z) ^ β * ordinaryHypergeometric A' B' C' z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          (1 - z) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, 1, D₃] ![(r : ℂ) - n + 1, E₃] (z / (z - 1)) := by
  have hLHS : AnalyticOnNhd ℂ (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α *
      ordinaryHypergeometric A B C u) (Metric.ball 0 1 \ {0}) := fun w ⟨hw_ball, hw0⟩ ↦ by
    rw [show (fun u : ℂ ↦ u ^ (r : ℂ) * (1 - u) ^ α * ordinaryHypergeometric A B C u) =
        fun u : ℂ ↦ u ^ r * (1 - u) ^ α * ordinaryHypergeometric A B C u from
      funext fun u ↦ by rw [Complex.cpow_intCast]]
    exact ((analyticAt_zpow_of_ne_zero r hw0).mul (analyticOnNhd_one_sub_cpow_ball α w hw_ball)).mul
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ A B C w hw_ball)
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ K * (1 - w) ^ β * ordinaryHypergeometric A' B' C' w +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * w ^ ((r : ℂ) - n) *
          (1 - w) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, 1, D₃] ![(r : ℂ) - n + 1, E₃] (w / (w - 1)))
      (Metric.ball 0 1 \ {0}) := fun w ⟨hw_ball, hw0⟩ ↦ by
    have hzpow : AnalyticAt ℂ (fun u : ℂ ↦ u ^ ((r : ℂ) - n)) w := by
      rw [show (fun u : ℂ ↦ u ^ ((r : ℂ) - n)) = fun u : ℂ ↦ u ^ (r - (n : ℤ)) from
        funext fun u ↦ by rw [← Complex.cpow_intCast]; push_cast; rfl]
      exact analyticAt_zpow_of_ne_zero (r - (n : ℤ)) hw0
    have hha : (![(r : ℂ) + 1, 1, D₃] : Fin 3 → ℂ) 0 = -((-r - 1).toNat : ℂ) := by
      simp only [Matrix.cons_val_zero]; exact_mod_cast (by omega : r + 1 = -((-r - 1).toNat : ℤ))
    have hw1 : w ≠ 1 := fun h ↦ by subst h; norm_num at hw_ball
    have h3F2 : AnalyticAt ℂ
        (fun u : ℂ ↦ generalized ![(r : ℂ) + 1, 1, D₃] ![(r : ℂ) - n + 1, E₃] (u / (u - 1)))
        w :=
      AnalyticAt.comp (g := generalized ![(r : ℂ) + 1, 1, D₃] ![(r : ℂ) - n + 1, E₃])
        (f := fun u : ℂ ↦ u / (u - 1))
        (analyticOnNhd_generalized_of_neg_natCast ![(r : ℂ) - n + 1, E₃] hha
          (w / (w - 1)) (Set.mem_univ _))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))
    exact ((analyticAt_const.mul (analyticOnNhd_one_sub_cpow_ball β w hw_ball)).mul
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ A' B' C' w hw_ball)).add
      (((analyticAt_const.mul hzpow).mul
        (analyticOnNhd_one_sub_cpow_ball (-(r : ℂ) - 1) w hw_ball)).mul h3F2)
  exact analyticContinue_from_ball_quarter
    (by rw [iteratedDeriv_eq_iterate]; exact hLHS.iterated_deriv n)
    hRHS isPreconnected_ball_diff_zero
    ⟨by simpa using (by norm_num : ‖(1 / 4 : ℂ)‖ < 1), by norm_num⟩
    hball z ⟨by simpa using hz, hz0⟩

/-! ### 1. Kummer-Type `{}_2F_1` Transformations and Halphen's Iterated Derivative Identity -/

/-- Euler transformation on the open unit disk:
`₂F₁(a, b; c; z) = (1 - z)^(c - a - b) ₂F₁(c - a, c - b; c; z)`. -/
theorem gauss_euler_transform (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z :=
  Complex.ordinaryHypergeometric_euler_transform a b hc hz

/-- Multiplied-through Euler transformation on the open unit disk:
`(1 - z)^(a + b - c) ₂F₁(a, b; c; z) = ₂F₁(c - a, c - b; c; z)`. -/
theorem gauss_euler_transform_mul (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (1 - z) ^ (a + b - c) * ordinaryHypergeometric a b c z =
      ordinaryHypergeometric (c - a) (c - b) c z := by
  have h1z := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hz)
  rw [gauss_euler_transform a b c hc hz, ← mul_assoc, ← Complex.cpow_add _ _ h1z,
    show (a + b - c) + (c - a - b) = 0 by ring, Complex.cpow_zero, one_mul]

/-- Pfaff transformation on `{z | ‖z‖ < 1 ∧ ‖z / (z - 1)‖ < 1}`:
`₂F₁(a, b; c; z) = (1 - z)^(-a) ₂F₁(a, c - b; c; z / (z - 1))`. -/
theorem gauss_pfaff_transform (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1)
    (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) :=
  Complex.ordinaryHypergeometric_pfaff_transform a b hc hz hz'

private lemma gauss_pfaff_transform_mul (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    (1 - z) ^ a * ordinaryHypergeometric a b c z =
      ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have h1z := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hz)
  rw [gauss_pfaff_transform a b c hc hz hz', ← mul_assoc, ← Complex.cpow_add _ _ h1z,
    add_neg_cancel, Complex.cpow_zero, one_mul]

private lemma halphen_step_comb (m : ℤ) (k : ℕ) (H : ℂ → ℂ) (z t : ℂ) :
    let A : ℕ → ℂ := fun j ↦ (k.choose j : ℂ) * (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
      ((m : ℂ) - k - j) * (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - j) * iteratedDeriv j H t
    let B : ℕ → ℂ := fun j ↦ (k.choose j : ℂ) * (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
      (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) * iteratedDeriv (j + 1) H t
    let R : ℕ → ℂ := fun j ↦ ((k + 1).choose j : ℂ) *
      (descPochhammer ℂ (k + 1 - j)).eval ((m : ℂ) - j) *
      (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - j) * iteratedDeriv j H t
    ∑ j ∈ range (k + 1), A j + ∑ j ∈ range (k + 1), B j = ∑ j ∈ range (k + 2), R j := by
  intro A B R
  rw [sum_range_succ', sum_range_succ B k, sum_range_succ R (k + 1), sum_range_succ' R k]
  have hA0 : A 0 = R 0 := by dsimp only [A, R]; simp [descPochhammer_succ_eval]
  have hBk : B k = R (k + 1) := by dsimp only [B, R]; simp [Nat.choose_self]
  have hmid : ∑ j ∈ range k, A (j + 1) + ∑ j ∈ range k, B j = ∑ j ∈ range k, R (j + 1) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := mem_range.mp hj
    dsimp only [A, B, R]
    have hdp_R : (descPochhammer ℂ (k + 1 - (j + 1))).eval ((m : ℂ) - ((j + 1 : ℕ) : ℂ)) =
        (descPochhammer ℂ (k - (j + 1))).eval ((m : ℂ) - ((j + 1 : ℕ) : ℂ)) * ((m : ℂ) - k) := by
      rw [show k + 1 - (j + 1) = (k - (j + 1)) + 1 by omega, descPochhammer_succ_eval,
        Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
    have hdp_B : (descPochhammer ℂ (k - j)).eval ((m : ℂ) - (j : ℂ)) = ((m : ℂ) - j) *
        (descPochhammer ℂ (k - (j + 1))).eval ((m : ℂ) - ((j + 1 : ℕ) : ℂ)) := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, descPochhammer_succ_left, eval_mul, eval_X,
        Polynomial.eval_comp, eval_sub, eval_X, eval_one]
      congr 2; push_cast; ring
    have hch_abs : (k.choose (j + 1) : ℂ) * ((j : ℂ) + 1) = (k.choose j : ℂ) * ((k : ℂ) - j) := by
      have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq k j)
      push_cast [Nat.cast_sub (by omega : j ≤ k)] at h; exact h
    have hch_pas : ((k + 1).choose (j + 1) : ℂ) =
        (k.choose j : ℂ) + (k.choose (j + 1) : ℂ) := by exact_mod_cast Nat.choose_succ_succ k j
    rw [hdp_R, hdp_B, hch_pas]; push_cast
    linear_combination -(descPochhammer ℂ (k - (j + 1))).eval ((m : ℂ) - ((j : ℂ) + 1)) *
      (1 - z) ^ (m - ((k : ℤ) + 1) - ((j : ℤ) + 1)) * iteratedDeriv (j + 1) H t * hch_abs
  rw [hA0, hBk, ← hmid]; ring

/-- **Auxiliary Halphen differentiation identity**: expansion of
`d^k/dz^k [(1 - z)^m H(z / (z - 1))]`. -/
theorem halphen_iteratedDeriv_aux (m : ℤ) (k : ℕ) (H : ℂ → ℂ) {z : ℂ} (hz1 : z ≠ 1)
    (hH : AnalyticAt ℂ H (z / (z - 1))) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ m * H (w / (w - 1))) z =
      (-1 : ℂ) ^ k * ∑ j ∈ range (k + 1), (k.choose j : ℂ) *
        (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
        (1 - z) ^ (m - (k : ℤ) - j) * iteratedDeriv j H (z / (z - 1)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    let t : ℂ → ℂ := fun w ↦ w / (w - 1)
    have hev_eq : iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ m * H (t w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ k * ∑ j ∈ range (k + 1), (k.choose j : ℂ) *
          (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
          (1 - w) ^ (m - (k : ℤ) - j) * iteratedDeriv j H (t w) := by
      have hcont : ContinuousAt t z :=
        continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz1)
      filter_upwards [isOpen_ne.mem_nhds hz1, hcont.eventually hH.eventually_analyticAt]
        with w hw1 hwH
      exact ih hw1 hwH
    rw [iteratedDeriv_succ, hev_eq.deriv_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have ht_deriv : HasDerivAt t (-(1 - z) ^ (-2 : ℤ)) z := by
      refine ((hasDerivAt_id z).fun_div ((hasDerivAt_id z).sub_const 1)
        (sub_ne_zero.mpr hz1)).congr_deriv ?_
      rw [zpow_neg, zpow_two]; dsimp only [id]; field_simp [sub_ne_zero.mpr hz1, h1z]; ring
    have hterm_deriv : ∀ j ∈ range (k + 1),
        HasDerivAt (fun w : ℂ ↦ (k.choose j : ℂ) *
            (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
            (1 - w) ^ (m - (k : ℤ) - j) * iteratedDeriv j H (t w))
          (-((k.choose j : ℂ) * (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
              ((m : ℂ) - k - j) * (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - j) *
              iteratedDeriv j H (t z) +
            (k.choose j : ℂ) * (descPochhammer ℂ (k - j)).eval ((m : ℂ) - j) *
              (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) *
              iteratedDeriv (j + 1) H (t z))) z := by
      intro j _
      have hpow_d := ((hasDerivAt_zpow (m - (k : ℤ) - j) (1 - z) (Or.inl h1z)).comp z
        (by simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z))).congr_deriv
        (show (((m - (k : ℤ) - j : ℤ) : ℂ) * (1 - z) ^ (m - (k : ℤ) - j - 1)) * (-1) =
          -((m : ℂ) - k - j) * (1 - z) ^ (m - (k : ℤ) - j - 1) by push_cast; ring)
      have hHj : AnalyticAt ℂ (iteratedDeriv j H) (t z) := by
        rw [iteratedDeriv_eq_iterate]; exact hH.iterated_deriv j
      have hdH : HasDerivAt (iteratedDeriv j H) (iteratedDeriv (j + 1) H (t z)) (t z) := by
        rw [iteratedDeriv_succ]; exact hHj.differentiableAt.hasDerivAt
      have hexp1 : m - (k : ℤ) - j - 1 = m - ((k + 1 : ℕ) : ℤ) - j := by push_cast; omega
      have hexp2 : (1 - z) ^ (m - (k : ℤ) - j) * (1 - z) ^ (-2 : ℤ) =
          (1 - z) ^ (m - ((k + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) := by
        rw [← zpow_add₀ h1z]; congr 1; push_cast; omega
      refine ((hpow_d.const_mul _).fun_mul (hdH.comp z ht_deriv)).congr_deriv ?_
      dsimp only [Function.comp_apply]; rw [← hexp1, ← hexp2]; ring
    rw [((HasDerivAt.fun_sum hterm_deriv).const_mul ((-1 : ℂ) ^ k)).deriv, pow_succ]
    conv_lhs => simp only [sum_neg_distrib, mul_neg]
    rw [show (-1 : ℂ) ^ k * -1 = -((-1 : ℂ) ^ k) by ring, neg_mul, neg_inj, sum_add_distrib,
      halphen_step_comb m k H z (t z)]

/-- Halphen's iterated derivative identity for analytic `H` at `z / (z - 1)` (`z ≠ 1`):
`(d^n/dz^n) [(1 - z)^(n - 1) H(z / (z - 1))] = (-1)^n (1 - z)^(-n - 1) H^(n)(z / (z - 1))`. -/
theorem halphen_iteratedDeriv (n : ℕ) (H : ℂ → ℂ) {z : ℂ} (hz1 : z ≠ 1)
    (hH : AnalyticAt ℂ H (z / (z - 1))) :
    iteratedDeriv n (fun w : ℂ ↦ (1 - w) ^ ((n : ℤ) - 1) * H (w / (w - 1))) z =
      (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) * iteratedDeriv n H (z / (z - 1)) := by
  rw [halphen_iteratedDeriv_aux ((n : ℤ) - 1) n H hz1 hH, sum_range_succ]
  have hvanish : ∑ j ∈ range n, (n.choose j : ℂ) *
      (descPochhammer ℂ (n - j)).eval ((((n : ℤ) - 1 : ℤ) : ℂ) - j) *
      (1 - z) ^ (((n : ℤ) - 1) - (n : ℤ) - j) * iteratedDeriv j H (z / (z - 1)) = 0 :=
    sum_eq_zero fun j hj ↦ by
      have hjn := mem_range.mp hj
      rw [show ((((n : ℤ) - 1 : ℤ) : ℂ) - j) = ((n - j - 1 : ℕ) : ℂ) by
          exact_mod_cast (by omega : (n : ℤ) - 1 - j = ((n - j - 1 : ℕ) : ℤ)),
        descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, zero_mul,
        zero_mul]
  rw [hvanish, zero_add, show ((n : ℤ) - 1) - (n : ℤ) - (n : ℤ) = -(n : ℤ) - 1 by omega]
  simp [mul_assoc]

/-! ### 2. Corollary 2 from Euler `\eqref{K2}` (`\eqref{Co2-1}`, `\eqref{Co2-3}`, `\eqref{Co2-4}`,
`\eqref{Co2-6}`, `\eqref{Co2-8}`) -/

private lemma iteratedDeriv_euler_integrand_eq (n : ℕ) (r a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      iteratedDeriv n (fun w : ℂ ↦ w ^ r * generalized ![c - a, c - b] ![c] w) z := by
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  rw [mul_assoc, gauss_euler_transform_mul a b c hc (mem_ball_zero_iff.mp hw),
    generalized_two_one_eq]

/-- Euler-transformed `{}_2F_1` differentiation identity for `r ∉ ℤ_{< n}` on
`Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_branch1 (n : ℕ) (r a b c : ℂ) (hr : ∀ k : ℤ, k < n → r ≠ k)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (r - n + 1) * z ^ (r - n) *
        generalized ![r + 1, c - a, c - b] ![r - n + 1, c] z := by
  rw [iteratedDeriv_euler_integrand_eq n r a b c hc hz,
    generalizedDeriv_branch1 n r hr ![c - a, c - b] (nonResonantLower_singleton c hc)
      hz_slit (Or.inr (Or.inl ⟨by decide, hz⟩)), cons2, cons1]

/-- Euler-transformed `{}_2F_1` differentiation identity for `0 ≤ r ≤ n` on `‖z‖ < 1`. -/
theorem gaussDeriv_euler_branch2 (n r : ℕ) (hrn : r ≤ n) (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      ((n ! : ℂ) / ((n - r)! : ℂ)) *
        ((ascPochhammer ℂ (n - r)).eval (c - a) * (ascPochhammer ℂ (n - r)).eval (c - b) /
          (ascPochhammer ℂ (n - r)).eval c) *
        generalized ![(n : ℂ) + 1, c - a + ((n - r : ℕ) : ℂ), c - b + ((n - r : ℕ) : ℂ)]
          ![((n - r : ℕ) : ℂ) + 1, c + ((n - r : ℕ) : ℂ)] z := by
  rw [iteratedDeriv_euler_integrand_eq n (r : ℂ) a b c hc hz,
    generalizedDeriv_branch2 n r hrn ![c - a, c - b] (nonResonantLower_singleton c hc) z
      (Or.inr (Or.inl ⟨by decide, hz⟩)), Fin.prod_univ_two, Fin.prod_univ_one,
    cons_add2, cons_add1]; rfl

/-- Euler-transformed `{}_2F_1` differentiation identity for `r ∈ ℤ_{< 0}` on `0 < ‖z‖ < 1`. -/
theorem gaussDeriv_euler_branch3 (n : ℕ) (r : ℤ) (hr : r < 0) (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, c - a, c - b] ![(r : ℂ) - n + 1, c] z +
        ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
          ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) *
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - b) /
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ),
              c - b + (((n : ℤ) - r).toNat : ℂ)]
            ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] z := by
  rw [iteratedDeriv_euler_integrand_eq n (r : ℂ) a b c hc hz,
    generalizedDeriv_branch3 n r hr ![c - a, c - b] (nonResonantLower_singleton c hc) hz0
      (Or.inr (Or.inl ⟨by decide, hz⟩)), Fin.prod_univ_two, Fin.prod_univ_one,
    cons2, cons1, cons_add2, cons_add1]; rfl

/-- Overlap identity at `r = n`: the generic and nonnegative-integer branches of the
Euler-transformed `{}_2F_1` identity coincide identically. -/
theorem gaussDeriv_euler_overlap_eq (n : ℕ) (a b c z : ℂ) :
    (ascPochhammer ℂ n).eval ((n : ℂ) - n + 1) * z ^ ((n : ℂ) - n) *
        generalized ![(n : ℂ) + 1, c - a, c - b] ![(n : ℂ) - n + 1, c] z =
      ((n ! : ℂ) / ((n - n)! : ℂ)) *
        ((ascPochhammer ℂ (n - n)).eval (c - a) * (ascPochhammer ℂ (n - n)).eval (c - b) /
          (ascPochhammer ℂ (n - n)).eval c) *
        generalized ![(n : ℂ) + 1, c - a + ((n - n : ℕ) : ℂ), c - b + ((n - n : ℕ) : ℂ)]
          ![((n - n : ℕ) : ℂ) + 1, c + ((n - n : ℕ) : ℂ)] z := by
  simp [show (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) by simp]

/-- Unified integer-exponent Euler-transformed `{}_2F_1` differentiation identity on
`Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_of_int (n : ℕ) (r : ℤ) (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      if (n : ℤ) ≤ r then
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, c - a, c - b] ![(r : ℂ) - n + 1, c] z
      else if 0 ≤ r then
        ((n ! : ℂ) / ((n - r.toNat)! : ℂ)) *
          ((ascPochhammer ℂ (n - r.toNat)).eval (c - a) *
            (ascPochhammer ℂ (n - r.toNat)).eval (c - b) /
            (ascPochhammer ℂ (n - r.toNat)).eval c) *
          generalized ![(n : ℂ) + 1, c - a + ((n - r.toNat : ℕ) : ℂ),
              c - b + ((n - r.toNat : ℕ) : ℂ)]
            ![((n - r.toNat : ℕ) : ℂ) + 1, c + ((n - r.toNat : ℕ) : ℂ)] z
      else
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
            generalized ![(r : ℂ) + 1, c - a, c - b] ![(r : ℂ) - n + 1, c] z +
          ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
            ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) *
              (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - b) /
              (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
            generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ),
                c - b + (((n : ℤ) - r).toNat : ℂ)]
              ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] z := by
  by_cases hn : (n : ℤ) ≤ r
  · simp only [hn, ↓reduceIte]
    refine gaussDeriv_euler_branch1 n (r : ℂ) a b c (fun k hkn h ↦ ?_) hc hz_slit hz
    have hrk : r = k := by exact_mod_cast congrArg Complex.re h
    omega
  · simp only [hn, ↓reduceIte]
    by_cases h0 : 0 ≤ r
    · simp only [h0, ↓reduceIte]
      rw [show (r : ℂ) = ((r.toNat : ℕ) : ℂ) from by exact_mod_cast (by omega : r = r.toNat)]
      exact gaussDeriv_euler_branch2 n r.toNat (by omega) a b c hc hz
    · simp only [h0, ↓reduceIte]
      exact gaussDeriv_euler_branch3 n r (by omega) a b c hc (Complex.slitPlane_ne_zero hz_slit) hz

/-- Euler-transformed upper-parameter `{}_2F_1` differentiation identity on
`Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_upper (n : ℕ) (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - a + n - 1) * (1 - w) ^ (a + b - c) *
          ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (c - a) * z ^ (c - a - 1) *
        (1 - z) ^ (a + b - c - n) * ordinaryHypergeometric (a - n) b c z := by
  rw [iteratedDeriv_euler_integrand_eq n (c - a + n - 1) a b c hc hz, ← cons1,
    generalizedDeriv_upper n (c - a) ![c - b] (nonResonantLower_singleton c hc) hz_slit
      (Or.inr (Or.inl ⟨by decide, hz⟩)),
    cons1, show c - a + n = c - (a - n) by ring, generalized_two_one_eq,
    ← gauss_euler_transform_mul (a - n) b c hc hz, show (a - n) + b - c = a + b - c - n by ring]
  ring

/-- Euler-transformed upper-parameter `{}_2F_1` differentiation identity for terminating
exponent `c - a = -(m : ℂ)` on `0 < ‖z‖ < 1`. -/
theorem gaussDeriv_euler_upper_of_neg_natCast (n m : ℕ) (a b c : ℂ) (hca : c - a = -(m : ℂ))
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - a + n - 1) * (1 - w) ^ (a + b - c) *
          ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (c - a) * z ^ (c - a - 1) *
        (1 - z) ^ (a + b - c - n) * ordinaryHypergeometric (a - n) b c z := by
  rw [iteratedDeriv_euler_integrand_eq n (c - a + n - 1) a b c hc hz, ← cons1, hca,
    generalizedDeriv_upper_of_neg_natCast n m ![c - b] (nonResonantLower_singleton c hc) hz0,
    cons1, ← hca, show c - a + n = c - (a - n) by ring, generalized_two_one_eq,
    ← gauss_euler_transform_mul (a - n) b c hc hz, show (a - n) + b - c = a + b - c - n by ring]
  ring

/-- Plain `n`-th derivative of `(1 - z)^{a + b - c} {}_2F_1(a, b; c; z)` on `‖z‖ < 1`. -/
theorem gaussDeriv_euler_plain (n : ℕ) (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    iteratedDeriv n (fun w : ℂ ↦ (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      ((ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) /
        (ascPochhammer ℂ n).eval c) *
        (1 - z) ^ (a + b - c - n) * ordinaryHypergeometric a b (c + n) z := by
  have ha : (fun i : Fin 2 ↦ ![c - a, c - b] i + (n : ℂ)) = ![(c + n) - a, (c + n) - b] := by
    funext i; fin_cases i <;> simp <;> ring
  rw [show (fun w : ℂ ↦ (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) =
      fun w : ℂ ↦ w ^ (0 : ℂ) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w by
        ext w; simp,
    iteratedDeriv_euler_integrand_eq n 0 a b c hc hz,
    show (fun w : ℂ ↦ w ^ (0 : ℂ) * generalized ![c - a, c - b] ![c] w) =
      generalized ![c - a, c - b] ![c] by ext w; simp,
    generalizedDeriv_plain n ![c - a, c - b] (nonResonantLower_singleton c hc) z
      (Or.inr (Or.inl ⟨by decide, hz⟩)),
    Fin.prod_univ_two, Fin.prod_univ_one, ha, map_add1, generalized_two_one_eq,
    ← gauss_euler_transform_mul a b (c + n) (nonResonantLower_shift_nat hc n) hz,
    show a + b - (c + n) = a + b - c - n by ring]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Euler-transformed lower-parameter `{}_2F_1` differentiation identity in the generic
regime `c ∉ ℤ_{< n + 1}` on `Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_lower_generic (n : ℕ) (a b c : ℂ)
    (hc : ∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) *
        (1 - z) ^ (a + b - c - n) * ordinaryHypergeometric (a - n) (b - n) (c - n) z := by
  have hc_nr : ∀ k : ℕ, c + k ≠ 0 := fun k hk ↦
    hc (-(k : ℤ)) (by omega) (by push_cast; linear_combination hk)
  rw [iteratedDeriv_euler_integrand_eq n (c - 1) a b c hc_nr hz,
    show (fun w : ℂ ↦ w ^ (c - 1) * generalized ![c - a, c - b] ![c] w) =
      fun w : ℂ ↦ w ^ (c - 1) * ordinaryHypergeometric (c - a) (c - b) c w by
        ext w; rw [generalized_two_one_eq],
    gaussDeriv_lower_old n (c - a) (c - b) c hc hz_slit (Or.inl hz),
    show c - a = (c - n) - (a - n) by ring, show c - b = (c - n) - (b - n) by ring,
    ← gauss_euler_transform_mul (a - n) (b - n) (c - n) (nonResonantLower_sub_nat n hc) hz,
    show (a - n) + (b - n) - (c - n) = a + b - c - n by ring]
  ring

/-- Euler-transformed lower-parameter `{}_2F_1` differentiation identity in the exceptional
regime `c = 1, 2, ..., n + 1` on `‖z‖ < 1`. -/
theorem gaussDeriv_euler_lower_exceptional (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n + 1) (a b : ℂ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * (1 - w) ^ (a + b - (c : ℂ)) *
          ordinaryHypergeometric a b (c : ℂ) w) z =
      ((ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - a) *
        (ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - b) /
        bilateralPochhammer (c : ℂ) ((n : ℤ) - 2 * c + 2)) *
        (1 - z) ^ (a + b - (c : ℂ) - n) *
        ordinaryHypergeometric (a - c + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ) z := by
  rw [iteratedDeriv_euler_integrand_eq n ((c : ℂ) - 1) a b (c : ℂ)
      (nonResonantLower_natCast_pos hc1) hz,
    show (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * generalized ![(c : ℂ) - a, (c : ℂ) - b] ![(c : ℂ)] w) =
      fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * ordinaryHypergeometric (c - a) (c - b) c w by
        ext w; rw [generalized_two_one_eq],
    gaussDeriv_lower_exceptional n c hc1 hcn ((c : ℂ) - a) ((c : ℂ) - b) z (Or.inl hz),
    show (c : ℂ) - a + ((n + 1 - c : ℕ) : ℂ) = ((n + 2 - c : ℕ) : ℂ) - (a - c + 1) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    show (c : ℂ) - b + ((n + 1 - c : ℕ) : ℂ) = ((n + 2 - c : ℕ) : ℂ) - (b - c + 1) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    ← gauss_euler_transform_mul (a - c + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ)
      (nonResonantLower_natCast_pos (by omega)) hz,
    show (a - c + 1) + (b - c + 1) - ((n + 2 - c : ℕ) : ℂ) = a + b - (c : ℂ) - n by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show bilateralPochhammer (c : ℂ) ((n : ℤ) - 2 * c + 2) =
        ((n + 1 - c)! : ℂ) / ((c - 1)! : ℂ) by
      rw [bilateralPochhammer_pos_nat_eq_factorial_div hc1 (by omega),
        show ((c : ℤ) + ((n : ℤ) - 2 * c + 2)).toNat - 1 = n + 1 - c by omega],
    show (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ) = (n ! : ℂ) / ((c - 1)! : ℂ) by
      simpa [show ((c : ℤ) + ((n + 1 - c : ℕ) : ℤ)).toNat - 1 = n by omega] using
        bilateralPochhammer_pos_nat_eq_factorial_div hc1 (k := ((n + 1 - c : ℕ) : ℤ)) (by omega)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - 1)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - c))]

/-- Overlap identity at `c = n + 1`: the generic and exceptional branches of the
Euler-transformed lower-parameter `{}_2F_1` identity coincide identically. -/
theorem gaussDeriv_euler_lower_overlap_eq (n : ℕ) (a b z : ℂ) :
    (ascPochhammer ℂ n).eval (((n + 1 : ℕ) : ℂ) - n) * z ^ (((n + 1 : ℕ) : ℂ) - n - 1) *
        (1 - z) ^ (a + b - ((n + 1 : ℕ) : ℂ) - n) *
        ordinaryHypergeometric (a - n) (b - n) (((n + 1 : ℕ) : ℂ) - n) z =
      ((ascPochhammer ℂ (n + 1 - (n + 1))).eval (((n + 1 : ℕ) : ℂ) - a) *
        (ascPochhammer ℂ (n + 1 - (n + 1))).eval (((n + 1 : ℕ) : ℂ) - b) /
        bilateralPochhammer ((n + 1 : ℕ) : ℂ) ((n : ℤ) - 2 * (n + 1 : ℕ) + 2)) *
        (1 - z) ^ (a + b - ((n + 1 : ℕ) : ℂ) - n) *
        ordinaryHypergeometric (a - ((n + 1 : ℕ) : ℂ) + 1) (b - ((n + 1 : ℕ) : ℂ) + 1)
          ((n + 2 - (n + 1) : ℕ) : ℂ) z := by
  have hbp : bilateralPochhammer ((n + 1 : ℕ) : ℂ) ((n : ℤ) - 2 * (n + 1 : ℕ) + 2) =
      ((0 : ℕ)! : ℂ) / (n ! : ℂ) := by
    rw [bilateralPochhammer_pos_nat_eq_factorial_div (by omega) (by omega),
      show (((n + 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * (n + 1 : ℕ) + 2)).toNat - 1 = 0 by omega,
      show n + 1 - 1 = n by omega]
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  rw [hbp, show n + 2 - (n + 1) = 1 by omega, show n + 1 - (n + 1) = 0 by omega,
    show (((n + 1 : ℕ) : ℂ) - n) = 1 by push_cast; ring, hpoch1]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, Complex.cpow_zero, mul_one,
    ascPochhammer_zero, eval_one, Nat.factorial_zero, one_div, div_inv_eq_mul, one_mul]
  rw [show a - ((n : ℂ) + 1) + 1 = a - n by ring, show b - ((n : ℂ) + 1) + 1 = b - n by ring]

/-- Combined two-branch Euler-transformed lower-parameter `{}_2F_1` differentiation identity on
`Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_lower (n : ℕ) (a b c : ℂ) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1) :
    ((∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) →
      iteratedDeriv n
          (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
        (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) *
          (1 - z) ^ (a + b - c - n) * ordinaryHypergeometric (a - n) (b - n) (c - n) z) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → c = (k : ℂ) →
      iteratedDeriv n
          (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (a + b - c) * ordinaryHypergeometric a b c w) z =
        ((ascPochhammer ℂ (n + 1 - k)).eval (c - a) *
          (ascPochhammer ℂ (n + 1 - k)).eval (c - b) /
          bilateralPochhammer c ((n : ℤ) - 2 * k + 2)) *
          (1 - z) ^ (a + b - c - n) *
          ordinaryHypergeometric (a - k + 1) (b - k + 1) ((n + 2 - k : ℕ) : ℂ) z) :=
  ⟨fun hc ↦ gaussDeriv_euler_lower_generic n a b c hc hz_slit hz,
    fun k hk1 hkn hck ↦ by subst hck; exact gaussDeriv_euler_lower_exceptional n k hk1 hkn a b hz⟩

/-- Piecewise positive-integer Euler-transformed lower-parameter `{}_2F_1` differentiation
identity for `1 ≤ c` on `Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_euler_lower_of_nat (n c : ℕ) (hc1 : 1 ≤ c) (a b : ℂ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * (1 - w) ^ (a + b - (c : ℂ)) *
          ordinaryHypergeometric a b (c : ℂ) w) z =
      if c ≤ n + 1 then
        ((ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - a) *
          (ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - b) /
          bilateralPochhammer (c : ℂ) ((n : ℤ) - 2 * c + 2)) *
          (1 - z) ^ (a + b - (c : ℂ) - n) *
          ordinaryHypergeometric (a - c + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ) z
      else
        (ascPochhammer ℂ n).eval ((c : ℂ) - n) * z ^ ((c : ℂ) - n - 1) *
          (1 - z) ^ (a + b - (c : ℂ) - n) *
          ordinaryHypergeometric (a - n) (b - n) ((c : ℂ) - n) z := by
  by_cases hcn : c ≤ n + 1
  · simp only [hcn, ↓reduceIte]; exact gaussDeriv_euler_lower_exceptional n c hc1 hcn a b hz
  · simp only [hcn, ↓reduceIte]
    refine gaussDeriv_euler_lower_generic n a b (c : ℂ) (fun k hk heq ↦ ?_) hz_slit hz
    have hck : (c : ℤ) = k := by exact_mod_cast congrArg Complex.re heq
    omega

private lemma iteratedDeriv_euler_diff_one_eq (n : ℕ) (r a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a - 1) * ordinaryHypergeometric a (c - 1) c w) z =
      iteratedDeriv n (fun w : ℂ ↦ w ^ r * generalized (Fin.cons (1 : ℂ) ![c - a]) ![c] w) z := by
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  rw [mul_assoc, show (1 - w) ^ (a - 1) = (1 - w) ^ (a + (c - 1) - c) by congr 1; ring,
    gauss_euler_transform_mul a (c - 1) c hc (mem_ball_zero_iff.mp hw), show c - (c - 1) =
      1 by ring,
    ordinaryHypergeometric_symm, cons1, generalized_two_one_eq]

private lemma euler_diff_one_tail_eq (n d : ℕ) (r a c z : ℂ) (hdr : (d : ℂ) = n - r)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hz : ‖z‖ < 1) :
    (n ! : ℂ) *
        ((∏ i : Fin 1, (ascPochhammer ℂ d).eval (![c - a] i)) /
          (∏ j : Fin 1, (ascPochhammer ℂ d).eval (![c] j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i : Fin 1 ↦ ![c - a] i + (d : ℂ)))
          (fun j : Fin 1 ↦ ![c] j + (d : ℂ)) z =
      ((n ! : ℂ) * (ascPochhammer ℂ d).eval (c - a) / (ascPochhammer ℂ d).eval c) *
        (1 - z) ^ (a - n - 1) * ordinaryHypergeometric a (c - r - 1) (c + d) z := by
  rw [Fin.prod_univ_one, Fin.prod_univ_one, map_add1, cons1, map_add1,
    show (n : ℂ) + 1 = (c + d) - (c - r - 1) by rw [hdr]; ring,
    show c - a + d = (c + d) - a by ring, generalized_two_one_eq, ordinaryHypergeometric_symm,
    ← gauss_euler_transform_mul a (c - r - 1) (c + d) (nonResonantLower_shift_nat hc d) hz,
    show a + (c - r - 1) - (c + d) = a - n - 1 by rw [hdr]; ring]
  simp only [Matrix.cons_val_zero]; ring

/-- Euler-transformed unit-difference `{}_2F_1` differentiation identity for `r ≤ n` on
`‖z‖ < 1`. -/
theorem gaussDeriv_euler_diff_one_nonneg (n r : ℕ) (hrn : r ≤ n) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a - 1) *
          ordinaryHypergeometric a (c - 1) c w) z =
      ((n ! : ℂ) * (ascPochhammer ℂ (n - r)).eval (c - a) / (ascPochhammer ℂ (n - r)).eval c) *
        (1 - z) ^ (a - n - 1) * ordinaryHypergeometric a (c - r - 1) (c + ((n - r : ℕ) : ℂ)) z := by
  rw [iteratedDeriv_euler_diff_one_eq n (r : ℂ) a c hc hz,
    generalizedDeriv_one_nonneg n r hrn ![c - a] (nonResonantLower_singleton c hc) z
      (Or.inr (Or.inl ⟨by decide, hz⟩))]
  exact euler_diff_one_tail_eq n (n - r) r a c z (by rw [Nat.cast_sub hrn]) hc hz

/-- Euler-transformed unit-difference `{}_2F_1` differentiation identity for `r ∈ ℤ_{< 0}` on
`0 < ‖z‖ < 1`. -/
theorem gaussDeriv_euler_diff_one_neg (n : ℕ) (r : ℤ) (hr : r < 0) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a - 1) *
          ordinaryHypergeometric a (c - 1) c w) z =
      ((n ! : ℂ) * (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
          (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          (1 - z) ^ (a - n - 1) *
          ordinaryHypergeometric a (c - r - 1) (c + (((n : ℤ) - r).toNat : ℂ)) z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, 1, c - a] ![(r : ℂ) - n + 1, c] z := by
  have hdr : (((n : ℤ) - r).toNat : ℂ) = n - r := by
    exact_mod_cast (by omega : (((n : ℤ) - r).toNat : ℤ) = (n : ℤ) - r)
  rw [iteratedDeriv_euler_diff_one_eq n (r : ℂ) a c hc hz,
    generalizedDeriv_one_neg n r hr ![c - a] (nonResonantLower_singleton c hc) hz0
      (Or.inr (Or.inl ⟨by decide, hz⟩)),
    euler_diff_one_tail_eq n ((n : ℤ) - r).toNat r a c z hdr hc hz, cons1, cons2, cons1]

/-! ### 3. Corollary 2 from Pfaff `\eqref{K3}` (`\eqref{Co2-2}`, `\eqref{Co2-5}`, `\eqref{Co2-7}`,
`\eqref{Co2-9}`, `\eqref{Co2-10}`) -/

private lemma pfaff_integrand_rewrite (r a b c : ℂ) (n : ℕ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w / (w - 1)‖ < 1) :
    w ^ r * (1 - w) ^ (a + n - r - 1) * ordinaryHypergeometric a b c w =
      (1 - w) ^ ((n : ℤ) - 1) * (w ^ r * (1 - w) ^ (-r)) *
        ordinaryHypergeometric a (c - b) c (w / (w - 1)) := by
  have h1w := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hw)
  have hpow : (1 - w) ^ (a + n - r - 1) * (1 - w) ^ (-a) =
      (1 - w) ^ ((n : ℤ) - 1) * (1 - w) ^ (-r) := by
    rw [← Complex.cpow_add _ _ h1w, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ h1w]
    congr 1; push_cast; ring
  rw [mul_assoc, gauss_pfaff_transform a b c hc hw hw', ← mul_assoc ((1 - w) ^ _), hpow]; ring

private lemma pfaff_branch1_ball_quarter (n : ℕ) (r a b c : ℂ) (hr : ∀ k : ℤ, k < n → r ≠ k)
    (hc : ∀ k : ℕ, c + k ≠ 0) :
    ∀ z ∈ Metric.ball (1 / 4 : ℂ) (1 / 8),
      iteratedDeriv n
          (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + n - r - 1) * ordinaryHypergeometric a b c w) z =
        (ascPochhammer ℂ n).eval (r - n + 1) * z ^ (r - n) * (1 - z) ^ (-r - 1) *
          generalized ![r + 1, a, c - b] ![r - n + 1, c] (z / (z - 1)) := by
  intro z hz
  obtain ⟨hre_z, _, hz_ball, h1z_re, hz_div, hz_slit⟩ := ball_quarter_re_bounds hz
  let H : ℂ → ℂ := fun t ↦ (-t) ^ r * ordinaryHypergeometric a (c - b) c t
  let F : ℂ → ℂ := fun u ↦ u ^ r * ordinaryHypergeometric a (c - b) c (-u)
  have hev : (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + n - r - 1) *
        ordinaryHypergeometric a b c w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 - w) ^ ((n : ℤ) - 1) * H (w / (w - 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    obtain ⟨hw_re, _, hw_ball, h1w_re, hw_div, _⟩ := ball_quarter_re_bounds hw
    rw [pfaff_integrand_rewrite r a b c n hc hw_ball hw_div,
      ← cpow_div_of_re_pos (by linarith) h1w_re r,
      show w / (1 - w) = -(w / (w - 1)) by rw [← div_neg, neg_sub]]
    dsimp only [H]; ring
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz_ball; exact lt_irrefl 1 hz_ball
  have hu_slit : -(z / (z - 1)) ∈ Complex.slitPlane := by
    rw [show -(z / (z - 1)) = z / (1 - z) by rw [← div_neg, neg_sub]]; exact hz_slit
  have hH_ana : AnalyticAt ℂ H (z / (z - 1)) :=
    (analyticAt_id.neg.cpow analyticAt_const hu_slit).mul
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (c - b) c (z / (z - 1))
        (by simpa [Metric.mem_ball, dist_zero_right] using hz_div))
  rw [hev.iteratedDeriv_eq n, halphen_iteratedDeriv n H hz1 hH_ana,
    show H = fun t ↦ F (-t) from funext fun t ↦ by dsimp only [H, F]; rw [neg_neg],
    iteratedDeriv_comp_neg]
  have hcoeff : ∀ w : ℂ, ‖w‖ < 1 → HasSum
      (fun k : ℕ ↦ ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k) * w ^ k)
      (ordinaryHypergeometric a (c - b) c (-w)) := fun w hw ↦
    (hasSum_ordinaryHypergeometric a (c - b) c (by simpa using hw)).congr_fun fun k ↦ by
      rw [neg_eq_neg_one_mul w, mul_pow]; ring
  rw [Complex.iteratedDeriv_cpow_mul_powerSeries one_pos r n hcoeff hu_slit (by simpa using hz_div)]
  have hnr_r := nonResonantLower_of_not_int_lt hr
  have hrhs := hasSum_generalized_of_norm_lt_one (p := 3) (q := 2) (by decide)
    ![r + 1, a, c - b] (nonResonantLower_cons_two hnr_r hc) hz_div
  have hterm : ∀ k : ℕ, (descPochhammer ℂ n).eval (r + k) *
        ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k) *
        (-(z / (z - 1))) ^ k =
      (ascPochhammer ℂ n).eval (r - n + 1) *
        (generalizedCoeff ![r + 1, a, c - b] ![r - n + 1, c] 1 k * (z / (z - 1)) ^ k) := by
    intro k
    have hpoch_ne := ascPochhammer_eval_ne_zero_of_nr hnr_r k
    have hshift : (descPochhammer ℂ n).eval (r + k) * (ascPochhammer ℂ k).eval (r - n + 1) =
        (ascPochhammer ℂ n).eval (r - n + 1) * (ascPochhammer ℂ k).eval (r + 1) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show r + (k : ℂ) - n + 1 = (r - n + 1) + k by ring, pochhammer_shift_mul,
        show r - (n : ℂ) + 1 + n = r + 1 by ring]; ring
    rw [neg_eq_neg_one_mul (z / (z - 1)), mul_pow,
      show (descPochhammer ℂ n).eval (r + k) *
          ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k) *
          ((-1 : ℂ) ^ k * (z / (z - 1)) ^ k) =
        (descPochhammer ℂ n).eval (r + k) * ordinaryHypergeometricCoefficient a (c - b) c k *
          (z / (z - 1)) ^ k * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) by ring,
      show (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 by rw [← pow_add, ← two_mul, pow_mul]; norm_num, mul_one]
    by_cases hck : (ascPochhammer ℂ k).eval c = 0
    · simp [ordinaryHypergeometricCoefficient, generalizedCoeff_def, hck]
    · simp only [ordinaryHypergeometricCoefficient, generalizedCoeff_def, Fin.prod_univ_three,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
        mul_one]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hpoch_ne, hck]
      linear_combination (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (c - b) *
        (z / (z - 1)) ^ k * hshift
  have htsum : (∑' k : ℕ, (descPochhammer ℂ n).eval (r + k) *
        ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k) *
        (-(z / (z - 1))) ^ k) =
      (ascPochhammer ℂ n).eval (r - n + 1) *
        generalized ![r + 1, a, c - b] ![r - n + 1, c] (z / (z - 1)) := by
    simpa only [hterm] using (hrhs.mul_left ((ascPochhammer ℂ n).eval (r - n + 1))).tsum_eq
  have hpow_z : (1 - z) ^ (-(n : ℤ) - 1) * (-(z / (z - 1))) ^ (r - n) =
      z ^ (r - n) * (1 - z) ^ (-r - 1) := by
    rw [show -(z / (z - 1)) = z / (1 - z) by rw [← div_neg, neg_sub],
      cpow_div_of_re_pos (by linarith) h1z_re, ← Complex.cpow_intCast, mul_left_comm,
      ← Complex.cpow_add _ _ (sub_ne_zero.mpr hz1.symm)]
    congr 2; push_cast; ring
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [htsum, smul_eq_mul,
    show (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) * ((-1 : ℂ) ^ n * ((-(z / (z - 1))) ^ (r - n) *
        ((ascPochhammer ℂ n).eval (r - n + 1) *
          generalized ![r + 1, a, c - b] ![r - n + 1, c] (z / (z - 1))))) =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((1 - z) ^ (-(n : ℤ) - 1) * (-(z / (z - 1))) ^ (r - n)) *
        ((ascPochhammer ℂ n).eval (r - n + 1) *
          generalized ![r + 1, a, c - b] ![r - n + 1, c] (z / (z - 1))) by ring,
    hsq, one_mul, hpow_z]; ring

/-- Pfaff-transformed `{}_2F_1` differentiation identity for `r ∉ ℤ_{< n}` on
`Complex.slitPlane ∩ {z | ‖z‖ < 1 ∧ ‖z / (z - 1)‖ < 1}`. -/
theorem gaussDeriv_pfaff_branch1 (n : ℕ) (r a b c : ℂ) (hr : ∀ k : ℤ, k < n → r ≠ k)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1)
    (hz' : ‖z / (z - 1)‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + n - r - 1) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (r - n + 1) * z ^ (r - n) * (1 - z) ^ (-r - 1) *
        generalized ![r + 1, a, c - b] ![r - n + 1, c] (z / (z - 1)) := by
  let U : Set ℂ := Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1 / 2}
  have hLHS : AnalyticOnNhd ℂ
      (iteratedDeriv n
        (fun w : ℂ ↦ w ^ r * (1 - w) ^ (a + n - r - 1) * ordinaryHypergeometric a b c w)) U := by
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticOnNhd_cpow_mul_one_sub_mul_hg_slit r (a + n - r - 1) a b c).iterated_deriv
      n).mono Set.inter_subset_left
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (r - n + 1) * w ^ (r - n) * (1 - w) ^ (-r - 1) *
        generalized ![r + 1, a, c - b] ![r - n + 1, c] (w / (w - 1))) U :=
    fun w ⟨⟨hw_slit, hw_ball⟩, hw_re⟩ ↦
      ((analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_slit)).mul
        (analyticOnNhd_one_sub_cpow_ball (-r - 1) w hw_ball)).mul
        (analyticOnNhd_generalized_div_sub_one (p := 3) (q := 2) (by decide)
          ![r + 1, a, c - b] (nonResonantLower_cons_two (nonResonantLower_of_not_int_lt hr) hc) w
          ⟨hw_ball, hw_re⟩)
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  exact analyticContinue_from_ball_quarter hLHS hRHS
    (isPreconnected_slitPlane_ball_re_lt (by norm_num))
    ⟨⟨Or.inl (by norm_num), by simpa using (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)⟩, by norm_num⟩
    (pfaff_branch1_ball_quarter n r a b c hr hc) z
    ⟨⟨hz_slit, by simpa using hz⟩, (Complex.norm_div_sub_one_lt_one_iff hz1).mp hz'⟩

private lemma halphen_pfaff_int_eq (n : ℕ) (r : ℤ) (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) (h0 : 0 ≤ r ∨ z ≠ 0) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
          ordinaryHypergeometric a b c w) z =
      (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) *
        iteratedDeriv n (fun t : ℂ ↦ t ^ (r : ℂ) * generalized ![a, c - b] ![c] t)
          (z / (z - 1)) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  let H : ℂ → ℂ := fun t ↦ t ^ (r : ℂ) * generalized ![a, c - b] ![c] t
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1 / 2}) :=
    Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
        ordinaryHypergeometric a b c w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (-1 : ℂ) ^ r * ((1 - w) ^ ((n : ℤ) - 1) * H (w / (w - 1))) := by
    filter_upwards [hopen.mem_nhds ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
      (Complex.norm_div_sub_one_lt_one_iff hz1).mp hz'⟩] with w ⟨hw_ball, hw_re⟩
    rw [Metric.mem_ball, dist_zero_right] at hw_ball
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw_ball; exact lt_irrefl 1 hw_ball
    rw [pfaff_integrand_rewrite (r : ℂ) a b c n hc hw_ball
        ((Complex.norm_div_sub_one_lt_one_iff hw1).mpr hw_re),
      show (1 - w) ^ ((n : ℤ) - 1) * (w ^ (r : ℂ) * (1 - w) ^ (-(r : ℂ))) *
          ordinaryHypergeometric a (c - b) c (w / (w - 1)) =
        (1 - w) ^ ((n : ℤ) - 1) * (w ^ (r : ℂ) * (1 - w) ^ (-(r : ℂ))) *
          generalized ![a, c - b] ![c] (w / (w - 1)) by rw [generalized_two_one_eq],
      cpow_intCast_mul_one_sub_neg_eq r w]
    dsimp only [H]; ring
  have hH_ana : AnalyticAt ℂ H (z / (z - 1)) := by
    rw [show H = fun t ↦ t ^ r * generalized ![a, c - b] ![c] t from
      funext fun t ↦ by dsimp only [H]; rw [Complex.cpow_intCast]]
    have hpow_ana : AnalyticAt ℂ (fun t : ℂ ↦ t ^ r) (z / (z - 1)) := by
      rcases h0 with hr0 | hz0
      · lift r to ℕ using hr0; simp only [zpow_natCast]; fun_prop
      · exact analyticAt_zpow_of_ne_zero r (div_ne_zero hz0 (sub_ne_zero.mpr hz1))
    exact hpow_ana.mul (analyticOnNhd_generalized_ball_of_le (p := 2) (q := 1) (by decide)
      ![a, c - b] (nonResonantLower_singleton c hc) (z / (z - 1))
      (by simpa [Metric.mem_ball, dist_zero_right] using hz'))
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, halphen_iteratedDeriv n H hz1 hH_ana]
  ring

/-- Pfaff-transformed `{}_2F_1` differentiation identity for `0 ≤ r ≤ n` on
`{z | ‖z‖ < 1 ∧ ‖z / (z - 1)‖ < 1}`. -/
theorem gaussDeriv_pfaff_branch2 (n r : ℕ) (hrn : r ≤ n) (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
          ordinaryHypergeometric a b c w) z =
      (-1 : ℂ) ^ ((r : ℤ) - n) * ((n ! : ℂ) / ((n - r)! : ℂ)) *
        ((ascPochhammer ℂ (n - r)).eval a * (ascPochhammer ℂ (n - r)).eval (c - b) /
          (ascPochhammer ℂ (n - r)).eval c) *
        (1 - z) ^ (-(n : ℂ) - 1) *
        generalized ![(n : ℂ) + 1, a + ((n - r : ℕ) : ℂ), c - b + ((n - r : ℕ) : ℂ)]
          ![((n - r : ℕ) : ℂ) + 1, c + ((n - r : ℕ) : ℂ)] (z / (z - 1)) := by
  have hhal := halphen_pfaff_int_eq n (r : ℤ) a b c hc hz hz' (Or.inl (Int.natCast_nonneg r))
  simp only [Int.cast_natCast] at hhal
  rw [hhal, generalizedDeriv_branch2 n r hrn ![a, c - b] (nonResonantLower_singleton c hc)
      (z / (z - 1)) (Or.inr (Or.inl ⟨by decide, hz'⟩)), Fin.prod_univ_two, Fin.prod_univ_one,
    cons_add2, cons_add1,
    show (1 - z) ^ (-(n : ℤ) - 1) = (1 - z) ^ (-(n : ℂ) - 1) by
      rw [← Complex.cpow_intCast]; congr 1; push_cast; ring,
    show (-1 : ℂ) ^ (r : ℤ) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((r : ℤ) - n) by
      rw [← zpow_natCast, neg_one_zpow_sub]]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pfaff-transformed `{}_2F_1` differentiation identity for `r ∈ ℤ_{< 0}` on
`{z | z ≠ 0 ∧ ‖z‖ < 1 ∧ ‖z / (z - 1)‖ < 1}`. -/
theorem gaussDeriv_pfaff_branch3 (n : ℕ) (r : ℤ) (hr : r < 0) (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1)
    (hz' : ‖z / (z - 1)‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
          ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          (1 - z) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, a, c - b] ![(r : ℂ) - n + 1, c] (z / (z - 1)) +
        (-1 : ℂ) ^ ((r : ℤ) - n) * ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
          ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval a *
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - b) /
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          (1 - z) ^ (-(n : ℂ) - 1) *
          generalized ![(n : ℂ) + 1, a + (((n : ℤ) - r).toNat : ℂ),
              c - b + (((n : ℤ) - r).toNat : ℂ)]
            ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] (z / (z - 1)) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have hpow_z : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) *
      (z / (z - 1)) ^ ((r : ℂ) - n) = z ^ ((r : ℂ) - n) * (1 - z) ^ (-(r : ℂ) - 1) := by
    have hmul := cpow_intCast_mul_one_sub_neg_eq (r - (n : ℤ)) z
    have hdiv : (z / (z - 1)) ^ ((r : ℂ) - n) =
        (-1 : ℂ) ^ (r - (n : ℤ)) * (z ^ ((r : ℂ) - n) * (1 - z) ^ (-((r : ℂ) - n))) := by
      rw [show (r : ℂ) - n = ((r - (n : ℤ) : ℤ) : ℂ) by push_cast; ring, hmul, ← mul_assoc,
        neg_one_zpow_sq, one_mul]
    have h1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (r - (n : ℤ)) = 1 := by
      rw [← zpow_natCast (-1 : ℂ) n, neg_one_zpow_sub,
        show (-1 : ℂ) ^ r * (-1 : ℂ) ^ (n : ℤ) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ (n : ℤ)) =
          ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ (n : ℤ)) by ring,
        neg_one_zpow_sq, neg_one_zpow_sq, one_mul]
    have h2 : (1 - z) ^ (-(n : ℤ) - 1) * (1 - z) ^ (-((r : ℂ) - n)) =
        (1 - z) ^ (-(r : ℂ) - 1) := by
      rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ (sub_ne_zero.mpr hz1.symm)]
      congr 1; push_cast; ring
    rw [hdiv]
    calc (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) *
          ((-1 : ℂ) ^ (r - (n : ℤ)) * (z ^ ((r : ℂ) - n) * (1 - z) ^ (-((r : ℂ) - n))))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (r - (n : ℤ))) * z ^ ((r : ℂ) - n) *
            ((1 - z) ^ (-(n : ℤ) - 1) * (1 - z) ^ (-((r : ℂ) - n))) := by ring
      _ = z ^ ((r : ℂ) - n) * (1 - z) ^ (-(r : ℂ) - 1) := by rw [h1, one_mul, h2]
  have hcpow : (1 - z) ^ (-(n : ℤ) - 1) = (1 - z) ^ (-(n : ℂ) - 1) := by
    rw [← Complex.cpow_intCast]; congr 1; push_cast; ring
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((r : ℤ) - n) := by
    rw [← zpow_natCast, neg_one_zpow_sub]
  rw [halphen_pfaff_int_eq n r a b c hc hz hz' (Or.inr hz0),
    generalizedDeriv_branch3 n r hr ![a, c - b] (nonResonantLower_singleton c hc)
      (div_ne_zero hz0 (sub_ne_zero.mpr hz1)) (Or.inr (Or.inl ⟨by decide, hz'⟩)),
    Fin.prod_univ_two, Fin.prod_univ_one, cons2, cons1, cons_add2, cons_add1]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_add]; refine congrArg₂ (· + ·) ?_ ?_
  · rw [show ∀ X Y : ℂ, (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) *
        (X * (z / (z - 1)) ^ ((r : ℂ) - n) * Y) =
      ((-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (1 - z) ^ (-(n : ℤ) - 1) *
        (z / (z - 1)) ^ ((r : ℂ) - n)) * X * Y from fun _ _ ↦ by ring, hpow_z]; ring
  · rw [hcpow, hsign]; ring

/-- Plain `n`-th derivative of `(1 - z)^{a + n - 1} {}_2F_1(a, b; c; z)` on the full unit
disk `‖z‖ < 1` by analytic continuation. -/
theorem gaussDeriv_pfaff_plain (n : ℕ) (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    iteratedDeriv n (fun w : ℂ ↦ (1 - w) ^ (a + n - 1) * ordinaryHypergeometric a b c w) z =
      (-1 : ℂ) ^ n *
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (c - b) /
          (ascPochhammer ℂ n).eval c) *
        (1 - z) ^ (a - 1) * ordinaryHypergeometric (a + n) b (c + n) z := by
  rw [show (fun w : ℂ ↦ (1 - w) ^ (a + n - 1) * ordinaryHypergeometric a b c w) =
      fun w : ℂ ↦ w ^ ((0 : ℕ) : ℂ) * (1 - w) ^ (a + n - 1) *
        ordinaryHypergeometric a b c w by ext w; simp]
  refine pfaff_ball_analyticContinue n 0 (a + n - 1) a b c _ (a - 1) (a + n) b (c + n)
    (fun w hw ↦ ?_) hz
  obtain ⟨_, _, hw_ball, h1w_re, hw_div, _⟩ := ball_quarter_re_bounds hw
  have hbr := gaussDeriv_pfaff_branch2 n 0 (Nat.zero_le n) a b c hc hw_ball hw_div
  have hexp : a + (n : ℂ) - ((0 : ℕ) : ℂ) - 1 = a + n - 1 := by simp
  have hsign : (-1 : ℂ) ^ (((0 : ℕ) : ℤ) - n) = (-1 : ℂ) ^ n := by
    rw [Nat.cast_zero, zero_sub, neg_one_zpow_neg, zpow_natCast]
  simp only [hexp, Nat.sub_zero,
    div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℂ) ≠ 0), mul_one, hsign] at hbr
  have hpow : (1 - w) ^ (-(n : ℂ) - 1) * (1 - w) ^ (a + n) = (1 - w) ^ (a - 1) := by
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (Or.inl h1w_re))]; congr 1; ring
  rw [hbr, show c - b + (n : ℂ) = c + n - b by ring,
    generalized_cancel_three_two_head ((n : ℂ) + 1) (a + n) (c + n - b) (c + n) (w / (w - 1))
      (nonResonantLower_natCast_succ n),
    ← gauss_pfaff_transform_mul (a + n) b (c + n) (nonResonantLower_shift_nat hc n) hw_ball hw_div,
    ← hpow]
  ring

/-- Pfaff-transformed lower-parameter `{}_2F_1` differentiation identity in the generic regime
`c ∉ ℤ_{< n + 1}` on `Complex.slitPlane ∩ ball 0 1`. -/
theorem gaussDeriv_pfaff_lower_generic (n : ℕ) (a b c : ℂ)
    (hc : ∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (a - c + n) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) * (1 - z) ^ (a - c) *
        ordinaryHypergeometric a (b - n) (c - n) z := by
  have hc_nr : ∀ k : ℕ, c + k ≠ 0 := fun k hk ↦
    hc (-(k : ℤ)) (by omega) (by push_cast; linear_combination hk)
  have hLHS : AnalyticOnNhd ℂ (iteratedDeriv n
      (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (a - c + n) * ordinaryHypergeometric a b c w))
      (Complex.slitPlane ∩ Metric.ball 0 1) := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cpow_mul_one_sub_mul_hg_slit (c - 1) (a - c + n) a b c).iterated_deriv n
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (c - n) * w ^ (c - n - 1) * (1 - w) ^ (a - c) *
        ordinaryHypergeometric a (b - n) (c - n) w) (Complex.slitPlane ∩ Metric.ball 0 1) :=
    fun w ⟨hw_slit, hw_ball⟩ ↦
      ((analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_slit)).mul
        (analyticOnNhd_one_sub_cpow_ball (a - c) w hw_ball)).mul
        (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (b - n) (c - n) w hw_ball)
  refine analyticContinue_from_ball_quarter hLHS hRHS isPreconnected_slitPlane_ball
    ⟨Or.inl (by norm_num), by simpa using (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)⟩
    (fun w hw ↦ ?_) z ⟨hz_slit, by simpa using hz⟩
  obtain ⟨hw_re, _, hw_ball, h1w_re, hw_div, _⟩ := ball_quarter_re_bounds hw
  have hbr := gaussDeriv_pfaff_branch1 n (c - 1) a b c (fun k hk h ↦
    hc (k + 1) (by omega) (by push_cast; linear_combination h)) hc_nr
    (Or.inl (by linarith)) hw_ball hw_div
  have hexp : a + n - (c - 1) - 1 = a - c + n := by ring
  have hpow : (1 - w) ^ (-c) * (1 - w) ^ a = (1 - w) ^ (a - c) := by
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (Or.inl h1w_re))]; congr 1; ring
  simp only [hexp] at hbr
  rw [hbr, show (c - 1) + 1 = c by ring, show (c - 1) - n + 1 = c - n by ring,
    show (c - 1) - n = c - n - 1 by ring, show -(c - 1) - 1 = -c by ring,
    generalized_swap_lower_two ![c, a, c - b] (c - n) c,
    generalized_cancel_three_two_head c a (c - b) (c - n) (w / (w - 1)) hc_nr,
    show c - b = (c - n) - (b - n) by ring,
    ← gauss_pfaff_transform_mul a (b - n) (c - n) (nonResonantLower_sub_nat n hc) hw_ball hw_div,
    ← hpow]
  ring

/-- Pfaff-transformed lower-parameter `{}_2F_1` differentiation identity in the exceptional
regime `c = 1, 2, ..., n + 1` on `‖z‖ < 1`. -/
theorem gaussDeriv_pfaff_lower_exceptional (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n + 1) (a b : ℂ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * (1 - w) ^ (a - (c : ℂ) + n) *
          ordinaryHypergeometric a b (c : ℂ) w) z =
      (-1 : ℂ) ^ ((n : ℤ) - c + 1) *
        ((ascPochhammer ℂ (n + 1 - c)).eval a *
          (ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - b) /
          (bilateralPochhammer ((n : ℂ) + 1) (1 - (c : ℤ)) *
            (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ))) *
        (1 - z) ^ (a - (c : ℂ)) *
        ordinaryHypergeometric (a - c + n + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ) z := by
  rw [show (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * (1 - w) ^ (a - (c : ℂ) + n) *
        ordinaryHypergeometric a b (c : ℂ) w) =
      fun w : ℂ ↦ w ^ ((c - 1 : ℕ) : ℂ) * (1 - w) ^ (a - (c : ℂ) + n) *
        ordinaryHypergeometric a b (c : ℂ) w by ext w; rw [Nat.cast_sub hc1]; push_cast; rfl]
  refine pfaff_ball_analyticContinue n (c - 1) (a - (c : ℂ) + n) a b (c : ℂ) _ (a - (c : ℂ))
    (a - c + n + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ) (fun w hw ↦ ?_) hz
  obtain ⟨_, _, hw_ball, h1w_re, hw_div, _⟩ := ball_quarter_re_bounds hw
  have hbr := gaussDeriv_pfaff_branch2 n (c - 1) (by omega) a b (c : ℂ)
    (nonResonantLower_natCast_pos hc1) hw_ball hw_div
  have harg_c : a + n - ((c - 1 : ℕ) : ℂ) - 1 = a - (c : ℂ) + n := by
    rw [Nat.cast_sub hc1]; push_cast; ring
  simp only [harg_c] at hbr
  have hbp : bilateralPochhammer ((n : ℂ) + 1) (1 - (c : ℤ)) =
      ((n + 1 - c)! : ℂ) / (n ! : ℂ) := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      bilateralPochhammer_pos_nat_eq_factorial_div (by omega) (by omega),
      show ((n + 1 : ℕ) : ℤ) + (1 - (c : ℤ)) = (n + 2 - c : ℕ) by omega, Int.toNat_natCast,
      show (n + 2 - c : ℕ) - 1 = n + 1 - c by omega, show n + 1 - 1 = n by omega]
  have hpow : (1 - w) ^ (-(n : ℂ) - 1) * (1 - w) ^ (a - c + n + 1) = (1 - w) ^ (a - (c : ℂ)) := by
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (Or.inl h1w_re))]; congr 1; ring
  have hpoch_c := ascPochhammer_eval_ne_zero_of_nr (nonResonantLower_natCast_pos hc1) (n + 1 - c)
  rw [hbr, show n - (c - 1) = n + 1 - c by omega,
    show a + ((n + 1 - c : ℕ) : ℂ) = a - c + n + 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show (c : ℂ) - b + ((n + 1 - c : ℕ) : ℂ) = ((n + 2 - c : ℕ) : ℂ) - (b - c + 1) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    show (c : ℂ) + ((n + 1 - c : ℕ) : ℂ) = (n : ℂ) + 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show ((n + 1 - c : ℕ) : ℂ) + 1 = ((n + 2 - c : ℕ) : ℂ) by
      exact_mod_cast (by omega : (n + 1 - c) + 1 = n + 2 - c),
    generalized_swap_lower_two
      ![(n : ℂ) + 1, a - c + n + 1, ((n + 2 - c : ℕ) : ℂ) - (b - c + 1)]
      ((n + 2 - c : ℕ) : ℂ) ((n : ℂ) + 1),
    generalized_cancel_three_two_head ((n : ℂ) + 1) (a - c + n + 1)
      (((n + 2 - c : ℕ) : ℂ) - (b - c + 1)) ((n + 2 - c : ℕ) : ℂ) (w / (w - 1))
      (nonResonantLower_natCast_succ n),
    ← gauss_pfaff_transform_mul (a - c + n + 1) (b - c + 1) ((n + 2 - c : ℕ) : ℂ)
      (nonResonantLower_natCast_pos (by omega)) hw_ball hw_div,
    show (((c - 1 : ℕ) : ℤ) - n) = -((n : ℤ) - c + 1) by omega, neg_one_zpow_neg, hbp]
  have hfac : ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
        ((ascPochhammer ℂ (n + 1 - c)).eval a * (ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - b) /
          (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) =
      (ascPochhammer ℂ (n + 1 - c)).eval a * (ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - b) /
        (((n + 1 - c)! : ℂ) / (n ! : ℂ) * (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - c)), hpoch_c]
  rw [← hfac, ← hpow]; ring

private lemma pfaff_diff_one_tail_eq (n d : ℕ) (r : ℤ) (a c w : ℂ) (hdr : (d : ℂ) = n - r)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : ‖w‖ < 1) (hw' : ‖w / (w - 1)‖ < 1) :
    (-1 : ℂ) ^ ((r : ℤ) - n) * ((n ! : ℂ) / (d ! : ℂ)) *
        ((ascPochhammer ℂ d).eval a * (ascPochhammer ℂ d).eval (c - (c - 1)) /
          (ascPochhammer ℂ d).eval c) *
        (1 - w) ^ (-(n : ℂ) - 1) *
        generalized ![(n : ℂ) + 1, a + d, c - (c - 1) + d] ![d + 1, c + d] (w / (w - 1)) =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
        ((n ! : ℂ) * (ascPochhammer ℂ d).eval a / (ascPochhammer ℂ d).eval c) *
        (1 - w) ^ (a - r - 1) *
        ordinaryHypergeometric (a + d) (c - r - 1) (c + d) w := by
  have hfd : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1w := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hw)
  have hpow : (1 - w) ^ (-(n : ℂ) - 1) * (1 - w) ^ (a + d) = (1 - w) ^ (a - r - 1) := by
    rw [← Complex.cpow_add _ _ h1w, hdr]; congr 1; ring
  rw [show c - (c - 1) = 1 by ring, show (ascPochhammer ℂ d).eval (1 : ℂ) = (d ! : ℂ) by simp,
    add_comm 1 (d : ℂ),
    show (![(n : ℂ) + 1, a + d, (d : ℂ) + 1] : Fin 3 → ℂ) =
      ![(d : ℂ) + 1, a + d, (n : ℂ) + 1] ∘ Equiv.swap 0 2 by funext i; fin_cases i <;> rfl,
    generalized_perm_upper,
    generalized_cancel_three_two_head ((d : ℂ) + 1) (a + d) ((n : ℂ) + 1) (c + d) (w / (w - 1))
      (nonResonantLower_natCast_succ d),
    show (n : ℂ) + 1 = (c + d) - (c - r - 1) by rw [hdr]; ring,
    ← gauss_pfaff_transform_mul (a + d) (c - r - 1) (c + d)
      (nonResonantLower_shift_nat hc d) hw hw']
  have hfac : ((n ! : ℂ) / (d ! : ℂ)) *
        ((ascPochhammer ℂ d).eval a * (d ! : ℂ) / (ascPochhammer ℂ d).eval c) =
      (n ! : ℂ) * (ascPochhammer ℂ d).eval a / (ascPochhammer ℂ d).eval c := by field_simp [hfd]
  rw [← hfac, ← hpow]; ring

/-- Pfaff-transformed unit-difference `{}_2F_1` differentiation identity for `r ≤ n` (`‖z‖ < 1`). -/
theorem gaussDeriv_pfaff_diff_one_nonneg (n r : ℕ) (hrn : r ≤ n) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
          ordinaryHypergeometric a (c - 1) c w) z =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
        ((n ! : ℂ) * (ascPochhammer ℂ (n - r)).eval a / (ascPochhammer ℂ (n - r)).eval c) *
        (1 - z) ^ (a - r - 1) *
        ordinaryHypergeometric (a + ((n - r : ℕ) : ℂ)) (c - r - 1)
          (c + ((n - r : ℕ) : ℂ)) z := by
  refine pfaff_ball_analyticContinue n r (a + n - (r : ℂ) - 1) a (c - 1) c _ (a - r - 1)
    (a + ((n - r : ℕ) : ℂ)) (c - r - 1) (c + ((n - r : ℕ) : ℂ)) (fun w hw ↦ ?_) hz
  obtain ⟨_, _, hw_ball, _, hw_div, _⟩ := ball_quarter_re_bounds hw
  rw [gaussDeriv_pfaff_branch2 n r hrn a (c - 1) c hc hw_ball hw_div]
  exact pfaff_diff_one_tail_eq n (n - r) r a c w (by rw [Nat.cast_sub hrn]; push_cast; rfl)
    hc hw_ball hw_div

/-- Pfaff-transformed unit-difference `{}_2F_1` identity for `r ∈ ℤ_{< 0}` on `0 < ‖z‖ < 1`. -/
theorem gaussDeriv_pfaff_diff_one_neg (n : ℕ) (r : ℤ) (hr : r < 0) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ (a + n - (r : ℂ) - 1) *
          ordinaryHypergeometric a (c - 1) c w) z =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
          ((n ! : ℂ) * (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval a /
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          (1 - z) ^ (a - r - 1) *
          ordinaryHypergeometric (a + (((n : ℤ) - r).toNat : ℂ)) (c - r - 1)
            (c + (((n : ℤ) - r).toNat : ℂ)) z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          (1 - z) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, 1, a] ![(r : ℂ) - n + 1, c] (z / (z - 1)) := by
  refine pfaff_punctured_ball_analyticContinue n r hr (a + n - (r : ℂ) - 1) a (c - 1) c _
    (a - r - 1) (a + (((n : ℤ) - r).toNat : ℂ)) (c - r - 1)
    (c + (((n : ℤ) - r).toNat : ℂ)) a c (fun w hw ↦ ?_) hz0 hz
  obtain ⟨hw_re, _, hw_ball, _, hw_div, _⟩ := ball_quarter_re_bounds hw
  have hdr : (((n : ℤ) - r).toNat : ℂ) = n - r := by
    exact_mod_cast (by omega : (((n : ℤ) - r).toNat : ℤ) = (n : ℤ) - r)
  rw [gaussDeriv_pfaff_branch3 n r hr a (c - 1) c hc
      (Complex.slitPlane_ne_zero (Or.inl (by linarith))) hw_ball hw_div,
    pfaff_diff_one_tail_eq n ((n : ℤ) - r).toNat r a c w hdr hc hw_ball hw_div,
    show (![(r : ℂ) + 1, a, c - (c - 1)] : Fin 3 → ℂ) =
      ![(r : ℂ) + 1, c - (c - 1), a] ∘ Equiv.swap 1 2 by funext i; fin_cases i <;> rfl,
    generalized_perm_upper, show c - (c - 1) = 1 by ring, add_comm]

private lemma pfaff_one_tail_eq (n d : ℕ) (r : ℤ) (a c w : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : ‖w‖ < 1) (hw' : ‖w / (w - 1)‖ < 1) :
    (-1 : ℂ) ^ ((r : ℤ) - n) * ((n ! : ℂ) / (d ! : ℂ)) *
        ((ascPochhammer ℂ d).eval 1 * (ascPochhammer ℂ d).eval (c - a) /
          (ascPochhammer ℂ d).eval c) *
        (1 - w) ^ (-(n : ℂ) - 1) *
        generalized ![(n : ℂ) + 1, (1 : ℂ) + d, c - a + d] ![d + 1, c + d] (w / (w - 1)) =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
        ((n ! : ℂ) * (ascPochhammer ℂ d).eval (c - a) / (ascPochhammer ℂ d).eval c) *
        (1 - w) ^ (0 : ℂ) * ordinaryHypergeometric ((n : ℂ) + 1) a (c + d) w := by
  have hfd : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1w := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hw)
  have hpow : (1 - w) ^ (-(n : ℂ) - 1) * (1 - w) ^ ((n : ℂ) + 1) = 1 := by
    rw [← Complex.cpow_add _ _ h1w, show -(n : ℂ) - 1 + ((n : ℂ) + 1) = 0 by ring,
      Complex.cpow_zero]
  rw [show (ascPochhammer ℂ d).eval (1 : ℂ) = (d ! : ℂ) by simp, add_comm 1 (d : ℂ),
    show (![(n : ℂ) + 1, (d : ℂ) + 1, c - a + d] : Fin 3 → ℂ) =
      ![(d : ℂ) + 1, (n : ℂ) + 1, c - a + d] ∘ Equiv.swap 0 1 by funext i; fin_cases i <;> rfl,
    generalized_perm_upper,
    generalized_cancel_three_two_head ((d : ℂ) + 1) ((n : ℂ) + 1) (c - a + d) (c + d) (w / (w - 1))
      (nonResonantLower_natCast_succ d),
    show c - a + d = (c + d) - a by ring,
    ← gauss_pfaff_transform_mul ((n : ℂ) + 1) a (c + d) (nonResonantLower_shift_nat hc d) hw hw']
  have hfac : ((n ! : ℂ) / (d ! : ℂ)) *
        ((d ! : ℂ) * (ascPochhammer ℂ d).eval (c - a) / (ascPochhammer ℂ d).eval c) =
      (n ! : ℂ) * (ascPochhammer ℂ d).eval (c - a) / (ascPochhammer ℂ d).eval c := by
    field_simp [hfd]
  calc _ = (-1 : ℂ) ^ (r - n) * (((n ! : ℂ) / (d ! : ℂ)) *
          ((d ! : ℂ) * (ascPochhammer ℂ d).eval (c - a) / (ascPochhammer ℂ d).eval c)) *
          ((1 - w) ^ (-(n : ℂ) - 1) * (1 - w) ^ ((n : ℂ) + 1)) *
          ordinaryHypergeometric ((n : ℂ) + 1) a (c + d) w := by ring
    _ = _ := by rw [hfac, hpow, Complex.cpow_zero, mul_one]

/-- Pfaff-transformed unit upper-parameter `{}_2F_1` differentiation identity for `r ≤ n` on
`‖z‖ < 1`. -/
theorem gaussDeriv_pfaff_one_nonneg (n r : ℕ) (hrn : r ≤ n) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ ((n : ℂ) - r) *
          ordinaryHypergeometric 1 a c w) z =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
        ((n ! : ℂ) * (ascPochhammer ℂ (n - r)).eval (c - a) / (ascPochhammer ℂ (n - r)).eval c) *
        ordinaryHypergeometric ((n : ℂ) + 1) a (c + ((n - r : ℕ) : ℂ)) z := by
  have h := pfaff_ball_analyticContinue n r ((n : ℂ) - r) 1 a c
    ((-1 : ℂ) ^ ((r : ℤ) - n) *
      ((n ! : ℂ) * (ascPochhammer ℂ (n - r)).eval (c - a) / (ascPochhammer ℂ (n - r)).eval c))
    0 ((n : ℂ) + 1) a (c + ((n - r : ℕ) : ℂ)) (fun w hw ↦ ?_) hz
  · simpa only [Complex.cpow_zero, mul_one] using h
  · obtain ⟨_, _, hw_ball, _, hw_div, _⟩ := ball_quarter_re_bounds hw
    have hbr := gaussDeriv_pfaff_branch2 n r hrn 1 a c hc hw_ball hw_div
    have hexp : (1 : ℂ) + n - (r : ℂ) - 1 = (n : ℂ) - r := by ring
    simp only [hexp] at hbr
    rw [hbr]
    exact pfaff_one_tail_eq n (n - r) r a c w hc hw_ball hw_div

/-- Pfaff-transformed unit upper-parameter `{}_2F_1` differentiation identity for
`r ∈ ℤ_{< 0}` on `0 < ‖z‖ < 1`. -/
theorem gaussDeriv_pfaff_one_neg (n : ℕ) (r : ℤ) (hr : r < 0) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (r : ℂ) * (1 - w) ^ ((n : ℂ) - r) *
          ordinaryHypergeometric 1 a c w) z =
      (-1 : ℂ) ^ ((r : ℤ) - n) *
          ((n ! : ℂ) * (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          ordinaryHypergeometric ((n : ℂ) + 1) a (c + (((n : ℤ) - r).toNat : ℂ)) z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          (1 - z) ^ (-(r : ℂ) - 1) *
          generalized ![(r : ℂ) + 1, 1, c - a] ![(r : ℂ) - n + 1, c] (z / (z - 1)) := by
  have h := pfaff_punctured_ball_analyticContinue n r hr ((n : ℂ) - r) 1 a c
    ((-1 : ℂ) ^ ((r : ℤ) - n) * ((n ! : ℂ) *
      (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
      (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c))
    0 ((n : ℂ) + 1) a (c + (((n : ℤ) - r).toNat : ℂ)) (c - a) c (fun w hw ↦ ?_) hz0 hz
  · simpa only [Complex.cpow_zero, mul_one] using h
  · obtain ⟨hw_re, _, hw_ball, _, hw_div, _⟩ := ball_quarter_re_bounds hw
    have hbr := gaussDeriv_pfaff_branch3 n r hr 1 a c hc
      (Complex.slitPlane_ne_zero (Or.inl (by linarith))) hw_ball hw_div
    have hexp : (1 : ℂ) + n - (r : ℂ) - 1 = (n : ℂ) - r := by ring
    simp only [hexp] at hbr
    rw [hbr, pfaff_one_tail_eq n ((n : ℤ) - r).toNat r a c w hc hw_ball hw_div, add_comm]

/-! ### 4. Overlap and Non-Vacuity Witnesses -/

/-- Non-vacuity and overlap witness for the Euler-transformed lower-parameter identity at
`n = 2`, `a = 1/2`, `b = 2/3`, `z = 1/3`, `c = 2` (exceptional) and `c = 3` (overlap). -/
theorem gaussDeriv_euler_lower_witness :
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((2 : ℂ) - 1) * (1 - w) ^ ((1 / 2 : ℂ) + (2 / 3 : ℂ) - (2 : ℂ)) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (2 : ℂ) w) (1 / 3 : ℂ) =
      ((ascPochhammer ℂ 1).eval ((2 : ℂ) - 1 / 2) * (ascPochhammer ℂ 1).eval ((2 : ℂ) - 2 / 3) /
        bilateralPochhammer (2 : ℂ) ((2 : ℤ) - 2 * 2 + 2)) *
        (1 - (1 / 3 : ℂ)) ^ ((1 / 2 : ℂ) + (2 / 3 : ℂ) - (2 : ℂ) - 2) *
        ordinaryHypergeometric ((1 / 2 : ℂ) - 2 + 1) ((2 / 3 : ℂ) - 2 + 1) 2 (1 / 3 : ℂ) ∧
    (ascPochhammer ℂ 2).eval (((3 : ℕ) : ℂ) - 2) * (1 / 3 : ℂ) ^ (((3 : ℕ) : ℂ) - 2 - 1) *
        (1 - (1 / 3 : ℂ)) ^ ((1 / 2 : ℂ) + (2 / 3 : ℂ) - ((3 : ℕ) : ℂ) - 2) *
        ordinaryHypergeometric ((1 / 2 : ℂ) - 2) ((2 / 3 : ℂ) - 2) (((3 : ℕ) : ℂ) - 2)
          (1 / 3 : ℂ) =
      ((ascPochhammer ℂ (2 + 1 - 3)).eval (((3 : ℕ) : ℂ) - 1 / 2) *
        (ascPochhammer ℂ (2 + 1 - 3)).eval (((3 : ℕ) : ℂ) - 2 / 3) /
        bilateralPochhammer ((3 : ℕ) : ℂ) ((2 : ℤ) - 2 * 3 + 2)) *
        (1 - (1 / 3 : ℂ)) ^ ((1 / 2 : ℂ) + (2 / 3 : ℂ) - ((3 : ℕ) : ℂ) - 2) *
        ordinaryHypergeometric ((1 / 2 : ℂ) - ((3 : ℕ) : ℂ) + 1)
          ((2 / 3 : ℂ) - ((3 : ℕ) : ℂ) + 1) ((2 + 2 - 3 : ℕ) : ℂ) (1 / 3 : ℂ) := by
  refine ⟨?_, gaussDeriv_euler_lower_overlap_eq 2 (1 / 2) (2 / 3) (1 / 3)⟩
  simpa using gaussDeriv_euler_lower_exceptional 2 2 (by omega) (by omega) (1 / 2) (2 / 3)
    (z := (1 / 3 : ℂ)) (by norm_num)

/-- Non-vacuity witness for the Pfaff-transformed lower-parameter identity at `n = 2`, `a = 1/2`,
`b = 2/3`, `z = 1/3`, `c = 2` (exceptional) and `c = 3` (generic). -/
theorem gaussDeriv_pfaff_lower_witness :
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((2 : ℂ) - 1) * (1 - w) ^ ((1 / 2 : ℂ) - (2 : ℂ) + 2) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (2 : ℂ) w) (1 / 3 : ℂ) =
      (-1 : ℂ) ^ ((2 : ℤ) - 2 + 1) *
        ((ascPochhammer ℂ 1).eval (1 / 2 : ℂ) * (ascPochhammer ℂ 1).eval ((2 : ℂ) - 2 / 3) /
          (bilateralPochhammer ((2 : ℂ) + 1) (1 - (2 : ℤ)) *
            (ascPochhammer ℂ 1).eval (2 : ℂ))) *
        (1 - (1 / 3 : ℂ)) ^ ((1 / 2 : ℂ) - (2 : ℂ)) *
        ordinaryHypergeometric ((1 / 2 : ℂ) - 2 + 2 + 1) ((2 / 3 : ℂ) - 2 + 1) 2 (1 / 3 : ℂ) ∧
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((3 : ℂ) - 1) * (1 - w) ^ ((1 / 2 : ℂ) - (3 : ℂ) + 2) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (3 : ℂ) w) (1 / 3 : ℂ) =
      (ascPochhammer ℂ 2).eval ((3 : ℂ) - 2) * (1 / 3 : ℂ) ^ ((3 : ℂ) - 2 - 1) *
        (1 - (1 / 3 : ℂ)) ^ ((1 / 2 : ℂ) - (3 : ℂ)) *
        ordinaryHypergeometric (1 / 2 : ℂ) ((2 / 3 : ℂ) - 2) ((3 : ℂ) - 2) (1 / 3 : ℂ) := by
  refine ⟨?_, ?_⟩
  · simpa using gaussDeriv_pfaff_lower_exceptional 2 2 (by omega) (by omega) (1 / 2) (2 / 3)
      (z := (1 / 3 : ℂ)) (by norm_num)
  · refine gaussDeriv_pfaff_lower_generic 2 (1 / 2) (2 / 3) 3 (fun k hk heq ↦ ?_)
      (Or.inl (by norm_num)) (by norm_num)
    have hk_eq : (3 : ℤ) = k := by exact_mod_cast congrArg Complex.re heq
    omega

end Papers.arxiv_2212_04271

end
