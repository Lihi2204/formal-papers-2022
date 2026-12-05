module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ControllerKernel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Controller Volterra Resolvent `q(x, y)`, Inverse Kernel `φ_inv(ξ)`, and Box Bounds

This module formalizes the 1D translation-invariant Volterra Picard resolvent solver, the inverse
controller PDE kernel `q(x, y)`, the inverse ODE kernel `φ_inv(ξ)` (`\eqref{bkst-back}`), their
two-sided resolvent identities, and uniform `C²` box bounds on `[0, l_bar]` for
`arXiv:2203.16733` ("Neuron Growth Output-Feedback Control by PDE Backstepping" by Cenk Demir,
Shumon Koga, and Miroslav Krstic).

All results are proved under standard Lean axioms.

## Main declarations

* `volterraPicardTerm`, `volterraResolvent1D`: 1D Volterra Picard series solver on `ℝ`.
* `controllerKernelQ`, `controllerVarphi`, `contDiff_controllerKernelQ`,
  `contDiff_controllerVarphi`: inverse controller backstepping kernels `q(x, y)` and
  `φ_inv(ξ)` and global `C²` regularity.
* `controllerKernel_resolvent_kq`, `controllerKernel_resolvent_qk`,
  `controllerVarphi_resolvent`: two-sided Volterra resolvent identities for `(k_corr, q)` and
  vector resolvent identity relating `φ_inv` and `φ_corr`.
* `controllerKernel_box_bounds`: uniform compact-box bounds on `[0, l_bar]²` and `[-l_bar, l_bar]`
  for `k_corr`, `q`, `φ_corr`, `φ_inv`, and their spatial derivatives.

## Source correspondence

* `BIB_CDC21.tex` (Section 4, Subsection 4.1):
  –.
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. 1D Volterra Picard Resolvent Solver -/

section VolterraResolvent

/-- `n`-th Picard iterate of the 1D Volterra resolvent equation
`q(ξ) = κ₀(ξ) - ∫_0^ξ κ₀(ξ - s) q(s) ds`. -/
noncomputable def volterraPicardTerm (κ₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, ξ => κ₀ ξ
  | n + 1, ξ => -∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * volterraPicardTerm κ₀ n s

/-- 1D Volterra resolvent kernel `q₁D(ξ) = ∑_{n=0}^∞ q_n(ξ)` on `ℝ`. -/
noncomputable def volterraResolvent1D (κ₀ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∑' n : ℕ, volterraPicardTerm κ₀ n ξ

private lemma contDiff_two_iff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ContDiff ℝ 2 f ↔ ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := Iff.rfl

private lemma contDiff_one_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 f :=
  hf.of_le (by norm_num)

private lemma contDiff_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_two_iff_succ f).mp hf).deriv'

private lemma contDiff_deriv2_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 0 (deriv (deriv f)) :=
  (contDiff_deriv_of_two hf).deriv'

private lemma hasDerivAt_integral_shift_mul {κ q : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hq : Continuous q) (ξ : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, κ (x - s) * q s)
      (κ 0 * q ξ + ∫ s in (0 : ℝ)..ξ, deriv κ (ξ - s) * q s) ξ := by
  set A : ℝ := min 0 (ξ - 1)
  set B : ℝ := max 0 (ξ + 1)
  have hκ_cont : Continuous κ := hκ.continuous
  have hdκ_cont : Continuous (deriv κ) :=
    ((show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) κ from hκ)).deriv'.continuous
  have hF : ContinuousOn (Function.uncurry fun s x ↦ κ (x - s) * q s)
      (Icc A B ×ˢ Icc (ξ - 1) (ξ + 1)) :=
    ((hκ_cont.comp (continuous_snd.sub continuous_fst)).mul
      (hq.comp continuous_fst)).continuousOn
  have hFt : ContinuousOn (Function.uncurry fun s x ↦ deriv κ (x - s) * q s)
      (Icc A B ×ˢ Icc (ξ - 1) (ξ + 1)) :=
    ((hdκ_cont.comp (continuous_snd.sub continuous_fst)).mul
      (hq.comp continuous_fst)).continuousOn
  have hderiv : ∀ s ∈ Icc A B, ∀ x ∈ Icc (ξ - 1) (ξ + 1),
      HasDerivAt (fun τ ↦ κ (τ - s) * q s) (deriv κ (x - s) * q s) x := by
    intro s _ x _
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ - s) 1 x := (hasDerivAt_id x).sub_const s
    have h2 : HasDerivAt κ (deriv κ (x - s)) (x - s) :=
      (hκ.differentiable one_ne_zero (x - s)).hasDerivAt
    simpa [Function.comp_def] using (h2.scomp x h1).mul_const (q s)
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hmem : ∀ᶠ x in 𝓝 ξ, x ∈ Icc A B :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (ξ - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (ξ + 1)))
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    one_pos hF hFt hderiv h0 hmem (hasDerivAt_id ξ)
  simpa [sub_self] using hleib

private lemma continuous_integral_shift_mul {κ q : ℝ → ℝ} (hκ : Continuous κ)
    (hq : Continuous q) :
    Continuous fun x ↦ ∫ s in (0 : ℝ)..x, κ (x - s) * q s := by
  rw [continuous_iff_continuousAt]
  intro ξ
  set A : ℝ := min 0 (ξ - 1)
  set B : ℝ := max 0 (ξ + 1)
  have hF : ContinuousOn (Function.uncurry fun s x ↦ κ (x - s) * q s)
      (Icc A B ×ˢ Icc (ξ - 1) (ξ + 1)) :=
    ((hκ.comp (continuous_snd.sub continuous_fst)).mul
      (hq.comp continuous_fst)).continuousOn
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hcont := intervalIntegral.continuousOn_integral_upper_of_continuousOn
    (E := ℝ) hF h0 continuousOn_id fun x hx ↦
      ⟨(min_le_right 0 (ξ - 1)).trans hx.1, hx.2.trans (le_max_right 0 (ξ + 1))⟩
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma volterraPicardTerm_reg {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) :
    ∀ n : ℕ, ContDiff ℝ 2 (volterraPicardTerm κ₀ n) ∧
      (∀ ξ : ℝ, deriv (volterraPicardTerm κ₀ (n + 1)) ξ =
        -κ₀ 0 * volterraPicardTerm κ₀ n ξ -
          ∫ s in (0 : ℝ)..ξ, deriv κ₀ (ξ - s) * volterraPicardTerm κ₀ n s) ∧
      (∀ ξ : ℝ, deriv (deriv (volterraPicardTerm κ₀ (n + 1))) ξ =
        -κ₀ 0 * deriv (volterraPicardTerm κ₀ n) ξ - deriv κ₀ 0 * volterraPicardTerm κ₀ n ξ -
          ∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * volterraPicardTerm κ₀ n s)
  | 0 => by
    refine ⟨hκ₀, ?_, ?_⟩
    · intro ξ
      have hd := (hasDerivAt_integral_shift_mul (contDiff_one_of_two hκ₀) hκ₀.continuous ξ).neg
      have hderiv : deriv (volterraPicardTerm κ₀ 1) ξ =
          -(κ₀ 0 * κ₀ ξ + ∫ s in (0 : ℝ)..ξ, deriv κ₀ (ξ - s) * κ₀ s) := hd.deriv
      rw [hderiv]; dsimp [volterraPicardTerm]; ring
    · intro ξ
      have hd1 : deriv (volterraPicardTerm κ₀ 1) = fun x ↦
          -κ₀ 0 * κ₀ x - ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * κ₀ s := by
        ext x
        have hd := (hasDerivAt_integral_shift_mul (contDiff_one_of_two hκ₀) hκ₀.continuous x).neg
        have hderiv : deriv (volterraPicardTerm κ₀ 1) x =
            -(κ₀ 0 * κ₀ x + ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * κ₀ s) := hd.deriv
        rw [hderiv]; ring
      rw [hd1]
      have ha : HasDerivAt (fun x ↦ -κ₀ 0 * κ₀ x) (-κ₀ 0 * deriv κ₀ ξ) ξ :=
        ((hκ₀.differentiable (by norm_num) ξ).hasDerivAt).const_mul (-κ₀ 0)
      have hb := hasDerivAt_integral_shift_mul (contDiff_deriv_of_two hκ₀) hκ₀.continuous ξ
      have hderiv : deriv (fun x ↦ -κ₀ 0 * κ₀ x - ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * κ₀ s) ξ =
          -κ₀ 0 * deriv κ₀ ξ -
            (deriv κ₀ 0 * κ₀ ξ + ∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * κ₀ s) :=
        (ha.sub hb).deriv
      rw [hderiv]; dsimp [volterraPicardTerm]; ring
  | n + 1 => by
    have hqn : ContDiff ℝ 2 (volterraPicardTerm κ₀ n) := (volterraPicardTerm_reg hκ₀ n).1
    have hqn_cont : Continuous (volterraPicardTerm κ₀ n) := hqn.continuous
    have hqn1 : ContDiff ℝ 2 (volterraPicardTerm κ₀ (n + 1)) := by
      rw [contDiff_two_iff_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_integral_shift_mul (contDiff_one_of_two hκ₀)
        hqn_cont x).neg.differentiableAt, by simp, ?_⟩
      rw [funext (volterraPicardTerm_reg hκ₀ n).2.1]
      have hsub_cd : ContDiff ℝ ((0 : WithTop ℕ∞) + 1)
          (fun x ↦ ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * volterraPicardTerm κ₀ n s) := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hasDerivAt_integral_shift_mul (contDiff_deriv_of_two hκ₀)
          hqn_cont x).differentiableAt, by simp, ?_⟩
        have hd_sub : deriv (fun x ↦ ∫ s in (0 : ℝ)..x,
            deriv κ₀ (x - s) * volterraPicardTerm κ₀ n s) =
            fun x ↦ deriv κ₀ 0 * volterraPicardTerm κ₀ n x +
              ∫ s in (0 : ℝ)..x, deriv (deriv κ₀) (x - s) * volterraPicardTerm κ₀ n s := by
          ext x; exact (hasDerivAt_integral_shift_mul (contDiff_deriv_of_two hκ₀) hqn_cont x).deriv
        rw [contDiff_zero, hd_sub]
        exact (continuous_const.mul hqn_cont).add
          (continuous_integral_shift_mul (contDiff_deriv2_of_two hκ₀).continuous hqn_cont)
      exact (contDiff_const.mul (contDiff_one_of_two hqn)).sub hsub_cd
    have hqn1_cont : Continuous (volterraPicardTerm κ₀ (n + 1)) := hqn1.continuous
    have hd1_fn : deriv (volterraPicardTerm κ₀ (n + 2)) = fun x ↦
        -κ₀ 0 * volterraPicardTerm κ₀ (n + 1) x -
          ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * volterraPicardTerm κ₀ (n + 1) s := by
      ext x
      have hd := (hasDerivAt_integral_shift_mul (contDiff_one_of_two hκ₀) hqn1_cont x).neg
      have hderiv : deriv (volterraPicardTerm κ₀ (n + 2)) x =
          -(κ₀ 0 * volterraPicardTerm κ₀ (n + 1) x +
            ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * volterraPicardTerm κ₀ (n + 1) s) := hd.deriv
      rw [hderiv]; ring
    have hd2_fn : ∀ ξ : ℝ, deriv (deriv (volterraPicardTerm κ₀ (n + 2))) ξ =
        -κ₀ 0 * deriv (volterraPicardTerm κ₀ (n + 1)) ξ -
          deriv κ₀ 0 * volterraPicardTerm κ₀ (n + 1) ξ -
          ∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * volterraPicardTerm κ₀ (n + 1) s := by
      intro ξ
      rw [hd1_fn]
      have ha : HasDerivAt (fun x ↦ -κ₀ 0 * volterraPicardTerm κ₀ (n + 1) x)
          (-κ₀ 0 * deriv (volterraPicardTerm κ₀ (n + 1)) ξ) ξ :=
        ((hqn1.differentiable (by norm_num) ξ).hasDerivAt).const_mul (-κ₀ 0)
      have hb := hasDerivAt_integral_shift_mul (contDiff_deriv_of_two hκ₀) hqn1_cont ξ
      have hderiv : deriv (fun x ↦ -κ₀ 0 * volterraPicardTerm κ₀ (n + 1) x -
          ∫ s in (0 : ℝ)..x, deriv κ₀ (x - s) * volterraPicardTerm κ₀ (n + 1) s) ξ =
          -κ₀ 0 * deriv (volterraPicardTerm κ₀ (n + 1)) ξ -
            (deriv κ₀ 0 * volterraPicardTerm κ₀ (n + 1) ξ +
              ∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * volterraPicardTerm κ₀ (n + 1) s) :=
        (ha.sub hb).deriv
      rw [hderiv]; ring
    exact ⟨hqn1, fun ξ ↦ congrFun hd1_fn ξ, hd2_fn⟩

private lemma hasDerivAt_pow_succ : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s
  | 0, s => by simpa using hasDerivAt_id' s
  | n + 1, s => by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) * x)
        ((((n + 1 : ℕ) : ℝ) * s ^ n) * s + s ^ (n + 1) * 1) s :=
      (hasDerivAt_pow_succ n s).mul (hasDerivAt_id' s)
    refine h1.congr_deriv ?_
    push_cast
    ring

private lemma integral_zero_pow (n : ℕ) (b : ℝ) :
    (∫ s in (0 : ℝ)..b, s ^ n) = b ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (s ^ n) s := by
    intro s
    have h1 := (hasDerivAt_pow_succ n s).div_const ((n + 1 : ℕ) : ℝ)
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine h1.congr_deriv ?_
    exact mul_div_cancel_left₀ _ hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s : ℝ ↦ s ^ n).intervalIntegrable 0 b)]
  simp [zero_pow (Nat.succ_ne_zero n)]

private lemma abs_integral_shift_step_le {g q : ℝ → ℝ} {R M c : ℝ} {n : ℕ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hg : ∀ y ∈ Icc (-2 * R) (2 * R), |g y| ≤ M)
    (hq : ∀ s ∈ Icc (-R) R, |q s| ≤ c * |s| ^ n / (n.factorial : ℝ))
    {ξ : ℝ} (hξ : ξ ∈ Icc (-R) R) :
    |∫ s in (0 : ℝ)..ξ, g (ξ - s) * q s| ≤
      (M * c) * |ξ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hpt : ∀ s ∈ uIoc 0 ξ, ‖g (ξ - s) * q s‖ ≤ M * (c * |s| ^ n / (n.factorial : ℝ)) := by
    intro s hs
    have hs_icc : s ∈ Icc (-R) R :=
      uIcc_subset_Icc ⟨by linarith, hR.le⟩ hξ (uIoc_subset_uIcc hs)
    have hxs_icc : ξ - s ∈ Icc (-2 * R) (2 * R) :=
      ⟨by linarith [hξ.1, hs_icc.2], by linarith [hξ.2, hs_icc.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg (ξ - s) hxs_icc) (hq s hs_icc) (abs_nonneg _) hM
  rw [← Real.norm_eq_abs]
  rcases le_total 0 ξ with hξ0 | hξ0
  · have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ M * (c * s ^ n / (n.factorial : ℝ)))
        volume 0 ξ :=
      (by fun_prop : Continuous fun s : ℝ ↦
        M * (c * s ^ n / (n.factorial : ℝ))).intervalIntegrable 0 ξ
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hξ0
      (Eventually.of_forall fun s hs ↦ by
        have hsu : s ∈ uIoc 0 ξ := by rwa [uIoc_of_le hξ0]
        have hb := hpt s hsu
        rwa [abs_of_nonneg hs.1.le] at hb) hmaj_int
    have hint_pow : (∫ s in (0 : ℝ)..ξ, M * (c * s ^ n / (n.factorial : ℝ))) =
        (M * c) * |ξ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hcongr : (∫ s in (0 : ℝ)..ξ, M * (c * s ^ n / (n.factorial : ℝ))) =
          (M * c / (n.factorial : ℝ)) * ∫ s in (0 : ℝ)..ξ, s ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hcongr, integral_zero_pow, abs_of_nonneg hξ0, Nat.factorial_succ, Nat.cast_mul]
      have hfac : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    exact hmono.trans_eq hint_pow
  · rw [intervalIntegral.integral_symm ξ 0, norm_neg]
    have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ M * (c * (-s) ^ n / (n.factorial : ℝ)))
        volume ξ 0 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        M * (c * (-s) ^ n / (n.factorial : ℝ))).intervalIntegrable ξ 0
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hξ0
      (Eventually.of_forall fun s hs ↦ by
        have hsu : s ∈ uIoc 0 ξ := by rwa [uIoc_of_ge hξ0]
        have hb := hpt s hsu
        rwa [abs_of_nonpos hs.2] at hb) hmaj_int
    have hint_pow : (∫ s in ξ..(0 : ℝ), M * (c * (-s) ^ n / (n.factorial : ℝ))) =
        (M * c) * |ξ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hcongr : (∫ s in ξ..(0 : ℝ), M * (c * (-s) ^ n / (n.factorial : ℝ))) =
          (M * c / (n.factorial : ℝ)) * ∫ s in ξ..(0 : ℝ), (-s) ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      have hcomp : (∫ s in ξ..(0 : ℝ), (-s) ^ n) = ∫ s in (0 : ℝ)..(-ξ), s ^ n := by
        simpa using intervalIntegral.integral_comp_neg (fun s : ℝ ↦ s ^ n) (a := ξ) (b := 0)
      rw [hcongr, hcomp, integral_zero_pow, abs_of_nonpos hξ0, Nat.factorial_succ, Nat.cast_mul]
      have hfac : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    exact hmono.trans_eq hint_pow

private lemma volterraPicardTerm_bound {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hκ_le : ∀ y ∈ Icc (-2 * R) (2 * R), |κ₀ y| ≤ M) :
    ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R,
      |volterraPicardTerm κ₀ n ξ| ≤ M ^ (n + 1) * |ξ| ^ n / (n.factorial : ℝ)
  | 0, ξ, hξ => by
    have hmem : ξ ∈ Icc (-2 * R) (2 * R) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    simpa [volterraPicardTerm] using hκ_le ξ hmem
  | n + 1, ξ, hξ => by
    dsimp [volterraPicardTerm]
    rw [abs_neg]
    have hstep := abs_integral_shift_step_le hR hM hκ_le
      (volterraPicardTerm_bound hκ₀ hR hM hκ_le n) hξ
    simpa [pow_succ'] using hstep

private lemma exists_volterra_majorants {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) {R : ℝ} (hR : 0 < R) :
    ∃ u₀ u₁ u₂ : ℕ → ℝ, Summable u₀ ∧ Summable u₁ ∧ Summable u₂ ∧
      (∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, |volterraPicardTerm κ₀ n ξ| ≤ u₀ n) ∧
      (∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, |deriv (volterraPicardTerm κ₀ n) ξ| ≤ u₁ n) ∧
      (∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, |deriv (deriv (volterraPicardTerm κ₀ n)) ξ| ≤ u₂ n) := by
  have hK : IsCompact (Icc (-2 * R) (2 * R)) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := κ₀) hκ₀.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (f := deriv κ₀)
    (contDiff_deriv_of_two hκ₀).continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (f := deriv (deriv κ₀))
    (contDiff_deriv2_of_two hκ₀).continuous.continuousOn
  set M : ℝ := max 1 (max M₀ (max M₁ M₂))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hκ_le : ∀ y ∈ Icc (-2 * R) (2 * R), |κ₀ y| ≤ M := fun y hy ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM₀ y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdκ_le : ∀ y ∈ Icc (-2 * R) (2 * R), |deriv κ₀ y| ≤ M := fun y hy ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM₁ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hddκ_le : ∀ y ∈ Icc (-2 * R) (2 * R), |deriv (deriv κ₀) y| ≤ M := fun y hy ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM₂ y hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let u₀ : ℕ → ℝ := fun n ↦ M * ((M * R) ^ n / (n.factorial : ℝ))
  let u₁ : ℕ → ℝ := fun n ↦ match n with
    | 0 => M
    | m + 1 => M * u₀ m + u₀ (m + 1)
  let u₂ : ℕ → ℝ := fun n ↦ match n with
    | 0 => M
    | m + 1 => M * u₁ m + M * u₀ m + u₀ (m + 1)
  have hu₀_sum : Summable u₀ := (Real.summable_pow_div_factorial (M * R)).mul_left M
  have hu₁_sum : Summable u₁ := by
    rw [← summable_nat_add_iff 1]
    exact (hu₀_sum.mul_left M).add ((summable_nat_add_iff 1).mpr hu₀_sum)
  have hu₂_sum : Summable u₂ := by
    rw [← summable_nat_add_iff 1]
    exact ((hu₁_sum.mul_left M).add (hu₀_sum.mul_left M)).add ((summable_nat_add_iff 1).mpr hu₀_sum)
  have hpow_u₀ : ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R,
      M ^ (n + 1) * |ξ| ^ n / (n.factorial : ℝ) ≤ u₀ n := by
    intro n ξ hξ
    have hξ_le : |ξ| ≤ R := abs_le.mpr ⟨hξ.1, hξ.2⟩
    have hpow : M ^ (n + 1) * |ξ| ^ n ≤ M * (M * R) ^ n := by
      calc M ^ (n + 1) * |ξ| ^ n = M * (M ^ n * |ξ| ^ n) := by ring
        _ = M * (M * |ξ|) ^ n := by rw [mul_pow]
        _ ≤ M * (M * R) ^ n := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hξ_le hM_pos.le) n)
            hM_pos.le
    calc M ^ (n + 1) * |ξ| ^ n / (n.factorial : ℝ)
        ≤ M * (M * R) ^ n / (n.factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
      _ = u₀ n := by dsimp [u₀]; ring
  have hb₀ : ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, |volterraPicardTerm κ₀ n ξ| ≤ u₀ n :=
    fun n ξ hξ ↦ (volterraPicardTerm_bound hκ₀ hR hM_pos.le hκ_le n ξ hξ).trans (hpow_u₀ n ξ hξ)
  have h0_mem : (0 : ℝ) ∈ Icc (-2 * R) (2 * R) := ⟨by linarith, by linarith⟩
  have hb₁ : ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, |deriv (volterraPicardTerm κ₀ n) ξ| ≤ u₁ n := by
    rintro (_ | m) ξ hξ
    · exact hdκ_le ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    · rw [(volterraPicardTerm_reg hκ₀ m).2.1 ξ]
      have h1 : |-κ₀ 0 * volterraPicardTerm κ₀ m ξ| ≤ M * u₀ m := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hκ_le 0 h0_mem) (hb₀ m ξ hξ) (abs_nonneg _) hM_pos.le
      have h2 : |∫ s in (0 : ℝ)..ξ, deriv κ₀ (ξ - s) * volterraPicardTerm κ₀ m s| ≤ u₀ (m + 1) := by
        have hstep := abs_integral_shift_step_le hR hM_pos.le hdκ_le
          (volterraPicardTerm_bound hκ₀ hR hM_pos.le hκ_le m) hξ
        have hpow_eq : M * M ^ (m + 1) = M ^ (m + 2) := by ring
        rw [hpow_eq] at hstep
        exact hstep.trans (hpow_u₀ (m + 1) ξ hξ)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hb₂ : ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R,
      |deriv (deriv (volterraPicardTerm κ₀ n)) ξ| ≤ u₂ n := by
    rintro (_ | m) ξ hξ
    · exact hddκ_le ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    · rw [(volterraPicardTerm_reg hκ₀ m).2.2 ξ]
      have h1 : |-κ₀ 0 * deriv (volterraPicardTerm κ₀ m) ξ| ≤ M * u₁ m := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hκ_le 0 h0_mem) (hb₁ m ξ hξ) (abs_nonneg _) hM_pos.le
      have h2 : |deriv κ₀ 0 * volterraPicardTerm κ₀ m ξ| ≤ M * u₀ m := by
        rw [abs_mul]
        exact mul_le_mul (hdκ_le 0 h0_mem) (hb₀ m ξ hξ) (abs_nonneg _) hM_pos.le
      have h3 : |∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * volterraPicardTerm κ₀ m s| ≤
          u₀ (m + 1) := by
        have hstep := abs_integral_shift_step_le hR hM_pos.le hddκ_le
          (volterraPicardTerm_bound hκ₀ hR hM_pos.le hκ_le m) hξ
        have hpow_eq : M * M ^ (m + 1) = M ^ (m + 2) := by ring
        rw [hpow_eq] at hstep
        exact hstep.trans (hpow_u₀ (m + 1) ξ hξ)
      have htri := abs_sub (-κ₀ 0 * deriv (volterraPicardTerm κ₀ m) ξ -
        deriv κ₀ 0 * volterraPicardTerm κ₀ m ξ)
        (∫ s in (0 : ℝ)..ξ, deriv (deriv κ₀) (ξ - s) * volterraPicardTerm κ₀ m s)
      have htri2 := abs_sub (-κ₀ 0 * deriv (volterraPicardTerm κ₀ m) ξ)
        (deriv κ₀ 0 * volterraPicardTerm κ₀ m ξ)
      dsimp [u₂]; linarith
  exact ⟨u₀, u₁, u₂, hu₀_sum, hu₁_sum, hu₂_sum, hb₀, hb₁, hb₂⟩

private lemma contDiff_volterraResolvent1D {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) :
    ContDiff ℝ 2 (volterraResolvent1D κ₀) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  set R : ℝ := |ξ₀| + 1
  have hR : 0 < R := by positivity
  obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hb₀, hb₁, hb₂⟩ := exists_volterra_majorants hκ₀ hR
  have hsub_icc : Ioo (-R) R ⊆ Icc (-R) R := Ioo_subset_Icc_self
  have hsum0 : ∀ ξ ∈ Ioo (-R) R, Summable fun n ↦ volterraPicardTerm κ₀ n ξ := fun ξ hξ ↦
    .of_norm_bounded hu₀ fun n ↦ by simpa [Real.norm_eq_abs] using hb₀ n ξ (hsub_icc hξ)
  have hsum1 : ∀ ξ ∈ Ioo (-R) R, Summable fun n ↦ deriv (volterraPicardTerm κ₀ n) ξ := fun ξ hξ ↦
    .of_norm_bounded hu₁ fun n ↦ by simpa [Real.norm_eq_abs] using hb₁ n ξ (hsub_icc hξ)
  have hsum2 : ∀ ξ ∈ Ioo (-R) R,
      Summable fun n ↦ deriv (deriv (volterraPicardTerm κ₀ n)) ξ := fun ξ hξ ↦
    .of_norm_bounded hu₂ fun n ↦ by simpa [Real.norm_eq_abs] using hb₂ n ξ (hsub_icc hξ)
  have hunif1 : TendstoUniformlyOn
      (fun N ξ ↦ ∑ n ∈ Finset.range N, deriv (volterraPicardTerm κ₀ n) ξ)
      (fun ξ ↦ ∑' n, deriv (volterraPicardTerm κ₀ n) ξ) atTop (Ioo (-R) R) :=
    tendstoUniformlyOn_tsum_nat hu₁ fun n ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using hb₁ n ξ (hsub_icc hξ)
  have hunif2 : TendstoUniformlyOn
      (fun N ξ ↦ ∑ n ∈ Finset.range N, deriv (deriv (volterraPicardTerm κ₀ n)) ξ)
      (fun ξ ↦ ∑' n, deriv (deriv (volterraPicardTerm κ₀ n)) ξ) atTop (Ioo (-R) R) :=
    tendstoUniformlyOn_tsum_nat hu₂ fun n ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using hb₂ n ξ (hsub_icc hξ)
  have hd1 : ∀ ξ ∈ Ioo (-R) R, HasDerivAt (volterraResolvent1D κ₀)
      (∑' n, deriv (volterraPicardTerm κ₀ n) ξ) ξ := by
    intro ξ hξ
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif1
      (Eventually.of_forall fun N x _ ↦ ?_)
      (fun x hx ↦ (hsum0 x hx).hasSum.tendsto_sum_nat) hξ
    convert HasDerivAt.sum (u := Finset.range N) fun n _ ↦
      ((volterraPicardTerm_reg hκ₀ n).1.differentiable (by norm_num) x).hasDerivAt using 1
    ext y; simp
  have hd2 : ∀ ξ ∈ Ioo (-R) R, HasDerivAt (deriv (volterraResolvent1D κ₀))
      (∑' n, deriv (deriv (volterraPicardTerm κ₀ n)) ξ) ξ := by
    intro ξ hξ
    have hcongr : Set.EqOn (deriv (volterraResolvent1D κ₀))
        (fun x ↦ ∑' n, deriv (volterraPicardTerm κ₀ n) x) (Ioo (-R) R) :=
      fun x hx ↦ (hd1 x hx).deriv
    refine (hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif2
      (Eventually.of_forall fun N x _ ↦ ?_)
      (fun x hx ↦ (hsum1 x hx).hasSum.tendsto_sum_nat) hξ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) hcongr)
    convert HasDerivAt.sum (u := Finset.range N) fun n _ ↦
      ((contDiff_deriv_of_two (volterraPicardTerm_reg hκ₀ n).1).differentiable
        one_ne_zero x).hasDerivAt using 1
    ext y; simp
  have hcont2 : ContinuousOn (fun ξ ↦ ∑' n, deriv (deriv (volterraPicardTerm κ₀ n)) ξ)
      (Ioo (-R) R) :=
    continuousOn_tsum
      (fun n ↦ (contDiff_deriv2_of_two (volterraPicardTerm_reg hκ₀ n).1).continuous.continuousOn)
      hu₂ fun n ξ hξ ↦ by simpa [Real.norm_eq_abs] using hb₂ n ξ (hsub_icc hξ)
  have hcd_on : ContDiffOn ℝ 2 (volterraResolvent1D κ₀) (Ioo (-R) R) := by
    change ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (volterraResolvent1D κ₀) (Ioo (-R) R)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun ξ hξ ↦ (hd1 ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (deriv (volterraResolvent1D κ₀)) (Ioo (-R) R)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun ξ hξ ↦ (hd2 ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    rw [contDiffOn_zero]
    exact hcont2.congr fun ξ hξ ↦ (hd2 ξ hξ).deriv
  have hξ₀_mem : ξ₀ ∈ Ioo (-R) R := by
    rw [mem_Ioo, ← abs_lt]; dsimp [R]; linarith
  exact hcd_on.contDiffAt (isOpen_Ioo.mem_nhds hξ₀_mem)

private lemma volterraResolvent1D_eq {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) (ξ : ℝ) :
    volterraResolvent1D κ₀ ξ - κ₀ ξ =
      -∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * volterraResolvent1D κ₀ s := by
  set R : ℝ := |ξ| + 1
  have hR : 0 < R := by positivity
  obtain ⟨u₀, _, _, hu₀, _, _, hb₀, _, _⟩ := exists_volterra_majorants hκ₀ hR
  have hξ_icc : ξ ∈ Icc (-R) R := abs_le.mp (by dsimp [R]; linarith)
  have hsum_ξ : Summable fun n ↦ volterraPicardTerm κ₀ n ξ :=
    .of_norm_bounded hu₀ fun n ↦ by simpa [Real.norm_eq_abs] using hb₀ n ξ hξ_icc
  have hlhs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ (n + 1) ξ)
      atTop (𝓝 (volterraResolvent1D κ₀ ξ - κ₀ ξ)) := by
    have hshift : ∀ N : ℕ, (∑ n ∈ Finset.range N, volterraPicardTerm κ₀ (n + 1) ξ) =
        (∑ n ∈ Finset.range (N + 1), volterraPicardTerm κ₀ n ξ) - κ₀ ξ := by
      intro N; rw [Finset.sum_range_succ']; dsimp [volterraPicardTerm]; ring
    simp_rw [hshift]
    exact (hsum_ξ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const (κ₀ ξ)
  have hK_cpt : IsCompact (Icc (-2 * R) (2 * R)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (f := κ₀) hκ₀.continuous.continuousOn
  set C : ℝ := max 0 M * (∑' n, u₀ n)
  have hrhs_tend : Tendsto (fun N ↦
      ∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * (∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s))
      atTop (𝓝 (∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * volterraResolvent1D κ₀ s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
      intervalIntegrable_const ?_
    · have hcont_N : Continuous fun s ↦
          κ₀ (ξ - s) * ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s := by
        have h1 : Continuous fun s ↦ κ₀ (ξ - s) :=
          hκ₀.continuous.comp (continuous_const.sub continuous_id)
        have h2 : Continuous fun s ↦ ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s := by
          have : ∀ n ∈ Finset.range N, Continuous (volterraPicardTerm κ₀ n) :=
            fun n _ ↦ (volterraPicardTerm_reg hκ₀ n).1.continuous
          fun_prop
        exact h1.mul h2
      exact hcont_N.aestronglyMeasurable
    · refine Eventually.of_forall fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (-R) R :=
        uIcc_subset_Icc ⟨by linarith, hR.le⟩ hξ_icc (uIoc_subset_uIcc hs)
      have hxs_icc : ξ - s ∈ Icc (-2 * R) (2 * R) :=
        ⟨by linarith [hξ_icc.1, hs_icc.2], by linarith [hξ_icc.2, hs_icc.1]⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |κ₀ (ξ - s)| ≤ max 0 M :=
        (Real.norm_eq_abs _ ▸ hM (ξ - s) hxs_icc).trans (le_max_right _ _)
      have h2 : |∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s| ≤ ∑' n, u₀ n := by
        calc |∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s|
            ≤ ∑ n ∈ Finset.range N, |volterraPicardTerm κ₀ n s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range N, u₀ n := Finset.sum_le_sum fun n _ ↦ hb₀ n s hs_icc
          _ ≤ ∑' n, u₀ n := hu₀.sum_le_tsum (Finset.range N) fun n _ ↦
              (abs_nonneg _).trans (hb₀ n s hs_icc)
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)
    · refine Eventually.of_forall fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (-R) R :=
        uIcc_subset_Icc ⟨by linarith, hR.le⟩ hξ_icc (uIoc_subset_uIcc hs)
      have hsum_s : Summable fun n ↦ volterraPicardTerm κ₀ n s :=
        .of_norm_bounded hu₀ fun n ↦ by simpa [Real.norm_eq_abs] using hb₀ n s hs_icc
      exact tendsto_const_nhds.mul hsum_s.hasSum.tendsto_sum_nat
  have heq_N : ∀ N : ℕ, (∑ n ∈ Finset.range N, volterraPicardTerm κ₀ (n + 1) ξ) =
      -∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * (∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ, mul_add]
      have hi1 : IntervalIntegrable
          (fun s ↦ κ₀ (ξ - s) * ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s) volume 0 ξ := by
        have hcont : Continuous fun s ↦
            κ₀ (ξ - s) * ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s := by
          have h1 : Continuous fun s ↦ κ₀ (ξ - s) :=
            hκ₀.continuous.comp (continuous_const.sub continuous_id)
          have h2 : Continuous fun s ↦ ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ n s := by
            have : ∀ n ∈ Finset.range N, Continuous (volterraPicardTerm κ₀ n) :=
              fun n _ ↦ (volterraPicardTerm_reg hκ₀ n).1.continuous
            fun_prop
          exact h1.mul h2
        exact hcont.intervalIntegrable 0 ξ
      have hi2 : IntervalIntegrable
          (fun s ↦ κ₀ (ξ - s) * volterraPicardTerm κ₀ N s) volume 0 ξ :=
        ((hκ₀.continuous.comp (continuous_const.sub continuous_id)).mul
          (volterraPicardTerm_reg hκ₀ N).1.continuous).intervalIntegrable 0 ξ
      rw [intervalIntegral.integral_add hi1 hi2, ih]
      dsimp [volterraPicardTerm]
      ring
  have hrhs_neg : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, volterraPicardTerm κ₀ (n + 1) ξ)
      atTop (𝓝 (-∫ s in (0 : ℝ)..ξ, κ₀ (ξ - s) * volterraResolvent1D κ₀ s)) := by
    simp_rw [heq_N]; exact hrhs_tend.neg
  exact tendsto_nhds_unique hlhs hrhs_neg

private lemma volterraResolvent1D_eq_comm {κ₀ : ℝ → ℝ} (hκ₀ : ContDiff ℝ 2 κ₀) (ξ : ℝ) :
    volterraResolvent1D κ₀ ξ - κ₀ ξ =
      -∫ s in (0 : ℝ)..ξ, volterraResolvent1D κ₀ (ξ - s) * κ₀ s := by
  rw [volterraResolvent1D_eq hκ₀ ξ]
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ξ)
    (fun u ↦ κ₀ u * volterraResolvent1D κ₀ (ξ - u)) ξ
  simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
  rw [hcomp]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

private lemma integral_triangle_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (a b : ℝ) :
    (∫ y in a..b, ∫ z in y..b, f y z) = ∫ z in a..b, ∫ y in a..z, f y z := by
  let F₁ : ℝ → ℝ := fun u ↦ ∫ y in u..b, ∫ z in y..b, f y z
  let F₂ : ℝ → ℝ := fun u ↦ ∫ z in u..b, ∫ y in u..z, f y z
  have hinner1 : Continuous fun y ↦ ∫ z in y..b, f y z := by
    rw [continuous_iff_continuousAt]
    intro y₀
    set A' : ℝ := min y₀ (min a b) - 1
    set B' : ℝ := max y₀ (max a b) + 1
    have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
      (K := fun _ _ ↦ (1 : ℝ)) (F := fun z y ↦ f y z) (s := fun _ ↦ b) (A := A') (B := B')
      (t₁ := A') (t₂ := B') continuousOn_const
      (hf.comp (continuous_snd.prodMk continuous_fst)).continuousOn
      continuousOn_const fun _ _ ↦
        ⟨by dsimp [A']; linarith [min_le_right y₀ (min a b), min_le_right a b],
         by dsimp [B']; linarith [le_max_right y₀ (max a b), le_max_right a b]⟩
    have hdiag : ContinuousOn (fun y ↦ ∫ z in y..b, f y z) (Icc A' B') := by
      have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun y hy ↦ ⟨hy, hy⟩
      exact hcomp.congr fun y _ ↦ by simp [Function.uncurry]
    refine hdiag.continuousAt (Icc_mem_nhds ?_ ?_)
    · dsimp [A']; linarith [min_le_left y₀ (min a b)]
    · dsimp [B']; linarith [le_max_left y₀ (max a b)]
  have hd1 : ∀ u : ℝ, HasDerivAt F₁ (-∫ z in u..b, f u z) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_left
      (hinner1.intervalIntegrable u b) (hinner1.stronglyMeasurableAtFilter volume (𝓝 u))
      hinner1.continuousAt
  have hd2 : ∀ u : ℝ, HasDerivAt F₂ (-∫ z in u..b, f u z) u := by
    intro u
    set A : ℝ := min (u - 1) (min a b) - 1
    set B : ℝ := max (u + 1) (max a b) + 1
    have hG_cont : ContinuousOn (Function.uncurry fun z v ↦ ∫ y in v..z, f y z)
        (Icc A B ×ˢ Icc (u - 1) (u + 1)) := by
      have hbase := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
        (K := fun _ _ ↦ (1 : ℝ)) (F := fun y z ↦ f y z) (s := fun z ↦ z) (A := A) (B := B)
        (t₁ := A) (t₂ := B) continuousOn_const hf.continuousOn
        continuousOn_id fun z hz ↦ hz
      have hswap := hbase.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc (u - 1) (u + 1)) ↦
          ⟨⟨by dsimp [A]; linarith [hp.2.1, min_le_left (u - 1) (min a b)],
            by dsimp [B]; linarith [hp.2.2, le_max_left (u + 1) (max a b)]⟩, hp.1⟩
      exact hswap.congr fun p _ ↦ by simp [Function.uncurry]
    have hGt_cont : ContinuousOn (Function.uncurry fun z v ↦ -f v z)
        (Icc A B ×ˢ Icc (u - 1) (u + 1)) :=
      (hf.comp (continuous_snd.prodMk continuous_fst)).neg.continuousOn
    have hG_deriv : ∀ z ∈ Icc A B, ∀ v ∈ Icc (u - 1) (u + 1),
        HasDerivAt (fun τ ↦ ∫ y in τ..z, f y z) (-f v z) v := fun z _ v _ ↦ by
      have hf_z : Continuous fun y ↦ f y z := hf.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_hasDerivAt_left
        (hf_z.intervalIntegrable v z) (hf_z.stronglyMeasurableAtFilter volume (𝓝 v))
        hf_z.continuousAt
    have hb_mem : b ∈ Icc A B :=
      ⟨by dsimp [A]; linarith [min_le_right (u - 1) (min a b), min_le_right a b],
       by dsimp [B]; linarith [le_max_right (u + 1) (max a b), le_max_right a b]⟩
    have hu_mem : ∀ᶠ v in 𝓝 u, v ∈ Icc A B :=
      Icc_mem_nhds (by dsimp [A]; linarith [min_le_left (u - 1) (min a b)])
        (by dsimp [B]; linarith [le_max_left (u + 1) (max a b)])
    have hleib := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
      one_pos hG_cont hGt_cont hG_deriv hb_mem hu_mem (hasDerivAt_id u)
    simpa [intervalIntegral.integral_same] using hleib
  have hdiff : ∀ u : ℝ, HasDerivAt (F₁ - F₂) 0 u := fun u ↦ by
    simpa using (hd1 u).sub (hd2 u)
  have hconst : (F₁ - F₂) b - (F₁ - F₂) a = 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdiff u)
      (intervalIntegrable_const (a := a) (b := b) (c := (0 : ℝ)))]
    simp
  have hb0 : F₁ b - F₂ b = 0 := by simp [F₁, F₂]
  change (F₁ b - F₂ b) - (F₁ a - F₂ a) = 0 at hconst
  linarith

end VolterraResolvent

/-! ### 2. Inverse Controller Kernels `q(x, y)` and `φ_inv(ξ)`, Resolvents, and Box Bounds -/

section InverseControllerKernels

/-- Inverse translation-invariant controller backstepping PDE kernel `q(x, y)`. -/
@[expose] noncomputable def controllerKernelQ (p : AxonParams) (k₁ k₂ x y : ℝ) : ℝ :=
  volterraResolvent1D (fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0) (x - y)

/-- Inverse controller ODE backstepping kernel `φ_inv(ξ) ∈ ℝ²` from `\eqref{bkst-back}`. -/
@[expose] noncomputable def controllerVarphi (p : AxonParams) (k₁ k₂ ξ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ controllerPhiCorrected p k₁ k₂ ξ i +
    ∫ η in ξ..(0 : ℝ),
      volterraResolvent1D (fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0) (ξ - η) *
        controllerPhiCorrected p k₁ k₂ η i

theorem controllerKernelQ_def (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelQ p k₁ k₂ x y =
      volterraResolvent1D (fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0) (x - y) := rfl

@[simp, grind =]
theorem controllerKernelQ_apply (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelQ p k₁ k₂ x y =
      volterraResolvent1D (fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0) (x - y) := rfl

theorem controllerVarphi_def (p : AxonParams) (k₁ k₂ ξ : ℝ) :
    controllerVarphi p k₁ k₂ ξ = fun i ↦ controllerPhiCorrected p k₁ k₂ ξ i +
      ∫ η in ξ..(0 : ℝ),
        volterraResolvent1D (fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0) (ξ - η) *
          controllerPhiCorrected p k₁ k₂ η i := rfl

@[simp, grind =]
theorem controllerVarphi_apply (p : AxonParams) (k₁ k₂ ξ : ℝ) (i : Fin 2) :
    controllerVarphi p k₁ k₂ ξ i = controllerPhiCorrected p k₁ k₂ ξ i +
      ∫ η in ξ..(0 : ℝ),
        volterraResolvent1D (fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0) (ξ - η) *
          controllerPhiCorrected p k₁ k₂ η i := rfl

private lemma contDiff_kappa0Corrected (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0) := by
  have hφ := contDiff_controllerPhiCorrected p k₁ k₂
  have heq : (fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0) =
      fun ξ ↦ -(1 / p.D) *
        ∑ i : Fin 2, controllerPhiCorrected p k₁ k₂ (ξ - 0) i * plantB p i := by
    ext ξ; simp [controllerKernelKCorrected_apply, dotProduct]
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    ((contDiff_pi.mp hφ i).comp (contDiff_id.sub contDiff_const)).mul contDiff_const)

/-- Global `C²(ℝ²)` regularity of `controllerKernelQ`. -/
theorem contDiff_controllerKernelQ (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (controllerKernelQ p k₁ k₂)) :=
  (contDiff_volterraResolvent1D (contDiff_kappa0Corrected p k₁ k₂)).comp
    (contDiff_fst.sub contDiff_snd)

/-- Global `C²(ℝ)` regularity of `controllerVarphi`. -/
theorem contDiff_controllerVarphi (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (controllerVarphi p k₁ k₂) := by
  have hq1D := contDiff_volterraResolvent1D (contDiff_kappa0Corrected p k₁ k₂)
  have hφ := contDiff_controllerPhiCorrected p k₁ k₂
  rw [contDiff_pi]
  intro i
  refine (contDiff_pi.mp hφ i).add ?_
  have hφi : ContDiff ℝ 2 (fun η ↦ controllerPhiCorrected p k₁ k₂ η i) := contDiff_pi.mp hφ i
  set q₁D := volterraResolvent1D (fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0)
  set φi := fun η ↦ controllerPhiCorrected p k₁ k₂ η i
  have hcomp : ∀ x : ℝ, (∫ η in x..(0 : ℝ), q₁D (x - η) * φi η) =
      -∫ s in (0 : ℝ)..x, q₁D (x - s) * φi s := fun x ↦ intervalIntegral.integral_symm 0 x
  have hd1 : ∀ ξ : ℝ, HasDerivAt (fun x ↦ ∫ η in x..(0 : ℝ), q₁D (x - η) * φi η)
      (-q₁D 0 * φi ξ + ∫ η in ξ..(0 : ℝ), deriv q₁D (ξ - η) * φi η) ξ := by
    intro ξ
    have hd := (hasDerivAt_integral_shift_mul (contDiff_one_of_two hq1D) hφi.continuous ξ).neg
    have hd' : HasDerivAt (fun x ↦ ∫ η in x..(0 : ℝ), q₁D (x - η) * φi η)
        (-(q₁D 0 * φi ξ + ∫ s in (0 : ℝ)..ξ, deriv q₁D (ξ - s) * φi s)) ξ := by
      convert hd using 1
      ext x; exact hcomp x
    rw [intervalIntegral.integral_symm 0 ξ]
    refine hd'.congr_deriv ?_
    ring
  rw [contDiff_two_iff_succ, contDiff_succ_iff_deriv]
  refine ⟨fun ξ ↦ (hd1 ξ).differentiableAt, by simp, ?_⟩
  have hd1_eq : deriv (fun x ↦ ∫ η in x..(0 : ℝ), q₁D (x - η) * φi η) = fun ξ ↦
      -q₁D 0 * φi ξ + ∫ η in ξ..(0 : ℝ), deriv q₁D (ξ - η) * φi η := funext fun ξ ↦ (hd1 ξ).deriv
  rw [hd1_eq]
  refine (contDiff_const.mul (contDiff_one_of_two hφi)).add ?_
  change ContDiff ℝ ((0 : WithTop ℕ∞) + 1)
    (fun ξ ↦ ∫ η in ξ..(0 : ℝ), deriv q₁D (ξ - η) * φi η)
  rw [contDiff_succ_iff_deriv]
  set dq₁D := deriv q₁D
  have hcomp2 : ∀ x : ℝ, (∫ η in x..(0 : ℝ), dq₁D (x - η) * φi η) =
      -∫ s in (0 : ℝ)..x, dq₁D (x - s) * φi s := fun x ↦ intervalIntegral.integral_symm 0 x
  have hd2 : ∀ ξ : ℝ, HasDerivAt (fun x ↦ ∫ η in x..(0 : ℝ), dq₁D (x - η) * φi η)
      (-dq₁D 0 * φi ξ + ∫ η in ξ..(0 : ℝ), deriv dq₁D (ξ - η) * φi η) ξ := by
    intro ξ
    have hd := (hasDerivAt_integral_shift_mul (contDiff_deriv_of_two hq1D) hφi.continuous ξ).neg
    have hd' : HasDerivAt (fun x ↦ ∫ η in x..(0 : ℝ), dq₁D (x - η) * φi η)
        (-(dq₁D 0 * φi ξ + ∫ s in (0 : ℝ)..ξ, deriv dq₁D (ξ - s) * φi s)) ξ := by
      convert hd using 1
      ext x; exact hcomp2 x
    rw [intervalIntegral.integral_symm 0 ξ]
    refine hd'.congr_deriv ?_
    ring
  refine ⟨fun ξ ↦ (hd2 ξ).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero]
  have hd2_eq : deriv (fun x ↦ ∫ η in x..(0 : ℝ), dq₁D (x - η) * φi η) = fun ξ ↦
      -dq₁D 0 * φi ξ + ∫ η in ξ..(0 : ℝ), deriv dq₁D (ξ - η) * φi η := funext fun ξ ↦ (hd2 ξ).deriv
  rw [hd2_eq]
  have h1_cont : Continuous fun ξ ↦ -dq₁D 0 * φi ξ := continuous_const.mul hφi.continuous
  have h2_cont : Continuous fun ξ ↦ ∫ η in ξ..(0 : ℝ), deriv dq₁D (ξ - η) * φi η := by
    have hcomp3 : (fun x ↦ ∫ η in x..(0 : ℝ), deriv dq₁D (x - η) * φi η) =
        fun x ↦ -∫ s in (0 : ℝ)..x, deriv dq₁D (x - s) * φi s :=
      funext fun x ↦ intervalIntegral.integral_symm 0 x
    rw [hcomp3]
    exact (continuous_integral_shift_mul (contDiff_deriv2_of_two hq1D).continuous
      hφi.continuous).neg
  exact h1_cont.add h2_cont

/-- First two-sided Volterra resolvent identity `q(x, y) - k(x, y) = ∫_x^y k(x, σ) q(σ, y) dσ`. -/
theorem controllerKernel_resolvent_kq (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelQ p k₁ k₂ x y - controllerKernelKCorrected p k₁ k₂ x y =
      ∫ σ in x..y, controllerKernelKCorrected p k₁ k₂ x σ * controllerKernelQ p k₁ k₂ σ y := by
  set κ₀ : ℝ → ℝ := fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0
  have hκ₀ : ContDiff ℝ 2 κ₀ := contDiff_kappa0Corrected p k₁ k₂
  have hk_shift : ∀ a b : ℝ, controllerKernelKCorrected p k₁ k₂ a b = κ₀ (a - b) := by
    intro a b; simp [κ₀, controllerKernelKCorrected_apply]
  rw [controllerKernelQ_apply, hk_shift x y, volterraResolvent1D_eq hκ₀ (x - y)]
  have hcomp := intervalIntegral.integral_comp_sub_right (a := x) (b := y)
    (fun s ↦ κ₀ ((x - y) - s) * volterraResolvent1D κ₀ s) y
  have hcongr : (∫ σ in x..y, controllerKernelKCorrected p k₁ k₂ x σ *
      controllerKernelQ p k₁ k₂ σ y) =
      ∫ σ in x..y, κ₀ ((x - y) - (σ - y)) * volterraResolvent1D κ₀ (σ - y) := by
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [hk_shift x σ, controllerKernelQ_apply]
    dsimp only [κ₀]
    ring_nf
  rw [hcongr, hcomp, sub_self, intervalIntegral.integral_symm 0 (x - y)]

/-- Second two-sided Volterra resolvent identity `q(x, y) - k(x, y) = ∫_x^y q(x, σ) k(σ, y) dσ`. -/
theorem controllerKernel_resolvent_qk (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelQ p k₁ k₂ x y - controllerKernelKCorrected p k₁ k₂ x y =
      ∫ σ in x..y, controllerKernelQ p k₁ k₂ x σ * controllerKernelKCorrected p k₁ k₂ σ y := by
  set κ₀ : ℝ → ℝ := fun ξ ↦ controllerKernelKCorrected p k₁ k₂ ξ 0
  have hκ₀ : ContDiff ℝ 2 κ₀ := contDiff_kappa0Corrected p k₁ k₂
  have hk_shift : ∀ a b : ℝ, controllerKernelKCorrected p k₁ k₂ a b = κ₀ (a - b) := by
    intro a b; simp [κ₀, controllerKernelKCorrected_apply]
  rw [controllerKernelQ_apply, hk_shift x y, volterraResolvent1D_eq_comm hκ₀ (x - y)]
  have hcomp := intervalIntegral.integral_comp_sub_right (a := x) (b := y)
    (fun s ↦ volterraResolvent1D κ₀ ((x - y) - s) * κ₀ s) y
  have hcongr : (∫ σ in x..y, controllerKernelQ p k₁ k₂ x σ *
      controllerKernelKCorrected p k₁ k₂ σ y) =
      ∫ σ in x..y, volterraResolvent1D κ₀ ((x - y) - (σ - y)) * κ₀ (σ - y) := by
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [hk_shift σ y, controllerKernelQ_apply]
    dsimp only [κ₀]
    ring_nf
  rw [hcongr, hcomp, sub_self, intervalIntegral.integral_symm 0 (x - y)]

/-- Vector Volterra resolvent identity relating `controllerVarphi` and `controllerPhiCorrected`. -/
theorem controllerVarphi_resolvent (p : AxonParams) (k₁ k₂ ξ : ℝ) :
    controllerVarphi p k₁ k₂ ξ - controllerPhiCorrected p k₁ k₂ ξ =
      fun i ↦ ∫ η in ξ..(0 : ℝ),
        controllerKernelKCorrected p k₁ k₂ ξ η * controllerVarphi p k₁ k₂ η i := by
  ext i
  simp only [Pi.sub_apply, controllerVarphi_apply, add_sub_cancel_left]
  set κ₀ : ℝ → ℝ := fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0
  set q₁D : ℝ → ℝ := volterraResolvent1D κ₀
  set φi : ℝ → ℝ := fun η ↦ controllerPhiCorrected p k₁ k₂ η i
  have hκ₀ : ContDiff ℝ 2 κ₀ := contDiff_kappa0Corrected p k₁ k₂
  have hq₁D : ContDiff ℝ 2 q₁D := contDiff_volterraResolvent1D hκ₀
  have hφi : ContDiff ℝ 2 φi := contDiff_pi.mp (contDiff_controllerPhiCorrected p k₁ k₂) i
  have hinner_cont : Continuous fun η ↦ ∫ ζ in η..(0 : ℝ), q₁D (η - ζ) * φi ζ := by
    have hcd := contDiff_pi.mp (contDiff_controllerVarphi p k₁ k₂) i
    have heq : (fun η ↦ ∫ ζ in η..(0 : ℝ), q₁D (η - ζ) * φi ζ) =
        fun η ↦ controllerVarphi p k₁ k₂ η i - φi η := by
      ext η; simp [controllerVarphi, q₁D, κ₀, φi]
    rw [heq]; exact hcd.continuous.sub hφi.continuous
  have hexp : (∫ η in ξ..(0 : ℝ), controllerKernelKCorrected p k₁ k₂ ξ η *
      controllerVarphi p k₁ k₂ η i) =
      (∫ η in ξ..(0 : ℝ), κ₀ (ξ - η) * φi η) +
      ∫ η in ξ..(0 : ℝ), ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ) := by
    have h1 : ∀ η : ℝ, controllerKernelKCorrected p k₁ k₂ ξ η * controllerVarphi p k₁ k₂ η i =
        κ₀ (ξ - η) * φi η + ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ) := by
      intro η
      have hk : controllerKernelKCorrected p k₁ k₂ ξ η = κ₀ (ξ - η) := by
        simp [κ₀, controllerKernelKCorrected_apply]
      rw [hk, controllerVarphi_apply, mul_add]
      change κ₀ (ξ - η) * φi η +
        κ₀ (ξ - η) * (∫ ζ in η..(0 : ℝ), q₁D (η - ζ) * φi ζ) = _
      rw [← intervalIntegral.integral_const_mul]
    simp_rw [h1]
    have hi1 : IntervalIntegrable (fun η ↦ κ₀ (ξ - η) * φi η) volume ξ 0 :=
      ((hκ₀.continuous.comp (continuous_const.sub continuous_id)).mul
        hφi.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun η ↦ ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ)) volume ξ 0 := by
      have hcongr : (fun η ↦ ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ)) =
          fun η ↦ κ₀ (ξ - η) * (∫ ζ in η..(0 : ℝ), q₁D (η - ζ) * φi ζ) :=
        funext fun η ↦ intervalIntegral.integral_const_mul _ _
      rw [hcongr]
      exact ((hκ₀.continuous.comp (continuous_const.sub continuous_id)).mul
        hinner_cont).intervalIntegrable _ _
    exact intervalIntegral.integral_add hi1 hi2
  have hswap : (∫ η in ξ..(0 : ℝ), ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ)) =
      ∫ ζ in ξ..(0 : ℝ), (∫ η in ξ..ζ, κ₀ (ξ - η) * q₁D (η - ζ)) * φi ζ := by
    have hf_cont : Continuous (Function.uncurry fun η ζ ↦ κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ)) :=
      (hκ₀.continuous.comp (continuous_const.sub continuous_fst)).mul
        ((hq₁D.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (hφi.continuous.comp continuous_snd))
    rw [integral_triangle_swap hf_cont ξ 0]
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    have hcongr : (∫ η in ξ..ζ, κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ)) =
        ∫ η in ξ..ζ, (κ₀ (ξ - η) * q₁D (η - ζ)) * φi ζ :=
      intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_mul_const]
  have hdiff_id : (fun ζ ↦ (∫ η in ξ..ζ, κ₀ (ξ - η) * q₁D (η - ζ)) * φi ζ) =
      fun ζ ↦ (q₁D (ξ - ζ) - κ₀ (ξ - ζ)) * φi ζ := by
    ext ζ
    have hk : controllerKernelKCorrected p k₁ k₂ ξ ζ = κ₀ (ξ - ζ) := by
      simp [κ₀, controllerKernelKCorrected_apply]
    have hres := controllerKernel_resolvent_kq p k₁ k₂ ξ ζ
    simp only [controllerKernelQ_apply, hk] at hres
    have hres' : q₁D (ξ - ζ) - κ₀ (ξ - ζ) = ∫ σ in ξ..ζ, κ₀ (ξ - σ) * q₁D (σ - ζ) := by
      simpa [q₁D, κ₀] using hres
    rw [← hres']
  calc (∫ η in ξ..(0 : ℝ), q₁D (ξ - η) * φi η)
      = (∫ η in ξ..(0 : ℝ), κ₀ (ξ - η) * φi η) +
          ∫ η in ξ..(0 : ℝ), ∫ ζ in η..(0 : ℝ), κ₀ (ξ - η) * (q₁D (η - ζ) * φi ζ) := by
        rw [hswap, hdiff_id, ← intervalIntegral.integral_add
          (f := fun η ↦ κ₀ (ξ - η) * φi η) (g := fun η ↦ (q₁D (ξ - η) - κ₀ (ξ - η)) * φi η)
          (((hκ₀.continuous.comp (continuous_const.sub continuous_id)).mul
            hφi.continuous).intervalIntegrable _ _)
          ((((hq₁D.continuous.sub hκ₀.continuous).comp (continuous_const.sub continuous_id)).mul
            hφi.continuous).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun ζ _ ↦ by ring
    _ = _ := hexp.symm

/-- Uniform box bounds on `[0, l_bar]²` and `[-l_bar, l_bar]` for `k`, `q`, `φ`, and `φ_inv`. -/
theorem controllerKernel_box_bounds (p : AxonParams) (k₁ k₂ l_bar : ℝ) :
    let k := Function.uncurry (controllerKernelKCorrected p k₁ k₂)
    let q := Function.uncurry (controllerKernelQ p k₁ k₂)
    let φ := controllerPhiCorrected p k₁ k₂
    let ψ := controllerVarphi p k₁ k₂
    ∃ M : ℝ, 0 < M ∧
      (∀ r ∈ Icc 0 l_bar ×ˢ Icc 0 l_bar,
        |k r| ≤ M ∧ |partialFst k r| ≤ M ∧ |partialSnd k r| ≤ M ∧
        |partialFst (partialSnd k) r| ≤ M ∧
        |q r| ≤ M ∧ |partialFst q r| ≤ M ∧ |partialSnd q r| ≤ M) ∧
      (∀ ξ ∈ Icc (-l_bar) l_bar, ∀ i : Fin 2,
        |φ ξ i| ≤ M ∧ |deriv φ ξ i| ≤ M ∧ |deriv (deriv φ) ξ i| ≤ M ∧
        |ψ ξ i| ≤ M ∧ |deriv ψ ξ i| ≤ M) := by
  intro k q φ ψ
  have hk2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) k := contDiff_controllerKernelKCorrected p k₁ k₂
  have hq2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) q := contDiff_controllerKernelQ p k₁ k₂
  have hφ2 : ContDiff ℝ 2 φ := contDiff_controllerPhiCorrected p k₁ k₂
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_controllerVarphi p k₁ k₂
  have hky1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (partialSnd k) :=
    contDiffOn_univ.mp (hk2.contDiffOn.partialSnd isOpen_univ)
  have hB : IsCompact (Icc 0 l_bar ×ˢ Icc 0 l_bar) := isCompact_Icc.prod isCompact_Icc
  have hI : IsCompact (Icc (-l_bar) l_bar) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hB.exists_bound_of_continuousOn (f := k) hk2.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hB.exists_bound_of_continuousOn (f := partialFst k)
    (contDiffOn_univ.mp (hk2.contDiffOn.partialFst isOpen_univ) |>.continuous.continuousOn)
  obtain ⟨M₃, hM₃⟩ :=
    hB.exists_bound_of_continuousOn (f := partialSnd k) hky1.continuous.continuousOn
  obtain ⟨M₄, hM₄⟩ := hB.exists_bound_of_continuousOn (f := partialFst (partialSnd k))
    (contDiffOn_univ.mp (hky1.contDiffOn.partialFst isOpen_univ) |>.continuous.continuousOn)
  obtain ⟨M₅, hM₅⟩ := hB.exists_bound_of_continuousOn (f := q) hq2.continuous.continuousOn
  obtain ⟨M₆, hM₆⟩ := hB.exists_bound_of_continuousOn (f := partialFst q)
    (contDiffOn_univ.mp (hq2.contDiffOn.partialFst isOpen_univ) |>.continuous.continuousOn)
  obtain ⟨M₇, hM₇⟩ := hB.exists_bound_of_continuousOn (f := partialSnd q)
    (contDiffOn_univ.mp (hq2.contDiffOn.partialSnd isOpen_univ) |>.continuous.continuousOn)
  obtain ⟨M₈, hM₈⟩ := hI.exists_bound_of_continuousOn (f := φ) hφ2.continuous.continuousOn
  obtain ⟨M₉, hM₉⟩ := hI.exists_bound_of_continuousOn (f := deriv φ)
    (contDiff_deriv_of_two hφ2).continuous.continuousOn
  obtain ⟨M₁₀, hM₁₀⟩ := hI.exists_bound_of_continuousOn (f := deriv (deriv φ))
    (contDiff_deriv2_of_two hφ2).continuous.continuousOn
  obtain ⟨M₁₁, hM₁₁⟩ := hI.exists_bound_of_continuousOn (f := ψ) hψ2.continuous.continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := hI.exists_bound_of_continuousOn (f := deriv ψ)
    (contDiff_deriv_of_two hψ2).continuous.continuousOn
  set B₁ : ℝ := max (max M₁ M₂) (max M₃ M₄)
  set B₂ : ℝ := max (max M₅ M₆) (max M₇ M₈)
  set B₃ : ℝ := max (max M₉ M₁₀) (max M₁₁ M₁₂)
  set M : ℝ := max 1 (max B₁ (max B₂ B₃))
  have hb₁ : B₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hb₂ : B₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hb₃ : B₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_, fun ξ hξ i ↦ ?_⟩
  · exact ⟨(Real.norm_eq_abs _ ▸ hM₁ r hr).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans hb₁),
      (Real.norm_eq_abs _ ▸ hM₂ r hr).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans hb₁),
      (Real.norm_eq_abs _ ▸ hM₃ r hr).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hb₁),
      (Real.norm_eq_abs _ ▸ hM₄ r hr).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hb₁),
      (Real.norm_eq_abs _ ▸ hM₅ r hr).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans hb₂),
      (Real.norm_eq_abs _ ▸ hM₆ r hr).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans hb₂),
      (Real.norm_eq_abs _ ▸ hM₇ r hr).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hb₂)⟩
  · have hi : ∀ v : Fin 2 → ℝ, |v i| ≤ ‖v‖ := fun v ↦ by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    exact ⟨(hi _).trans ((hM₈ ξ hξ).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hb₂)),
      (hi _).trans ((hM₉ ξ hξ).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans hb₃)),
      (hi _).trans ((hM₁₀ ξ hξ).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans hb₃)),
      (hi _).trans ((hM₁₁ ξ hξ).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hb₃)),
      (hi _).trans ((hM₁₂ ξ hξ).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hb₃))⟩

end InverseControllerKernels

end Papers.arxiv_2203_16733

end
