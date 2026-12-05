module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.ConservationLaws
public import Papers.arxiv_2202_07110.EnergyUniqueness
public import Papers.arxiv_2202_07110.LagrangianODE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Unique Continuation and Support Rigidity for arXiv:2202.07110

This module formalizes (under standard Lean axioms) Section 6 and Theorems 2.3, 2.4, and 6.1 of
`arXiv:2202.07110`:
1. The sharp repair of Proposition 6.1 (`prop6_1`) together with the genuine-carrier
   counterexample (`prop6_1_b_zero_counterexample`, `prop6_1_b_zero_counterexample_strong`)
   showing that at `b = 0, p = 1` nonzero constant solutions satisfy `f_t ≡ 0` and
   `Λ⁻² f_t ≡ 0` (`template.tex:532-549`).
2. Corollary 6.1 (`cor6_1`, `cor6_1_strong`) via $H^{s-1}$ energy uniqueness (`template.tex:551`).
3. Proposition 6.2 (`prop6_2_core`, `prop6_2`, handling both `b > 0` and constant-solution
   persistence at `b = 0`) (`template.tex:561-570`).
4. Theorems 2.3 and 2.4 (`thm2_3`, `thm2_4`, `thm2_4'`) on unique continuation from vanishing
   on a spatial interval or a space-time cylinder (`template.tex:225-239`).
5. Theorem 6.1 (`thm6_1`, `thm6_1_ici`) on non-compactness of the support in $[0, T) \times
   \mathbb{S}$ and $[0, \infty) \times \mathbb{S}$ (`template.tex:601-609`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Basic Zero, Constant, and Sign Helpers -/

section Helpers

@[simp]
theorem nonlocalDensity_zero (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (x : ℝ) :
    nonlocalDensity b c p hs 0 x = 0 := by
  rw [nonlocalDensity_apply, fracEval_zero, map_zero, fracEval_zero]
  simp [zero_pow (Nat.succ_ne_zero p)]

@[simp]
theorem nonlocalInvDensity_zero (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (x : ℝ) :
    nonlocalInvDensity b c p hs 0 x = 0 := by
  have hfun : nonlocalDensity b c p hs 0 = 0 := funext (nonlocalDensity_zero b c p hs)
  rw [nonlocalInvDensity_apply, hfun, Fourier.unitHelmholtzConv_zero]

@[simp]
theorem nonlocalFlux_zero (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (x : ℝ) :
    nonlocalFlux b c p hs 0 x = 0 := by
  have hfun : nonlocalDensity b c p hs 0 = 0 := funext (nonlocalDensity_zero b c p hs)
  rw [nonlocalFlux_apply, hfun, Fourier.unitHelmholtzDerivConv_zero]

private lemma nonlocalDensity_constFrac_of_b_zero (c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (α x : ℝ) : nonlocalDensity 0 c p hs (constFrac s α) x = 0 := by
  rw [nonlocalDensity_apply, fracDeriv_constFrac hs α, fracEval_zero, zero_pow (by norm_num),
    mul_zero, zero_div, zero_mul, add_zero]

private lemma eq_constFrac_of_fracDeriv_eq_zero {s : ℝ} (hs : 3 / 2 < s)
    {w : RealFracSobolev (Fin 1) s} (hd : fracDeriv hs w = 0) :
    w = constFrac s (fracEval s w 0) := by
  have hder : ∀ x : ℝ, HasDerivAt (fracEval s w) 0 x := fun x ↦ by
    have h := hasDerivAt_fracEval hs w x
    rwa [hd, fracEval_zero] at h
  have hconst : ∀ x : ℝ, fracEval s w x = fracEval s w 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hder y).differentiableAt) (fun y ↦ (hder y).deriv) x 0
  refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
  rw [hconst x, fracEval_constFrac (by linarith : 1 / 2 < s)]

private lemma eq_zero_of_fracDeriv_eq_zero_of_eval_eq_zero {s : ℝ} (hs : 3 / 2 < s)
    {w : RealFracSobolev (Fin 1) s} (hd : fracDeriv hs w = 0) {x₀ : ℝ}
    (hx₀ : fracEval s w x₀ = 0) : w = 0 := by
  have hder : ∀ x : ℝ, HasDerivAt (fracEval s w) 0 x := fun x ↦ by
    have h := hasDerivAt_fracEval hs w x
    rwa [hd, fracEval_zero] at h
  have hconst : ∀ x : ℝ, fracEval s w x = fracEval s w x₀ := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hder y).differentiableAt) (fun y ↦ (hder y).deriv) x x₀
  refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
  rw [hconst x, hx₀, fracEval_zero]

private lemma toRealFracSobolev_eq_zero_iff (w : PeriodicSobolev 1 1 3) :
    w.toRealFracSobolev = 0 ↔ w = 0 := by
  constructor
  · intro hw
    have h := congrArg (RealFracSobolev.toPeriodicSobolev (m := 3)) hw
    simpa only [RealFracSobolev.toPeriodicSobolev_toRealFracSobolev, map_zero] using h
  · intro hw; rw [hw, map_zero]

private lemma nonlocalInvDensity_eq_zero_iff_of_nonSignChanging {b c : ℝ} {p : ℕ} {s : ℝ}
    (hs : 3 / 2 < s) {w : RealFracSobolev (Fin 1) s}
    (hsign : NonSignChanging (nonlocalDensity b c p hs w)) :
    (∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
      (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0) := by
  constructor
  · intro hf x
    have hfun : nonlocalDensity b c p hs w = 0 := funext hf
    rw [nonlocalInvDensity_apply, hfun, Fourier.unitHelmholtzConv_zero]
  · intro hg x
    have hc : Continuous (nonlocalDensity b c p hs w) := continuous_nonlocalDensity b c p hs w
    have hper : Function.Periodic (nonlocalDensity b c p hs w) 1 :=
      periodic_nonlocalDensity b c p hs w
    rcases (nonSignChanging_iff _).mp hsign with hnn | hnp
    · exact Fourier.eq_zero_of_unitHelmholtzConv_eq_zero hc hper hnn
        (by simpa only [nonlocalInvDensity_apply] using hg 0) x
    · have h0 : Fourier.unitHelmholtzConv (-nonlocalDensity b c p hs w) 0 = 0 := by
        rw [show -nonlocalDensity b c p hs w = (-1 : ℝ) • nonlocalDensity b c p hs w by
            ext y; simp,
          Fourier.unitHelmholtzConv_smul, show Fourier.unitHelmholtzConv _ 0 =
            nonlocalInvDensity b c p hs w 0 from (nonlocalInvDensity_apply _ _ _ _ _ _).symm,
          hg 0, mul_zero]
      have hneg := Fourier.eq_zero_of_unitHelmholtzConv_eq_zero hc.neg
        (fun y ↦ by simp [hper y]) (fun y ↦ neg_nonneg.mpr (hnp y)) h0 x
      simpa using hneg

private lemma isH2_coeffs_pos {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p)
    (h2 : IsH2 b c p) : 0 < (3 * (p : ℝ) * c - b) / 2 ∧ 0 < b / ((p : ℝ) + 1) := by
  rw [isH2_iff] at h2
  have hp : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hparams.one_le_p
  have hc : 0 < c := hparams.pos_c
  subst h2
  constructor
  · rw [show (3 * (p : ℝ) * c - (p : ℝ) * c) / 2 = (p : ℝ) * c by ring]
    positivity
  · positivity

end Helpers

/-! ### 2. Proposition 6.1: `b = 0` Counterexample and Sharp Repair (`template.tex:532-549`) -/

section Prop61

/-- **Counterexample to literal Proposition 6.1 at `b = 0, p = 1` (`template.tex:540`)**:
at `b = 0, c = 1, p = 1` (which satisfies `StandingParams 0 1 1` and `IsH1 0 1 1`), the
nonzero constant solution `u(t, ·) ≡ 1` has vanishing `nonlocalDensity` and
`nonlocalInvDensity` everywhere for every `s > 3 / 2`. -/
theorem prop6_1_b_zero_counterexample {s : ℝ} (hs : 3 / 2 < s) :
    StandingParams 0 1 1 ∧ IsH1 0 1 1 ∧
      ∃ u : ℝ → RealFracSobolev (Fin 1) s,
        IsNonlocalSolutionOn 0 1 1 hs Set.univ u ∧
        u 0 ≠ 0 ∧
        (∀ t x : ℝ, nonlocalDensity 0 1 1 hs (u t) x = 0) ∧
        (∀ t x : ℝ, nonlocalInvDensity 0 1 1 hs (u t) x = 0) := by
  refine ⟨(standingParams_iff 0 1 1).mpr ⟨le_rfl, zero_lt_one, le_rfl⟩,
    (isH1_iff 0 1 1).mpr ⟨rfl, le_rfl, by norm_num⟩,
    fun _ ↦ constFrac s 1, constFrac_isNonlocalSolutionOn 0 1 1 hs 1 Set.univ, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (fun w ↦ fracEval s w 0) h0
    rw [fracEval_constFrac (by linarith : 1 / 2 < s), fracEval_zero] at hev
    exact one_ne_zero hev
  · intro _ x
    exact nonlocalDensity_constFrac_of_b_zero 1 1 hs 1 x
  · intro _ x
    have hfun : nonlocalDensity 0 1 1 hs (constFrac s 1) = 0 :=
      funext (nonlocalDensity_constFrac_of_b_zero 1 1 hs 1)
    rw [nonlocalInvDensity_apply, hfun, Fourier.unitHelmholtzConv_zero]

/-- Strong $H^3(\mathbb{S})$ constant-`1` witness to the `b = 0` failure of literal
Proposition 6.1 (`template.tex:540`). -/
theorem prop6_1_b_zero_counterexample_strong :
    StandingParams 0 1 1 ∧ IsH1 0 1 1 ∧
      ∃ u : ℝ → PeriodicSobolev 1 1 3,
        IsStrongSolutionOn 0 1 1 Set.univ u ∧
        u 0 ≠ 0 ∧
        (∀ t x : ℝ,
          nonlocalDensity 0 1 1 (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
            (u t).toRealFracSobolev x = 0) ∧
        (∀ t x : ℝ,
          nonlocalInvDensity 0 1 1 (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
            (u t).toRealFracSobolev x = 0) := by
  refine ⟨(standingParams_iff 0 1 1).mpr ⟨le_rfl, zero_lt_one, le_rfl⟩,
    (isH1_iff 0 1 1).mpr ⟨rfl, le_rfl, by norm_num⟩,
    fun _ ↦ PeriodicSobolev.const 3 1, const_isStrongSolutionOn 0 1 1 1 Set.univ, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (fun w ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w 0) h0
    rw [PeriodicSobolev.evalLift_const, PeriodicSobolev.evalLift_zero] at hev
    exact one_ne_zero hev
  · intro _ x
    rw [toRealFracSobolev_const (by omega : 1 ≤ 3)]
    exact nonlocalDensity_constFrac_of_b_zero 1 1 _ 1 x
  · intro _ x
    rw [toRealFracSobolev_const (by omega : 1 ≤ 3)]
    have hfun : nonlocalDensity 0 1 1 (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
        (constFrac (3 : ℕ) 1) = 0 :=
      funext (nonlocalDensity_constFrac_of_b_zero 1 1 _ 1)
    rw [nonlocalInvDensity_apply, hfun, Fourier.unitHelmholtzConv_zero]

/-- Sharp Proposition 6.1 in the **H1** regime (`p = 1`, `0 ≤ b ≤ 3c`, `s > 3 / 2`). -/
theorem prop6_1_isH1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h1 : IsH1 b c p)
    {s : ℝ} (hs : 3 / 2 < s) (w : RealFracSobolev (Fin 1) s) :
    (∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x) ∧
      ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
        (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0)) ∧
      (0 < b → ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ w = 0)) ∧
      (b = 0 → ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ fracDeriv hs w = 0)) := by
  have h1' := (isH1_iff b c p).mp h1
  have hnn : ∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x := fun x ↦ by
    rw [nonlocalDensity_eq_of_isH1 h1 hs w x]
    have h3c : 0 ≤ (3 * c - b) / 2 := by linarith [h1'.2.2]
    have hb2 : 0 ≤ b / 2 := by linarith [h1'.2.1]
    positivity
  have hinv := nonlocalInvDensity_eq_zero_iff_of_nonSignChanging hs
    ((nonSignChanging_iff _).mpr (Or.inl hnn))
  refine ⟨hnn, hinv, fun hb_pos ↦ ?_, fun hb0 ↦ ?_⟩
  · constructor
    · intro hf
      refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
      have hx := hf x
      rw [nonlocalDensity_eq_of_isH1 h1 hs w x] at hx
      have hterm1 : 0 ≤ ((3 * c - b) / 2) * (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 := by
        have h3c : 0 ≤ (3 * c - b) / 2 := by linarith [h1'.2.2]
        positivity
      have hterm2 : 0 ≤ (b / 2) * (fracEval s w x) ^ 2 := by positivity
      have hb2_zero : (b / 2) * (fracEval s w x) ^ 2 = 0 := by linarith
      have hsq : (fracEval s w x) ^ 2 = 0 :=
        (mul_eq_zero.mp hb2_zero).resolve_left (by linarith)
      rw [sq_eq_zero_iff.mp hsq, fracEval_zero]
    · intro hw x; rw [hw, nonlocalDensity_zero]
  · constructor
    · intro hf
      refine fracEval_injective (by linarith : 1 / 2 < s - 1) (funext fun x ↦ ?_)
      have hx := hf x
      rw [nonlocalDensity_eq_of_isH1 h1 hs w x, hb0, sub_zero, zero_div, zero_mul, add_zero] at hx
      have hc : (3 * c / 2) ≠ 0 := by linarith [hparams.pos_c]
      have hsq : (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 = 0 :=
        (mul_eq_zero.mp hx).resolve_left hc
      rw [sq_eq_zero_iff.mp hsq, fracEval_zero]
    · intro hd x
      rw [nonlocalDensity_eq_of_isH1 h1 hs w x, hb0, hd, fracEval_zero, zero_pow (by norm_num),
        mul_zero, zero_div, zero_mul, add_zero]

/-- Proposition 6.1 in the **H2** odd-`p` regime (`b = p * c`, `Odd p`, `s > 3 / 2`). -/
theorem prop6_1_isH2_odd {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h2 : IsH2 b c p)
    (hodd : Odd p) {s : ℝ} (hs : 3 / 2 < s) (w : RealFracSobolev (Fin 1) s) :
    (∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x) ∧
      ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
        (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0)) ∧
      ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ w = 0) := by
  obtain ⟨hc1, hc2⟩ := isH2_coeffs_pos hparams h2
  rcases hodd with ⟨k, rfl⟩
  have hpow1 : ∀ x : ℝ, 0 ≤ (fracEval s w x) ^ (2 * k + 1 - 1) := fun x ↦ by
    rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) k
  have hpow2 : ∀ x : ℝ, 0 ≤ (fracEval s w x) ^ (2 * k + 1 + 1) := fun x ↦ by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) (k + 1)
  have hnn : ∀ x : ℝ, 0 ≤ nonlocalDensity b c (2 * k + 1) hs w x := fun x ↦ by
    rw [nonlocalDensity_apply]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hc1.le (hpow1 x)) (sq_nonneg _))
      (mul_nonneg hc2.le (hpow2 x))
  have hinv := nonlocalInvDensity_eq_zero_iff_of_nonSignChanging hs
    ((nonSignChanging_iff _).mpr (Or.inl hnn))
  refine ⟨hnn, hinv, ⟨fun hf ↦ ?_, fun hw x ↦ by rw [hw, nonlocalDensity_zero]⟩⟩
  refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
  have hx := hf x
  rw [nonlocalDensity_apply] at hx
  have hterm1 : 0 ≤ ((3 * ((2 * k + 1 : ℕ) : ℝ) * c - b) / 2) *
      (fracEval s w x) ^ (2 * k + 1 - 1) * (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 :=
    mul_nonneg (mul_nonneg hc1.le (hpow1 x)) (sq_nonneg _)
  have hterm2 : 0 ≤ (b / (((2 * k + 1 : ℕ) : ℝ) + 1)) * (fracEval s w x) ^ (2 * k + 1 + 1) :=
    mul_nonneg hc2.le (hpow2 x)
  have hzero2 : (b / (((2 * k + 1 : ℕ) : ℝ) + 1)) * (fracEval s w x) ^ (2 * k + 1 + 1) = 0 := by
    linarith
  have hpow_zero : (fracEval s w x) ^ (2 * k + 1 + 1) = 0 :=
    (mul_eq_zero.mp hzero2).resolve_left hc2.ne'
  have hx0 : fracEval s w x = 0 := by
    by_contra hne
    exact pow_ne_zero (2 * k + 1 + 1) hne hpow_zero
  rw [hx0, fracEval_zero]

/-- Proposition 6.1 in the **H2** even-`p` regime for any non-sign-changing `w` at any
supercritical order `s > 3 / 2`. -/
theorem prop6_1_isH2_even_of_nonSignChanging {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p)
    (h2 : IsH2 b c p) (heven : Even p) {s : ℝ} (hs : 3 / 2 < s)
    {w : RealFracSobolev (Fin 1) s} (hw : NonSignChanging (fracEval s w)) :
    ((∀ x : ℝ, 0 ≤ fracEval s w x) → ∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x) ∧
      ((∀ x : ℝ, fracEval s w x ≤ 0) → ∀ x : ℝ, nonlocalDensity b c p hs w x ≤ 0) ∧
      NonSignChanging (nonlocalDensity b c p hs w) ∧
      ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
        (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0)) ∧
      ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ w = 0) := by
  obtain ⟨hc1, hc2⟩ := isH2_coeffs_pos hparams h2
  rcases heven with ⟨r, rfl⟩
  have hr : r ≠ 0 := by have := hparams.one_le_p; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Nat.succ_eq_add_one] at hk
  subst hk
  have hnn_imp : (∀ x : ℝ, 0 ≤ fracEval s w x) →
      ∀ x : ℝ, 0 ≤ nonlocalDensity b c ((k + 1) + (k + 1)) hs w x :=
    fun hwnn x ↦ by
      rw [nonlocalDensity_apply]
      exact add_nonneg
        (mul_nonneg (mul_nonneg hc1.le (pow_nonneg (hwnn x) _)) (sq_nonneg _))
        (mul_nonneg hc2.le (pow_nonneg (hwnn x) _))
  have hnp_imp : (∀ x : ℝ, fracEval s w x ≤ 0) →
      ∀ x : ℝ, nonlocalDensity b c ((k + 1) + (k + 1)) hs w x ≤ 0 :=
    fun hwnp x ↦ by
      rw [nonlocalDensity_apply]
      have hp1 : (fracEval s w x) ^ ((k + 1) + (k + 1) - 1) ≤ 0 := by
        rw [show (k + 1) + (k + 1) - 1 = 2 * k + 1 by omega, pow_succ', pow_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (hwnp x) (pow_nonneg (sq_nonneg _) k)
      have hp2 : (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) ≤ 0 := by
        rw [show (k + 1) + (k + 1) + 1 = 2 * (k + 1) + 1 by omega, pow_succ', pow_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (hwnp x) (pow_nonneg (sq_nonneg _) (k + 1))
      have ht1 : ((3 * (((k + 1) + (k + 1) : ℕ) : ℝ) * c - b) / 2) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) - 1) *
          (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc1.le hp1) (sq_nonneg _)
      have ht2 : (b / ((((k + 1) + (k + 1) : ℕ) : ℝ) + 1)) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc2.le hp2
      exact add_nonpos ht1 ht2
  have hsign_f : NonSignChanging (nonlocalDensity b c ((k + 1) + (k + 1)) hs w) := by
    rw [nonSignChanging_iff] at hw ⊢
    rcases hw with hwnn | hwnp
    · exact Or.inl (hnn_imp hwnn)
    · exact Or.inr (hnp_imp hwnp)
  have hinv := nonlocalInvDensity_eq_zero_iff_of_nonSignChanging hs hsign_f
  refine ⟨hnn_imp, hnp_imp, hsign_f, hinv,
    ⟨fun hf ↦ ?_, fun h0 x ↦ by rw [h0, nonlocalDensity_zero]⟩⟩
  refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
  have hx := hf x
  rw [nonlocalDensity_apply] at hx
  have hzero2 : (b / ((((k + 1) + (k + 1) : ℕ) : ℝ) + 1)) *
      (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) = 0 := by
    rcases (nonSignChanging_iff _).mp hw with hwnn | hwnp
    · have ht1 : 0 ≤ ((3 * (((k + 1) + (k + 1) : ℕ) : ℝ) * c - b) / 2) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) - 1) *
          (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 :=
        mul_nonneg (mul_nonneg hc1.le (pow_nonneg (hwnn x) _)) (sq_nonneg _)
      have ht2 : 0 ≤ (b / ((((k + 1) + (k + 1) : ℕ) : ℝ) + 1)) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) :=
        mul_nonneg hc2.le (pow_nonneg (hwnn x) _)
      linarith
    · have hp1 : (fracEval s w x) ^ ((k + 1) + (k + 1) - 1) ≤ 0 := by
        rw [show (k + 1) + (k + 1) - 1 = 2 * k + 1 by omega, pow_succ', pow_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (hwnp x) (pow_nonneg (sq_nonneg _) k)
      have hp2 : (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) ≤ 0 := by
        rw [show (k + 1) + (k + 1) + 1 = 2 * (k + 1) + 1 by omega, pow_succ', pow_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (hwnp x) (pow_nonneg (sq_nonneg _) (k + 1))
      have ht1 : ((3 * (((k + 1) + (k + 1) : ℕ) : ℝ) * c - b) / 2) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) - 1) *
          (fracEval (s - 1) (fracDeriv hs w) x) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc1.le hp1) (sq_nonneg _)
      have ht2 : (b / ((((k + 1) + (k + 1) : ℕ) : ℝ) + 1)) *
          (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc2.le hp2
      linarith
  have hpow_zero : (fracEval s w x) ^ ((k + 1) + (k + 1) + 1) = 0 :=
    (mul_eq_zero.mp hzero2).resolve_left hc2.ne'
  have hx0 : fracEval s w x = 0 := by
    by_contra hne
    exact pow_ne_zero ((k + 1) + (k + 1) + 1) hne hpow_zero
  rw [hx0, fracEval_zero]

/-- **Sharp Proposition 6.1 (`prop6.1`, `template.tex:532-549`)**: sign and vanishing rigidity for
the nonlocal density `f_t` and `Λ⁻² f_t` in the `H1`, `H2`-odd, and `H2`-even-`H^3` regimes
(repairing the `b = 0` overclaim in `template.tex:540` documented in
`prop6_1_b_zero_counterexample`). -/
theorem prop6_1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {s : ℝ} (hs : 3 / 2 < s) :
    (IsH1 b c p → ∀ w : RealFracSobolev (Fin 1) s,
      (∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x) ∧
        ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
          (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0)) ∧
        (0 < b → ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ w = 0)) ∧
        (b = 0 → ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ fracDeriv hs w = 0))) ∧
    (IsH2 b c p → Odd p → ∀ w : RealFracSobolev (Fin 1) s,
      (∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs w x) ∧
        ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔
          (∀ x : ℝ, nonlocalInvDensity b c p hs w x = 0)) ∧
        ((∀ x : ℝ, nonlocalDensity b c p hs w x = 0) ↔ w = 0)) ∧
    (IsH2 b c p → Even p → ∀ {T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3},
      IsStrongSolutionOn b c p (Ico 0 T) u →
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
      ∀ t ∈ Ico 0 T,
        let hs3 : (3 / 2 : ℝ) < (3 : ℕ) := by norm_num
        ((∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
            ∀ x : ℝ, 0 ≤ nonlocalDensity b c p hs3 (u t).toRealFracSobolev x) ∧
          ((∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
            ∀ x : ℝ, nonlocalDensity b c p hs3 (u t).toRealFracSobolev x ≤ 0) ∧
          NonSignChanging (nonlocalDensity b c p hs3 (u t).toRealFracSobolev) ∧
          ((∀ x : ℝ, nonlocalDensity b c p hs3 (u t).toRealFracSobolev x = 0) ↔
            (∀ x : ℝ, nonlocalInvDensity b c p hs3 (u t).toRealFracSobolev x = 0)) ∧
          ((∀ x : ℝ, nonlocalDensity b c p hs3 (u t).toRealFracSobolev x = 0) ↔ u t = 0)) := by
  refine ⟨fun h1 w ↦ prop6_1_isH1 hparams h1 hs w,
    fun h2 hodd w ↦ prop6_1_isH2_odd hparams h2 hodd hs w,
    fun h2 heven T u hu hm0 t ht ↦ ?_⟩
  have hs3 : (3 / 2 : ℝ) < (3 : ℕ) := by norm_num
  have hcor := cor3_1 hparams hu
  have hns : NonSignChanging (fracEval (3 : ℕ) (u t).toRealFracSobolev) := by
    rw [show fracEval (3 : ℕ) (u t).toRealFracSobolev =
        PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) from
      funext (fracEval_toRealFracSobolev (by omega : 1 ≤ 3) (u t))]
    exact hcor.2.2 hm0 t ht
  have hmain := prop6_1_isH2_even_of_nonSignChanging hparams h2 heven hs3 hns
  refine ⟨fun hm_nn x ↦ hmain.1 (fun y ↦ ?_) x, fun hm_np x ↦ hmain.2.1 (fun y ↦ ?_) x,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.trans (toRealFracSobolev_eq_zero_iff (u t))⟩
  · rw [fracEval_toRealFracSobolev (by omega : 1 ≤ 3)]
    exact hcor.1 hm_nn t ht y
  · rw [fracEval_toRealFracSobolev (by omega : 1 ≤ 3)]
    exact hcor.2.1 hm_np t ht y

end Prop61

/-! ### 3. Corollary 6.1 and Proposition 6.2 (`template.tex:551-570`) -/

section Cor61AndProp62

/-- **Corollary 6.1 (`cor6.1`, `template.tex:551-559`)**: any nonlocal solution of `(6.0.5)` on
`[0, T)` vanishing at some `t_star ∈ [0, T)` vanishes identically on `[0, T)`, along with its
nonlocal density `f_t` and nonlocal flux `F_t`. -/
theorem cor6_1 {b c : ℝ} {p : ℕ} {s : ℝ} (hs : 3 / 2 < s) {T : ℝ}
    {u : ℝ → RealFracSobolev (Fin 1) s} (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u)
    {t_star : ℝ} (ht_star : t_star ∈ Ico 0 T) (hu_zero : u t_star = 0) :
    (∀ t ∈ Ico 0 T, u t = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalDensity b c p hs (u t) x = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalFlux b c p hs (u t) x = 0) := by
  have hz : ∀ t ∈ Ico 0 T, u t = 0 :=
    eq_zero_of_isNonlocalSolutionOn_eq_zero_at hu (convex_Ico 0 T) ht_star hu_zero
  refine ⟨hz, fun t ht x ↦ by rw [hz t ht, nonlocalDensity_zero],
    fun t ht x ↦ by rw [hz t ht, nonlocalFlux_zero]⟩

/-- Strong $H^3(\mathbb{S})$ version of Corollary 6.1. -/
theorem cor6_1_strong {b c : ℝ} {p : ℕ} {T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p (Ico 0 T) u) {t_star : ℝ} (ht_star : t_star ∈ Ico 0 T)
    (hu_zero : u t_star = 0) :
    (∀ t ∈ Ico 0 T, u t = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ,
        nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t).toRealFracSobolev x = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ,
        nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t).toRealFracSobolev x = 0) := by
  have hz : ∀ t ∈ Ico 0 T, u t = 0 :=
    eq_zero_of_isStrongSolutionOn_eq_zero_at hu (convex_Ico 0 T) ht_star hu_zero
  refine ⟨hz, fun t ht x ↦ by rw [hz t ht, map_zero, nonlocalDensity_zero],
    fun t ht x ↦ by rw [hz t ht, map_zero, nonlocalFlux_zero]⟩

private lemma eq_zero_of_continuous_nonneg_integral_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ x : ℝ, 0 ≤ g x) {x₀ x₁ : ℝ} (hx : x₀ < x₁) (hint : ∫ x in x₀..x₁, g x = 0) :
    g x₀ = 0 := by
  by_contra hne
  have hg0 : 0 < g x₀ := lt_of_le_of_ne (hnn x₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hg x₀ (g x₀ / 2) (by linarith)
  set c : ℝ := min x₁ (x₀ + δ / 2)
  have hxc : x₀ < c := lt_min hx (by linarith)
  have hcx₁ : c ≤ x₁ := min_le_left _ _
  have hlow : ∀ x ∈ Icc x₀ c, g x₀ / 2 ≤ g x := fun x hxm ↦ by
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      refine ⟨by linarith [hxm.1], ?_⟩
      linarith [hxm.2, min_le_right x₁ (x₀ + δ / 2)]
    have hgx := hball x hdist
    rw [Real.dist_eq, abs_lt] at hgx
    linarith [hgx.1]
  have hint1 : (g x₀ / 2) * (c - x₀) ≤ ∫ x in x₀..c, g x := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hxc.le
      (continuous_const.intervalIntegrable x₀ c) (hg.intervalIntegrable x₀ c) hlow
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (c - x₀)] using hmono
  have hint2 : 0 ≤ ∫ x in c..x₁, g x :=
    intervalIntegral.integral_nonneg hcx₁ fun x _ ↦ hnn x
  have hsplit : ∫ x in x₀..x₁, g x = (∫ x in x₀..c, g x) + (∫ x in c..x₁, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable x₀ c) (hg.intervalIntegrable c x₁)).symm
  linarith [mul_pos (by linarith : 0 < g x₀ / 2) (sub_pos.mpr hxc)]

/-- Core analytic lemma for Proposition 6.2 (`template.tex:561-570`): if `nonlocalDensity` does
not change sign on `ℝ`, vanishes on `[x₀, x₁]` (`x₀ < x₁`), and `nonlocalFlux` agrees at `x₀`
and `x₁`, then `nonlocalDensity` vanishes identically on `ℝ`. -/
theorem prop6_2_core {b c : ℝ} {p : ℕ} {s : ℝ} (hs : 3 / 2 < s)
    (w : RealFracSobolev (Fin 1) s) {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (hsign : NonSignChanging (nonlocalDensity b c p hs w))
    (hf_van : ∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs w x = 0)
    (hF_eq : nonlocalFlux b c p hs w x₀ = nonlocalFlux b c p hs w x₁) :
    ∀ x : ℝ, nonlocalDensity b c p hs w x = 0 := by
  let f := nonlocalDensity b c p hs w
  let g := nonlocalInvDensity b c p hs w
  have hc_f : Continuous f := continuous_nonlocalDensity b c p hs w
  have hper_f : Function.Periodic f 1 := periodic_nonlocalDensity b c p hs w
  have hg_eq : g = Fourier.unitHelmholtzConv f := funext (nonlocalInvDensity_apply b c p hs w)
  have hc_g : Continuous g := by
    rw [hg_eq]
    exact (Fourier.contDiff_one_unitHelmholtzConv (hc_f.intervalIntegrable 0 1)).continuous
  have hftc : ∫ x in x₀..x₁, g x = nonlocalFlux b c p hs w x₁ - nonlocalFlux b c p hs w x₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_nonlocalFlux b c p hs w x).continuousAt).continuousOn
      (fun x hxm ↦ ?_) (hc_g.intervalIntegrable x₀ x₁)
    have hfx : f x = 0 := hf_van x (Ioo_subset_Icc_self hxm)
    have hd := hasDerivAt_nonlocalFlux b c p hs w x
    change HasDerivAt (nonlocalFlux b c p hs w) (g x - f x) x at hd
    rwa [hfx, sub_zero] at hd
  have hint0 : ∫ x in x₀..x₁, g x = 0 := by rw [hftc, hF_eq, sub_self]
  rcases (nonSignChanging_iff _).mp hsign with hnn | hnp
  · have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
      rw [hg_eq]
      exact Fourier.unitHelmholtzConv_nonneg_of_nonneg (hc_f.intervalIntegrable 0 1)
        (fun y _ ↦ hnn y) x
    have hg0 : g x₀ = 0 := eq_zero_of_continuous_nonneg_integral_zero hc_g hg_nn hx hint0
    have h0' : Fourier.unitHelmholtzConv f x₀ = 0 := by rw [← hg_eq]; exact hg0
    exact fun x ↦ Fourier.eq_zero_of_unitHelmholtzConv_eq_zero hc_f hper_f hnn h0' x
  · have hg_np : ∀ x : ℝ, g x ≤ 0 := fun x ↦ by
      have hneg := Fourier.unitHelmholtzConv_nonneg_of_nonneg (hc_f.neg.intervalIntegrable 0 1)
        (fun y _ ↦ neg_nonneg.mpr (hnp y)) x
      have hsmul : Fourier.unitHelmholtzConv (-f) x = -g x := by
        rw [show -f = (-1 : ℝ) • f by ext y; simp, Fourier.unitHelmholtzConv_smul, ← hg_eq]
        ring
      linarith
    have hint_neg : ∫ x in x₀..x₁, (-g x) = 0 := by
      rw [intervalIntegral.integral_neg, hint0, neg_zero]
    have hg0 : g x₀ = 0 := by
      have h := eq_zero_of_continuous_nonneg_integral_zero hc_g.neg
        (fun x ↦ neg_nonneg.mpr (hg_np x)) hx hint_neg
      simpa only [Pi.neg_apply, neg_eq_zero] using h
    have hneg0 : Fourier.unitHelmholtzConv (-f) x₀ = 0 := by
      rw [show -f = (-1 : ℝ) • f by ext y; simp, Fourier.unitHelmholtzConv_smul, ← hg_eq,
        hg0, mul_zero]
    intro x
    have hf0 := Fourier.eq_zero_of_unitHelmholtzConv_eq_zero hc_f.neg
      (fun y ↦ by simp [hper_f y]) (fun y ↦ neg_nonneg.mpr (hnp y)) hneg0 x
    simpa using hf0

/-- Proposition 6.2 in the **H1** regime (valid even at `b = 0` via constant-solution
persistence `eq_const_of_isNonlocalSolutionOn_const_at`). -/
theorem prop6_2_of_isH1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h1 : IsH1 b c p)
    {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u) {t_star x₀ x₁ : ℝ}
    (ht_star : t_star ∈ Ico 0 T) (hx : x₀ < x₁)
    (hf_van : ∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0)
    (hF_eq : nonlocalFlux b c p hs (u t_star) x₀ = nonlocalFlux b c p hs (u t_star) x₁) :
    (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalDensity b c p hs (u t) x = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalFlux b c p hs (u t) x = 0) := by
  have hp61 := prop6_1_isH1 hparams h1 hs (u t_star)
  have hf_all := prop6_2_core hs (u t_star) hx
    ((nonSignChanging_iff _).mpr (Or.inl hp61.1)) hf_van hF_eq
  rcases eq_or_lt_of_le hparams.nonneg_b with rfl | hb_pos
  · have hder0 : fracDeriv hs (u t_star) = 0 := (hp61.2.2.2 rfl).mp hf_all
    have hconst := eq_constFrac_of_fracDeriv_eq_zero hs hder0
    have hall := eq_const_of_isNonlocalSolutionOn_const_at hu (convex_Ico 0 T) ht_star hconst
    refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · rw [hall t ht]
      exact nonlocalDensity_constFrac_of_b_zero c p hs _ x
    · have hfun : nonlocalDensity 0 c p hs (u t) = 0 :=
        funext fun y ↦ by rw [hall t ht]; exact nonlocalDensity_constFrac_of_b_zero c p hs _ y
      rw [nonlocalFlux_apply, hfun, Fourier.unitHelmholtzDerivConv_zero]
  · exact (cor6_1 hs hu ht_star ((hp61.2.2.1 hb_pos).mp hf_all)).2

/-- Proposition 6.2 in the **H2** odd-`p` regime (`b = p * c`, `Odd p`, `s > 3 / 2`). -/
theorem prop6_2_of_isH2_odd {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h2 : IsH2 b c p)
    (hodd : Odd p) {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u) {t_star x₀ x₁ : ℝ}
    (ht_star : t_star ∈ Ico 0 T) (hx : x₀ < x₁)
    (hf_van : ∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0)
    (hF_eq : nonlocalFlux b c p hs (u t_star) x₀ = nonlocalFlux b c p hs (u t_star) x₁) :
    (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalDensity b c p hs (u t) x = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalFlux b c p hs (u t) x = 0) := by
  have hp61 := prop6_1_isH2_odd hparams h2 hodd hs (u t_star)
  have hf_all := prop6_2_core hs (u t_star) hx
    ((nonSignChanging_iff _).mpr (Or.inl hp61.1)) hf_van hF_eq
  exact (cor6_1 hs hu ht_star (hp61.2.2.mp hf_all)).2

/-- Proposition 6.2 in the **H2** even-`p` strong $H^3(\mathbb{S})$ regime with
non-sign-changing initial momentum. -/
theorem prop6_2_of_isH2_even {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h2 : IsH2 b c p)
    (heven : Even p) {T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t_star x₀ x₁ : ℝ} (ht_star : t_star ∈ Ico 0 T) (hx : x₀ < x₁)
    (hf_van : ∀ x ∈ Icc x₀ x₁,
      nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
        (u t_star).toRealFracSobolev x = 0)
    (hF_eq :
      nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) (u t_star).toRealFracSobolev x₀ =
        nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t_star).toRealFracSobolev x₁) :
    (∀ t ∈ Ico 0 T, ∀ x : ℝ,
      nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
        (u t).toRealFracSobolev x = 0) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ,
        nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t).toRealFracSobolev x = 0) := by
  have hs3 : (3 / 2 : ℝ) < (3 : ℕ) := by norm_num
  have hp61 := (prop6_1 hparams hs3).2.2 h2 heven hu hm0 t_star ht_star
  have hf_all := prop6_2_core hs3 (u t_star).toRealFracSobolev hx hp61.2.2.1 hf_van hF_eq
  exact (cor6_1_strong hu ht_star (hp61.2.2.2.2.mp hf_all)).2

/-- **Proposition 6.2 (`prop6.2`, `template.tex:561-570`)**: unified vanishing of the families
`f_t` and `F_t` across all three regimes (`H1`, `H2`-odd, and `H2`-even-$H^3$). -/
theorem prop6_2 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {s : ℝ} (hs : 3 / 2 < s)
    {T x₀ x₁ t_star : ℝ} (ht_star : t_star ∈ Ico 0 T) (hx : x₀ < x₁) :
    (IsH1 b c p → ∀ {u : ℝ → RealFracSobolev (Fin 1) s},
      IsNonlocalSolutionOn b c p hs (Ico 0 T) u →
      (∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0) →
      nonlocalFlux b c p hs (u t_star) x₀ = nonlocalFlux b c p hs (u t_star) x₁ →
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalDensity b c p hs (u t) x = 0) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalFlux b c p hs (u t) x = 0)) ∧
    (IsH2 b c p → Odd p → ∀ {u : ℝ → RealFracSobolev (Fin 1) s},
      IsNonlocalSolutionOn b c p hs (Ico 0 T) u →
      (∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0) →
      nonlocalFlux b c p hs (u t_star) x₀ = nonlocalFlux b c p hs (u t_star) x₁ →
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalDensity b c p hs (u t) x = 0) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ, nonlocalFlux b c p hs (u t) x = 0)) ∧
    (IsH2 b c p → Even p → ∀ {u : ℝ → PeriodicSobolev 1 1 3},
      IsStrongSolutionOn b c p (Ico 0 T) u →
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
      (∀ x ∈ Icc x₀ x₁,
        nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t_star).toRealFracSobolev x = 0) →
      nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) (u t_star).toRealFracSobolev x₀ =
        nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t_star).toRealFracSobolev x₁ →
      (∀ t ∈ Ico 0 T, ∀ x : ℝ,
        nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
          (u t).toRealFracSobolev x = 0) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ,
          nonlocalFlux b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ))
            (u t).toRealFracSobolev x = 0)) :=
  ⟨fun h1 _ hu hf hF ↦ prop6_2_of_isH1 hparams h1 hs hu ht_star hx hf hF,
    fun h2 hodd _ hu hf hF ↦ prop6_2_of_isH2_odd hparams h2 hodd hs hu ht_star hx hf hF,
    fun h2 heven _ hu hm0 hf hF ↦ prop6_2_of_isH2_even hparams h2 heven hu hm0 ht_star hx hf hF⟩

end Cor61AndProp62

/-! ### 4. Theorems 2.3 and 2.4 (`template.tex:225-239`) -/

section UniqueContinuationTheorems

private lemma fracDeriv_eq_zero_on_Icc_of_fracEval_eq_zero_on_Icc {s : ℝ} (hs : 3 / 2 < s)
    (w : RealFracSobolev (Fin 1) s) {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (hvan : ∀ x ∈ Icc x₀ x₁, fracEval s w x = 0) :
    ∀ x ∈ Icc x₀ x₁, fracEval (s - 1) (fracDeriv hs w) x = 0 := by
  intro x hxm
  have h1 : HasDerivWithinAt (fracEval s w) (fracEval (s - 1) (fracDeriv hs w) x)
      (Icc x₀ x₁) x :=
    (hasDerivAt_fracEval hs w x).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fracEval s w) 0 (Icc x₀ x₁) x :=
    (hasDerivWithinAt_const x (Icc x₀ x₁) (0 : ℝ)).congr
      (fun y hy ↦ hvan y hy) (hvan x hxm)
  have huq := uniqueDiffOn_Icc hx x hxm
  exact (h1.derivWithin huq).symm.trans (h2.derivWithin huq)

private lemma nonlocalDensity_van_and_flux_eq_zero_at_endpoints {b c : ℝ} {p : ℕ} {s : ℝ}
    (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u)
    (hrem0 : ∀ w x, nonlocalRemainder b c p hs w x = 0)
    {t_star x₀ x₁ : ℝ} (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁)
    (hu_van : ∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0)
    (hut_van : deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
      deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) :
    (∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0) ∧
      nonlocalFlux b c p hs (u t_star) x₀ = 0 ∧
      nonlocalFlux b c p hs (u t_star) x₁ = 0 := by
  have hdu := fracDeriv_eq_zero_on_Icc_of_fracEval_eq_zero_on_Icc hs (u t_star) hx hu_van
  have hf_van : ∀ x ∈ Icc x₀ x₁, nonlocalDensity b c p hs (u t_star) x = 0 := fun x hxm ↦ by
    rw [nonlocalDensity_apply, hdu x hxm, zero_pow (by norm_num), mul_zero,
      hu_van x hxm, zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero]
  rw [isNonlocalSolutionOn_iff] at hu
  rcases hu with ⟨_, ut, _, hut_deriv, hpde⟩
  have hnhds : Ico 0 T ∈ 𝓝 t_star :=
    mem_nhds_iff.mpr ⟨Ioo 0 T, Ioo_subset_Ico_self, isOpen_Ioo, ht_star⟩
  have hflux_pt : ∀ z ∈ Icc x₀ x₁,
      deriv (fun τ ↦ fracEval s (u τ) z) t_star = 0 →
      nonlocalFlux b c p hs (u t_star) z = 0 := fun z hzm hz_dt ↦ by
    have hdt := hasDerivAt_fracEval_of_isNonlocalSolutionOn_interior (hs := hs) hut_deriv hnhds z
    have hut0 : fracEval (s - 1) (ut t_star) z = 0 := by rwa [hdt.deriv] at hz_dt
    have hp := hpde t_star (Ioo_subset_Ico_self ht_star) z
    rw [hut0, hdu z hzm, hrem0 (u t_star) z] at hp
    linarith
  exact ⟨hf_van,
    hflux_pt x₀ (left_mem_Icc.mpr hx.le) hut_van.1,
    hflux_pt x₁ (right_mem_Icc.mpr hx.le) hut_van.2⟩

/-- Theorem 2.3 in the **H1** regime (`p = 1`, `0 ≤ b ≤ 3c`, `s > 3 / 2`, including `b = 0`). -/
theorem thm2_3_of_isH1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h1 : IsH1 b c p)
    {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u) {t_star x₀ x₁ : ℝ}
    (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁)
    (hu_van : ∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0)
    (hut_van : deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
      deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  obtain ⟨hf_van, hFx₀, hFx₁⟩ := nonlocalDensity_van_and_flux_eq_zero_at_endpoints hs hu
    (fun w x ↦ nonlocalRemainder_eq_zero_of_isH1 h1 hs w x) ht_star hx hu_van hut_van
  have hp61 := prop6_1_isH1 hparams h1 hs (u t_star)
  have hf_all := prop6_2_core hs (u t_star) hx
    ((nonSignChanging_iff _).mpr (Or.inl hp61.1)) hf_van (hFx₀.trans hFx₁.symm)
  have hu_star : u t_star = 0 := by
    rcases eq_or_lt_of_le hparams.nonneg_b with rfl | hb_pos
    · exact eq_zero_of_fracDeriv_eq_zero_of_eval_eq_zero hs ((hp61.2.2.2 rfl).mp hf_all)
        (hu_van x₀ (left_mem_Icc.mpr hx.le))
    · exact (hp61.2.2.1 hb_pos).mp hf_all
  exact eq_zero_of_isNonlocalSolutionOn_eq_zero_at hu (convex_Ico 0 T)
    (Ioo_subset_Ico_self ht_star) hu_star

/-- Theorem 2.3 in the **H2** odd-`p` regime (`b = p * c`, `Odd p`, `s > 3 / 2`). -/
theorem thm2_3_of_isH2_odd {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h2 : IsH2 b c p)
    (hodd : Odd p) {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u) {t_star x₀ x₁ : ℝ}
    (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁)
    (hu_van : ∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0)
    (hut_van : deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
      deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  obtain ⟨hf_van, hFx₀, hFx₁⟩ := nonlocalDensity_van_and_flux_eq_zero_at_endpoints hs hu
    (fun w x ↦ nonlocalRemainder_eq_zero_of_isH2 h2 hs w x) ht_star hx hu_van hut_van
  have hp61 := prop6_1_isH2_odd hparams h2 hodd hs (u t_star)
  have hf_all := prop6_2_core hs (u t_star) hx
    ((nonSignChanging_iff _).mpr (Or.inl hp61.1)) hf_van (hFx₀.trans hFx₁.symm)
  exact eq_zero_of_isNonlocalSolutionOn_eq_zero_at hu (convex_Ico 0 T)
    (Ioo_subset_Ico_self ht_star) (hp61.2.2.mp hf_all)

private theorem thm2_3_of_isH2_even_of_nonSignChanging {b c : ℝ} {p : ℕ}
    (hparams : StandingParams b c p) (h2 : IsH2 b c p) (heven : Even p) {s : ℝ} (hs : 3 / 2 < s)
    {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u) {t_star x₀ x₁ : ℝ}
    (hsign : NonSignChanging (fracEval s (u t_star)))
    (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁)
    (hu_van : ∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0)
    (hut_van : deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
      deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  obtain ⟨hf_van, hFx₀, hFx₁⟩ := nonlocalDensity_van_and_flux_eq_zero_at_endpoints hs hu
    (fun w x ↦ nonlocalRemainder_eq_zero_of_isH2 h2 hs w x) ht_star hx hu_van hut_van
  have hp61 := prop6_1_isH2_even_of_nonSignChanging hparams h2 heven hs hsign
  have hf_all := prop6_2_core hs (u t_star) hx hp61.2.2.1 hf_van (hFx₀.trans hFx₁.symm)
  exact eq_zero_of_isNonlocalSolutionOn_eq_zero_at hu (convex_Ico 0 T)
    (Ioo_subset_Ico_self ht_star) (hp61.2.2.2.2.mp hf_all)

/-- Theorem 2.3 in the **H2** even-`p` strong $H^3(\mathbb{S})$ regime with non-sign-changing
initial momentum `m₀`. -/
theorem thm2_3_of_isH2_even {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (h2 : IsH2 b c p)
    (heven : Even p) {T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t_star x₀ x₁ : ℝ} (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁)
    (hu_van : ∀ x ∈ Icc x₀ x₁, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t_star) x = 0)
    (hut_van :
      deriv (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) x₀) t_star = 0 ∧
        deriv (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) x₁) t_star = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  have hs3 : (3 / 2 : ℝ) < (3 : ℕ) := by norm_num
  have hnu := (isStrongSolutionOn_iff_isNonlocalSolutionOn b c p (Ico 0 T) u).mp hu
  have hns : NonSignChanging (fracEval (3 : ℕ) (u t_star).toRealFracSobolev) := by
    rw [show fracEval (3 : ℕ) (u t_star).toRealFracSobolev =
        PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t_star) from
      funext (fracEval_toRealFracSobolev (by omega : 1 ≤ 3) (u t_star))]
    exact (cor3_1 hparams hu).2.2 hm0 t_star (Ioo_subset_Ico_self ht_star)
  have hu_van' : ∀ x ∈ Icc x₀ x₁, fracEval (3 : ℕ) (u t_star).toRealFracSobolev x = 0 :=
    fun x hxm ↦ by rw [fracEval_toRealFracSobolev (by omega : 1 ≤ 3)]; exact hu_van x hxm
  have hut_van' :
      deriv (fun τ ↦ fracEval (3 : ℕ) (u τ).toRealFracSobolev x₀) t_star = 0 ∧
        deriv (fun τ ↦ fracEval (3 : ℕ) (u τ).toRealFracSobolev x₁) t_star = 0 := by
    simpa only [fracEval_toRealFracSobolev (by omega : 1 ≤ 3)] using hut_van
  have hz := thm2_3_of_isH2_even_of_nonSignChanging hparams h2 heven hs3 hnu hns
    ht_star hx hu_van' hut_van'
  intro t ht
  exact (toRealFracSobolev_eq_zero_iff (u t)).mp (hz t ht)

/-- **Theorem 2.3 (`thm2.3`, `template.tex:225-233`)**: unique continuation from vanishing of
`u(t_star, ·)` on `[x₀, x₁]` (`x₀ < x₁`) and `u_t(t_star, x₀) = u_t(t_star, x₁) = 0` at an
interior time `t_star ∈ (0, T)`, across all three regimes (`H1`, `H2`-odd, `H2`-even-$H^3$). -/
theorem thm2_3 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {s : ℝ} (hs : 3 / 2 < s)
    {T t_star x₀ x₁ : ℝ} (ht_star : t_star ∈ Ioo 0 T) (hx : x₀ < x₁) :
    (IsH1 b c p → ∀ {u : ℝ → RealFracSobolev (Fin 1) s},
      IsNonlocalSolutionOn b c p hs (Ico 0 T) u →
      (∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0) →
      (deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
        deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) →
      ∀ t ∈ Ico 0 T, u t = 0) ∧
    (IsH2 b c p → Odd p → ∀ {u : ℝ → RealFracSobolev (Fin 1) s},
      IsNonlocalSolutionOn b c p hs (Ico 0 T) u →
      (∀ x ∈ Icc x₀ x₁, fracEval s (u t_star) x = 0) →
      (deriv (fun τ ↦ fracEval s (u τ) x₀) t_star = 0 ∧
        deriv (fun τ ↦ fracEval s (u τ) x₁) t_star = 0) →
      ∀ t ∈ Ico 0 T, u t = 0) ∧
    (IsH2 b c p → Even p → ∀ {u : ℝ → PeriodicSobolev 1 1 3},
      IsStrongSolutionOn b c p (Ico 0 T) u →
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
      (∀ x ∈ Icc x₀ x₁, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t_star) x = 0) →
      (deriv (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) x₀) t_star = 0 ∧
        deriv (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) x₁) t_star = 0) →
      ∀ t ∈ Ico 0 T, u t = 0) :=
  ⟨fun h1 _ hu hu_van hut_van ↦ thm2_3_of_isH1 hparams h1 hs hu ht_star hx hu_van hut_van,
    fun h2 hodd _ hu hu_van hut_van ↦
      thm2_3_of_isH2_odd hparams h2 hodd hs hu ht_star hx hu_van hut_van,
    fun h2 heven _ hu hm0 hu_van hut_van ↦
      thm2_3_of_isH2_even hparams h2 heven hu hm0 ht_star hx hu_van hut_van⟩

/-- **Theorem 2.4 (`thm2.4`, `template.tex:237-239`)**: unique continuation for non-sign-changing
solutions vanishing on an open space-time cylinder `(t₀, t₁) × (x₀, x₁) ⊆ [0, T) × ℝ` when
`H1` or `H2` holds. -/
theorem thm2_4 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (hp : IsH1 b c p ∨ IsH2 b c p)
    {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u)
    (hsign : ∀ t ∈ Ico 0 T, NonSignChanging (fracEval s (u t)))
    {t₀ t₁ x₀ x₁ : ℝ} (ht_sub : Ioo t₀ t₁ ⊆ Ico 0 T) (ht₀₁ : t₀ < t₁) (hx₀₁ : x₀ < x₁)
    (hvan : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo x₀ x₁, fracEval s (u t) x = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  let t_star : ℝ := (t₀ + t₁) / 2
  let a' : ℝ := (2 * x₀ + x₁) / 3
  let b' : ℝ := (x₀ + 2 * x₁) / 3
  have ht_mem : t_star ∈ Ioo t₀ t₁ := by dsimp only [t_star]; exact ⟨by linarith, by linarith⟩
  have ht_left : (t₀ + t_star) / 2 ∈ Ioo t₀ t₁ := by
    dsimp only [t_star]
    exact ⟨by linarith, by linarith⟩
  have ht_star_Ioo : t_star ∈ Ioo 0 T := by
    have hlt : (t₀ + t_star) / 2 < t_star := by dsimp only [t_star]; linarith
    exact ⟨lt_of_le_of_lt (ht_sub ht_left).1 hlt, (ht_sub ht_mem).2⟩
  have hab' : a' < b' := by dsimp only [a', b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Ioo x₀ x₁ := fun x hxm ↦ by
    dsimp only [a', b'] at hxm
    exact ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
  have hu_van : ∀ x ∈ Icc a' b', fracEval s (u t_star) x = 0 := fun x hxm ↦
    hvan t_star ht_mem x (hIcc_sub hxm)
  have hderiv_zero : ∀ z ∈ Ioo x₀ x₁, deriv (fun τ ↦ fracEval s (u τ) z) t_star = 0 :=
    fun z hzm ↦ by
      have hev : (fun τ ↦ fracEval s (u τ) z) =ᶠ[𝓝 t_star] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with τ hτ
        exact hvan τ hτ z hzm
      rw [hev.deriv_eq, deriv_const']
  have hut_van : deriv (fun τ ↦ fracEval s (u τ) a') t_star = 0 ∧
      deriv (fun τ ↦ fracEval s (u τ) b') t_star = 0 :=
    ⟨hderiv_zero a' (hIcc_sub (left_mem_Icc.mpr hab'.le)),
      hderiv_zero b' (hIcc_sub (right_mem_Icc.mpr hab'.le))⟩
  rcases hp with h1 | h2
  · exact thm2_3_of_isH1 hparams h1 hs hu ht_star_Ioo hab' hu_van hut_van
  · rcases Nat.even_or_odd p with heven | hodd
    · exact thm2_3_of_isH2_even_of_nonSignChanging hparams h2 heven hs hu
        (hsign t_star (ht_sub ht_mem)) ht_star_Ioo hab' hu_van hut_van
    · exact thm2_3_of_isH2_odd hparams h2 hodd hs hu ht_star_Ioo hab' hu_van hut_van

/-- Global-sign variant of Theorem 2.4 (`u ≥ 0` everywhere or `u ≤ 0` everywhere on
`[0, T) × ℝ`). -/
theorem thm2_4' {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) (hp : IsH1 b c p ∨ IsH2 b c p)
    {s : ℝ} (hs : 3 / 2 < s) {T : ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u)
    (hsign : (∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 ≤ fracEval s (u t) x) ∨
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, fracEval s (u t) x ≤ 0))
    {t₀ t₁ x₀ x₁ : ℝ} (ht_sub : Ioo t₀ t₁ ⊆ Ico 0 T) (ht₀₁ : t₀ < t₁) (hx₀₁ : x₀ < x₁)
    (hvan : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo x₀ x₁, fracEval s (u t) x = 0) :
    ∀ t ∈ Ico 0 T, u t = 0 := by
  refine thm2_4 hparams hp hs hu (fun t ht ↦ ?_) ht_sub ht₀₁ hx₀₁ hvan
  rw [nonSignChanging_iff]
  rcases hsign with hnn | hnp
  · exact Or.inl (hnn t ht)
  · exact Or.inr (hnp t ht)

end UniqueContinuationTheorems

/-! ### 5. Theorem 6.1: Non-Compactness of Support (`template.tex:601-609`) -/

section SupportNonCompactness

private lemma eq_zero_of_isCompact_closure_support {b c : ℝ} {p : ℕ} {s : ℝ} (hs : 3 / 2 < s)
    {J : Set ℝ} (hJ_conv : Convex ℝ J) (hJ_ne : J.Nonempty)
    (hJ_unbdd_top : ∀ t ∈ J, ∃ t' ∈ J, t < t')
    {u : ℝ → RealFracSobolev (Fin 1) s} (hu : IsNonlocalSolutionOn b c p hs J u)
    (hcmp : IsCompact (closure
      { q : ↥J × UnitAddCircle | realSobolevRep (u q.1.1).val (fun _ : Fin 1 ↦ q.2) ≠ 0 })) :
    ∀ t ∈ J, u t = 0 := by
  let S : Set (↥J × UnitAddCircle) :=
    { q : ↥J × UnitAddCircle | realSobolevRep (u q.1.1).val (fun _ : Fin 1 ↦ q.2) ≠ 0 }
  let K : Set (↥J × UnitAddCircle) := closure S
  let T_set : Set ℝ := Subtype.val '' (Prod.fst '' K)
  have hT_cmp : IsCompact T_set := (hcmp.image continuous_fst).image continuous_subtype_val
  have hT_sub : T_set ⊆ J := by
    rintro t ⟨⟨τ, hτ⟩, _, rfl⟩
    exact hτ
  obtain ⟨t_star, ht_star, ht_not_mem⟩ : ∃ t_star ∈ J, t_star ∉ T_set := by
    by_cases hne : T_set.Nonempty
    · have hmax_mem : sSup T_set ∈ T_set := hT_cmp.sSup_mem hne
      obtain ⟨t_star, ht_star, hlt⟩ := hJ_unbdd_top (sSup T_set) (hT_sub hmax_mem)
      refine ⟨t_star, ht_star, fun hmem ↦ ?_⟩
      exact hlt.not_ge (le_csSup hT_cmp.bddAbove hmem)
    · obtain ⟨t₀, ht₀⟩ := hJ_ne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨t₀, ht₀, by simp [hne]⟩
  have hu_star : u t_star = 0 := by
    refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
    rw [fracEval_zero, fracEval_apply]
    by_contra hne
    have hqK : (⟨t_star, ht_star⟩, (x : UnitAddCircle)) ∈ K := subset_closure hne
    exact ht_not_mem ⟨⟨t_star, ht_star⟩, ⟨_, hqK, rfl⟩, rfl⟩
  exact eq_zero_of_isNonlocalSolutionOn_eq_zero_at hu hJ_conv ht_star hu_star

/-- **Theorem 6.1 (`thm6.1`, `template.tex:601-609`)**: no nontrivial nonlocal solution of
`(6.0.5)` on `[0, T)` (`s > 3 / 2`) can have compact support in `[0, T) × UnitAddCircle`. -/
theorem thm6_1 {b c : ℝ} {p : ℕ} {s : ℝ} (hs : 3 / 2 < s) {T : ℝ}
    {u : ℝ → RealFracSobolev (Fin 1) s} (hu : IsNonlocalSolutionOn b c p hs (Ico 0 T) u)
    (hne : ∃ t ∈ Ico 0 T, u t ≠ 0) :
    ¬ IsCompact (closure
      { q : ↥(Ico 0 T) × UnitAddCircle |
        realSobolevRep (u q.1.1).val (fun _ : Fin 1 ↦ q.2) ≠ 0 }) := by
  intro hcmp
  obtain ⟨t₁, ht₁, hu₁⟩ := hne
  have hzero := eq_zero_of_isCompact_closure_support hs (convex_Ico 0 T) ⟨t₁, ht₁⟩
    (fun t ht ↦ ⟨(t + T) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩)
    hu hcmp t₁ ht₁
  exact hu₁ hzero

/-- Global version of Theorem 6.1 on `[0, ∞) × UnitAddCircle`. -/
theorem thm6_1_ici {b c : ℝ} {p : ℕ} {s : ℝ} (hs : 3 / 2 < s)
    {u : ℝ → RealFracSobolev (Fin 1) s} (hu : IsNonlocalSolutionOn b c p hs (Ici 0) u)
    (hne : ∃ t ∈ Ici (0 : ℝ), u t ≠ 0) :
    ¬ IsCompact (closure
      { q : ↥(Ici (0 : ℝ)) × UnitAddCircle |
        realSobolevRep (u q.1.1).val (fun _ : Fin 1 ↦ q.2) ≠ 0 }) := by
  intro hcmp
  obtain ⟨t₁, ht₁, hu₁⟩ := hne
  have hzero := eq_zero_of_isCompact_closure_support hs (convex_Ici 0) ⟨0, mem_Ici.mpr le_rfl⟩
    (fun t ht ↦ ⟨t + 1, mem_Ici.mpr (by linarith [mem_Ici.mp ht]), by linarith⟩) hu hcmp t₁ ht₁
  exact hu₁ hzero

end SupportNonCompactness

end Papers.arxiv_2202_07110
