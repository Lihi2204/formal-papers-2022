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
public import Papers.arxiv_2202_07110.H3EnergyIdentity
public import Papers.arxiv_2202_07110.LagrangianODE

import PaperLib.Analysis.Fourier.PeriodicHelmholtz.UnitCircleKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2202_07110.GalerkinApprox

/-!
# $L^1$ Conservation, Global $H^3$ Bounds, and Non-Blow-Up for arXiv:2202.07110

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The $m_0$-sign half and unified version of Theorem 3.2 (`thm3.2`) and Corollary 3.2
   (`cor3.2`, $L^1(\mathbb{S})$ integrability and norm conservation of the momentum $m$).
2. Lemma 4.1 (`lem4.1`): uniform $L^\infty$ bound $\|u_x(t, \cdot)\|_{L^\infty(\mathbb{S})} \le
   \|u_0\|_{L^1(\mathbb{S})}$ for solutions of the $0$-equation `(2.2.1)` (`b = 0, p = 1`)
   when $m_0 = u_0 - u_0''$ does not change sign.
3. Lemma 4.2 (`lem4.2`): exponential $H^3(\mathbb{S})$ and $I(u)$ bounds
   $\|u(t)\|_{H^3(\mathbb{S})} \le e^{c A t}\|u_0\|_{H^3(\mathbb{S})}$ from `H3EnergyIdentity`.
4. Lemma 5.1 (`lem5.1`: uniform $L^\infty$ bound along characteristics on finite time intervals
   $[0, T)$) and Theorem 2.2 (`thm2.2`: absence of finite-time $H^3$ blow-up when
   $\|u\|_{L^\infty} + \|u_x\|_{L^\infty} < M$).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Theorem 3.2 (`thm3.2`) and Corollary 3.2 (`cor3.2`) -/

section L1AndMomentumConservation

private lemma IsZeroEqSolutionOn.toStrong {c : ℝ} {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c J u) : IsStrongSolutionOn 0 c 1 J u := by
  rw [isZeroEqSolutionOn_iff] at hu; rw [isStrongSolutionOn_iff]
  rcases hu with ⟨hc, ut, hut_c, hut_d, hpde⟩
  refine ⟨hc, ut, hut_c, hut_d, fun t ht ↦ ?_⟩
  simp only [zero_add, zero_smul]; exact hpde t ht

private lemma IsZeroEqSolutionOn.mono {c : ℝ} {J₁ J₂ : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c J₂ u) (hsub : J₁ ⊆ J₂) : IsZeroEqSolutionOn c J₁ u := by
  have hs := hu.toStrong.mono hsub
  rw [isZeroEqSolutionOn_iff]; rw [isStrongSolutionOn_iff] at hs
  rcases hs with ⟨h1, ut, h2, h3, h4⟩
  refine ⟨h1, ut, h2, h3, fun τ hτ ↦ ?_⟩
  have h := h4 τ hτ; simp only [zero_add, zero_smul] at h; exact h

private lemma integral_nonpos_of_nonpos {f : ℝ → ℝ} (hf : ∀ x : ℝ, f x ≤ 0) :
    ∫ x in (0 : ℝ)..1, f x ≤ 0 := by
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ neg_nonneg.mpr (hf x)

/-- **Theorem 3.2 (`thm3.2`, $m_0$-sign half, `template.tex:335`)**: if $p = 1$ or $b = p c$
and the initial momentum $m_0 = u_0 - u_0''$ does not change sign, then the $L^1(\mathbb{S})$
norm of $u(t, \cdot)$ is conserved on $[0, T)$. -/
theorem thm3_2_of_m0_nonSignChanging {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p)
    {T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| =
      ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x| :=
  thm3_2_of_u_nonSignChanging hu hp ((cor3_1 hparams hu).2.2 hm0) ht

/-- **Theorem 3.2 (`thm3.2`, unified, `template.tex:335`)**: if $p = 1$ or $b = p c$, and either
$u$ is non-sign-changing on $[0, T)$ or $m_0$ does not change sign, then
$\|u(t, \cdot)\|_{L^1(\mathbb{S})} = \|u_0\|_{L^1(\mathbb{S})}$ for all $t \in [0, T)$. -/
theorem thm3_2 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hsign : (∀ τ ∈ Ico 0 T,
        NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ))) ∨
      NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| =
      ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x| := by
  rcases hsign with hu_sign | hm0_sign
  · exact thm3_2_of_u_nonSignChanging hu hp hu_sign ht
  · exact thm3_2_of_m0_nonSignChanging hparams hu hp hm0_sign ht

/-- **Corollary 3.2 (`cor3.2`, `template.tex:343`)**: under `StandingParams b c p`, if
$p = 1$ or $b = p c$ and $m_0$ does not change sign, then $m(t, \cdot) \in L^1(\mathbb{S})$ and
$\|m(t, \cdot)\|_{L^1(\mathbb{S})} = \|m_0\|_{L^1(\mathbb{S})}$ for all $t \in [0, T)$. -/
theorem cor3_2 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hp : p = 1 ∨ b = (p : ℝ) * c)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntegrableOn
        (fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x)
        (Icc 0 1) volume ∧
      ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x| =
        ∫ x in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x| := by
  refine ⟨(PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 1)
    (momentum (u t))).continuousOn.integrableOn_Icc, ?_⟩
  have hcons := integral_evalLift_momentum_eq_of_isStrongSolutionOn hu (convex_Ico 0 T) hp
    ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
  have hmt_sign := (thm3_1 hparams hu).2.2 hm0 t ht
  have int_nn {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
      ∫ x in (0 : ℝ)..1, |f x| = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_congr fun x _ ↦ abs_of_nonneg (hf x)
  have int_np {f : ℝ → ℝ} (hf : ∀ x, f x ≤ 0) :
      ∫ x in (0 : ℝ)..1, |f x| = -∫ x in (0 : ℝ)..1, f x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ abs_of_nonpos (hf x)
  rcases (nonSignChanging_iff _).mp hmt_sign with ht_nn | ht_np <;>
    rcases (nonSignChanging_iff _).mp hm0 with h0_nn | h0_np
  · rw [int_nn ht_nn, int_nn h0_nn, hcons]
  · rw [int_nn ht_nn, int_np h0_np]
    have hge : 0 ≤ ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ht_nn x
    linarith [integral_nonpos_of_nonpos h0_np]
  · rw [int_np ht_np, int_nn h0_nn]
    have hge : 0 ≤ ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ h0_nn x
    linarith [integral_nonpos_of_nonpos ht_np]
  · rw [int_np ht_np, int_np h0_np, hcons]

end L1AndMomentumConservation

/-! ### 2. Uniform Derivative Estimate: Lemma 4.1 (`lem4.1`) -/

section Lemma41

private lemma abs_deriv_evalLift_le_integral_of_momentum_nonneg (w : PeriodicSobolev 1 1 3)
    (hm_nn : ∀ y : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) y)
    (x : ℝ) :
    |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x| ≤
      ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w y| := by
  let W : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w
  let Wx : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w)
  let Wxx : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 w))
  let M : ℝ → ℝ := PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w)
  obtain ⟨ν, _, hν⟩ := periodic_rolle (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) w)
    ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) w).differentiable (by norm_num))
  have hWx_ν : Wx ν = 0 := by
    dsimp only [Wx]; rwa [← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) w ν]
  let n : ℤ := Int.ceil (x - ν)
  let a : ℝ := ν + (n : ℝ) - 1
  have hax : a ≤ x := by have := Int.ceil_lt_add_one (x - ν); dsimp only [a, n]; linarith
  have hxa1 : x ≤ a + 1 := by have := Int.le_ceil (x - ν); dsimp only [a, n]; linarith
  have hWx_per := PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w)
  have hWx_a : Wx a = 0 := by
    have h1 : a + 1 = ν + (n : ℝ) * 1 := by dsimp only [a]; ring
    dsimp only [Wx]; rw [← hWx_per a, h1, (hWx_per.int_mul n) ν]; exact hWx_ν
  have hftc : ∫ y in a..x, Wxx y = Wx x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Wx) (f' := Wxx) (a := a)
      (b := x) (fun y _ ↦ PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 2 w) y)
      ((PeriodicSobolev.continuous_evalLift _ _).intervalIntegrable a x)
    rw [hWx_a, sub_zero] at h1; exact h1
  have hM_eq : ∀ y : ℝ, M y = W y - Wxx y := fun y ↦ by
    dsimp only [M, W, Wxx]
    rw [momentum_def, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp,
      PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_toLower]
  have hW_c : Continuous W := PeriodicSobolev.continuous_evalLift _ _
  have hM_c : Continuous M := PeriodicSobolev.continuous_evalLift _ _
  have hW_nn : ∀ y : ℝ, 0 ≤ W y := u_nonneg_of_momentum_nonneg hm_nn
  have hWx_eq : Wx x = (∫ y in a..x, W y) - ∫ y in a..x, M y := by
    rw [← hftc, ← intervalIntegral.integral_sub (hW_c.intervalIntegrable a x)
      (hM_c.intervalIntegrable a x)]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hM_eq y]; ring
  have hW_per_int : ∫ y in a..(a + 1), W y = ∫ y in (0 : ℝ)..1, W y := by
    simpa only [zero_add] using
      (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) w).intervalIntegral_add_eq a 0
  have hM_per_int : ∫ y in a..(a + 1), M y = ∫ y in (0 : ℝ)..1, W y := by
    have h1 : ∫ y in a..(a + 1), M y = ∫ y in (0 : ℝ)..1, M y := by
      simpa only [zero_add] using
        (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 1)
          (momentum w)).intervalIntegral_add_eq a 0
    rw [h1]; exact integral_evalLift_momentum w
  have hW_lo : 0 ≤ ∫ y in a..x, W y := intervalIntegral.integral_nonneg hax fun y _ ↦ hW_nn y
  have hW_hi : ∫ y in a..x, W y ≤ ∫ y in (0 : ℝ)..1, W y := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hW_c.intervalIntegrable a x) (hW_c.intervalIntegrable x (a + 1))
    have hrest : 0 ≤ ∫ y in x..(a + 1), W y :=
      intervalIntegral.integral_nonneg hxa1 fun y _ ↦ hW_nn y
    rw [← hW_per_int, ← hadd]; linarith
  have hM_lo : 0 ≤ ∫ y in a..x, M y := intervalIntegral.integral_nonneg hax fun y _ ↦ hm_nn y
  have hM_hi : ∫ y in a..x, M y ≤ ∫ y in (0 : ℝ)..1, W y := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hM_c.intervalIntegrable a x) (hM_c.intervalIntegrable x (a + 1))
    have hrest : 0 ≤ ∫ y in x..(a + 1), M y :=
      intervalIntegral.integral_nonneg hxa1 fun y _ ↦ hm_nn y
    rw [← hM_per_int, ← hadd]; linarith
  have habs_int : ∫ y in (0 : ℝ)..1, W y = ∫ y in (0 : ℝ)..1, |W y| :=
    intervalIntegral.integral_congr fun y _ ↦ (abs_of_nonneg (hW_nn y)).symm
  rw [← habs_int]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any $w \in H^3(\mathbb{S})$ whose momentum $m = w - w''$ does not change sign,
$\|w_x\|_{L^\infty(\mathbb{S})} \le \|w\|_{L^1(\mathbb{S})}$. -/
theorem abs_deriv_evalLift_le_integral_abs (w : PeriodicSobolev 1 1 3)
    (hm : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w))) (x : ℝ) :
    |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x| ≤
      ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w y| := by
  rcases (nonSignChanging_iff _).mp hm with hm_nn | hm_np
  · exact abs_deriv_evalLift_le_integral_of_momentum_nonneg w hm_nn x
  · have hnn : ∀ y : ℝ,
        0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (-w)) y := fun y ↦ by
      rw [momentum_def, map_neg, ← momentum_def, PeriodicSobolev.evalLift_neg]
      exact neg_nonneg.mpr (hm_np y)
    have h := abs_deriv_evalLift_le_integral_of_momentum_nonneg (-w) hnn x
    rw [map_neg, PeriodicSobolev.evalLift_neg, abs_neg] at h
    exact h.trans_eq (intervalIntegral.integral_congr fun y _ ↦ by
      rw [PeriodicSobolev.evalLift_neg, abs_neg])

/-- Sharp form of **Lemma 4.1 (`lem4.1`, `template.tex:365`)**: along any solution of `(2.2.1)`
on $[0, T)$ with $c > 0$ and non-sign-changing $m_0$,
$|u_x(t, x)| \le \|u_0\|_{L^1(\mathbb{S})}$. -/
theorem lem4_1_sharp {c T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hc : 0 < c)
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x| ≤
      ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y| := by
  have hparams : StandingParams 0 c 1 := (standingParams_iff 0 c 1).mpr ⟨le_rfl, hc, le_rfl⟩
  linarith [abs_deriv_evalLift_le_integral_abs (u t) ((thm3_1 hparams hu.toStrong).2.2 hm0 t ht) x,
    thm3_2_of_m0_nonSignChanging hparams hu.toStrong (Or.inl rfl) hm0 ht]

/-- **Lemma 4.1 (`lem4.1`, `template.tex:365`)**: under $c > 0$ and non-sign-changing $m_0$,
there exists $K > 0$ such that $\|u_x(t, \cdot)\|_{L^\infty(\mathbb{S})} \le K$ for all
$t \in [0, T)$. -/
theorem lem4_1 {c T : ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hc : 0 < c)
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∃ K > 0, ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| ≤ K := by
  let K : ℝ := (∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) + 1
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  refine ⟨K, by dsimp only [K]; linarith, fun t ht x ↦ ?_⟩
  rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) (u t) x]
  linarith [lem4_1_sharp hc hu hm0 ht x]

/-- Sharp global form of Lemma 4.1 on `[0, ∞)`. -/
theorem lem4_1_sharp_ici {c : ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hc : 0 < c)
    (hu : IsZeroEqSolutionOn c (Ici 0) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : ℝ) :
    |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x| ≤
      ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y| :=
  lem4_1_sharp hc (hu.mono Ico_subset_Ici_self) hm0 ⟨ht, lt_add_one t⟩ x

/-- Global form of **Lemma 4.1 (`lem4.1`)** on `[0, ∞)`. -/
theorem lem4_1_ici {c : ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hc : 0 < c)
    (hu : IsZeroEqSolutionOn c (Ici 0) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∃ K > 0, ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| ≤ K := by
  let K : ℝ := (∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) + 1
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  refine ⟨K, by dsimp only [K]; linarith, fun t ht x ↦ ?_⟩
  rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) (u t) x]
  linarith [lem4_1_sharp_ici hc hu hm0 ht x]

end Lemma41

/-! ### 3. Exponential $H^3(\mathbb{S})$ Bounds: Lemma 4.2 (`lem4.2`) -/

section Lemma42

/-- **Lemma 4.2 (`lem4.2`, derivative-bound form, `template.tex:401`)**: if `0 < c` and a strong
solution `u` of `(2.2.1)` on `[0, T)` satisfies `|u_x(t, x)| ≤ K` uniformly, then
`‖u t‖ ≤ Real.exp (c * (K / 2) * t) * ‖u 0‖`. -/
theorem lem4_2_of_deriv_bdd {c T K : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u) (hK : 0 ≤ K)
    (hbdd : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| ≤ K) :
    ∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c * (K / 2) * t) * ‖u 0‖ :=
  norm_h3_le_exp_of_deriv_bdd hc hu hK fun τ hτ x ↦ by
    simpa only [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) (u τ) x] using hbdd τ hτ x

/-- **Lemma 4.2 (`lem4.2`, explicit constant, `template.tex:401`)**: for any strong solution `u`
of `(2.2.1)` on `[0, T)` with `0 < c` and non-sign-changing initial momentum `m₀`,
`‖u t‖ ≤ Real.exp (c * A * t) * ‖u 0‖` with `A = ‖u₀‖_{L¹(𝕊)} / 2`. -/
theorem lem4_2_explicit {c T : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c *
      ((∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) / 2) * t) *
      ‖u 0‖ :=
  norm_h3_le_exp_of_deriv_bdd hc hu
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
    (fun _ hτ x ↦ lem4_1_sharp hc hu hm0 hτ x)

/-- **Lemma 4.2 (`lem4.2`, `template.tex:401`)**: under `0 < c` and non-sign-changing `m₀`, there
exists `A ≥ 0` (namely `‖u₀‖_{L¹(𝕊)} / 2`) such that `‖u t‖ ≤ Real.exp (c * A * t) * ‖u 0‖` for
all `t ∈ [0, T)`. -/
theorem lem4_2 {c T : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∃ A ≥ 0, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c * A * t) * ‖u 0‖ :=
  ⟨(∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) / 2,
    div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _) zero_le_two,
    lem4_2_explicit hc hu hm0⟩

/-- Functional `I(u)` exponential bound corresponding to `(4.0.4)` (`template.tex:437`). -/
theorem lem4_2_functionalI {c T : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∀ t ∈ Ico 0 T, functionalI (u t) ≤ Real.exp (2 * c *
      (∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) * t) *
      functionalI (u 0) :=
  functionalI_le_exp_of_deriv_bdd hc hu
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
    (fun _ hτ x ↦ lem4_1_sharp hc hu hm0 hτ x)

/-- Global `[0, ∞)` version of Lemma 4.2. -/
theorem lem4_2_ici {c : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ici 0) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ Real.exp (c *
      ((∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|) / 2) * t) *
      ‖u 0‖ := fun t ht ↦
  lem4_2_explicit hc (hu.mono Ico_subset_Ici_self) hm0 t ⟨ht, lt_add_one t⟩

end Lemma42

/-! ### 4. Characteristic $L^\infty$ Bound and No Finite-Time Blow-Up (`lem5.1`, `thm2.2`) -/

section Lemma51AndTheorem22

private def supNormUnit (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Icc 0 1)

private lemma abs_le_supNormUnit {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    0 ≤ supNormUnit f ∧ ∀ x : ℝ, |f x| ≤ supNormUnit f := by
  have hbdd : BddAbove ((fun y ↦ |f y|) '' Icc 0 1) :=
    (isCompact_Icc.image (continuous_abs.comp hf)).bddAbove
  have hmem : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ supNormUnit f := fun y hy ↦
    le_csSup hbdd ⟨y, hy, rfl⟩
  refine ⟨(abs_nonneg (f 0)).trans (hmem 0 ⟨le_rfl, zero_le_one⟩), fun x ↦ ?_⟩
  let n : ℤ := Int.floor x
  have hper_x : f (x - (n : ℝ)) = f x := by
    simpa only [mul_one] using hper.sub_int_mul_eq n
  rw [← hper_x]
  exact hmem (x - (n : ℝ)) ⟨sub_nonneg.mpr (Int.floor_le x),
    by linarith [Int.lt_floor_add_one x]⟩

private lemma continuousOn_evalLift_prod {m : ℕ} (hm : 1 ≤ m) {s : Set ℝ}
    {w : ℝ → PeriodicSobolev 1 1 m} (hw : ContinuousOn w s) :
    ContinuousOn (fun q : ℝ × ℝ ↦ PeriodicSobolev.evalLift hm (w q.1) q.2) (s ×ˢ univ) := by
  obtain ⟨C, hCpos, hC⟩ := PeriodicSobolev.exists_norm_evalLift_le hm
  rw [Metric.continuousOn_iff]; rintro ⟨τ₀, y₀⟩ ⟨hτ₀, _⟩ ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hw τ₀ hτ₀) (ε / (2 * C)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.mp
    (PeriodicSobolev.continuous_evalLift hm (w τ₀)) y₀ (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨τ, y⟩ hq hdist ↦ ?_⟩
  have hb₁ : |PeriodicSobolev.evalLift hm (w τ) y -
      PeriodicSobolev.evalLift hm (w τ₀) y| < ε / 2 := by
    rw [← PeriodicSobolev.evalLift_sub]
    calc |PeriodicSobolev.evalLift hm (w τ - w τ₀) y| ≤ C * dist (w τ) (w τ₀) := by
          rw [dist_eq_norm]; exact hC _ y
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left
          (h₁ hq.1 (((le_max_left _ _).trans_lt hdist).trans_le (min_le_left _ _))) hCpos
      _ = ε / 2 := by field_simp [hCpos.ne']
  have hb₂ := h₂ y (((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hb₂ ⊢
  exact (abs_sub_le _ (PeriodicSobolev.evalLift hm (w τ₀) y) _).trans_lt (by linarith)

private lemma hasDerivWithinAt_evalLift_comp {w : ℝ → PeriodicSobolev 1 1 2}
    {w' : PeriodicSobolev 1 1 2} {γ : ℝ → ℝ} {γ' : ℝ} {s : Set ℝ} {τ₀ : ℝ}
    (hw : HasDerivWithinAt w w' s τ₀) (hγ : HasDerivWithinAt γ γ' s τ₀) :
    HasDerivWithinAt (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ) (γ τ))
      (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀) +
        deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀)) (γ τ₀) * γ')
      s τ₀ := by
  rw [hasDerivWithinAt_iff_isLittleO]
  obtain ⟨C, _, hC⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  have ho₁ : (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
      (w τ - w τ₀ - (τ - τ₀) • w') (γ τ)) =o[𝓝[s] τ₀] fun τ ↦ τ - τ₀ :=
    (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_eq_abs]; exact hC _ _)).trans_isLittleO hw.isLittleO
  have hct := ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) w').continuousAt
    (x := γ τ₀)).tendsto
  have hcont_w' : Tendsto (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ) -
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀)) (𝓝[s] τ₀) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hct.comp hγ.continuousWithinAt).sub_const
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀))
  have ho₂ : (fun τ ↦ (τ - τ₀) * (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ) -
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀))) =o[𝓝[s] τ₀] fun τ ↦ τ - τ₀ := by
    simpa only [mul_one] using (Asymptotics.isBigO_refl (fun τ ↦ τ - τ₀) (𝓝[s] τ₀)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hcont_w')
  have hcomp : HasDerivWithinAt (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀) (γ τ))
      (deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀)) (γ τ₀) * γ') s τ₀ := by
    have hd := PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 1) (w τ₀) (γ τ₀)
    rw [← hd.deriv] at hd; exact hd.comp_hasDerivWithinAt τ₀ hγ
  refine ((ho₁.add ho₂).add hcomp.isLittleO).congr_left fun τ ↦ ?_
  rw [PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_smul]
  simp only [smul_eq_mul]; ring

private lemma abs_nonlocalFlux_zeroEq_le (c : ℝ) (w : PeriodicSobolev 1 1 3) {K : ℝ}
    (hbdd : ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w) x| ≤ K)
    (z : ℝ) :
    |nonlocalFlux 0 c 1 (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w).toRealFracSobolev z| ≤
      (3 * |c| / 4) * K ^ 2 := by
  have hs2 : (3 / 2 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  let ux := PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 w)
  have hdens : nonlocalDensity 0 c 1 hs2
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w).toRealFracSobolev =
      fun y ↦ ((3 * c / 2) * ux y ^ 2) := by
    ext y
    rw [nonlocalDensity_apply, fracDeriv_toRealFracSobolev (by omega : 1 ≤ 1) _,
      fracEval_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 1) _ y,
      ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) w, PeriodicSobolev.evalLift_toLower]
    simp only [Nat.cast_one, mul_one, sub_zero, Nat.sub_self, pow_zero, zero_div, zero_mul,
      add_zero, ux]
  rw [nonlocalFlux_apply, hdens]
  have hcont : Continuous (fun y ↦ (3 * c / 2) * ux y ^ 2) :=
    continuous_const.mul ((PeriodicSobolev.continuous_evalLift _ _).pow 2)
  have hbound : ∀ y ∈ Icc (0 : ℝ) 1, |(3 * c / 2) * ux y ^ 2| ≤ (3 * |c| / 2) * K ^ 2 :=
    fun y _ ↦ by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sq]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbdd y) 2) (by positivity)
  have hconv := Fourier.abs_unitHelmholtzDerivConv_le (hcont.intervalIntegrable 0 1) hbound z
  linarith

/-- Sharp **Lemma 5.1 (`lem5.1`, `template.tex:452`)**: along any strong solution `u` of `(2.2.1)`
on `[0, T)` satisfying `|u_x(t, x)| ≤ K`, the spatial `L^\infty` norm satisfies
`|u(t, x)| ≤ ‖u₀‖_{L^\infty(𝕊)} + (3 |c| / 4) K^2 T` for all `t ∈ [0, T)` and `x ∈ ℝ`. -/
theorem lem5_1_of_deriv_bdd {c T K : ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hbdd : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x| ≤ K) :
    ∃ M₀ ≥ 0, (∀ x : ℝ, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x| ≤ M₀) ∧
      ∀ t ∈ Ico 0 T, ∀ x : ℝ,
        |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| ≤ M₀ + (3 * |c| / 4) * K ^ 2 * T := by
  let M₀ : ℝ := supNormUnit (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0))
  obtain ⟨hM₀_nn, hM₀_le⟩ := abs_le_supNormUnit (PeriodicSobolev.continuous_evalLift _ (u 0))
    (PeriodicSobolev.periodic_evalLift _ (u 0))
  refine ⟨M₀, hM₀_nn, hM₀_le, fun τ hτ y ↦ ?_⟩
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτ.2
  have hu_cont : ContinuousOn u (Ico 0 T) := hu.toStrong.continuousOn
  obtain ⟨x₀, hx₀⟩ := surjective_charFlow c 1 hu_cont hτ.1 hsub y
  let γ : ℝ → ℝ := fun r ↦ charFlowOnIcc c 1 u hτ.1 (hu_cont.mono hsub) r x₀
  have hγ0 : γ 0 = x₀ := charFlowOnIcc_zero c 1 hτ.1 (hu_cont.mono hsub) x₀
  have hγτ : γ τ = y := by
    simpa only [γ, ← charFlow_eq_charFlowOnIcc c 1 hu_cont hτ.1 hsub (right_mem_Icc.mpr hτ.1)]
      using hx₀
  have hγ_cont : ContinuousOn γ (Icc 0 τ) :=
    continuousOn_charFlowOnIcc_time c 1 hτ.1 (hu_cont.mono hsub) x₀
  rcases (isZeroEqSolutionOn_iff c (Ico 0 T) u).mp hu with ⟨_, ut, hut_cont, hut_deriv, hpde⟩
  have hut_eq : ∀ r ∈ Ico 0 T, ut r = zeroEqRhs c (u r) := fun r hr ↦ by
    have hhelm : PeriodicSobolev.helmholtzL 0 (ut r) =
        PeriodicSobolev.helmholtzL 0 (zeroEqRhs c (u r)) := by
      rw [helmholtzL_zeroEqRhs, ← hpde r hr]; abel
    simpa only [PeriodicSobolev.helmholtzInvL_helmholtzL] using
      congrArg (PeriodicSobolev.helmholtzInvL 0) hhelm
  let φ : ℝ → ℝ := fun r ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u r) (γ r)
  let g : ℝ → ℝ := fun r ↦
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (ut r) (γ r) +
      c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u r) (γ r) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u r)) (γ r)
  have hφ_der : ∀ r ∈ Icc 0 τ, HasDerivWithinAt φ (g r) (Icc 0 τ) r := fun r hr ↦ by
    have hw := hasDerivWithinAt_evalLift_comp ((hut_deriv r (hsub hr)).mono hsub)
      (hasDerivWithinAt_charFlowOnIcc c 1 hτ.1 (hu_cont.mono hsub) hr x₀)
    have hφ_eq : φ = fun s ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u s)) (γ s) :=
      funext fun s ↦ (PeriodicSobolev.evalLift_toLower (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        (u s) (γ s)).symm
    rw [hφ_eq]
    refine hw.congr_deriv ?_
    rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1),
      ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) (u r), PeriodicSobolev.evalLift_toLower,
      charVel_apply, pow_one]
    dsimp only [g]; ring
  have hg_cont : ContinuousOn g (Icc 0 τ) := by
    have h1 : ContinuousOn (fun r ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (ut r) (γ r))
        (Icc 0 τ) :=
      (continuousOn_evalLift_prod (by omega : 1 ≤ 2) (hut_cont.mono hsub)).comp
        (continuousOn_id.prodMk hγ_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have h2 : ContinuousOn (fun r ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u r) (γ r))
        (Icc 0 τ) :=
      (continuousOn_evalLift_prod (by omega : 1 ≤ 3) (hu_cont.mono hsub)).comp
        (continuousOn_id.prodMk hγ_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have h3 : ContinuousOn (fun r ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.derivL 2 (u r)) (γ r)) (Icc 0 τ) :=
      (continuousOn_evalLift_prod (by omega : 1 ≤ 2)
        ((PeriodicSobolev.derivL 2).continuous.comp_continuousOn (hu_cont.mono hsub))).comp
        (continuousOn_id.prodMk hγ_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
    exact h1.add ((continuousOn_const.mul h2).mul h3)
  have hφ_cont : ContinuousOn φ (Icc 0 τ) := fun r hr ↦ (hφ_der r hr).continuousWithinAt
  have hint_eq : ∫ r in (0 : ℝ)..τ, g r = φ τ - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hφ_cont
      (fun r hr ↦ (hφ_der r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      (hg_cont.intervalIntegrable_of_Icc hτ.1)
  have hg_bd : ∀ r ∈ Icc 0 τ, |g r| ≤ (3 * |c| / 4) * K ^ 2 := fun r hr ↦ by
    have hg_eq : g r = -nonlocalFlux 0 c 1 (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u r)).toRealFracSobolev (γ r) := by
      dsimp only [g]
      rw [hut_eq r (hsub hr)]
      exact evalLift_zeroEqRhs_eq_nonlocal c (u r) (γ r)
    rw [hg_eq, abs_neg]
    exact abs_nonlocalFlux_zeroEq_le c (u r) (hbdd r (hsub hr)) (γ r)
  have hint_bd : |φ τ - φ 0| ≤ (3 * |c| / 4) * K ^ 2 * T := by
    rw [← hint_eq]
    calc |∫ r in (0 : ℝ)..τ, g r|
        ≤ ∫ r in (0 : ℝ)..τ, |g r| := intervalIntegral.abs_integral_le_integral_abs hτ.1
      _ ≤ ∫ _ in (0 : ℝ)..τ, (3 * |c| / 4) * K ^ 2 :=
          intervalIntegral.integral_mono_on hτ.1
            (hg_cont.abs.intervalIntegrable_of_Icc hτ.1) intervalIntegrable_const
            hg_bd
      _ = (3 * |c| / 4) * K ^ 2 * τ := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ _]
      _ ≤ (3 * |c| / 4) * K ^ 2 * T :=
          mul_le_mul_of_nonneg_left hτ.2.le (by positivity)
  have hφ0 : |φ 0| ≤ M₀ := by dsimp only [φ]; rw [hγ0]; exact hM₀_le x₀
  have hφτ : φ τ = PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y := by
    dsimp only [φ]; rw [hγτ]
  rw [← hφτ]
  linarith [(abs_sub_abs_le_abs_sub (φ τ) (φ 0)).trans hint_bd]

/-- **Lemma 5.1 (`lem5.1`, `template.tex:450-454`)**: if `0 < c`, `0 < T`, and `u` is a strong
solution of `(2.2.1)` on `[0, T)` with non-sign-changing `m₀` (so Lemma 4.1 holds), then
`sup_{t ∈ [0, T)} ‖u(t, ·)‖_{L^\infty(𝕊)} < ∞`. -/
theorem lem5_1 {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    (∃ B > 0, ∀ t ∈ Ico 0 T, ∀ x : ℝ,
        |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| ≤ B) ∧
      BddAbove { r : ℝ | ∃ t ∈ Ico 0 T, ∃ x : ℝ,
        r = |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| } := by
  let K : ℝ := ∫ y in (0 : ℝ)..1, |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y|
  obtain ⟨M₀, hM₀_nn, _, hbd⟩ := lem5_1_of_deriv_bdd hu fun t ht x ↦
    lem4_1_sharp hc hu hm0 ht x
  let B : ℝ := M₀ + (3 * |c| / 4) * K ^ 2 * T + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨⟨B, hB, fun t ht x ↦ (hbd t ht x).trans (by dsimp only [B]; linarith)⟩,
    ⟨B, ?_⟩⟩
  rintro _ ⟨t, ht, x, rfl⟩
  exact (hbd t ht x).trans (by dsimp only [B]; linarith)

/-- Finite-interval **Theorem 2.2 (`thm2.2`)**: if `0 < c` and a strong solution `u` of `(2.2.1)`
on `[0, T)` satisfies `|u(t, x)| + |u_x(t, x)| < M`, then `‖u(t)‖_{H^3(𝕊)}` remains uniformly
bounded on `[0, T)` (`‖u t‖ ≤ Real.exp (c * (M / 2) * t) * ‖u 0‖`). -/
theorem thm2_2_finite {c T M : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u) (hM : 0 < M)
    (hbdd : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| +
        |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| < M) :
    (∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c * (M / 2) * t) * ‖u 0‖) ∧
      ∃ B > 0, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ B := by
  have hux : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| ≤ M := fun t ht x ↦ by
    linarith [abs_nonneg (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x), hbdd t ht x]
  have hexp := lem4_2_of_deriv_bdd hc hu hM.le hux
  refine ⟨hexp, Real.exp (c * (M / 2) * max T 0) * ‖u 0‖ + 1, by positivity, fun t ht ↦ ?_⟩
  have hle : Real.exp (c * (M / 2) * t) ≤ Real.exp (c * (M / 2) * max T 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.le.trans (le_max_left _ _))
      (by positivity))
  calc ‖u t‖ ≤ Real.exp (c * (M / 2) * t) * ‖u 0‖ := hexp t ht
    _ ≤ Real.exp (c * (M / 2) * max T 0) * ‖u 0‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ ≤ Real.exp (c * (M / 2) * max T 0) * ‖u 0‖ + 1 := by linarith

/-- **Theorem 2.2 (`thm2.2`, `template.tex:211-217`)**: if `u ∈ C^0([0, ∞), H^3(𝕊)) ∩
C^1([0, ∞), H^2(𝕊))` is a global strong solution of `(2.2.1)` (`c > 0`) satisfying
`‖u‖_{L^\infty} + ‖u_x‖_{L^\infty} < M`, then `‖u(t)‖_{H^3(𝕊)}` does not blow up in finite time
(for every finite `T > 0`, `‖u‖_{H^3}` is bounded on `[0, T)` and does not tend to `+∞` as
`t → T⁻`). -/
theorem thm2_2 {c M : ℝ} (hc : 0 < c) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ici 0) u) (hM : 0 < M)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x| +
        |deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t)) x| < M) :
    ∀ T : ℝ, 0 < T →
      (∀ t ∈ Ico 0 T, ‖u t‖ ≤ Real.exp (c * (M / 2) * t) * ‖u 0‖) ∧
        (∃ B > 0, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ B) ∧
        ¬ Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T) atTop := by
  intro T hT
  obtain ⟨hexp, B, hB, hbd⟩ := thm2_2_finite hc (hu.mono Ico_subset_Ici_self) hM
    (fun t ht x ↦ hbdd t ht.1 x)
  refine ⟨hexp, ⟨B, hB, hbd⟩, fun htend ↦ ?_⟩
  obtain ⟨t, ht_gt, ht_ioo⟩ :=
    ((htend.eventually (Filter.eventually_gt_atTop B)).and
      (Ioo_mem_nhdsLT hT)).exists
  exact (not_lt.mpr (hbd t ⟨ht_ioo.1.le, ht_ioo.2⟩)) ht_gt

end Lemma51AndTheorem22

end Papers.arxiv_2202_07110
