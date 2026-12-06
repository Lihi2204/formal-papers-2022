module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2205_04576.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2205_04576.FresnelTail
import Papers.arxiv_2205_04576.IntegralBounds

/-!
# Stationary-Phase Estimates for Oscillatory Integrals (Lemma 3.4)

This module formalizes Lemma 3.4 (`\label{lem:the-child}`) of Section 3
(`\label{sec:integralbounds}`) of Banks (`arXiv:2205.04576`), together with the strengthened
$O_{\xi, B}(X^{-1/8})$ stationary-phase error bound needed when summing over $O(X \log X)$
nontrivial zeta zeros:
- **Off-stationary decay** (`exists_norm_oscIntegral_le_of_notMem_Icc`): for
  $\gamma_\star \notin [a_\star, b_\star]$, fourfold integration by parts via Lemma 3.2 yields
  $\|\mathcal{I}(\gamma)\| \le C X^{1/2} \max\{X^{-2} |\gamma|^{-2}, |\gamma|^{-4}\}$.
- **Strengthened stationary-phase asymptotic**
  (`exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth`): for
  $\gamma_\star \in [a_\star, b_\star]$, splitting at $\Delta = X^{-3/8}$, retaining boundary
  terms at $\gamma_\star \pm \Delta$ in three integration-by-parts steps for $\mathcal{J}_\infty$,
  canceling odd linear/cubic terms on $[-\Delta, \Delta]$ in $\mathcal{J}_\star$, and extending
  the Fresnel integral via Lemma 3.3 yields error $O_{\xi, B}(X^{-1/8})$.
- **Verbatim Lemma 3.4 stationary-phase asymptotic** (`exists_norm_oscIntegral_sub_main_le`):
  immediate corollary with error $O_{\xi, B}(X^{-1/10})$.

## Main declarations

- `Papers.arxiv_2205_04576.aStar`, `aStar_def`, `aStar_pos`, `aStar_lt`,
  `Papers.arxiv_2205_04576.bStar`, `bStar_def`, `lt_bStar`,
  `Papers.arxiv_2205_04576.gammaStar`, `gammaStar_def`,
  `Papers.arxiv_2205_04576.oscIntegral`, `oscIntegral_def`: stationary-phase thresholds and
  oscillatory integral $\mathcal{I}(\gamma)$.
- `Papers.arxiv_2205_04576.exists_norm_oscIntegral_le_of_notMem_Icc`: Lemma 3.4 (Case 1).
- `Papers.arxiv_2205_04576.exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth`: strengthened
  $O_{\xi, B}(X^{-1/8})$ bound for Lemma 3.4 (Case 2).
- `Papers.arxiv_2205_04576.exists_norm_oscIntegral_sub_main_le`: Lemma 3.4 (Case 2, verbatim
  $O_{\xi, B}(X^{-1/10})$ bound).

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Lemma 3.4 (`\label{lem:the-child}`, lines 421–631).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff Distributions

/-! ### 1. Stationary-Phase Thresholds and Oscillatory Integral -/

/-- Lower stationary-phase threshold $a_\star = (1 + 2 a - \sqrt{1 + 4 a}) / 2$. -/
noncomputable def aStar (a : ℝ) : ℝ := (1 + 2 * a - Real.sqrt (1 + 4 * a)) / 2

/-- Defining formula for `aStar`. -/
theorem aStar_def (a : ℝ) : aStar a = (1 + 2 * a - Real.sqrt (1 + 4 * a)) / 2 := by rfl

/-- For every $a > 0$, the threshold `aStar a` is strictly positive. -/
theorem aStar_pos {a : ℝ} (ha : 0 < a) : 0 < aStar a := by
  rw [aStar_def]
  have hsq : Real.sqrt (1 + 4 * a) < 1 + 2 * a := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  linarith

/-- For every $a > 0$, we have `aStar a < a`. -/
theorem aStar_lt {a : ℝ} (ha : 0 < a) : aStar a < a := by
  rw [aStar_def]
  have h1 : (1 : ℝ) < Real.sqrt (1 + 4 * a) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  linarith

/-- Upper stationary-phase threshold $b_\star = (1 + 2 b + \sqrt{1 + 4 b}) / 2$. -/
noncomputable def bStar (b : ℝ) : ℝ := (1 + 2 * b + Real.sqrt (1 + 4 * b)) / 2

/-- Defining formula for `bStar`. -/
theorem bStar_def (b : ℝ) : bStar b = (1 + 2 * b + Real.sqrt (1 + 4 * b)) / 2 := by rfl

/-- For every $b > 0$, we have `b < bStar b`. -/
theorem lt_bStar {b : ℝ} (hb : 0 < b) : b < bStar b := by
  rw [bStar_def]
  linarith [Real.sqrt_pos.mpr (show 0 < 1 + 4 * b by linarith)]

/-- Stationary point $\gamma_\star = \gamma / (2 \pi \xi X)$. -/
noncomputable def gammaStar (ξ X γ : ℝ) : ℝ := γ / (2 * Real.pi * ξ * X)

/-- Defining formula for `gammaStar`. -/
theorem gammaStar_def (ξ X γ : ℝ) : gammaStar ξ X γ = γ / (2 * Real.pi * ξ * X) := by rfl

/-- Oscillatory integral
$\mathcal{I}(\gamma) = \int_0^\infty \mathbf{e}(-u \xi) B(u / X) u^{-1/2 + i \gamma}\,du$. -/
noncomputable def oscIntegral (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (X γ : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    (Real.fourierChar (-u * ξ) : ℂ) * B (u / X) * (u : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)

/-- Defining formula for `oscIntegral`. -/
theorem oscIntegral_def (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (X γ : ℝ) :
    oscIntegral ξ B X γ =
      ∫ u in Set.Ioi (0 : ℝ),
        (Real.fourierChar (-u * ξ) : ℂ) * B (u / X) *
          (u : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) := by
  rfl

/-! ### 2. Change of Variables and Integration-by-Parts Recursion -/

private noncomputable def phaseF (ξ X γ u : ℝ) : ℝ :=
  -2 * Real.pi * ξ * u + (γ / X) * Real.log u

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_two_pi_I_mul {ξ X : ℝ} (hξ : 0 < ξ) (hX : 0 < X) :
    ‖2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)‖ = 2 * Real.pi * ξ * X := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    Complex.norm_of_nonneg hξ.le, Complex.norm_of_nonneg hX.le]
  ring

private lemma norm_cpow_half_add_I_mul {X : ℝ} (hX : 0 < X) (γ : ℝ) :
    ‖(X : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ = X ^ (1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]; simp

private lemma oscIntegral_eq_cpow_mul_intervalIntegral
    (ξ : ℝ) {a b a' b' X : ℝ} (ha' : 0 < a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (hX : 0 < X) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b) (γ : ℝ) :
    oscIntegral ξ B X γ =
      (X : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        ∫ t in a'..b',
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
            testFunctionMulCpow B (-1 / 2 : ℂ) t := by
  let F : ℝ → ℂ := fun u ↦
    (Real.fourierChar (-u * ξ) : ℂ) * B (u / X) * (u : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)
  have ha'b' : a' ≤ b' := by linarith
  have hXab' : X * a' ≤ X * b' := mul_le_mul_of_nonneg_left ha'b' hX.le
  have hrestrict : oscIntegral ξ B X γ = ∫ u in (X * a')..(X * b'), F u := by
    rw [oscIntegral_def, intervalIntegral.integral_of_le hXab']
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun u hu ↦ by simp only [mem_Ioi]; nlinarith [hu.1])
      (Eventually.of_forall fun u ⟨_, hn⟩ ↦ ?_)
    have hnot : u / X ∉ tsupport (B : ℝ → ℂ) := fun hm ↦ by
      have hm' := hsupp hm
      exact hn ⟨by nlinarith [(le_div_iff₀' hX).mp hm'.1],
        by nlinarith [(div_le_iff₀' hX).mp hm'.2]⟩
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hscale := intervalIntegral.integral_comp_mul_left (f := F) (a := a') (b := b') (c := X)
    hX.ne'
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hmul : ∫ u in (X * a')..(X * b'), F u = (X : ℂ) * ∫ t in a'..b', F (X * t) := by
    rw [Complex.real_smul] at hscale
    rw [hscale]; push_cast; field_simp [hXc]
  rw [hrestrict, hmul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le ha'b'] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha' ht.1
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hX_pow : (X : ℂ) * (X : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      (X : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) := by
    calc (X : ℂ) * (X : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)
        = (X : ℂ) ^ (1 : ℂ) * (X : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) := by
          rw [Complex.cpow_one]
      _ = (X : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ hXc]; congr 1; ring
  have ht_split : (t : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      (t : ℂ) ^ (-1 / 2 : ℂ) * Complex.exp ((Real.log t : ℂ) * ((γ : ℂ) * Complex.I)) := by
    rw [Complex.cpow_add _ _ htc]; congr 1
    rw [Complex.cpow_def_of_ne_zero htc, Complex.ofReal_log ht_pos.le]
  have hphase_exp : Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) =
      (Real.fourierChar (-(X * t) * ξ) : ℂ) *
        Complex.exp ((Real.log t : ℂ) * ((γ : ℂ) * Complex.I)) := by
    rw [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1; dsimp only [phaseF]; push_cast; field_simp [hXc]
  dsimp only [F]
  rw [mul_div_cancel_left₀ t hX.ne', Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hX.le ht_pos.le, ht_split, testFunctionMulCpow_apply,
    hphase_exp]
  linear_combination ((Real.fourierChar (-(X * t) * ξ) : ℂ) *
    Complex.exp ((Real.log t : ℂ) * ((γ : ℂ) * Complex.I)) * (B t * (t : ℂ) ^ (-1 / 2 : ℂ))) *
    hX_pow

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_exp_phase_mul_opLDL
    {ξ X γ u : ℝ} (hξ : 0 < ξ) (hX : 0 < X) (hu_pos : 0 < u) (hu_ne : u ≠ gammaStar ξ X γ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
          opLDL (gammaStar ξ X γ) k (g : ℝ → ℂ) t)
      ((2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)) *
          (Complex.exp (Complex.I * ((X * phaseF ξ X γ u : ℝ) : ℂ)) *
            opDL (gammaStar ξ X γ) k (g : ℝ → ℂ) u) +
        Complex.exp (Complex.I * ((X * phaseF ξ X γ u : ℝ) : ℂ)) *
          opDL (gammaStar ξ X γ) (k + 1) (g : ℝ → ℂ) u) u := by
  have hd_phase : HasDerivAt (fun t : ℝ ↦ X * phaseF ξ X γ t)
      (2 * Real.pi * ξ * X * ((gammaStar ξ X γ - u) / u)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * ξ * t) (-2 * Real.pi * ξ) u := by
      simpa using (hasDerivAt_id u).const_mul (-2 * Real.pi * ξ)
    have h2 := (Real.hasDerivAt_log hu_pos.ne').const_mul (γ / X)
    refine ((h1.add h2).const_mul X).congr_deriv ?_
    rw [gammaStar_def]; field_simp [hξ.ne', hX.ne', hu_pos.ne', Real.pi_ne_zero]; ring
  have hd_arg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ))
      (Complex.I * ((2 * Real.pi * ξ * X * ((gammaStar ξ X γ - u) / u) : ℝ) : ℂ)) u :=
    (((hasDerivAt_ofReal _).scomp u hd_phase).congr_deriv (by simp)).const_mul Complex.I
  have hd_exp := hd_arg.cexp
  have hd_opLDL : HasDerivAt (opLDL (gammaStar ξ X γ) k (g : ℝ → ℂ))
      (opDL (gammaStar ξ X γ) (k + 1) (g : ℝ → ℂ) u) u := by
    have hdiff : DifferentiableAt ℝ (opLDL (gammaStar ξ X γ) k (g : ℝ → ℂ)) u :=
      ((contDiffOn_opLDL_compl g (gammaStar ξ X γ) k).differentiableOn (by simp)).differentiableAt
        (isOpen_ne.mem_nhds hu_ne)
    rw [opDL_succ, opD_def, ← opLDL_eq]; exact hdiff.hasDerivAt
  refine (hd_exp.mul hd_opLDL).congr_deriv ?_
  rw [opLDL_eq, opL_def]
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hsubc : (gammaStar ξ X γ : ℂ) - (u : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hu_ne.symm
  push_cast
  field_simp [huc, hsubc]

private lemma ibp_step_intervalIntegral
    {ξ X γ p q : ℝ} (hξ : 0 < ξ) (hX : 0 < X) (hpq : p ≤ q)
    (hdom : ∀ u ∈ Icc p q, 0 < u ∧ u ≠ gammaStar ξ X γ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    (2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)) *
        (∫ t in p..q,
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
            opDL (gammaStar ξ X γ) k (g : ℝ → ℂ) t) +
      (∫ t in p..q,
        Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
          opDL (gammaStar ξ X γ) (k + 1) (g : ℝ → ℂ) t) =
      Complex.exp (Complex.I * ((X * phaseF ξ X γ q : ℝ) : ℂ)) *
          opLDL (gammaStar ξ X γ) k (g : ℝ → ℂ) q -
        Complex.exp (Complex.I * ((X * phaseF ξ X γ p : ℝ) : ℂ)) *
          opLDL (gammaStar ξ X γ) k (g : ℝ → ℂ) p := by
  have hcont_exp : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ))) (Icc p q) := by
    have hlog : ContinuousOn Real.log (Icc p q) :=
      Real.continuousOn_log.mono fun u hu ↦ (hdom u hu).1.ne'
    have hph : ContinuousOn (fun t : ℝ ↦ X * phaseF ξ X γ t) (Icc p q) :=
      continuousOn_const.mul
        ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hlog))
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hph))
  have hsub : Icc p q ⊆ {u : ℝ | u ≠ gammaStar ξ X γ} := fun u hu ↦ (hdom u hu).2
  have hc0 : ContinuousOn (fun t ↦ Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
      opDL (gammaStar ξ X γ) k (g : ℝ → ℂ) t) (uIcc p q) := by
    rw [uIcc_of_le hpq]
    exact hcont_exp.mul ((contDiffOn_opDL_compl g (gammaStar ξ X γ) k).continuousOn.mono hsub)
  have hc1 : ContinuousOn (fun t ↦ Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
      opDL (gammaStar ξ X γ) (k + 1) (g : ℝ → ℂ) t) (uIcc p q) := by
    rw [uIcc_of_le hpq]
    exact hcont_exp.mul ((contDiffOn_opDL_compl g (gammaStar ξ X γ) (k + 1)).continuousOn.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by
      rw [uIcc_of_le hpq] at hu
      exact hasDerivAt_exp_phase_mul_opLDL hξ hX (hdom u hu).1 (hdom u hu).2 g k)
    ((hc0.intervalIntegrable.const_mul _).add hc1.intervalIntegrable)
  rw [intervalIntegral.integral_add (hc0.intervalIntegrable.const_mul _) hc1.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-! ### 3. Case 1 of Lemma 3.4: Off-Stationary Decay -/

private lemma quadratic_aStar_bStar (c x : ℝ) (hc : 0 < c) :
    (x - aStar c) * (x - bStar c) = (x - c) ^ 2 - x := by
  rw [aStar_def, bStar_def]
  have hsq : Real.sqrt (1 + 4 * c) ^ 2 = 1 + 4 * c := Real.sq_sqrt (by linarith)
  nlinarith

private lemma abs_sub_gammaStar_ge_of_notMem_Icc
    {a b u γstar : ℝ} (ha : 0 < a) (hab : a < b)
    (hu : u ∈ Icc a b) (hnot : γstar ∉ Icc (aStar a) (bStar b)) :
    min 1 (2 * Real.sqrt a) * Real.sqrt |γstar| ≤ |u - γstar| := by
  have hb : 0 < b := ha.trans hab
  by_cases hneg : γstar < 0
  · have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have h2 : Real.sqrt |γstar| ^ 2 = |γstar| := Real.sq_sqrt (abs_nonneg _)
    have hamgm : 2 * Real.sqrt a * Real.sqrt |γstar| ≤ a + |γstar| := by
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt |γstar|)]
    calc min 1 (2 * Real.sqrt a) * Real.sqrt |γstar|
        ≤ 2 * Real.sqrt a * Real.sqrt |γstar| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ a + |γstar| := hamgm
      _ ≤ u - γstar := by rw [abs_of_neg hneg]; linarith [hu.1]
      _ = |u - γstar| := (abs_of_pos (by linarith [hu.1])).symm
  · have hnn : 0 ≤ γstar := not_lt.mp hneg
    have hsqrt_le : Real.sqrt |γstar| ≤ |u - γstar| := by
      rw [abs_of_nonneg hnn]
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with hlt | hgt
      · have hlt' : γstar < aStar a := not_le.mp hlt
        have hpos := mul_pos_of_neg_of_neg (show γstar - aStar a < 0 by linarith)
          (show γstar - bStar a < 0 by linarith [aStar_lt ha, lt_bStar ha])
        rw [quadratic_aStar_bStar a γstar ha] at hpos
        rw [abs_of_pos (by linarith [aStar_lt ha, hu.1])]
        exact Real.sqrt_le_iff.mpr
          ⟨by linarith [aStar_lt ha, hu.1], by nlinarith [hu.1, aStar_lt ha]⟩
      · have hgt' : bStar b < γstar := not_le.mp hgt
        have hpos := mul_pos (show 0 < γstar - aStar b by linarith [aStar_lt hb, lt_bStar hb])
          (show 0 < γstar - bStar b by linarith)
        rw [quadratic_aStar_bStar b γstar hb] at hpos
        rw [abs_sub_comm, abs_of_pos (by linarith [lt_bStar hb, hu.2])]
        exact Real.sqrt_le_iff.mpr
          ⟨by linarith [lt_bStar hb, hu.2], by nlinarith [hu.2, lt_bStar hb]⟩
    calc min 1 (2 * Real.sqrt a) * Real.sqrt |γstar|
        ≤ 1 * Real.sqrt |γstar| :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ |u - γstar| := by rwa [one_mul]

private lemma exists_interval_avoiding_gammaStar
    {a b γstar : ℝ} (ha : 0 < a) (hab : a < b) (hnot : γstar ∉ Icc (aStar a) (bStar b)) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ b < b' ∧ ∀ u ∈ Icc a' b', 0 < u ∧ u ≠ γstar := by
  by_cases hlt : γstar < a
  · refine ⟨max (a / 2) ((γstar + a) / 2), b + 1, lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith), by linarith, fun u hu ↦ ?_⟩
    exact ⟨by linarith [hu.1, le_max_left (a / 2) ((γstar + a) / 2)],
      by linarith [hu.1, le_max_right (a / 2) ((γstar + a) / 2)]⟩
  · have hge : a ≤ γstar := not_lt.mp hlt
    have hb : 0 < b := ha.trans hab
    have hgt : b < γstar := by
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exfalso; linarith [aStar_lt ha]
      · exact (lt_bStar hb).trans (not_le.mp h2)
    exact ⟨a / 2, (b + γstar) / 2, by linarith, by linarith, by linarith,
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩

/-- **Off-stationary oscillatory integral decay**: for $\xi > 0$,
$B \in C_c^\infty(\mathbb{R}^+)$ supported in $[a, b]$ ($0 < a < b$), $X > X_B$, and $\gamma \ne 0$
with $\gamma_\star \notin [a_\star, b_\star]$,
$$\|\mathcal{I}(\gamma)\| \le C X^{1/2} \max\{X^{-2} |\gamma|^{-2}, |\gamma|^{-4}\}.$$ -/
theorem exists_norm_oscIntegral_le_of_notMem_Icc
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hab : a < b)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X → ∀ γ : ℝ, γ ≠ 0 →
      gammaStar ξ X γ ∉ Set.Icc (aStar a) (bStar b) →
        ‖oscIntegral ξ B X γ‖ ≤
          C * X ^ (1 / 2 : ℝ) * max (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) (|γ| ^ (-4 : ℝ)) := by
  let g := testFunctionMulCpow B (-1 / 2 : ℂ)
  have hg_supp : tsupport (g : ℝ → ℂ) ⊆ Icc a b :=
    (tsupport_testFunctionMulCpow_subset B (-1 / 2 : ℂ)).trans hsupp
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_norm_opDL_le g 4
  set cₐ : ℝ := min 1 (2 * Real.sqrt a)
  have hcₐ_pos : 0 < cₐ := lt_min zero_lt_one (by positivity)
  set Kₐ : ℝ := max (cₐ ^ (-4 : ℝ)) (cₐ ^ (-8 : ℝ))
  set Kξ : ℝ := max ((2 * Real.pi * ξ) ^ (-2 : ℝ)) 1
  have hKₐ_pos : 0 < Kₐ := lt_max_of_lt_left (Real.rpow_pos_of_pos hcₐ_pos _)
  have hKξ_pos : 0 < Kξ := lt_max_of_lt_right zero_lt_one
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨(b - a) * C₄ * Kₐ * Kξ, by positivity, fun X hX γ hγ hnot ↦ ?_⟩
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  set γstar : ℝ := gammaStar ξ X γ
  obtain ⟨a', b', ha'_pos, ha'a, hbb', hdom⟩ := exists_interval_avoiding_gammaStar ha hab hnot
  have ha'b' : a' ≤ b' := by linarith
  have hosc := oscIntegral_eq_cpow_mul_intervalIntegral ξ ha'_pos ha'a hab hbb' hX_pos B hsupp γ
  let J : ℕ → ℂ := fun k ↦
    ∫ t in a'..b',
      Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * opDL γstar k (g : ℝ → ℂ) t
  have hw_pos : 0 < 2 * Real.pi * ξ * X := by positivity
  have hstep : ∀ k : ℕ, ‖J k‖ = (2 * Real.pi * ξ * X)⁻¹ * ‖J (k + 1)‖ := fun k ↦ by
    have hibp := ibp_step_intervalIntegral hξ hX_pos ha'b' hdom g k
    have hnot_b' : b' ∉ tsupport (g : ℝ → ℂ) := fun hm ↦ by linarith [(hg_supp hm).2]
    have hnot_a' : a' ∉ tsupport (g : ℝ → ℂ) := fun hm ↦ by linarith [(hg_supp hm).1]
    rw [opLDL_eq_zero_of_notMem_tsupport g γstar k hnot_b',
      opLDL_eq_zero_of_notMem_tsupport g γstar k hnot_a',
      mul_zero, mul_zero, sub_zero] at hibp
    have hnorm := congrArg norm (show (2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)) * J k =
      -J (k + 1) by linear_combination hibp)
    rw [norm_mul, norm_two_pi_I_mul hξ hX_pos, norm_neg] at hnorm
    field_simp [hw_pos.ne']; linarith
  have hJ0_eq : ‖J 0‖ = (2 * Real.pi * ξ * X) ^ (-4 : ℝ) * ‖J 4‖ := by
    rw [hstep 0, hstep 1, hstep 2, hstep 3, Real.rpow_neg hw_pos.le]; norm_num; ring
  have hγstar_pos : 0 < |γstar| := by
    rw [show γstar = γ / (2 * Real.pi * ξ * X) from rfl, abs_div, abs_of_pos hw_pos]
    exact div_pos (abs_pos.mpr hγ) hw_pos
  set M₄ : ℝ := C₄ * Kₐ * max (|γstar| ^ (-2 : ℝ)) (|γstar| ^ (-4 : ℝ))
  have hbound_pt : ∀ u : ℝ,
      ‖Complex.exp (Complex.I * ((X * phaseF ξ X γ u : ℝ) : ℂ)) * opDL γstar 4 (g : ℝ → ℂ) u‖ ≤
        (Icc a b).indicator (fun _ ↦ M₄) u := fun u ↦ by
    by_cases hu : u ∈ Icc a b
    · rw [indicator_of_mem hu, norm_mul, norm_exp_I_ofReal, one_mul]
      have hu_ge := abs_sub_gammaStar_ge_of_notMem_Icc ha hab hu hnot
      have hlow_pos : 0 < cₐ * Real.sqrt |γstar| := mul_pos hcₐ_pos (Real.sqrt_pos.mpr hγstar_pos)
      have hu_ne : u ≠ γstar := fun h ↦ by rw [h, sub_self, abs_zero] at hu_ge; linarith
      have hrpow_bd : ∀ p : ℝ, p ≤ 0 →
          |u - γstar| ^ (2 * p) ≤ cₐ ^ (2 * p) * |γstar| ^ p := fun p hp ↦ by
        calc |u - γstar| ^ (2 * p)
            ≤ (cₐ * Real.sqrt |γstar|) ^ (2 * p) :=
              Real.rpow_le_rpow_of_nonpos hlow_pos hu_ge (by linarith)
          _ = cₐ ^ (2 * p) * |γstar| ^ p := by
              rw [Real.mul_rpow hcₐ_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                ← Real.rpow_mul (abs_nonneg _)]
              ring_nf
      have h1 : |u - γstar| ^ (-4 : ℝ) ≤ cₐ ^ (-4 : ℝ) * |γstar| ^ (-2 : ℝ) := by
        simpa [show (2 : ℝ) * (-2) = -4 by norm_num] using hrpow_bd (-2) (by norm_num)
      have h2 : |u - γstar| ^ (-8 : ℝ) ≤ cₐ ^ (-8 : ℝ) * |γstar| ^ (-4 : ℝ) := by
        simpa [show (2 : ℝ) * (-4) = -8 by norm_num] using hrpow_bd (-4) (by norm_num)
      have hmax : max (|u - γstar| ^ (-4 : ℝ)) (|u - γstar| ^ (-8 : ℝ)) ≤
          Kₐ * max (|γstar| ^ (-2 : ℝ)) (|γstar| ^ (-4 : ℝ)) :=
        max_le
          (h1.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) hKₐ_pos.le))
          (h2.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) hKₐ_pos.le))
      have hdl : ‖opDL γstar 4 (g : ℝ → ℂ) u‖ ≤
          C₄ * max (|u - γstar| ^ (-4 : ℝ)) (|u - γstar| ^ (-8 : ℝ)) := by
        simpa only [Nat.cast_ofNat, show -(2 * (4 : ℝ)) = (-8 : ℝ) by norm_num] using
          hC₄ γstar u hu_ne
      calc ‖opDL γstar 4 (g : ℝ → ℂ) u‖
          ≤ C₄ * (Kₐ * max (|γstar| ^ (-2 : ℝ)) (|γstar| ^ (-4 : ℝ))) :=
            hdl.trans (mul_le_mul_of_nonneg_left hmax hC₄_pos.le)
        _ = M₄ := by dsimp only [M₄]; ring
    · rw [indicator_of_notMem hu,
        opDL_eq_zero_of_notMem_tsupport g γstar 4 (fun hm ↦ hu (hg_supp hm)), mul_zero, norm_zero]
  have hind_int : Integrable ((Icc a b).indicator fun _ ↦ M₄) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hJ4_le : ‖J 4‖ ≤ (b - a) * M₄ :=
    calc ‖J 4‖
        ≤ ∫ u in a'..b', (Icc a b).indicator (fun _ ↦ M₄) u :=
          intervalIntegral.norm_integral_le_of_norm_le ha'b'
            (Eventually.of_forall fun u _ ↦ hbound_pt u) hind_int.intervalIntegrable
      _ = ∫ u in Ioc a' b', (Icc a b).indicator (fun _ ↦ M₄) u :=
          intervalIntegral.integral_of_le ha'b'
      _ ≤ ∫ u : ℝ, (Icc a b).indicator (fun _ ↦ M₄) u :=
          setIntegral_le_integral hind_int
            (Eventually.of_forall fun u ↦ indicator_nonneg (fun _ _ ↦ by positivity) u)
      _ = (b - a) * M₄ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le hab.le]
  have hpow_comb : (2 * Real.pi * ξ * X) ^ (-4 : ℝ) *
      max (|γstar| ^ (-2 : ℝ)) (|γstar| ^ (-4 : ℝ)) ≤
      Kξ * max (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) (|γ| ^ (-4 : ℝ)) := by
    have h2piξ_pos : 0 < 2 * Real.pi * ξ := by positivity
    have h1 : (2 * Real.pi * ξ * X) ^ (-4 : ℝ) * |γstar| ^ (-2 : ℝ) =
        (2 * Real.pi * ξ) ^ (-2 : ℝ) * (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) := by
      rw [show γstar = γ / (2 * Real.pi * ξ * X) from rfl, abs_div, abs_of_pos hw_pos,
        Real.div_rpow (abs_nonneg _) hw_pos.le, ← mul_div_assoc, mul_comm _ (|γ| ^ (-2 : ℝ)),
        mul_div_assoc, ← Real.rpow_sub hw_pos, show (-4 : ℝ) - (-2) = -2 by norm_num,
        Real.mul_rpow h2piξ_pos.le hX_pos.le]
      ring
    have h2 : (2 * Real.pi * ξ * X) ^ (-4 : ℝ) * |γstar| ^ (-4 : ℝ) = |γ| ^ (-4 : ℝ) := by
      rw [show γstar = γ / (2 * Real.pi * ξ * X) from rfl, abs_div, abs_of_pos hw_pos,
        Real.div_rpow (abs_nonneg _) hw_pos.le]
      field_simp [(Real.rpow_pos_of_pos hw_pos (-4 : ℝ)).ne']
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hw_pos.le _), h1, h2]
    refine max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) hKξ_pos.le) ?_
    calc |γ| ^ (-4 : ℝ) = 1 * |γ| ^ (-4 : ℝ) := (one_mul _).symm
      _ ≤ Kξ * max (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) (|γ| ^ (-4 : ℝ)) :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) hKξ_pos.le
  have hJ0_def : ∫ t in a'..b',
      Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
        testFunctionMulCpow B (-1 / 2 : ℂ) t = J 0 := by
    simp only [J, opDL_zero, g]
  rw [hosc, norm_mul, norm_cpow_half_add_I_mul hX_pos, hJ0_def, hJ0_eq]
  calc X ^ (1 / 2 : ℝ) * ((2 * Real.pi * ξ * X) ^ (-4 : ℝ) * ‖J 4‖)
      ≤ X ^ (1 / 2 : ℝ) * ((2 * Real.pi * ξ * X) ^ (-4 : ℝ) * ((b - a) * M₄)) := by gcongr
    _ = ((b - a) * C₄ * Kₐ) * X ^ (1 / 2 : ℝ) *
          ((2 * Real.pi * ξ * X) ^ (-4 : ℝ) *
            max (|γstar| ^ (-2 : ℝ)) (|γstar| ^ (-4 : ℝ))) := by
        dsimp only [M₄]; ring
    _ ≤ ((b - a) * C₄ * Kₐ) * X ^ (1 / 2 : ℝ) *
          (Kξ * max (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) (|γ| ^ (-4 : ℝ))) := by gcongr
    _ = ((b - a) * C₄ * Kₐ * Kξ) * X ^ (1 / 2 : ℝ) *
          max (X ^ (-2 : ℝ) * |γ| ^ (-2 : ℝ)) (|γ| ^ (-4 : ℝ)) := by ring

/-! ### 4. Elementary Analytical Lemmas for Stationary Phase -/

private lemma abs_log_one_add_sub_cubic_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)| ≤ 2 * t ^ 4 := by
  let h : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3)
  have hu_le : ∀ s ∈ uIcc 0 t, |s| ≤ |t| := fun s hs ↦ by
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt h (-s ^ 3 / (1 + s)) s := fun s hs ↦ by
    have hpos : 0 < 1 + s := by linarith [(abs_le.mp ((hu_le s hs).trans ht)).1]
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 / (1 + s)) s := by
      simpa [one_div] using ((hasDerivAt_id s).const_add 1).log hpos.ne'
    have hd2 : HasDerivAt (fun r : ℝ ↦ r - r ^ 2 / 2 + r ^ 3 / 3) (1 - s + s ^ 2) s := by
      have hb : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s :=
        (((hasDerivAt_id s).pow 2).div_const 2).congr_deriv (by simp)
      have hc : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (s ^ 2) s :=
        (((hasDerivAt_id s).pow 3).div_const 3).congr_deriv (by simp)
      exact ((hasDerivAt_id s).sub hb).add hc
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hpos.ne']; ring
  have hcont : ContinuousOn (fun s : ℝ ↦ -s ^ 3 / (1 + s)) (uIcc 0 t) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ by
      linarith [(abs_le.mp ((hu_le s hs).trans ht)).1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero] at hftc
  change ‖h t‖ ≤ 2 * t ^ 4
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..t, -s ^ 3 / (1 + s)‖
      ≤ (2 * |t| ^ 3) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          have hs' := hu_le s (uIoc_subset_uIcc hs)
          have h1s : (1 / 2 : ℝ) ≤ 1 + s := by linarith [(abs_le.mp (hs'.trans ht)).1]
          rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow,
            abs_of_pos (show 0 < 1 + s by linarith)]
          calc |s| ^ 3 / (1 + s) ≤ |t| ^ 3 / (1 / 2) :=
                div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hs' 3)
                  (by norm_num) h1s
            _ = 2 * |t| ^ 3 := by ring
    _ = 2 * t ^ 4 := by
        rw [sub_zero, mul_assoc, ← pow_succ,
          show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
        ring

private lemma norm_exp_I_mul_sub_one_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s| := by
  have hd : ∀ r ∈ uIcc 0 s,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (r : ℂ))) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I r := by
      simpa using (hasDerivAt_ofReal r).const_mul Complex.I
    exact h1.cexp.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r : ℝ ↦
      Complex.I * Complex.exp (Complex.I * (r : ℂ))).intervalIntegrable 0 s)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  calc ‖∫ r in (0 : ℝ)..s, Complex.I * Complex.exp (Complex.I * (r : ℂ))‖
      ≤ 1 * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, norm_exp_I_ofReal]
    _ = |s| := by simp

private lemma norm_exp_I_mul_sub_one_add_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ θ ^ 2 := by
  have hd : ∀ s ∈ uIcc 0 θ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ)))
        (Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
      simpa using (hasDerivAt_ofReal s).const_mul Complex.I
    exact (h1.cexp.sub (h1.const_add 1)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)).intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, add_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖
      ≤ |θ| * |θ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (norm_exp_I_mul_sub_one_le s).trans ?_
        have hs' := uIoc_subset_uIcc hs
        rw [mem_uIcc] at hs'
        rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    _ = θ ^ 2 := by rw [sub_zero, ← sq, sq_abs]

private lemma exists_norm_iteratedDeriv_bound
    (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (i : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, ‖iteratedDeriv i (F : ℝ → ℂ) u‖ ≤ M := by
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv i (F : ℝ → ℂ) u‖) :=
    (F.contDiff.continuous_iteratedDeriv i (by simp)).norm
  obtain ⟨a, b, _, hab, hsupp⟩ := exists_Icc_tsupport_subset F
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.continuousOn
  refine ⟨max 1 (‖iteratedDeriv i (F : ℝ → ℂ) u₀‖ + 1), lt_max_of_lt_left zero_lt_one, fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc a b
  · exact (hu₀ hu).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  · have hopen := (isClosed_tsupport (F : ℝ → ℂ)).isOpen_compl
    have hev : (F : ℝ → ℂ) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds (fun hm ↦ hu (hsupp hm))] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    rw [hev.iteratedDeriv i |>.eq_of_nhds, iteratedDeriv_const_zero, norm_zero]
    positivity

private lemma norm_testFunction_taylor_rem_le
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {M₂ : ℝ} (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ u : ℝ, ‖iteratedDeriv 2 (g : ℝ → ℂ) u‖ ≤ M₂) (c v : ℝ) :
    ‖g (c + v) - (g c + (v : ℂ) * deriv (g : ℝ → ℂ) c)‖ ≤ M₂ * v ^ 2 := by
  have hdiff0 : Differentiable ℝ (g : ℝ → ℂ) := g.contDiff.differentiable (by simp)
  have hdiff1 : Differentiable ℝ (deriv (g : ℝ → ℂ)) := by
    have h := g.contDiff.differentiable_iteratedDeriv 1 (by simp)
    rwa [iteratedDeriv_one] at h
  have hiter2 : iteratedDeriv 2 (g : ℝ → ℂ) = deriv (deriv (g : ℝ → ℂ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1_lip : ∀ s : ℝ, ‖deriv (g : ℝ → ℂ) (c + s) - deriv (g : ℝ → ℂ) c‖ ≤ M₂ * |s| :=
    fun s ↦ by
      have hd : ∀ r ∈ uIcc 0 s,
          HasDerivAt (fun t : ℝ ↦ deriv (g : ℝ → ℂ) (c + t))
            (iteratedDeriv 2 (g : ℝ → ℂ) (c + r)) r := fun r _ ↦ by
        have hadd : HasDerivAt (fun t : ℝ ↦ c + t) 1 r := by
          simpa using (hasDerivAt_id r).const_add c
        exact ((hdiff1.differentiableAt (x := c + r)).hasDerivAt.scomp r hadd).congr_deriv
          (by rw [one_smul, hiter2])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((g.contDiff.continuous_iteratedDeriv 2 (by simp)).comp
          (continuous_const.add continuous_id)).intervalIntegrable 0 s)
      simp only [add_zero] at hftc
      rw [← hftc]
      calc ‖∫ r in (0 : ℝ)..s, iteratedDeriv 2 (g : ℝ → ℂ) (c + r)‖
          ≤ M₂ * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hM₂ _
        _ = M₂ * |s| := by simp
  have hd0 : ∀ s ∈ uIcc 0 v,
      HasDerivAt (fun t : ℝ ↦ g (c + t) - (g c + (t : ℂ) * deriv (g : ℝ → ℂ) c))
        (deriv (g : ℝ → ℂ) (c + s) - deriv (g : ℝ → ℂ) c) s := fun s _ ↦ by
    have hadd : HasDerivAt (fun t : ℝ ↦ c + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add c
    have hg' : HasDerivAt (fun t : ℝ ↦ g (c + t)) (deriv (g : ℝ → ℂ) (c + s)) s :=
      ((hdiff0.differentiableAt (x := c + s)).hasDerivAt.scomp s hadd).congr_deriv
        (by rw [one_smul])
    have hlin : HasDerivAt (fun t : ℝ ↦ g c + (t : ℂ) * deriv (g : ℝ → ℂ) c)
        (deriv (g : ℝ → ℂ) c) s := by
      simpa using ((hasDerivAt_ofReal s).mul_const (deriv (g : ℝ → ℂ) c)).const_add (g c)
    exact hg'.sub hlin
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0
    (((hdiff1.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).intervalIntegrable 0 v)
  simp only [add_zero, Complex.ofReal_zero, zero_mul, sub_self, sub_zero] at hftc0
  rw [← hftc0]
  calc ‖∫ s in (0 : ℝ)..v, (deriv (g : ℝ → ℂ) (c + s) - deriv (g : ℝ → ℂ) c)‖
      ≤ (M₂ * |v|) * |v - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        refine (hd1_lip s).trans (mul_le_mul_of_nonneg_left ?_ hM₂_pos.le)
        have hs' := uIoc_subset_uIcc hs
        rw [mem_uIcc] at hs'
        rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    _ = M₂ * v ^ 2 := by rw [sub_zero, mul_assoc, ← sq, sq_abs]

private lemma intervalIntegral_odd_eq_zero {h : ℝ → ℂ} (hodd : ∀ v : ℝ, h (-v) = -h v) (Δ : ℝ) :
    ∫ v in (-Δ)..Δ, h v = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := -Δ) (b := Δ)
  simp only [neg_neg] at hcomp
  simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∫ v in (-Δ)..Δ, h v = 0 by
    linear_combination -hcomp)).resolve_left (by norm_num)

private lemma main_term_algebra
    {ξ X γ : ℝ} (hξ : 0 < ξ) (hX : 0 < X) (hγ : 0 < γ)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (X : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((X * phaseF ξ X γ (gammaStar ξ X γ) : ℝ) : ℂ)) *
          testFunctionMulCpow B (-1 / 2 : ℂ) (gammaStar ξ X γ) *
          (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
            ((Real.sqrt (Real.pi / (Real.pi * ξ * X / gammaStar ξ X γ)) : ℝ) : ℂ))) =
      (ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) *
        (Real.fourierChar (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) +
          7 / 8) : ℂ) * B (gammaStar ξ X γ) := by
  set γstar : ℝ := gammaStar ξ X γ
  have hγstar_pos : 0 < γstar := div_pos hγ (by positivity)
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hgc : (γstar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγstar_pos.ne'
  have hsqrt_arg : Real.pi / (Real.pi * ξ * X / γstar) = γstar / (ξ * X) := by
    field_simp [Real.pi_ne_zero, hξ.ne', hX.ne', hγstar_pos.ne']
  have hsqrt_exp : ((Real.sqrt (γstar / (ξ * X)) : ℝ) : ℂ) =
      Complex.exp (((Real.log γstar - Real.log ξ - Real.log X) / 2 : ℝ) : ℂ) := by
    have hpos : 0 < γstar / (ξ * X) := by positivity
    have hlog : Real.log (γstar / (ξ * X)) = Real.log γstar - Real.log ξ - Real.log X := by
      rw [Real.log_div hγstar_pos.ne' (mul_pos hξ hX).ne', Real.log_mul hξ.ne' hX.ne']; ring
    have hr : Real.sqrt (γstar / (ξ * X)) =
        Real.exp ((Real.log γstar - Real.log ξ - Real.log X) / 2) := by
      rw [← hlog, Real.sqrt_eq_iff_mul_self_eq hpos.le (Real.exp_nonneg _), ← Real.exp_add,
        add_halves, Real.exp_log hpos]
    rw [hr, Complex.ofReal_exp]
  rw [testFunctionMulCpow_apply, hsqrt_arg, hsqrt_exp,
    Complex.cpow_def_of_ne_zero hXc, ← Complex.ofReal_log hX.le,
    Complex.cpow_def_of_ne_zero hgc, ← Complex.ofReal_log hγstar_pos.le,
    Complex.cpow_def_of_ne_zero hξc, ← Complex.ofReal_log hξ.le,
    Real.fourierChar_apply]
  have hLHS : Complex.exp ((Real.log X : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) *
      (Complex.exp (Complex.I * ((X * phaseF ξ X γ γstar : ℝ) : ℂ)) *
        (B γstar * Complex.exp ((Real.log γstar : ℂ) * (-1 / 2 : ℂ))) *
        (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
          Complex.exp (((Real.log γstar - Real.log ξ - Real.log X) / 2 : ℝ) : ℂ))) =
      Complex.exp ((Real.log X : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) +
        Complex.I * ((X * phaseF ξ X γ γstar : ℝ) : ℂ) +
        (Real.log γstar : ℂ) * (-1 / 2 : ℂ) + (-Complex.I * (Real.pi / 4 : ℂ)) +
        (((Real.log γstar - Real.log ξ - Real.log X) / 2 : ℝ) : ℂ)) * B γstar := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  rw [hLHS, ← Complex.exp_add]
  congr 1
  have hlog_rel : Real.log γstar + Real.log X =
      Real.log (γ / (2 * Real.pi * Real.exp 1)) + 1 - Real.log ξ := by
    have hprod : γstar * X = γ / (2 * Real.pi * ξ) := by
      dsimp only [γstar]; rw [gammaStar_def]; field_simp [hX.ne', hξ.ne', Real.pi_ne_zero]
    rw [← Real.log_mul hγstar_pos.ne' hX.ne', hprod, Real.log_div hγ.ne' (by positivity),
      Real.log_mul (by positivity) hξ.ne', Real.log_div hγ.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hXf : X * phaseF ξ X γ γstar = -γ + γ * Real.log γstar := by
    dsimp only [phaseF, γstar]; rw [gammaStar_def]
    field_simp [hX.ne', hξ.ne', Real.pi_ne_zero]
  have hfour : 2 * Real.pi *
      (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) + 7 / 8) =
      γ * Real.log (γ / (2 * Real.pi * Real.exp 1)) + 7 / 4 * Real.pi := by
    field_simp [Real.pi_ne_zero]; ring
  have hexp_diff :
      (Real.log ξ : ℂ) * ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) +
        (((2 * Real.pi *
          (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) + 7 / 8) : ℝ) : ℂ) *
          Complex.I) =
      ((Real.log X : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) +
        Complex.I * ((X * phaseF ξ X γ γstar : ℝ) : ℂ) +
        (Real.log γstar : ℂ) * (-1 / 2 : ℂ) + (-Complex.I * (Real.pi / 4 : ℂ)) +
        (((Real.log γstar - Real.log ξ - Real.log X) / 2 : ℝ) : ℂ)) +
      (2 * Real.pi * Complex.I) := by
    rw [hXf, hfour]
    have hlogC : (Real.log γstar : ℂ) + (Real.log X : ℂ) =
        (Real.log (γ / (2 * Real.pi * Real.exp 1)) : ℂ) + 1 - (Real.log ξ : ℂ) := by
      exact_mod_cast hlog_rel
    push_cast
    linear_combination -(γ : ℂ) * Complex.I * hlogC
  conv_rhs => rw [hexp_diff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### 5. Case 2 of Lemma 3.4: Stationary-Phase Asymptotic ($O(X^{-1/8})$ and $O(X^{-1/10})$) -/

private lemma exists_norm_J_inf_le
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hab : a < b)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b) :
    ∃ C_inf : ℝ, 0 < C_inf ∧ ∀ X : ℝ, 1 < X → ∀ γ : ℝ,
      gammaStar ξ X γ ∈ Set.Icc (aStar a) (bStar b) →
      X ^ (-3 / 8 : ℝ) < min (1 / 2) (aStar a / 4) →
      ‖(∫ t in (aStar a / 2)..(gammaStar ξ X γ - X ^ (-3 / 8 : ℝ)),
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
            testFunctionMulCpow B (-1 / 2 : ℂ) t) +
        (∫ t in (gammaStar ξ X γ + X ^ (-3 / 8 : ℝ))..(bStar b + 1),
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
            testFunctionMulCpow B (-1 / 2 : ℂ) t)‖ ≤
        C_inf * X ^ (-5 / 8 : ℝ) := by
  set A : ℝ := aStar a / 2
  set B' : ℝ := bStar b + 1
  let g := testFunctionMulCpow B (-1 / 2 : ℂ)
  have hb : 0 < b := ha.trans hab
  have hg_supp : tsupport (g : ℝ → ℂ) ⊆ Icc a b :=
    (tsupport_testFunctionMulCpow_subset B (-1 / 2 : ℂ)).trans hsupp
  obtain ⟨L₀, hL₀_pos, hL₀⟩ := exists_norm_opLDL_le g 0
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := exists_norm_opLDL_le g 1
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := exists_norm_opLDL_le g 2
  obtain ⟨D₃, hD₃_pos, hD₃⟩ := exists_norm_opDL_le g 3
  set cξ : ℝ := (2 * Real.pi * ξ)⁻¹
  have hBA_pos : 0 < B' - A := by dsimp only [A, B']; linarith [aStar_lt ha, lt_bStar hb]
  set C_inf : ℝ := cξ * (2 * L₀) + cξ ^ 2 * (2 * L₁) + cξ ^ 3 * (2 * L₂ + D₃ * (B' - A))
  refine ⟨C_inf, by positivity, fun X hX1 γ hγstar hΔ_lt ↦ ?_⟩
  set Δ : ℝ := X ^ (-3 / 8 : ℝ)
  set γstar : ℝ := gammaStar ξ X γ
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hX_pos _
  have hΔ_lt1 : Δ < 1 := by linarith [hΔ_lt.trans_le (min_le_left _ _)]
  have hΔ_lta : Δ < aStar a / 4 := hΔ_lt.trans_le (min_le_right _ _)
  have hA_lt : A < γstar - Δ := by dsimp only [A]; linarith [hγstar.1]
  have hB'_gt : γstar + Δ < B' := by dsimp only [B']; linarith [hγstar.2]
  have hdomL : ∀ u ∈ Icc A (γstar - Δ), 0 < u ∧ u ≠ γstar := fun u hu ↦
    ⟨by dsimp only [A] at hu; linarith [hu.1, aStar_pos ha], by linarith [hu.2]⟩
  have hdomR : ∀ u ∈ Icc (γstar + Δ) B', 0 < u ∧ u ≠ γstar := fun u hu ↦
    ⟨by linarith [hu.1, hγstar.1, aStar_pos ha], by linarith [hu.1]⟩
  let J : ℕ → ℂ := fun k ↦
    (∫ t in A..(γstar - Δ),
      Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * opDL γstar k (g : ℝ → ℂ) t) +
    (∫ t in (γstar + Δ)..B',
      Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * opDL γstar k (g : ℝ → ℂ) t)
  have hw_pos : 0 < 2 * Real.pi * ξ * X := by positivity
  have hrec : ∀ k : ℕ, ‖J k‖ ≤ cξ * X⁻¹ *
      (‖opLDL γstar k (g : ℝ → ℂ) (γstar - Δ)‖ +
        ‖opLDL γstar k (g : ℝ → ℂ) (γstar + Δ)‖ + ‖J (k + 1)‖) := fun k ↦ by
    have hibpL := ibp_step_intervalIntegral hξ hX_pos hA_lt.le hdomL g k
    have hibpR := ibp_step_intervalIntegral hξ hX_pos hB'_gt.le hdomR g k
    have hA_not : A ∉ tsupport (g : ℝ → ℂ) := fun hm ↦ by
      have hm' := hg_supp hm; dsimp only [A] at hm'; linarith [hm'.1, aStar_lt ha]
    have hB'_not : B' ∉ tsupport (g : ℝ → ℂ) := fun hm ↦ by
      have hm' := hg_supp hm; dsimp only [B'] at hm'; linarith [hm'.2, lt_bStar hb]
    rw [opLDL_eq_zero_of_notMem_tsupport g γstar k hA_not, mul_zero, sub_zero] at hibpL
    rw [opLDL_eq_zero_of_notMem_tsupport g γstar k hB'_not, mul_zero, zero_sub] at hibpR
    have hcomb : (2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)) * J k =
        Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar - Δ) : ℝ) : ℂ)) *
          opLDL γstar k (g : ℝ → ℂ) (γstar - Δ) -
        Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar + Δ) : ℝ) : ℂ)) *
          opLDL γstar k (g : ℝ → ℂ) (γstar + Δ) - J (k + 1) := by
      dsimp only [J]; linear_combination hibpL + hibpR
    have hnorm : (2 * Real.pi * ξ * X) * ‖J k‖ ≤
        ‖opLDL γstar k (g : ℝ → ℂ) (γstar - Δ)‖ +
          ‖opLDL γstar k (g : ℝ → ℂ) (γstar + Δ)‖ + ‖J (k + 1)‖ := by
      calc (2 * Real.pi * ξ * X) * ‖J k‖
          = ‖(2 * Real.pi * Complex.I * (ξ : ℂ) * (X : ℂ)) * J k‖ := by
            rw [norm_mul, norm_two_pi_I_mul hξ hX_pos]
        _ ≤ ‖Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar - Δ) : ℝ) : ℂ)) *
              opLDL γstar k (g : ℝ → ℂ) (γstar - Δ)‖ +
            ‖Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar + Δ) : ℝ) : ℂ)) *
              opLDL γstar k (g : ℝ → ℂ) (γstar + Δ)‖ + ‖J (k + 1)‖ := by
            rw [hcomb]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ = ‖opLDL γstar k (g : ℝ → ℂ) (γstar - Δ)‖ +
            ‖opLDL γstar k (g : ℝ → ℂ) (γstar + Δ)‖ + ‖J (k + 1)‖ := by
            simp only [norm_mul, norm_exp_I_ofReal, one_mul]
    calc ‖J k‖ = (2 * Real.pi * ξ * X)⁻¹ * ((2 * Real.pi * ξ * X) * ‖J k‖) := by
          field_simp [hw_pos.ne']
      _ ≤ cξ * X⁻¹ * _ := by
          rw [show (2 * Real.pi * ξ * X)⁻¹ = cξ * X⁻¹ from mul_inv (2 * Real.pi * ξ) X]; gcongr
  have hmax_Δ : ∀ k : ℕ, max (Δ ^ (-(k : ℝ))) (Δ ^ (-(2 * k + 1 : ℝ))) =
      Δ ^ (-(2 * k + 1 : ℝ)) := fun k ↦
    max_eq_right (Real.rpow_le_rpow_of_exponent_ge hΔ_pos hΔ_lt1.le (by linarith))
  have hbdy : ∀ (k : ℕ) (Lk : ℝ),
      (∀ u₀ u : ℝ, u ≠ u₀ → ‖opLDL u₀ k (g : ℝ → ℂ) u‖ ≤
        Lk * max (|u - u₀| ^ (-(k : ℝ))) (|u - u₀| ^ (-(2 * k + 1 : ℝ)))) →
      ‖opLDL γstar k (g : ℝ → ℂ) (γstar - Δ)‖ + ‖opLDL γstar k (g : ℝ → ℂ) (γstar + Δ)‖ ≤
        2 * Lk * Δ ^ (-(2 * k + 1 : ℝ)) := fun k Lk hLk ↦ by
    have hL := hLk γstar (γstar - Δ) (by linarith)
    have hR := hLk γstar (γstar + Δ) (by linarith)
    rw [show |(γstar - Δ) - γstar| = Δ by rw [show (γstar - Δ) - γstar = -Δ by ring,
      abs_neg, abs_of_pos hΔ_pos], hmax_Δ k] at hL
    rw [show |(γstar + Δ) - γstar| = Δ by rw [show (γstar + Δ) - γstar = Δ by ring,
      abs_of_pos hΔ_pos], hmax_Δ k] at hR
    linarith
  have hJ3_le : ‖J 3‖ ≤ D₃ * (B' - A) * Δ ^ (-6 : ℝ) := by
    have hpt : ∀ u : ℝ, Δ ≤ |u - γstar| →
        ‖Complex.exp (Complex.I * ((X * phaseF ξ X γ u : ℝ) : ℂ)) *
          opDL γstar 3 (g : ℝ → ℂ) u‖ ≤ D₃ * Δ ^ (-6 : ℝ) := fun u hu ↦ by
      rw [norm_mul, norm_exp_I_ofReal, one_mul]
      have hdl : ‖opDL γstar 3 (g : ℝ → ℂ) u‖ ≤
          D₃ * max (|u - γstar| ^ (-3 : ℝ)) (|u - γstar| ^ (-6 : ℝ)) := by
        simpa only [Nat.cast_ofNat, show -(2 * (3 : ℝ)) = (-6 : ℝ) by norm_num] using
          hD₃ γstar u (fun h ↦ by rw [h, sub_self, abs_zero] at hu; linarith)
      exact hdl.trans (mul_le_mul_of_nonneg_left (max_le
        ((Real.rpow_le_rpow_of_nonpos hΔ_pos hu (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_ge hΔ_pos hΔ_lt1.le (by norm_num)))
        (Real.rpow_le_rpow_of_nonpos hΔ_pos hu (by norm_num))) hD₃_pos.le)
    have hL : ‖∫ t in A..(γstar - Δ), Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
        opDL γstar 3 (g : ℝ → ℂ) t‖ ≤ D₃ * Δ ^ (-6 : ℝ) * (γstar - Δ - A) :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hA_lt.le] at ht
        exact hpt t (by rw [abs_sub_comm, abs_of_pos (by linarith [ht.2])]; linarith [ht.2])
      ).trans_eq (by rw [abs_of_pos (by linarith)])
    have hR : ‖∫ t in (γstar + Δ)..B', Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
        opDL γstar 3 (g : ℝ → ℂ) t‖ ≤ D₃ * Δ ^ (-6 : ℝ) * (B' - (γstar + Δ)) :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hB'_gt.le] at ht
        exact hpt t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      ).trans_eq (by rw [abs_of_pos (by linarith)])
    calc ‖J 3‖ ≤ D₃ * Δ ^ (-6 : ℝ) * ((B' - A) - 2 * Δ) := by
          linarith [(norm_add_le _ _).trans (add_le_add hL hR)]
      _ ≤ D₃ * (B' - A) * Δ ^ (-6 : ℝ) := by
          have : 0 ≤ D₃ * Δ ^ (-6 : ℝ) := by positivity
          nlinarith
  have hpow : ∀ (m : ℕ) (p : ℝ), -(m : ℝ) + (-3 / 8 : ℝ) * p ≤ -5 / 8 →
      (X⁻¹) ^ m * Δ ^ p ≤ X ^ (-5 / 8 : ℝ) := fun m p hp ↦ by
    dsimp only [Δ]
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
      ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  have hJ2 := (hrec 2).trans (mul_le_mul_of_nonneg_left (add_le_add (hbdy 2 L₂ hL₂) hJ3_le)
    (by positivity))
  have hJ1 := (hrec 1).trans (mul_le_mul_of_nonneg_left (add_le_add (hbdy 1 L₁ hL₁) hJ2)
    (by positivity))
  have hJ0 := (hrec 0).trans (mul_le_mul_of_nonneg_left (add_le_add (hbdy 0 L₀ hL₀) hJ1)
    (by positivity))
  have hp0 := hpow 1 (-(2 * (0 : ℕ) + 1 : ℝ)) (by norm_num)
  have hp1 := hpow 2 (-(2 * (1 : ℕ) + 1 : ℝ)) (by norm_num)
  have hp2 := hpow 3 (-(2 * (2 : ℕ) + 1 : ℝ)) (by norm_num)
  have hp3 := hpow 3 (-6 : ℝ) (by norm_num)
  rw [pow_one] at hp0
  have hJ0_bound : ‖J 0‖ ≤ C_inf * X ^ (-5 / 8 : ℝ) :=
    calc ‖J 0‖
        ≤ cξ * (2 * L₀) * (X⁻¹ * Δ ^ (-(2 * (0 : ℕ) + 1 : ℝ))) +
          cξ ^ 2 * (2 * L₁) * ((X⁻¹) ^ 2 * Δ ^ (-(2 * (1 : ℕ) + 1 : ℝ))) +
          cξ ^ 3 * (2 * L₂) * ((X⁻¹) ^ 3 * Δ ^ (-(2 * (2 : ℕ) + 1 : ℝ))) +
          cξ ^ 3 * (D₃ * (B' - A)) * ((X⁻¹) ^ 3 * Δ ^ (-6 : ℝ)) := by linarith
      _ ≤ cξ * (2 * L₀) * X ^ (-5 / 8 : ℝ) + cξ ^ 2 * (2 * L₁) * X ^ (-5 / 8 : ℝ) +
          cξ ^ 3 * (2 * L₂) * X ^ (-5 / 8 : ℝ) + cξ ^ 3 * (D₃ * (B' - A)) * X ^ (-5 / 8 : ℝ) := by
          gcongr
      _ = C_inf * X ^ (-5 / 8 : ℝ) := by dsimp only [C_inf]; ring
  simpa only [J, opDL_zero, g] using hJ0_bound

private lemma exists_norm_J_star_sub_main_le
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hab : a < b)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∀ X : ℝ, 1 < X → ∀ γ : ℝ,
      gammaStar ξ X γ ∈ Set.Icc (aStar a) (bStar b) →
      X ^ (-3 / 8 : ℝ) < min (1 / 2) (aStar a / 4) →
      ‖(∫ t in (gammaStar ξ X γ - X ^ (-3 / 8 : ℝ))..(gammaStar ξ X γ + X ^ (-3 / 8 : ℝ)),
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) *
            testFunctionMulCpow B (-1 / 2 : ℂ) t) -
        Complex.exp (Complex.I * ((X * phaseF ξ X γ (gammaStar ξ X γ) : ℝ) : ℂ)) *
          testFunctionMulCpow B (-1 / 2 : ℂ) (gammaStar ξ X γ) *
          (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
            ((Real.sqrt (Real.pi / (Real.pi * ξ * X / gammaStar ξ X γ)) : ℝ) : ℂ))‖ ≤
        C_star * X ^ (-5 / 8 : ℝ) := by
  let g := testFunctionMulCpow B (-1 / 2 : ℂ)
  have hb : 0 < b := ha.trans hab
  have haStar_pos : 0 < aStar a := aStar_pos ha
  have hbStar_pos : 0 < bStar b := hb.trans (lt_bStar hb)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_norm_iteratedDeriv_bound g 0
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_norm_iteratedDeriv_bound g 1
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_norm_iteratedDeriv_bound g 2
  set c₃max : ℝ := 2 * Real.pi * ξ / (3 * aStar a ^ 2)
  set K₁a : ℝ := 4 * Real.pi * ξ / aStar a ^ 3
  set K₁b : ℝ := (8 * Real.pi * ξ / (3 * aStar a ^ 2)) ^ 2
  set K_R : ℝ := M₂ + c₃max * (M₁ + M₂) + (K₁a + K₁b) * M₀
  set C_star : ℝ := 6 * K_R + M₀ * (2 * bStar b / (Real.pi * ξ))
  refine ⟨C_star, by positivity, fun X hX1 γ hγstar hΔ_lt ↦ ?_⟩
  set γstar : ℝ := gammaStar ξ X γ
  set Δ : ℝ := X ^ (-3 / 8 : ℝ)
  set α : ℝ := Real.pi * ξ * X / γstar
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hX_pos _
  have hΔ_lt1 : Δ < 1 := by linarith [hΔ_lt.trans_le (min_le_left _ _)]
  have hΔ_lta : Δ < aStar a / 4 := hΔ_lt.trans_le (min_le_right _ _)
  have hγstar_pos : 0 < γstar := haStar_pos.trans_le hγstar.1
  have hα_pos : 0 < α := by positivity
  let E₀ : ℂ := Complex.exp (Complex.I * ((X * phaseF ξ X γ γstar : ℝ) : ℂ))
  let E₂ : ℝ → ℂ := fun v ↦ Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ) ^ 2)
  have hE₂_norm : ∀ v : ℝ, ‖E₂ v‖ = 1 := fun v ↦ by
    dsimp only [E₂]
    rw [show -Complex.I * (α : ℂ) * (v : ℂ) ^ 2 = Complex.I * ((-(α * v ^ 2) : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_exp_I_ofReal _
  let c₃ : ℝ := 2 * Real.pi * ξ / (3 * γstar ^ 2)
  have hc₃_le : c₃ ≤ c₃max := by dsimp only [c₃, c₃max]; gcongr; exact hγstar.1
  let rLog : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  let ψ : ℝ → ℝ := fun v ↦ c₃ * X * v ^ 3 + (2 * Real.pi * ξ * X * γstar) * rLog (v / γstar)
  let r₁ : ℝ → ℂ := fun v ↦
    Complex.exp (Complex.I * (ψ v : ℂ)) - (1 + Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ))
  let r₂ : ℝ → ℂ := fun v ↦ g (γstar + v) - (g γstar + (v : ℂ) * deriv (g : ℝ → ℂ) γstar)
  let oddTerm : ℝ → ℂ := fun v ↦
    E₂ v * ((v : ℂ) * deriv (g : ℝ → ℂ) γstar +
      Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ) * g γstar)
  let R : ℝ → ℂ := fun v ↦
    r₂ v + Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ) *
        ((v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v) + r₁ v * g (γstar + v)
  have hphase_split : ∀ v ∈ Icc (-Δ) Δ,
      Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar + v) : ℝ) : ℂ)) =
        E₀ * E₂ v * Complex.exp (Complex.I * (ψ v : ℂ)) := fun v hv ↦ by
    have hgv_pos : 0 < γstar + v := by linarith [hv.1, hγstar.1]
    have hlog_add : Real.log (γstar + v) = Real.log γstar + Real.log (1 + v / γstar) := by
      have hpos1 : 0 < 1 + v / γstar := by
        have := div_pos hgv_pos hγstar_pos
        rwa [add_div, div_self hγstar_pos.ne'] at this
      rw [show γstar + v = γstar * (1 + v / γstar) by field_simp [hγstar_pos.ne']]
      exact Real.log_mul hγstar_pos.ne' hpos1.ne'
    have hγ_eq : γ = 2 * Real.pi * ξ * X * γstar := by
      dsimp only [γstar]; rw [gammaStar_def]; field_simp [hξ.ne', hX_pos.ne', Real.pi_ne_zero]
    have harg : X * phaseF ξ X γ (γstar + v) = X * phaseF ξ X γ γstar - α * v ^ 2 + ψ v := by
      dsimp only [phaseF, α, ψ, c₃, rLog]; rw [hlog_add, hγ_eq]
      field_simp [hX_pos.ne', hγstar_pos.ne']; ring
    dsimp only [E₀, E₂]
    rw [harg, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hR_bound : ∀ v ∈ Icc (-Δ) Δ,
      ‖R v‖ ≤ K_R * (v ^ 2 + X * v ^ 4 + X ^ 2 * v ^ 6) := fun v hv ↦ by
    have hv_abs : |v| ≤ Δ := abs_le.mpr hv
    have hv_le1 : |v| ≤ 1 := hv_abs.trans hΔ_lt1.le
    have ht_le : |v / γstar| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hγstar_pos]
      calc |v| / γstar ≤ (aStar a / 4) / aStar a :=
            div_le_div₀ (by positivity) (hv_abs.trans hΔ_lta.le) haStar_pos hγstar.1
        _ ≤ 1 / 2 := by field_simp [haStar_pos.ne']; norm_num
    have hrLog_le : |rLog (v / γstar)| ≤ 2 * (v / γstar) ^ 4 :=
      abs_log_one_add_sub_cubic_le ht_le
    have hψ_diff : |ψ v - c₃ * X * v ^ 3| ≤ K₁a * (X * v ^ 4) := by
      rw [show ψ v - c₃ * X * v ^ 3 = (2 * Real.pi * ξ * X * γstar) * rLog (v / γstar) by
        dsimp only [ψ]; ring, abs_mul, abs_of_pos (by positivity)]
      calc 2 * Real.pi * ξ * X * γstar * |rLog (v / γstar)|
          ≤ 2 * Real.pi * ξ * X * γstar * (2 * (v / γstar) ^ 4) := by gcongr
        _ = (4 * Real.pi * ξ / γstar ^ 3) * (X * v ^ 4) := by field_simp [hγstar_pos.ne']; ring
        _ ≤ K₁a * (X * v ^ 4) := by dsimp only [K₁a]; gcongr; exact hγstar.1
    have hψ_abs : |ψ v| ≤ (8 * Real.pi * ξ / (3 * aStar a ^ 2)) * (X * |v| ^ 3) := by
      have h2 : |rLog (v / γstar)| ≤ |v / γstar| ^ 3 :=
        calc |rLog (v / γstar)| ≤ 2 * (v / γstar) ^ 4 := hrLog_le
          _ = 2 * |v / γstar| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
          _ = (2 * |v / γstar|) * |v / γstar| ^ 3 := by ring
          _ ≤ 1 * |v / γstar| ^ 3 := by gcongr; linarith
          _ = |v / γstar| ^ 3 := one_mul _
      calc |ψ v| ≤ |c₃ * X * v ^ 3| + |(2 * Real.pi * ξ * X * γstar) * rLog (v / γstar)| :=
            abs_add_le _ _
        _ ≤ c₃ * (X * |v| ^ 3) + (2 * Real.pi * ξ / γstar ^ 2) * (X * |v| ^ 3) := by
            have hc₃_pos : 0 < c₃ := by positivity
            have h3 : 2 * Real.pi * ξ * X * γstar * |rLog (v / γstar)| ≤
                (2 * Real.pi * ξ / γstar ^ 2) * (X * |v| ^ 3) := by
              calc 2 * Real.pi * ξ * X * γstar * |rLog (v / γstar)|
                  ≤ 2 * Real.pi * ξ * X * γstar * |v / γstar| ^ 3 := by gcongr
                _ = (2 * Real.pi * ξ / γstar ^ 2) * (X * |v| ^ 3) := by
                    rw [abs_div, abs_of_pos hγstar_pos, div_pow]; field_simp [hγstar_pos.ne']
            rw [abs_mul, abs_mul, abs_of_pos hc₃_pos, abs_of_pos hX_pos, abs_pow,
              abs_mul, abs_of_pos (show 0 < 2 * Real.pi * ξ * X * γstar by positivity)]
            linarith
        _ ≤ (8 * Real.pi * ξ / (3 * aStar a ^ 2)) * (X * |v| ^ 3) := by
            rw [show c₃ * (X * |v| ^ 3) + (2 * Real.pi * ξ / γstar ^ 2) * (X * |v| ^ 3) =
              (8 * Real.pi * ξ / (3 * γstar ^ 2)) * (X * |v| ^ 3) by dsimp only [c₃]; ring]
            gcongr; exact hγstar.1
    have hr₁_le : ‖r₁ v‖ ≤ K₁a * (X * v ^ 4) + K₁b * (X ^ 2 * v ^ 6) := by
      have hsq_ψ : (ψ v) ^ 2 ≤ K₁b * (X ^ 2 * v ^ 6) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hψ_abs 2
        rw [sq_abs, mul_pow, mul_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul,
          sq_abs, ← pow_mul] at hsq
        exact hsq
      have hsplit : r₁ v = (Complex.exp (Complex.I * (ψ v : ℂ)) - (1 + Complex.I * (ψ v : ℂ))) +
          Complex.I * ((ψ v - c₃ * X * v ^ 3 : ℝ) : ℂ) := by dsimp only [r₁]; push_cast; ring
      rw [hsplit]
      calc ‖(Complex.exp (Complex.I * (ψ v : ℂ)) - (1 + Complex.I * (ψ v : ℂ))) +
              Complex.I * ((ψ v - c₃ * X * v ^ 3 : ℝ) : ℂ)‖
          ≤ (ψ v) ^ 2 + |ψ v - c₃ * X * v ^ 3| := by
            refine (norm_add_le _ _).trans (add_le_add (norm_exp_I_mul_sub_one_add_le _) ?_)
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ K₁a * (X * v ^ 4) + K₁b * (X ^ 2 * v ^ 6) := by linarith
    have hr₂_le : ‖r₂ v‖ ≤ M₂ * v ^ 2 := norm_testFunction_taylor_rem_le g hM₂_pos hM₂ γstar v
    have hg0_le : ‖g (γstar + v)‖ ≤ M₀ := by simpa [iteratedDeriv_zero] using hM₀ (γstar + v)
    have hg1_le : ‖deriv (g : ℝ → ℂ) γstar‖ ≤ M₁ := by simpa [iteratedDeriv_one] using hM₁ γstar
    have ht_mid : ‖Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ) *
        ((v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v)‖ ≤ c₃max * (M₁ + M₂) * (X * v ^ 4) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c₃), abs_of_pos hX_pos, abs_pow]
      have hbr : ‖(v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v‖ ≤ (M₁ + M₂) * |v| :=
        calc ‖(v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v‖
            ≤ |v| * M₁ + M₂ * (|v| * |v|) := by
              refine (norm_add_le _ _).trans
                (add_le_add ?_ (hr₂_le.trans_eq (by rw [← sq_abs, sq])))
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
          _ ≤ |v| * M₁ + M₂ * (1 * |v|) := by gcongr
          _ = (M₁ + M₂) * |v| := by ring
      have hv4 : |v| ^ 3 * |v| = v ^ 4 := by
        rw [← pow_succ, show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      calc c₃ * X * |v| ^ 3 * ‖(v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v‖
          ≤ c₃ * X * |v| ^ 3 * ((M₁ + M₂) * |v|) := by gcongr
        _ = c₃ * (M₁ + M₂) * (X * v ^ 4) := by rw [← hv4]; ring
        _ ≤ c₃max * (M₁ + M₂) * (X * v ^ 4) := by gcongr
    have ht_last : ‖r₁ v * g (γstar + v)‖ ≤
        (K₁a + K₁b) * M₀ * (X * v ^ 4 + X ^ 2 * v ^ 6) := by
      rw [norm_mul]
      have := mul_le_mul hr₁_le hg0_le (norm_nonneg _) (by positivity)
      have h1 : 0 ≤ K₁b * M₀ * (X * v ^ 4) := by positivity
      have h2 : 0 ≤ K₁a * M₀ * (X ^ 2 * v ^ 6) := by positivity
      linarith
    dsimp only [R]
    calc ‖r₂ v + Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ) *
            ((v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v) + r₁ v * g (γstar + v)‖
        ≤ M₂ * v ^ 2 + c₃max * (M₁ + M₂) * (X * v ^ 4) +
            (K₁a + K₁b) * M₀ * (X * v ^ 4 + X ^ 2 * v ^ 6) :=
          norm_add₃_le.trans (add_le_add (add_le_add hr₂_le ht_mid) ht_last)
      _ ≤ K_R * (v ^ 2 + X * v ^ 4 + X ^ 2 * v ^ 6) := by
          have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
          have hv4 : 0 ≤ X * v ^ 4 := by positivity
          have hv6 : 0 ≤ X ^ 2 * v ^ 6 := by positivity
          dsimp only [K_R]
          nlinarith [show 0 ≤ c₃max * (M₁ + M₂) by positivity,
            show 0 ≤ (K₁a + K₁b) * M₀ by positivity]
  have hshift :
      (∫ t in (γstar - Δ)..(γstar + Δ),
        Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) =
      E₀ * (g γstar * (∫ v in (-Δ)..Δ, E₂ v) + ∫ v in (-Δ)..Δ, E₂ v * R v) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t)
      γstar (a := -Δ) (b := Δ)
    rw [show γstar + -Δ = γstar - Δ by ring] at hcomp
    rw [← hcomp]
    have hcongr :
        (∫ v in (-Δ)..Δ,
          Complex.exp (Complex.I * ((X * phaseF ξ X γ (γstar + v) : ℝ) : ℂ)) * g (γstar + v)) =
        ∫ v in (-Δ)..Δ, E₀ * (g γstar * E₂ v + oddTerm v + E₂ v * R v) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by linarith)] at hv
      have hg_eq : g (γstar + v) = g γstar + (v : ℂ) * deriv (g : ℝ → ℂ) γstar + r₂ v := by
        dsimp only [r₂]; ring
      rw [hphase_split v hv, show Complex.exp (Complex.I * (ψ v : ℂ)) =
        1 + Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ) + r₁ v by dsimp only [r₁]; ring, hg_eq]
      dsimp only [oddTerm, R]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hc1 : IntervalIntegrable (fun v : ℝ ↦ g γstar * E₂ v) volume (-Δ) Δ :=
      (by fun_prop : Continuous fun v : ℝ ↦ g γstar * E₂ v).intervalIntegrable _ _
    have hc2 : IntervalIntegrable oddTerm volume (-Δ) Δ :=
      (by fun_prop : Continuous oddTerm).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun v : ℝ ↦ E₂ v * R v) volume (-Δ) Δ := by
      have hlog : ContinuousOn (fun v : ℝ ↦ Real.log (1 + v / γstar)) (Icc (-Δ) Δ) :=
        Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_id.div_const γstar))
          fun v hv ↦ by
            have := div_pos (show 0 < γstar + v by linarith [hv.1, hγstar.1]) hγstar_pos
            rw [add_div, div_self hγstar_pos.ne'] at this
            exact this.ne'
      have hcont_ψ : ContinuousOn ψ (Icc (-Δ) Δ) :=
        (continuousOn_const.mul (continuousOn_id.pow 3)).add
          (continuousOn_const.mul (hlog.sub (by fun_prop)))
      have hcont_r₁ : ContinuousOn r₁ (Icc (-Δ) Δ) :=
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_ψ))).sub
          (by fun_prop)
      have hcont_r₂ : Continuous r₂ :=
        (g.continuous.comp (continuous_const.add continuous_id)).sub (by fun_prop)
      have hcont_R : ContinuousOn R (Icc (-Δ) Δ) :=
        (hcont_r₂.continuousOn.add ((by fun_prop : Continuous fun v : ℝ ↦
          Complex.I * ((c₃ * X * v ^ 3 : ℝ) : ℂ)).continuousOn.mul ((by fun_prop :
          Continuous fun v : ℝ ↦ (v : ℂ) * deriv (g : ℝ → ℂ) γstar).continuousOn.add
          hcont_r₂.continuousOn))).add
          (hcont_r₁.mul (g.continuous.comp (continuous_const.add continuous_id)).continuousOn)
      exact ((by fun_prop : Continuous E₂).continuousOn.mul hcont_R).intervalIntegrable_of_Icc
        (by linarith)
    have hodd_zero : ∫ v in (-Δ)..Δ, oddTerm v = 0 :=
      intervalIntegral_odd_eq_zero (fun v ↦ by dsimp only [oddTerm, E₂]; push_cast; ring_nf) Δ
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
      hodd_zero, add_zero, intervalIntegral.integral_const_mul]
  have hrem_int : ‖∫ v in (-Δ)..Δ, E₂ v * R v‖ ≤ 6 * K_R * X ^ (-5 / 8 : ℝ) := by
    have hpt : ∀ v ∈ uIoc (-Δ) Δ,
        ‖E₂ v * R v‖ ≤ K_R * (Δ ^ 2 + X * Δ ^ 4 + X ^ 2 * Δ ^ 6) := fun v hv ↦ by
      rw [uIoc_of_le (by linarith)] at hv
      have hv_abs : |v| ≤ Δ := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [norm_mul, hE₂_norm, one_mul]
      refine (hR_bound v ⟨hv.1.le, hv.2⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hev : ∀ k : ℕ, v ^ (2 * k) ≤ Δ ^ (2 * k) := fun k ↦ by
        rw [pow_mul, ← sq_abs, ← pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hv_abs _
      have h2 := hev 1; have h4 := hev 2; have h6 := hev 3
      gcongr
    have hpow : ∀ (m k : ℕ), (m : ℝ) + (-3 / 8 : ℝ) * (k : ℝ) ≤ -5 / 8 →
        X ^ m * Δ ^ k ≤ X ^ (-5 / 8 : ℝ) := fun m k hmk ↦ by
      dsimp only [Δ]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
        ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
    have h1 := hpow 0 3 (by norm_num); simp only [pow_zero, one_mul] at h1
    have h2 := hpow 1 5 (by norm_num); simp only [pow_one] at h2
    have h3 := hpow 2 7 (by norm_num)
    calc ‖∫ v in (-Δ)..Δ, E₂ v * R v‖
        ≤ 2 * K_R * (Δ ^ 3 + X * Δ ^ 5 + X ^ 2 * Δ ^ 7) :=
          (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by
            rw [show Δ - -Δ = 2 * Δ by ring, abs_of_pos (by positivity)]; ring)
      _ ≤ 2 * K_R * (X ^ (-5 / 8 : ℝ) + X ^ (-5 / 8 : ℝ) + X ^ (-5 / 8 : ℝ)) := by gcongr
      _ = 6 * K_R * X ^ (-5 / 8 : ℝ) := by ring
  have htail : ‖(∫ v in (-Δ)..Δ, E₂ v) -
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)‖ ≤
      (2 * bStar b / (Real.pi * ξ)) * X ^ (-5 / 8 : ℝ) := by
    have hshift_fres := intervalIntegral.integral_comp_add_left
      (f := fun u : ℝ ↦ Complex.exp (-Complex.I * (α : ℂ) * ((u - γstar : ℝ) : ℂ) ^ 2))
      γstar (a := -Δ) (b := Δ)
    simp only [add_sub_cancel_left] at hshift_fres
    rw [show γstar + -Δ = γstar - Δ by ring] at hshift_fres
    have hfres := norm_integral_exp_neg_I_mul_sq_Icc_sub_full_le hα_pos hΔ_pos γstar
    rw [← hshift_fres] at hfres
    have hXΔ : (X * Δ)⁻¹ = X ^ (-5 / 8 : ℝ) := by
      dsimp only [Δ]
      rw [mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
      norm_num
    calc ‖(∫ v in (-Δ)..Δ, E₂ v) -
            Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)‖
        ≤ 2 / (α * Δ) := hfres
      _ = (2 * γstar / (Real.pi * ξ)) * (X * Δ)⁻¹ := by
          dsimp only [α]
          field_simp [Real.pi_ne_zero, hξ.ne', hX_pos.ne', hΔ_pos.ne', hγstar_pos.ne']
      _ ≤ (2 * bStar b / (Real.pi * ξ)) * X ^ (-5 / 8 : ℝ) := by rw [hXΔ]; gcongr; exact hγstar.2
  rw [hshift]
  have hfactor : E₀ * (g γstar * (∫ v in (-Δ)..Δ, E₂ v) + ∫ v in (-Δ)..Δ, E₂ v * R v) -
      E₀ * g γstar * (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
        ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) =
      E₀ * (g γstar * ((∫ v in (-Δ)..Δ, E₂ v) -
        Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) +
        ∫ v in (-Δ)..Δ, E₂ v * R v) := by ring
  rw [hfactor, norm_mul, norm_exp_I_ofReal, one_mul]
  have hg_le : ‖g γstar‖ ≤ M₀ := by simpa [iteratedDeriv_zero] using hM₀ γstar
  calc ‖g γstar * ((∫ v in (-Δ)..Δ, E₂ v) -
          Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) +
          ∫ v in (-Δ)..Δ, E₂ v * R v‖
      ≤ ‖g γstar‖ * ‖(∫ v in (-Δ)..Δ, E₂ v) -
          Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)‖ +
          ‖∫ v in (-Δ)..Δ, E₂ v * R v‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ M₀ * ((2 * bStar b / (Real.pi * ξ)) * X ^ (-5 / 8 : ℝ)) +
          6 * K_R * X ^ (-5 / 8 : ℝ) := by gcongr
    _ = C_star * X ^ (-5 / 8 : ℝ) := by dsimp only [C_star]; ring

/-- **Stationary-phase asymptotic with $O_{\xi, B}(X^{-1/8})$ error**: for $\xi > 0$,
$B \in C_c^\infty(\mathbb{R}^+)$ supported in $[a, b]$ ($0 < a < b$), $X > X_B$, and $\gamma \ne 0$
with $\gamma_\star \in [a_\star, b_\star]$,
$$\left\|\mathcal{I}(\gamma) - \xi^{-1/2 - i \gamma}
\mathbf{e}\!\left(\frac{\gamma}{2\pi}\log\frac{\gamma}{2\pi e} + \frac{7}{8}\right)
B(\gamma_\star)\right\| \le C X^{-1/8}.$$ -/
theorem exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hab : a < b)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X → ∀ γ : ℝ, γ ≠ 0 →
      gammaStar ξ X γ ∈ Set.Icc (aStar a) (bStar b) →
        ‖oscIntegral ξ B X γ -
            (ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) *
              (Real.fourierChar (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) +
                7 / 8) : ℂ) * B (gammaStar ξ X γ)‖ ≤
          C * X ^ (-1 / 8 : ℝ) := by
  have hb : 0 < b := ha.trans hab
  have haStar_pos : 0 < aStar a := aStar_pos ha
  set A : ℝ := aStar a / 2
  set B' : ℝ := bStar b + 1
  let g := testFunctionMulCpow B (-1 / 2 : ℂ)
  obtain ⟨C_inf, hC_inf_pos, hC_inf⟩ := exists_norm_J_inf_le hξ ha hab B hsupp
  obtain ⟨C_star, hC_star_pos, hC_star⟩ := exists_norm_J_star_sub_main_le hξ ha hab B
  obtain ⟨M_g, hM_g_pos, hM_g⟩ := exists_norm_iteratedDeriv_bound g 0
  obtain ⟨M_B, hM_B_pos, hM_B⟩ := exists_norm_iteratedDeriv_bound B 0
  set m₀ : ℝ := min (1 / 2) (aStar a / 4)
  have hm₀_pos : 0 < m₀ := lt_min (by norm_num) (by positivity)
  set X₀ : ℝ := max (cutoffX B) (max 2 ((2 / m₀) ^ (8 / 3 : ℝ)))
  have hX₀_pos : 0 < X₀ := (cutoffX_pos B).trans_le (le_max_left _ _)
  have hBA_pos : 0 < B' - A := by dsimp only [A, B']; linarith [aStar_lt ha, lt_bStar hb]
  set C_low : ℝ :=
    (X₀ ^ (1 / 2 : ℝ) * ((B' - A) * M_g) + ξ ^ (-1 / 2 : ℝ) * M_B) * X₀ ^ (1 / 8 : ℝ)
  set C : ℝ := max C_low (C_inf + C_star)
  refine ⟨C, lt_max_of_lt_right (add_pos hC_inf_pos hC_star_pos), fun X hX γ _ hγstar ↦ ?_⟩
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hAa : A < a := by dsimp only [A]; linarith [aStar_lt ha]
  have hbB' : b < B' := by dsimp only [B']; linarith [lt_bStar hb]
  have hosc := oscIntegral_eq_cpow_mul_intervalIntegral ξ hA_pos hAa hab hbB' hX_pos B hsupp γ
  set γstar : ℝ := gammaStar ξ X γ
  have hγ_pos : 0 < γ := by
    have h := mul_pos (haStar_pos.trans_le hγstar.1) (show 0 < 2 * Real.pi * ξ * X by positivity)
    rwa [show γstar = γ / (2 * Real.pi * ξ * X) from rfl, div_mul_cancel₀ _ (by positivity)] at h
  by_cases hX_le : X ≤ X₀
  · have hJ_le : ‖∫ t in A..B',
        Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t‖ ≤ (B' - A) * M_g :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
        rw [norm_mul, norm_exp_I_ofReal, one_mul]; simpa [iteratedDeriv_zero] using hM_g t
      ).trans_eq (by rw [abs_of_pos hBA_pos]; ring)
    have hosc_le : ‖oscIntegral ξ B X γ‖ ≤ X₀ ^ (1 / 2 : ℝ) * ((B' - A) * M_g) := by
      rw [hosc, norm_mul, norm_cpow_half_add_I_mul hX_pos]
      exact mul_le_mul (Real.rpow_le_rpow hX_pos.le hX_le (by norm_num)) hJ_le (norm_nonneg _)
        (by positivity)
    have hmain_le : ‖(ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) *
        (Real.fourierChar (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) +
          7 / 8) : ℂ) * B γstar‖ ≤ ξ ^ (-1 / 2 : ℝ) * M_B := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ, Circle.norm_coe, mul_one,
        show ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I).re = (-1 / 2 : ℝ) by simp]
      exact mul_le_mul_of_nonneg_left (by simpa [iteratedDeriv_zero] using hM_B γstar)
        (by positivity)
    calc ‖oscIntegral ξ B X γ -
            (ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) *
              (Real.fourierChar (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) +
                7 / 8) : ℂ) * B γstar‖
        ≤ X₀ ^ (1 / 2 : ℝ) * ((B' - A) * M_g) + ξ ^ (-1 / 2 : ℝ) * M_B :=
          (norm_sub_le _ _).trans (add_le_add hosc_le hmain_le)
      _ = C_low * X₀ ^ (-1 / 8 : ℝ) := by
          dsimp only [C_low]; rw [mul_assoc, ← Real.rpow_add hX₀_pos]; norm_num
      _ ≤ C * X ^ (-1 / 8 : ℝ) :=
          mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hX_pos hX_le (by norm_num))
            (by positivity) (le_trans (by positivity) (le_max_left _ _))
  · have hX_gt : X₀ < X := not_le.mp hX_le
    have hX1 : 1 < X := lt_of_lt_of_le (by norm_num)
      ((le_max_left 2 _).trans ((le_max_right _ _).trans hX_gt.le))
    set Δ : ℝ := X ^ (-3 / 8 : ℝ)
    have hΔ_lt : Δ < m₀ := by
      have hgt : (2 / m₀) ^ (8 / 3 : ℝ) < X :=
        lt_of_le_of_lt ((le_max_right 2 _).trans (le_max_right _ _)) hX_gt
      have hpow := Real.rpow_lt_rpow (by positivity) hgt (show (0 : ℝ) < 3 / 8 by norm_num)
      rw [← Real.rpow_mul (by positivity), show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num,
        Real.rpow_one] at hpow
      dsimp only [Δ]
      rw [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by norm_num, Real.rpow_neg hX_pos.le]
      calc (X ^ (3 / 8 : ℝ))⁻¹ < (2 / m₀)⁻¹ :=
            (inv_lt_inv₀ (Real.rpow_pos_of_pos hX_pos _) (by positivity)).mpr hpow
        _ = m₀ / 2 := inv_div _ _
        _ < m₀ := by linarith
    have hA_lt : A < γstar - Δ := by
      dsimp only [A]; linarith [hγstar.1, hΔ_lt.trans_le (min_le_right _ _)]
    have hB'_gt : γstar + Δ < B' := by
      dsimp only [B']; linarith [hγstar.2, hΔ_lt.trans_le (min_le_left _ _)]
    have hcont : ContinuousOn
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t)
        (Icc A B') := by
      have hlog : ContinuousOn Real.log (Icc A B') :=
        Real.continuousOn_log.mono fun u hu ↦ (lt_of_lt_of_le hA_pos hu.1).ne'
      have hph : ContinuousOn (fun t : ℝ ↦ X * phaseF ξ X γ t) (Icc A B') :=
        continuousOn_const.mul
          ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hlog))
      exact (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hph))).mul
        g.continuous.continuousOn
    have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hX_pos _
    have hsplit :
        (∫ t in A..B', Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) =
        ((∫ t in A..(γstar - Δ), Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) +
          (∫ t in (γstar + Δ)..B',
            Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t)) +
        (∫ t in (γstar - Δ)..(γstar + Δ),
          Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          (μ := volume) hA_lt.le)
        ((hcont.mono (Icc_subset_Icc hA_lt.le hB'_gt.le)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc le_rfl hB'_gt.le)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hB'_gt.le)
      linear_combination -h1 - h2
    let mainJ : ℂ := Complex.exp (Complex.I * ((X * phaseF ξ X γ γstar : ℝ) : ℂ)) * g γstar *
      (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
        ((Real.sqrt (Real.pi / (Real.pi * ξ * X / γstar)) : ℝ) : ℂ))
    have hJ_diff :
        ‖(∫ t in A..B', Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) - mainJ‖ ≤
        (C_inf + C_star) * X ^ (-5 / 8 : ℝ) := by
      rw [hsplit, add_sub_assoc]
      calc _ ≤ C_inf * X ^ (-5 / 8 : ℝ) + C_star * X ^ (-5 / 8 : ℝ) :=
            (norm_add_le _ _).trans (add_le_add (hC_inf X hX1 γ hγstar hΔ_lt)
              (hC_star X hX1 γ hγstar hΔ_lt))
        _ = (C_inf + C_star) * X ^ (-5 / 8 : ℝ) := by ring
    rw [hosc, ← main_term_algebra hξ hX_pos hγ_pos B, ← mul_sub, norm_mul,
      norm_cpow_half_add_I_mul hX_pos]
    calc X ^ (1 / 2 : ℝ) *
            ‖(∫ t in A..B', Complex.exp (Complex.I * ((X * phaseF ξ X γ t : ℝ) : ℂ)) * g t) -
              mainJ‖
        ≤ X ^ (1 / 2 : ℝ) * ((C_inf + C_star) * X ^ (-5 / 8 : ℝ)) := by gcongr
      _ = (C_inf + C_star) * X ^ (-1 / 8 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hX_pos]; norm_num
      _ ≤ C * X ^ (-1 / 8 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Stationary-phase asymptotic with $O_{\xi, B}(X^{-1/10})$ error**: for $\xi > 0$,
$B \in C_c^\infty(\mathbb{R}^+)$ supported in $[a, b]$ ($0 < a < b$), $X > X_B$, and $\gamma \ne 0$
with $\gamma_\star \in [a_\star, b_\star]$,
$$\left\|\mathcal{I}(\gamma) - \xi^{-1/2 - i \gamma}
\mathbf{e}\!\left(\frac{\gamma}{2\pi}\log\frac{\gamma}{2\pi e} + \frac{7}{8}\right)
B(\gamma_\star)\right\| \le C X^{-1/10}.$$ -/
theorem exists_norm_oscIntegral_sub_main_le
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hab : a < b)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X → ∀ γ : ℝ, γ ≠ 0 →
      gammaStar ξ X γ ∈ Set.Icc (aStar a) (bStar b) →
        ‖oscIntegral ξ B X γ -
            (ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I) *
              (Real.fourierChar (γ / (2 * Real.pi) * Real.log (γ / (2 * Real.pi * Real.exp 1)) +
                7 / 8) : ℂ) * B (gammaStar ξ X γ)‖ ≤
          C * X ^ (-1 / 10 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth hξ ha hab B hsupp
  refine ⟨C, hC_pos, fun X hX γ hγ hγstar ↦ (hC X hX γ hγ hγstar).trans ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by linarith [ten_le_cutoffX B]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hC_pos.le

end Papers.arxiv_2205_04576
