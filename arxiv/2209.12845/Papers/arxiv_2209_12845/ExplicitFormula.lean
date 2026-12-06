module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs
public import Papers.arxiv_2209_12845.PerronFormula
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Explicit Formula for $\int_2^x \psi_k(t)\,dt$ (`arXiv:2209.12845`)

This module formalizes Lemma 3 of Lawrence C. Washington, *"Sums of Powers of Primes II"*
(`arXiv:2209.12845`), giving the explicit formula over nontrivial zeros of $\zeta(s)$ for
$\int_2^x \psi_k(t)\,dt$ under the Riemann Hypothesis.

## Main declarations

- `Papers.arxiv_2209_12845.residueTerm`: combined residue contribution at $s = 0$ and $s = -1$.
- `Papers.arxiv_2209_12845.lemma3_explicit_formula_integral_psiPow`: explicit formula for
  $\int_2^x \psi_k(t)\,dt$ under the Riemann Hypothesis (`Lemma \ref{Lemma3}`).

## Source correspondence

- `main.tex` (lines 186–198, `Lemma \ref{Lemma3}`):
  `residueTerm`, `lemma3_explicit_formula_integral_psiPow`.
-/

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction ENNReal

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### Explicit Formula and Asymptotic for $\int_2^x \psi_k(t)\,dt$ (`Lemmas 3 & 4`) -/

/-- Combined residue contribution at $s = 0$ and $s = -1$ of
$-(\zeta'/\zeta)(s - k)\, x^{s + 1} / (s(s + 1))$ in `Lemma \ref{Lemma3}` (`main.tex:188, 192`).
For non-integer $k > -1$, both poles are simple and this equals $-Ax - B$. -/
noncomputable def residueTerm (k x : ℝ) : ℝ :=
  (TauCeti.Contour.residue
      (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ)) * (x : ℂ) ^ (s + 1) / (s * (s + 1))) 0 +
    TauCeti.Contour.residue
      (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ)) * (x : ℂ) ^ (s + 1) / (s * (s + 1)))
      (-1)).re

private noncomputable def psiPowIntegrand (k x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta (s - (k : ℂ)) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

private lemma meromorphicAt_riemannZeta_any (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_psiPowIntegrand {k x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (psiPowIntegrand k x) s :=
  (((meromorphicAt_riemannZeta_any (s - (k : ℂ))).logDeriv.comp_analyticAt
    (g := fun z : ℂ ↦ z - (k : ℂ))
    ((differentiable_id.sub_const (k : ℂ)).analyticAt s)).neg.mul
    (((differentiable_id.add_const (1 : ℂ)).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s).meromorphicAt).div
    ((differentiable_id.mul (differentiable_id.add_const (1 : ℂ))).analyticAt s).meromorphicAt

private lemma riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul {w : ℂ}
    (hre : w.re ≤ 0) (hne : ∀ n : ℕ, w ≠ -2 * (n + 1)) : riemannZeta w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [riemannZeta_zero]; norm_num
  have hfe := riemannZeta_one_sub (s := 1 - w)
    (fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun h ↦ hw0 (sub_eq_self.mp h))
  rw [sub_sub_cancel] at hfe; rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_)
    (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  · rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  · rw [show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub, ne_eq, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hpiw : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ)) := by linear_combination 2 * hk
    have hwk : w = 2 * (k : ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hpiw
    have hk_le : k ≤ 0 := by
      have := congrArg Complex.re hwk; simp at this
      exact Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    rcases eq_or_lt_of_le hk_le with rfl | hk_neg
    · exact hw0 (by simpa using hwk)
    · refine hne ((-k - 1).toNat) ?_
      have hcast : (((-k - 1).toNat : ℕ) : ℂ) = -(k : ℂ) - 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hwk, hcast]; ring

private lemma meromorphicOrderAt_riemannZeta_neg_two_mul_succ (m : ℕ) :
    meromorphicOrderAt riemannZeta (-((2 * (m + 1) : ℕ) : ℂ)) = 1 := by
  let w₀ : ℂ := -((2 * (m + 1) : ℕ) : ℂ)
  have hw₀1 : w₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [w₀] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ_an : AnalyticAt ℂ riemannZeta w₀ := analyticOn_riemannZeta w₀ hw₀1
  rw [hζ_an.meromorphicOrderAt_eq]
  have hfe_eq : riemannZeta =ᶠ[𝓝 w₀] fun w : ℂ ↦
      2 * (2 * (Real.pi : ℂ)) ^ (w - 1) * Complex.sin ((Real.pi : ℂ) * w / 2) *
        Complex.Gamma (1 - w) * riemannZeta (1 - w) := by
    filter_upwards [((isOpen_lt Complex.continuous_re
      (continuous_const (y := (0 : ℝ)))).inter isOpen_ne).mem_nhds
      ⟨by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m], hw₀1⟩] with w hw
    have hwre : w.re < 0 := hw.1
    have h1 := riemannZeta_one_sub (s := 1 - w)
      (fun n h ↦ by
        have := congrArg Complex.re h; simp at this
        linarith [hwre, Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have : w = 0 := sub_eq_self.mp h; rw [this, zero_re] at hwre; linarith)
    rw [sub_sub_cancel, show -(1 - w) = w - 1 by ring,
      show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub] at h1; rw [h1]; ring
  have hsin0 : Complex.sin ((Real.pi : ℂ) * w₀ / 2) = 0 := by
    rw [show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
      dsimp [w₀]; push_cast; ring, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hζ_w₀ : riemannZeta w₀ = 0 := by rw [hfe_eq.eq_of_nhds, hsin0]; ring
  have hderiv_ne : deriv riemannZeta w₀ ≠ 0 := by
    rw [Filter.EventuallyEq.deriv_eq hfe_eq]
    let p : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
      Complex.Gamma (1 - w) * riemannZeta (1 - w)
    have hp_diff : DifferentiableAt ℂ p w₀ :=
      ((((((hasDerivAt_id' w₀).sub_const 1).const_cpow
        (Or.inl (mul_ne_zero two_ne_zero
          (ofReal_ne_zero.mpr Real.pi_ne_zero)))).differentiableAt.const_mul _).mul
        ((Complex.differentiableAt_Gamma _ fun r hr ↦ by
          have := congrArg Complex.re hr; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt)).mul
        ((differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt))
    rw [show (fun w : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
        Complex.sin ((Real.pi : ℂ) * w / 2) * Complex.Gamma (1 - w) * riemannZeta (1 - w)) =
        fun w ↦ p w * Complex.sin ((Real.pi : ℂ) * w / 2) by ext w; dsimp [p]; ring,
      deriv_fun_mul hp_diff (by fun_prop), hsin0, mul_zero, zero_add]
    have hp_ne : p w₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m])))
      (riemannZeta_ne_zero_of_one_le_re (by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hdsin : deriv (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / 2)) w₀ ≠ 0 := by
      have hd := (Complex.hasDerivAt_sin _).comp w₀
        (by simpa using ((hasDerivAt_id' w₀).const_mul (Real.pi : ℂ)).div_const 2 :
          HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) w₀)
      change deriv (Complex.sin ∘ fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) w₀ ≠ 0
      rw [hd.deriv, show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
        dsimp [w₀]; push_cast; ring, Complex.cos_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      exact mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
        (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
    exact mul_ne_zero hp_ne hdsin
  rw [hζ_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ_w₀ hderiv_ne]; rfl

private lemma exists_zetaZeroIdx_of_riemannZeta_eq_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (hstrip : 0 < ρ.re ∧ ρ.re < 1) :
    ∃ i : Complex.ZetaZeroIdx, Complex.zetaZeroVal i = ρ := by
  have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1
      (fun h ↦ by simp [h] at hstrip)).mpr hζ
  let z : Complex.ZetaZeroSupport :=
    ⟨ρ, (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ⟩
  exact ⟨⟨z, ⟨0, Complex.zetaZeroMult_pos z⟩⟩, Complex.zetaZeroVal_def _⟩

private lemma exists_upperHalfZetaZero_im_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ i : Complex.UpperHalfZetaZeroIdx, c₀ ≤ (Complex.zetaZeroVal i.1).im := by
  let F_small := (Complex.finite_zetaZeroIdx_im_mem_Icc 0 1).toFinset
  have hsum_nn : 0 ≤ ∑ j ∈ F_small, |(Complex.zetaZeroVal j).im|⁻¹ :=
    Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (abs_nonneg _)
  let c₀ : ℝ := (1 + ∑ j ∈ F_small, |(Complex.zetaZeroVal j).im|⁻¹)⁻¹
  have hc₀_le1 : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c₀, by dsimp [c₀]; positivity, hc₀_le1, fun i ↦ ?_⟩
  by_cases hi1 : 1 ≤ (Complex.zetaZeroVal i.1).im
  · exact hc₀_le1.trans hi1
  · push Not at hi1
    have hmem : i.1 ∈ F_small := by
      simp only [F_small, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨i.2.le, hi1.le⟩
    have hle_sum : |(Complex.zetaZeroVal i.1).im|⁻¹ ≤
        1 + ∑ j ∈ F_small, |(Complex.zetaZeroVal j).im|⁻¹ := by
      linarith [Finset.single_le_sum (f := fun j ↦ |(Complex.zetaZeroVal j).im|⁻¹)
        (fun j _ ↦ inv_nonneg.mpr (abs_nonneg _)) hmem]
    have h1 := inv_anti₀ (inv_pos.mpr (abs_pos.mpr i.2.ne')) hle_sum
    rwa [inv_inv, abs_of_pos i.2] at h1

private lemma residue_psiPowIntegrand_of_logDeriv_pole {k x : ℝ} (hx : 0 < x)
    {s₀ : ℂ} (hs₀0 : s₀ ≠ 0) (hs₀1 : s₀ ≠ -1) {m : ℂ} {g : ℂ → ℂ}
    (hg_an : AnalyticAt ℂ g (s₀ - (k : ℂ))) (hg_ne : g (s₀ - (k : ℂ)) ≠ 0)
    (hgerm : logDeriv riemannZeta =ᶠ[𝓝[≠] (s₀ - (k : ℂ))]
      fun w : ℂ ↦ m * (w - (s₀ - (k : ℂ)))⁻¹ + logDeriv g w) :
    TauCeti.Contour.residue (psiPowIntegrand k x) s₀ =
      -m * (x : ℂ) ^ (s₀ + 1) / (s₀ * (s₀ + 1)) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_psiPowIntegrand hx _) ?_
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  have hs₀_add : s₀ + 1 ≠ 0 := fun h ↦ hs₀1 (by linear_combination h)
  have hcont : ContinuousAt (fun s : ℂ ↦
      (-(m + (s - s₀) * logDeriv g (s - (k : ℂ)))) *
        ((x : ℂ) ^ (s + 1) / (s * (s + 1)))) s₀ :=
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hlogg_an.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl))).neg.mul
      ((((differentiable_id.add_const (1 : ℂ)).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        (continuousAt_id.mul (continuousAt_id.add continuousAt_const))
        (mul_ne_zero hs₀0 hs₀_add))
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  rw [show (-(m + (s₀ - s₀) * logDeriv g (s₀ - (k : ℂ)))) *
      ((x : ℂ) ^ (s₀ + 1) / (s₀ * (s₀ + 1))) =
      -m * (x : ℂ) ^ (s₀ + 1) / (s₀ * (s₀ + 1)) by ring] at hlim
  refine hlim.congr' ?_
  have ht0 : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝 (s₀ - (k : ℂ))) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (s₀ - (k : ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ s₀) (h : s - (k : ℂ) = s₀ - (k : ℂ))
      exact hs (by linear_combination h)⟩
  filter_upwards [self_mem_nhdsWithin, hmap.eventually hgerm] with s (hs : s ≠ s₀) hgz
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  simp only [psiPowIntegrand]
  rw [hgz, show s - (k : ℂ) - (s₀ - (k : ℂ)) = s - s₀ by ring]
  field_simp [hsub]

private lemma residue_psiPowIntegrand_pole_one {k x : ℝ} (hk : -1 < k) (hx : 0 < x) :
    TauCeti.Contour.residue (psiPowIntegrand k x) ((k : ℂ) + 1) =
      (x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2)) := by
  have hk1 : (k : ℂ) + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hk2 : (k : ℂ) + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hgerm : logDeriv riemannZeta =ᶠ[𝓝[≠] (((k : ℂ) + 1) - (k : ℂ))]
      fun w : ℂ ↦ (-1 : ℂ) * (w - (((k : ℂ) + 1) - (k : ℂ)))⁻¹ + logDeriv riemannZeta₁ w := by
    rw [show ((k : ℂ) + 1) - (k : ℂ) = 1 by ring]
    filter_upwards [self_mem_nhdsWithin,
      riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds] with w (hw1 : w ≠ 1) hζ₁
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hw1,
      riemannZeta_eq_inv_sub_mul hw1]
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp [hsub, hζ₁]
  have hres := residue_psiPowIntegrand_of_logDeriv_pole hx hk1
    (fun h ↦ hk2 (by linear_combination h))
    (by simpa using RiemannZeta.analyticAt_riemannZeta₁ 1)
    (by simp [riemannZeta₁_one]) hgerm
  rw [hres]; ring_nf

private lemma meromorphicOrderAt_riemannZeta_zetaZero (ρ : Complex.ZetaZeroSupport) :
    meromorphicOrderAt riemannZeta (ρ : ℂ) =
      ((RiemannZeta.zetaZeroOrder (ρ : ℂ) : ℤ) : WithTop ℤ) := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  simp only [Complex.zetaZeroVal_def] at hstrip
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith [hstrip.2.1]
  have hgerm : riemannZeta =ᶠ[𝓝[≠] (ρ : ℂ)] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) (ρ : ℂ) :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul hinv_an.meromorphicAt
      (RiemannZeta.analyticAt_riemannZeta₁ (ρ : ℂ)).meromorphicAt]
  have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) (ρ : ℂ) = 0 := by
    rw [hinv_an.meromorphicOrderAt_eq,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
    rfl
  rw [hinv0, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]

private lemma zetaZeroOrder_eq_zetaZeroMult (ρ : Complex.ZetaZeroSupport) :
    RiemannZeta.zetaZeroOrder (ρ : ℂ) = Complex.zetaZeroMult ρ := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  simp only [Complex.zetaZeroVal_def] at hstrip
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hstrip; linarith [hstrip.1]
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith [hstrip.2.1]
  have hG_ne : Gammaℝ (ρ : ℂ) ≠ 0 := by
    rw [Gammaℝ_def]
    exact mul_ne_zero (by simp [Real.pi_ne_zero])
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [hstrip.1]))
  have hG_an : AnalyticAt ℂ Gammaℝ (ρ : ℂ) := by
    rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
      funext Gammaℝ_def]
    refine ((Differentiable.const_cpow (differentiable_id.neg.div_const 2)
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt _).mul ?_
    have hG_diffOn : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
      fun z hz ↦ (Complex.differentiableAt_Gamma z fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this
        linarith [Set.mem_ofPred_eq.mp hz, Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    exact (hG_diffOn.analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp; linarith [hstrip.1]))).comp_of_eq (by fun_prop) rfl
  have hpref_an : AnalyticAt ℂ (fun z : ℂ ↦ z * (z - 1) * Gammaℝ z) (ρ : ℂ) :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG_an
  have hpref_ne : (ρ : ℂ) * ((ρ : ℂ) - 1) * Gammaℝ (ρ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) hG_ne
  have hξ_germ : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝[≠] (ρ : ℂ)]
      (fun z : ℂ ↦ z * (z - 1) * Gammaℝ z) * riemannZeta := by
    have h0 : ∀ᶠ z in 𝓝 (ρ : ℂ), z ≠ 0 := continuousAt_id.eventually_ne hρ0
    have h1 : ∀ᶠ z in 𝓝 (ρ : ℂ), z ≠ 1 := continuousAt_id.eventually_ne hρ1
    have h2 : ∀ᶠ z in 𝓝 (ρ : ℂ), Gammaℝ z ≠ 0 := hG_an.continuousAt.eventually_ne hG_ne
    filter_upwards [nhdsWithin_le_nhds (h0.and (h1.and h2))] with z ⟨hz0, hz1, hzG⟩
    rw [Pi.mul_apply, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
      riemannZeta_def_of_ne_zero hz0, mul_assoc (z * (z - 1)), mul_div_cancel₀ _ hzG]
  have hξ_ord : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      ((RiemannZeta.zetaZeroOrder (ρ : ℂ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr hξ_germ,
      meromorphicOrderAt_mul hpref_an.meromorphicAt (meromorphicAt_riemannZeta_any _),
      hpref_an.meromorphicOrderAt_eq, hpref_an.analyticOrderAt_eq_zero.mpr hpref_ne,
      ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, zero_add,
      meromorphicOrderAt_riemannZeta_zetaZero]
  have hmξ : MeromorphicOn TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z).meromorphicAt
  rw [Complex.zetaZeroMult_def, hmξ.divisor_apply (Set.mem_univ _), hξ_ord, WithTop.untop₀_coe,
    Int.toNat_natCast]

private lemma residue_psiPowIntegrand_zetaZero {k x : ℝ} (hx : 0 < x)
    (ρ : Complex.ZetaZeroSupport) :
    TauCeti.Contour.residue (psiPowIntegrand k x) ((ρ : ℂ) + (k : ℂ)) =
      -(Complex.zetaZeroMult ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) + (k : ℂ) + 1) /
        (((ρ : ℂ) + (k : ℂ)) * ((ρ : ℂ) + (k : ℂ) + 1)) := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  simp only [Complex.zetaZeroVal_def] at hstrip
  have hs0 : (ρ : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, add_zero, zero_im] at him
    exact hstrip.2.2 him
  have hs1 : (ρ : ℂ) + (k : ℂ) + 1 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, add_zero, one_im, zero_im] at him
    exact hstrip.2.2 him
  have hord : meromorphicOrderAt riemannZeta (ρ : ℂ) =
      ((Complex.zetaZeroMult ρ : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_riemannZeta_zetaZero, zetaZeroOrder_eq_zetaZeroMult]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta_any _) hord
  exact residue_psiPowIntegrand_of_logDeriv_pole hx hs0 (fun h ↦ hs1 (by linear_combination h))
    (by simpa using hg_an) (by simpa using hg_ne)
    (by simpa [Int.cast_natCast] using hgerm)

private lemma norm_neg_logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    ‖-logDeriv riemannZeta (conj s)‖ = ‖-logDeriv riemannZeta s‖ := by
  have hcs1 : conj s ≠ 1 := fun h ↦ hs (by simpa using congrArg conj h)
  have hd := ((differentiableAt_riemannZeta hcs1).hasDerivAt).conj_conj
  have heq : (⇑(starRingEnd ℂ) ∘ riemannZeta ∘ ⇑(starRingEnd ℂ)) = riemannZeta := by
    ext z; simp [riemannZeta_conj]
  rw [heq, Complex.conj_conj] at hd
  rw [norm_neg, norm_neg, logDeriv_apply, logDeriv_apply, norm_div, norm_div,
    hd.deriv, riemannZeta_conj, norm_conj, norm_conj]

private lemma norm_tan_le_of_three_half_le_abs_im {u : ℂ} (hu : 3 / 2 ≤ |u.im|) :
    ‖Complex.tan u‖ ≤ 3 / 2 := by
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos, norm_div]
  have he1 : ‖Complex.exp (u * I)‖ = Real.exp (-u.im) := by rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-u * I)‖ = Real.exp u.im := by rw [Complex.norm_exp]; simp
  have hsum : Real.exp (-u.im) + Real.exp u.im = Real.exp |u.im| + Real.exp (-|u.im|) := by
    rcases le_total 0 u.im with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, add_comm]
  have hdiff : |Real.exp (-u.im) - Real.exp u.im| = Real.exp |u.im| - Real.exp (-|u.im|) := by
    rcases le_total 0 u.im with h | h
    · rw [abs_of_nonneg h,
        abs_of_nonpos (by linarith [Real.exp_le_exp.mpr (by linarith : -u.im ≤ u.im)]), neg_sub]
    · rw [abs_of_nonpos h,
        abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : u.im ≤ -u.im)]), neg_neg]
  have hnum : ‖(Complex.exp (-u * I) - Complex.exp (u * I)) * I / 2‖ ≤
      (Real.exp |u.im| + Real.exp (-|u.im|)) / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    gcongr; exact (norm_sub_le _ _).trans (by rw [he2, he1, add_comm, hsum])
  have hden : (Real.exp |u.im| - Real.exp (-|u.im|)) / 2 ≤
      ‖(Complex.exp (u * I) + Complex.exp (-u * I)) / 2‖ := by
    rw [norm_div, Complex.norm_two]; gcongr
    have h := abs_norm_sub_norm_le (Complex.exp (u * I)) (-Complex.exp (-u * I))
    rwa [sub_neg_eq_add, norm_neg, he1, he2, hdiff] at h
  have hexp : 5 * Real.exp (-|u.im|) ≤ Real.exp |u.im| := by
    have h5 : (5 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    calc 5 * Real.exp (-|u.im|) ≤ Real.exp (2 * |u.im|) * Real.exp (-|u.im|) :=
          mul_le_mul_of_nonneg_right (h5.trans (Real.exp_le_exp.mpr (by linarith)))
            (Real.exp_pos _).le
      _ = Real.exp |u.im| := by rw [← Real.exp_add]; congr 1; ring
  have hden_pos : 0 < (Real.exp |u.im| - Real.exp (-|u.im|)) / 2 := by
    linarith [Real.exp_pos (-|u.im|)]
  refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma norm_neg_logDeriv_riemannZeta_left_of_tan_le {σ y : ℝ}
    (hσ_hi : σ ≤ -1) (hz_int : ∀ n : ℤ, 1 - ((σ : ℂ) + (y : ℂ) * I) ≠ n)
    (htan : ‖Complex.tan ((Real.pi : ℂ) * (1 - ((σ : ℂ) + (y : ℂ) * I)) / 2)‖ ≤ 32) :
    ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (|σ| + |y| + 3) + ‖-logDeriv riemannZeta 2‖ + 60 := by
  let w : ℂ := (σ : ℂ) + (y : ℂ) * I
  let z : ℂ := 1 - w
  have hz_re : 2 ≤ z.re := by simp [z, w]; linarith
  have hz_im : z.im = -y := by simp [z, w]
  have hfe := logDeriv_riemannZeta_one_sub hz_int (riemannZeta_ne_zero_of_one_le_re (by linarith))
  rw [show 1 - z = w by simp [z]] at hfe
  have heq : -logDeriv riemannZeta w =
      logDeriv riemannZeta z - Complex.log (2 * Real.pi) + Complex.digamma z -
        (Real.pi / 2 : ℂ) * Complex.tan (Real.pi * z / 2) := by linear_combination -hfe
  rw [heq]
  have h1 : ‖logDeriv riemannZeta z‖ ≤ ‖-logDeriv riemannZeta 2‖ := by
    rw [← norm_neg]
    exact (Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re hz_re).trans (Complex.re_le_norm _)
  have h2 : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hpos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    refine (Real.log_le_iff_le_exp hpos).mpr ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
  have h3 : ‖Complex.digamma z‖ ≤ Real.log (|σ| + |y| + 3) + 4 := by
    have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
      have := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re); linarith
    have hdig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hdig
    have hz_norm_lo : 2 ≤ ‖z‖ := (Complex.re_le_norm z).trans' hz_re
    have hz_norm_hi : ‖z‖ ≤ |σ| + |y| + 3 := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      have hre_z : |z.re| ≤ |σ| + 1 := by
        rw [show z.re = 1 - σ by simp [z, w], abs_of_pos (by linarith)]; linarith [neg_abs_le σ]
      rw [hz_im, abs_neg] at h; linarith
    have hlog_z : ‖Complex.log z‖ ≤ Real.log (|σ| + |y| + 3) + Real.pi / 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h
      have harg2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)
      linarith [Real.log_le_log (by linarith) hz_norm_hi]
    have hinv : ‖(2 * z)⁻¹‖ ≤ 1 / 4 := by
      rw [norm_inv, norm_mul, Complex.norm_two, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2div : 2 / ‖z‖ ^ 2 ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    let d : ℂ := Complex.digamma z - Complex.log z + (2 * z)⁻¹
    have hrew : Complex.digamma z = d + Complex.log z + (-(2 * z)⁻¹) := by simp [d]; ring
    have htri : ‖Complex.digamma z‖ ≤ ‖d‖ + ‖Complex.log z‖ + ‖(2 * z)⁻¹‖ := by
      have a1 := norm_add_le (d + Complex.log z) (-(2 * z)⁻¹)
      have a2 := norm_add_le d (Complex.log z)
      rw [← hrew, norm_neg] at a1; linarith
    linarith [Real.pi_lt_d2]
  have h4 : ‖(Real.pi / 2 : ℂ) * Complex.tan (Real.pi * z / 2)‖ ≤ 54 := by
    rw [norm_mul, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (half_pos Real.pi_pos).le]
    nlinarith [Real.pi_lt_d2, htan, norm_nonneg (Complex.tan (Real.pi * z / 2))]
  have a1 := norm_sub_le (logDeriv riemannZeta z - Complex.log (2 * Real.pi) + Complex.digamma z)
    ((Real.pi / 2 : ℂ) * Complex.tan (Real.pi * z / 2))
  have a2 := norm_add_le (logDeriv riemannZeta z - Complex.log (2 * Real.pi)) (Complex.digamma z)
  have a3 := norm_sub_le (logDeriv riemannZeta z) (Complex.log (2 * Real.pi))
  linarith

private lemma exists_norm_neg_logDeriv_left_line_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, σ ≤ -1 → (∀ n : ℕ, σ ≠ -2 * (n + 1)) →
      1 / 2 ≤ |Real.cos (Real.pi * (1 - σ) / 2)| → ∀ y : ℝ,
        ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.log (|σ| + |y| + 3) := by
  let C : ℝ := ‖-logDeriv riemannZeta 2‖ + 70
  refine ⟨C, by dsimp [C]; linarith [norm_nonneg (-logDeriv riemannZeta 2)],
    fun {σ} hσ hne hcos y ↦ ?_⟩
  have hexp2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hlog_ge1 : 1 ≤ Real.log (|σ| + |y| + 3) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [abs_nonneg σ, abs_nonneg y, Real.exp_one_lt_d9]))
  have hbound_ne : ∀ y' : ℝ, y' ≠ 0 →
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y' : ℂ) * I)‖ ≤
        Real.log (|σ| + |y'| + 3) + ‖-logDeriv riemannZeta 2‖ + 60 := by
    intro y' hy'
    refine norm_neg_logDeriv_riemannZeta_left_of_tan_le hσ (fun n h ↦ hy' ?_) ?_
    · have := congrArg Complex.im h; simp at this; linarith
    · rcases le_or_gt 1 |y'| with h1 | h1
      · refine (norm_tan_le_of_three_half_le_abs_im ?_).trans (by norm_num)
        have him : ((Real.pi : ℂ) * (1 - ((σ : ℂ) + (y' : ℂ) * I)) / 2).im =
            Real.pi * (-y') / 2 := by simp [sub_im, mul_im]
        rw [him, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_gt_three]
      · let θ : ℝ := Real.pi * (1 - σ) / 2
        let t : ℝ := Real.pi * y' / 2
        have harg : (Real.pi : ℂ) * (1 - ((σ : ℂ) + (y' : ℂ) * I)) / 2 =
            (θ : ℂ) - (t : ℂ) * I := by dsimp [θ, t]; push_cast; ring
        rw [harg, Complex.tan_eq_sin_div_cos, norm_div]
        have hcos_ge : 1 / 2 ≤ ‖Complex.cos ((θ : ℂ) - (t : ℂ) * I)‖ := by
          have hre : (Complex.cos ((θ : ℂ) - (t : ℂ) * I)).re = Real.cos θ * Real.cosh t := by
            rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
              add_re, mul_re, mul_re, mul_re, Complex.ofReal_re, Complex.ofReal_re,
              Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
              Complex.ofReal_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
          have habs : |Real.cos θ| ≤ |Real.cos θ * Real.cosh t| := by
            rw [abs_mul, abs_of_pos (Real.cosh_pos t)]
            have hcosh1 : 1 ≤ Real.cosh t := by
              nlinarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (Real.sinh t), Real.cosh_pos t]
            exact le_mul_of_one_le_right (abs_nonneg _) hcosh1
          exact hcos.trans (habs.trans (by rw [← hre]; exact Complex.abs_re_le_norm _))
        have ht_abs : |t| ≤ 2 := by
          dsimp [t]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_lt_d2, abs_nonneg y']
        have hcosh_le : Real.cosh t ≤ 8 := by
          rw [Real.cosh_eq]
          have h1 := Real.exp_le_exp.mpr ((le_abs_self t).trans ht_abs)
          have h2 := Real.exp_le_exp.mpr ((neg_le_abs t).trans ht_abs)
          linarith
        have hsinh_le : |Real.sinh t| ≤ 8 := by
          have h1 : |Real.sinh t| ≤ Real.cosh t := by
            nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t, sq_abs (Real.sinh t),
              abs_nonneg (Real.sinh t)]
          linarith
        have hsin_le : ‖Complex.sin ((θ : ℂ) - (t : ℂ) * I)‖ ≤ 16 := by
          rw [Complex.sin_sub, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
          have h1 := Real.abs_sin_le_one θ; have h2 := Real.abs_cos_le_one θ
          nlinarith [Real.cosh_pos t, abs_nonneg (Real.sinh t)]
        exact (div_le_div₀ (by norm_num) hsin_le (by norm_num) hcos_ge).trans (by norm_num)
  have h_all : ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (|σ| + |y| + 3) + ‖-logDeriv riemannZeta 2‖ + 60 := by
    rcases ne_or_eq y 0 with hy | rfl
    · exact hbound_ne y hy
    · have hw0_ne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hσ0 : ((σ : ℂ)).re ≤ 0 := by rw [Complex.ofReal_re]; linarith
      have hζ0 := riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul hσ0 fun n hn ↦ hne n (by
        have hre := congrArg Complex.re hn
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
          Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im,
          Complex.natCast_im, Complex.one_im] at hre
        linarith)
      have hlog_an := AnalyticAt.logDeriv
        (analyticOn_riemannZeta _ hw0_ne1) hζ0
      have hcont_l : ContinuousAt
          (fun y' : ℝ ↦ ‖-logDeriv riemannZeta ((σ : ℂ) + (y' : ℂ) * I)‖) 0 :=
        (hlog_an.continuousAt.neg.comp_of_eq
          ((continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
          (by simp)).norm
      have hcont_r : ContinuousAt
          (fun y' : ℝ ↦ Real.log (|σ| + |y'| + 3) + ‖-logDeriv riemannZeta 2‖ + 60) 0 :=
        ContinuousAt.add (ContinuousAt.add
          ((Real.continuousAt_log (by linarith [abs_nonneg σ, abs_nonneg (0 : ℝ)])).comp
            (f := fun y' : ℝ ↦ |σ| + |y'| + 3)
            (ContinuousAt.add (ContinuousAt.add continuousAt_const continuous_abs.continuousAt)
              continuousAt_const)) continuousAt_const) continuousAt_const
      have h_ev : (fun y' : ℝ ↦ ‖-logDeriv riemannZeta ((σ : ℂ) + (y' : ℂ) * I)‖) ≤ᶠ[𝓝[≠] (0 : ℝ)]
          (fun y' : ℝ ↦ Real.log (|σ| + |y'| + 3) + ‖-logDeriv riemannZeta 2‖ + 60) := by
        filter_upwards [self_mem_nhdsWithin] with y' (hy' : y' ≠ 0); exact hbound_ne y' hy'
      exact le_of_tendsto_of_tendsto (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) h_ev
  calc ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.log (|σ| + |y| + 3) + ‖-logDeriv riemannZeta 2‖ + 60 := h_all
    _ ≤ C * Real.log (|σ| + |y| + 3) := by
        dsimp [C]; nlinarith [norm_nonneg (-logDeriv riemannZeta 2)]

private lemma exists_horizontal_psiPow_logDeriv_bound (k a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ∃ T' ∈ Set.Icc T (T + 1),
        (∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ T') ∧
        ∀ σ ∈ Set.Icc a (k + 2),
          ‖-logDeriv riemannZeta (((σ : ℂ) + (T' : ℂ) * I) - (k : ℂ))‖ ≤
            C * (Real.log T') ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_horizontal_neg_logDeriv_riemannZeta_bound
  let B : ℝ := |a - k| + 5
  let C : ℝ := C₀ + B + ‖-logDeriv riemannZeta 2‖ + 60
  refine ⟨C, by dsimp [C, B]; positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'_mem, hno_zero, hhor⟩ := hC₀ T hT
  refine ⟨T', hT'_mem, hno_zero, fun σ hσ ↦ ?_⟩
  have hT'_ge : 10 ≤ T' := by linarith [hT'_mem.1]
  have hlogT'_ge1 : 1 ≤ Real.log T' :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hsq_ge : Real.log T' ≤ (Real.log T') ^ 2 := by nlinarith
  have h1le : 1 ≤ (Real.log T') ^ 2 := by nlinarith
  have heq_arg : ((σ : ℂ) + (T' : ℂ) * I) - (k : ℂ) = ((σ - k : ℝ) : ℂ) + (T' : ℂ) * I := by
    push_cast; ring
  rw [heq_arg]
  rcases le_or_gt (-1 : ℝ) (σ - k) with hge | hlt
  · calc ‖-logDeriv riemannZeta (((σ - k : ℝ) : ℂ) + (T' : ℂ) * I)‖
        ≤ C₀ * (Real.log T') ^ 2 := hhor (σ - k) ⟨hge, by linarith [hσ.2]⟩
      _ ≤ C * (Real.log T') ^ 2 := by
          gcongr; dsimp [C, B]; linarith [abs_nonneg (a - k), norm_nonneg (-logDeriv riemannZeta 2)]
  · have h1 := norm_neg_logDeriv_riemannZeta_left_of_tan_le (y := T') hlt.le
      (fun n h ↦ by have him := congrArg Complex.im h; simp at him; linarith)
      ((norm_tan_le_of_three_half_le_abs_im (by
        have him : ((Real.pi : ℂ) * (1 - (((σ - k : ℝ) : ℂ) + (T' : ℂ) * I)) / 2).im =
            Real.pi * (-T') / 2 := by simp [sub_im, mul_im]
        rw [him, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (show 0 < T' by linarith)]
        nlinarith [Real.pi_gt_three, hT'_ge])).trans (by norm_num))
    have habs_le : |σ - k| ≤ |a - k| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hσ.1])]; linarith [hσ.1]
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hlog_le : Real.log (|σ - k| + |T'| + 3) ≤ B * Real.log T' := by
      rw [abs_of_pos (show 0 < T' by linarith)]
      have harg_le : |σ - k| + T' + 3 ≤ (|a - k| + 4) * T' := by nlinarith [abs_nonneg (a - k)]
      calc Real.log (|σ - k| + T' + 3)
          ≤ Real.log ((|a - k| + 4) * T') := Real.log_le_log (by positivity) harg_le
        _ = Real.log (|a - k| + 4) + Real.log T' := Real.log_mul (by positivity) (by linarith)
        _ ≤ (|a - k| + 4) + Real.log T' := by
            linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ |a - k| + 4)]
        _ ≤ B * Real.log T' := by dsimp [B]; nlinarith [hlogT'_ge1, abs_nonneg (a - k)]
    calc ‖-logDeriv riemannZeta (((σ - k : ℝ) : ℂ) + (T' : ℂ) * I)‖
        ≤ Real.log (|σ - k| + |T'| + 3) + ‖-logDeriv riemannZeta 2‖ + 60 := h1
      _ ≤ (B + ‖-logDeriv riemannZeta 2‖ + 60) * (Real.log T') ^ 2 := by
          nlinarith [hlog_le, hsq_ge, h1le, hB_nn, norm_nonneg (-logDeriv riemannZeta 2)]
      _ ≤ C * (Real.log T') ^ 2 := by
          dsimp [C]; nlinarith [h1le, hC₀_pos, hB_nn, norm_nonneg (-logDeriv riemannZeta 2)]

private lemma sum_zetaZerosInBox_eq_upperHalf (T' : ℝ) (f : ℂ → ℂ) :
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℂ) * f ρ) =
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc 0 T').toFinset.filter
        (fun i ↦ 0 < (Complex.zetaZeroVal i).im),
        (f (Complex.zetaZeroVal i) + f (conj (Complex.zetaZeroVal i))) := by
  let F_box := (Complex.finite_zetaZeroIdx_im_mem_Icc (-T') T').toFinset
  have hmaps : ∀ i ∈ F_box, Complex.zetaZeroVal i ∈ RiemannZeta.zetaZerosInBox 0 T' := by
    intro i hi
    simp only [F_box, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hζ : riemannZeta (Complex.zetaZeroVal i) = 0 :=
      (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1
        (fun h ↦ by simp [h] at hstrip)).mp (Complex.zetaEntireCompletion_zetaZeroVal i)
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hstrip.1.le, hstrip.2.1.le, abs_le.mpr hi⟩
  have hfib : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℂ) * f ρ) =
      ∑ i ∈ F_box, f (Complex.zetaZeroVal i) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    obtain ⟨i₀, hi₀⟩ := exists_zetaZeroIdx_of_riemannZeta_eq_zero hζ ⟨hgt0, hlt1⟩
    let z : Complex.ZetaZeroSupport := i₀.1
    have hz_eq : (z : ℂ) = ρ := by simpa [Complex.zetaZeroVal_def] using hi₀
    have hsupp : ∀ a ∈ F_box.filter (fun i ↦ Complex.zetaZeroVal i = ρ), a.1 = z := by
      intro a ha; refine Subtype.ext ?_
      have h1 := (Finset.mem_filter.mp ha).2
      rw [Complex.zetaZeroVal_def] at h1; exact h1.trans hz_eq.symm
    have hcard : (F_box.filter (fun i ↦ Complex.zetaZeroVal i = ρ)).card =
        RiemannZeta.zetaZeroOrder ρ := by
      have hbij : (F_box.filter (fun i ↦ Complex.zetaZeroVal i = ρ)).card =
          (Finset.univ : Finset (Fin (Complex.zetaZeroMult z))).card := by
        refine Finset.card_bij (fun i hi ↦ (hsupp i hi) ▸ i.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ ?_) (fun j _ ↦ ⟨⟨z, j⟩, ?_, rfl⟩)
        · have ha_s := hsupp a ha; have hb_s := hsupp b hb
          rcases a with ⟨za, ja⟩; rcases b with ⟨zb, jb⟩
          dsimp at ha_s hb_s hab; subst ha_s; subst hb_s; subst hab; rfl
        · simp only [F_box, Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq,
            Set.mem_Icc, Complex.zetaZeroVal_def, hz_eq]
          exact ⟨abs_le.mp him, True.intro⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin, ← zetaZeroOrder_eq_zetaZeroMult z, hz_eq]
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hfib]
  have hval_symm (z : Complex.ZetaZeroIdx) :
      Complex.zetaZeroVal (Complex.zetaZeroConj.symm z) = conj (Complex.zetaZeroVal z) := by
    have h := Complex.zetaZeroVal_zetaZeroConj (Complex.zetaZeroConj.symm z)
    rw [Equiv.apply_symm_apply] at h; simpa using congrArg conj h.symm
  let F_pos := F_box.filter (fun i ↦ 0 < (Complex.zetaZeroVal i).im)
  have hpos_part : F_box = F_pos ∪ F_pos.image Complex.zetaZeroConj := by
    ext i; simp only [F_pos, F_box, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
      Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hi
      rcases lt_trichotomy 0 (Complex.zetaZeroVal i).im with hpos | h0 | hneg
      · exact Or.inl ⟨hi, hpos⟩
      · exact False.elim ((Complex.zetaZeroVal_mem_criticalStrip i).2.2 h0.symm)
      · refine Or.inr ⟨Complex.zetaZeroConj.symm i, ⟨⟨?_, ?_⟩, ?_⟩,
          Complex.zetaZeroConj.apply_symm_apply i⟩
        · rw [hval_symm, Complex.conj_im]; linarith [hi.2]
        · rw [hval_symm, Complex.conj_im]; linarith [hi.1]
        · rw [hval_symm, Complex.conj_im]; linarith
    · rintro (⟨hi, _⟩ | ⟨j, ⟨⟨_, hj2⟩, hjpos⟩, rfl⟩)
      · exact hi
      · rw [Complex.zetaZeroVal_zetaZeroConj, Complex.conj_im]; exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint F_pos (F_pos.image Complex.zetaZeroConj) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [F_pos, Finset.mem_filter, Finset.mem_image] at hi1 hi2
    obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hi2
    rw [Complex.zetaZeroVal_zetaZeroConj, Complex.conj_im] at hi1; linarith
  have hfilter_eq : F_pos = (Complex.finite_zetaZeroIdx_im_mem_Icc 0 T').toFinset.filter
      (fun i ↦ 0 < (Complex.zetaZeroVal i).im) := by
    ext i; simp only [F_pos, F_box, Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨by linarith, h2⟩, hp⟩⟩
  rw [hpos_part, Finset.sum_union hdisj, Finset.sum_image Complex.zetaZeroConj.injective.injOn,
    ← Finset.sum_add_distrib, ← hfilter_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.zetaZeroVal_zetaZeroConj]

private lemma norm_zetaZero_term_le (hRH : RiemannHypothesis) {k c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀_im : ∀ i : Complex.UpperHalfZetaZeroIdx, c₀ ≤ (Complex.zetaZeroVal i.1).im)
    {x : ℝ} (hx : 2 ≤ x) (i : Complex.UpperHalfZetaZeroIdx) :
    ‖2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖ ≤
      2 * ((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * x ^ (k + 3 / 2 : ℝ) *
        ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2 := by
  set ρ : ℂ := Complex.zetaZeroVal i.1; let K_den : ℝ := (1 + |k| / c₀) * (1 + |k + 1| / c₀)
  have hK_pos : 0 < K_den := by dsimp [K_den]; positivity
  have hρ_re : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
  have him_ge : c₀ ≤ ρ.im := hc₀_im i
  have hρ_ne : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hρ_re; norm_num at hρ_re
  have hnum : ‖(x : ℂ) ^ (ρ + (k : ℂ) + 1)‖ = x ^ (k + 3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; congr 1; simp [hρ_re]; ring
  have hshift (r : ℝ) : ‖ρ‖ ≤ (1 + |r| / c₀) * ‖ρ + (r : ℂ)‖ := by
    have himr : c₀ ≤ ‖ρ + (r : ℂ)‖ :=
      him_ge.trans ((le_abs_self ρ.im).trans (by simpa using Complex.abs_im_le_norm (ρ + (r : ℂ))))
    have h1 : ‖ρ‖ ≤ ‖ρ + (r : ℂ)‖ + |r| := by
      simpa [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] using
        norm_sub_le (ρ + (r : ℂ)) (r : ℂ)
    have h2 : |r| ≤ (|r| / c₀) * ‖ρ + (r : ℂ)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; nlinarith [abs_nonneg r]
    linarith
  have hden1 : ‖ρ‖ ≤ (1 + |k| / c₀) * ‖ρ + (k : ℂ)‖ := hshift k
  have hden2 : ‖ρ‖ ≤ (1 + |k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := by
    simpa [Complex.ofReal_add, add_assoc] using hshift (k + 1)
  have hden_prod : ‖ρ‖ ^ 2 ≤ K_den * ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖ := by
    rw [norm_mul]; dsimp [K_den]
    calc ‖ρ‖ ^ 2 = ‖ρ‖ * ‖ρ‖ := sq _
      _ ≤ ((1 + |k| / c₀) * ‖ρ + (k : ℂ)‖) * ((1 + |k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖) :=
          mul_le_mul hden1 hden2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hden_pos : 0 < ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖ := by
    have h1 : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ_ne); nlinarith
  have hinv_le : ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹ ≤ K_den * ‖ρ‖⁻¹ ^ 2 := by
    rw [inv_pow, inv_le_comm₀ hden_pos (by positivity), mul_inv, inv_inv, inv_mul_eq_div]
    exact (div_le_iff₀ hK_pos).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre_le : |((x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re| ≤
      x ^ (k + 3 / 2 : ℝ) * ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_div, hnum, div_eq_mul_inv])
  calc 2 * |((x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re|
      ≤ 2 * (x ^ (k + 3 / 2 : ℝ) * ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹) := by gcongr
    _ ≤ 2 * (x ^ (k + 3 / 2 : ℝ) * (K_den * ‖ρ‖⁻¹ ^ 2)) := by gcongr
    _ = 2 * K_den * x ^ (k + 3 / 2 : ℝ) * ‖ρ‖⁻¹ ^ 2 := by ring

private lemma tendsto_zetaZerosInBox_sum_re (hRH : RiemannHypothesis) (k x c₀ : ℝ)
    (hc₀_pos : 0 < c₀)
    (hc₀_im : ∀ i : Complex.UpperHalfZetaZeroIdx, c₀ ≤ (Complex.zetaZeroVal i.1).im)
    (hsum_sq : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2))
    (hx : 2 ≤ x) (T' : ℕ → ℝ) (hT'_lo : ∀ n : ℕ, (n : ℝ) ≤ T' n) :
    Tendsto (fun n : ℕ ↦
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T' n),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))) atTop
      (𝓝 (((∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) : ℝ) : ℂ)) := by
  have hx_pos : 0 < x := by linarith
  let K_den : ℝ := (1 + |k| / c₀) * (1 + |k + 1| / c₀)
  let term : Complex.UpperHalfZetaZeroIdx → ℝ := fun i ↦
    2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re
  have hsum_term : Summable term :=
    (hsum_sq.mul_left (2 * K_den * x ^ (k + 3 / 2 : ℝ))).of_norm_bounded
      (norm_zetaZero_term_le hRH hc₀_pos hc₀_im hx)
  have hsum_nat : Summable (fun m : ℕ ↦ term (Complex.upperHalfZetaZeroEquivNat m)) :=
    hsum_term.comp_injective Complex.upperHalfZetaZeroEquivNat.injective
  have hpart := hsum_nat.hasSum.tendsto_sum_nat
  have hpart_norm := hsum_nat.norm.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hpart hpart_norm
  let M_n : ℕ → ℕ := fun n ↦ Complex.zetaZeroCount (T' n + 1) + 1
  let S_n : ℕ → Finset ℕ := fun n ↦ (Finset.range (M_n n)).filter
    (fun m ↦ (Complex.upperHalfZetaZeroEquivNat m).1 ∈
      (Complex.finite_zetaZeroIdx_im_mem_Icc 0 (T' n)).toFinset)
  have hrewrite : ∀ n : ℕ,
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T' n),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))) =
      ((∑ m ∈ S_n n, term (Complex.upperHalfZetaZeroEquivNat m) : ℝ) : ℂ) := by
    intro n
    have hbox := sum_zetaZerosInBox_eq_upperHalf (T' n)
      (fun ρ : ℂ ↦ (x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)))
    have hmul : ∀ ρ : ℂ, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)) =
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))) := fun _ ↦ by ring
    simp_rw [hmul, hbox, Complex.ofReal_sum]
    refine (Finset.sum_bij (fun m _ ↦ (Complex.upperHalfZetaZeroEquivNat m).1)
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hm).2, (Complex.upperHalfZetaZeroEquivNat m).2⟩)
      (fun _ _ _ _ h ↦ Complex.upperHalfZetaZeroEquivNat.injective (Subtype.ext h))
      (fun j hj ↦ ?_) (fun m _ ↦ ?_)).symm
    · obtain ⟨hj_mem, hj_pos⟩ := Finset.mem_filter.mp hj
      let i : Complex.UpperHalfZetaZeroIdx := ⟨j, hj_pos⟩
      let m : ℕ := Complex.upperHalfZetaZeroEquivNat.symm i
      have hi_eq : (Complex.upperHalfZetaZeroEquivNat m).1 = j :=
        congrArg Subtype.val (Complex.upperHalfZetaZeroEquivNat.apply_symm_apply i)
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hj_mem
      have hm_lt : m < M_n n := by
        have h1 := Complex.le_zetaZeroCount_zetaZeroPosOrd_add m (by norm_num : (0 : ℝ) < 1 / 2)
        have h2 := Complex.zetaZeroCount_mono (show Complex.zetaZeroPosOrd m + 1 / 2 ≤ T' n + 1 by
          rw [Complex.zetaZeroPosOrd_def, hi_eq]; linarith [hj_mem.2])
        dsimp [M_n]; omega
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, by
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc, hi_eq]; exact hj_mem⟩,
        hi_eq⟩
    · set i : Complex.UpperHalfZetaZeroIdx := Complex.upperHalfZetaZeroEquivNat m
      let w : ℂ := Complex.zetaZeroVal i.1 + (k : ℂ) + 1
      let d : ℂ := (Complex.zetaZeroVal i.1 + (k : ℂ)) * (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)
      have hw_conj : conj (Complex.zetaZeroVal i.1) + (k : ℂ) + 1 = conj w := by
        simp [w, Complex.conj_ofReal]
      have hd_conj : (conj (Complex.zetaZeroVal i.1) + (k : ℂ)) *
          (conj (Complex.zetaZeroVal i.1) + (k : ℂ) + 1) = conj d := by
        simp [d, Complex.conj_ofReal]
      have harg : (x : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hx_pos.le]; exact Real.pi_ne_zero.symm
      have hpow_conj : (x : ℂ) ^ conj w = conj ((x : ℂ) ^ w) := by
        rw [Complex.cpow_conj (x : ℂ) w harg, Complex.conj_ofReal]
      rw [show (x : ℂ) ^ (conj (Complex.zetaZeroVal i.1) + (k : ℂ) + 1) /
          ((conj (Complex.zetaZeroVal i.1) + (k : ℂ)) *
            (conj (Complex.zetaZeroVal i.1) + (k : ℂ) + 1)) = conj ((x : ℂ) ^ w / d) by
          rw [hd_conj, hw_conj, map_div₀, hpow_conj], Complex.add_conj]
  have htends_sub : Tendsto (fun n : ℕ ↦ ∑ m ∈ S_n n, term (Complex.upperHalfZetaZeroEquivNat m))
      atTop (𝓝 (∑' i : Complex.UpperHalfZetaZeroIdx, term i)) := by
    let f : ℕ → ℝ := fun m ↦ term (Complex.upperHalfZetaZeroEquivNat m)
    change Tendsto (fun n : ℕ ↦ ∑ m ∈ S_n n, f m) atTop (𝓝 (∑' i, term i))
    rw [← Complex.upperHalfZetaZeroEquivNat.tsum_eq term, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := hpart (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hpart_norm (ε / 4) (by linarith)
    let K₀ : ℕ := max (max N₁ N₂) 1
    let B_im : ℝ := (Finset.range K₀).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun m ↦ Complex.zetaZeroPosOrd m)
    obtain ⟨N_step, hN_step⟩ := exists_nat_ge B_im; refine ⟨N_step, fun n hn ↦ ?_⟩
    let U_n : ℕ := max K₀ (M_n n)
    have hsub_range : Finset.range K₀ ⊆ S_n n := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hm
      have hm_le_B : (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat m).1).im ≤ B_im := by
        rw [← Complex.zetaZeroPosOrd_def]; exact Finset.le_sup' _ (Finset.mem_range.mpr hm)
      have hN_le : B_im ≤ (n : ℝ) := hN_step.trans (Nat.cast_le.mpr hn)
      have hm_lt : m < M_n n := by
        have h1 := Complex.le_zetaZeroCount_zetaZeroPosOrd_add m (by norm_num : (0 : ℝ) < 1 / 2)
        have h2 := Complex.zetaZeroCount_mono (show Complex.zetaZeroPosOrd m + 1 / 2 ≤ T' n + 1 by
          rw [Complex.zetaZeroPosOrd_def]; linarith [hT'_lo n])
        dsimp [M_n]; omega
      refine ⟨hm_lt, ?_⟩; simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨(Complex.upperHalfZetaZeroEquivNat m).2.le, by linarith [hT'_lo n]⟩
    rw [Real.dist_eq]
    have hsplit := Finset.sum_sdiff hsub_range (f := f)
    have h1_lt : |(∑ m ∈ Finset.range K₀, f m) - ∑' m : ℕ, f m| < ε / 2 := by
      rw [← Real.dist_eq]; exact hN₁ K₀ ((le_max_left _ _).trans (le_max_left _ _))
    have hsub_sdiff : S_n n \ Finset.range K₀ ⊆ Finset.Ico K₀ U_n := by
      intro m hm; rw [Finset.mem_sdiff, Finset.mem_range] at hm; rw [Finset.mem_Ico]
      exact ⟨Nat.le_of_not_lt hm.2,
        ((Finset.mem_filter.mp hm.1).1 |> Finset.mem_range.mp).trans_le (le_max_right _ _)⟩
    have h2_lt : |∑ m ∈ S_n n \ Finset.range K₀, f m| < ε / 2 := by
      have hsum_ico : ∑ m ∈ Finset.Ico K₀ U_n, ‖f m‖ < ε / 2 := by
        rw [Finset.sum_Ico_eq_sub _ (le_max_left K₀ (M_n n))]
        have hA := abs_lt.mp (by
          rw [← Real.dist_eq]
          exact hN₂ U_n (((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans (le_max_left _ _)))
        have hB := abs_lt.mp (by
          rw [← Real.dist_eq]; exact hN₂ K₀ ((le_max_right N₁ N₂).trans (le_max_left _ 1)))
        linarith
      have hstep1 : |∑ m ∈ S_n n \ Finset.range K₀, f m| ≤
          ∑ m ∈ S_n n \ Finset.range K₀, ‖f m‖ := by
        rw [← Real.norm_eq_abs]; exact norm_sum_le _ _
      have hstep2 : ∑ m ∈ S_n n \ Finset.range K₀, ‖f m‖ ≤ ∑ m ∈ Finset.Ico K₀ U_n, ‖f m‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff fun _ _ _ ↦ norm_nonneg _
      linarith
    rw [← hsplit, add_sub_assoc]; exact (abs_add_le _ _).trans_lt (by linarith)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp htends_sub).congr
    fun n ↦ (hrewrite n).symm

/-- **Explicit formula for $\int_2^x \psi_k(t)\,dt$ (`Lemma \ref{Lemma3}`, `main.tex:186–198`)**:
assuming the Riemann Hypothesis and $k > -1$,
$$\int_2^x \psi_k(t)\,dt = \frac{x^{k+2}}{(k+1)(k+2)} -
\sum_{\rho} \frac{x^{\rho+k+1}}{(\rho+k)(\rho+k+1)} + \mathrm{Res}_{s=0,-1} + O(x^{k-1})$$
as $x \to \infty$, where the sum over nontrivial zeros $\rho$ with $\mathrm{Re}(\rho) = 1/2$
and $\mathrm{Im}(\rho) > 0$ pairs each $\rho$ with $\bar{\rho}$. -/
theorem lemma3_explicit_formula_integral_psiPow (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) -
      (x ^ (k + 2) / ((k + 1) * (k + 2)) -
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
        residueTerm k x)) =O[atTop] fun x : ℝ ↦ x ^ (k - 1) := by
  let M : ℕ := ⌊max 0 (k / 2)⌋₊ + 2; let a : ℝ := k - (2 * (M : ℝ) + 1); let c : ℝ := k + 2
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by dsimp [M]; omega)
  have ha_lt : a < k - 1 := by dsimp [a]; linarith
  have ha_lt_neg2 : a < -2 := by
    have h1 : k / 2 + 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (max 0 (k / 2)); have hmax := le_max_right (0 : ℝ) (k / 2)
      dsimp [M]; push_cast; linarith [hmax]
    dsimp [a]; linarith
  have ha_lt_neg1 : a < -1 := by linarith
  have ha_sub_k_eq : a - k = -(2 * (M : ℝ) + 1) := by dsimp [a]; ring
  have ha_sub_k_ne : ∀ n : ℕ, (a - k : ℂ) ≠ -2 * (n + 1) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, ofReal_re, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re,
      add_im, natCast_im, one_im] at hre
    have hnat : (2 * M + 1 : ℤ) = 2 * (n + 1 : ℤ) := by
      exact_mod_cast (by linarith [ha_sub_k_eq, hre] : (2 * (M : ℝ) + 1) = 2 * ((n : ℝ) + 1))
    omega
  have ha_ne_triv : ∀ m : ℕ, a ≠ k - ((2 * (m + 1) : ℕ) : ℝ) := fun m h ↦ by
    have hnat : (2 * M + 1 : ℤ) = 2 * (m + 1 : ℤ) := by
      exact_mod_cast (by push_cast at h; dsimp [a] at h; linarith :
        (2 * (M : ℝ) + 1) = 2 * ((m : ℝ) + 1))
    omega
  have ha_sub_k_cos : 1 / 2 ≤ |Real.cos (Real.pi * (1 - (a - k)) / 2)| := by
    rw [show Real.pi * (1 - (a - k)) / 2 = ((M + 1 : ℕ) : ℝ) * Real.pi by
      rw [ha_sub_k_eq]; push_cast; ring, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one]
    norm_num
  have hc_gt : k + 1 < c := by dsimp [c]; linarith
  obtain ⟨c₀, hc₀_pos, _, hc₀_im⟩ := exists_upperHalfZetaZero_im_lower_bound
  obtain ⟨C_vert, hC_vert_pos, hC_vert⟩ := exists_norm_neg_logDeriv_left_line_le
  obtain ⟨C_hor, hC_hor_pos, hC_hor⟩ := exists_horizontal_psiPow_logDeriv_bound k a
  have hsum_sq : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2) :=
    (Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective
      (fun _ _ h ↦ Subtype.ext h : Function.Injective
        (fun i : Complex.UpperHalfZetaZeroIdx ↦ i.1))).congr fun _ ↦ (inv_pow _ 2).symm
  let K_den : ℝ := (1 + |k| / c₀) * (1 + |k + 1| / c₀)
  let S_triv : Finset ℂ :=
    ((Finset.range M).image (fun m : ℕ ↦ (k : ℂ) - ((2 * (m + 1) : ℕ) : ℂ))).filter
      (fun s ↦ s ≠ 0 ∧ s ≠ -1)
  have htriv_res : ∀ s ∈ S_triv, ∀ x : ℝ, 0 < x →
      TauCeti.Contour.residue (psiPowIntegrand k x) s = -(x : ℂ) ^ (s + 1) / (s * (s + 1)) := by
    intro s hs x hx
    simp only [S_triv, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hs
    obtain ⟨⟨m, _, rfl⟩, hs0, hs1⟩ := hs
    let w₀ : ℂ := -((2 * (m + 1) : ℕ) : ℂ)
    obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
      (meromorphicAt_riemannZeta_any w₀) (meromorphicOrderAt_riemannZeta_neg_two_mul_succ m)
    have hw_eq : ((k : ℂ) - ((2 * (m + 1) : ℕ) : ℂ)) - (k : ℂ) = w₀ := by dsimp [w₀]; ring
    simpa using residue_psiPowIntegrand_of_logDeriv_pole (m := 1) hx hs0 hs1
      (hw_eq.symm ▸ hg_an) (by rw [hw_eq]; exact hg_ne) (by rw [hw_eq]; simpa using hgerm)
  let C_triv : ℝ := ∑ s ∈ S_triv, ‖s * (s + 1)‖⁻¹
  have htriv_sum_bd : ∀ x : ℝ, 2 ≤ x →
      ‖∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s‖ ≤ C_triv * x ^ (k - 1) := by
    intro x hx
    calc ‖∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s‖
        ≤ ∑ s ∈ S_triv, ‖TauCeti.Contour.residue (psiPowIntegrand k x) s‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ S_triv, ‖s * (s + 1)‖⁻¹ * x ^ (k - 1) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [htriv_res s hs x (by linarith), norm_div, norm_neg,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), div_eq_mul_inv, mul_comm]
          gcongr
          · linarith
          · simp only [S_triv, Finset.mem_filter, Finset.mem_image] at hs
            obtain ⟨⟨m, _, rfl⟩, _, _⟩ := hs
            simp only [add_re, sub_re, ofReal_re, natCast_re, one_re]
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      _ = C_triv * x ^ (k - 1) := (Finset.sum_mul ..).symm
  let dom_vert : ℝ → ℝ :=
    fun y ↦ (2 * C_vert * Real.log (|a - k| + |y| + 3)) / (|y| ^ 2 + 1)
  have hdom_vert_int : Integrable dom_vert := by
    have hcont : Continuous dom_vert :=
      (continuous_const.mul (((continuous_const.add continuous_abs).add continuous_const).log
        fun y ↦ by change |a - k| + |y| + 3 ≠ 0; linarith [abs_nonneg (a - k), abs_nonneg y])).div
        ((continuous_abs.pow 2).add continuous_const) fun y ↦ by positivity
    let C_tail : ℝ := 2 * C_vert * (Real.log (|a - k| + 4) + 2)
    have hC_tail_nn : 0 ≤ C_tail := by
      have : 0 ≤ Real.log (|a - k| + 4) := Real.log_nonneg (by linarith [abs_nonneg (a - k)])
      dsimp [C_tail]; positivity
    have htail : IntegrableOn dom_vert (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
        C_tail).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := by linarith
      have hlog_nn : 0 ≤ Real.log (|a - k| + |y| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg (a - k), abs_nonneg y])
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity) hlog_nn) (by positivity))]
      have hlog_le : Real.log (|a - k| + |y| + 3) ≤
          (Real.log (|a - k| + 4) + 2) * y ^ (1 / 2 : ℝ) := by
        rw [abs_of_pos hy0]
        have h2 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
          have hl := Real.log_le_self (Real.rpow_nonneg hy0.le (1 / 2 : ℝ))
          rw [Real.log_rpow hy0] at hl; linarith
        have hy12 : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy.le (by norm_num)
        calc Real.log (|a - k| + y + 3)
            ≤ Real.log ((|a - k| + 4) * y) :=
              Real.log_le_log (by positivity) (by nlinarith [abs_nonneg (a - k)])
          _ = Real.log (|a - k| + 4) + Real.log y := Real.log_mul (by positivity) hy0.ne'
          _ ≤ Real.log (|a - k| + 4) * y ^ (1 / 2 : ℝ) + 2 * y ^ (1 / 2 : ℝ) := by
              nlinarith [hy12, h2,
                Real.log_nonneg (by linarith [abs_nonneg (a - k)] : (1 : ℝ) ≤ |a - k| + 4)]
          _ = (Real.log (|a - k| + 4) + 2) * y ^ (1 / 2 : ℝ) := by ring
      have hden : y ^ 2 ≤ |y| ^ 2 + 1 := by rw [abs_of_pos hy0]; linarith
      have hrpow_eq : y ^ (1 / 2 : ℝ) / y ^ 2 = y ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_two y, ← Real.rpow_sub hy0]; norm_num
      calc dom_vert y
          ≤ (C_tail * y ^ (1 / 2 : ℝ)) / (|y| ^ 2 + 1) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc 2 * C_vert * Real.log (|a - k| + |y| + 3)
                ≤ 2 * C_vert * ((Real.log (|a - k| + 4) + 2) * y ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_le (by positivity)
              _ = C_tail * y ^ (1 / 2 : ℝ) := by dsimp [C_tail]; ring
        _ ≤ (C_tail * y ^ (1 / 2 : ℝ)) / y ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = C_tail * y ^ (-3 / 2 : ℝ) := by rw [mul_div_assoc, hrpow_eq]
    have hIoi : IntegrableOn dom_vert (Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union htail
    have hIic : IntegrableOn dom_vert (Iic 0) := by
      have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
      have h1 : IntegrableOn (fun y ↦ dom_vert (-y)) (Iio 0) := by
        rw [← hpre]; exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
      exact (h1.congr_fun (fun y _ ↦ by simp [dom_vert]) measurableSet_Iio).congr_set_ae
        MeasureTheory.Iio_ae_eq_Iic.symm
    simpa [Set.Iic_union_Ioi] using hIic.union hIoi
  let C_left_int : ℝ := ∫ y : ℝ, dom_vert y
  have hC_left_nn : 0 ≤ C_left_int := integral_nonneg fun y ↦ by
    have : 0 ≤ Real.log (|a - k| + |y| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg (a - k), abs_nonneg y])
    dsimp [dom_vert]; positivity
  have hC_triv_nn : 0 ≤ C_triv := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * C_left_int + C_triv) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx1_gt : 1 < x := by linarith
  choose T' hT'_mem hno_zero hhor_bd using
    fun n : ℕ ↦ hC_hor ((n : ℝ) + 10) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hT'_tendsto : Tendsto T' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hT'_mem n).1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrect_id : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-T' n)..T' n, psiPowIntegrand k x ((c : ℂ) + (y : ℂ) * I)) =
        ((x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2)) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T' n),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
              ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)) +
          TauCeti.Contour.residue (psiPowIntegrand k x) 0 +
          TauCeti.Contour.residue (psiPowIntegrand k x) (-1) +
          ∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + (T' n : ℂ) * I)) -
           (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((-T' n : ℝ) : ℂ) * I)) +
           I * (∫ y in (-T' n)..T' n, psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I))) := by
    intro n
    have hTn_ge : 10 ≤ T' n := by linarith [(hT'_mem n).1, Nat.cast_nonneg (α := ℝ) n]
    let z_bl : ℂ := (a : ℂ) + ((-T' n : ℝ) : ℂ) * I
    let w_tr : ℂ := (c : ℂ) + (T' n : ℂ) * I
    have hz_re : z_bl.re = a := by simp [z_bl]
    have hz_im : z_bl.im = -T' n := by simp [z_bl]
    have hw_re : w_tr.re = c := by simp [w_tr]
    have hw_im : w_tr.im = T' n := by simp [w_tr]
    let U : Set ℂ := Set.Ioo (a - 1) (c + 1) ×ℂ Set.Ioo (-(T' n + 1)) (T' n + 1)
    have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm,
        Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
        Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
      rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
      exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
        ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
    let S_zeros : Finset ℂ :=
      (RiemannZeta.zetaZerosInBox (-1) (T' n + 1)).image (fun ρ ↦ ρ + (k : ℂ))
    let S_all : Finset ℂ := insert 0 (insert (-1) (insert ((k : ℂ) + 1) (S_triv ∪ S_zeros)))
    have hzero_im_ne : ∀ {ρ : ℂ}, riemannZeta ρ = 0 → -1 ≤ ρ.re → ρ.re ≤ 1 → ρ.im ≠ 0 := by
      intro ρ hζ hlo hhi
      have hgt0 : 0 < ρ.re := by
        by_contra hle; push Not at hle
        exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) hle hζ
      have hlt1 : ρ.re < 1 := by
        by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge hζ
      obtain ⟨i, hi⟩ := exists_zetaZeroIdx_of_riemannZeta_eq_zero hζ ⟨hgt0, hlt1⟩
      rw [← hi]; exact (Complex.zetaZeroVal_mem_criticalStrip i).2.2
    have hF_diff : DifferentiableOn ℂ (psiPowIntegrand k x) (U \ (S_all : Set ℂ)) := by
      intro s ⟨hsU, hsS⟩
      rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
      have hs0 : s ≠ 0 := fun h ↦
        hsS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
      have hs1 : s ≠ -1 := fun h ↦ hsS (Finset.mem_coe.mpr (by
        rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hsk1 : s - (k : ℂ) ≠ 1 := fun h ↦ hsS (Finset.mem_coe.mpr (by
        rw [show s = (k : ℂ) + 1 by linear_combination h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hζs : riemannZeta (s - (k : ℂ)) ≠ 0 := by
        by_cases hre_le : (s - (k : ℂ)).re ≤ 0
        · refine riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul hre_le fun m hm ↦ ?_
          have hsm : s = (k : ℂ) - ((2 * (m + 1) : ℕ) : ℂ) := by
            push_cast at hm ⊢; linear_combination hm
          by_cases hmM : m < M
          · apply hsS; refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))))
            simp only [S_triv, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
            exact ⟨⟨m, hmM, hsm.symm⟩, hs0, hs1⟩
          · have hre_s := congrArg Complex.re hsm
            simp only [sub_re, ofReal_re, natCast_re] at hre_s; push_cast at hre_s
            have hm_ge : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
            dsimp [a] at hsU; linarith [hsU.1.1, hre_s]
        · push Not at hre_le
          by_cases hre_ge1 : 1 ≤ (s - (k : ℂ)).re
          · exact riemannZeta_ne_zero_of_one_le_re hre_ge1
          · push Not at hre_ge1; intro h0; apply hsS
            refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))))
            simp only [S_zeros, Finset.mem_image]
            refine ⟨s - (k : ℂ), RiemannZeta.mem_zetaZerosInBox.mpr
              ⟨h0, by linarith, hre_ge1.le, abs_le.mpr ⟨by simpa using hsU.2.1.le,
                by simpa using hsU.2.2.le⟩⟩, by ring⟩
      have hlog_an := AnalyticAt.logDeriv
        (analyticOn_riemannZeta _ hsk1) hζs
      exact (((hlog_an.differentiableAt.comp s
          (differentiable_id.sub_const (k : ℂ)).differentiableAt).neg.mul
        (((differentiable_id.add_const (1 : ℂ)).const_cpow
          (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s)).div
        (differentiable_id.mul (differentiable_id.add_const (1 : ℂ))).differentiableAt
        (mul_ne_zero hs0 fun h ↦ hs1 (eq_neg_of_add_eq_zero_left h))).differentiableWithinAt
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
      intro s hs hmem
      rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
        Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
      simp only [S_all, S_triv, S_zeros, Finset.mem_coe, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, Finset.mem_image, Finset.mem_range,
        RiemannZeta.mem_zetaZerosInBox] at hmem
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      dsimp only [c] at hs
      rcases hmem with rfl | rfl | rfl | ⟨⟨m, _, rfl⟩, _, _⟩ | ⟨ρ, ⟨hζ, hlo, hhi, _⟩, rfl⟩
      · simp only [zero_re, zero_im] at hs; rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      · simp only [neg_re, one_re, neg_im, one_im, neg_zero] at hs
        rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      · simp only [add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero] at hs
        rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      · simp only [sub_re, ofReal_re, natCast_re, sub_im, ofReal_im, natCast_im, sub_zero] at hs
        rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩
        · linarith
        · linarith
        · exact ha_ne_triv m h.symm
        · linarith [Nat.cast_nonneg (α := ℝ) m]
      · have hre_strip : 0 < ρ.re ∧ ρ.re < 1 :=
          ⟨by by_contra h; push Not at h
              exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ,
            by by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ⟩
        have him_ne : |ρ.im| ≠ T' n := by
          intro heq
          obtain ⟨i, hi⟩ := exists_zetaZeroIdx_of_riemannZeta_eq_zero hζ hre_strip
          rcases abs_cases ρ.im with ⟨hp, _⟩ | ⟨hn, _⟩
          · exact hno_zero n i (by rw [hi, ← hp, heq])
          · have him' : ρ.im = -T' n := by linarith
            exact hno_zero n (Complex.zetaZeroConj i) (by simp [hi, him'])
        simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at hs
        rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩
        · exact him_ne (by rw [h, abs_neg, abs_of_pos (by linarith)])
        · exact him_ne (by rw [h, abs_of_pos (by linarith)])
        · linarith
        · linarith
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
      (fun s _ _ ↦ meromorphicAt_psiPowIntegrand hx_pos s)
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hw_in : ∀ s : ℂ, a < s.re → s.re < c → -T' n < s.im → s.im < T' n →
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s = 1 :=
      fun s h1 h2 h3 h4 ↦ TauCeti.Contour.windingNumber_rectBoundary_eq_one
        (by rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    have h0_not : (0 : ℂ) ∉ insert (-1 : ℂ) (insert ((k : ℂ) + 1) (S_triv ∪ S_zeros)) := by
      simp only [S_triv, S_zeros, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, RiemannZeta.mem_zetaZerosInBox]
      rintro (h | h | ⟨_, h0, _⟩ | ⟨ρ, ⟨hζ, hlo, hhi, _⟩, hρ⟩)
      · norm_num at h
      · have := congrArg Complex.re h; simp at this; linarith
      · exact h0 rfl
      · have him : ρ.im = 0 := by simpa using congrArg Complex.im hρ
        exact hzero_im_ne hζ hlo hhi him
    have h1_not : (-1 : ℂ) ∉ insert ((k : ℂ) + 1) (S_triv ∪ S_zeros) := by
      simp only [S_triv, S_zeros, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, RiemannZeta.mem_zetaZerosInBox]
      rintro (h | ⟨_, _, h1⟩ | ⟨ρ, ⟨hζ, hlo, hhi, _⟩, hρ⟩)
      · have := congrArg Complex.re h; simp at this; linarith
      · exact h1 rfl
      · have him : ρ.im = 0 := by simpa using congrArg Complex.im hρ
        exact hzero_im_ne hζ hlo hhi him
    have hk1_not : ((k : ℂ) + 1) ∉ S_triv ∪ S_zeros := by
      simp only [S_triv, S_zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        RiemannZeta.mem_zetaZerosInBox]
      rintro (⟨⟨m, _, hm⟩, _, _⟩ | ⟨ρ, ⟨hζ, hlo, hhi, _⟩, hρ⟩)
      · have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      · have him : ρ.im = 0 := by simpa using congrArg Complex.im hρ
        exact hzero_im_ne hζ hlo hhi him
    have hdisj : Disjoint S_triv S_zeros := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [S_triv, Finset.mem_filter, Finset.mem_image] at hs1
      simp only [S_zeros, Finset.mem_image, RiemannZeta.mem_zetaZerosInBox] at hs2
      obtain ⟨⟨m, _, rfl⟩, _, _⟩ := hs1; obtain ⟨ρ, ⟨hζ, hlo, hhi, _⟩, hρ⟩ := hs2
      have him : ρ.im = 0 := by simpa using congrArg Complex.im hρ
      exact hzero_im_ne hζ hlo hhi him
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert hk1_not,
      Finset.sum_union hdisj] at hres
    rw [hw_in 0 (by simp; linarith) (by simp [c]; linarith) (by simp; linarith) (by simp; linarith),
      hw_in (-1) (by simp; linarith) (by simp [c]; linarith)
        (by simp; linarith) (by simp; linarith),
      hw_in ((k : ℂ) + 1) (by simp; linarith) (by simp [c]) (by simp; linarith) (by simp; linarith),
      one_mul, one_mul, one_mul, residue_psiPowIntegrand_pole_one hk hx_pos] at hres
    have hsum_triv : (∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue (psiPowIntegrand k x) s) =
        ∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [S_triv, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hs
      obtain ⟨⟨m, hm, rfl⟩, _, _⟩ := hs
      have hm_le : (m + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ M)
      rw [hw_in _ (by simp [a]; linarith) (by simp [c]; linarith [Nat.cast_nonneg (α := ℝ) m])
        (by simp; linarith) (by simp; linarith), one_mul]
    have hsum_zeros : (∑ s ∈ S_zeros,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue (psiPowIntegrand k x) s) =
        -∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T' n),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
            ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      have hsub : RiemannZeta.zetaZerosInBox 0 (T' n) ⊆
          RiemannZeta.zetaZerosInBox (-1) (T' n + 1) := by
        intro ρ hρ; obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        exact RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨hζ, by linarith, by linarith, him.trans (by linarith)⟩
      rw [← Finset.sum_sdiff hsub]
      have hout : (∑ ρ ∈ RiemannZeta.zetaZerosInBox (-1) (T' n + 1) \
          RiemannZeta.zetaZerosInBox 0 (T' n),
          TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ + (k : ℂ)) *
            TauCeti.Contour.residue (psiPowIntegrand k x) (ρ + (k : ℂ))) = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        rw [Finset.mem_sdiff] at hρ
        obtain ⟨hζ, _, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
        have hgt0 : 0 < ρ.re := by
          by_contra hle; push Not at hle
          exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) hle hζ
        have hnot_in : ρ + (k : ℂ) ∉ Complex.Rectangle z_bl w_tr := fun hrect ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith), Set.mem_Icc,
            Set.mem_Icc] at hrect
          exact hρ.2 (RiemannZeta.mem_zetaZerosInBox.mpr
            ⟨hζ, hgt0.le, hhi, abs_le.mpr ⟨by simpa using hrect.2.1, by simpa using hrect.2.2⟩⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_in, zero_mul]
      rw [hout, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      obtain ⟨i, hi⟩ := exists_zetaZeroIdx_of_riemannZeta_eq_zero hζ
        (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ)
      have him_lt : |ρ.im| < T' n := lt_of_le_of_ne him (by
        rcases abs_cases ρ.im with ⟨hp, _⟩ | ⟨hn, _⟩
        · exact fun heq ↦ hno_zero n i (by rw [hi, ← hp, heq])
        · exact fun heq ↦ by
            have him' : ρ.im = -T' n := by linarith
            exact hno_zero n (Complex.zetaZeroConj i) (by simp [hi, him']))
      rw [hw_in _ (by simp; linarith) (by simp [c]; linarith)
        (by simp; linarith [(abs_lt.mp him_lt).1]) (by simp; linarith [(abs_lt.mp him_lt).2]),
        one_mul, ← hi, Complex.zetaZeroVal_def, residue_psiPowIntegrand_zetaZero hx_pos,
        ← zetaZeroOrder_eq_zetaZeroMult i.1]; ring
    rw [hsum_triv, hsum_zeros] at hres
    have hfront_cont : ContinuousOn (psiPowIntegrand k x)
        (frontier (Complex.Rectangle z_bl w_tr)) :=
      hF_diff.continuousOn.mono fun s hs ↦
        ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
    have hrect_int := Complex.integral_rectBoundary hfront_cont
    rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
    have h2piI_ne : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2piI : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hrect_int, smul_eq_mul, smul_eq_mul] at hres
    have hres' := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hres
    rw [inv_mul_cancel_left₀ h2piI_ne, mul_sub, mul_add, mul_sub,
      ← mul_assoc _ I, h2piI, ← mul_assoc _ I, h2piI] at hres'
    set I_bot := ∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((-T' n : ℝ) : ℂ) * I)
    set I_top := ∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + (T' n : ℂ) * I)
    set I_right := ∫ y in (-T' n)..T' n, psiPowIntegrand k x ((c : ℂ) + (y : ℂ) * I)
    set I_left := ∫ y in (-T' n)..T' n, psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I)
    set P := (x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2))
    set SZ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T' n),
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (k : ℂ) + 1) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))
    set R0 := TauCeti.Contour.residue (psiPowIntegrand k x) 0
    set R1 := TauCeti.Contour.residue (psiPowIntegrand k x) (-1)
    set ST := ∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right =
      P - SZ + R0 + R1 + ST + (2 * (Real.pi : ℂ) * I)⁻¹ * ((I_top - I_bot) + I * I_left)
    rw [mul_add, mul_sub, ← mul_assoc _ I, h2piI]
    generalize (2 * (Real.pi : ℂ) * I)⁻¹ = α at hres' ⊢
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right
        = (α * I_bot - α * I_top + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right -
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left) +
          ((α * I_top - α * I_bot) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left) := by ring
      _ = (R0 + (R1 + (P + (ST + -SZ)))) +
          ((α * I_top - α * I_bot) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left) := by rw [hres']
      _ = P - SZ + R0 + R1 + ST +
          ((α * I_top - α * I_bot) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left) := by ring
  have hhor_lim : Tendsto (fun n : ℕ ↦
      (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + (T' n : ℂ) * I)) -
      (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((-T' n : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ,
        ‖(∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + (T' n : ℂ) * I)) -
         (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((-T' n : ℝ) : ℂ) * I))‖ ≤
        2 * ((c - a) * C_hor * x ^ (c + 1)) * ((Real.log (T' n)) ^ 2 / (T' n) ^ 2) := by
      intro n
      have hTn_pos : 0 < T' n := by linarith [(hT'_mem n).1, Nat.cast_nonneg (α := ℝ) n]
      have hsingle : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
          ‖∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((sgn * T' n : ℝ) : ℂ) * I)‖ ≤
          ((c - a) * C_hor * x ^ (c + 1)) * ((Real.log (T' n)) ^ 2 / (T' n) ^ 2) := by
        intro sgn hsgn
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := C_hor * x ^ (c + 1) * ((Real.log (T' n)) ^ 2 / (T' n) ^ 2))
          fun σ hσ ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le (by linarith)] at hσ
          set s : ℂ := (σ : ℂ) + ((sgn * T' n : ℝ) : ℂ) * I
          have hlog_bd : ‖-logDeriv riemannZeta (s - (k : ℂ))‖ ≤ C_hor * (Real.log (T' n)) ^ 2 := by
            rcases hsgn with rfl | rfl
            · simpa [s] using hhor_bd n σ ⟨hσ.1.le, hσ.2⟩
            · have heq_conj : s - (k : ℂ) = conj (((σ - k : ℝ) : ℂ) + (T' n : ℂ) * I) := by
                simp [s, Complex.conj_ofReal]; ring
              rw [heq_conj, norm_neg_logDeriv_riemannZeta_conj (fun h ↦ by
                have := congrArg Complex.im h; simp at this; linarith),
                show ((σ - k : ℝ) : ℂ) + (T' n : ℂ) * I = (σ : ℂ) + (T' n : ℂ) * I - (k : ℂ) by
                  push_cast; ring]
              exact hhor_bd n σ ⟨hσ.1.le, hσ.2⟩
          have hpow_bd : ‖(x : ℂ) ^ (s + 1)‖ ≤ x ^ (c + 1) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact Real.rpow_le_rpow_of_exponent_le hx1_gt.le (by simp [s]; linarith [hσ.2])
          have hden_ge : (T' n) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
            have h1 : T' n ≤ ‖s‖ := by
              have h := Complex.abs_im_le_norm s
              simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
                mul_zero, add_zero, zero_add] at h
              dsimp only [s]; rcases hsgn with rfl | rfl <;>
                simp only [one_mul, neg_mul, abs_neg, abs_of_pos hTn_pos] at h ⊢ <;> exact h
            have h2 : T' n ≤ ‖s + 1‖ := by
              have h := Complex.abs_im_le_norm (s + 1)
              simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
                mul_zero, add_zero, zero_add, one_im] at h
              dsimp only [s]; rcases hsgn with rfl | rfl <;>
                simp only [one_mul, neg_mul, abs_neg, abs_of_pos hTn_pos] at h ⊢ <;> exact h
            nlinarith [hTn_pos]
          simp only [psiPowIntegrand, norm_div, norm_mul]
          calc ‖-logDeriv riemannZeta (s - (k : ℂ))‖ * ‖(x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
              ≤ (C_hor * (Real.log (T' n)) ^ 2) * x ^ (c + 1) / (T' n) ^ 2 :=
                div_le_div₀ (by positivity) (mul_le_mul hlog_bd hpow_bd (norm_nonneg _)
                  (by positivity)) (sq_pos_of_pos hTn_pos) hden_ge
            _ = C_hor * x ^ (c + 1) * ((Real.log (T' n)) ^ 2 / (T' n) ^ 2) := by ring
        · rw [abs_of_pos (by linarith : 0 < c - a)]; ring_nf; exact le_rfl
      have htop := hsingle 1 (Or.inl rfl); have hbot := hsingle (-1) (Or.inr rfl)
      simp only [one_mul, neg_mul] at htop hbot; exact (norm_sub_le _ _).trans (by linarith)
    have hlog_lim : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 2) atTop (𝓝 0) := by
      simpa [Real.rpow_two] using
        (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (by simpa using (hlog_lim.comp hT'_tendsto).const_mul (2 * ((c - a) * C_hor * x ^ (c + 1)))))
  have hleft_bd : ∀ n : ℕ, ‖∫ y in (-T' n)..T' n, psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I)‖ ≤
      C_left_int * x ^ (k - 1) := by
    intro n
    have hTn_nn : 0 ≤ T' n := by linarith [(hT'_mem n).1, Nat.cast_nonneg (α := ℝ) n]
    have hpt : ∀ y : ℝ, ‖psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I)‖ ≤
        dom_vert y * x ^ (k - 1) := by
      intro y
      set s : ℂ := (a : ℂ) + (y : ℂ) * I
      have hs_sub : s - (k : ℂ) = ((a - k : ℝ) : ℂ) + (y : ℂ) * I := by simp [s]; ring
      have ha_sub_k_ne_r : ∀ m : ℕ, a - k ≠ -2 * ((m : ℝ) + 1) := fun m h ↦
        ha_sub_k_ne m (by
          have h1 : ((a - k : ℝ) : ℂ) = ((-2 * ((m : ℝ) + 1) : ℝ) : ℂ) := congrArg _ h
          push_cast at h1; exact h1)
      have hlog := hC_vert (by linarith [ha_sub_k_eq, hM2]) ha_sub_k_ne_r ha_sub_k_cos y
      rw [← hs_sub] at hlog
      have hpow : ‖(x : ℂ) ^ (s + 1)‖ ≤ x ^ (k - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1_gt.le (by simp [s]; linarith)
      have hden : |y| ^ 2 + 1 ≤ 2 * (‖s‖ * ‖s + 1‖) := by
        have him1 : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
        have him2 : |y| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
        have hre1 : 1 ≤ ‖s‖ := by
          have : -a ≤ ‖s‖ := by
            simpa [s, abs_of_neg (by linarith : a < 0)] using Complex.abs_re_le_norm s
          linarith
        have hre2 : 1 ≤ ‖s + 1‖ := by
          have : -(a + 1) ≤ ‖s + 1‖ := by
            simpa [s, abs_of_neg (by linarith : a + 1 < 0)] using Complex.abs_re_le_norm (s + 1)
          linarith
        have hy2 : |y| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          rw [sq]; exact mul_le_mul him1 him2 (abs_nonneg y) (by linarith)
        have h1le : 1 ≤ ‖s‖ * ‖s + 1‖ := one_le_mul_of_one_le_of_one_le hre1 hre2
        linarith
      have hlog_nn : 0 ≤ Real.log (|a - k| + |y| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg (a - k), abs_nonneg y])
      have hnum_nn : 0 ≤ C_vert * Real.log (|a - k| + |y| + 3) * x ^ (k - 1) := by positivity
      simp only [psiPowIntegrand, norm_div, norm_mul, dom_vert]
      calc ‖-logDeriv riemannZeta (s - (k : ℂ))‖ * ‖(x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
          ≤ (C_vert * Real.log (|a - k| + |y| + 3)) * x ^ (k - 1) / (‖s‖ * ‖s + 1‖) := by gcongr
        _ ≤ (2 * C_vert * Real.log (|a - k| + |y| + 3)) * x ^ (k - 1) / (|y| ^ 2 + 1) := by
            rw [div_le_div_iff₀ (by linarith [sq_nonneg |y|]) (by positivity)]
            calc C_vert * Real.log (|a - k| + |y| + 3) * x ^ (k - 1) * (|y| ^ 2 + 1)
                ≤ C_vert * Real.log (|a - k| + |y| + 3) * x ^ (k - 1) *
                    (2 * (‖s‖ * ‖s + 1‖)) := mul_le_mul_of_nonneg_left hden hnum_nn
              _ = 2 * C_vert * Real.log (|a - k| + |y| + 3) * x ^ (k - 1) *
                    (‖s‖ * ‖s + 1‖) := by ring
        _ = (2 * C_vert * Real.log (|a - k| + |y| + 3)) / (|y| ^ 2 + 1) * x ^ (k - 1) := by ring
    calc ‖∫ y in (-T' n)..T' n, psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y in (-T' n)..T' n, dom_vert y * x ^ (k - 1) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith) (.of_forall fun y _ ↦ hpt y)
            ((hdom_vert_int.mul_const (x ^ (k - 1))).integrableOn.intervalIntegrable)
      _ = (∫ y in (-T' n)..T' n, dom_vert y) * x ^ (k - 1) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ C_left_int * x ^ (k - 1) := by
          gcongr; rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral hdom_vert_int (.of_forall fun y ↦ by
            have : 0 ≤ Real.log (|a - k| + |y| + 3) :=
              Real.log_nonneg (by linarith [abs_nonneg (a - k), abs_nonneg y])
            dsimp [dom_vert]; positivity)
  have hzero_lim := tendsto_zetaZerosInBox_sum_re hRH k x c₀ hc₀_pos hc₀_im hsum_sq hx T'
    fun n ↦ by linarith [(hT'_mem n).1]
  have hperron' : Tendsto (fun n : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y in (-T' n)..T' n, psiPowIntegrand k x ((c : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ)) := by
    refine ((lemma2_perron_integral_psiPow hk hc_gt hx_pos).comp hT'_tendsto).congr fun n ↦ ?_
    simp only [Function.comp_apply, psiPowIntegrand, neg_mul, neg_div,
      intervalIntegral.integral_neg, mul_neg]
  have h2piI_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  let H_n : ℕ → ℂ := fun n ↦
    (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + (T' n : ℂ) * I)) -
    (∫ σ in a..c, psiPowIntegrand k x ((σ : ℂ) + ((-T' n : ℝ) : ℂ) * I))
  let V_n : ℕ → ℂ := fun n ↦ ∫ y in (-T' n)..T' n, psiPowIntegrand k x ((a : ℂ) + (y : ℂ) * I)
  let err_n : ℕ → ℂ := fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * (H_n n + I * V_n n) +
    ∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s
  let L : ℂ := ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ) -
    ((x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2)) -
      (((∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) * (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) :
          ℝ) : ℂ) + TauCeti.Contour.residue (psiPowIntegrand k x) 0 +
      TauCeti.Contour.residue (psiPowIntegrand k x) (-1))
  have herr_lim : Tendsto err_n atTop (𝓝 L) := by
    refine (hperron'.sub (((tendsto_const_nhds.sub hzero_lim).add tendsto_const_nhds).add
      tendsto_const_nhds)).congr fun n ↦ ?_
    dsimp only [err_n, H_n, V_n]; rw [hrect_id n]; ring
  have herr_bd : ∀ n : ℕ, ‖err_n n‖ ≤ (2 * Real.pi)⁻¹ * ‖H_n n‖ +
      ((2 * Real.pi)⁻¹ * C_left_int + C_triv) * x ^ (k - 1) := fun n ↦ by
    have h1 := norm_add_le ((2 * (Real.pi : ℂ) * I)⁻¹ * (H_n n + I * V_n n))
      (∑ s ∈ S_triv, TauCeti.Contour.residue (psiPowIntegrand k x) s)
    have h2 := norm_add_le (H_n n) (I * V_n n)
    rw [norm_mul, h2piI_norm] at h1; rw [norm_mul, Complex.norm_I, one_mul] at h2
    calc ‖err_n n‖ ≤ (2 * Real.pi)⁻¹ * (‖H_n n‖ + C_left_int * x ^ (k - 1)) +
            C_triv * x ^ (k - 1) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left
            (h2.trans (add_le_add_right (hleft_bd n) _)) (by positivity)) (htriv_sum_bd x hx))
      _ = (2 * Real.pi)⁻¹ * ‖H_n n‖ +
            ((2 * Real.pi)⁻¹ * C_left_int + C_triv) * x ^ (k - 1) := by ring
  have hconst_lim : Tendsto (fun _ : ℕ ↦ ((2 * Real.pi)⁻¹ * C_left_int + C_triv) * x ^ (k - 1))
      atTop (𝓝 (((2 * Real.pi)⁻¹ * C_left_int + C_triv) * x ^ (k - 1))) := tendsto_const_nhds
  have hL_norm : ‖L‖ ≤ ((2 * Real.pi)⁻¹ * C_left_int + C_triv) * x ^ (k - 1) :=
    le_of_tendsto_of_tendsto' herr_lim.norm (by simpa only [norm_zero, mul_zero, zero_add] using
      (hhor_lim.norm.const_mul (2 * Real.pi)⁻¹).add hconst_lim) herr_bd
  have hL_re : L.re = (∫ t in (2 : ℝ)..x, psiPow k t) - (x ^ (k + 2) / ((k + 1) * (k + 2)) -
      (∑' i : Complex.UpperHalfZetaZeroIdx, 2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
        ((Complex.zetaZeroVal i.1 + (k : ℂ)) * (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
      residueTerm k x) := by
    have hpow_re : ((x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2))).re =
        x ^ (k + 2) / ((k + 1) * (k + 2)) := by
      rw [show (x : ℂ) ^ ((k : ℂ) + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2)) =
          ((x ^ (k + 2) / ((k + 1) * (k + 2)) : ℝ) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hx_pos.le,
          Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one]]
      exact Complex.ofReal_re _
    dsimp only [L, residueTerm]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hpow_re, add_assoc]; rfl
  rw [← hL_re, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (Complex.abs_re_le_norm L).trans hL_norm

end
end Papers.arxiv_2209_12845
