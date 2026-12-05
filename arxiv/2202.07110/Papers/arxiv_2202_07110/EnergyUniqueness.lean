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

public import Papers.arxiv_2202_07110.FracEstimates

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# $H^{s-1}$ Energy Estimates, Uniqueness, and Constant Solutions for arXiv:2202.07110

This module proves (under standard Lean axioms):
1. Spectral formulation of the nonlocal equation `(6.0.5)` inside `RealFracSobolev (Fin 1) (s - 1)`
   for any supercritical Sobolev index `3 / 2 < s`.
2. Time-reversal invariance (`IsNonlocalSolutionOn.reflect`, `IsStrongSolutionOn.reflect`) and
   local Lipschitz energy bounds in $H^{s-1}(\mathbb{S})$ via `FracEstimates`.
3. Forward and backward uniqueness (`eq_on_of_isNonlocalSolutionOn_eq_at`,
   `eq_on_of_isStrongSolutionOn_eq_at`) and constant-solution persistence
   (`constFrac_isNonlocalSolutionOn`, `eq_zero_of_isNonlocalSolutionOn_eq_zero_at`,
   `eq_const_of_isNonlocalSolutionOn_const_at`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Complex Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Real

/-! ### 1. Spectral Nonlocal Operators in `RealFracSobolev (Fin 1) (s - 1)` -/

section SpectralNonlocal

private def fluxTheta (k : Fin 1 → ℤ) : ℂ :=
  (2 * Real.pi * Complex.I * (k 0 : ℂ)) *
    (((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)

private lemma fluxTheta_herm (k : Fin 1 → ℤ) : fluxTheta (-k) = star (fluxTheta k) := by
  dsimp only [fluxTheta]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq, RCLike.star_def, map_mul, map_ofNat,
    conj_ofReal, conj_I, map_intCast]
  ring

private lemma norm_fluxTheta_le (k : Fin 1 → ℤ) :
    ‖fluxTheta k‖ ≤ torusBracketSq k ^ (-(1 / 2 : ℝ)) := by
  dsimp only [fluxTheta]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  have hden_pos : 0 < 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by positivity
  rw [Real.rpow_neg (torusBracketSq_pos k).le, ← Real.sqrt_eq_rpow, norm_mul,
    norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, Complex.norm_intCast, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hden_pos.le), ← div_eq_mul_inv,
    div_le_iff₀ hden_pos, ← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.2 (torusBracketSq_pos k))]
  have hsq : (2 * Real.pi * |(k 0 : ℝ)| * Real.sqrt (torusBracketSq k)) ^ 2 ≤
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (torusBracketSq_pos k).le, mul_pow, mul_pow, sq_abs,
      torusBracketSq_apply, Fin.sum_univ_one]
    have hx : 0 ≤ (k 0 : ℝ) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ((2 * Real.pi) ^ 2 * (k 0 : ℝ) ^ 2),
      mul_le_mul_of_nonneg_right h2pi hx, mul_le_mul_of_nonneg_right h2pi (mul_nonneg hx hx)]
  nlinarith [show 0 ≤ 2 * Real.pi * |(k 0 : ℝ)| * Real.sqrt (torusBracketSq k) by positivity]

private lemma norm_fluxTheta_le_one (k : Fin 1 → ℤ) :
    ‖fluxTheta k‖ ≤ 1 * torusBracketSq k ^ ((0 : ℝ) / 2) := by
  refine (norm_fluxTheta_le k).trans ?_
  rw [zero_div, Real.rpow_zero, one_mul]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_torusBracketSq k) (by norm_num)

private def remTheta (k : Fin 1 → ℤ) : ℂ :=
  (((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)

private lemma remTheta_herm (k : Fin 1 → ℤ) : remTheta (-k) = star (remTheta k) := by
  dsimp only [remTheta]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq, RCLike.star_def, conj_ofReal]

private lemma norm_remTheta_le (k : Fin 1 → ℤ) :
    ‖remTheta k‖ ≤ torusBracketSq k ^ (-(1 / 2 : ℝ)) := by
  dsimp only [remTheta]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  have hden_pos : 0 < 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hden_pos.le)]
  have h1 : (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ ≤ torusBracketSq k ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    refine inv_anti₀ (torusBracketSq_pos k) ?_
    rw [torusBracketSq_apply, Fin.sum_univ_one]
    nlinarith [sq_nonneg (k 0 : ℝ)]
  exact h1.trans (torusBracketSq_rpow_le_rpow (by norm_num) k)

private lemma norm_remTheta_le_one (k : Fin 1 → ℤ) :
    ‖remTheta k‖ ≤ 1 * torusBracketSq k ^ ((0 : ℝ) / 2) := by
  refine (norm_remTheta_le k).trans ?_
  rw [zero_div, Real.rpow_zero, one_mul]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_torusBracketSq k) (by norm_num)

private def fluxMultiplierOp (σ : ℝ) :
    RealFracSobolev (Fin 1) σ →L[ℝ] RealFracSobolev (Fin 1) σ :=
  RealFracSobolev.realMultiplierCLMOfLe le_rfl fluxTheta fluxTheta_herm
    (by simpa only [sub_self] using norm_fluxTheta_le_one)

private def remMultiplierOp (σ : ℝ) :
    RealFracSobolev (Fin 1) σ →L[ℝ] RealFracSobolev (Fin 1) σ :=
  RealFracSobolev.realMultiplierCLMOfLe le_rfl remTheta remTheta_herm
    (by simpa only [sub_self] using norm_remTheta_le_one)

private lemma fluxMultiplierOp_eq_helmholtzInvDerivL (σ : ℝ) (f : RealFracSobolev (Fin 1) σ) :
    fluxMultiplierOp σ f =
      RealFracSobolev.toLower (by linarith : σ ≤ σ + 1)
        (RealFracSobolev.helmholtzInvDerivL σ f) := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [fluxMultiplierOp, RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe,
    RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower,
    RealFracSobolev.mFourierCoeff_helmholtzInvDerivL]
  rfl

private lemma remMultiplierOp_eq_helmholtzInvL (σ : ℝ) (f : RealFracSobolev (Fin 1) σ) :
    remMultiplierOp σ f =
      RealFracSobolev.toLower (by linarith : σ ≤ σ + 2) (RealFracSobolev.helmholtzInvL σ f) := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [remMultiplierOp, RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe,
    RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower,
    RealFracSobolev.mFourierCoeff_helmholtzInvL]
  rfl

private lemma fracEval_fluxMultiplierOp {σ : ℝ} (hσ : 1 / 2 < σ)
    (f : RealFracSobolev (Fin 1) σ) (x : ℝ) :
    fracEval σ (fluxMultiplierOp σ f) x = Fourier.unitHelmholtzDerivConv (fracEval σ f) x := by
  rw [fluxMultiplierOp_eq_helmholtzInvDerivL, fracEval_toLower, fracEval_helmholtzInvDerivL hσ]

private lemma fracEval_remMultiplierOp {σ : ℝ} (hσ : 1 / 2 < σ)
    (f : RealFracSobolev (Fin 1) σ) (x : ℝ) :
    fracEval σ (remMultiplierOp σ f) x = Fourier.unitHelmholtzConv (fracEval σ f) x := by
  rw [remMultiplierOp_eq_helmholtzInvL, fracEval_toLower, fracEval_helmholtzInvL hσ]

private def nonlocalDensityFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : RealFracSobolev (Fin 1) (s - 1) :=
  let hs1 : 1 / 2 < s - 1 := by linarith
  let u₀ := RealFracSobolev.toLower (by linarith : s - 1 ≤ s) u
  let uₓ := fracDeriv hs u
  ((3 * (p : ℝ) * c - b) / 2) •
      fracMul hs1 (fracMulPow hs1 u₀ (p - 1)) (fracMul hs1 uₓ uₓ) +
    (b / ((p : ℝ) + 1)) • fracMulPow hs1 u₀ (p + 1)

private def nonlocalRemDensityFrac {s : ℝ} (p : ℕ) (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : RealFracSobolev (Fin 1) (s - 1) :=
  let hs1 : 1 / 2 < s - 1 := by linarith
  let u₀ := RealFracSobolev.toLower (by linarith : s - 1 ≤ s) u
  let uₓ := fracDeriv hs u
  fracMul hs1 (fracMulPow hs1 u₀ (p - 2)) (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ))

/-- Spectral $H^{s-1}(\mathbb{S})$ representation of the nonlocal flux `nonlocalFlux`
`(6.0.2)` (`template.tex:516`). -/
def nonlocalFluxFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : RealFracSobolev (Fin 1) (s - 1) :=
  fluxMultiplierOp (s - 1) (nonlocalDensityFrac b c p hs u)

/-- Spectral $H^{s-1}(\mathbb{S})$ representation of the nonlocal remainder `nonlocalRemainder`
in `(6.0.5)` (`template.tex:579`). -/
def nonlocalRemainderFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) : RealFracSobolev (Fin 1) (s - 1) :=
  if p ≤ 1 then 0
  else (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
    remMultiplierOp (s - 1) (nonlocalRemDensityFrac p hs u)

private lemma fracEval_nonlocalDensityFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval (s - 1) (nonlocalDensityFrac b c p hs u) x = nonlocalDensity b c p hs u x := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  rw [nonlocalDensityFrac, fracEval_add hs1, fracEval_smul, fracEval_smul,
    fracEval_fracMul, fracEval_fracMulPow, fracEval_fracMul, fracEval_fracMulPow,
    fracEval_toLower, nonlocalDensity_apply]
  ring

/-- Pointwise evaluation of `nonlocalFluxFrac` equals `nonlocalFlux`. -/
theorem fracEval_nonlocalFluxFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval (s - 1) (nonlocalFluxFrac b c p hs u) x = nonlocalFlux b c p hs u x := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  rw [nonlocalFluxFrac, fracEval_fluxMultiplierOp hs1, nonlocalFlux_apply]
  congr 1
  exact funext (fracEval_nonlocalDensityFrac b c p hs u)

/-- Pointwise evaluation of `nonlocalRemainderFrac` equals `nonlocalRemainder`. -/
theorem fracEval_nonlocalRemainderFrac (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    fracEval (s - 1) (nonlocalRemainderFrac b c p hs u) x = nonlocalRemainder b c p hs u x := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  rw [nonlocalRemainderFrac, nonlocalRemainder_apply]
  split_ifs
  · exact fracEval_zero (s - 1) x
  · rw [fracEval_smul, fracEval_remMultiplierOp hs1]
    congr 2
    ext y
    rw [nonlocalRemDensityFrac, fracEval_fracMul, fracEval_fracMulPow, fracEval_fracMul,
      fracEval_fracMul, fracEval_toLower]
    ring

/-- Algebraic identity expressing a pointwise nonlocal `(6.0.5)` time derivative `ut` directly
inside `RealFracSobolev (Fin 1) (s - 1)`. -/
theorem nonlocal_eq_in_sobolev {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {ut : RealFracSobolev (Fin 1) (s - 1)} {u : RealFracSobolev (Fin 1) s}
    (hpde : ∀ x : ℝ,
      fracEval (s - 1) ut x +
        c * (fracEval s u x) ^ p * fracEval (s - 1) (fracDeriv hs u) x =
        -nonlocalFlux b c p hs u x - nonlocalRemainder b c p hs u x) :
    ut = -(c • fracMul (by linarith : 1 / 2 < s - 1)
        (fracMulPow (by linarith : 1 / 2 < s - 1)
          (RealFracSobolev.toLower (by linarith : s - 1 ≤ s) u) p)
        (fracDeriv hs u)) -
      nonlocalFluxFrac b c p hs u - nonlocalRemainderFrac b c p hs u := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  refine fracEval_injective hs1 (funext fun x ↦ ?_)
  rw [fracEval_sub hs1, fracEval_sub hs1, fracEval_neg, fracEval_smul, fracEval_fracMul,
    fracEval_fracMulPow, fracEval_toLower, fracEval_nonlocalFluxFrac,
    fracEval_nonlocalRemainderFrac]
  linarith [hpde x]

end SpectralNonlocal

/-! ### 2. Time-Reversal Invariance and $H^{s-1}$ Local Lipschitz Estimate -/

section ReflectionAndEstimates

/-- Time-reversal invariance of `IsNonlocalSolutionOn` around `t₀`: `τ ↦ u (t₀ - τ)` solves
the nonlocal equation `(6.0.5)` with negated parameters `(-b, -c)`. -/
theorem IsNonlocalSolutionOn.reflect {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J J' : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun τ ↦ t₀ - τ) J' J) :
    IsNonlocalSolutionOn (-b) (-c) p hs J' (fun τ ↦ u (t₀ - τ)) := by
  rw [isNonlocalSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hcont, ut, hut_cont, hut_deriv, hpde⟩
  refine ⟨hcont.comp (continuous_const.sub continuous_id).continuousOn hmap,
    fun τ ↦ -ut (t₀ - τ),
    (hut_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg,
    fun τ hτ ↦ ?_, fun τ hτ x ↦ ?_⟩
  · have hlin : HasDerivWithinAt (fun r : ℝ ↦ t₀ - r) (-1) J' τ :=
      (hasDerivWithinAt_id τ J').const_sub t₀
    simpa only [Function.comp_def, neg_one_smul] using
      (hut_deriv (t₀ - τ) (hmap hτ)).scomp τ hlin hmap
  · have hden_frac : nonlocalDensityFrac (-b) (-c) p hs (u (t₀ - τ)) =
        -(nonlocalDensityFrac b c p hs (u (t₀ - τ))) := by
      dsimp only [nonlocalDensityFrac]
      have h1 : (3 * (p : ℝ) * (-c) - (-b)) / 2 = -((3 * (p : ℝ) * c - b) / 2) := by ring
      have h2 : (-b) / ((p : ℝ) + 1) = -(b / ((p : ℝ) + 1)) := by ring
      rw [h1, h2, neg_smul, neg_smul, neg_add]
    have hflux_frac : nonlocalFluxFrac (-b) (-c) p hs (u (t₀ - τ)) =
        -(nonlocalFluxFrac b c p hs (u (t₀ - τ))) := by
      rw [nonlocalFluxFrac, hden_frac, map_neg, nonlocalFluxFrac]
    have hflux : nonlocalFlux (-b) (-c) p hs (u (t₀ - τ)) x =
        -nonlocalFlux b c p hs (u (t₀ - τ)) x := by
      rw [← fracEval_nonlocalFluxFrac, hflux_frac, fracEval_neg, fracEval_nonlocalFluxFrac]
    have hrem : nonlocalRemainder (-b) (-c) p hs (u (t₀ - τ)) x =
        -nonlocalRemainder b c p hs (u (t₀ - τ)) x := by
      rw [nonlocalRemainder_apply, nonlocalRemainder_apply]
      split_ifs <;> ring
    rw [fracEval_neg, hflux, hrem]
    linarith [hpde (t₀ - τ) (hmap hτ) x]

/-- Time-reversal invariance of `IsStrongSolutionOn` around `t₀`: `τ ↦ u (t₀ - τ)` solves
the strong equation `(1.0.1)` with negated parameters `(-b, -c)`. -/
theorem IsStrongSolutionOn.reflect {b c : ℝ} {p : ℕ} {J J' : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun τ ↦ t₀ - τ) J' J) :
    IsStrongSolutionOn (-b) (-c) p J' (fun τ ↦ u (t₀ - τ)) := by
  rw [isStrongSolutionOn_iff_isNonlocalSolutionOn] at hu ⊢
  exact IsNonlocalSolutionOn.reflect hu t₀ hmap

private lemma norm_toLower_eq_of_le {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (h21 : s₂ ≤ s₁)
    (u : RealFracSobolev (Fin 1) s₂) :
    ‖RealFracSobolev.toLower h12 u‖ = ‖u‖ := by
  refine le_antisymm (RealFracSobolev.norm_toLower_le h12 u) ?_
  have hback : RealFracSobolev.toLower h21 (RealFracSobolev.toLower h12 u) = u := by
    rw [RealFracSobolev.toLower_toLower, RealFracSobolev.toLower_refl]
  calc ‖u‖ = ‖RealFracSobolev.toLower h21 (RealFracSobolev.toLower h12 u)‖ := by rw [hback]
    _ ≤ ‖RealFracSobolev.toLower h12 u‖ := RealFracSobolev.norm_toLower_le h21 _

private lemma fracDeriv_eq_derivL {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) :
    fracDeriv hs u =
      RealFracSobolev.derivL (by linarith : 0 ≤ s - 1)
        (RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) u) := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  refine fracEval_injective hs1 (funext fun x ↦ ?_)
  have h1 := hasDerivAt_fracEval hs u x
  have h2 := RealFracSobolev.hasDerivAt_realSobolevRep hs1
    (RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) u) x
  have hfun : fracEval s u = fun t : ℝ ↦
      realSobolevRep (RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) u).val
        (fun _ ↦ (t : UnitAddCircle)) := by
    ext t; simp only [fracEval_apply, RealFracSobolev.val_toLower]
  rw [← hfun] at h2
  simpa only [fracEval_apply] using h1.unique h2

private lemma norm_fracDeriv_le {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev (Fin 1) s) :
    ‖fracDeriv hs u‖ ≤ 2 * Real.pi * ‖u‖ := by
  rw [fracDeriv_eq_derivL hs u]
  refine (RealFracSobolev.norm_derivL_le (by linarith) _).trans ?_
  exact mul_le_mul_of_nonneg_left (RealFracSobolev.norm_toLower_le _ u) (by positivity)

/-- Local Lipschitz $H^{s-1}$ energy estimate for differences of solutions of the nonlocal
equation `(6.0.5)` (`3 / 2 < s`), uniform over balls `‖u‖ ≤ M, ‖v‖ ≤ M` in
`RealFracSobolev (Fin 1) s`. -/
theorem exists_const_nonlocal_diff_inner_le (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ u v : RealFracSobolev (Fin 1) s,
      ∀ ut vt : RealFracSobolev (Fin 1) (s - 1),
        ‖u‖ ≤ M → ‖v‖ ≤ M →
        (∀ x : ℝ, fracEval (s - 1) ut x +
          c * (fracEval s u x) ^ p * fracEval (s - 1) (fracDeriv hs u) x =
          -nonlocalFlux b c p hs u x - nonlocalRemainder b c p hs u x) →
        (∀ x : ℝ, fracEval (s - 1) vt x +
          c * (fracEval s v x) ^ p * fracEval (s - 1) (fracDeriv hs v) x =
          -nonlocalFlux b c p hs v x - nonlocalRemainder b c p hs v x) →
        2 * ⟪RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u - v), ut - vt⟫_ℝ ≤
          K * ‖RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u - v)‖ ^ 2 := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  have hs_up : 1 / 2 < (s - 1) + 1 := by linarith
  obtain ⟨Cₘ, hCₘ, hmul⟩ := exists_const_norm_fracMul_le hs1
  obtain ⟨Cₚ₀, hCₚ₀, hpow_sub_p⟩ := exists_const_norm_fracMulPow_sub_le hs1 p M hM
  obtain ⟨Cₚ₁, hCₚ₁, hpow_sub_pm1⟩ := exists_const_norm_fracMulPow_sub_le hs1 (p - 1) M hM
  obtain ⟨Cₚ₂, hCₚ₂, hpow_sub_pp1⟩ := exists_const_norm_fracMulPow_sub_le hs1 (p + 1) M hM
  obtain ⟨Cₚ₃, hCₚ₃, hpow_sub_pm2⟩ := exists_const_norm_fracMulPow_sub_le hs1 (p - 2) M hM
  obtain ⟨C_up, hC_up, hpow_up⟩ := exists_const_norm_fracMulPow_le hs_up p
  obtain ⟨C_low1, hC_low1, hpow_pm1⟩ := exists_const_norm_fracMulPow_le hs1 (p - 1)
  obtain ⟨C_low2, hC_low2, hpow_pm2⟩ := exists_const_norm_fracMulPow_le hs1 (p - 2)
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_const_abs_inner_fracMul_derivL_le hs1
  obtain ⟨C_reg, hC_reg, hreg⟩ := exists_const_norm_realMultiplierCLMOfLe_fracMul_derivL_le hs1
  let K_conv : ℝ := |c| * (Cₘ * Cₚ₀ * (2 * Real.pi * M) + C_comm * C_up * (1 + M) ^ p)
  let A_bd : ℝ := C_low1 * (1 + M) ^ (p - 1) * (4 * Real.pi * M)
  let K_flux : ℝ :=
    |b / ((p : ℝ) + 1)| * Cₚ₂ +
      |(3 * (p : ℝ) * c - b) / 2| *
        (Cₘ ^ 2 * Cₚ₁ * (2 * Real.pi * M) ^ 2 + C_reg * (Cₘ * A_bd))
  let B_bd : ℝ := C_low2 * (1 + M) ^ (p - 2) * (3 * Cₘ * (2 * Real.pi * M) ^ 2)
  let K_rem : ℝ :=
    |((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2| *
      (Cₘ ^ 3 * Cₚ₃ * (2 * Real.pi * M) ^ 3 + C_reg * (Cₘ * B_bd))
  let K : ℝ := 2 * (K_conv + K_flux + K_rem)
  have hK_nn : 0 ≤ K := by
    dsimp only [K, K_conv, K_flux, K_rem, A_bd, B_bd]
    positivity
  refine ⟨K, hK_nn, fun u v ut vt hu hv hpde_u hpde_v ↦ ?_⟩
  let u₀ := RealFracSobolev.toLower (by linarith : s - 1 ≤ s) u
  let v₀ := RealFracSobolev.toLower (by linarith : s - 1 ≤ s) v
  let wσ := RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u - v)
  let uₓ := fracDeriv hs u
  let vₓ := fracDeriv hs v
  let wₓ := fracDeriv hs (u - v)
  let w' := RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) (u - v)
  let v' := RealFracSobolev.toLower (by linarith : (s - 1) + 1 ≤ s) v
  have hwσ_eq : wσ = RealFracSobolev.toLower (by linarith : s - 1 ≤ (s - 1) + 1) w' := by
    dsimp only [wσ, w']; rw [RealFracSobolev.toLower_toLower]
  have hwₓ_eq : wₓ = RealFracSobolev.derivL (by linarith : 0 ≤ s - 1) w' :=
    fracDeriv_eq_derivL hs (u - v)
  have hwₓ_sub : wₓ = uₓ - vₓ := map_sub (fracDeriv hs) u v
  have hu₀_le : ‖u₀‖ ≤ M := (RealFracSobolev.norm_toLower_le _ u).trans hu
  have hv₀_le : ‖v₀‖ ≤ M := (RealFracSobolev.norm_toLower_le _ v).trans hv
  have hv'_le : ‖v'‖ ≤ M := (RealFracSobolev.norm_toLower_le _ v).trans hv
  have huₓ_le : ‖uₓ‖ ≤ 2 * Real.pi * M :=
    (norm_fracDeriv_le hs u).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hvₓ_le : ‖vₓ‖ ≤ 2 * Real.pi * M :=
    (norm_fracDeriv_le hs v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hut_eq := nonlocal_eq_in_sobolev hpde_u
  have hvt_eq := nonlocal_eq_in_sobolev hpde_v
  have hdiff_eq : ut - vt =
      -(c • (fracMul hs1 (fracMulPow hs1 u₀ p) uₓ - fracMul hs1 (fracMulPow hs1 v₀ p) vₓ)) -
        (nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v) -
        (nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v) := by
    rw [hut_eq, hvt_eq, smul_sub]
    abel
  -- 1. Convective bound
  have hconv_id : fracMul hs1 (fracMulPow hs1 u₀ p) uₓ - fracMul hs1 (fracMulPow hs1 v₀ p) vₓ =
      fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ +
        fracMul hs1 (fracMulPow hs1 v₀ p) wₓ := by
    rw [sub_fracMul hs1, hwₓ_sub, fracMul_sub hs1]; abel
  have hwσ_sub : wσ = u₀ - v₀ := map_sub (RealFracSobolev.toLower _) u v
  have hconv_1 : |⟪wσ, fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ⟫_ℝ| ≤
      Cₘ * Cₚ₀ * (2 * Real.pi * M) * ‖wσ‖ ^ 2 := by
    have hcs :=
      abs_real_inner_le_norm wσ (fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ)
    have h1 := hmul (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ
    have h2 := hpow_sub_p u₀ v₀ hu₀_le hv₀_le
    rw [← hwσ_sub] at h2
    calc |⟪wσ, fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ⟫_ℝ|
        ≤ ‖wσ‖ * ‖fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ‖ := hcs
      _ ≤ ‖wσ‖ * (Cₘ * (Cₚ₀ * ‖wσ‖) * (2 * Real.pi * M)) := by
          gcongr
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCₘ.le)
            huₓ_le (norm_nonneg _) (by positivity))
      _ = Cₘ * Cₚ₀ * (2 * Real.pi * M) * ‖wσ‖ ^ 2 := by ring
  have hconv_2 : |⟪wσ, fracMul hs1 (fracMulPow hs1 v₀ p) wₓ⟫_ℝ| ≤
      C_comm * C_up * (1 + M) ^ p * ‖wσ‖ ^ 2 := by
    have ha_lower : RealFracSobolev.toLower (by linarith : s - 1 ≤ (s - 1) + 1)
        (fracMulPow hs_up v' p) = fracMulPow hs1 v₀ p := by
      rw [toLower_fracMulPow hs1, RealFracSobolev.toLower_toLower]
    have hhc := hcomm (fracMulPow hs_up v' p) w'
    rw [← hwσ_eq, ha_lower, ← hwₓ_eq] at hhc
    have hvp : ‖fracMulPow hs_up v' p‖ ≤ C_up * (1 + M) ^ p :=
      (hpow_up v').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [norm_nonneg v']) (by linarith) p) hC_up.le)
    calc |⟪wσ, fracMul hs1 (fracMulPow hs1 v₀ p) wₓ⟫_ℝ|
        ≤ C_comm * ‖fracMulPow hs_up v' p‖ * ‖wσ‖ ^ 2 := hhc
      _ ≤ C_comm * (C_up * (1 + M) ^ p) * ‖wσ‖ ^ 2 := by gcongr
      _ = C_comm * C_up * (1 + M) ^ p * ‖wσ‖ ^ 2 := by ring
  have hconv_bd :
      |⟪wσ, c • (fracMul hs1 (fracMulPow hs1 u₀ p) uₓ -
          fracMul hs1 (fracMulPow hs1 v₀ p) vₓ)⟫_ℝ| ≤ K_conv * ‖wσ‖ ^ 2 := by
    rw [inner_smul_right, abs_mul, hconv_id, inner_add_right]
    calc |c| * |⟪wσ, fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ⟫_ℝ +
            ⟪wσ, fracMul hs1 (fracMulPow hs1 v₀ p) wₓ⟫_ℝ|
        ≤ |c| * (|⟪wσ, fracMul hs1 (fracMulPow hs1 u₀ p - fracMulPow hs1 v₀ p) uₓ⟫_ℝ| +
            |⟪wσ, fracMul hs1 (fracMulPow hs1 v₀ p) wₓ⟫_ℝ|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg c)
      _ ≤ |c| * (Cₘ * Cₚ₀ * (2 * Real.pi * M) * ‖wσ‖ ^ 2 +
            C_comm * C_up * (1 + M) ^ p * ‖wσ‖ ^ 2) := by gcongr
      _ = K_conv * ‖wσ‖ ^ 2 := by dsimp only [K_conv]; ring
  -- 2. Flux bound
  have hflux_bd :
      |⟪wσ, nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v⟫_ℝ| ≤
        K_flux * ‖wσ‖ ^ 2 := by
    have hsub_op : nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v =
        fluxMultiplierOp (s - 1)
          (nonlocalDensityFrac b c p hs u - nonlocalDensityFrac b c p hs v) :=
      (map_sub (fluxMultiplierOp (s - 1)) _ _).symm
    have hden_split : nonlocalDensityFrac b c p hs u - nonlocalDensityFrac b c p hs v =
        (b / ((p : ℝ) + 1)) • (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1)) +
          ((3 * (p : ℝ) * c - b) / 2) •
            (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
                (fracMul hs1 uₓ uₓ) +
              fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ) := by
      dsimp only [nonlocalDensityFrac]
      have hquad : fracMul hs1 uₓ uₓ - fracMul hs1 vₓ vₓ = fracMul hs1 (uₓ + vₓ) wₓ := by
        rw [add_fracMul hs1, hwₓ_sub, fracMul_sub hs1, fracMul_sub hs1, fracMul_comm hs1 vₓ uₓ]
        abel
      have hterm :
          fracMul hs1 (fracMulPow hs1 u₀ (p - 1)) (fracMul hs1 uₓ uₓ) -
            fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (fracMul hs1 vₓ vₓ) =
          fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
              (fracMul hs1 uₓ uₓ) +
            fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ := by
        rw [sub_fracMul hs1, fracMul_assoc hs1, ← hquad, fracMul_sub hs1]
        abel
      calc (((3 * (p : ℝ) * c - b) / 2) •
              fracMul hs1 (fracMulPow hs1 u₀ (p - 1)) (fracMul hs1 uₓ uₓ) +
            (b / ((p : ℝ) + 1)) • fracMulPow hs1 u₀ (p + 1)) -
            (((3 * (p : ℝ) * c - b) / 2) •
              fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (fracMul hs1 vₓ vₓ) +
            (b / ((p : ℝ) + 1)) • fracMulPow hs1 v₀ (p + 1))
          = (b / ((p : ℝ) + 1)) • (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1)) +
              ((3 * (p : ℝ) * c - b) / 2) •
                (fracMul hs1 (fracMulPow hs1 u₀ (p - 1)) (fracMul hs1 uₓ uₓ) -
                  fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (fracMul hs1 vₓ vₓ)) := by
            rw [smul_sub, smul_sub]; abel
        _ = (b / ((p : ℝ) + 1)) • (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1)) +
              ((3 * (p : ℝ) * c - b) / 2) •
                (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
                    (fracMul hs1 uₓ uₓ) +
                  fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ) := by
            rw [hterm]
    have hnorm_1 :
        ‖fluxMultiplierOp (s - 1) (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1))‖ ≤
          Cₚ₂ * ‖wσ‖ := by
      have h0 := RealFracSobolev.norm_realMultiplierCLMOfLe_le le_rfl fluxTheta fluxTheta_herm
        (by simpa only [sub_self] using norm_fluxTheta_le_one)
        (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1))
      rw [one_mul] at h0
      have h1 := hpow_sub_pp1 u₀ v₀ hu₀_le hv₀_le
      rw [← hwσ_sub] at h1
      exact h0.trans h1
    have hnorm_2a :
        ‖fluxMultiplierOp (s - 1)
            (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
              (fracMul hs1 uₓ uₓ))‖ ≤
          Cₘ ^ 2 * Cₚ₁ * (2 * Real.pi * M) ^ 2 * ‖wσ‖ := by
      have h0 := RealFracSobolev.norm_realMultiplierCLMOfLe_le le_rfl fluxTheta fluxTheta_herm
        (by simpa only [sub_self] using norm_fluxTheta_le_one)
        (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1)) (fracMul hs1 uₓ uₓ))
      rw [one_mul] at h0
      have h1 := hmul (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1)) (fracMul hs1 uₓ uₓ)
      have h2 := hpow_sub_pm1 u₀ v₀ hu₀_le hv₀_le
      rw [← hwσ_sub] at h2
      have h3 : ‖fracMul hs1 uₓ uₓ‖ ≤ Cₘ * (2 * Real.pi * M) ^ 2 := by
        calc ‖fracMul hs1 uₓ uₓ‖ ≤ Cₘ * ‖uₓ‖ * ‖uₓ‖ := hmul uₓ uₓ
          _ ≤ Cₘ * (2 * Real.pi * M) * (2 * Real.pi * M) := by gcongr
          _ = Cₘ * (2 * Real.pi * M) ^ 2 := by ring
      calc ‖fluxMultiplierOp (s - 1) _‖
          ≤ ‖fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
              (fracMul hs1 uₓ uₓ)‖ := h0
        _ ≤ Cₘ * (Cₚ₁ * ‖wσ‖) * (Cₘ * (2 * Real.pi * M) ^ 2) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCₘ.le) h3
              (norm_nonneg _) (by positivity))
        _ = Cₘ ^ 2 * Cₚ₁ * (2 * Real.pi * M) ^ 2 * ‖wσ‖ := by ring
    have hnorm_2b :
        ‖fluxMultiplierOp (s - 1)
            (fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ)‖ ≤
          C_reg * (Cₘ * A_bd) * ‖wσ‖ := by
      let A := fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)
      have hA_le : ‖A‖ ≤ Cₘ * A_bd := by
        have hvp : ‖fracMulPow hs1 v₀ (p - 1)‖ ≤ C_low1 * (1 + M) ^ (p - 1) :=
          (hpow_pm1 v₀).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [norm_nonneg v₀]) (by linarith) (p - 1)) hC_low1.le)
        have huvx : ‖uₓ + vₓ‖ ≤ 4 * Real.pi * M := by
          calc ‖uₓ + vₓ‖ ≤ ‖uₓ‖ + ‖vₓ‖ := norm_add_le _ _
            _ ≤ 2 * Real.pi * M + 2 * Real.pi * M := add_le_add huₓ_le hvₓ_le
            _ = 4 * Real.pi * M := by ring
        calc ‖A‖ ≤ Cₘ * ‖fracMulPow hs1 v₀ (p - 1)‖ * ‖uₓ + vₓ‖ := hmul _ _
          _ ≤ Cₘ * (C_low1 * (1 + M) ^ (p - 1)) * (4 * Real.pi * M) := by gcongr
          _ = Cₘ * A_bd := by dsimp only [A_bd]; ring
      have hrg := hreg fluxTheta fluxTheta_herm norm_fluxTheta_le A w'
      have heq_op : ∀ {C : ℝ}
          (hθ' : ∀ k, ‖fluxTheta k‖ ≤ C * torusBracketSq k ^ (((s - 1) - (s - 1)) / 2)),
          RealFracSobolev.realMultiplierCLMOfLe le_rfl fluxTheta fluxTheta_herm hθ'
            (fracMul hs1 A (RealFracSobolev.derivL (by linarith : 0 ≤ s - 1) w')) =
          fluxMultiplierOp (s - 1) (fracMul hs1 A wₓ) := fun hθ' ↦ by
        refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
        rw [RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe,
          fluxMultiplierOp, RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe, hwₓ_eq]
      rw [heq_op _, ← hwσ_eq] at hrg
      exact hrg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA_le hC_reg.le) (norm_nonneg wσ))
    have hflux_norm : ‖nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v‖ ≤
        K_flux * ‖wσ‖ := by
      rw [hsub_op, hden_split, map_add, map_smul, map_smul, map_add]
      calc ‖(b / ((p : ℝ) + 1)) •
              fluxMultiplierOp (s - 1) (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1)) +
            ((3 * (p : ℝ) * c - b) / 2) •
              (fluxMultiplierOp (s - 1)
                  (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
                    (fracMul hs1 uₓ uₓ)) +
                fluxMultiplierOp (s - 1)
                  (fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ))‖
          ≤ ‖(b / ((p : ℝ) + 1)) •
              fluxMultiplierOp (s - 1) (fracMulPow hs1 u₀ (p + 1) - fracMulPow hs1 v₀ (p + 1))‖ +
            ‖((3 * (p : ℝ) * c - b) / 2) •
              (fluxMultiplierOp (s - 1)
                  (fracMul hs1 (fracMulPow hs1 u₀ (p - 1) - fracMulPow hs1 v₀ (p - 1))
                    (fracMul hs1 uₓ uₓ)) +
                fluxMultiplierOp (s - 1)
                  (fracMul hs1 (fracMul hs1 (fracMulPow hs1 v₀ (p - 1)) (uₓ + vₓ)) wₓ))‖ :=
            norm_add_le _ _
        _ ≤ |b / ((p : ℝ) + 1)| * (Cₚ₂ * ‖wσ‖) +
            |(3 * (p : ℝ) * c - b) / 2| *
              (Cₘ ^ 2 * Cₚ₁ * (2 * Real.pi * M) ^ 2 * ‖wσ‖ + C_reg * (Cₘ * A_bd) * ‖wσ‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
            exact (norm_add_le _ _).trans (add_le_add hnorm_2a hnorm_2b)
        _ = K_flux * ‖wσ‖ := by dsimp only [K_flux]; ring
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hflux_norm (norm_nonneg _)).trans_eq (by ring))
  -- 3. Remainder bound
  have hrem_bd :
      |⟪wσ, nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v⟫_ℝ| ≤
        K_rem * ‖wσ‖ ^ 2 := by
    by_cases hp : p ≤ 1
    · have h0 : nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v = 0 := by
        simp [nonlocalRemainderFrac, hp]
      rw [h0, inner_zero_right, abs_zero]
      exact mul_nonneg (by dsimp only [K_rem, B_bd]; positivity) (sq_nonneg _)
    · have hrem_sub : nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v =
          (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
            remMultiplierOp (s - 1)
              (nonlocalRemDensityFrac p hs u - nonlocalRemDensityFrac p hs v) := by
        simp only [nonlocalRemainderFrac, hp, ↓reduceIte, ← smul_sub,
          ← map_sub (remMultiplierOp (s - 1))]
      have hden_split : nonlocalRemDensityFrac p hs u - nonlocalRemDensityFrac p hs v =
          fracMul hs1 (fracMulPow hs1 u₀ (p - 2) - fracMulPow hs1 v₀ (p - 2))
              (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ)) +
            fracMul hs1
              (fracMul hs1 (fracMulPow hs1 v₀ (p - 2))
                (fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ))
              wₓ := by
        dsimp only [nonlocalRemDensityFrac]
        have hcube : fracMul hs1 uₓ (fracMul hs1 uₓ uₓ) - fracMul hs1 vₓ (fracMul hs1 vₓ vₓ) =
            fracMul hs1 (fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ) wₓ := by
          rw [add_fracMul hs1, add_fracMul hs1, hwₓ_sub, fracMul_sub hs1, fracMul_sub hs1,
            fracMul_sub hs1, fracMul_assoc hs1 uₓ uₓ uₓ,
            fracMul_comm hs1 (fracMul hs1 uₓ vₓ) uₓ,
            fracMul_comm hs1 (fracMul hs1 vₓ vₓ) uₓ, fracMul_assoc hs1 uₓ uₓ vₓ,
            fracMul_assoc hs1 uₓ vₓ vₓ, fracMul_assoc hs1 vₓ vₓ vₓ]
          abel
        rw [sub_fracMul hs1, fracMul_assoc hs1, ← hcube, fracMul_sub hs1]
        abel
      have hnorm_a :
          ‖remMultiplierOp (s - 1)
              (fracMul hs1 (fracMulPow hs1 u₀ (p - 2) - fracMulPow hs1 v₀ (p - 2))
                (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ)))‖ ≤
            Cₘ ^ 3 * Cₚ₃ * (2 * Real.pi * M) ^ 3 * ‖wσ‖ := by
        have h0 := RealFracSobolev.norm_realMultiplierCLMOfLe_le le_rfl remTheta remTheta_herm
          (by simpa only [sub_self] using norm_remTheta_le_one)
          (fracMul hs1 (fracMulPow hs1 u₀ (p - 2) - fracMulPow hs1 v₀ (p - 2))
            (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ)))
        rw [one_mul] at h0
        have h1 := hmul (fracMulPow hs1 u₀ (p - 2) - fracMulPow hs1 v₀ (p - 2))
          (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ))
        have h2 := hpow_sub_pm2 u₀ v₀ hu₀_le hv₀_le
        rw [← hwσ_sub] at h2
        have h3 : ‖fracMul hs1 uₓ (fracMul hs1 uₓ uₓ)‖ ≤ Cₘ ^ 2 * (2 * Real.pi * M) ^ 3 := by
          calc ‖fracMul hs1 uₓ (fracMul hs1 uₓ uₓ)‖
              ≤ Cₘ * ‖uₓ‖ * ‖fracMul hs1 uₓ uₓ‖ := hmul _ _
            _ ≤ Cₘ * ‖uₓ‖ * (Cₘ * ‖uₓ‖ * ‖uₓ‖) := by gcongr; exact hmul uₓ uₓ
            _ ≤ Cₘ * (2 * Real.pi * M) * (Cₘ * (2 * Real.pi * M) * (2 * Real.pi * M)) := by
                gcongr
            _ = Cₘ ^ 2 * (2 * Real.pi * M) ^ 3 := by ring
        calc ‖remMultiplierOp (s - 1) _‖
            ≤ ‖fracMul hs1 (fracMulPow hs1 u₀ (p - 2) - fracMulPow hs1 v₀ (p - 2))
                (fracMul hs1 uₓ (fracMul hs1 uₓ uₓ))‖ := h0
          _ ≤ Cₘ * (Cₚ₃ * ‖wσ‖) * (Cₘ ^ 2 * (2 * Real.pi * M) ^ 3) :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCₘ.le) h3
                (norm_nonneg _) (by positivity))
          _ = Cₘ ^ 3 * Cₚ₃ * (2 * Real.pi * M) ^ 3 * ‖wσ‖ := by ring
      have hnorm_b :
          ‖remMultiplierOp (s - 1)
              (fracMul hs1
                (fracMul hs1 (fracMulPow hs1 v₀ (p - 2))
                  (fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ))
                wₓ)‖ ≤
            C_reg * (Cₘ * B_bd) * ‖wσ‖ := by
        let B := fracMul hs1 (fracMulPow hs1 v₀ (p - 2))
          (fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ)
        have hB_le : ‖B‖ ≤ Cₘ * B_bd := by
          have hvp : ‖fracMulPow hs1 v₀ (p - 2)‖ ≤ C_low2 * (1 + M) ^ (p - 2) :=
            (hpow_pm2 v₀).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith [norm_nonneg v₀]) (by linarith) (p - 2)) hC_low2.le)
          have hsum_le :
              ‖fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ‖ ≤
                3 * Cₘ * (2 * Real.pi * M) ^ 2 := by
            have h1 : ‖fracMul hs1 uₓ uₓ‖ ≤ Cₘ * (2 * Real.pi * M) ^ 2 := by
              calc ‖fracMul hs1 uₓ uₓ‖ ≤ Cₘ * ‖uₓ‖ * ‖uₓ‖ := hmul _ _
                _ ≤ Cₘ * (2 * Real.pi * M) * (2 * Real.pi * M) := by gcongr
                _ = Cₘ * (2 * Real.pi * M) ^ 2 := by ring
            have h2 : ‖fracMul hs1 uₓ vₓ‖ ≤ Cₘ * (2 * Real.pi * M) ^ 2 := by
              calc ‖fracMul hs1 uₓ vₓ‖ ≤ Cₘ * ‖uₓ‖ * ‖vₓ‖ := hmul _ _
                _ ≤ Cₘ * (2 * Real.pi * M) * (2 * Real.pi * M) := by gcongr
                _ = Cₘ * (2 * Real.pi * M) ^ 2 := by ring
            have h3 : ‖fracMul hs1 vₓ vₓ‖ ≤ Cₘ * (2 * Real.pi * M) ^ 2 := by
              calc ‖fracMul hs1 vₓ vₓ‖ ≤ Cₘ * ‖vₓ‖ * ‖vₓ‖ := hmul _ _
                _ ≤ Cₘ * (2 * Real.pi * M) * (2 * Real.pi * M) := by gcongr
                _ = Cₘ * (2 * Real.pi * M) ^ 2 := by ring
            calc ‖fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ‖
                ≤ ‖fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ‖ + ‖fracMul hs1 vₓ vₓ‖ :=
                  norm_add_le _ _
              _ ≤ (‖fracMul hs1 uₓ uₓ‖ + ‖fracMul hs1 uₓ vₓ‖) + ‖fracMul hs1 vₓ vₓ‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ 3 * Cₘ * (2 * Real.pi * M) ^ 2 := by linarith
          calc ‖B‖ ≤ Cₘ * ‖fracMulPow hs1 v₀ (p - 2)‖ *
                ‖fracMul hs1 uₓ uₓ + fracMul hs1 uₓ vₓ + fracMul hs1 vₓ vₓ‖ := hmul _ _
            _ ≤ Cₘ * (C_low2 * (1 + M) ^ (p - 2)) * (3 * Cₘ * (2 * Real.pi * M) ^ 2) := by
                gcongr
            _ = Cₘ * B_bd := by dsimp only [B_bd]; ring
        have hrg := hreg remTheta remTheta_herm norm_remTheta_le B w'
        have heq_op : ∀ {C : ℝ}
            (hθ' : ∀ k, ‖remTheta k‖ ≤ C * torusBracketSq k ^ (((s - 1) - (s - 1)) / 2)),
            RealFracSobolev.realMultiplierCLMOfLe le_rfl remTheta remTheta_herm hθ'
              (fracMul hs1 B (RealFracSobolev.derivL (by linarith : 0 ≤ s - 1) w')) =
            remMultiplierOp (s - 1) (fracMul hs1 B wₓ) := fun hθ' ↦ by
          refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
          rw [RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe,
            remMultiplierOp, RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe, hwₓ_eq]
        rw [heq_op _, ← hwσ_eq] at hrg
        exact hrg.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB_le hC_reg.le) (norm_nonneg wσ))
      have hrem_norm : ‖nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v‖ ≤
          K_rem * ‖wσ‖ := by
        rw [hrem_sub, hden_split, map_add, norm_smul, Real.norm_eq_abs]
        calc |((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2| *
              ‖remMultiplierOp (s - 1) _ + remMultiplierOp (s - 1) _‖
            ≤ |((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2| *
                (Cₘ ^ 3 * Cₚ₃ * (2 * Real.pi * M) ^ 3 * ‖wσ‖ + C_reg * (Cₘ * B_bd) * ‖wσ‖) := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add hnorm_a hnorm_b)
          _ = K_rem * ‖wσ‖ := by dsimp only [K_rem]; ring
      calc |⟪wσ, nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v⟫_ℝ|
          ≤ ‖wσ‖ * ‖nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖wσ‖ * (K_rem * ‖wσ‖) := by gcongr
        _ = K_rem * ‖wσ‖ ^ 2 := by ring
  -- Combine all 3 pieces
  rw [hdiff_eq, inner_sub_right, inner_sub_right, inner_neg_right]
  calc 2 * (-⟪wσ, c • (fracMul hs1 (fracMulPow hs1 u₀ p) uₓ -
            fracMul hs1 (fracMulPow hs1 v₀ p) vₓ)⟫_ℝ -
          ⟪wσ, nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v⟫_ℝ -
          ⟪wσ, nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v⟫_ℝ)
      ≤ 2 * (|⟪wσ, c • (fracMul hs1 (fracMulPow hs1 u₀ p) uₓ -
            fracMul hs1 (fracMulPow hs1 v₀ p) vₓ)⟫_ℝ| +
          |⟪wσ, nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v⟫_ℝ| +
          |⟪wσ, nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v⟫_ℝ|) := by
        linarith [neg_le_abs ⟪wσ, c • (fracMul hs1 (fracMulPow hs1 u₀ p) uₓ -
            fracMul hs1 (fracMulPow hs1 v₀ p) vₓ)⟫_ℝ,
          neg_le_abs ⟪wσ, nonlocalFluxFrac b c p hs u - nonlocalFluxFrac b c p hs v⟫_ℝ,
          neg_le_abs ⟪wσ, nonlocalRemainderFrac b c p hs u - nonlocalRemainderFrac b c p hs v⟫_ℝ]
    _ ≤ 2 * (K_conv * ‖wσ‖ ^ 2 + K_flux * ‖wσ‖ ^ 2 + K_rem * ‖wσ‖ ^ 2) := by gcongr
    _ = K * ‖wσ‖ ^ 2 := by dsimp only [K]; ring

end ReflectionAndEstimates

/-! ### 3. Uniqueness and Constant Solutions for Nonlocal and Strong Solutions -/

section Uniqueness

private lemma eq_on_Icc_forward {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J : Set ℝ} {u v : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hv : IsNonlocalSolutionOn b c p hs J v)
    {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) (hsub : Icc t₀ t₁ ⊆ J) (heq : u t₀ = v t₀) :
    u t₁ = v t₁ := by
  rw [isNonlocalSolutionOn_iff] at hu hv
  rcases hu with ⟨hu_cont, ut, hut_cont, hut_deriv, hpde_u⟩
  rcases hv with ⟨hv_cont, vt, hvt_cont, hvt_deriv, hpde_v⟩
  have hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Icc t₀ t₁) :=
    isCompact_Icc.bddAbove_image (hu_cont.mono hsub).norm
  have hv_bdd : BddAbove ((fun t ↦ ‖v t‖) '' Icc t₀ t₁) :=
    isCompact_Icc.bddAbove_image (hv_cont.mono hsub).norm
  obtain ⟨M₁, hM₁⟩ := hu_bdd
  obtain ⟨M₂, hM₂⟩ := hv_bdd
  let M : ℝ := max (max M₁ M₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hu_le : ∀ t ∈ Icc t₀ t₁, ‖u t‖ ≤ M := fun t ht ↦
    (hM₁ ⟨t, ht, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
  have hv_le : ∀ t ∈ Icc t₀ t₁, ‖v t‖ ≤ M := fun t ht ↦
    (hM₂ ⟨t, ht, rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  obtain ⟨K, hK_nn, hK⟩ := exists_const_nonlocal_diff_inner_le b c p hs M hM_nn
  let wσ : ℝ → RealFracSobolev (Fin 1) (s - 1) := fun t ↦
    RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u t - v t)
  let φ : ℝ → ℝ := fun t ↦ ‖wσ t‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ 2 * ⟪wσ t, ut t - vt t⟫_ℝ
  have hwσ_cont : ContinuousOn wσ (Icc t₀ t₁) :=
    (RealFracSobolev.toLower _).continuous.comp_continuousOn
      ((hu_cont.mono hsub).sub (hv_cont.mono hsub))
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
    (hwσ_cont.norm).pow 2
  have hφ'_cont : ContinuousOn φ' (Icc t₀ t₁) :=
    continuousOn_const.mul (hwσ_cont.inner ((hut_cont.mono hsub).sub (hvt_cont.mono hsub)))
  have hφ_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt φ (φ' t) (Icc t₀ t₁) t := fun t ht ↦ by
    have hder : HasDerivWithinAt wσ (ut t - vt t) (Icc t₀ t₁) t := by
      have h1 : wσ = fun τ ↦
          RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ) -
            RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (v τ) := by
        ext τ : 1; exact map_sub (RealFracSobolev.toLower _) (u τ) (v τ)
      rw [h1]
      exact ((hut_deriv t (hsub ht)).mono hsub).sub ((hvt_deriv t (hsub ht)).mono hsub)
    have hnorm : φ = fun τ ↦ ⟪wσ τ, wσ τ⟫_ℝ := by
      ext τ; exact (real_inner_self_eq_norm_sq _).symm
    rw [hnorm]
    simpa only [φ', two_mul] using
      (hder.inner ℝ hder).congr_deriv (by rw [real_inner_comm (ut t - vt t)])
  have hφ_int : ∀ t ∈ Icc t₀ t₁, φ t ≤ 0 + K * ∫ r in t₀..t, φ r := fun t ht ↦ by
    have hsub_t : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
    have hftc : ∫ r in t₀..t, φ' r = φ t - φ t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hφ_cont.mono hsub_t)
        (fun r hr ↦ ((hφ_deriv r (hsub_t ⟨hr.1.le, hr.2.le⟩)).mono hsub_t).hasDerivAt
          (Icc_mem_nhds hr.1 hr.2))
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hφ'_cont.mono hsub_t))
    have hφ0 : φ t₀ = 0 := by simp [φ, wσ, heq]
    have hle_pt : ∀ r ∈ Icc t₀ t, φ' r ≤ K * φ r := fun r hr ↦
      hK (u r) (v r) (ut r) (vt r) (hu_le r (hsub_t hr)) (hv_le r (hsub_t hr))
        (hpde_u r (hsub (hsub_t hr))) (hpde_v r (hsub (hsub_t hr)))
    have hmono : ∫ r in t₀..t, φ' r ≤ ∫ r in t₀..t, K * φ r :=
      intervalIntegral.integral_mono_on ht.1
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hφ'_cont.mono hsub_t))
        ((ContinuousOn.intervalIntegrable_of_Icc ht.1 (hφ_cont.mono hsub_t)).const_mul K)
        hle_pt
    rw [hftc, hφ0, sub_zero, intervalIntegral.integral_const_mul] at hmono
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hφ_int
    t₁ ⟨hle, le_rfl⟩
  rw [zero_mul] at hgron
  have hφ_zero : φ t₁ = 0 := le_antisymm hgron (sq_nonneg _)
  have hwσ_zero : wσ t₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hφ_zero)
  refine fracEval_injective (by linarith : 1 / 2 < s) (funext fun x ↦ ?_)
  have hs1 : 1 / 2 < s - 1 := by linarith
  have h1 : fracEval (s - 1) (wσ t₁) x = 0 := by rw [hwσ_zero, fracEval_zero]
  rw [show wσ t₁ = RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u t₁ - v t₁) from rfl,
    fracEval_toLower, fracEval_sub (by linarith : 1 / 2 < s)] at h1
  linarith

/-- **Uniqueness for nonlocal `(6.0.5)` solutions**: any two `IsNonlocalSolutionOn b c p hs J`
solutions on a convex interval `J` that agree at a single time `t₀ ∈ J` agree everywhere on `J`
(forward and backward in time). -/
theorem eq_on_of_isNonlocalSolutionOn_eq_at {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J : Set ℝ} {u v : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hv : IsNonlocalSolutionOn b c p hs J v)
    (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (heq : u t₀ = v t₀) :
    ∀ t ∈ J, u t = v t := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact eq_on_Icc_forward hu hv hle (hJ.ordConnected.out ht₀ ht) heq
  · have hmap : Set.MapsTo (fun τ : ℝ ↦ t₀ - τ) (Icc 0 (t₀ - t)) J := fun τ hτ ↦ by
      have hsub : Icc t t₀ ⊆ J := hJ.ordConnected.out ht ht₀
      exact hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hu_rev := hu.reflect t₀ hmap
    have hv_rev := hv.reflect t₀ hmap
    have heq0 : u (t₀ - 0) = v (t₀ - 0) := by simpa only [sub_zero] using heq
    have hfin := eq_on_Icc_forward hu_rev hv_rev (sub_nonneg.mpr hle) (fun _ h ↦ h) heq0
    simpa only [sub_sub_cancel] using hfin

/-- Constant functions `fun _ ↦ constFrac s α` solve the nonlocal equation `(6.0.5)` globally
for all parameters `(b, c, p)` and `s > 3 / 2`. -/
theorem constFrac_isNonlocalSolutionOn (b c : ℝ) (p : ℕ) {s : ℝ} (hs : 3 / 2 < s) (α : ℝ)
    (J : Set ℝ) : IsNonlocalSolutionOn b c p hs J (fun _ ↦ constFrac s α) := by
  rw [isNonlocalSolutionOn_iff]
  refine ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const, fun t _ ↦ ?_, fun t _ x ↦ ?_⟩
  · simpa only [toLower_constFrac] using hasDerivWithinAt_const t J (constFrac (s - 1) α)
  · have hd : fracDeriv hs (constFrac s α) = 0 := fracDeriv_constFrac hs α
    have hflux0 : nonlocalFluxFrac b c p hs (constFrac s α) = 0 := by
      refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
      have hden_eq : nonlocalDensityFrac b c p hs (constFrac s α) =
          constFrac (s - 1) ((b / ((p : ℝ) + 1)) * α ^ (p + 1)) := by
        rw [nonlocalDensityFrac, hd, fracMul_zero, fracMul_zero, smul_zero, zero_add,
          toLower_constFrac]
        refine fracEval_injective (by linarith : 1 / 2 < s - 1) (funext fun y ↦ ?_)
        rw [fracEval_smul, fracEval_fracMulPow, fracEval_constFrac (by linarith),
          fracEval_constFrac (by linarith)]
      rw [nonlocalFluxFrac, hden_eq, fluxMultiplierOp,
        RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe, mFourierCoeff_constFrac,
        map_zero, ← FracSobolev.mFourierCoeffCLM_apply k 0, map_zero]
      by_cases hk : k = 0
      · subst hk; simp [fluxTheta]
      · simp [hk]
    have hrem0 : nonlocalRemainderFrac b c p hs (constFrac s α) = 0 := by
      rw [nonlocalRemainderFrac]
      split_ifs
      · rfl
      · have hr : nonlocalRemDensityFrac p hs (constFrac s α) = 0 := by
          rw [nonlocalRemDensityFrac, hd, fracMul_zero, fracMul_zero, fracMul_zero]
        rw [hr, map_zero, smul_zero]
    have hf_eval : nonlocalFlux b c p hs (constFrac s α) x = 0 := by
      rw [← fracEval_nonlocalFluxFrac, hflux0, fracEval_zero]
    have hr_eval : nonlocalRemainder b c p hs (constFrac s α) x = 0 := by
      rw [← fracEval_nonlocalRemainderFrac, hrem0, fracEval_zero]
    rw [fracEval_zero, hd, fracEval_zero, mul_zero, add_zero, hf_eval, hr_eval, neg_zero, sub_zero]

/-- If a nonlocal `(6.0.5)` solution on a convex interval `J` vanishes at `t₀ ∈ J`, then it
vanishes identically on `J`. -/
theorem eq_zero_of_isNonlocalSolutionOn_eq_zero_at {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hu₀ : u t₀ = 0) : ∀ t ∈ J, u t = 0 := by
  have h0 := constFrac_isNonlocalSolutionOn b c p hs 0 J
  simp only [constFrac_zero] at h0
  exact eq_on_of_isNonlocalSolutionOn_eq_at hu h0 hJ ht₀ hu₀

/-- If a nonlocal `(6.0.5)` solution on a convex interval `J` equals a constant `constFrac s α`
at `t₀ ∈ J`, then `u t = constFrac s α` for all `t ∈ J`. -/
theorem eq_const_of_isNonlocalSolutionOn_const_at {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {α : ℝ} (hu₀ : u t₀ = constFrac s α) : ∀ t ∈ J, u t = constFrac s α :=
  eq_on_of_isNonlocalSolutionOn_eq_at hu (constFrac_isNonlocalSolutionOn b c p hs α J) hJ ht₀ hu₀

/-- **Uniqueness for strong $H^3(\mathbb{S})$ solutions of `(1.0.1)`**: any two strong solutions on
a convex interval `J` agreeing at `t₀ ∈ J` agree identically on `J`. -/
theorem eq_on_of_isStrongSolutionOn_eq_at {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u v : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hv : IsStrongSolutionOn b c p J v) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (heq : u t₀ = v t₀) : ∀ t ∈ J, u t = v t := by
  have hnu := (isStrongSolutionOn_iff_isNonlocalSolutionOn b c p J u).mp hu
  have hnv := (isStrongSolutionOn_iff_isNonlocalSolutionOn b c p J v).mp hv
  intro t ht
  have hfrac := eq_on_of_isNonlocalSolutionOn_eq_at hnu hnv hJ ht₀
    (congrArg PeriodicSobolev.toRealFracSobolev heq) t ht
  have hback := congrArg (RealFracSobolev.toPeriodicSobolev (m := 3)) hfrac
  simpa only [RealFracSobolev.toPeriodicSobolev_toRealFracSobolev] using hback

/-- If a strong $H^3(\mathbb{S})$ solution on a convex interval `J` vanishes at `t₀ ∈ J`, then it
vanishes identically on `J`. -/
theorem eq_zero_of_isStrongSolutionOn_eq_zero_at {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hu₀ : u t₀ = 0) :
    ∀ t ∈ J, u t = 0 := by
  have h0 : PeriodicSobolev.const 3 (0 : ℝ) = 0 :=
    PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 3)
      (funext fun x ↦ by simp [PeriodicSobolev.evalLift_const, PeriodicSobolev.evalLift_zero])
  have hconst : IsStrongSolutionOn b c p J (fun _ ↦ 0) := by
    simpa only [h0] using const_isStrongSolutionOn b c p 0 J
  exact eq_on_of_isStrongSolutionOn_eq_at hu hconst hJ ht₀ hu₀

end Uniqueness

end Papers.arxiv_2202_07110
