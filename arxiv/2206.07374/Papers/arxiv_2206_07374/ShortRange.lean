module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.Defs
public import PaperLib.Analysis.SpecialFunctions.CoulombWave.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Short-Range Coupled-Channel Asymptotics

Formalization under standard Lean axioms of the short-range plane-wave and Riccati–Hankel
asymptotic theory from Section 2 of S. L. Yakovlev, *Wave function asymptotics for scattering of
three particles with Coulomb interaction* (`arXiv:2206.07374`):

1. **Short-range plane-wave and Riccati–Hankel asymptotics**:
   - `shortRangePlaneWaveAsymp`, `shortRangeRiccatiHankelAsymp`, `planeWave_free_ode`,
     `planeWavePlus_free_ode`, `planeWaveMinus_free_ode`, `riccatiHankelHalf_radial_ode`, and
     `shortRangeAsymp_riccatiHankel_equiv_planeWave`.
2. **Coupled-channel residual orders and sharpness**:
   - `coupledChannelResidual`, `shortRange_riccatiHankel_residual_order` ($O(R^{-3-\rho})$),
     `shortRange_riccatiHankel_residual_isLittleO_neg_three` ($o(R^{-3})$),
     `shortRange_riccatiHankel_residual_isLittleO_neg_two` ($o(R^{-2})$),
     `shortRange_planeWave_residual_order` ($O(R^{-2})$), and
     `shortRange_planeWave_residual_not_isLittleO`.

## Main declarations

* `shortRangePlaneWaveAsymp`, `shortRangeRiccatiHankelAsymp`, `planeWave_free_ode`,
  `planeWavePlus_free_ode`, `planeWaveMinus_free_ode`, `riccatiHankelHalf_radial_ode`,
  `shortRangeAsymp_riccatiHankel_equiv_planeWave`.
* `coupledChannelResidual`, `shortRange_riccatiHankel_residual_order`,
  `shortRange_riccatiHankel_residual_isLittleO_neg_three`,
  `shortRange_riccatiHankel_residual_isLittleO_neg_two`, `shortRange_planeWave_residual_order`,
  `shortRange_planeWave_residual_not_isLittleO`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 2, lines 173–223):
  - Eqs. (`Psi-as-Q0`, `EqQ`, lines 179–193): `shortRangePlaneWaveAsymp`, `planeWave_free_ode`.
  - Eqs. (`EqQL`, `Psi-as-QL`, lines 198–220): `shortRangeRiccatiHankelAsymp`,
    `riccatiHankelHalf_radial_ode`, `shortRangeAsymp_riccatiHankel_equiv_planeWave`,
    `coupledChannelResidual`, `shortRange_riccatiHankel_residual_order`,
    `shortRange_riccatiHankel_residual_isLittleO_neg_three`,
    `shortRange_planeWave_residual_order`, `shortRange_planeWave_residual_not_isLittleO`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_07374


/-- Short-range plane-wave asymptotic channel matrix
$$\Psi^{\mathrm{PW}}_{K, N}(R, P) = \frac{i^{k+1}}{\sqrt{2\pi}}
\left[e^{-i(RP - \ell_k\pi/2)}\delta_{K, N} - e^{i(RP - \ell_k\pi/2)} S_{K, N}\right].$$ -/
def shortRangePlaneWaveAsymp (deg : ℕ → ℕ) (S : ℕ → ℕ → ℂ) (P R : ℝ) (K N : ℕ) : ℂ :=
  Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    (Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) *
      (if K = N then 1 else 0) -
     Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) * S K N)

theorem shortRangePlaneWaveAsymp_def (deg : ℕ → ℕ) (S : ℕ → ℕ → ℂ) (P R : ℝ) (K N : ℕ) :
    shortRangePlaneWaveAsymp deg S P R K N =
      Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) *
          (if K = N then 1 else 0) -
         Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) *
           S K N) := by rfl

/-- Short-range Riccati–Hankel asymptotic channel matrix
$$\Psi^{\mathrm{RH}}_{K, N}(R, P) = \frac{i^{k+1}}{\sqrt{2\pi}}
\left[h^-_{\ell_k}(PR)\delta_{K, N} - h^+_{\ell_k}(PR) S_{K, N}\right].$$ -/
def shortRangeRiccatiHankelAsymp (deg : ℕ → ℕ) (S : ℕ → ℕ → ℂ) (P R : ℝ) (K N : ℕ) : ℂ :=
  Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    (Complex.riccatiHankelHalfMinus (deg K) (P * R) * (if K = N then 1 else 0) -
     Complex.riccatiHankelHalfPlus (deg K) (P * R) * S K N)

theorem shortRangeRiccatiHankelAsymp_def (deg : ℕ → ℕ) (S : ℕ → ℕ → ℂ)
    (P R : ℝ) (K N : ℕ) : shortRangeRiccatiHankelAsymp deg S P R K N =
      Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.riccatiHankelHalfMinus (deg K) (P * R) * (if K = N then 1 else 0) -
         Complex.riccatiHankelHalfPlus (deg K) (P * R) * S K N) := by rfl

private lemma hasDerivAt_cexp_sgn (sgn : ℂ) (P r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (sgn * ((P * t : ℝ) : ℂ)))
      (sgn * (P : ℂ) * Complex.exp (sgn * ((P * r : ℝ) : ℂ))) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ sgn * ((P * t : ℝ) : ℂ)) (sgn * (P : ℂ)) r := by
    have h := ((hasDerivAt_id r).const_mul P).ofReal_comp.const_mul sgn
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h
  simpa [mul_comm] using hlin.cexp

/-- Free radial differential equation $\left(-\frac{d^2}{dR^2} - P^2\right) e^{\mathrm{sgn}\, P R}
= 0$ for $\mathrm{sgn} \in \{i, -i\}$. -/
theorem planeWave_free_ode {sgn : ℂ} (hsgn : sgn = Complex.I ∨ sgn = -Complex.I) (P R : ℝ) :
    -deriv (deriv (fun r : ℝ ↦ Complex.exp (sgn * ((P * r : ℝ) : ℂ)))) R -
      (P : ℂ) ^ 2 * Complex.exp (sgn * ((P * R : ℝ) : ℂ)) = 0 := by
  have hsgn2 : sgn ^ 2 = -1 := by rcases hsgn with rfl | rfl <;> ring_nf <;> simp
  have hev : deriv (fun t : ℝ ↦ Complex.exp (sgn * ((P * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ sgn * (P : ℂ) * Complex.exp (sgn * ((P * t : ℝ) : ℂ)) :=
    funext fun t ↦ (hasDerivAt_cexp_sgn sgn P t).deriv
  rw [hev, ((hasDerivAt_cexp_sgn sgn P R).const_mul (sgn * (P : ℂ))).deriv]
  calc -(sgn * (P : ℂ) * (sgn * (P : ℂ) * Complex.exp (sgn * ((P * R : ℝ) : ℂ)))) -
        (P : ℂ) ^ 2 * Complex.exp (sgn * ((P * R : ℝ) : ℂ))
      = -(sgn ^ 2 + 1) * (P : ℂ) ^ 2 * Complex.exp (sgn * ((P * R : ℝ) : ℂ)) := by ring
    _ = 0 := by rw [hsgn2]; ring

/-- Outgoing free plane-wave differential equation. -/
theorem planeWavePlus_free_ode (P R : ℝ) :
    -deriv (deriv (fun r : ℝ ↦ Complex.exp (Complex.I * ((P * r : ℝ) : ℂ)))) R -
      (P : ℂ) ^ 2 * Complex.exp (Complex.I * ((P * R : ℝ) : ℂ)) = 0 :=
  planeWave_free_ode (Or.inl rfl) P R

/-- Incoming free plane-wave differential equation. -/
theorem planeWaveMinus_free_ode (P R : ℝ) :
    -deriv (deriv (fun r : ℝ ↦ Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)))) R -
      (P : ℂ) ^ 2 * Complex.exp (-Complex.I * ((P * R : ℝ) : ℂ)) = 0 :=
  planeWave_free_ode (Or.inr rfl) P R

/-- Centrifugal radial differential equation for the half-integer Riccati–Hankel functions
$h^\pm_{\ell_k}(PR)$ with $\ell_k = k + 3/2$ and $P, R > 0$. -/
theorem riccatiHankelHalf_radial_ode (k : ℕ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    (-deriv (deriv (fun r : ℝ ↦ Complex.riccatiHankelHalfPlus k (P * r))) R +
      (((hyperEll k * (hyperEll k + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        Complex.riccatiHankelHalfPlus k (P * R) = 0) ∧
    (-deriv (deriv (fun r : ℝ ↦ Complex.riccatiHankelHalfMinus k (P * r))) R +
      (((hyperEll k * (hyperEll k + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        Complex.riccatiHankelHalfMinus k (P * R) = 0) := by
  have h1 := Complex.riccatiHankelHalfPlus_ode k hP hR
  have h2 := Complex.riccatiHankelHalfMinus_ode k hP hR
  rw [hyperEll_def]; push_cast; exact ⟨h1, h2⟩

private lemma isBigO_mul_const_complex {f : ℝ → ℂ} {g : ℝ → ℝ} {l : Filter ℝ}
    (hf : f =O[l] g) (c : ℂ) : (fun x ↦ f x * c) =O[l] g := by
  simpa only [mul_one] using hf.mul (isBigO_const_const c one_ne_zero l)

private lemma isBigO_finset_sum_complex {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (g : ℝ → ℝ) (l : Filter ℝ)
    (hf : ∀ i ∈ S, f i =O[l] g) : (fun R ↦ ∑ i ∈ S, f i R) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Large-hyperradius equivalence of the Riccati–Hankel and plane-wave short-range asymptotic
channel matrices: $\Psi^{\mathrm{RH}}_{K, N}(R, P) - \Psi^{\mathrm{PW}}_{K, N}(R, P) = O(R^{-1})$
as $R \to +\infty$ for $P > 0$. -/
theorem shortRangeAsymp_riccatiHankel_equiv_planeWave
    (deg : ℕ → ℕ) (S : ℕ → ℕ → ℂ) {P : ℝ} (hP : 0 < P) (K N : ℕ) :
    (fun R : ℝ ↦ shortRangeRiccatiHankelAsymp deg S P R K N -
      shortRangePlaneWaveAsymp deg S P R K N)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  set k : ℕ := deg K; set cK : ℂ := Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  have hm := isBigO_mul_const_complex (Complex.riccatiHankelHalfMinus_rescaled_asymptotic k hP)
    (if K = N then (1 : ℂ) else 0)
  have hp := isBigO_mul_const_complex (Complex.riccatiHankelHalfPlus_rescaled_asymptotic k hP)
    (S K N)
  refine ((hm.sub hp).const_mul_left cK).congr'
    (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only; rw [shortRangeRiccatiHankelAsymp_def, shortRangePlaneWaveAsymp_def, hyperEll_def]
  push_cast; rw [mul_comm (P : ℂ) (R : ℂ)]; ring

/-- Coupled-channel radial Schrödinger operator residual for a channel matrix $F_{K', N'}(R)$:
$$-\frac{d^2 F_{K, N}}{dR^2}(R) + \left(\frac{\ell_{k(K)}(\ell_{k(K)} + 1)}{R^2} - P^2\right)
F_{K, N}(R) + \sum_{K' \in S_{\mathrm{modes}}} V_{K, K'}(R) F_{K', N}(R).$$ -/
def coupledChannelResidual (deg : ℕ → ℕ) (S_modes : Finset ℕ) (Vmat : ℕ → ℕ → ℝ → ℂ)
    (P : ℝ) (F : ℕ → ℕ → ℝ → ℂ) (K N : ℕ) (R : ℝ) : ℂ := -deriv (deriv (fun r : ℝ ↦ F K N r)) R +
    (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) * F K N R +
    ∑ K' ∈ S_modes, Vmat K K' R * F K' N R

theorem coupledChannelResidual_def (deg : ℕ → ℕ) (S_modes : Finset ℕ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) (P : ℝ) (F : ℕ → ℕ → ℝ → ℂ) (K N : ℕ) (R : ℝ) :
    coupledChannelResidual deg S_modes Vmat P F K N R = -deriv (deriv (fun r : ℝ ↦ F K N r)) R +
        (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
          F K N R + ∑ K' ∈ S_modes, Vmat K K' R * F K' N R := by rfl

private lemma shortRangeRiccatiHankelAsymp_isBigO_one
    (deg : ℕ → ℕ) (S_mat : ℕ → ℕ → ℂ) {P : ℝ} (hP : 0 < P) (K N : ℕ) :
    (fun R : ℝ ↦ shortRangeRiccatiHankelAsymp deg S_mat P R K N)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hm := isBigO_mul_const_complex
    (Complex.coulombWaveMinus_rescaled_isBigO_one (hyperEll_nonneg (deg K)) 0 hP)
    (if K = N then (1 : ℂ) else 0)
  have hp := isBigO_mul_const_complex
    (Complex.coulombWavePlus_rescaled_isBigO_one (hyperEll_nonneg (deg K)) 0 hP)
    (S_mat K N)
  refine ((hm.sub hp).const_mul_left
    (Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))).congr'
    (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only
  rw [shortRangeRiccatiHankelAsymp_def, Complex.riccatiHankelHalfMinus_def,
    Complex.riccatiHankelHalfPlus_def, hyperEll_def]

private lemma shortRangePlaneWaveAsymp_isBigO_one
    (deg : ℕ → ℕ) (S_mat : ℕ → ℕ → ℂ) (P : ℝ) (K N : ℕ) :
    (fun R : ℝ ↦ shortRangePlaneWaveAsymp deg S_mat P R K N)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set C : ℝ := ‖Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)‖ *
    (‖if K = N then (1 : ℂ) else 0‖ + ‖S_mat K N‖)
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun R ↦ ?_⟩
  rw [shortRangePlaneWaveAsymp_def, norm_one, mul_one, norm_mul]
  have hn1 : ‖Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2))‖ =
      1 := by
    rw [show -Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2) =
        (((-(R * P - hyperEll (deg K) * Real.pi / 2) : ℝ)) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hn2 : ‖Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2))‖ =
      1 := by
    rw [show Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2) =
        (((R * P - hyperEll (deg K) * Real.pi / 2 : ℝ)) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have htri : ‖Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) *
        (if K = N then (1 : ℂ) else 0) -
      Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) * S_mat K N‖ ≤
      ‖if K = N then (1 : ℂ) else 0‖ + ‖S_mat K N‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, hn1, hn2, one_mul, one_mul])
  exact mul_le_mul_of_nonneg_left htri (norm_nonneg _)

private lemma deriv_rescaled_diff (f : ℝ → ℂ) {P R : ℝ} (hR : 0 < R)
    (hf1 : ∀ r : ℝ, 0 < r → ∃ w, HasDerivAt f w (P * r))
    (hf2 : ∃ w2, HasDerivAt (deriv f) w2 (P * R)) :
    (∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun t : ℝ ↦ f (P * t)) r) ∧
    DifferentiableAt ℝ (deriv fun t : ℝ ↦ f (P * t)) R := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hf1 r hr
    exact hw.differentiableAt.comp r (differentiableAt_id.const_mul P)
  · have hev : deriv (fun t : ℝ ↦ f (P * t)) =ᶠ[𝓝 R]
        fun t : ℝ ↦ (P : ℂ) * deriv f (P * t) := by
      filter_upwards [Ioi_mem_nhds hR] with t ht
      obtain ⟨w, hw⟩ := hf1 t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ P * s) P t := by simpa using (hasDerivAt_id t).const_mul P
      have hcomp : (fun s : ℝ ↦ f (P * s)) = f ∘ (fun s : ℝ ↦ P * s) := rfl
      rw [hcomp, (hw.scomp t hlin).deriv, hw.deriv, Complex.real_smul, mul_comm]
    obtain ⟨w2, hw2⟩ := hf2
    exact ((hw2.differentiableAt.comp R (differentiableAt_id.const_mul P)).const_mul
      (P : ℂ)).congr_of_eventuallyEq hev

private lemma deriv_deriv_cexp_comb (aM aP : ℂ) (P R : ℝ) : deriv (deriv fun r : ℝ ↦
      aM * Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) -
      aP * Complex.exp (Complex.I * ((P * r : ℝ) : ℂ))) R =
    aM * deriv (deriv fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ))) R -
    aP * deriv (deriv fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ))) R := by
  have hm_d2 : DifferentiableAt ℝ
      (deriv fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ))) R := by
    have hev : deriv (fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ))) =
        fun t : ℝ ↦ -Complex.I * (P : ℂ) * Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ)) :=
      funext fun t ↦ (hasDerivAt_cexp_sgn (-Complex.I) P t).deriv
    rw [hev]
    exact ((hasDerivAt_cexp_sgn (-Complex.I) P R).const_mul (-Complex.I * (P : ℂ))).differentiableAt
  have hp_d2 : DifferentiableAt ℝ
      (deriv fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ))) R := by
    have hev : deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ))) =
        fun t : ℝ ↦ Complex.I * (P : ℂ) * Complex.exp (Complex.I * ((P * t : ℝ) : ℂ)) :=
      funext fun t ↦ (hasDerivAt_cexp_sgn Complex.I P t).deriv
    rw [hev]
    exact ((hasDerivAt_cexp_sgn Complex.I P R).const_mul (Complex.I * (P : ℂ))).differentiableAt
  have hd1_eq : deriv (fun r : ℝ ↦ aM * Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) -
      aP * Complex.exp (Complex.I * ((P * r : ℝ) : ℂ))) = fun r : ℝ ↦
        aM * deriv (fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ))) r -
        aP * deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ))) r := by
    ext r; change deriv ((fun y : ℝ ↦ aM * Complex.exp (-Complex.I * ((P * y : ℝ) : ℂ))) -
      fun y : ℝ ↦ aP * Complex.exp (Complex.I * ((P * y : ℝ) : ℂ))) r = _
    rw [(((hasDerivAt_cexp_sgn (-Complex.I) P r).const_mul aM).sub
        ((hasDerivAt_cexp_sgn Complex.I P r).const_mul aP)).deriv,
      (hasDerivAt_cexp_sgn (-Complex.I) P r).deriv, (hasDerivAt_cexp_sgn Complex.I P r).deriv]
  rw [hd1_eq]; change deriv
    ((fun y : ℝ ↦ aM * deriv (fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ))) y) -
      fun y : ℝ ↦ aP * deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ))) y) R = _
  exact ((hm_d2.hasDerivAt.const_mul aM).sub (hp_d2.hasDerivAt.const_mul aP)).deriv

/-- When $V_{K, K'}(R) = O(R^{-3-\rho})$, the Riccati–Hankel asymptotic matrix satisfies the
coupled-channel radial Schrödinger ODE with residual $O(R^{-3-\rho})$. -/
theorem shortRange_riccatiHankel_residual_order
    (deg : ℕ → ℕ) (S_modes : Finset ℕ) (S_mat : ℕ → ℕ → ℂ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) {P ρ : ℝ} (hP : 0 < P)
    (hV : ∀ K' ∈ S_modes, ∀ K, Vmat K K' =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)))
    (K N : ℕ) : coupledChannelResidual deg S_modes Vmat P
      (fun K' N' R ↦ shortRangeRiccatiHankelAsymp deg S_mat P R K' N') K N
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)) := by
  have hsum_bigO : (fun R : ℝ ↦
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangeRiccatiHankelAsymp deg S_mat P R K' N)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)) :=
    isBigO_finset_sum_complex S_modes _ _ _ fun K' hK' ↦ by
      simpa only [mul_one] using
        (hV K' hK' K).mul (shortRangeRiccatiHankelAsymp_isBigO_one deg S_mat hP K' N)
  refine hsum_bigO.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [coupledChannelResidual_def]
  set k : ℕ := deg K; set cK : ℂ := Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  set δ : ℂ := if K = N then 1 else 0
  have hfunM : Complex.riccatiHankelHalfMinus k = Complex.coulombWaveMinus (hyperEll k) 0 := by
    ext z; rw [Complex.riccatiHankelHalfMinus_def, hyperEll_def]
  have hfunP : Complex.riccatiHankelHalfPlus k = Complex.coulombWavePlus (hyperEll k) 0 := by
    ext z; rw [Complex.riccatiHankelHalfPlus_def, hyperEll_def]
  have hm_d1 : ∀ r : ℝ, 0 < r → ∃ w, HasDerivAt (Complex.riccatiHankelHalfMinus k) w (P * r) :=
    fun r hr ↦ hfunM ▸ Complex.hasDerivAt_coulombWaveMinus (hyperEll_nonneg k) 0 (mul_pos hP hr)
  have hm_d2 : ∃ w2, HasDerivAt (deriv (Complex.riccatiHankelHalfMinus k)) w2 (P * R) :=
    hfunM ▸ Complex.hasDerivAt_deriv_coulombWaveMinus (hyperEll_nonneg k) 0 (mul_pos hP hR)
  have hp_d1 : ∀ r : ℝ, 0 < r → ∃ w, HasDerivAt (Complex.riccatiHankelHalfPlus k) w (P * r) :=
    fun r hr ↦ hfunP ▸ Complex.hasDerivAt_coulombWavePlus (hyperEll_nonneg k) 0 (mul_pos hP hr)
  have hp_d2 : ∃ w2, HasDerivAt (deriv (Complex.riccatiHankelHalfPlus k)) w2 (P * R) :=
    hfunP ▸ Complex.hasDerivAt_deriv_coulombWavePlus (hyperEll_nonneg k) 0 (mul_pos hP hR)
  obtain ⟨hm1, hm2⟩ := deriv_rescaled_diff (Complex.riccatiHankelHalfMinus k) hR hm_d1 hm_d2
  obtain ⟨hp1, hp2⟩ := deriv_rescaled_diff (Complex.riccatiHankelHalfPlus k) hR hp_d1 hp_d2
  have hev_d1 : deriv (fun r : ℝ ↦ shortRangeRiccatiHankelAsymp deg S_mat P r K N) =ᶠ[𝓝 R]
      fun r : ℝ ↦ cK * (deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfMinus k (P * t)) r * δ -
        deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfPlus k (P * t)) r * S_mat K N) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    have hfun : (fun t : ℝ ↦ shortRangeRiccatiHankelAsymp deg S_mat P t K N) =
        fun t : ℝ ↦ cK * (Complex.riccatiHankelHalfMinus k (P * t) * δ -
          Complex.riccatiHankelHalfPlus k (P * t) * S_mat K N) :=
      funext fun t ↦ shortRangeRiccatiHankelAsymp_def deg S_mat P t K N
    rw [hfun]
    exact (((hm1 r hr).hasDerivAt.mul_const δ).sub
      ((hp1 r hr).hasDerivAt.mul_const (S_mat K N))).const_mul cK |>.deriv
  have hd2 : deriv (deriv (fun r : ℝ ↦ shortRangeRiccatiHankelAsymp deg S_mat P r K N)) R =
      cK * (deriv (deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfMinus k (P * t))) R * δ -
        deriv (deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfPlus k (P * t))) R * S_mat K N) := by
    rw [hev_d1.deriv_eq]
    exact ((hm2.hasDerivAt.mul_const δ).sub
      (hp2.hasDerivAt.mul_const (S_mat K N))).const_mul cK |>.deriv
  obtain ⟨hode_p, hode_m⟩ := riccatiHankelHalf_radial_ode k hP hR
  rw [hd2, shortRangeRiccatiHankelAsymp_def]
  change ∑ K' ∈ S_modes, Vmat K K' R * shortRangeRiccatiHankelAsymp deg S_mat P R K' N =
    -(cK * (deriv (deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfMinus k (P * t))) R * δ -
        deriv (deriv (fun t : ℝ ↦ Complex.riccatiHankelHalfPlus k (P * t))) R * S_mat K N)) +
      (((hyperEll k * (hyperEll k + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        (cK * (Complex.riccatiHankelHalfMinus k (P * R) * δ -
          Complex.riccatiHankelHalfPlus k (P * R) * S_mat K N)) +
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangeRiccatiHankelAsymp deg S_mat P R K' N
  linear_combination -(cK * δ) * hode_m + (cK * S_mat K N) * hode_p

private lemma isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun R : ℝ ↦ R ^ a) =o[atTop] (fun R : ℝ ↦ R ^ b) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hba : 0 < b - a := sub_pos.mpr hab
  filter_upwards [eventually_ge_atTop (max 1 (c⁻¹ ^ (b - a)⁻¹))] with R hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le a),
    Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le b)]
  have hge : c⁻¹ ≤ R ^ (b - a) := by
    calc c⁻¹ = (c⁻¹ ^ (b - a)⁻¹) ^ (b - a) := by
          rw [← Real.rpow_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hba.ne', Real.rpow_one]
      _ ≤ R ^ (b - a) := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hR) hba.le
  have hcR : R ^ (a - b) ≤ c := by
    rw [show a - b = -(b - a) by ring, Real.rpow_neg hRpos.le]
    exact inv_le_of_inv_le₀ hc hge
  calc R ^ a = R ^ (a - b) * R ^ b := by rw [← Real.rpow_add hRpos, sub_add_cancel]
    _ ≤ c * R ^ b := mul_le_mul_of_nonneg_right hcR (Real.rpow_nonneg hRpos.le b)

/-- When $\rho > 0$ and $V_{K, K'}(R) = O(R^{-3-\rho})$, the Riccati–Hankel residual is
strictly $o(R^{-3})$ as $R \to +\infty$. -/
theorem shortRange_riccatiHankel_residual_isLittleO_neg_three
    (deg : ℕ → ℕ) (S_modes : Finset ℕ) (S_mat : ℕ → ℕ → ℂ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) {P ρ : ℝ} (hP : 0 < P) (hρ : 0 < ρ)
    (hV : ∀ K' ∈ S_modes, ∀ K, Vmat K K' =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)))
    (K N : ℕ) : coupledChannelResidual deg S_modes Vmat P
      (fun K' N' R ↦ shortRangeRiccatiHankelAsymp deg S_mat P R K' N') K N
      =o[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) :=
  (shortRange_riccatiHankel_residual_order deg S_modes S_mat Vmat hP hV K N).trans_isLittleO
    (isLittleO_rpow_of_lt (by linarith))

/-- When $\rho > 0$ and $V_{K, K'}(R) = O(R^{-3-\rho})$, the Riccati–Hankel residual is
strictly $o(R^{-2})$ as $R \to +\infty$, improving the $O(R^{-2})$ plane-wave error. -/
theorem shortRange_riccatiHankel_residual_isLittleO_neg_two
    (deg : ℕ → ℕ) (S_modes : Finset ℕ) (S_mat : ℕ → ℕ → ℂ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) {P ρ : ℝ} (hP : 0 < P) (hρ : 0 < ρ)
    (hV : ∀ K' ∈ S_modes, ∀ K, Vmat K K' =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)))
    (K N : ℕ) : coupledChannelResidual deg S_modes Vmat P
      (fun K' N' R ↦ shortRangeRiccatiHankelAsymp deg S_mat P R K' N') K N
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) :=
  (shortRange_riccatiHankel_residual_order deg S_modes S_mat Vmat hP hV K N).trans_isLittleO
    (isLittleO_rpow_of_lt (by linarith))

/-- When $V_{K, K'}(R) = O(R^{-3-\rho})$ ($\rho > 0$), the plane-wave asymptotic matrix satisfies
the coupled-channel radial Schrödinger ODE with centrifugal residual $O(R^{-2})$. -/
theorem shortRange_planeWave_residual_order
    (deg : ℕ → ℕ) (S_modes : Finset ℕ) (S_mat : ℕ → ℕ → ℂ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) (P : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ∀ K' ∈ S_modes, ∀ K, Vmat K K' =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)))
    (K N : ℕ) : coupledChannelResidual deg S_modes Vmat P
      (fun K' N' R ↦ shortRangePlaneWaveAsymp deg S_mat P R K' N') K N
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hcent : (fun R : ℝ ↦ (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) *
        shortRangePlaneWaveAsymp deg S_mat P R K N)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    have hinv2 : (fun R : ℝ ↦ (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2))
        =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
      refine isBigO_iff.mpr ⟨|hyperEll (deg K) * (hyperEll (deg K) + 1)|, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (by positivity),
        div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hR.le]
    simpa only [mul_one] using hinv2.mul (shortRangePlaneWaveAsymp_isBigO_one deg S_mat P K N)
  have hpot : (fun R : ℝ ↦
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangePlaneWaveAsymp deg S_mat P R K' N)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) :=
    isBigO_finset_sum_complex S_modes _ _ _ fun K' hK' ↦ by
      have hrpow_le : (fun R : ℝ ↦ R ^ (-3 - ρ)) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
        refine isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      simpa only [mul_one] using
        ((hV K' hK' K).trans hrpow_le).mul (shortRangePlaneWaveAsymp_isBigO_one deg S_mat P K' N)
  refine (hcent.add hpot).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
  rw [coupledChannelResidual_def]
  set k : ℕ := deg K; set cK : ℂ := Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  set δ : ℂ := if K = N then 1 else 0
  set aM : ℂ := cK * Complex.exp (Complex.I * (hyperEll k : ℂ) * Real.pi / 2) * δ
  set aP : ℂ := cK * Complex.exp (-Complex.I * (hyperEll k : ℂ) * Real.pi / 2) * S_mat K N
  have hpw_eq : (fun r : ℝ ↦ shortRangePlaneWaveAsymp deg S_mat P r K N) = fun r : ℝ ↦
        aM * Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) -
        aP * Complex.exp (Complex.I * ((P * r : ℝ) : ℂ)) := by
    ext r; rw [shortRangePlaneWaveAsymp_def]
    have hm_exp : Complex.exp (-Complex.I * ((r * P : ℂ) - (hyperEll k : ℂ) * Real.pi / 2)) =
        Complex.exp (Complex.I * (hyperEll k : ℂ) * Real.pi / 2) *
          Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hp_exp : Complex.exp (Complex.I * ((r * P : ℂ) - (hyperEll k : ℂ) * Real.pi / 2)) =
        Complex.exp (-Complex.I * (hyperEll k : ℂ) * Real.pi / 2) *
          Complex.exp (Complex.I * ((P * r : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hm_exp, hp_exp]; dsimp [aM, aP, k, cK, δ]; ring
  have hpwR := congrFun hpw_eq R; rw [hpw_eq, deriv_deriv_cexp_comb aM aP P R, hpwR]
  have hode_m := planeWaveMinus_free_ode P R; have hode_p := planeWavePlus_free_ode P R
  change (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) *
      (aM * Complex.exp (-Complex.I * ((P * R : ℝ) : ℂ)) -
        aP * Complex.exp (Complex.I * ((P * R : ℝ) : ℂ))) +
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangePlaneWaveAsymp deg S_mat P R K' N =
    -(aM * deriv (deriv (fun t : ℝ ↦ Complex.exp (-Complex.I * ((P * t : ℝ) : ℂ)))) R -
        aP * deriv (deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ((P * t : ℝ) : ℂ)))) R) +
      (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        (aM * Complex.exp (-Complex.I * ((P * R : ℝ) : ℂ)) -
          aP * Complex.exp (Complex.I * ((P * R : ℝ) : ℂ))) +
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangePlaneWaveAsymp deg S_mat P R K' N
  linear_combination -aM * hode_m + aP * hode_p

/-- Sharpness of the $O(R^{-2})$ plane-wave centrifugal residual: for $P > 0$, $\rho > 0$, and
any potential matrix $V_{K,K'}(R) = O(R^{-3-\rho})$, the diagonal residual of
`shortRangePlaneWaveAsymp` is never $o(R^{-2})$ as $R \to +\infty$. -/
theorem shortRange_planeWave_residual_not_isLittleO
    (deg : ℕ → ℕ) (S_modes : Finset ℕ) (S_mat : ℕ → ℕ → ℂ)
    (Vmat : ℕ → ℕ → ℝ → ℂ) {P ρ : ℝ} (hP : 0 < P) (hρ : 0 < ρ)
    (hV : ∀ K' ∈ S_modes, ∀ K, Vmat K K' =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)))
    (K : ℕ) : ¬ (coupledChannelResidual deg S_modes Vmat P
      (fun K' N' R ↦ shortRangePlaneWaveAsymp deg S_mat P R K' N') K K
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) := by
  intro hlo
  have hpot_lo : (fun R : ℝ ↦
      ∑ K' ∈ S_modes, Vmat K K' R * shortRangePlaneWaveAsymp deg S_mat P R K' K)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    have hbig : (fun R : ℝ ↦
        ∑ K' ∈ S_modes, Vmat K K' R * shortRangePlaneWaveAsymp deg S_mat P R K' K)
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 - ρ)) :=
      isBigO_finset_sum_complex S_modes _ _ _ fun K' hK' ↦ by
        simpa only [mul_one] using
          (hV K' hK' K).mul (shortRangePlaneWaveAsymp_isBigO_one deg S_mat P K' K)
    exact hbig.trans_isLittleO (isLittleO_rpow_of_lt (by linarith))
  have hcent_lo : (fun R : ℝ ↦
      (((hyperEll (deg K) * (hyperEll (deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) *
        shortRangePlaneWaveAsymp deg S_mat P R K K) =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    refine (hlo.sub hpot_lo).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    rw [coupledChannelResidual_def]
    set k : ℕ := deg K
    set cK : ℂ := Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    set aM : ℂ := cK * Complex.exp (Complex.I * (hyperEll k : ℂ) * Real.pi / 2) * 1
    set aP : ℂ := cK * Complex.exp (-Complex.I * (hyperEll k : ℂ) * Real.pi / 2) * S_mat K K
    have hpw_eq : (fun r : ℝ ↦ shortRangePlaneWaveAsymp deg S_mat P r K K) = fun r : ℝ ↦
        aM * Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) -
        aP * Complex.exp (Complex.I * ((P * r : ℝ) : ℂ)) := by
      ext r; rw [shortRangePlaneWaveAsymp_def]
      have hm_exp : Complex.exp (-Complex.I * ((r * P : ℂ) - (hyperEll k : ℂ) * Real.pi / 2)) =
          Complex.exp (Complex.I * (hyperEll k : ℂ) * Real.pi / 2) *
            Complex.exp (-Complex.I * ((P * r : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hp_exp : Complex.exp (Complex.I * ((r * P : ℂ) - (hyperEll k : ℂ) * Real.pi / 2)) =
          Complex.exp (-Complex.I * (hyperEll k : ℂ) * Real.pi / 2) *
            Complex.exp (Complex.I * ((P * r : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hm_exp, hp_exp, ite_eq_left rfl]; dsimp [aM, aP, k, cK]; ring
    have hpwR := congrFun hpw_eq R; rw [hpw_eq, deriv_deriv_cexp_comb aM aP P R, hpwR]
    have hode_m := planeWaveMinus_free_ode P R; have hode_p := planeWavePlus_free_ode P R
    linear_combination aM * hode_m - aP * hode_p
  set Lval : ℝ := hyperEll (deg K) * (hyperEll (deg K) + 1)
  have hLval_pos : 0 < Lval := mul_pos (hyperEll_pos _) (by linarith [hyperEll_pos (deg K)])
  set cK : ℂ := Complex.I ^ (deg K + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  have hcK_norm : ‖cK‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp [cK]
    rw [norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  have hcK_pos : 0 < ‖cK‖ := by rw [hcK_norm]; positivity
  set eps : ℝ := (1 / 2 : ℝ) * (Lval * ‖cK‖)
  have heps_pos : 0 < eps := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hcent_lo.bound heps_pos)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt ((max R₀ 1 * P - hyperEll (deg K) * Real.pi / 2) /
    (2 * Real.pi))
  let θ₀ : ℝ := hyperEll (deg K) * Real.pi / 2
  let R₁ : ℝ := (θ₀ + 2 * Real.pi * n) / P
  let R₂ : ℝ := (θ₀ + Real.pi / 2 + 2 * Real.pi * n) / P
  have hR₁_ge : max R₀ 1 ≤ R₁ := by
    rw [le_div_iff₀ hP]; dsimp [θ₀]
    have hn' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hn
    linarith
  have hR₂_ge : max R₀ 1 ≤ R₂ := by
    refine hR₁_ge.trans (div_le_div_of_nonneg_right ?_ hP.le)
    linarith [Real.pi_pos]
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by positivity) hR₁_ge
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by positivity) hR₂_ge
  have hbd_eval (R : ℝ) (hR0 : R₀ ≤ R) (hRpos : 0 < R) :
      ‖Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) -
        Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) *
          S_mat K K‖ ≤ 1 / 2 := by
    have hbd := hR₀ R hR0
    have hnorm_lhs : ‖(((Lval : ℝ) : ℂ) / (R : ℂ) ^ 2) *
          shortRangePlaneWaveAsymp deg S_mat P R K K‖ =
        (Lval * ‖cK‖ * ‖Complex.exp (-Complex.I * ((R * P : ℂ) -
            (hyperEll (deg K) : ℂ) * Real.pi / 2)) -
          Complex.exp (Complex.I * ((R * P : ℂ) -
            (hyperEll (deg K) : ℂ) * Real.pi / 2)) * S_mat K K‖) * (R ^ (-2 : ℝ)) := by
      rw [shortRangePlaneWaveAsymp_def, ite_eq_left rfl, mul_one, norm_mul, norm_mul, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hLval_pos.le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hRpos.le]
      have hinv : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
        rw [Real.rpow_neg hRpos.le, Real.rpow_two]
      rw [hinv, div_eq_mul_inv]; change (Lval * (R ^ 2)⁻¹) * (‖cK‖ * _) = _; ring
    rw [hnorm_lhs, Real.norm_of_nonneg (by positivity)] at hbd
    have hscale : (Lval * ‖cK‖) * ‖Complex.exp (-Complex.I * ((R * P : ℂ) -
            (hyperEll (deg K) : ℂ) * Real.pi / 2)) -
          Complex.exp (Complex.I * ((R * P : ℂ) -
            (hyperEll (deg K) : ℂ) * Real.pi / 2)) * S_mat K K‖ ≤ (Lval * ‖cK‖) * (1 / 2) := by
      have h1 := le_of_mul_le_mul_right hbd (Real.rpow_pos_of_pos hRpos (-2 : ℝ))
      exact h1.trans_eq (by dsimp [eps]; ring)
    exact le_of_mul_le_mul_left hscale (mul_pos hLval_pos hcK_pos)
  have h1 : ‖1 - S_mat K K‖ ≤ 1 / 2 := by
    have hbd := hbd_eval R₁ ((le_max_left R₀ 1).trans hR₁_ge) hR₁_pos
    have hθ₁ : ((R₁ * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2) =
        (((2 * Real.pi * n : ℝ)) : ℂ) := by
      dsimp [R₁, θ₀]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hP.ne']; push_cast; ring
    have he1 : Complex.exp (-Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ)) = 1 := by
      rw [show -Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ) =
          -(n * (2 * Real.pi * Complex.I)) by push_cast; ring, Complex.exp_neg,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
    have he2 : Complex.exp (Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ)) = 1 := by
      rw [show Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ) =
          n * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simpa only [hθ₁, he1, he2, one_mul] using hbd
  have h2 : ‖1 + S_mat K K‖ ≤ 1 / 2 := by
    have hbd := hbd_eval R₂ ((le_max_left R₀ 1).trans hR₂_ge) hR₂_pos
    have hθ₂ : ((R₂ * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2) =
        ((Real.pi / 2 : ℂ) + ((2 * Real.pi * n : ℝ) : ℂ)) := by
      dsimp [R₂, θ₀]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hP.ne']; push_cast; ring
    have he1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℂ) + ((2 * Real.pi * n : ℝ) : ℂ))) =
        -Complex.I := by
      rw [mul_add, Complex.exp_add, show -Complex.I * ((Real.pi / 2 : ℂ)) =
          (-(Real.pi / 2) : ℂ) * Complex.I by ring,
        show -Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ) = -(n * (2 * Real.pi * Complex.I)) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one,
        show (-(Real.pi / 2) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have he2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℂ) + ((2 * Real.pi * n : ℝ) : ℂ))) =
        Complex.I := by
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi / 2 : ℂ),
        show Complex.I * (((2 * Real.pi * n : ℝ)) : ℂ) = n * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
        Complex.exp_pi_div_two_mul_I]
    have hnorm_eq : ‖(-Complex.I : ℂ) - Complex.I * S_mat K K‖ = ‖1 + S_mat K K‖ := by
      have hfac : (-Complex.I : ℂ) - Complex.I * S_mat K K = (-Complex.I) * (1 + S_mat K K) := by
        ring
      rw [hfac, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hθ₂, he1, he2, hnorm_eq] at hbd
    exact hbd
  have htwo : (2 : ℝ) ≤ 1 := by
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖(1 - S_mat K K) + (1 + S_mat K K)‖ := by ring_nf
      _ ≤ ‖1 - S_mat K K‖ + ‖1 + S_mat K K‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num
  linarith

end Papers.arxiv_2206_07374
