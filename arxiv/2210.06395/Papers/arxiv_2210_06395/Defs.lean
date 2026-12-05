/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.FredholmDeterminant.Perturbation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Core Definitions and Operator Framework for `arXiv:2210.06395`

Thermodynamic profile functions, admissible activity conditions, Euclidean solid angle, unbounded
diagonal and Borel functional calculus operators, trace-class diagonal criteria, eigenspace
multiplicities, and minimum spectral levels for Fabio Ciolli and Francesco Fidaleo,
*"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2210_06395

/-! ### 1. Thermodynamic Profiles, Activity Admissibility, and Solid Angle -/

section Profiles

/-- The generalized Planck occupation distribution $\overline{\nu}_q(\varepsilon) :=
(z^{-1} e^{\beta\varepsilon} - q)^{-1}$ (Section 2, `\eqref{pldi}`). -/
def planckDist (q β z ε : ℝ) : ℝ :=
  (z⁻¹ * Real.exp (β * ε) - q)⁻¹

theorem planckDist_def (q β z ε : ℝ) :
    planckDist q β z ε = (z⁻¹ * Real.exp (β * ε) - q)⁻¹ := (rfl)

@[simp]
theorem planckDist_zero_left (β z ε : ℝ) :
    planckDist 0 β z ε = z * Real.exp (-β * ε) := by
  rw [planckDist_def, sub_zero, mul_inv, inv_inv, neg_mul, Real.exp_neg, mul_comm]

/-- Total occupation number $n_q(\varepsilon) := g(\varepsilon)\overline{\nu}_q(\varepsilon)$ at
level $\varepsilon$ with degeneracy $g(\varepsilon)$ (Section 2, `\eqref{pldibis}`). -/
def totalOccupation (g : ℝ → ℕ) (q β z ε : ℝ) : ℝ :=
  (g ε : ℝ) * planckDist q β z ε

theorem totalOccupation_def (g : ℝ → ℕ) (q β z ε : ℝ) :
    totalOccupation g q β z ε = (g ε : ℝ) * planckDist q β z ε := (rfl)

/-- Admissibility constraint on the activity $z$ in `\eqref{constra}`: $z > 0$, and if $q > 0$
then $z < e^{\beta E_0} / q$. -/
def IsAdmissibleActivity (q β E₀ z : ℝ) : Prop :=
  0 < z ∧ (0 < q → z < Real.exp (β * E₀) / q)

theorem isAdmissibleActivity_def (q β E₀ z : ℝ) :
    IsAdmissibleActivity q β E₀ z ↔ 0 < z ∧ (0 < q → z < Real.exp (β * E₀) / q) := Iff.rfl

theorem IsAdmissibleActivity.pos {q β E₀ z : ℝ} (hz : IsAdmissibleActivity q β E₀ z) : 0 < z :=
  hz.1

theorem IsAdmissibleActivity.lt_exp_div {q β E₀ z : ℝ} (hz : IsAdmissibleActivity q β E₀ z)
    (hq : 0 < q) : z < Real.exp (β * E₀) / q := hz.2 hq

theorem IsAdmissibleActivity.mul_lt_exp {q β E₀ z : ℝ} (hz : IsAdmissibleActivity q β E₀ z)
    (hq : 0 < q) : z * q < Real.exp (β * E₀) := (lt_div_iff₀ hq).mp (hz.2 hq)

theorem IsAdmissibleActivity.mono_energy {q β E₀ E₁ z : ℝ} (hz : IsAdmissibleActivity q β E₀ z)
    (hβ : 0 ≤ β) (hE : E₀ ≤ E₁) : IsAdmissibleActivity q β E₁ z :=
  ⟨hz.1, fun hq ↦ (hz.2 hq).trans_le
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE hβ)) hq.le)⟩

theorem IsAdmissibleActivity.inv_mul_exp_sub_pos {q β E₀ ε z : ℝ}
    (hz : IsAdmissibleActivity q β E₀ z) (hβ : 0 ≤ β) (hE : E₀ ≤ ε) :
    0 < z⁻¹ * Real.exp (β * ε) - q := by
  have hz' := hz.mono_energy hβ hE
  rcases le_or_gt q 0 with hq | hq
  · exact sub_pos.mpr (lt_of_le_of_lt hq (mul_pos (inv_pos.mpr hz'.pos) (Real.exp_pos _)))
  · have hmul : z * q < Real.exp (β * ε) := hz'.mul_lt_exp hq
    have hlt : q < z⁻¹ * Real.exp (β * ε) := by
      calc q = z⁻¹ * (z * q) := by field_simp [hz'.pos.ne']
        _ < z⁻¹ * Real.exp (β * ε) := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hz'.pos)
    exact sub_pos.mpr hlt

theorem IsAdmissibleActivity.one_sub_mul_exp_pos {q β E₀ ε z : ℝ}
    (hz : IsAdmissibleActivity q β E₀ z) (hβ : 0 ≤ β) (hE : E₀ ≤ ε) :
    0 < 1 - z * q * Real.exp (-β * ε) := by
  have hz' := hz.mono_energy hβ hE
  rcases le_or_gt q 0 with hq | hq
  · have hle : z * q * Real.exp (-β * ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz'.pos.le hq)
        (Real.exp_pos _).le
    linarith
  · have hmul : z * q < Real.exp (β * ε) := hz'.mul_lt_exp hq
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, sub_pos, div_lt_one (Real.exp_pos _)]
    exact hmul

theorem planckDist_pos {q β E₀ ε z : ℝ} (hz : IsAdmissibleActivity q β E₀ z)
    (hβ : 0 ≤ β) (hE : E₀ ≤ ε) : 0 < planckDist q β z ε := by
  rw [planckDist_def]
  exact inv_pos.mpr (hz.inv_mul_exp_sub_pos hβ hE)

theorem planckDist_eq_mul_div {q β z ε : ℝ} (hz : z ≠ 0) :
    planckDist q β z ε = z * Real.exp (-β * ε) / (1 - z * q * Real.exp (-β * ε)) := by
  rw [planckDist_def, neg_mul, Real.exp_neg]
  have hexp : Real.exp (β * ε) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hz, hexp]

theorem planckDist_le_boltzmann {q β z ε : ℝ} (hz : 0 < z) (hq : q ≤ 0) :
    planckDist q β z ε ≤ z * Real.exp (-β * ε) := by
  rw [planckDist_def]
  have hden : 0 < z⁻¹ * Real.exp (β * ε) := mul_pos (inv_pos.mpr hz) (Real.exp_pos _)
  have hle : z⁻¹ * Real.exp (β * ε) ≤ z⁻¹ * Real.exp (β * ε) - q := by linarith
  have hinv := inv_anti₀ hden hle
  simpa only [mul_inv, inv_inv, neg_mul, Real.exp_neg,
    mul_comm (Real.exp (-β * ε)) z] using hinv

theorem planckDist_le_const_mul_boltzmann {q β E₀ ε z : ℝ} (hz : IsAdmissibleActivity q β E₀ z)
    (hq : 0 < q) (hβ : 0 ≤ β) (hE : E₀ ≤ ε) :
    planckDist q β z ε ≤ (z / (1 - z * q * Real.exp (-β * E₀))) * Real.exp (-β * ε) := by
  rw [planckDist_eq_mul_div hz.pos.ne']
  have hden0 : 0 < 1 - z * q * Real.exp (-β * E₀) := hz.one_sub_mul_exp_pos hβ le_rfl
  have hle_exp : Real.exp (-β * ε) ≤ Real.exp (-β * E₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hden_le : 1 - z * q * Real.exp (-β * E₀) ≤ 1 - z * q * Real.exp (-β * ε) := by
    have : z * q * Real.exp (-β * ε) ≤ z * q * Real.exp (-β * E₀) :=
      mul_le_mul_of_nonneg_left hle_exp (mul_pos hz.pos hq).le
    linarith
  have hinv : (1 - z * q * Real.exp (-β * ε))⁻¹ ≤ (1 - z * q * Real.exp (-β * E₀))⁻¹ :=
    inv_anti₀ hden0 hden_le
  have hmul : z * Real.exp (-β * ε) / (1 - z * q * Real.exp (-β * ε)) ≤
      z * Real.exp (-β * ε) / (1 - z * q * Real.exp (-β * E₀)) :=
    mul_le_mul_of_nonneg_left hinv (mul_pos hz.pos (Real.exp_pos _)).le
  refine hmul.trans_eq ?_
  ring

theorem IsAdmissibleActivity.one_add_mul_planckDist_pos {q β E₀ ε z : ℝ}
    (hz : IsAdmissibleActivity q β E₀ z) (hβ : 0 ≤ β) (hE : E₀ ≤ ε) :
    0 < 1 + q * planckDist q β z ε := by
  have hden : 0 < z⁻¹ * Real.exp (β * ε) - q := hz.inv_mul_exp_sub_pos hβ hE
  have hden2 : Real.exp (β * ε) - q * z ≠ 0 := by
    intro heq
    have h0 : z⁻¹ * Real.exp (β * ε) - q = 0 := by
      have := congrArg (fun u ↦ z⁻¹ * u) heq
      field_simp [hz.pos.ne'] at this ⊢
      linarith
    exact hden.ne' h0
  rw [planckDist_def]
  have hid : 1 + q * (z⁻¹ * Real.exp (β * ε) - q)⁻¹ =
      (z⁻¹ * Real.exp (β * ε)) / (z⁻¹ * Real.exp (β * ε) - q) := by
    field_simp [hden.ne', hz.pos.ne', hden2]
    ring
  rw [hid]
  exact div_pos (mul_pos (inv_pos.mpr hz.pos) (Real.exp_pos _)) hden

/-- Single-level integrand of the $q$-entropy functional `\eqref{0entc}` / `\eqref{000entc}`. -/
def qEntropyIntegrand (q ν : ℝ) : ℝ :=
  if q = 0 then ν * (1 - Real.log ν)
  else ((1 + q * ν) / q) * Real.log (1 + q * ν) - ν * Real.log ν

theorem qEntropyIntegrand_def (q ν : ℝ) :
    qEntropyIntegrand q ν =
      if q = 0 then ν * (1 - Real.log ν)
      else ((1 + q * ν) / q) * Real.log (1 + q * ν) - ν * Real.log ν := (rfl)

@[simp]
theorem qEntropyIntegrand_zero (ν : ℝ) :
    qEntropyIntegrand 0 ν = ν * (1 - Real.log ν) := by
  simp [qEntropyIntegrand_def]

theorem qEntropyIntegrand_of_ne_zero {q : ℝ} (hq : q ≠ 0) (ν : ℝ) :
    qEntropyIntegrand q ν = ((1 + q * ν) / q) * Real.log (1 + q * ν) - ν * Real.log ν := by
  rw [qEntropyIntegrand_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]

/-- The $q$-entropy functional $S_q(\{\nu(\varepsilon)\})$ over a set `s` of energy levels
with degeneracies `g` and Boltzmann constant `kB` (`\eqref{0entc}`, `\eqref{000entc}`). -/
def qEntropyFunctional (kB : ℝ) (g : ℝ → ℕ) (s : Set ℝ) (q : ℝ) (ν : ℝ → ℝ) : ℝ :=
  kB * ∑' ε : s, (g ε.1 : ℝ) * qEntropyIntegrand q (ν ε.1)

theorem qEntropyFunctional_def (kB : ℝ) (g : ℝ → ℕ) (s : Set ℝ) (q : ℝ) (ν : ℝ → ℝ) :
    qEntropyFunctional kB g s q ν =
      kB * ∑' ε : s, (g ε.1 : ℝ) * qEntropyIntegrand q (ν ε.1) := (rfl)

/-- Mean equilibrium entropy $S_q(\beta, z)$ evaluated at $\nu(\varepsilon) =
\overline{\nu}_q(\varepsilon)$ (`\eqref{entc9}`). -/
def meanEntropy (kB : ℝ) (g : ℝ → ℕ) (s : Set ℝ) (q β z : ℝ) : ℝ :=
  qEntropyFunctional kB g s q (planckDist q β z)

theorem meanEntropy_def (kB : ℝ) (g : ℝ → ℕ) (s : Set ℝ) (q β z : ℝ) :
    meanEntropy kB g s q β z = qEntropyFunctional kB g s q (planckDist q β z) := (rfl)

/-- Landau-potential spectral action profile $f_{\mathrm{LP}}$ as a function of energy $\varepsilon$
(Section 3). -/
def fLandauPotential (h q β z ε : ℝ) : ℝ :=
  if q = 0 then z * h * Real.exp (-β * ε)
  else -(h / q) * Real.log (1 - z * q * Real.exp (-β * ε))

theorem fLandauPotential_def (h q β z ε : ℝ) :
    fLandauPotential h q β z ε =
      if q = 0 then z * h * Real.exp (-β * ε)
      else -(h / q) * Real.log (1 - z * q * Real.exp (-β * ε)) := (rfl)

@[simp]
theorem fLandauPotential_zero (h β z ε : ℝ) :
    fLandauPotential h 0 β z ε = z * h * Real.exp (-β * ε) := by
  simp [fLandauPotential_def]

theorem fLandauPotential_of_ne_zero {q : ℝ} (hq : q ≠ 0) (h β z ε : ℝ) :
    fLandauPotential h q β z ε = -(h / q) * Real.log (1 - z * q * Real.exp (-β * ε)) := by
  rw [fLandauPotential_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hq)]

/-- Particle-number spectral action profile $f_{\mathrm{Number}}(\varepsilon) :=
h\,\overline{\nu}_q(\varepsilon)$ (Section 3). -/
def fNumber (h q β z ε : ℝ) : ℝ :=
  h * planckDist q β z ε

theorem fNumber_def (h q β z ε : ℝ) :
    fNumber h q β z ε = h * planckDist q β z ε := (rfl)

/-- Energy spectral action profile $f_{\mathrm{En}}(\varepsilon) :=
\overline{\nu}_q(\varepsilon)\,\varepsilon$ (Section 3). -/
def fEnergy (q β z ε : ℝ) : ℝ :=
  planckDist q β z ε * ε

theorem fEnergy_def (q β z ε : ℝ) :
    fEnergy q β z ε = planckDist q β z ε * ε := (rfl)

/-- Entropy spectral action profile $f_{\mathrm{Ent}}(\varepsilon)$ evaluated at
$\overline{\nu}_q(\varepsilon)$ (Section 3). -/
def fEntropy (q β z ε : ℝ) : ℝ :=
  qEntropyIntegrand q (planckDist q β z ε)

theorem fEntropy_def (q β z ε : ℝ) :
    fEntropy q β z ε = qEntropyIntegrand q (planckDist q β z ε) := (rfl)

/-- The $(d-1)$-dimensional surface area $\Omega_d$ of the unit sphere
$S^{d-1} \subset \mathbb{R}^d$ for $d \ge 1$ (and $0$ for $d = 0$), backed by
`TauCeti.roundSphereVolume`. -/
def solidAngle (d : ℕ) : ℝ :=
  if d = 0 then 0 else TauCeti.roundSphereVolume (d - 1)

theorem solidAngle_def (d : ℕ) :
    solidAngle d = if d = 0 then 0 else TauCeti.roundSphereVolume (d - 1) := (rfl)

theorem solidAngle_of_pos {d : ℕ} (hd : 0 < d) :
    solidAngle d = TauCeti.roundSphereVolume (d - 1) := by
  rw [solidAngle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd.ne')]

theorem solidAngle_pos {d : ℕ} (hd : 0 < d) : 0 < solidAngle d := by
  rw [solidAngle_of_pos hd]
  exact TauCeti.roundSphereVolume_pos (d - 1)

theorem solidAngle_eq_two_mul_pi_rpow_div_Gamma {d : ℕ} (hd : 0 < d) :
    solidAngle d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [solidAngle_of_pos hd, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  rw [hcast]

@[simp]
theorem solidAngle_one : solidAngle 1 = 2 := by
  rw [solidAngle_eq_two_mul_pi_rpow_div_Gamma one_pos, Nat.cast_one,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

@[simp]
theorem solidAngle_two : solidAngle 2 = 2 * Real.pi := by
  rw [solidAngle_eq_two_mul_pi_rpow_div_Gamma (by norm_num), Nat.cast_two,
    div_self two_ne_zero, Real.rpow_one, Real.Gamma_one, div_one]

@[simp]
theorem solidAngle_three : solidAngle 3 = 4 * Real.pi := by
  rw [solidAngle_eq_two_mul_pi_rpow_div_Gamma (by norm_num)]
  have h32 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hp : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [h32, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [hG, hp]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

end Profiles

/-! ### 2. Unbounded Operator Functional Calculus and Trace-Class Criteria -/

section OperatorCalculus

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Bounded Borel symbol induced by a measurable bounded real function `φ : ℝ → ℝ`. -/
def boundedRealSymbol (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun t : ℝ ↦ (φ t : ℂ))
    (Complex.continuous_ofReal.measurable.comp hφ_meas)
    ⟨hφ_bdd.choose, hφ_bdd.choose_spec.1, fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hφ_bdd.choose_spec.2 t⟩

@[simp]
theorem boundedRealSymbol_apply (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M) (t : ℝ) :
    boundedRealSymbol φ hφ_meas hφ_bdd t = (φ t : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

/-- Bounded Borel functional calculus `φ(H)` for a self-adjoint operator `H : ℋ →ₗ.[ℂ] ℋ`
and bounded measurable real symbol `φ : ℝ → ℝ`. -/
def realBorelOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (boundedRealSymbol φ hφ_meas hφ_bdd)

theorem realBorelOp_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M) :
    realBorelOp H hH φ hφ_meas hφ_bdd =
      (H.realSpectralPVM hH).integral (boundedRealSymbol φ hφ_meas hφ_bdd) := (rfl)

theorem realBorelOp_eigenbasis {κ : Type*} (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M)
    (k : κ) :
    realBorelOp H hH φ hφ_meas hφ_bdd (b k) = (φ (lam k) : ℂ) • b k := by
  rw [realBorelOp_def, LinearPMap.integral_realSpectralPVM_eigenbasis hH b hb,
    boundedRealSymbol_apply]

theorem isSelfAdjoint_realBorelOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |φ t| ≤ M) :
    IsSelfAdjoint (realBorelOp H hH φ hφ_meas hφ_bdd) := by
  rw [realBorelOp_def, isSelfAdjoint_iff, ← map_star]
  congr 1
  ext t
  simp

private lemma bounded_indicator_Ici (φ : ℝ → ℝ)
    (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |(Set.Ici (0 : ℝ)).indicator φ t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hφ_bdd
  refine ⟨M, hM0, fun t ↦ ?_⟩
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem ht]; exact hM t ht
  · rw [Set.indicator_of_notMem ht, abs_zero]; exact hM0

/-- Bounded Borel functional calculus `φ(H)` for a self-adjoint operator `H` with `φ` bounded on
`[0, ∞)`, obtained by integrating `Set.indicator (Set.Ici 0) φ` against `H.realSpectralPVM hH`. -/
def nonnegBorelOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M) : ℋ →L[ℂ] ℋ :=
  realBorelOp H hH ((Set.Ici (0 : ℝ)).indicator φ) (hφ_meas.indicator measurableSet_Ici)
    (bounded_indicator_Ici φ hφ_bdd)

theorem nonnegBorelOp_eq_realBorelOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M)
    (hφ_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |(Set.Ici (0 : ℝ)).indicator φ t| ≤ M) :
    nonnegBorelOp H hH φ hφ_meas hφ_bdd =
      realBorelOp H hH ((Set.Ici (0 : ℝ)).indicator φ) (hφ_meas.indicator measurableSet_Ici)
        hφ_bdd' := (rfl)

theorem isSelfAdjoint_nonnegBorelOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M) :
    IsSelfAdjoint (nonnegBorelOp H hH φ hφ_meas hφ_bdd) := by
  rw [nonnegBorelOp_eq_realBorelOp H hH φ hφ_meas hφ_bdd (bounded_indicator_Ici φ hφ_bdd)]
  exact isSelfAdjoint_realBorelOp H hH _ _ _

theorem nonnegBorelOp_eigenbasis {κ : Type*} (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hnn : H.IsNonnegative) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M)
    (k : κ) :
    nonnegBorelOp H hH φ hφ_meas hφ_bdd (b k) = (φ (lam k) : ℂ) • b k := by
  obtain ⟨hk, hbk⟩ := hb k
  have hlam : 0 ≤ lam k := by
    have h0 : 0 ≤ RCLike.re ⟪(b k : ℋ), H ⟨b k, hk⟩⟫_ℂ := hnn.re_inner_nonneg ⟨b k, hk⟩
    rw [hbk, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h0
    simpa using h0
  rw [nonnegBorelOp_eq_realBorelOp H hH φ hφ_meas hφ_bdd (bounded_indicator_Ici φ hφ_bdd),
    realBorelOp_eigenbasis H hH b hb, Set.indicator_of_mem hlam]

/-- Heat semigroup operator $e^{-\beta H}$ for $\beta \ge 0$ via functional calculus on
`[0, ∞)`. -/
def expNegOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) : ℋ →L[ℂ] ℋ :=
  nonnegBorelOp H hH (fun t ↦ Real.exp (-β * t))
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    ⟨1, zero_le_one, fun t ht ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith⟩

theorem expNegOp_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    expNegOp H hH hβ =
      nonnegBorelOp H hH (fun t ↦ Real.exp (-β * t))
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
        ⟨1, zero_le_one, fun t ht ↦ by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith⟩ := (rfl)

theorem expNegOp_eigenbasis {κ : Type*} (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hnn : H.IsNonnegative) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {β : ℝ} (hβ : 0 ≤ β) (k : κ) :
    expNegOp H hH hβ (b k) = (Real.exp (-β * lam k) : ℂ) • b k := by
  rw [expNegOp_def]
  exact nonnegBorelOp_eigenbasis H hH hnn b hb _ _ _ k

/-- Canonical trace-class ideal membership `T ∈ S₁(ℋ)`. -/
def IsTraceClass (T : ℋ →L[ℂ] ℋ) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule

theorem isTraceClass_def (T : ℋ →L[ℂ] ℋ) :
    IsTraceClass T ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ ℋ).finiteSubmodule :=
  Iff.rfl

theorem isTraceClass_iff_nuclearENorm_lt_top (T : ℋ →L[ℂ] ℋ) :
    IsTraceClass T ↔ T.nuclearENorm < ∞ := by
  rw [isTraceClass_def, ← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top]

/-- Trace-class condition on $e^{-\beta H}$ at a fixed $\beta \ge 0$. -/
def IsExpTraceClassAt (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  IsTraceClass (expNegOp H hH hβ)

theorem isExpTraceClassAt_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    IsExpTraceClassAt H hH hβ ↔ IsTraceClass (expNegOp H hH hβ) := Iff.rfl

/-- Standing trace-class assumption of Section 2: $e^{-\beta H}$ is trace-class for every
$\beta > 0$. -/
def IsExpTraceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) : Prop :=
  ∀ β : ℝ, (hβ : 0 < β) → IsExpTraceClassAt H hH hβ.le

theorem isExpTraceClass_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) :
    IsExpTraceClass H hH ↔ ∀ β : ℝ, (hβ : 0 < β) → IsExpTraceClassAt H hH hβ.le := Iff.rfl

/-- Partition function $\zeta(\beta) := \mathrm{Tr}(e^{-\beta H})$ (Section 2). -/
def partitionFunction (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) : ℝ :=
  (expNegOp H hH hβ).operatorTrace.re

theorem partitionFunction_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction H hH hβ = (expNegOp H hH hβ).operatorTrace.re := (rfl)

theorem isTraceClass_of_hilbertBasis_diagonal {κ : Type*} {T : ℋ →L[ℂ] ℋ}
    (b : HilbertBasis κ ℂ ℋ) {c : κ → ℂ} (hc : Summable fun k ↦ ‖c k‖)
    (hT : ∀ k, T (b k) = c k • b k) :
    IsTraceClass T := by
  rw [isTraceClass_iff_nuclearENorm_lt_top]
  exact (ContinuousLinearMap.fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hc hT).1

theorem operatorTrace_of_hilbertBasis_diagonal {κ : Type*} {T : ℋ →L[ℂ] ℋ}
    (b : HilbertBasis κ ℂ ℋ) {c : κ → ℂ} (hc : Summable fun k ↦ ‖c k‖)
    (hT : ∀ k, T (b k) = c k • b k) :
    T.operatorTrace = ∑' k : κ, c k := by
  have htc : IsTraceClass T := isTraceClass_of_hilbertBasis_diagonal b hc hT
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
  refine tsum_congr fun k ↦ ?_
  rw [hT k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
  simp

theorem summable_of_hilbertBasis_diagonal_isTraceClass {κ : Type*} {T : ℋ →L[ℂ] ℋ}
    (hT : IsTraceClass T) (b : HilbertBasis κ ℂ ℋ) {c : κ → ℂ}
    (hdiag : ∀ k, T (b k) = c k • b k) :
    Summable fun k : κ ↦ ‖c k‖ := by
  have hs := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT b
  refine hs.congr fun k ↦ ?_
  rw [hdiag k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
  simp

theorem isTraceClass_nonnegBorelOp_of_hilbertBasis {κ : Type*} (H : ℋ →ₗ.[ℂ] ℋ)
    (hH : IsSelfAdjoint H) (hnn : H.IsNonnegative) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M)
    (hs : Summable fun k : κ ↦ |φ (lam k)|) :
    IsTraceClass (nonnegBorelOp H hH φ hφ_meas hφ_bdd) :=
  isTraceClass_of_hilbertBasis_diagonal b
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs)
    (fun k ↦ nonnegBorelOp_eigenbasis H hH hnn b hb φ hφ_meas hφ_bdd k)

theorem operatorTrace_nonnegBorelOp_of_hilbertBasis {κ : Type*} (H : ℋ →ₗ.[ℂ] ℋ)
    (hH : IsSelfAdjoint H) (hnn : H.IsNonnegative) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M)
    (hs : Summable fun k : κ ↦ |φ (lam k)|) :
    (nonnegBorelOp H hH φ hφ_meas hφ_bdd).operatorTrace = ((∑' k : κ, φ (lam k) : ℝ) : ℂ) := by
  have htr := operatorTrace_of_hilbertBasis_diagonal b
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs)
    (fun k ↦ nonnegBorelOp_eigenbasis H hH hnn b hb φ hφ_meas hφ_bdd k)
  rw [htr, Complex.ofReal_tsum]

end OperatorCalculus

/-! ### 3. Spectrum, Multiplicities, Minimum Eigenvalue, and Diagonal Operators -/

section SpectrumAndMultiplicity

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

omit [CompleteSpace ℋ] in
theorem IsNonnegative.eigval_nonneg {H : ℋ →ₗ.[ℂ] ℋ} (hnn : H.IsNonnegative) {r : ℝ}
    {v : ℋ} (hv : v ≠ 0) (hv_dom : v ∈ H.domain) (heig : H ⟨v, hv_dom⟩ = (r : ℂ) • v) :
    0 ≤ r := by
  have h0 : 0 ≤ RCLike.re ⟪v, H ⟨v, hv_dom⟩⟫_ℂ := hnn.re_inner_nonneg ⟨v, hv_dom⟩
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K] at h0
  simp only [RCLike.re_to_complex, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h0
  exact nonneg_of_mul_nonneg_left h0 (pow_pos (norm_pos_iff.mpr hv) 2)

theorem spectrum_real_eq_range_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ)
    {lam : κ → ℝ} (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    Complex.ofReal ⁻¹' H.spectrum = Set.range lam := by
  ext r
  simp only [Set.mem_preimage, LinearPMap.mem_spectrum_iff]
  constructor
  · intro hr_spec
    by_contra hr_not
    have hr_ne : ∀ k : κ, r ≠ lam k := fun k h ↦ hr_not ⟨k, h.symm⟩
    have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
    have hc_pos : ∃ c > 0, ∀ k : κ, c ≤ |r - lam k| := by
      by_cases hne : (Set.univ : Set κ).Nonempty
      · have hfin : {k : κ | |lam k| ≤ |r| + 1}.Finite := by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorth.finite_le (|r| + 1)
        by_cases hball : ∃ k : κ, |lam k| ≤ |r| + 1
        · obtain ⟨k₀, -, hk₀_min⟩ :=
            Finset.exists_min_image hfin.toFinset (fun k ↦ |r - lam k|)
              (let ⟨k, hk⟩ := hball; ⟨k, hfin.mem_toFinset.mpr hk⟩)
          refine ⟨min 1 |r - lam k₀|, lt_min one_pos (abs_pos.mpr (sub_ne_zero.mpr (hr_ne k₀))),
            fun k ↦ ?_⟩
          by_cases hk : |lam k| ≤ |r| + 1
          · exact (min_le_right _ _).trans (hk₀_min k (hfin.mem_toFinset.mpr hk))
          · push Not at hk
            exact (min_le_left _ _).trans (by
              have : |lam k| - |r| ≤ |lam k - r| := abs_sub_abs_le_abs_sub _ _
              rw [abs_sub_comm] at this
              linarith)
        · push Not at hball
          refine ⟨1, one_pos, fun k ↦ ?_⟩
          have : |lam k| - |r| ≤ |lam k - r| := abs_sub_abs_le_abs_sub _ _
          rw [abs_sub_comm] at this
          linarith [hball k]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty κ := ⟨fun k ↦ Set.notMem_empty k (hne ▸ Set.mem_univ k)⟩
        exact ⟨1, one_pos, fun k ↦ isEmptyElim k⟩
    obtain ⟨c, hc0, hcl⟩ := hc_pos
    have hbound : ∀ x : H.domain, c * ‖(x : ℋ)‖ ≤ ‖(r : ℂ) • (x : ℋ) - H x‖ := by
      intro x
      have hcoef (k : κ) :
          ⟪b k, (r : ℂ) • (x : ℋ) - H x⟫_ℂ = ((r - lam k : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := by
        obtain ⟨hk, hbk⟩ := hb k
        have hsym := hH.isFormalAdjoint ⟨b k, hk⟩ x
        rw [inner_sub_right, inner_smul_right, ← hsym, hbk, inner_smul_left,
          starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      have hsq : (c * ‖(x : ℋ)‖) ^ 2 ≤ ‖(r : ℂ) • (x : ℋ) - H x‖ ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) ((b.hasSum_norm_sq_inner (x : ℋ)).mul_left (c ^ 2))
          (b.hasSum_norm_sq_inner ((r : ℂ) • (x : ℋ) - H x))
        rw [hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hc2 : c ^ 2 ≤ (r - lam k) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hc0.le (hcl k) 2
        exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (mul_nonneg hc0.le (norm_nonneg _)) (norm_nonneg _)
        two_ne_zero).1 hsq
    exact hr_spec (hH.mem_resolventSet_of_norm_le hc0 hbound)
  · rintro ⟨k, rfl⟩ hr_res
    obtain ⟨hk, hbk⟩ := hb k
    have hz : (⟨b k, hk⟩ : H.domain) = 0 :=
      LinearPMap.eq_zero_of_apply_eq_smul hr_res ⟨b k, hk⟩ hbk
    exact b.orthonormal.ne_zero k (congrArg Subtype.val hz)

theorem realSpectralPVM_Iio_zero_eq_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hnn : H.IsNonnegative) :
    (H.realSpectralPVM hH).proj (Set.Iio (0 : ℝ)) measurableSet_Iio = 0 := by
  refine LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hH measurableSet_Iio ?_
  rw [Set.disjoint_left]
  intro r hr_lt hr_spec
  change r < 0 at hr_lt
  rw [Set.mem_preimage, LinearPMap.mem_spectrum_iff] at hr_spec
  have hr_mem : (r : ℂ) ∈ H.resolventSet := by
    refine hH.mem_resolventSet_of_norm_le (c := -r) (neg_pos.mpr hr_lt) fun x ↦ ?_
    have him : 0 ≤ RCLike.re ⟪(x : ℋ), H x⟫_ℂ := hnn.re_inner_nonneg x
    have hfa := hH.isFormalAdjoint
    have hcross := hfa.re_inner_smul_self_apply (r : ℂ) x
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hcross him
    have hsq : (-r * ‖(x : ℋ)‖) ^ 2 ≤ ‖(r : ℂ) • (x : ℋ) - H x‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, RCLike.re_to_complex, hcross, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg hr_lt, mul_pow]
      have hprod : 0 ≤ (-r) * RCLike.re ⟪(x : ℋ), H x⟫_ℂ :=
        mul_nonneg (neg_pos.mpr hr_lt).le him
      nlinarith [sq_nonneg ‖H x‖]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (neg_pos.mpr hr_lt).le (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).1 hsq
  exact hr_spec hr_mem

/-- Spectral eigenspace $P_\varepsilon(\mathcal{H})$ for a real spectral value $\varepsilon$. -/
def eigenspace (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) : Submodule ℂ ℋ :=
  LinearMap.range
    ((H.realSpectralPVM hH).proj {ε} (MeasurableSet.singleton ε) : ℋ →ₗ[ℂ] ℋ)

theorem eigenspace_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    eigenspace H hH ε =
      LinearMap.range
        ((H.realSpectralPVM hH).proj {ε} (MeasurableSet.singleton ε) : ℋ →ₗ[ℂ] ℋ) :=
  (rfl)

/-- Multiplicity $g(\varepsilon) := \dim \mathrm{Ran}(P_\varepsilon)$ of eigenvalue $\varepsilon$
(Section 2). -/
def eigenMultiplicity (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) : ℕ :=
  Module.finrank ℂ (eigenspace H hH ε)

theorem eigenMultiplicity_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    eigenMultiplicity H hH ε = Module.finrank ℂ (eigenspace H hH ε) := (rfl)

omit [CompleteSpace ℋ] in
private lemma finite_fiber_of_hasCompactResolvent {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    {k : κ | lam k = ε}.Finite := by
  have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
  refine (hnorth.finite_le |ε|).subset fun k hk ↦ ?_
  change ‖(lam k : ℂ)‖ ≤ |ε|
  rw [hk, Complex.norm_real, Real.norm_eq_abs]

private lemma proj_singleton_apply_basis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) (k : κ) :
    (H.realSpectralPVM hH).proj {ε} (MeasurableSet.singleton ε) (b k) =
      if lam k = ε then b k else 0 := by
  rw [LinearPMap.realSpectralPVM_eq_eigenbasisPVM hH b hb,
    TauCeti.ProjValMeasure.eigenbasisPVM_proj_basis]
  by_cases h : lam k = ε
  · simp [h]
  · simp [h]

theorem eigenspace_eq_span_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    eigenspace H hH ε = Submodule.span ℂ (b '' {k : κ | lam k = ε}) := by
  classical
  have hfin := finite_fiber_of_hasCompactResolvent hc b hb ε
  let s : Finset κ := hfin.toFinset
  let T : ℋ →L[ℂ] ℋ := (H.realSpectralPVM hH).proj {ε} (MeasurableSet.singleton ε)
  have hT_zero : ∀ k ∉ s, T (b k) = 0 := fun k hk ↦ by
    have hne : lam k ≠ ε := fun h ↦ hk (hfin.mem_toFinset.mpr h)
    rw [proj_singleton_apply_basis hH b hb ε k, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rw [eigenspace_def]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hsum := T.hasSum (b.hasSum_repr x)
    rw [ContinuousLinearMap.coe_coe, hsum.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [map_smul, hT_zero k hk, smul_zero])]
    exact Submodule.sum_mem _ fun k hk ↦ by
      rw [map_smul]
      have hkeq : lam k = ε := hfin.mem_toFinset.mp hk
      have hTk : T (b k) = b k := by
        rw [proj_singleton_apply_basis hH b hb ε k, ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h)]
      rw [hTk]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkeq, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨b k, ?_⟩
    change T (b k) = b k
    have hkeq : lam k = ε := hk
    rw [proj_singleton_apply_basis hH b hb ε k, ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h)]

theorem finiteDimensional_eigenspace {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (ε : ℝ) :
    FiniteDimensional ℂ (eigenspace H hH ε) := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  rw [eigenspace_eq_span_of_hilbertBasis hH hc b hb ε]
  exact Module.Finite.span_of_finite ℂ ((finite_fiber_of_hasCompactResolvent hc b hb ε).image b)

theorem eigenMultiplicity_eq_ncard_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    eigenMultiplicity H hH ε = Set.ncard {k : κ | lam k = ε} := by
  classical
  have hfin := finite_fiber_of_hasCompactResolvent hc b hb ε
  let _inst : Fintype {k : κ // lam k = ε} := hfin.fintype
  have hspan :
      eigenspace H hH ε =
        Submodule.span ℂ (Set.range fun p : {k : κ // lam k = ε} ↦ b p.1) := by
    rw [eigenspace_eq_span_of_hilbertBasis hH hc b hb ε]
    congr 1; ext y; simp
  have hlin : LinearIndependent ℂ (fun p : {k : κ // lam k = ε} ↦ b p.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.coe_injective
  rw [eigenMultiplicity_def, hspan, finrank_span_eq_card hlin]
  rw [Set.ncard_eq_toFinset_card {k : κ | lam k = ε} hfin]
  exact Fintype.card_of_subtype hfin.toFinset fun k ↦ hfin.mem_toFinset

theorem tsum_eigenMultiplicity_mul_eq_tsum_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {f : ℝ → ℝ} (hf : Summable fun k : κ ↦ f (lam k)) :
    (∑' ε : (Complex.ofReal ⁻¹' H.spectrum), (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1) =
      ∑' k : κ, f (lam k) := by
  classical
  have hS : (Complex.ofReal ⁻¹' H.spectrum) = Set.range lam :=
    spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  let e1 : (Σ ε : ℝ, {k : κ // lam k = ε}) ≃ κ := Equiv.sigmaFiberEquiv lam
  have hs1 : Summable (fun p : (Σ ε : ℝ, {k : κ // lam k = ε}) ↦ f (lam (e1 p))) :=
    e1.summable_iff.mpr hf
  have hsig : (fun p : (Σ ε : ℝ, {k : κ // lam k = ε}) ↦ f (lam (e1 p))) =
      fun p ↦ f p.1 := by
    ext ⟨ε, ⟨k, hk⟩⟩; exact congrArg f hk
  rw [hsig] at hs1
  have hts1 : (∑' k : κ, f (lam k)) = ∑' (ε : ℝ), ∑' _ : {k : κ // lam k = ε}, f ε := by
    rw [← e1.tsum_eq]
    simp_rw [hsig]
    exact hs1.tsum_sigma' (fun ε ↦ (hs1.sigma_factor ε))
  rw [hts1]
  let eS : ↥(Complex.ofReal ⁻¹' H.spectrum) ≃ ↥(Set.range lam) :=
    Equiv.subtypeEquiv (Equiv.refl ℝ) fun x ↦ by simp [hS]
  have hspec_eq :
      (∑' ε : (Complex.ofReal ⁻¹' H.spectrum), (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1) =
      ∑' ε : ℝ, if ε ∈ Set.range lam then (eigenMultiplicity H hH ε : ℝ) * f ε else 0 := by
    have he1 :
        (∑' ε : (Complex.ofReal ⁻¹' H.spectrum), (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1) =
        ∑' ε : ↥(Set.range lam), (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1 :=
      (eS.symm.tsum_eq (fun ε : ↥(Complex.ofReal ⁻¹' H.spectrum) ↦
        (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1)).symm
    rw [he1]
    exact tsum_subtype (Set.range lam) (fun ε ↦ (eigenMultiplicity H hH ε : ℝ) * f ε)
  rw [hspec_eq]
  refine tsum_congr fun ε ↦ ?_
  by_cases hε : ε ∈ Set.range lam
  · simp only [hε, ↓reduceIte]
    have hfin := finite_fiber_of_hasCompactResolvent hc b hb ε
    let _inst : Fintype {k : κ // lam k = ε} := hfin.fintype
    have hcard : Fintype.card {k : κ // lam k = ε} = hfin.toFinset.card :=
      Fintype.card_of_subtype hfin.toFinset fun k ↦ hfin.mem_toFinset
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      eigenMultiplicity_eq_ncard_of_hilbertBasis hH hc b hb ε,
      Set.ncard_eq_toFinset_card _ hfin, hcard]
  · simp only [hε, ↓reduceIte]
    have hempty : IsEmpty {k : κ // lam k = ε} := ⟨fun ⟨k, hk⟩ ↦ hε ⟨k, hk⟩⟩
    rw [tsum_empty]

theorem summable_eigenMultiplicity_mul_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {f : ℝ → ℝ} (hf : Summable fun k : κ ↦ ‖f (lam k)‖) :
    Summable fun ε : (Complex.ofReal ⁻¹' H.spectrum) ↦
      (eigenMultiplicity H hH ε.1 : ℝ) * f ε.1 := by
  classical
  let e1 : (Σ ε : ℝ, {k : κ // lam k = ε}) ≃ κ := Equiv.sigmaFiberEquiv lam
  have hs1 : Summable (fun p : (Σ ε : ℝ, {k : κ // lam k = ε}) ↦ ‖f (lam (e1 p))‖) :=
    e1.summable_iff.mpr hf
  have hsig : (fun p : (Σ ε : ℝ, {k : κ // lam k = ε}) ↦ ‖f (lam (e1 p))‖) =
      fun p ↦ ‖f p.1‖ := by
    ext ⟨ε, ⟨k, hk⟩⟩; exact congrArg (fun x ↦ ‖f x‖) hk
  rw [hsig] at hs1
  have hs_sigma : Summable (fun ε : ℝ ↦ ∑' _ : {k : κ // lam k = ε}, ‖f ε‖) := hs1.sigma
  have h_eq : (fun ε : ℝ ↦ ∑' _ : {k : κ // lam k = ε}, ‖f ε‖) =
      fun ε : ℝ ↦ ‖(eigenMultiplicity H hH ε : ℝ) * f ε‖ := by
    ext ε
    have hfin := finite_fiber_of_hasCompactResolvent hc b hb ε
    let _inst : Fintype {k : κ // lam k = ε} := hfin.fintype
    have hcard : Fintype.card {k : κ // lam k = ε} = hfin.toFinset.card :=
      Fintype.card_of_subtype hfin.toFinset fun k ↦ hfin.mem_toFinset
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
      Real.norm_natCast, eigenMultiplicity_eq_ncard_of_hilbertBasis hH hc b hb ε,
      Set.ncard_eq_toFinset_card _ hfin, hcard]
  rw [h_eq] at hs_sigma
  exact hs_sigma.of_norm.comp_injective Subtype.coe_injective

/-- Minimum spectral value $\min \sigma(H)$ for a nontrivial nonnegative self-adjoint operator
with compact resolvent. -/
def minEigenvalue (H : ℋ →ₗ.[ℂ] ℋ) (_hH : IsSelfAdjoint H) (_hc : H.HasCompactResolvent)
    (_hnn : H.IsNonnegative) : ℝ :=
  sInf (Complex.ofReal ⁻¹' H.spectrum)

theorem minEigenvalue_def (H : ℋ →ₗ.[ℂ] ℋ) (_hH : IsSelfAdjoint H) (_hc : H.HasCompactResolvent)
    (_hnn : H.IsNonnegative) :
    minEigenvalue H _hH _hc _hnn = sInf (Complex.ofReal ⁻¹' H.spectrum) := (rfl)

omit [CompleteSpace ℋ] in
private lemma exists_min_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ}
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) [Nontrivial ℋ] :
    ∃ k₀ : κ, ∀ k : κ, lam k₀ ≤ lam k := by
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ℋ
    have hx : x = 0 := by rw [← (b.hasSum_repr x).tsum_eq, tsum_empty]
    have hy : y = 0 := by rw [← (b.hasSum_repr y).tsum_eq, tsum_empty]
    exact hxy (hx.trans hy.symm)
  obtain ⟨k₁⟩ := hne
  have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
  have hnonneg : ∀ k, 0 ≤ lam k := fun k ↦ by
    obtain ⟨hk, hbk⟩ := hb k
    exact IsNonnegative.eigval_nonneg hnn (b.orthonormal.ne_zero k) hk hbk
  have hfin : {k : κ | lam k ≤ lam k₁}.Finite := by
    refine (hnorth.finite_le |lam k₁|).subset fun k hk ↦ ?_
    change ‖(lam k : ℂ)‖ ≤ |lam k₁|
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg k), abs_of_nonneg (hnonneg k₁)]
    exact hk
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image hfin.toFinset lam
    ⟨k₁, hfin.mem_toFinset.mpr (le_rfl : lam k₁ ≤ lam k₁)⟩
  refine ⟨k₀, fun k ↦ ?_⟩
  by_cases hk : lam k ≤ lam k₁
  · exact hk₀ k (hfin.mem_toFinset.mpr hk)
  · exact (hk₀ k₁ (hfin.mem_toFinset.mpr (le_rfl : lam k₁ ≤ lam k₁))).trans (not_le.mp hk).le

theorem minEigenvalue_mem_spectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ] :
    (minEigenvalue H hH hc hnn : ℂ) ∈ H.spectrum := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  obtain ⟨k₀, hk₀⟩ := exists_min_of_hilbertBasis hc hnn b hb
  have hS := spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  have hsInf : minEigenvalue H hH hc hnn = lam k₀ := by
    rw [minEigenvalue_def, hS]
    exact le_antisymm (csInf_le ⟨lam k₀, by rintro _ ⟨k, rfl⟩; exact hk₀ k⟩ ⟨k₀, rfl⟩)
      (le_csInf ⟨lam k₀, ⟨k₀, rfl⟩⟩ fun _ ⟨k, hk⟩ ↦ hk ▸ hk₀ k)
  rw [hsInf, ← Set.mem_preimage, hS]
  exact Set.mem_range_self k₀

theorem minEigenvalue_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent)
    (hnn : H.IsNonnegative) [Nontrivial ℋ] {ε : ℝ} (hε : (ε : ℂ) ∈ H.spectrum) :
    minEigenvalue H hH hc hnn ≤ ε := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  obtain ⟨k₀, hk₀⟩ := exists_min_of_hilbertBasis hc hnn b hb
  have hS := spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  rw [minEigenvalue_def]
  exact csInf_le ⟨lam k₀, by rintro r hr; rw [hS] at hr; obtain ⟨k, rfl⟩ := hr; exact hk₀ k⟩ hε

theorem minEigenvalue_nonneg {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ] :
    0 ≤ minEigenvalue H hH hc hnn := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hS := spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  have hmem : minEigenvalue H hH hc hnn ∈ Set.range lam := by
    rw [← hS]
    exact minEigenvalue_mem_spectrum hH hc hnn
  obtain ⟨k, hk⟩ := hmem
  obtain ⟨hk_dom, hbk⟩ := hb k
  rw [← hk]
  exact IsNonnegative.eigval_nonneg hnn (b.orthonormal.ne_zero k) hk_dom hbk

theorem minEigenvalue_le_of_hilbertBasis {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) [Nontrivial ℋ] (k : κ) :
    minEigenvalue H hH hc hnn ≤ lam k := by
  refine minEigenvalue_le hH hc hnn ?_
  rw [← Set.mem_preimage, spectrum_real_eq_range_of_hilbertBasis hH hc b hb]
  exact Set.mem_range_self k

end SpectrumAndMultiplicity

/-! ### 4. Diagonal Unbounded Self-Adjoint Operators in a Hilbert Basis -/

section DiagonalOperator

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Maximal domain `{x : ℋ | Summable (k ↦ (lam k)^2 * ‖⟪b k, x⟫‖^2)}` of a diagonal unbounded
operator in a Hilbert basis `b` with real eigenvalues `lam`. -/
def diagUnboundedOpDomain (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) : Submodule ℂ ℋ where
  carrier := {x : ℋ | Summable fun k : κ ↦ (lam k) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2}
  zero_mem' := by simp [Set.mem_ofPred_eq]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, inner_add_right] at hx hy ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hx.mul_left 2).add (hy.mul_left 2))
    have hnorm :
        ‖⟪b k, x⟫_ℂ + ⟪b k, y⟫_ℂ‖ ^ 2 ≤ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2 := by
      have h1 := norm_add_le ⟪b k, x⟫_ℂ ⟪b k, y⟫_ℂ
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖⟪b k, x⟫_ℂ‖ - ‖⟪b k, y⟫_ℂ‖)]
    have : 2 * ((lam k) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2) + 2 * ((lam k) ^ 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2) =
        (lam k) ^ 2 * (2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, inner_smul_right, norm_mul, mul_pow] at hx ⊢
    have heq : (fun k : κ ↦ (lam k) ^ 2 * (‖c‖ ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2)) =
        fun k : κ ↦ ‖c‖ ^ 2 * ((lam k) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2) := by ext k; ring
    exact heq ▸ hx.mul_left (‖c‖ ^ 2)

@[simp]
theorem mem_diagUnboundedOpDomain_iff (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (x : ℋ) :
    x ∈ diagUnboundedOpDomain b lam ↔ Summable fun k : κ ↦ (lam k) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 :=
  Iff.rfl

private lemma memℓp_diag_mul {b : HilbertBasis κ ℂ ℋ} {lam : κ → ℝ} {x : ℋ}
    (hx : x ∈ diagUnboundedOpDomain b lam) :
    Memℓp (fun k : κ ↦ (lam k : ℂ) * b.repr x k) 2 := by
  refine memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, HilbertBasis.repr_apply_apply] using
      (mem_diagUnboundedOpDomain_iff b lam x).mp hx)

/-- Diagonal unbounded operator acting in a Hilbert basis `b` by multiplication by real
eigenvalues `lam : κ → ℝ`. -/
def diagUnboundedOp (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) : ℋ →ₗ.[ℂ] ℋ where
  domain := diagUnboundedOpDomain b lam
  toFun :=
    { toFun := fun x ↦ b.repr.symm ⟨fun k ↦ (lam k : ℂ) * b.repr x.1 k, memℓp_diag_mul x.2⟩
      map_add' := fun x y ↦ by
        apply b.repr.injective
        ext k
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply]
        change (lam k : ℂ) * b.repr ((x : ℋ) + (y : ℋ)) k =
          (lam k : ℂ) * b.repr (x : ℋ) k + (lam k : ℂ) * b.repr (y : ℋ) k
        rw [map_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        apply b.repr.injective
        ext k
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul]
        change (lam k : ℂ) * b.repr (c • (x : ℋ)) k = c * ((lam k : ℂ) * b.repr (x : ℋ) k)
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }

@[simp]
theorem diagUnboundedOp_domain (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) :
    (diagUnboundedOp b lam).domain = diagUnboundedOpDomain b lam := (rfl)

theorem diagUnboundedOp_repr_apply (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ)
    (x : (diagUnboundedOp b lam).domain) (k : κ) :
    b.repr (diagUnboundedOp b lam x) k = (lam k : ℂ) * b.repr (x : ℋ) k := by
  change b.repr (b.repr.symm ⟨fun j ↦ (lam j : ℂ) * b.repr (x : ℋ) j, memℓp_diag_mul x.2⟩) k = _
  rw [b.repr.apply_symm_apply]

theorem diagUnboundedOp_basis_mem_domain (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (k : κ) :
    b k ∈ (diagUnboundedOp b lam).domain := by
  rw [diagUnboundedOp_domain, mem_diagUnboundedOpDomain_iff]
  classical
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hne : j ≠ k := Finset.mem_singleton.not.mp hj
  rw [b.orthonormal.2 hne, norm_zero, zero_pow two_ne_zero, mul_zero]

@[simp]
theorem diagUnboundedOp_apply_basis (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (k : κ) :
    diagUnboundedOp b lam ⟨b k, diagUnboundedOp_basis_mem_domain b lam k⟩ = (lam k : ℂ) • b k := by
  apply b.repr.injective
  ext j
  rw [diagUnboundedOp_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp only [HilbertBasis.repr_apply_apply]
  by_cases hjk : j = k
  · subst hjk
    change (lam j : ℂ) * ⟪b j, b j⟫_ℂ = (lam j : ℂ) * ⟪b j, b j⟫_ℂ
    rfl
  · simp [b.orthonormal.2 hjk]

private lemma diagUnboundedOp_dense_domain (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) :
    Dense ((diagUnboundedOp b lam).domain : Set ℋ) := by
  have hsub : Submodule.span ℂ (Set.range b) ≤ (diagUnboundedOp b lam).domain := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact diagUnboundedOp_basis_mem_domain b lam k
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono hsub

private lemma diagUnboundedOp_isFormalAdjoint (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) :
    (diagUnboundedOp b lam).IsFormalAdjoint (diagUnboundedOp b lam) := fun x y ↦ by
  have h1 := b.hasSum_inner_mul_inner (diagUnboundedOp b lam x) (y : ℋ)
  have h2 := b.hasSum_inner_mul_inner (x : ℋ) (diagUnboundedOp b lam y)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  have hxk := diagUnboundedOp_repr_apply b lam x k
  have hyk := diagUnboundedOp_repr_apply b lam y k
  rw [b.repr_apply_apply, b.repr_apply_apply] at hxk hyk
  change ⟪diagUnboundedOp b lam x, b k⟫_ℂ * ⟪b k, (y : ℋ)⟫_ℂ =
      ⟪(x : ℋ), b k⟫_ℂ * ⟪b k, diagUnboundedOp b lam y⟫_ℂ
  rw [← inner_conj_symm (diagUnboundedOp b lam x) (b k),
    ← inner_conj_symm (x : ℋ) (b k), hxk, hyk, map_mul, Complex.conj_ofReal]
  ring

private def diagShiftInvSeq (lam : κ → ℝ) (c : ℂ) (hc : c.im ≠ 0) : lp (fun _ : κ ↦ ℂ) ∞ :=
  ⟨fun k : κ ↦ (c - (lam k : ℂ))⁻¹, memℓp_infty ⟨|c.im|⁻¹, by
    rintro _ ⟨k, rfl⟩
    have hnorm : |c.im| ≤ ‖c - (lam k : ℂ)‖ := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        Complex.abs_im_le_norm (c - (lam k : ℂ))
    dsimp only
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hc) hnorm⟩⟩

private def diagShiftInvCLM (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (c : ℂ) (hc : c.im ≠ 0) :
    ℋ →L[ℂ] ℋ :=
  (b.repr.symm : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] ℋ) ∘L
    (lp.diagonalCLM (p := 2) (diagShiftInvSeq lam c hc)) ∘L
    (b.repr : ℋ →L[ℂ] lp (fun _ : κ ↦ ℂ) 2)

private lemma diagShiftInvCLM_apply_repr (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (c : ℂ)
    (hc : c.im ≠ 0) (y : ℋ) (k : κ) :
    b.repr (diagShiftInvCLM b lam c hc y) k = (c - (lam k : ℂ))⁻¹ * b.repr y k := by
  change b.repr
    (b.repr.symm (lp.diagonalCLM (p := 2) (diagShiftInvSeq lam c hc) (b.repr y))) k = _
  rw [b.repr.apply_symm_apply, lp.diagonalCLM_apply]
  rfl

private lemma diagShiftInvCLM_mem_domain (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (c : ℂ)
    (hc : c.im ≠ 0) (y : ℋ) :
    diagShiftInvCLM b lam c hc y ∈ (diagUnboundedOp b lam).domain := by
  rw [diagUnboundedOp_domain, mem_diagUnboundedOpDomain_iff]
  have hle (k : κ) : (lam k) ^ 2 * ‖⟪b k, diagShiftInvCLM b lam c hc y⟫_ℂ‖ ^ 2 ≤
      (1 + |c.re| / |c.im|) ^ 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2 := by
    rw [← b.repr_apply_apply, diagShiftInvCLM_apply_repr, b.repr_apply_apply, norm_mul, mul_pow,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have him : |c.im| ≤ ‖c - (lam k : ℂ)‖ := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        Complex.abs_im_le_norm (c - (lam k : ℂ))
    have hre : |lam k| ≤ ‖c - (lam k : ℂ)‖ + |c.re| := by
      have hre1 : |c.re - lam k| ≤ ‖c - (lam k : ℂ)‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using
          Complex.abs_re_le_norm (c - (lam k : ℂ))
      have hre2 : |lam k| - |c.re| ≤ |c.re - lam k| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub (lam k) c.re
      linarith
    have hpos : 0 < ‖c - (lam k : ℂ)‖ := (abs_pos.mpr hc).trans_le him
    have hfrac : |lam k| * ‖(c - (lam k : ℂ))⁻¹‖ ≤ 1 + |c.re| / |c.im| := by
      rw [norm_inv, ← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_right hre hpos.le).trans ?_
      rw [add_div, div_self hpos.ne']
      gcongr
    have hsq1 := pow_le_pow_left₀ (by positivity) hfrac 2
    simpa only [mul_pow, sq_abs] using hsq1
  have hsum : Summable fun k : κ ↦ (1 + |c.re| / |c.im|) ^ 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2 :=
    (b.hasSum_norm_sq_inner y).summable.mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum

private lemma diagShiftInvCLM_isResolventAt (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (c : ℂ)
    (hc : c.im ≠ 0) :
    (diagUnboundedOp b lam).IsResolventAt c (diagShiftInvCLM b lam c hc) where
  mem_domain := diagShiftInvCLM_mem_domain b lam c hc
  smul_sub_apply y := by
    apply b.repr.injective
    ext k
    rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, diagUnboundedOp_repr_apply, diagShiftInvCLM_apply_repr]
    have hne : c - (lam k : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h
      simp [hc] at this
    change c * ((c - (lam k : ℂ))⁻¹ * b.repr y k) -
        (lam k : ℂ) * ((c - (lam k : ℂ))⁻¹ * b.repr y k) = b.repr y k
    field_simp [hne]
  apply_smul_sub x := by
    apply b.repr.injective
    ext k
    rw [diagShiftInvCLM_apply_repr, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagUnboundedOp_repr_apply]
    have hne : c - (lam k : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h
      simp [hc] at this
    change (c - (lam k : ℂ))⁻¹ * (c * b.repr (x : ℋ) k - (lam k : ℂ) * b.repr (x : ℋ) k) =
      b.repr (x : ℋ) k
    field_simp [hne]

section Complete

variable [CompleteSpace ℋ]

theorem isSelfAdjoint_diagUnboundedOp (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) :
    IsSelfAdjoint (diagUnboundedOp b lam) := by
  let A := diagUnboundedOp b lam
  have hdense : Dense (A.domain : Set ℋ) := diagUnboundedOp_dense_domain b lam
  have hfa : A.IsFormalAdjoint A := diagUnboundedOp_isFormalAdjoint b lam
  have hresP := diagShiftInvCLM_isResolventAt b lam Complex.I (by simp)
  have hresM := diagShiftInvCLM_isResolventAt b lam (-Complex.I) (by simp)
  have hle : A ≤ A† := LinearPMap.IsFormalAdjoint.le_adjoint hdense hfa
  have hadj_le : A† ≤ A := by
    refine ⟨fun y hy ↦ ?_, fun {y} {z} hyz ↦ ?_⟩
    · let w : ℋ := (-Complex.I) • y - A† ⟨y, hy⟩
      let u : A.domain := ⟨diagShiftInvCLM b lam (-Complex.I) (by simp) w, hresM.mem_domain w⟩
      have hu_eq : (-Complex.I) • (u : ℋ) - A u = (-Complex.I) • y - A† ⟨y, hy⟩ :=
        hresM.smul_sub_apply w
      have hdiff_null : ∀ x : A.domain, ⟪Complex.I • (x : ℋ) - A x, y - (u : ℋ)⟫_ℂ = 0 := by
        intro x
        have hAy : ⟪A x, y⟫_ℂ = ⟪(x : ℋ), A† ⟨y, hy⟩⟫_ℂ := by
          have hp := LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x
          rw [← inner_conj_symm (A x) y, ← hp, inner_conj_symm]
        have hAu : ⟪A x, (u : ℋ)⟫_ℂ = ⟪(x : ℋ), A u⟫_ℂ := hfa x u
        rw [inner_sub_left, inner_smul_left, Complex.conj_I,
          inner_sub_right (A x) y (u : ℋ), hAy, hAu, ← inner_smul_right,
          ← inner_sub_right (x : ℋ), ← inner_sub_right (x : ℋ)]
        have hzero : (-Complex.I) • (y - (u : ℋ)) - (A† ⟨y, hy⟩ - A u) = 0 := by
          calc (-Complex.I) • (y - (u : ℋ)) - (A† ⟨y, hy⟩ - A u)
              = ((-Complex.I) • y - A† ⟨y, hy⟩) - ((-Complex.I) • (u : ℋ) - A u) := by
                rw [smul_sub]; abel
            _ = 0 := sub_eq_zero.mpr hu_eq.symm
        rw [hzero, inner_zero_right]
      obtain ⟨x, hx⟩ := hresP.smul_sub_surjective (y - (u : ℋ))
      have hnorm0 : ⟪y - (u : ℋ), y - (u : ℋ)⟫_ℂ = 0 := by
        have h0 := hdiff_null x
        change ⟪Complex.I • (x : ℋ) - A x, y - (u : ℋ)⟫_ℂ = 0 at h0
        change Complex.I • (x : ℋ) - A x = y - (u : ℋ) at hx
        rwa [hx] at h0
      have hyu : y = (u : ℋ) := sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
      rw [hyu]
      exact u.2
    · obtain ⟨w, hw, hAw⟩ := LinearPMap.exists_of_le hle z
      have hwy : w = y := Subtype.ext (hw.symm.trans hyz.symm)
      rw [← hwy, ← hAw]
  exact LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hadj_le hle)

omit [CompleteSpace ℋ] in
theorem isNonnegative_diagUnboundedOp (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    (diagUnboundedOp b lam).IsNonnegative := by
  intro x
  have hsum := b.hasSum_inner_mul_inner (x : ℋ) (diagUnboundedOp b lam x)
  have hterm (k : κ) :
      ⟪(x : ℋ), b k⟫_ℂ * ⟪b k, diagUnboundedOp b lam x⟫_ℂ =
        ((lam k * ‖⟪b k, (x : ℋ)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.repr_apply_apply, diagUnboundedOp_repr_apply, b.repr_apply_apply,
      ← inner_conj_symm (b k) (x : ℋ), mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_conj, ← Complex.ofReal_mul]
  have hreal : HasSum (fun k : κ ↦ lam k * ‖⟪b k, (x : ℋ)⟫_ℂ‖ ^ 2)
      (RCLike.re ⟪(x : ℋ), diagUnboundedOp b lam x⟫_ℂ) := by
    have hre := Complex.reCLM.hasSum hsum
    simpa only [hterm, Complex.reCLM_apply, Complex.ofReal_re, RCLike.re_to_complex] using hre
  simpa only [zero_mul] using hreal.nonneg fun k ↦ mul_nonneg (hlam k) (sq_nonneg _)

omit [CompleteSpace ℋ] in
theorem hasCompactResolvent_diagUnboundedOp (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hlam : Tendsto (fun k ↦ |lam k|) cofinite atTop) :
    (diagUnboundedOp b lam).HasCompactResolvent := by
  have hres := diagShiftInvCLM_isResolventAt b lam Complex.I (by simp)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
  change IsCompactOperator (⇑((b.repr.symm : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] ℋ) ∘L
    (lp.diagonalCLM (p := 2) (diagShiftInvSeq lam Complex.I (by simp))) ∘L
    (b.repr : ℋ →L[ℂ] lp (fun _ : κ ↦ ℂ) 2)))
  have hzero :
      Tendsto (fun k : κ ↦ ‖diagShiftInvSeq lam Complex.I (by simp) k‖) cofinite (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hlam) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlam.eventually_ge_atTop 1] with k hk
    have hre : |lam k| ≤ ‖Complex.I - (lam k : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub, abs_neg] using
        Complex.abs_re_le_norm (Complex.I - (lam k : ℂ))
    change ‖(Complex.I - (lam k : ℂ))⁻¹‖ ≤ |lam k|⁻¹
    rw [norm_inv]
    exact inv_anti₀ (by linarith) hre
  have hdiag :=
    lp.isCompactOperator_diagonalCLM (p := 2) (diagShiftInvSeq lam Complex.I (by simp)) hzero
  exact (hdiag.comp_clm (b.repr : ℋ →L[ℂ] lp (fun _ : κ ↦ ℂ) 2)).clm_comp
    (b.repr.symm : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] ℋ)

end Complete

end DiagonalOperator

end Papers.arxiv_2210_06395
