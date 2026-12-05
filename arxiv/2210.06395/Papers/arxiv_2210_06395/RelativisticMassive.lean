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

public import Papers.arxiv_2210_06395.FiniteVolumeMassless

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 8 Relativistic Massive Hamiltonian (`\eqref{sumto}`) for `arXiv:2210.06395`

Section 8 (`\label{rmsex}`, `asyquJTPArev.tex`, L1008–1044) for Fabio Ciolli and Francesco
Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`):

* Self-adjoint, nonnegative, exponential trace-class Hamiltonian `H = c √(p² + m² c²)` on
  $L^2(\mathbb{T}^d)$, operator spectral action realization, and minimum spectral level `m c²`.
* Dominated convergence of the auxiliary integral $I(\beta) \to \int_0^\infty x^{d-1} e^{-x}\,dx$.
* Section 8 Proposition (`L1027–1032`) giving the exact $\beta^{-d}$ leading asymptotic both
  for general `(h, c, m, L, z)` and for the normalized lattice sum `\eqref{sumto}`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped LinearPMap

namespace Papers.arxiv_2210_06395

/-- Relativistic massive periodic momentum eigenvalue
`ε_rel(k) = c * √((h / L)^2 ‖k‖^2 + (m c)^2)` on $\mathbb{T}^d$ (`Section 8`, `L1011`). -/
def torusRelativisticMassiveEigenvalue (h c m L : ℝ) {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  c * Real.sqrt ((h / L) ^ 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + (m * c) ^ 2)

theorem torusRelativisticMassiveEigenvalue_def (h c m L : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    torusRelativisticMassiveEigenvalue h c m L k =
      c * Real.sqrt ((h / L) ^ 2 *
        ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + (m * c) ^ 2) := (rfl)

theorem torusRelativisticMassiveEigenvalue_nonneg {h c m L : ℝ} (hc : 0 ≤ c) {d : ℕ}
    (k : Fin d → ℤ) :
    0 ≤ torusRelativisticMassiveEigenvalue h c m L k :=
  mul_nonneg hc (Real.sqrt_nonneg _)

/-- Relativistic massive periodic Hamiltonian `H = c √(p^2 + m^2 c^2)` on $L^2(\mathbb{T}^d)$
(`Section 8`, `L1011`). -/
def torusRelativisticMassiveHamiltonian (d : ℕ) (h c m L : ℝ) :
    TorusL2 d →ₗ.[ℂ] TorusL2 d :=
  diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d))
    (torusRelativisticMassiveEigenvalue h c m L)

theorem torusRelativisticMassiveHamiltonian_def (d : ℕ) (h c m L : ℝ) :
    torusRelativisticMassiveHamiltonian d h c m L =
      diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d))
        (torusRelativisticMassiveEigenvalue h c m L) := (rfl)

theorem isSelfAdjoint_torusRelativisticMassiveHamiltonian (d : ℕ) (h c m L : ℝ) :
    IsSelfAdjoint (torusRelativisticMassiveHamiltonian d h c m L) := by
  rw [torusRelativisticMassiveHamiltonian_def]
  exact isSelfAdjoint_diagUnboundedOp _ _

theorem isNonnegative_torusRelativisticMassiveHamiltonian (d : ℕ) {h c m L : ℝ} (hc : 0 ≤ c) :
    (torusRelativisticMassiveHamiltonian d h c m L).IsNonnegative := by
  rw [torusRelativisticMassiveHamiltonian_def]
  exact isNonnegative_diagUnboundedOp _ fun k ↦ torusRelativisticMassiveEigenvalue_nonneg hc k

private lemma torusMasslessEigenvalue_le_relativistic {h c m L : ℝ}
    (hc : 0 ≤ c) {d : ℕ} (k : Fin d → ℤ) :
    torusMasslessEigenvalue h c L k ≤ torusRelativisticMassiveEigenvalue h c m L k := by
  rw [torusMasslessEigenvalue_def, torusRelativisticMassiveEigenvalue_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hc
  rw [mul_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma torusRelativisticMassiveEigenvalue_le_add {h c m L : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hm : 0 ≤ m) (hL : 0 ≤ L) {d : ℕ} (k : Fin d → ℤ) :
    torusRelativisticMassiveEigenvalue h c m L k ≤
      torusMasslessEigenvalue h c L k + m * c ^ 2 := by
  rw [torusMasslessEigenvalue_def, torusRelativisticMassiveEigenvalue_def]
  have hmc : m * c ^ 2 = c * (m * c) := by ring
  rw [mul_assoc c (h / L) _, hmc, ← mul_add]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) hc
  have h1 : 0 ≤ (h / L) * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ :=
    mul_nonneg (div_nonneg hh hL) (norm_nonneg _)
  have h2 : 0 ≤ m * c := mul_nonneg hm hc
  rw [add_sq, mul_pow]
  nlinarith

theorem hasCompactResolvent_torusRelativisticMassiveHamiltonian (d : ℕ) {h c m L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    (torusRelativisticMassiveHamiltonian d h c m L).HasCompactResolvent := by
  rw [torusRelativisticMassiveHamiltonian_def]
  refine hasCompactResolvent_diagUnboundedOp _ ?_
  have hc_lt :=
    (hasCompactResolvent_torusMasslessHamiltonian d hh hc hL).northcott_norm_of_orthonormal
      (UnitAddTorus.mFourierBasis (d := Fin d)).orthonormal fun k ↦ by
        rw [torusMasslessHamiltonian_def]
        exact ⟨diagUnboundedOp_basis_mem_domain _ _ k, diagUnboundedOp_apply_basis _ _ k⟩
  rw [Filter.tendsto_atTop]
  intro C
  rw [Filter.eventually_cofinite]
  refine (hc_lt.finite_le C).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk
  change ‖(torusMasslessEigenvalue h c L k : ℂ)‖ ≤ C
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (torusMasslessEigenvalue_nonneg hh.le hc.le hL.le k)]
  rw [abs_of_nonneg (torusRelativisticMassiveEigenvalue_nonneg hc.le k)] at hk
  exact ((torusMasslessEigenvalue_le_relativistic hc.le k).trans_lt hk).le

theorem isExpTraceClass_torusRelativisticMassiveHamiltonian (d : ℕ) {h c m L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    IsExpTraceClass (torusRelativisticMassiveHamiltonian d h c m L)
      (isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L) := by
  rw [isExpTraceClass_def]
  intro β hβ
  rw [isExpTraceClassAt_def]
  have hexp0 : IsExpTraceClassAt (torusMasslessHamiltonian d h c L)
      (isSelfAdjoint_torusMasslessHamiltonian d h c L) hβ.le :=
    (isExpTraceClass_def _ _).mp (isExpTraceClass_torusMasslessHamiltonian d hh hc hL) β hβ
  rw [isExpTraceClassAt_def] at hexp0
  have hs0 : Summable fun k : Fin d → ℤ ↦
      ‖(Real.exp (-β * torusMasslessEigenvalue h c L k) : ℂ)‖ :=
    summable_of_hilbertBasis_diagonal_isTraceClass hexp0
      (UnitAddTorus.mFourierBasis (d := Fin d)) fun k ↦
        expNegOp_eigenbasis _ _ (isNonnegative_torusMasslessHamiltonian d hh.le hc.le hL.le)
          (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
            rw [torusMasslessHamiltonian_def]
            exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩)
          hβ.le k
  have hs : Summable fun k : Fin d → ℤ ↦
      ‖(Real.exp (-β * torusRelativisticMassiveEigenvalue h c m L k) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs0
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (torusMasslessEigenvalue_le_relativistic hc.le k) (neg_nonpos.mpr hβ.le))
  refine isTraceClass_of_hilbertBasis_diagonal (UnitAddTorus.mFourierBasis (d := Fin d)) hs
    fun k ↦ ?_
  exact expNegOp_eigenbasis _ _ (isNonnegative_torusRelativisticMassiveHamiltonian d hc.le)
    (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
      rw [torusRelativisticMassiveHamiltonian_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩) hβ.le k

theorem minEigenvalue_torusRelativisticMassiveHamiltonian (d : ℕ) {h c m L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hm : 0 ≤ m) (hL : 0 < L) :
    let _ := nontrivial_torusL2 d
    minEigenvalue (torusRelativisticMassiveHamiltonian d h c m L)
      (isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L)
      (hasCompactResolvent_torusRelativisticMassiveHamiltonian d hh hc hL)
      (isNonnegative_torusRelativisticMassiveHamiltonian d hc.le) = m * c ^ 2 := by
  let _ := nontrivial_torusL2 d
  have hsa := isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L
  have hcr := hasCompactResolvent_torusRelativisticMassiveHamiltonian d (m := m) hh hc hL
  have hnn := isNonnegative_torusRelativisticMassiveHamiltonian (h := h) (m := m) (L := L) d hc.le
  have hb : ∀ j : Fin d → ℤ,
      ∃ hj : UnitAddTorus.mFourierBasis (d := Fin d) j ∈
          (torusRelativisticMassiveHamiltonian d h c m L).domain,
        torusRelativisticMassiveHamiltonian d h c m L
            ⟨UnitAddTorus.mFourierBasis (d := Fin d) j, hj⟩ =
          (torusRelativisticMassiveEigenvalue h c m L j : ℂ) •
            UnitAddTorus.mFourierBasis (d := Fin d) j := fun j ↦ by
    rw [torusRelativisticMassiveHamiltonian_def]
    exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩
  have h0_eq : torusRelativisticMassiveEigenvalue h c m L (0 : Fin d → ℤ) = m * c ^ 2 := by
    have hz : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [torusRelativisticMassiveEigenvalue_def, hz, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_add, Real.sqrt_sq (mul_nonneg hm hc.le)]
    ring
  refine le_antisymm ?_ ?_
  · exact (minEigenvalue_le_of_hilbertBasis hsa hcr hnn _ hb 0).trans_eq h0_eq
  · have hmem := minEigenvalue_mem_spectrum hsa hcr hnn
    rw [← Set.mem_preimage, spectrum_real_eq_range_of_hilbertBasis hsa hcr _ hb] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [← hk, torusRelativisticMassiveEigenvalue_def]
    calc
      m * c ^ 2 = c * Real.sqrt ((m * c) ^ 2) := by
        rw [Real.sqrt_sq (mul_nonneg hm hc.le)]; ring
      _ ≤ c * Real.sqrt ((h / L) ^ 2 *
          ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + (m * c) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc.le
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Relativistic massive torus particle-number spectral action `S_Number(β)` on $\mathbb{T}^d$. -/
def torusRelativisticMassiveNumber (d : ℕ) (h c m L q β z : ℝ) : ℝ :=
  h * ∑' k : Fin d → ℤ, planckDist q β z (torusRelativisticMassiveEigenvalue h c m L k)

theorem torusRelativisticMassiveNumber_def (d : ℕ) (h c m L q β z : ℝ) :
    torusRelativisticMassiveNumber d h c m L q β z =
      h * ∑' k : Fin d → ℤ, planckDist q β z (torusRelativisticMassiveEigenvalue h c m L k) := (rfl)

/-- Operator spectral-action realization of `torusRelativisticMassiveNumber` (`Section 8`,
`L1009–1014`). -/
theorem spectralAction_torusRelativisticMassiveHamiltonian (d : ℕ) {h c m L q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hm : 0 ≤ m) (hL : 0 < L) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (m * c ^ 2) z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ m * c ^ 2, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp (torusRelativisticMassiveHamiltonian d h c m L)
        (isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L)
        (fNumber h q β z) hf_meas (m * c ^ 2) hf_bdd) ∧
      spectralAction (torusRelativisticMassiveHamiltonian d h c m L)
        (isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L)
        (fNumber h q β z) hf_meas (m * c ^ 2) hf_bdd =
        torusRelativisticMassiveNumber d h c m L q β z := by
  let _ := nontrivial_torusL2 d
  have hsa := isSelfAdjoint_torusRelativisticMassiveHamiltonian d h c m L
  have hcr := hasCompactResolvent_torusRelativisticMassiveHamiltonian d (m := m) hh hc hL
  have hnn := isNonnegative_torusRelativisticMassiveHamiltonian (h := h) (m := m) (L := L) d hc.le
  have hexp := isExpTraceClass_torusRelativisticMassiveHamiltonian d (m := m) hh hc hL
  have hmin := minEigenvalue_torusRelativisticMassiveHamiltonian d hh hc hm hL
  have hz' : IsAdmissibleActivity q β (minEigenvalue _ hsa hcr hnn) z := by rwa [hmin]
  obtain ⟨hf_meas, hf_bdd, htc⟩ := isTraceClass_fNumber _ hsa hcr hnn hexp h q β z hβ hz'
  have hcast : ∀ (E₀ : ℝ) (_ : E₀ = m * c ^ 2)
      (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp _ hsa (fNumber h q β z) hf_meas E₀ hb) →
      ∃ (hf_bdd0 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ m * c ^ 2, |fNumber h q β z t| ≤ M),
        IsTraceClass (spectralActionOp _ hsa (fNumber h q β z) hf_meas (m * c ^ 2) hf_bdd0) := by
    rintro _ rfl hb htc0; exact ⟨hb, htc0⟩
  obtain ⟨hf_bdd0, htc0⟩ := hcast _ hmin hf_bdd htc
  refine ⟨hf_meas, hf_bdd0, htc0, ?_⟩
  have hb : ∀ k : Fin d → ℤ,
      ∃ hk : UnitAddTorus.mFourierBasis (d := Fin d) k ∈
          (torusRelativisticMassiveHamiltonian d h c m L).domain,
        torusRelativisticMassiveHamiltonian d h c m L
            ⟨UnitAddTorus.mFourierBasis (d := Fin d) k, hk⟩ =
          (torusRelativisticMassiveEigenvalue h c m L k : ℂ) •
            UnitAddTorus.mFourierBasis (d := Fin d) k := fun k ↦ by
    rw [torusRelativisticMassiveHamiltonian_def]
    exact ⟨diagUnboundedOp_basis_mem_domain _ _ k, diagUnboundedOp_apply_basis _ _ k⟩
  have hlam_ge : ∀ k : Fin d → ℤ, m * c ^ 2 ≤ torusRelativisticMassiveEigenvalue h c m L k := by
    intro k
    rw [← hmin]
    exact minEigenvalue_le_of_hilbertBasis hsa hcr hnn _ hb k
  have hs_abs : Summable fun k : Fin d → ℤ ↦
      ‖(fNumber h q β z (torusRelativisticMassiveEigenvalue h c m L k) : ℂ)‖ := by
    have hexp_tc : IsExpTraceClassAt _ hsa hβ.le := (isExpTraceClass_def _ hsa).mp hexp β hβ
    rw [isExpTraceClassAt_def] at hexp_tc
    have hsumm_exp : Summable fun k : Fin d → ℤ ↦
        ‖(Real.exp (-β * torusRelativisticMassiveEigenvalue h c m L k) : ℂ)‖ :=
      summable_of_hilbertBasis_diagonal_isTraceClass hexp_tc _ fun k ↦
        expNegOp_eigenbasis _ hsa hnn _ hb hβ.le k
    have hbd : ∃ C : ℝ, 0 ≤ C ∧
        ∀ ε ≥ m * c ^ 2, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
      rcases le_or_gt q 0 with hq | hq
      · exact ⟨z, hz.pos.le, fun _ _ ↦ planckDist_le_boltzmann hz.pos hq⟩
      · have hden : 0 < 1 - z * q * Real.exp (-β * (m * c ^ 2)) :=
          hz.one_sub_mul_exp_pos hβ.le le_rfl
        exact ⟨z / (1 - z * q * Real.exp (-β * (m * c ^ 2))), div_nonneg hz.pos.le hden.le,
          fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ.le hε⟩
    obtain ⟨C, _, hC⟩ := hbd
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsumm_exp.mul_left (|h| * C))
    rw [Complex.norm_real, Real.norm_eq_abs, fNumber_def, abs_mul,
      abs_of_pos (planckDist_pos hz hβ.le (hlam_ge k)), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ (hlam_ge k)) (abs_nonneg h)
  have heig : ∀ k : Fin d → ℤ,
      spectralActionOp (torusRelativisticMassiveHamiltonian d h c m L) hsa
          (fNumber h q β z) hf_meas (m * c ^ 2) hf_bdd0
          (UnitAddTorus.mFourierBasis (d := Fin d) k) =
        (fNumber h q β z (torusRelativisticMassiveEigenvalue h c m L k) : ℂ) •
          UnitAddTorus.mFourierBasis (d := Fin d) k := fun k ↦ by
    rw [spectralActionOp_def, realBorelOp_eigenbasis _ hsa _ hb _
      (hf_meas.indicator measurableSet_Ici)
      (bounded_indicator_Ici_of_ge (fNumber h q β z) (m * c ^ 2) hf_bdd0) k,
      Set.indicator_of_mem (hlam_ge k)]
  rw [spectralAction_def]
  have htr := operatorTrace_of_hilbertBasis_diagonal (UnitAddTorus.mFourierBasis (d := Fin d))
    hs_abs heig
  rw [htr, ← Complex.ofReal_tsum, Complex.ofReal_re, torusRelativisticMassiveNumber_def]
  simp_rw [fNumber_def, tsum_mul_left]

/-- Normalized relativistic massive lattice sum `\eqref{sumto}` (`h = c = m = L = z = 1`,
`q = 0`) of Section 8 (`L1017–1020`). -/
def relativisticLatticeSum (d : ℕ) (β : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-β * Real.sqrt (‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + 1))

theorem relativisticLatticeSum_def (d : ℕ) (β : ℝ) :
    relativisticLatticeSum d β =
      ∑' k : Fin d → ℤ,
        Real.exp (-β * Real.sqrt (‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + 1)) := (rfl)

theorem torusRelativisticMassiveNumber_one_zero_eq (d : ℕ) (β : ℝ) :
    torusRelativisticMassiveNumber d 1 1 1 1 0 β 1 = relativisticLatticeSum d β := by
  rw [torusRelativisticMassiveNumber_def, one_mul, relativisticLatticeSum_def]
  refine tsum_congr fun k ↦ ?_
  rw [planckDist_zero_left, one_mul, torusRelativisticMassiveEigenvalue_def]
  simp

/-- Auxiliary integral $I(\beta) := \int_0^\infty x^{d-1} e^{-\sqrt{x^2 + \beta^2}}\,dx$
of Section 8 (`L1025–1026`). -/
def relativisticAuxIntegral (d : ℕ) (β : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-Real.sqrt (x ^ 2 + β ^ 2))

theorem relativisticAuxIntegral_def (d : ℕ) (β : ℝ) :
    relativisticAuxIntegral d β =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-Real.sqrt (x ^ 2 + β ^ 2)) := (rfl)

/-- Dominated/monotone convergence $I(\beta) \to \int_0^\infty x^{d-1} e^{-x}\,dx$ as
$\beta \downarrow 0$ (`Section 8`, `L1039–1042`). -/
theorem tendsto_relativisticAuxIntegral (d : ℕ) :
    Tendsto (relativisticAuxIntegral d) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x))) := by
  have hint_bd : IntegrableOn (fun x : ℝ ↦ x ^ (d - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa only [one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (d - 1) one_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun β x ↦ x ^ (d - 1) * Real.exp (-Real.sqrt (x ^ 2 + β ^ 2)))
    (f := fun x ↦ x ^ (d - 1) * Real.exp (-x))
    (bound := fun x ↦ x ^ (d - 1) * Real.exp (-x)) ?_ ?_ hint_bd ?_
  · refine Eventually.of_forall fun β ↦ ?_
    exact ((continuous_id.pow (d - 1)).mul (Real.continuous_exp.comp
      ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).neg))
      ).aestronglyMeasurable.restrict
  · refine Eventually.of_forall fun β ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (pow_nonneg hx.le _)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg β))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hlim_sq : Tendsto (fun β : ℝ ↦ x ^ 2 + β ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
      have hc : Continuous (fun β : ℝ ↦ x ^ 2 + β ^ 2) := continuous_const.add (continuous_id.pow 2)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_sqrt : Tendsto (fun β : ℝ ↦ Real.sqrt (x ^ 2 + β ^ 2)) (𝓝[>] 0) (𝓝 x) := by
      have hcomp := (Real.continuous_sqrt.tendsto (x ^ 2)).comp hlim_sq
      simpa only [Function.comp_def, Real.sqrt_sq hx.le] using hcomp
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hlim_sqrt.neg)

private lemma torusRelativisticMassiveNumber_zero_sandwich (d : ℕ) {h c m L β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hm : 0 ≤ m) (hL : 0 < L) (hβ : 0 < β) (hz : 0 < z) :
    Real.exp (-β * (m * c ^ 2)) * torusMasslessNumber d h c L 0 β z ≤
        torusRelativisticMassiveNumber d h c m L 0 β z ∧
      torusRelativisticMassiveNumber d h c m L 0 β z ≤
        torusMasslessNumber d h c L 0 β z := by
  have hadm0 : IsAdmissibleActivity 0 β 0 z :=
    (isAdmissibleActivity_def 0 β 0 z).mpr ⟨hz, fun hq ↦ absurd hq (lt_irrefl 0)⟩
  have hs_ml := summable_planckDist_torusMassless d hh hc hL hβ hadm0
  have hterm_le : ∀ k : Fin d → ℤ,
      planckDist 0 β z (torusRelativisticMassiveEigenvalue h c m L k) ≤
        planckDist 0 β z (torusMasslessEigenvalue h c L k) := fun k ↦ by
    rw [planckDist_zero_left, planckDist_zero_left]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (torusMasslessEigenvalue_le_relativistic hc.le k) (neg_nonpos.mpr hβ.le))) hz.le
  have hterm_ge : ∀ k : Fin d → ℤ,
      Real.exp (-β * (m * c ^ 2)) * planckDist 0 β z (torusMasslessEigenvalue h c L k) ≤
        planckDist 0 β z (torusRelativisticMassiveEigenvalue h c m L k) := fun k ↦ by
    rw [planckDist_zero_left, planckDist_zero_left, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz.le
    have hle := torusRelativisticMassiveEigenvalue_le_add hh.le hc.le hm hL.le k
    nlinarith
  have hs_rel : Summable fun k : Fin d → ℤ ↦
      planckDist 0 β z (torusRelativisticMassiveEigenvalue h c m L k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by rw [planckDist_zero_left]; positivity) hterm_le hs_ml
  rw [torusRelativisticMassiveNumber_def, torusMasslessNumber_def]
  constructor
  · rw [mul_left_comm, ← tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ((hs_ml.mul_left _).tsum_le_tsum hterm_ge hs_rel) hh.le
  · exact mul_le_mul_of_nonneg_left (hs_rel.tsum_le_tsum hterm_le hs_ml) hh.le

/-- General-parameter relativistic massive asymptotic (`Section 8`, `L1009–1032`): for
`q = 0` and any `0 < h, 0 < c, 0 ≤ m, 0 < L, 0 < z`,
`torusRelativisticMassiveNumber d h c m L 0 β z` has the same leading $\beta^{-d}$ term as the
massless torus spectral action (`o(β^(-d))`). -/
theorem torusRelativisticMassiveNumber_zero_asymptotic {d : ℕ} (hd : 1 ≤ d) {h c m L z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hm : 0 ≤ m) (hL : 0 < L) (hz : 0 < z) :
    (fun β : ℝ ↦
      torusRelativisticMassiveNumber d h c m L 0 β z -
        (z * L ^ d * solidAngle d * ((d - 1).factorial : ℝ) / (c ^ d * h ^ (d - 1))) / β ^ d)
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  let M : ℝ := z * L ^ d * solidAngle d * ((d - 1).factorial : ℝ) / (c ^ d * h ^ (d - 1))
  have hadm0 : IsAdmissibleActivity 0 1 0 z :=
    (isAdmissibleActivity_def 0 1 0 z).mpr ⟨hz, fun hq ↦ absurd hq (lt_irrefl 0)⟩
  have hml := torusMasslessNumber_asymptotic hd hh hc hL (q := 0) (by norm_num) zero_le_one hadm0
  have hcoef_eq :
      L ^ d * solidAngle d / (c ^ d * h ^ (d - 1)) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - 0) = M := by
    have hint : (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - 0)) =
        z * ((d - 1).factorial : ℝ) := by
      have hg := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (d - 1) one_pos
      simp only [one_mul, one_pow, div_one] at hg
      rw [← hg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sub_zero, Real.exp_neg]
      field_simp [hz.ne', (Real.exp_pos y).ne']
    rw [hint]
    dsimp only [M]
    ring
  simp_rw [hcoef_eq] at hml
  have hml_lim : Tendsto (fun β : ℝ ↦ β ^ (d : ℤ) * torusMasslessNumber d h c L 0 β z)
      (𝓝[>] 0) (𝓝 M) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [isLittleO_iff.mp hml hε2, eventually_mem_nhdsWithin] with β hbd (hβ : 0 < β)
    rw [Real.dist_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hβ (-(d : ℤ)))] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (zpow_pos hβ (d : ℤ)).le
    rw [← abs_of_pos (zpow_pos hβ (d : ℤ)), ← abs_mul] at hmul
    have hid : β ^ (d : ℤ) * (torusMasslessNumber d h c L 0 β z - M / β ^ d) =
        β ^ (d : ℤ) * torusMasslessNumber d h c L 0 β z - M := by
      rw [zpow_natCast]; field_simp [hβ.ne']
    have hrhs : |β ^ (d : ℤ)| * (ε / 2 * β ^ (-(d : ℤ))) = ε / 2 := by
      rw [abs_of_pos (zpow_pos hβ (d : ℤ)), mul_left_comm, ← zpow_add₀ hβ.ne',
        add_neg_cancel, zpow_zero, mul_one]
    rw [hid, hrhs] at hmul
    linarith
  have hexp_lim : Tendsto (fun β : ℝ ↦ Real.exp (-β * (m * c ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hc_exp : Continuous fun β : ℝ ↦ Real.exp (-β * (m * c ^ 2)) :=
      Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)
    simpa using (hc_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlow_lim : Tendsto (fun β : ℝ ↦
      Real.exp (-β * (m * c ^ 2)) * (β ^ (d : ℤ) * torusMasslessNumber d h c L 0 β z))
      (𝓝[>] 0) (𝓝 M) := by
    simpa only [one_mul] using hexp_lim.mul hml_lim
  have hrel_lim : Tendsto (fun β : ℝ ↦ β ^ (d : ℤ) * torusRelativisticMassiveNumber d h c m L 0 β z)
      (𝓝[>] 0) (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hml_lim ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      have hsand := (torusRelativisticMassiveNumber_zero_sandwich d hh hc hm hL hβ hz).1
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hsand (zpow_nonneg hβ.le _)
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      exact mul_le_mul_of_nonneg_left
        (torusRelativisticMassiveNumber_zero_sandwich d hh hc hm hL hβ hz).2
        (zpow_nonneg hβ.le _)
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
    exact False.elim ((zpow_pos hβ _).ne' h0)
  · have hsub := hrel_lim.sub_const M
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    dsimp only [M]
    field_simp [hβ.ne', hc.ne', hh.ne']

/-- Section 8, Proposition (`L1027–1032`) for the normalized relativistic massive lattice sum
`\eqref{sumto}` (`c = m = z = h = L = 1, q = 0`):
$\sum_{\mathbf{k} \in \mathbb{Z}^d} e^{-\beta \sqrt{\|\mathbf{k}\|^2 + 1}} =
\bigl(\Omega_d \int_0^\infty x^{d-1} e^{-x}\,dx\bigr) \beta^{-d} + o(\beta^{-d})$. -/
theorem relativisticLatticeSum_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    (fun β : ℝ ↦
      relativisticLatticeSum d β -
        (solidAngle d * ∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x)) / β ^ d)
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  have hgen := torusRelativisticMassiveNumber_zero_asymptotic hd (h := 1) (c := 1) (m := 1)
    (L := 1) (z := 1) one_pos one_pos zero_le_one one_pos one_pos
  have hint_eq :
      (∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x)) = ((d - 1).factorial : ℝ) := by
    have hg := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (d - 1) one_pos
    simpa only [one_mul, one_pow, div_one] using hg
  refine hgen.congr' ?_ EventuallyEq.rfl
  filter_upwards with β
  rw [← torusRelativisticMassiveNumber_one_zero_eq, hint_eq]
  simp

/-- Intermediate step (`L1036`) comparing `relativisticLatticeSum d β` with the auxiliary integral
`\Omega_d I(\beta) / \beta^d` (`Section 8`, `L1036–1043`). -/
theorem relativisticLatticeSum_sub_auxIntegral_isLittleO {d : ℕ} (hd : 1 ≤ d) :
    (fun β : ℝ ↦
      relativisticLatticeSum d β - solidAngle d * relativisticAuxIntegral d β / β ^ d)
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  have h1 := relativisticLatticeSum_asymptotic hd
  have h2 : (fun β : ℝ ↦
      (solidAngle d * relativisticAuxIntegral d β -
        solidAngle d * ∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x)) / β ^ d)
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim ((zpow_pos hβ _).ne' h0)
    · have hlim : Tendsto (fun β : ℝ ↦
          solidAngle d * (relativisticAuxIntegral d β -
            ∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [sub_self, mul_zero] using
          ((tendsto_relativisticAuxIntegral d).sub_const
            (∫ x in Set.Ioi (0 : ℝ), x ^ (d - 1) * Real.exp (-x))).const_mul (solidAngle d)
      refine hlim.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, div_mul_cancel₀ _ (pow_pos hβ d).ne']
      ring
  refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with β
  ring

end Papers.arxiv_2210_06395
