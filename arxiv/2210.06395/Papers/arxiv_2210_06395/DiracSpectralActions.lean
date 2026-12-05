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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2210_06395.PartitionAndTrace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dirac Spectral Actions and Trace-Class Criteria for `arXiv:2210.06395`

Section 3 of Ciolli and Fidaleo (*"Spectral actions for $q$-particles and their asymptotics"*,
`arXiv:2210.06395`):

* Dirac-operator Hamiltonians `|D|`, `c|D|` (`masslessDiracHamiltonian`), and `D^2 / (2m)`
  (`massiveDiracHamiltonian`), together with self-adjointness, nonnegativity, compact resolvent,
  and `IsExpTraceClass` preservation.
* Spectral action functional `spectralAction` / `diracSpectralAction` and trace-class proofs for
  all four thermodynamic profiles `f_LP`, `f_Number`, `f_En`, `f_Ent`
  (`spectralActions_isTraceClass`).
* Concrete non-vacuity realization on `ℓ²(ℕ, ℂ)` (`seqDiracOp`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2210_06395

/-! ### 1. Dirac Spectral-Action Hamiltonians -/

section DiracHamiltonians

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma measurable_abs_real : Measurable (fun t : ℝ ↦ |t|) :=
  continuous_abs.measurable

private lemma measurable_const_mul_abs (c : ℝ) : Measurable (fun t : ℝ ↦ c * |t|) :=
  measurable_const.mul measurable_abs_real

private lemma measurable_sq_div_const (a : ℝ) : Measurable (fun t : ℝ ↦ t ^ 2 / a) :=
  (measurable_id.pow_const 2).div_const a

/-- Modulus $|D|$ of a self-adjoint Dirac operator $D$. -/
def absDirac (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) : ℋ →ₗ.[ℂ] ℋ :=
  (D.realSpectralPVM hD).borelCalculus (fun t : ℝ ↦ ((|t| : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp measurable_abs_real)

/-- Massless Dirac Hamiltonian $H(|D|) = c|D|$ (`\eqref{sacc0}`). -/
def masslessDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (c : ℝ) : ℋ →ₗ.[ℂ] ℋ :=
  (D.realSpectralPVM hD).borelCalculus (fun t : ℝ ↦ ((c * |t| : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const_mul_abs c))

/-- Non-relativistic massive Dirac Hamiltonian $H(|D|) = D^2 / (2m)$ (`\eqref{sacc0}`). -/
def massiveDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (m : ℝ) : ℋ →ₗ.[ℂ] ℋ :=
  (D.realSpectralPVM hD).borelCalculus (fun t : ℝ ↦ ((t ^ 2 / (2 * m) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_sq_div_const (2 * m)))

theorem absDirac_eq_diag (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    absDirac D hD = diagUnboundedOp b (fun k ↦ |lam k|) :=
  borelCalculus_real_eq_diagUnboundedOp D hD b hb (fun t : ℝ ↦ |t|) measurable_abs_real

theorem masslessDirac_eq_diag (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (c : ℝ)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    masslessDiracHamiltonian D hD c = diagUnboundedOp b (fun k ↦ c * |lam k|) :=
  borelCalculus_real_eq_diagUnboundedOp D hD b hb (fun t : ℝ ↦ c * |t|)
    (measurable_const_mul_abs c)

theorem massiveDirac_eq_diag (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (m : ℝ)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    massiveDiracHamiltonian D hD m = diagUnboundedOp b (fun k ↦ (lam k) ^ 2 / (2 * m)) :=
  borelCalculus_real_eq_diagUnboundedOp D hD b hb (fun t : ℝ ↦ t ^ 2 / (2 * m))
    (measurable_sq_div_const (2 * m))

theorem isSelfAdjoint_absDirac (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (absDirac D hD) :=
  TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero _ _ fun _ ↦ rfl

theorem isNonnegative_absDirac (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) :
    (absDirac D hD).IsNonnegative := by
  rw [absDirac]
  exact isNonnegative_borelCalculus_real_of_nonneg D hD (fun t : ℝ ↦ |t|) measurable_abs_real
    fun _ ↦ abs_nonneg _

theorem hasCompactResolvent_absDirac (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) :
    (absDirac D hD).HasCompactResolvent := by
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  rw [absDirac_eq_diag D hD b hb]
  refine hasCompactResolvent_diagUnboundedOp b ?_
  have hlam := tendsto_abs_cofinite_of_hasCompactResolvent hcD b hb
  simpa only [abs_abs] using hlam

theorem isSelfAdjoint_masslessDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (c : ℝ) :
    IsSelfAdjoint (masslessDiracHamiltonian D hD c) :=
  TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero _ _ fun _ ↦ rfl

theorem isNonnegative_masslessDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) :
    (masslessDiracHamiltonian D hD c).IsNonnegative := by
  rw [masslessDiracHamiltonian]
  exact isNonnegative_borelCalculus_real_of_nonneg D hD (fun t : ℝ ↦ c * |t|)
    (measurable_const_mul_abs c) fun _ ↦ mul_nonneg hc (abs_nonneg _)

theorem hasCompactResolvent_masslessDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) {c : ℝ} (hc : c ≠ 0) :
    (masslessDiracHamiltonian D hD c).HasCompactResolvent := by
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  rw [masslessDirac_eq_diag D hD c b hb]
  refine hasCompactResolvent_diagUnboundedOp b ?_
  have hlam := tendsto_abs_cofinite_of_hasCompactResolvent hcD b hb
  have hmul : Tendsto (fun k : κ ↦ |c| * |lam k|) cofinite atTop :=
    Filter.Tendsto.const_mul_atTop (abs_pos.mpr hc) hlam
  simpa only [abs_mul, abs_abs] using hmul

theorem isExpTraceClass_masslessDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) (hexpD : IsExpTraceClass (absDirac D hD)
      (isSelfAdjoint_absDirac D hD)) {c : ℝ} (hc : 0 < c) :
    IsExpTraceClass (masslessDiracHamiltonian D hD c)
      (isSelfAdjoint_masslessDiracHamiltonian D hD c) := by
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  have hdiag_abs := absDirac_eq_diag D hD b hb
  have hdiag_ml := masslessDirac_eq_diag D hD c b hb
  rw [isExpTraceClass_def] at hexpD ⊢
  intro β hβ
  rw [isExpTraceClassAt_def]
  have hexp_bc := hexpD (β * c) (mul_pos hβ hc)
  rw [isExpTraceClassAt_def] at hexp_bc
  have hs_abs_c := summable_of_hilbertBasis_diagonal_isTraceClass hexp_bc b (fun k ↦
    expNegOp_eigenbasis (absDirac D hD) (isSelfAdjoint_absDirac D hD)
      (isNonnegative_absDirac D hD) b (fun j ↦ by
        rw [hdiag_abs]; exact ⟨diagUnboundedOp_basis_mem_domain b _ j,
          diagUnboundedOp_apply_basis b _ j⟩) (mul_pos hβ hc).le k)
  have hs_ml : Summable fun k : κ ↦ ‖(Real.exp (-β * (c * |lam k|)) : ℂ)‖ :=
    hs_abs_c.congr fun k ↦ by
      rw [show -β * (c * |lam k|) = -(β * c) * |lam k| by ring]
  refine isTraceClass_of_hilbertBasis_diagonal b hs_ml (fun k ↦ ?_)
  exact expNegOp_eigenbasis (masslessDiracHamiltonian D hD c)
    (isSelfAdjoint_masslessDiracHamiltonian D hD c)
    (isNonnegative_masslessDiracHamiltonian D hD hc.le) b
    (fun j ↦ by
      rw [hdiag_ml]; exact ⟨diagUnboundedOp_basis_mem_domain b _ j,
        diagUnboundedOp_apply_basis b _ j⟩) hβ.le k

theorem isSelfAdjoint_massiveDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (m : ℝ) :
    IsSelfAdjoint (massiveDiracHamiltonian D hD m) :=
  TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero _ _ fun _ ↦ rfl

theorem isNonnegative_massiveDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    {m : ℝ} (hm : 0 ≤ m) :
    (massiveDiracHamiltonian D hD m).IsNonnegative := by
  rw [massiveDiracHamiltonian]
  exact isNonnegative_borelCalculus_real_of_nonneg D hD (fun t : ℝ ↦ t ^ 2 / (2 * m))
    (measurable_sq_div_const (2 * m)) fun t ↦ div_nonneg (sq_nonneg t) (by linarith)

theorem hasCompactResolvent_massiveDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) {m : ℝ} (hm : m ≠ 0) :
    (massiveDiracHamiltonian D hD m).HasCompactResolvent := by
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  rw [massiveDirac_eq_diag D hD m b hb]
  refine hasCompactResolvent_diagUnboundedOp b ?_
  have hlam := tendsto_abs_cofinite_of_hasCompactResolvent hcD b hb
  have hsq : Tendsto (fun k : κ ↦ |lam k| ^ 2 / |2 * m|) cofinite atTop :=
    Filter.Tendsto.atTop_div_const (abs_pos.mpr (mul_ne_zero two_ne_zero hm))
      ((tendsto_pow_atTop two_ne_zero).comp hlam)
  refine hsq.congr fun k ↦ ?_
  rw [abs_div, abs_pow, sq_abs]

theorem isExpTraceClass_massiveDiracHamiltonian (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) (hexpD : IsExpTraceClass (absDirac D hD)
      (isSelfAdjoint_absDirac D hD)) {m : ℝ} (hm : 0 < m) :
    IsExpTraceClass (massiveDiracHamiltonian D hD m)
      (isSelfAdjoint_massiveDiracHamiltonian D hD m) := by
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  have hdiag_abs := absDirac_eq_diag D hD b hb
  have hdiag_mv := massiveDirac_eq_diag D hD m b hb
  rw [isExpTraceClass_def] at hexpD ⊢
  intro β hβ
  rw [isExpTraceClassAt_def]
  set a : ℝ := β / (2 * m)
  have ha : 0 < a := div_pos hβ (by linarith)
  have hexp_a := hexpD a ha
  rw [isExpTraceClassAt_def] at hexp_a
  have hs_abs_c := summable_of_hilbertBasis_diagonal_isTraceClass hexp_a b (fun k ↦
    expNegOp_eigenbasis (absDirac D hD) (isSelfAdjoint_absDirac D hD)
      (isNonnegative_absDirac D hD) b (fun j ↦ by
        rw [hdiag_abs]; exact ⟨diagUnboundedOp_basis_mem_domain b _ j,
          diagUnboundedOp_apply_basis b _ j⟩) ha.le k)
  have hs_abs : Summable fun k : κ ↦ Real.exp (-a * |lam k|) :=
    hs_abs_c.congr fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hs_mv : Summable fun k : κ ↦ ‖(Real.exp (-β * ((lam k) ^ 2 / (2 * m))) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs_abs.mul_left
      (Real.exp a))
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -β * ((lam k) ^ 2 / (2 * m)) = -a * |lam k| ^ 2 by rw [sq_abs]; simp only [a]; ring,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : |lam k| ≤ |lam k| ^ 2 + 1 := by nlinarith [sq_nonneg (|lam k| - 1 / 2)]
    nlinarith
  refine isTraceClass_of_hilbertBasis_diagonal b hs_mv (fun k ↦ ?_)
  exact expNegOp_eigenbasis (massiveDiracHamiltonian D hD m)
    (isSelfAdjoint_massiveDiracHamiltonian D hD m)
    (isNonnegative_massiveDiracHamiltonian D hD hm.le) b
    (fun j ↦ by
      rw [hdiag_mv]; exact ⟨diagUnboundedOp_basis_mem_domain b _ j,
        diagUnboundedOp_apply_basis b _ j⟩) hβ.le k

end DiracHamiltonians

/-! ### 2. Spectral Actions and Trace-Class Proposition (Section 3) -/

section SpectralActionProfiles

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Spectral-action operator `φ(H)` for a bounded Borel profile `φ` on `[E₀, ∞)`. -/
def spectralActionOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (E₀ : ℝ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M) :
    ℋ →L[ℂ] ℋ :=
  realBorelOp H hH ((Set.Ici E₀).indicator φ) (hφ_meas.indicator measurableSet_Ici)
    (bounded_indicator_Ici_of_ge φ E₀ hφ_bdd)

theorem spectralActionOp_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (E₀ : ℝ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M) :
    spectralActionOp H hH φ hφ_meas E₀ hφ_bdd =
      realBorelOp H hH ((Set.Ici E₀).indicator φ) (hφ_meas.indicator measurableSet_Ici)
        (bounded_indicator_Ici_of_ge φ E₀ hφ_bdd) := (rfl)

/-- Spectral action `S = Tr(φ(H))` for a bounded Borel profile `φ` on `[E₀, ∞)`. -/
def spectralAction (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (E₀ : ℝ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M) : ℝ :=
  (spectralActionOp H hH φ hφ_meas E₀ hφ_bdd).operatorTrace.re

theorem spectralAction_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (E₀ : ℝ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M) :
    spectralAction H hH φ hφ_meas E₀ hφ_bdd =
      (spectralActionOp H hH φ hφ_meas E₀ hφ_bdd).operatorTrace.re := (rfl)

/-- Dirac-operator spectral action `S(f, D, Λ) := Tr(f(|D| / Λ))` (Section 3). -/
def diracSpectralAction (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (f : ℝ → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |f t| ≤ M) : ℝ :=
  (nonnegBorelOp (absDirac D hD) (isSelfAdjoint_absDirac D hD) (fun s : ℝ ↦ f (s / Λ))
    (hf_meas.comp (measurable_id.div_const Λ))
    ⟨hf_bdd.choose, hf_bdd.choose_spec.1, fun t ht ↦
      hf_bdd.choose_spec.2 (t / Λ) (div_nonneg ht hΛ.le)⟩).operatorTrace.re

theorem diracSpectralAction_def (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (f : ℝ → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |f t| ≤ M) :
    diracSpectralAction D hD f Λ hΛ hf_meas hf_bdd =
      (nonnegBorelOp (absDirac D hD) (isSelfAdjoint_absDirac D hD) (fun s : ℝ ↦ f (s / Λ))
        (hf_meas.comp (measurable_id.div_const Λ))
        ⟨hf_bdd.choose, hf_bdd.choose_spec.1, fun t ht ↦
          hf_bdd.choose_spec.2 (t / Λ) (div_nonneg ht hΛ.le)⟩).operatorTrace.re := (rfl)

private lemma planckDist_le_exp_bound {q β E₀ z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨z, hz.pos.le, fun ε _ ↦ planckDist_le_boltzmann hz.pos hq⟩
  · have hden : 0 < 1 - z * q * Real.exp (-β * E₀) := hz.one_sub_mul_exp_pos hβ le_rfl
    exact ⟨z / (1 - z * q * Real.exp (-β * E₀)), div_nonneg hz.pos.le hden.le,
      fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ hε⟩

private lemma planckDist_le_base {q β E₀ ε z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) (hε : E₀ ≤ ε) :
    planckDist q β z ε ≤ planckDist q β z E₀ := by
  rw [planckDist_def, planckDist_def]
  refine inv_anti₀ (hz.inv_mul_exp_sub_pos hβ le_rfl) ?_
  have hexp : Real.exp (β * E₀) ≤ Real.exp (β * ε) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hε hβ)
  have hmul := mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hz.pos).le
  linarith

private lemma abs_fNumber_exp_bound (h q β E₀ z : ℝ) (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, |fNumber h q β z ε| ≤ C * Real.exp (-β * ε) := by
  obtain ⟨C, hC0, hC⟩ := planckDist_le_exp_bound hβ hz
  refine ⟨|h| * C, mul_nonneg (abs_nonneg h) hC0, fun ε hε ↦ ?_⟩
  rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ hε), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ε hε) (abs_nonneg h)

private lemma abs_fLandauPotential_exp_bound (h q β E₀ z : ℝ) (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, |fLandauPotential h q β z ε| ≤ C * Real.exp (-β * ε) := by
  by_cases hq : q = 0
  · subst hq
    refine ⟨z * |h|, mul_nonneg hz.pos.le (abs_nonneg h), fun ε _ ↦ ?_⟩
    rw [fLandauPotential_zero, abs_mul, abs_mul, abs_of_pos hz.pos,
      abs_of_pos (Real.exp_pos _)]
  · obtain ⟨C, hC0, hC⟩ := abs_log_one_sub_mul_exp_le hβ hz
    refine ⟨(|h| / |q|) * C, mul_nonneg (div_nonneg (abs_nonneg h) (abs_nonneg q)) hC0,
      fun ε hε ↦ ?_⟩
    calc |fLandauPotential h q β z ε|
        = (|h| / |q|) * |Real.log (1 - z * q * Real.exp (-β * ε))| := by
            rw [fLandauPotential_of_ne_zero hq, abs_mul, abs_neg, abs_div]
      _ ≤ (|h| / |q|) * (C * Real.exp (-β * ε)) :=
            mul_le_mul_of_nonneg_left (hC ε hε) (div_nonneg (abs_nonneg h) (abs_nonneg q))
      _ = ((|h| / |q|) * C) * Real.exp (-β * ε) := by ring

private lemma mul_exp_neg_half_le {β ε : ℝ} (hβ : 0 < β) :
    ε * Real.exp (-(β / 2) * ε) ≤ 2 / β := by
  have h1 : (β / 2) * ε + 1 ≤ Real.exp ((β / 2) * ε) := Real.add_one_le_exp _
  have h2 : (β / 2) * ε ≤ Real.exp ((β / 2) * ε) := by linarith
  have hexp_pos : 0 < Real.exp ((β / 2) * ε) := Real.exp_pos _
  have hdiv : (β / 2) * ε * Real.exp (-(β / 2) * ε) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]
    exact h2
  calc ε * Real.exp (-(β / 2) * ε)
      = (2 / β) * ((β / 2) * ε * Real.exp (-(β / 2) * ε)) := by field_simp [hβ.ne']
    _ ≤ (2 / β) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 2 / β := mul_one _

private lemma abs_fEnergy_exp_bound (q β E₀ z : ℝ) (hβ : 0 < β) (hE₀ : 0 ≤ E₀)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, |fEnergy q β z ε| ≤ C * Real.exp (-(β / 2) * ε) := by
  obtain ⟨C, hC0, hC⟩ := planckDist_le_exp_bound hβ.le hz
  refine ⟨C * (2 / β), mul_nonneg hC0 (by positivity), fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ ε := hE₀.trans hε
  rw [fEnergy_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le hε), abs_of_nonneg hε0]
  have hexp_split : Real.exp (-β * ε) =
      Real.exp (-(β / 2) * ε) * Real.exp (-(β / 2) * ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc planckDist q β z ε * ε
      ≤ (C * Real.exp (-β * ε)) * ε := mul_le_mul_of_nonneg_right (hC ε hε) hε0
    _ = C * (ε * Real.exp (-(β / 2) * ε)) * Real.exp (-(β / 2) * ε) := by
        rw [hexp_split]; ring
    _ ≤ C * (2 / β) * Real.exp (-(β / 2) * ε) := by
        gcongr; exact mul_exp_neg_half_le hβ

private lemma abs_fEntropy_exp_bound (q β E₀ z : ℝ) (hβ : 0 < β) (hE₀ : 0 ≤ E₀)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, |fEntropy q β z ε| ≤ C * Real.exp (-(β / 2) * ε) := by
  obtain ⟨C, hC0, hC⟩ := planckDist_le_exp_bound hβ.le hz
  set ν₀ : ℝ := planckDist q β z E₀
  set A : ℝ := max |Real.log ν₀| |Real.log (z⁻¹ + |q|)|
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (le_max_left _ _)
  have hlog_bd : ∀ ε ≥ E₀, |Real.log (planckDist q β z ε)| ≤ A + β * ε := by
    intro ε hε
    have hε0 : 0 ≤ ε := hE₀.trans hε
    set ν : ℝ := planckDist q β z ε
    have hν_pos : 0 < ν := planckDist_pos hz hβ.le hε
    have hν_le : ν ≤ ν₀ := planckDist_le_base hβ.le hz hε
    rcases le_or_gt 1 ν with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have hlog_le : Real.log ν ≤ Real.log ν₀ := Real.log_le_log hν_pos hν_le
      have h1_le : Real.log ν₀ ≤ A := (le_abs_self _).trans (le_max_left _ _)
      linarith [mul_nonneg hβ.le hε0]
    · rw [abs_of_nonpos (Real.log_nonpos hν_pos.le h1.le), ← Real.log_inv]
      have hinv_eq : ν⁻¹ = z⁻¹ * Real.exp (β * ε) - q := by
        dsimp only [ν]; rw [planckDist_def, inv_inv]
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (β * ε) := Real.one_le_exp (mul_nonneg hβ.le hε0)
      have hq_le : -q ≤ |q| * Real.exp (β * ε) := by
        calc -q ≤ |q| := neg_le_abs q
          _ = |q| * 1 := (mul_one _).symm
          _ ≤ |q| * Real.exp (β * ε) := mul_le_mul_of_nonneg_left hexp_ge1 (abs_nonneg q)
      have hinv_le : ν⁻¹ ≤ (z⁻¹ + |q|) * Real.exp (β * ε) := by rw [hinv_eq]; linarith
      have hzq_pos : 0 < z⁻¹ + |q| := add_pos_of_pos_of_nonneg (inv_pos.mpr hz.pos) (abs_nonneg q)
      have hlog_le := Real.log_le_log (inv_pos.mpr hν_pos) hinv_le
      rw [Real.log_mul hzq_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have h2_le : Real.log (z⁻¹ + |q|) ≤ A := (le_abs_self _).trans (le_max_right _ _)
      linarith
  have hν_log_bd : ∀ ε ≥ E₀,
      planckDist q β z ε * |Real.log (planckDist q β z ε)| ≤
        C * (A + 2) * Real.exp (-(β / 2) * ε) := by
    intro ε hε
    have hε0 : 0 ≤ ε := hE₀.trans hε
    have hexp_split : Real.exp (-β * ε) =
        Real.exp (-(β / 2) * ε) * Real.exp (-(β / 2) * ε) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-(β / 2) * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbe : β * ε * Real.exp (-(β / 2) * ε) ≤ 2 := by
      calc β * ε * Real.exp (-(β / 2) * ε)
          = β * (ε * Real.exp (-(β / 2) * ε)) := by ring
        _ ≤ β * (2 / β) := mul_le_mul_of_nonneg_left (mul_exp_neg_half_le hβ) hβ.le
        _ = 2 := mul_div_cancel₀ 2 hβ.ne'
    calc planckDist q β z ε * |Real.log (planckDist q β z ε)|
        ≤ (C * Real.exp (-β * ε)) * (A + β * ε) :=
          mul_le_mul (hC ε hε) (hlog_bd ε hε) (abs_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = C * (A * Real.exp (-(β / 2) * ε) + β * ε * Real.exp (-(β / 2) * ε)) *
            Real.exp (-(β / 2) * ε) := by rw [hexp_split]; ring
      _ ≤ C * (A * 1 + 2) * Real.exp (-(β / 2) * ε) := by gcongr
      _ = C * (A + 2) * Real.exp (-(β / 2) * ε) := by ring
  have hhexp_le : ∀ ε ≥ E₀, Real.exp (-β * ε) ≤ Real.exp (-(β / 2) * ε) := fun ε hε ↦
    Real.exp_le_exp.mpr (by have := hE₀.trans hε; nlinarith)
  by_cases hq : q = 0
  · subst hq
    refine ⟨C * (1 + A + 2), mul_nonneg hC0 (by linarith), fun ε hε ↦ ?_⟩
    rw [fEntropy_def, qEntropyIntegrand_zero, abs_mul,
      abs_of_pos (planckDist_pos hz hβ.le hε)]
    have h1l : |1 - Real.log (planckDist 0 β z ε)| ≤ 1 + |Real.log (planckDist 0 β z ε)| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℝ) (-Real.log (planckDist 0 β z ε))
    have hν1 := (hC ε hε).trans (mul_le_mul_of_nonneg_left (hhexp_le ε hε) hC0)
    have hν2 := hν_log_bd ε hε
    calc planckDist 0 β z ε * |1 - Real.log (planckDist 0 β z ε)|
        ≤ planckDist 0 β z ε * (1 + |Real.log (planckDist 0 β z ε)|) :=
          mul_le_mul_of_nonneg_left h1l (planckDist_pos hz hβ.le hε).le
      _ = planckDist 0 β z ε + planckDist 0 β z ε * |Real.log (planckDist 0 β z ε)| := by ring
      _ ≤ C * Real.exp (-(β / 2) * ε) + C * (A + 2) * Real.exp (-(β / 2) * ε) := add_le_add hν1 hν2
      _ = C * (1 + A + 2) * Real.exp (-(β / 2) * ε) := by ring
  · refine ⟨C * (1 + |q| * ν₀ + A + 2),
      mul_nonneg hC0 (by have := (planckDist_pos hz hβ.le le_rfl).le; positivity), fun ε hε ↦ ?_⟩
    rw [fEntropy_def, qEntropyIntegrand_of_ne_zero hq]
    set ν : ℝ := planckDist q β z ε
    have hν_pos : 0 < ν := planckDist_pos hz hβ.le hε
    have hν_le : ν ≤ ν₀ := planckDist_le_base hβ.le hz hε
    have h1qν : 0 < 1 + q * ν := hz.one_add_mul_planckDist_pos hβ.le hε
    have hpart1 : |((1 + q * ν) / q) * Real.log (1 + q * ν)| ≤ (1 + |q| * ν₀) * ν := by
      rw [abs_mul, abs_div, abs_of_pos h1qν]
      rcases lt_or_gt_of_ne hq with hqn | hqp
      · have hle1 : 1 + q * ν ≤ 1 := by nlinarith
        rw [abs_of_nonpos (Real.log_nonpos h1qν.le hle1), ← Real.log_inv]
        have hlog_le : Real.log (1 + q * ν)⁻¹ ≤ (1 + q * ν)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1qν)
        have hid : (1 + q * ν)⁻¹ - 1 = (-q * ν) / (1 + q * ν) := by field_simp [h1qν.ne']; ring
        have habs_q : |q| = -q := abs_of_neg hqn
        have hmul1 : (1 + q * ν) / |q| * Real.log (1 + q * ν)⁻¹ ≤
            (1 + q * ν) / |q| * ((-q * ν) / (1 + q * ν)) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans_eq hid) (div_nonneg h1qν.le (abs_nonneg q))
        have hid2 : (1 + q * ν) / |q| * ((-q * ν) / (1 + q * ν)) = ν := by
          rw [habs_q]; field_simp [hqn.ne, h1qν.ne']
        refine (hmul1.trans_eq hid2).trans ?_
        have hmul_nn : 0 ≤ |q| * ν₀ * ν := by
          have := (planckDist_pos hz hβ.le le_rfl).le; positivity
        linarith
      · have hge1 : 1 ≤ 1 + q * ν := by nlinarith
        rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_pos hqp]
        have hlog_le : Real.log (1 + q * ν) ≤ q * ν := by
          simpa [add_sub_cancel_left] using Real.log_le_sub_one_of_pos h1qν
        have hmul1 : (1 + q * ν) / q * Real.log (1 + q * ν) ≤ (1 + q * ν) / q * (q * ν) :=
          mul_le_mul_of_nonneg_left hlog_le (div_nonneg h1qν.le hqp.le)
        have hid2 : (1 + q * ν) / q * (q * ν) = (1 + q * ν) * ν := by field_simp [hqp.ne']
        refine (hmul1.trans_eq hid2).trans ?_
        have hqν_le : q * ν ≤ q * ν₀ := mul_le_mul_of_nonneg_left hν_le hqp.le
        exact mul_le_mul_of_nonneg_right (by linarith) hν_pos.le
    have htri := abs_sub (((1 + q * ν) / q) * Real.log (1 + q * ν)) (ν * Real.log ν)
    rw [abs_mul ν (Real.log ν), abs_of_pos hν_pos] at htri
    have hpart1_exp : (1 + |q| * ν₀) * ν ≤ C * (1 + |q| * ν₀) * Real.exp (-(β / 2) * ε) := by
      have h1nn : 0 ≤ 1 + |q| * ν₀ := by
        have := (planckDist_pos hz hβ.le le_rfl).le; positivity
      calc (1 + |q| * ν₀) * ν
          ≤ (1 + |q| * ν₀) * (C * Real.exp (-β * ε)) := mul_le_mul_of_nonneg_left (hC ε hε) h1nn
        _ ≤ (1 + |q| * ν₀) * (C * Real.exp (-(β / 2) * ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhexp_le ε hε) hC0) h1nn
        _ = C * (1 + |q| * ν₀) * Real.exp (-(β / 2) * ε) := by ring
    exact htri.trans ((add_le_add (hpart1.trans hpart1_exp) (hν_log_bd ε hε)).trans_eq (by ring))

private lemma isTraceClass_spectralActionOp_of_exp_bound
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    [Nontrivial ℋ] (hexp : IsExpTraceClass H hH) (φ : ℝ → ℝ) (hφ : Measurable φ) (E₀ : ℝ)
    (hE₀ : E₀ ≤ minEigenvalue H hH hc hnn) {α C : ℝ} (hα : 0 < α) (hC0 : 0 ≤ C)
    (hbd : ∀ t ≥ E₀, |φ t| ≤ C * Real.exp (-α * t)) :
    ∃ (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M),
      IsTraceClass (spectralActionOp H hH φ hφ E₀ hφ_bdd) := by
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M :=
    ⟨C * Real.exp (-α * E₀), mul_nonneg hC0 (Real.exp_pos _).le, fun t ht ↦
      (hbd t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC0)⟩
  refine ⟨hφ_bdd, ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  rw [isExpTraceClass_def] at hexp
  have hexp_a := hexp α hα
  rw [isExpTraceClassAt_def] at hexp_a
  have hs_c := summable_of_hilbertBasis_diagonal_isTraceClass hexp_a b
    (fun k ↦ expNegOp_eigenbasis H hH hnn b hb hα.le k)
  have hs : Summable fun k : κ ↦ Real.exp (-α * lam k) :=
    hs_c.congr fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine isTraceClass_of_hilbertBasis_diagonal b (c := fun k : κ ↦ (φ (lam k) : ℂ)) ?_ fun k ↦ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs.mul_left C)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hbd (lam k) (hE₀.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k))
  · rw [spectralActionOp, realBorelOp_eigenbasis H hH b hb,
      Set.indicator_of_mem (hE₀.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k))]

private lemma measurable_planckDist (q β z : ℝ) : Measurable (planckDist q β z) := by
  have heq : planckDist q β z = fun ε : ℝ ↦ (z⁻¹ * Real.exp (β * ε) - q)⁻¹ :=
    funext (planckDist_def q β z)
  rw [heq]
  exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id))).sub measurable_const).inv

/-- `f_Number(H)` is trace-class under `IsExpTraceClass H` and `IsAdmissibleActivity` (Sec. 3). -/
theorem isTraceClass_fNumber (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (hexp : IsExpTraceClass H hH) (h q β z : ℝ) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ minEigenvalue H hH hc hnn, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fNumber h q β z) hf_meas
        (minEigenvalue H hH hc hnn) hf_bdd) := by
  have hmeas : Measurable (fNumber h q β z) := by
    have heq : fNumber h q β z = fun ε : ℝ ↦ h * planckDist q β z ε :=
      funext (fNumber_def h q β z)
    rw [heq]
    exact measurable_const.mul (measurable_planckDist q β z)
  obtain ⟨C, hC0, hbd⟩ := abs_fNumber_exp_bound h q β (minEigenvalue H hH hc hnn) z hβ.le hz
  obtain ⟨hbdd, htc⟩ := isTraceClass_spectralActionOp_of_exp_bound H hH hc hnn hexp
    (fNumber h q β z) hmeas (minEigenvalue H hH hc hnn) le_rfl hβ hC0 hbd
  exact ⟨hmeas, hbdd, htc⟩

/-- `f_LP(H)` is trace-class under `IsExpTraceClass H` and `IsAdmissibleActivity` (Sec. 3). -/
theorem isTraceClass_fLandauPotential (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (hexp : IsExpTraceClass H hH) (h q β z : ℝ) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    ∃ (hf_meas : Measurable (fLandauPotential h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ minEigenvalue H hH hc hnn,
        |fLandauPotential h q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fLandauPotential h q β z) hf_meas
        (minEigenvalue H hH hc hnn) hf_bdd) := by
  have hmeas : Measurable (fLandauPotential h q β z) := by
    by_cases hq : q = 0
    · subst hq
      have heq : fLandauPotential h 0 β z = fun ε : ℝ ↦ z * h * Real.exp (-β * ε) :=
        funext (fLandauPotential_zero h β z)
      rw [heq]
      exact measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))
    · have heq : fLandauPotential h q β z =
          fun ε : ℝ ↦ -(h / q) * Real.log (1 - z * q * Real.exp (-β * ε)) :=
        funext (fLandauPotential_of_ne_zero hq h β z)
      rw [heq]
      exact measurable_const.mul (Real.measurable_log.comp (measurable_const.sub
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))))
  obtain ⟨C, hC0, hbd⟩ :=
    abs_fLandauPotential_exp_bound h q β (minEigenvalue H hH hc hnn) z hβ.le hz
  obtain ⟨hbdd, htc⟩ := isTraceClass_spectralActionOp_of_exp_bound H hH hc hnn hexp
    (fLandauPotential h q β z) hmeas (minEigenvalue H hH hc hnn) le_rfl hβ hC0 hbd
  exact ⟨hmeas, hbdd, htc⟩

/-- `f_En(H)` is trace-class under `IsExpTraceClass H` and `IsAdmissibleActivity` (Sec. 3). -/
theorem isTraceClass_fEnergy (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (hexp : IsExpTraceClass H hH) (q β z : ℝ) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    ∃ (hf_meas : Measurable (fEnergy q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ minEigenvalue H hH hc hnn, |fEnergy q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fEnergy q β z) hf_meas
        (minEigenvalue H hH hc hnn) hf_bdd) := by
  have hmeas : Measurable (fEnergy q β z) := by
    have heq : fEnergy q β z = fun ε : ℝ ↦ planckDist q β z ε * ε :=
      funext (fEnergy_def q β z)
    rw [heq]
    exact (measurable_planckDist q β z).mul measurable_id
  obtain ⟨C, hC0, hbd⟩ := abs_fEnergy_exp_bound q β (minEigenvalue H hH hc hnn) z hβ
    (minEigenvalue_nonneg hH hc hnn) hz
  obtain ⟨hbdd, htc⟩ := isTraceClass_spectralActionOp_of_exp_bound H hH hc hnn hexp
    (fEnergy q β z) hmeas (minEigenvalue H hH hc hnn) le_rfl (half_pos hβ) hC0 hbd
  exact ⟨hmeas, hbdd, htc⟩

/-- `f_Ent(H)` is trace-class under `IsExpTraceClass H` and `IsAdmissibleActivity` (Sec. 3). -/
theorem isTraceClass_fEntropy (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (hexp : IsExpTraceClass H hH) (q β z : ℝ) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    ∃ (hf_meas : Measurable (fEntropy q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ minEigenvalue H hH hc hnn, |fEntropy q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fEntropy q β z) hf_meas
        (minEigenvalue H hH hc hnn) hf_bdd) := by
  have hν_meas := measurable_planckDist q β z
  have hmeas : Measurable (fEntropy q β z) := by
    by_cases hq : q = 0
    · subst hq
      have heq : fEntropy 0 β z = fun ε : ℝ ↦
          planckDist 0 β z ε * (1 - Real.log (planckDist 0 β z ε)) := funext fun ε ↦ by
        rw [fEntropy_def, qEntropyIntegrand_zero]
      rw [heq]
      exact hν_meas.mul (measurable_const.sub (Real.measurable_log.comp hν_meas))
    · have heq : fEntropy q β z = fun ε : ℝ ↦
          ((1 + q * planckDist q β z ε) / q) * Real.log (1 + q * planckDist q β z ε) -
            planckDist q β z ε * Real.log (planckDist q β z ε) := funext fun ε ↦ by
        rw [fEntropy_def, qEntropyIntegrand_of_ne_zero hq]
      rw [heq]
      exact (((measurable_const.add (measurable_const.mul hν_meas)).div_const q).mul
          (Real.measurable_log.comp (measurable_const.add (measurable_const.mul hν_meas)))).sub
          (hν_meas.mul (Real.measurable_log.comp hν_meas))
  obtain ⟨C, hC0, hbd⟩ := abs_fEntropy_exp_bound q β (minEigenvalue H hH hc hnn) z hβ
    (minEigenvalue_nonneg hH hc hnn) hz
  obtain ⟨hbdd, htc⟩ := isTraceClass_spectralActionOp_of_exp_bound H hH hc hnn hexp
    (fEntropy q β z) hmeas (minEigenvalue H hH hc hnn) le_rfl (half_pos hβ) hC0 hbd
  exact ⟨hmeas, hbdd, htc⟩

/-- Section 3 Proposition (L552–568): for any self-adjoint, nonnegative Hamiltonian `H` with
compact resolvent satisfying `IsExpTraceClass H` and `q ∈ [-1, 1]` with admissible activity `z`,
all four spectral-action profiles `f_LP`, `f_Number`, `f_En`, `f_Ent` are trace-class. -/
theorem spectralActions_isTraceClass (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (hexp : IsExpTraceClass H hH) (h q β z : ℝ) (_hq : q ∈ Set.Icc (-1 : ℝ) 1) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    (∃ hm hb, IsTraceClass (spectralActionOp H hH (fLandauPotential h q β z) hm
        (minEigenvalue H hH hc hnn) hb)) ∧
    (∃ hm hb, IsTraceClass (spectralActionOp H hH (fNumber h q β z) hm
        (minEigenvalue H hH hc hnn) hb)) ∧
    (∃ hm hb, IsTraceClass (spectralActionOp H hH (fEnergy q β z) hm
        (minEigenvalue H hH hc hnn) hb)) ∧
    (∃ hm hb, IsTraceClass (spectralActionOp H hH (fEntropy q β z) hm
        (minEigenvalue H hH hc hnn) hb)) :=
  ⟨isTraceClass_fLandauPotential H hH hc hnn hexp h q β z hβ hz,
   isTraceClass_fNumber H hH hc hnn hexp h q β z hβ hz,
   isTraceClass_fEnergy H hH hc hnn hexp q β z hβ hz,
   isTraceClass_fEntropy H hH hc hnn hexp q β z hβ hz⟩

end SpectralActionProfiles

/-! ### 3. Concrete Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

section ConcreteWitness

/-- Canonical orthonormal basis on `ℓ²(ℕ, ℂ)`. -/
def seqHilbertBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

/-- Concrete Dirac-type model operator `D e_k = (k + 1) e_k` on `ℓ²(ℕ, ℂ)`. -/
def seqDiracOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  diagUnboundedOp seqHilbertBasis (fun k : ℕ ↦ (k : ℝ) + 1)

theorem seqDiracOp_def :
    seqDiracOp = diagUnboundedOp seqHilbertBasis (fun k : ℕ ↦ (k : ℝ) + 1) := (rfl)

theorem isSelfAdjoint_seqDiracOp : IsSelfAdjoint seqDiracOp := by
  rw [seqDiracOp_def]
  exact isSelfAdjoint_diagUnboundedOp seqHilbertBasis _

theorem hasCompactResolvent_seqDiracOp : seqDiracOp.HasCompactResolvent := by
  rw [seqDiracOp_def]
  refine hasCompactResolvent_diagUnboundedOp seqHilbertBasis ?_
  rw [Filter.tendsto_atTop]
  intro C
  rw [Filter.eventually_cofinite]
  refine (Set.finite_lt_nat (Nat.ceil (max C 0))).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk
  have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hpos] at hk
  change k < Nat.ceil (max C 0)
  by_contra hge
  have hle : max C 0 ≤ (k : ℝ) := Nat.ceil_le.mp (not_lt.mp hge)
  linarith [le_max_left C 0]

theorem nontrivial_l2Nat : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨⟨seqHilbertBasis 0, 0, seqHilbertBasis.orthonormal.ne_zero 0⟩⟩

theorem witness_satisfies_spectral_hypotheses {c m q β z : ℝ} (hc_pos : 0 < c) (hm_pos : 0 < m)
    (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    IsSelfAdjoint seqDiracOp ∧
    seqDiracOp.HasCompactResolvent ∧
    IsExpTraceClass (absDirac seqDiracOp isSelfAdjoint_seqDiracOp)
      (isSelfAdjoint_absDirac seqDiracOp isSelfAdjoint_seqDiracOp) ∧
    IsExpTraceClass (masslessDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp c)
      (isSelfAdjoint_masslessDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp c) ∧
    IsExpTraceClass (massiveDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp m)
      (isSelfAdjoint_massiveDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp m) ∧
    (let _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := nontrivial_l2Nat
     ∃ hm hb, IsTraceClass (spectralActionOp
      (masslessDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp c)
      (isSelfAdjoint_masslessDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp c)
      (fNumber 1 q β z) hm
      (minEigenvalue _ (isSelfAdjoint_masslessDiracHamiltonian seqDiracOp
          isSelfAdjoint_seqDiracOp c)
        (hasCompactResolvent_masslessDiracHamiltonian seqDiracOp isSelfAdjoint_seqDiracOp
          hasCompactResolvent_seqDiracOp hc_pos.ne')
        (isNonnegative_masslessDiracHamiltonian seqDiracOp
          isSelfAdjoint_seqDiracOp hc_pos.le)) hb)) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := nontrivial_l2Nat
  have hD := isSelfAdjoint_seqDiracOp
  have hcD := hasCompactResolvent_seqDiracOp
  have hb_seq : ∀ k : ℕ, ∃ hk : seqHilbertBasis k ∈ seqDiracOp.domain,
      seqDiracOp ⟨seqHilbertBasis k, hk⟩ = (((k : ℝ) + 1 : ℝ) : ℂ) • seqHilbertBasis k :=
    fun k ↦ by
      rw [seqDiracOp_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ k, diagUnboundedOp_apply_basis _ _ k⟩
  have hexp_abs :
      IsExpTraceClass (absDirac seqDiracOp hD) (isSelfAdjoint_absDirac seqDiracOp hD) := by
    have hdiag_abs := absDirac_eq_diag seqDiracOp hD seqHilbertBasis hb_seq
    rw [isExpTraceClass_def]
    intro α hα
    rw [isExpTraceClassAt_def]
    have hgeom : Summable fun k : ℕ ↦ Real.exp (-α) * (Real.exp (-α)) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left _
    have hs : Summable fun k : ℕ ↦ ‖(Real.exp (-α * |(k : ℝ) + 1|) : ℂ)‖ :=
      hgeom.congr fun k ↦ by
        have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        rw [abs_of_nonneg hnn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show -α * ((k : ℝ) + 1) = -α + (k : ℕ) * (-α) by ring, Real.exp_add,
          Real.exp_nat_mul]
    refine isTraceClass_of_hilbertBasis_diagonal seqHilbertBasis hs fun k ↦ ?_
    exact expNegOp_eigenbasis (absDirac seqDiracOp hD) (isSelfAdjoint_absDirac seqDiracOp hD)
      (isNonnegative_absDirac seqDiracOp hD) seqHilbertBasis (fun j ↦ by
        rw [hdiag_abs]; exact ⟨diagUnboundedOp_basis_mem_domain _ _ j,
          diagUnboundedOp_apply_basis _ _ j⟩) hα.le k
  have hexp_ml := isExpTraceClass_masslessDiracHamiltonian seqDiracOp hD hcD hexp_abs hc_pos
  have hexp_mv := isExpTraceClass_massiveDiracHamiltonian seqDiracOp hD hcD hexp_abs hm_pos
  have hml_sa := isSelfAdjoint_masslessDiracHamiltonian seqDiracOp hD c
  have hml_cr := hasCompactResolvent_masslessDiracHamiltonian seqDiracOp hD hcD hc_pos.ne'
  have hml_nn := isNonnegative_masslessDiracHamiltonian seqDiracOp hD hc_pos.le
  have hz_ml : IsAdmissibleActivity q β (minEigenvalue _ hml_sa hml_cr hml_nn) z :=
    hz.mono_energy hβ.le (minEigenvalue_nonneg hml_sa hml_cr hml_nn)
  obtain ⟨hm, hb, htc⟩ := (spectralActions_isTraceClass _ hml_sa hml_cr hml_nn hexp_ml 1 q β z
    hq hβ hz_ml).2.1
  exact ⟨hD, hcD, hexp_abs, hexp_ml, hexp_mv, hm, hb, htc⟩

end ConcreteWitness

end Papers.arxiv_2210_06395
