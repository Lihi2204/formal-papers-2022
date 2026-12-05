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

public import Papers.arxiv_2210_06395.ContinuumLimit
public import Papers.arxiv_2210_06395.FiniteVolumeMassless

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Section 8 Comparison Remarks for `arXiv:2210.06395`

Section 8, Remarks 1 and 2 (`\label{rmsex}`, `asyquJTPArev.tex`, L977–989) for Fabio Ciolli and
Francesco Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"*
(`arXiv:2210.06395`):

* **Remark 1 (`L977–983`)**: when `min σ(H)` is an eigenvalue of finite nonzero multiplicity
  `g(E₀)`, the ground-state occupation `n_q(E₀) = g(E₀) (z⁻¹ e^{β E₀} - q)⁻¹` remains strictly
  finite and positive under `IsAdmissibleActivity` (explicitly `hz / (1 - zq)` with multiplicity `1`
  on the finite-volume torus $\mathbb{T}^d$).
* **Remark 2 (`L986–989`)**: exact identification of the finite-volume leading coefficients in
  Propositions `\ref{mssv}` and `\ref{lere}` with the continuum spectral actions of Section 4 at
  $V_d = L^d$ across all $q \in [-1, 1]$.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped LinearPMap

namespace Papers.arxiv_2210_06395

private lemma finite_fiber_of_compactResolvent {κ ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hc : H.HasCompactResolvent)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    {k : κ | lam k = ε}.Finite := by
  refine ((hc.northcott_norm_of_orthonormal b.orthonormal hb).finite_le |ε|).subset fun k hk ↦ ?_
  change ‖(lam k : ℂ)‖ ≤ |ε|
  rw [hk, Complex.norm_real, Real.norm_eq_abs]

/-- Section 8, Remark 1 (`L977–983`): for any nontrivial nonnegative self-adjoint Hamiltonian `H`
with compact resolvent, `minEigenvalue H` is an eigenvalue of strictly positive finite multiplicity
`eigenMultiplicity H hH (minEigenvalue H hH hc hnn) > 0`. -/
theorem eigenMultiplicity_minEigenvalue_pos {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ]
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent)
    (hnn : H.IsNonnegative) :
    0 < eigenMultiplicity H hH (minEigenvalue H hH hc hnn) := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hS := spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  have hmem : minEigenvalue H hH hc hnn ∈ Set.range lam := by
    rw [← hS]
    exact minEigenvalue_mem_spectrum hH hc hnn
  obtain ⟨k₀, hk₀⟩ := hmem
  rw [eigenMultiplicity_eq_ncard_of_hilbertBasis hH hc b hb]
  exact (Set.ncard_pos (finite_fiber_of_compactResolvent hc b hb _)).mpr ⟨k₀, hk₀⟩

/-- Section 8, Remark 1 (`L979–983`): under `IsAdmissibleActivity`, the ground-state occupation
`totalOccupation (eigenMultiplicity H hH) q β z (minEigenvalue H)` is strictly finite and positive,
so no macroscopic condensation term appears when `min σ(H)` is an eigenvalue. -/
theorem groundState_occupation_pos {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ]
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent)
    (hnn : H.IsNonnegative) {q β z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    0 < totalOccupation (eigenMultiplicity H hH) q β z (minEigenvalue H hH hc hnn) := by
  rw [totalOccupation_def]
  have hg : (0 : ℝ) < (eigenMultiplicity H hH (minEigenvalue H hH hc hnn) : ℝ) :=
    Nat.cast_pos.mpr (eigenMultiplicity_minEigenvalue_pos H hH hc hnn)
  exact mul_pos hg (planckDist_pos hz hβ le_rfl)

/-- Splitting the number spectral action of a compact-resolvent Hamiltonian into the finite
ground-state occupation `h * totalOccupation (eigenMultiplicity H hH) q β z E₀` and the remaining
spectrum levels (`Section 8`, `L979–983`). -/
theorem spectralAction_fNumber_eq_groundState_add_excited {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ]
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent)
    (hnn : H.IsNonnegative) (hexp : IsExpTraceClass H hH) {h q β z : ℝ}
    (_hh : 0 < h) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    let E₀ := minEigenvalue H hH hc hnn
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |fNumber h q β z t| ≤ M),
      spectralAction H hH (fNumber h q β z) hf_meas E₀ hf_bdd =
        h * totalOccupation (eigenMultiplicity H hH) q β z E₀ +
          ∑' ε : {ε : Complex.ofReal ⁻¹' H.spectrum // ε.1 ≠ E₀},
            h * totalOccupation (eigenMultiplicity H hH) q β z ε.1.1 := by
  classical
  dsimp only
  set E₀ := minEigenvalue H hH hc hnn
  obtain ⟨hf_meas, hf_bdd, _htc⟩ := isTraceClass_fNumber H hH hc hnn hexp h q β z hβ hz
  refine ⟨hf_meas, hf_bdd, ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hS := spectrum_real_eq_range_of_hilbertBasis hH hc b hb
  have hmin_spec : E₀ ∈ (Complex.ofReal ⁻¹' H.spectrum) := minEigenvalue_mem_spectrum hH hc hnn
  have hlam_ge : ∀ k : κ, E₀ ≤ lam k := fun k ↦ minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k
  have hsum_abs : Summable fun k : κ ↦ ‖fNumber h q β z (lam k)‖ := by
    have hexp_tc : IsExpTraceClassAt H hH hβ.le :=
      (isExpTraceClass_def H hH).mp hexp β hβ
    rw [isExpTraceClassAt_def] at hexp_tc
    have hsumm_exp : Summable fun k : κ ↦ ‖(Real.exp (-β * lam k) : ℂ)‖ :=
      summable_of_hilbertBasis_diagonal_isTraceClass hexp_tc b fun k ↦
        expNegOp_eigenbasis H hH hnn b hb hβ.le k
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
      rcases le_or_gt q 0 with hq | hq
      · exact ⟨z, hz.pos.le, fun _ _ ↦ planckDist_le_boltzmann hz.pos hq⟩
      · have hden : 0 < 1 - z * q * Real.exp (-β * E₀) := hz.one_sub_mul_exp_pos hβ.le le_rfl
        exact ⟨z / (1 - z * q * Real.exp (-β * E₀)), div_nonneg hz.pos.le hden.le,
          fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ.le hε⟩
    obtain ⟨C, _, hC⟩ := hbd
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsumm_exp.mul_left (|h| * C))
    rw [Real.norm_eq_abs, fNumber_def, abs_mul,
      abs_of_pos (planckDist_pos hz hβ.le (hlam_ge k)), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (lam k) (hlam_ge k)) (abs_nonneg h)
  have hs_spec : Summable fun ε : Complex.ofReal ⁻¹' H.spectrum ↦
      (eigenMultiplicity H hH ε.1 : ℝ) * fNumber h q β z ε.1 :=
    summable_eigenMultiplicity_mul_of_hilbertBasis hH hc b hb hsum_abs
  have hts_eq :
      spectralAction H hH (fNumber h q β z) hf_meas E₀ hf_bdd =
        ∑' ε : Complex.ofReal ⁻¹' H.spectrum,
          (eigenMultiplicity H hH ε.1 : ℝ) * fNumber h q β z ε.1 := by
    have heig : ∀ k : κ,
        spectralActionOp H hH (fNumber h q β z) hf_meas E₀ hf_bdd (b k) =
          (fNumber h q β z (lam k) : ℂ) • b k := fun k ↦ by
      rw [spectralActionOp_def, realBorelOp_eigenbasis H hH b hb _
        (hf_meas.indicator measurableSet_Ici)
        (bounded_indicator_Ici_of_ge (fNumber h q β z) E₀ hf_bdd) k,
        Set.indicator_of_mem (hlam_ge k)]
    rw [spectralAction_def]
    have htr := operatorTrace_of_hilbertBasis_diagonal b
      (c := fun k : κ ↦ (fNumber h q β z (lam k) : ℂ))
      (by simpa only [Complex.norm_real] using hsum_abs) heig
    rw [htr, ← Complex.ofReal_tsum, Complex.ofReal_re,
      tsum_eigenMultiplicity_mul_eq_tsum_of_hilbertBasis hH hc b hb hsum_abs.of_norm]
  let e₀ : Complex.ofReal ⁻¹' H.spectrum := ⟨E₀, hmin_spec⟩
  let φ : (Complex.ofReal ⁻¹' H.spectrum) → ℝ :=
    fun ε ↦ (eigenMultiplicity H hH ε.1 : ℝ) * fNumber h q β z ε.1
  have h1 : HasSum (({e₀} : Set (Complex.ofReal ⁻¹' H.spectrum)).indicator φ) (φ e₀) := by
    have heq : ({e₀} : Set (Complex.ofReal ⁻¹' H.spectrum)).indicator φ =
        fun ε ↦ if ε = e₀ then φ e₀ else 0 := by
      ext ε
      by_cases hε : ε = e₀ <;> simp [hε]
    rw [heq]
    exact hasSum_ite_eq e₀ (φ e₀)
  have h2 : HasSum (({e₀} : Set (Complex.ofReal ⁻¹' H.spectrum))ᶜ.indicator φ)
      (∑' ε : {ε : Complex.ofReal ⁻¹' H.spectrum // ε.1 ≠ E₀}, φ ε.1) := by
    have heq : ({e₀} : Set (Complex.ofReal ⁻¹' H.spectrum))ᶜ =
        {ε : Complex.ofReal ⁻¹' H.spectrum | ε.1 ≠ E₀} := by
      ext ε; simp [e₀, Subtype.ext_iff]
    rw [heq]
    exact (hasSum_subtype_iff_indicator (f := φ)
      (s := {ε : Complex.ofReal ⁻¹' H.spectrum | ε.1 ≠ E₀})).mp
      (hs_spec.subtype (fun ε : Complex.ofReal ⁻¹' H.spectrum ↦ ε.1 ≠ E₀)).hasSum
  have hsplit : (∑' ε : Complex.ofReal ⁻¹' H.spectrum, φ ε) =
      φ e₀ + ∑' ε : {ε : Complex.ofReal ⁻¹' H.spectrum // ε.1 ≠ E₀}, φ ε.1 :=
    ((h1.add h2).congr_fun fun ε ↦
      (congrFun (Set.indicator_self_add_compl ({e₀} : Set _) φ) ε).symm).tsum_eq
  rw [hts_eq]
  change (∑' ε, φ ε) = _
  rw [hsplit]
  have hφ_eq : ∀ ε : Complex.ofReal ⁻¹' H.spectrum,
      φ ε = h * totalOccupation (eigenMultiplicity H hH) q β z ε.1 := fun ε ↦ by
    dsimp only [φ]
    rw [fNumber_def, totalOccupation_def]
    ring
  rw [hφ_eq e₀]
  congr 1
  exact tsum_congr fun ε ↦ hφ_eq ε.1

/-- On the finite-volume torus $\mathbb{T}^d$, the ground level `0` of
`torusMasslessHamiltonian` has exact multiplicity `1` (`Section 8`, `L981–982`). -/
theorem eigenMultiplicity_torusMasslessHamiltonian_zero (d : ℕ) {h c L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    eigenMultiplicity (torusMasslessHamiltonian d h c L)
      (isSelfAdjoint_torusMasslessHamiltonian d h c L) 0 = 1 := by
  have hb : ∀ k : Fin d → ℤ,
      ∃ hk : UnitAddTorus.mFourierBasis (d := Fin d) k ∈
          (torusMasslessHamiltonian d h c L).domain,
        torusMasslessHamiltonian d h c L
            ⟨UnitAddTorus.mFourierBasis (d := Fin d) k, hk⟩ =
          (torusMasslessEigenvalue h c L k : ℂ) •
            UnitAddTorus.mFourierBasis (d := Fin d) k := fun k ↦ by
    rw [torusMasslessHamiltonian_def]
    exact ⟨diagUnboundedOp_basis_mem_domain _ _ k, diagUnboundedOp_apply_basis _ _ k⟩
  rw [eigenMultiplicity_eq_ncard_of_hilbertBasis
    (isSelfAdjoint_torusMasslessHamiltonian d h c L)
    (hasCompactResolvent_torusMasslessHamiltonian d hh hc hL)
    (UnitAddTorus.mFourierBasis (d := Fin d)) hb 0]
  have hset : {k : Fin d → ℤ | torusMasslessEigenvalue h c L k = 0} = {(0 : Fin d → ℤ)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, torusMasslessEigenvalue_def]
    have hα : c * (h / L) ≠ 0 := (mul_pos hc (div_pos hh hL)).ne'
    constructor
    · intro hk
      rcases mul_eq_zero.mp hk with h0 | h0
      · exact absurd h0 hα
      · have hzero : WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)) = 0 := norm_eq_zero.mp h0
        ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hzero
        simpa using hi
    · rintro rfl
      have hzero : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext; simp
      rw [hzero, norm_zero, mul_zero]
  rw [hset, Set.ncard_singleton]

/-- On the finite-volume torus $\mathbb{T}^d$, the ground level `0` of
`torusMassiveHamiltonian` has exact multiplicity `1` (`Section 8`, `L981–982`). -/
theorem eigenMultiplicity_torusMassiveHamiltonian_zero (d : ℕ) {h m L : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    eigenMultiplicity (torusMassiveHamiltonian d h m L)
      (isSelfAdjoint_torusMassiveHamiltonian d h m L) 0 = 1 := by
  have hb : ∀ k : Fin d → ℤ,
      ∃ hk : UnitAddTorus.mFourierBasis (d := Fin d) k ∈
          (torusMassiveHamiltonian d h m L).domain,
        torusMassiveHamiltonian d h m L
            ⟨UnitAddTorus.mFourierBasis (d := Fin d) k, hk⟩ =
          (torusMassiveEigenvalue h m L k : ℂ) •
            UnitAddTorus.mFourierBasis (d := Fin d) k := fun k ↦ by
    rw [torusMassiveHamiltonian_def]
    exact ⟨diagUnboundedOp_basis_mem_domain _ _ k, diagUnboundedOp_apply_basis _ _ k⟩
  rw [eigenMultiplicity_eq_ncard_of_hilbertBasis
    (isSelfAdjoint_torusMassiveHamiltonian d h m L)
    (hasCompactResolvent_torusMassiveHamiltonian d hh hm hL)
    (UnitAddTorus.mFourierBasis (d := Fin d)) hb 0]
  have hset : {k : Fin d → ℤ | torusMassiveEigenvalue h m L k = 0} = {(0 : Fin d → ℤ)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, torusMassiveEigenvalue_def]
    have hα : (h / L) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos hh hL).ne'
    have hm2 : 2 * m ≠ 0 := by positivity
    constructor
    · intro hk
      rcases div_eq_zero_iff.mp hk with hnum | hden
      · rcases mul_eq_zero.mp hnum with h0 | h0
        · exact absurd h0 hα
        · have hzero : WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          ext i
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hzero
          simpa using hi
      · exact absurd hden hm2
    · rintro rfl
      have hzero : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext; simp
      rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div]
  rw [hset, Set.ncard_singleton]

private lemma integral_Ioi_planck_neg_eq (d : ℕ) (α : ℕ) {q z : ℝ} (hq : q < 0) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ α) - q) =
      |q|⁻¹ * ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp (y ^ α) + 1) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [abs_of_neg hq]
  have hq0 : q ≠ 0 := hq.ne
  have hq_neg : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hid : z⁻¹ * Real.exp (y ^ α) - q =
      ((z * -q)⁻¹ * Real.exp (y ^ α) + 1) * (-q) := by
    field_simp [hq_neg]
    ring
  rw [hid, div_mul_eq_div_div, div_eq_inv_mul]

private lemma integral_Ioi_planck_pos_eq (d : ℕ) (α : ℕ) {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ α) - q) =
      q⁻¹ * ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hid : z⁻¹ * Real.exp (y ^ α) - q = ((z * q)⁻¹ * Real.exp (y ^ α) - 1) * q := by
    field_simp [hq.ne', hz.ne']
  rw [hid, div_mul_eq_div_div, div_eq_inv_mul]

/-- Section 8, Remark 2 (`L986–989`): when $V_d = L^d$, the leading asymptotic term of the
finite-volume massless torus spectral action (Proposition `\ref{lere}`) equals the continuum
spectral action `continuumMasslessNumber d (L ^ d) h c q β z` across all $q \in [-1, 1]$. -/
theorem finiteVolume_leading_eq_continuumMasslessNumber {d : ℕ} (hd : 1 ≤ d)
    {h c L q β z : ℝ} (hh : 0 < h) (hc : 0 < c) (_hL : 0 < L)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hβ : 0 < β) (hz : IsAdmissibleActivity q 1 0 z) :
    (L ^ d * solidAngle d / (c ^ d * h ^ (d - 1)) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - q)) / β ^ d =
      continuumMasslessNumber d (L ^ d) h c q β z := by
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · rw [continuumMasslessNumber_of_neg hd hc hh hq0 hqn hβ hz.pos]
    have hint := integral_Ioi_planck_neg_eq d 1 (z := z) hqn
    simp only [pow_one] at hint
    rw [hint]
    have hq_ne : |q| ≠ 0 := abs_ne_zero.mpr hqn.ne
    field_simp [hq_ne, hc.ne', hh.ne', hβ.ne']
  · rw [continuumMasslessNumber_zero hd hc hh hβ hz.pos]
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - 0)) =
          z * ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sub_zero, Real.exp_neg]
      field_simp [hz.pos.ne', (Real.exp_pos y).ne']
    rw [hcongr]
    field_simp [hc.ne', hh.ne', hβ.ne']
  · have hz1 : z < 1 / q := by simpa using hz.lt_exp_div hqp
    have hcon := continuumMasslessNumber_of_pos hd (V := L ^ d) (a := 0) hc hh hqp hq1 hβ
      hz.pos hz1
    simp only [zero_mul, add_zero] at hcon
    rw [hcon]
    have hint := integral_Ioi_planck_pos_eq d 1 hqp hz.pos
    simp only [pow_one] at hint
    rw [hint]
    field_simp [hqp.ne', hc.ne', hh.ne', hβ.ne']

/-- Section 8, Remark 2 (`L986–989`): when $V_d = L^d$, the leading asymptotic term of the
finite-volume massive torus spectral action (Proposition `\ref{mssv}`) equals the continuum
spectral action `continuumMassiveNumber d (L ^ d) h m q β z` across all $q \in [-1, 1]$. -/
theorem finiteVolume_leading_eq_continuumMassiveNumber {d : ℕ} (hd : 1 ≤ d)
    {h m L q β z : ℝ} (hh : 0 < h) (hm : 0 < m) (_hL : 0 < L)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hβ : 0 < β) (hz : IsAdmissibleActivity q 1 0 z) :
    (L ^ d * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q)) /
        β ^ ((d : ℝ) / 2) =
      continuumMassiveNumber d (L ^ d) h m q β z := by
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · rw [continuumMassiveNumber_of_neg hd hm hh hq0 hqn hβ hz.pos]
    rw [integral_Ioi_planck_neg_eq d 2 (z := z) hqn]
    have hq_ne : |q| ≠ 0 := abs_ne_zero.mpr hqn.ne
    have hβ_ne : β ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    field_simp [hq_ne, hh.ne', hβ_ne]
  · rw [continuumMassiveNumber_zero hd hm hh hβ hz.pos]
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - 0)) =
          z * ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sub_zero, Real.exp_neg]
      field_simp [hz.pos.ne', (Real.exp_pos (y ^ 2)).ne']
    rw [hcongr]
    have hβ_ne : β ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    field_simp [hh.ne', hβ_ne]
  · have hz1 : z < 1 / q := by simpa using hz.lt_exp_div hqp
    have hcon := continuumMassiveNumber_of_pos hd (V := L ^ d) (a := 0) hm hh hqp hq1 hβ
      hz.pos hz1
    simp only [zero_mul, add_zero] at hcon
    rw [hcon, integral_Ioi_planck_pos_eq d 2 hqp hz.pos]
    have hβ_ne : β ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    field_simp [hqp.ne', hh.ne', hβ_ne]

/-- Direct asymptotic comparison between massless finite-volume torus and continuum spectral
actions at $V_d = L^d$ (`Section 8`, `L986–989`), including any continuum condensate term
`a * hz / (1 - zq)`. -/
theorem torusMasslessNumber_sub_continuum_isLittleO {d : ℕ} (hd : 1 ≤ d)
    {h c L q z : ℝ} (a : ℝ) (hh : 0 < h) (hc : 0 < c) (hL : 0 < L)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    (fun β : ℝ ↦
      torusMasslessNumber d h c L q β z -
        (continuumMasslessNumber d (L ^ d) h c q β z + a * (h * z / (1 - z * q)))) =o[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  have h1 : (fun β : ℝ ↦
      torusMasslessNumber d h c L q β z - continuumMasslessNumber d (L ^ d) h c q β z)
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
    refine (torusMasslessNumber_asymptotic hd hh hc hL hq0 hq1 hz).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [finiteVolume_leading_eq_continuumMasslessNumber hd hh hc hL hq0 hq1 hβ hz]
  have h2 := condensate_isLittleO_massless hd a h q z
  refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with β
  ring

/-- Direct $o(\beta^\infty)$ comparison between massive finite-volume torus and continuum spectral
actions at $V_d = L^d$ (`Section 8`, `L986–989`). -/
theorem torusMassiveNumber_sub_continuum_rapidDecay {d : ℕ} (hd : 1 ≤ d)
    {h m L q z : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    IsLittleORapidDecay fun β : ℝ ↦
      torusMassiveNumber d h m L q β z - continuumMassiveNumber d (L ^ d) h m q β z := by
  rw [isLittleORapidDecay_def]
  intro n
  refine ((isLittleORapidDecay_def _).mp
    (torusMassiveNumber_asymptotic hd hh hm hL hq0 hq1 hz) n).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [finiteVolume_leading_eq_continuumMassiveNumber hd hh hm hL hq0 hq1 hβ hz]

end Papers.arxiv_2210_06395
