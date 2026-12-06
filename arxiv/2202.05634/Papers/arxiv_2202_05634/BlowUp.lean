module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_05634.BlowUpEstimate
public import Papers.arxiv_2202_05634.CauchyProblem
public import Papers.arxiv_2202_05634.FiniteSpeed
public import Papers.arxiv_2202_05634.InitialVelocity
public import Papers.arxiv_2202_05634.SobolevBridge

import PaperLib.Analysis.Sobolev.RealLineH2
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Sobolev.W1p.Morrey

/-!
# Finite-Time Blow-Up for Relaxed Compressible Navier–Stokes Equations

Formalization of Theorem 2.4 of Johannes Bärlin, *Blow-up of solutions to relaxed compressible
Navier–Stokes equations in divergence form* (`arXiv:2202.05634v1`), establishing finite-time
blow-up of maximal `H²(ℝ)` solutions (and general `C¹_b` classical solutions) via a simultaneous
continuity bootstrap and the integrated Riccati comparison inequality from `BlowUpEstimate.lean`,
together with a concrete non-degenerate intended-domain witness and counterexamples to two
preprint errata.

## Main declarations

* `Papers.arxiv_2202_05634.blowUp_of_isC1BoundedSolOn`: finite-time blow-up and critical initial
  momentum bound for any `C¹_b` classical solution with Theorem 2.4 initial data.
* `Papers.arxiv_2202_05634.blowUp_of_isH2SolOn`: corollary for any `H²` solution (`IsH2SolOn`).
* `Papers.arxiv_2202_05634.blowUp_maximal_h2_solution`: Theorem 2.4 combining Lemma 2.1 maximal
  `H²(ℝ)` existence with finite-time blow-up `T < ⊤` and the initial threshold inequality `(2.9)`.
* `Papers.arxiv_2202_05634.exists_blowUp_initialData_witness`: concrete nonconstant smooth
  compactly supported initial data satisfying all Theorem 2.4 hypotheses and blowing up in finite
  time.
* `Papers.arxiv_2202_05634.exists_contDiff_one_not_memH2`: disproof that `C¹(ℝ)` compactly
  supported initial data automatically belongs to `H²(ℝ)`.
* `Papers.arxiv_2202_05634.exists_printed_S2_bound_failure`: disproof of the pointwise-in-time
  `L²` stress bound printed in eq. `(2.19)` at `t = 0` for a genuine Lemma 2.1
  solution satisfying all Theorem 2.4 hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2202.05634v1`, lines 250–407):
  * Theorem 2.4 (Eqs. `(2.4)`–`(2.9)`, `(2.20)`–`(2.22)`):
    `blowUp_of_isC1BoundedSolOn`, `blowUp_of_isH2SolOn`,
    `blowUp_maximal_h2_solution`.

## Formalization Notes

* `main.tex` (`arXiv:2202.05634v1`, line 251 vs. line 159):
  Theorem 2.4 states `(ρ₀, S₀) ∈ C¹(ℝ)` before invoking Lemma 2.1, which requires
  `(ρ₀ - 1, S₀) ∈ H²(ℝ)` (`exists_contDiff_one_not_memH2`).
* `main.tex` (`arXiv:2202.05634v1`, lines 348–352, Eq. `(2.19)`):
  the printed pointwise inequality
  `\int S^2(t,x)\,dx \le H_0 + \frac{\max \rho_0}{2} \|u_{L,M}\|_{L^2}^2` fails even at `t = 0`
  for genuine Theorem 2.4 solutions (`exists_printed_S2_bound_failure`); the time-integrated bound
  `integral_S_sq_time_le` suffices for the Riccati argument.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Support and range helpers -/

private lemma eq_zero_of_tsupport_subset_Ioo {f : ℝ → ℝ} {R : ℝ}
    (hsupp : tsupport f ⊆ Ioo (-R) R) {x : ℝ} (hx : R ≤ |x|) : f x = 0 := by
  by_contra hne
  have hmem : x ∈ Ioo (-R) R := hsupp (subset_tsupport f hne)
  have habs : |x| < R := abs_lt.mpr hmem
  linarith

private lemma one_le_sSup_range_of_support {ρ₀ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R) :
    1 ≤ sSup (Set.range ρ₀) := by
  have hbdd : BddAbove (Set.range ρ₀) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hρ₀_cont.continuousOn
    refine ⟨max C 1, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : |x| < R
    · have hmem : x ∈ Icc (-R) R := ⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩
      exact (le_abs_self _).trans ((hC x hmem).trans (le_max_left C 1))
    · have heq : ρ₀ x - 1 = 0 := eq_zero_of_tsupport_subset_Ioo hρ₀_supp (not_lt.mp hx)
      have h1 : ρ₀ x = 1 := sub_eq_zero.mp heq
      rw [h1]
      exact le_max_right C 1
  have hval : ρ₀ R = 1 :=
    sub_eq_zero.mp (eq_zero_of_tsupport_subset_Ioo hρ₀_supp (by rw [abs_of_pos hR]))
  exact hval ▸ le_csSup hbdd ⟨R, rfl⟩

private lemma continuous_rho0_of_sol {γ τ : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x) :
    Continuous ρ₀ := by
  have hcont : Continuous (fun x : ℝ ↦ ρ 0 x) :=
    hsol.rho_c1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨⟨le_rfl, hsol.pos_T⟩, trivial⟩
  rwa [show (fun x ↦ ρ 0 x) = ρ₀ from funext hinit] at hcont

private lemma mem_timeDom_of_le {T : WithTop ℝ} {t s : ℝ}
    (ht : t ∈ TauCeti.quasilinearTimeDom T) (hs : s ∈ Icc 0 t) :
    s ∈ TauCeti.quasilinearTimeDom T := by
  have ht' := TauCeti.mem_quasilinearTimeDom_iff.mp ht
  exact TauCeti.mem_quasilinearTimeDom_iff.mpr
    ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht'.2⟩

/-! ### Simultaneous continuity bootstrap and finite-time blow-up -/

/-- Single bootstrap improvement step: if both a-priori estimates hold on `[0, s]`, then both
hold strictly at `s`. -/
private lemma bootstrap_step {γ τ M σ_tilde c₁ c₂ c₃ : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM_pos : 0 < M) (hσt : 0 < σ_tilde)
    (hσt_ge : charSpeed γ τ 1 ≤ σ_tilde)
    (hsup_pos : 0 < sSup (Set.range ρ₀))
    (hσt_inv : (8 * sSup (Set.range ρ₀))⁻¹ ≤ σ_tilde ^ 2)
    (hc₂ : c₂ = σ_tilde / M)
    (hc₃ : c₃ = (2 * sSup (Set.range ρ₀) * M ^ 3)⁻¹)
    (hc₁ : c₁ = 2 * c₂ / c₃)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ S 0 x = S₀ x)
    (hsupp_M : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass0 : 0 ≤ totalExcessMass ρ 0)
    (hentropy : initialRelativeEntropy γ τ ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    (hF0_8c : 8 * c₂ / c₃ < weightedMomentum ρ u 0)
    {s : ℝ} (hs : s ∈ TauCeti.quasilinearTimeDom T)
    (hP : ∀ r ∈ Icc 0 s, c₁ ≤ weightedMomentum ρ u r ∧
      M * (1 + c₂ * r) ≤ c₃ / (2 * (1 + c₂ * r) ^ 3) * (weightedMomentum ρ u r) ^ 2) :
    c₁ < weightedMomentum ρ u s ∧
      M * (1 + c₂ * s) < c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2 := by
  have hc₂_pos : 0 < c₂ := by rw [hc₂]; exact div_pos hσt hM_pos
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; exact inv_pos.mpr (by positivity)
  have hc₁_pos : 0 < c₁ := by rw [hc₁]; exact div_pos (mul_pos two_pos hc₂_pos) hc₃_pos
  have hF0_pos : 0 < weightedMomentum ρ u 0 := (by positivity : 0 < 8 * c₂ / c₃).trans hF0_8c
  have hs_nn : 0 ≤ s := (TauCeti.mem_quasilinearTimeDom_iff.mp hs).1
  have hric := riccati_integrated_bound hγ hτ hM_pos hσt hσt_ge hsol hinit hsupp_M hmass0
    hc₂ hc₃ hc₁ hentropy hs (fun r hr ↦ (hP r hr).1) (fun r hr ↦ (hP r hr).2)
  have hinv0 : (weightedMomentum ρ u 0)⁻¹ < c₃ / (8 * c₂) := by
    rw [inv_lt_iff_one_lt_mul₀ hF0_pos]
    have heq : c₃ / (8 * c₂) * (8 * c₂ / c₃) = 1 := by field_simp [hc₂_pos.ne', hc₃_pos.ne']
    have hmul := mul_lt_mul_of_pos_left hF0_8c (by positivity : 0 < c₃ / (8 * c₂))
    rwa [heq] at hmul
  have h1cs : 1 ≤ 1 + c₂ * s := by nlinarith
  have h1cs_pos : 0 < 1 + c₂ * s := by linarith
  have hFs_pos : 0 < weightedMomentum ρ u s := hc₁_pos.trans_le (hP s ⟨hs_nn, le_rfl⟩).1
  have hinv_s : (weightedMomentum ρ u s)⁻¹ < c₃ / (4 * c₂ * (1 + c₂ * s) ^ 2) := by linarith
  have hFs_gt : 4 * c₂ * (1 + c₂ * s) ^ 2 / c₃ < weightedMomentum ρ u s := by
    have hpos_r : 0 < c₃ / (4 * c₂ * (1 + c₂ * s) ^ 2) := by positivity
    have hlt := (inv_lt_inv₀ hpos_r (inv_pos.mpr hFs_pos)).mpr hinv_s
    rwa [inv_inv, inv_div] at hlt
  refine ⟨?_, ?_⟩
  · have hge2 : 2 * c₁ ≤ 4 * c₂ * (1 + c₂ * s) ^ 2 / c₃ := by
      have hsq1 : 1 ≤ (1 + c₂ * s) ^ 2 := by nlinarith
      have heq2 : 2 * c₁ = 4 * c₂ / c₃ := by rw [hc₁]; ring
      rw [heq2, show 4 * c₂ * (1 + c₂ * s) ^ 2 / c₃ = (4 * c₂ / c₃) * (1 + c₂ * s) ^ 2 by ring]
      exact le_mul_of_one_le_right (by positivity) hsq1
    linarith
  · have hFs_sq : (4 * c₂ * (1 + c₂ * s) ^ 2 / c₃) ^ 2 < (weightedMomentum ρ u s) ^ 2 := by
      have hpos_l : 0 < 4 * c₂ * (1 + c₂ * s) ^ 2 / c₃ := by positivity
      nlinarith
    have hspeed : 1 ≤ 8 * sSup (Set.range ρ₀) * σ_tilde ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hσt_inv (by positivity : 0 ≤ 8 * sSup (Set.range ρ₀))
      rwa [mul_inv_cancel₀ (by positivity)] at hmul
    have hcoeff_ge : 4 * M / c₃ ≤ 16 * c₂ ^ 2 / c₃ ^ 2 := by
      have h1 : 4 * M / c₃ = 8 * sSup (Set.range ρ₀) * M ^ 4 := by
        rw [hc₃]; field_simp [hsup_pos.ne', hM_pos.ne']; ring
      have h2 : 16 * c₂ ^ 2 / c₃ ^ 2 =
          (8 * sSup (Set.range ρ₀) * σ_tilde ^ 2) * (8 * sSup (Set.range ρ₀) * M ^ 4) := by
        rw [hc₂, hc₃]; field_simp [hsup_pos.ne', hM_pos.ne']; ring
      rw [h1, h2]
      exact le_mul_of_one_le_left (by positivity) hspeed
    have h4M : 4 * M / c₃ * (1 + c₂ * s) ^ 4 < (weightedMomentum ρ u s) ^ 2 := by
      calc 4 * M / c₃ * (1 + c₂ * s) ^ 4
          ≤ 16 * c₂ ^ 2 / c₃ ^ 2 * (1 + c₂ * s) ^ 4 :=
            mul_le_mul_of_nonneg_right hcoeff_ge (by positivity)
        _ = (4 * c₂ * (1 + c₂ * s) ^ 2 / c₃) ^ 2 := by ring
        _ < (weightedMomentum ρ u s) ^ 2 := hFs_sq
    have hmul := mul_lt_mul_of_pos_left h4M
      (by positivity : 0 < c₃ / (2 * (1 + c₂ * s) ^ 3))
    have hsimp : c₃ / (2 * (1 + c₂ * s) ^ 3) * (4 * M / c₃ * (1 + c₂ * s) ^ 4) =
        2 * (M * (1 + c₂ * s)) := by
      field_simp [hc₃_pos.ne', h1cs_pos.ne']; ring
    rw [hsimp] at hmul
    have hM1cs : 0 < M * (1 + c₂ * s) := mul_pos hM_pos h1cs_pos
    linarith

/-- Under the hypotheses of Theorem 2.4, both a-priori estimates (`F(t) ≥ c₁` and
`M(1 + c₂ t) ≤ c₃ / (2(1 + c₂ t)³) F(t)²`) hold for every `t ∈ [0, T)`. -/
private lemma bootstrap_apriori_estimates {γ τ R σ_tilde L M c₁ c₂ c₃ : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hR : 0 < R) (hσt : 0 < σ_tilde) (hL : 0 < L)
    (hM_ge : max 4 R ≤ M)
    (hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x)
    (hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R)
    (hS₀_supp : tsupport S₀ ⊆ Ioo (-R) R)
    (hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1))
    (hσt_sq : σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹)
    (hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
      L / 2 * sInf (Set.range ρ₀))
    (hM_large : initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    (hc₂ : c₂ = σ_tilde / M)
    (hc₃ : c₃ = (2 * sSup (Set.range ρ₀) * M ^ 3)⁻¹)
    (hc₁ : c₁ = 2 * c₂ / c₃)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) :
    (∀ t ∈ TauCeti.quasilinearTimeDom T,
      c₁ ≤ weightedMomentum ρ u t ∧
      M * (1 + c₂ * t) ≤ c₃ / (2 * (1 + c₂ * t) ^ 3) * (weightedMomentum ρ u t) ^ 2) ∧
    8 * c₂ / c₃ < weightedMomentum ρ u 0 ∧
    max (16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
      (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) < weightedMomentum ρ u 0 := by
  have hM4 : 4 ≤ M := (le_max_left 4 R).trans hM_ge
  have hMR : R ≤ M := (le_max_right 4 R).trans hM_ge
  have hM_pos : 0 < M := by linarith
  have hM2 : 2 < M := by linarith
  have hρ₀_cont : Continuous ρ₀ := continuous_rho0_of_sol hsol fun x ↦ (hinit x).1
  have hsup_ge1 : 1 ≤ sSup (Set.range ρ₀) := one_le_sSup_range_of_support hR hρ₀_cont hρ₀_supp
  have hsup_pos : 0 < sSup (Set.range ρ₀) := by linarith
  have hσ_pos : 0 < charSpeed γ τ 1 := charSpeed_pos (zero_lt_one.trans hγ) hτ zero_lt_one
  have hσt_ge : charSpeed γ τ 1 ≤ σ_tilde := by
    have hsq : charSpeed γ τ 1 ^ 2 ≤ σ_tilde ^ 2 := by rw [hσt_sq]; exact le_max_left _ _
    nlinarith
  have hσt_inv : (8 * sSup (Set.range ρ₀))⁻¹ ≤ σ_tilde ^ 2 := by
    rw [hσt_sq]; exact le_max_right _ _
  have hc₂_pos : 0 < c₂ := by rw [hc₂]; exact div_pos hσt hM_pos
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; exact inv_pos.mpr (by positivity)
  have hc₁_pos : 0 < c₁ := by rw [hc₁]; exact div_pos (mul_pos two_pos hc₂_pos) hc₃_pos
  have hsupp_M : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0 := fun x hx ↦ by
    have hxR : R ≤ |x| := hMR.trans hx
    refine ⟨?_, ?_, ?_⟩
    · rw [(hinit x).1]
      exact sub_eq_zero.mp (eq_zero_of_tsupport_subset_Ioo hρ₀_supp hxR)
    · rw [(hinit x).2.1]
      exact blowUpVelocity_eq_zero_of_abs_ge hM2 hx
    · rw [(hinit x).2.2]
      exact eq_zero_of_tsupport_subset_Ioo hS₀_supp hxR
  have hmass0 : 0 ≤ totalExcessMass ρ 0 := by
    rw [totalExcessMass_apply]
    simpa only [show ∀ x, ρ 0 x - 1 = ρ₀ x - 1 from fun x ↦ by rw [(hinit x).1]] using hmass
  have hentropy : initialRelativeEntropy γ τ ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) := by
    have hu_sq : ∫ x : ℝ, u 0 x ^ 2 ≤ 2 * L ^ 2 * M := by
      have heq : (fun x ↦ u 0 x ^ 2) = fun x ↦ (blowUpVelocity L M x) ^ 2 :=
        funext fun x ↦ by rw [(hinit x).2.1]
      rw [heq]
      exact integral_blowUpVelocity_sq_le hL hM2
    have hmul : (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
        sSup (Set.range ρ₀) * L ^ 2 * M := by
      calc (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2)
          ≤ (sSup (Set.range ρ₀) / 2) * (2 * L ^ 2 * M) :=
            mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = sSup (Set.range ρ₀) * L ^ 2 * M := by ring
    linarith
  have hF0_gt : L / 2 * sInf (Set.range ρ₀) * M ^ 2 < weightedMomentum ρ u 0 := by
    rw [weightedMomentum_apply]
    have heq : (fun x ↦ x * ρ 0 x * u 0 x) = fun x ↦ x * ρ₀ x * blowUpVelocity L M x :=
      funext fun x ↦ by rw [(hinit x).1, (hinit x).2.1]
    rw [heq]
    exact integral_mul_rho0_blowUpVelocity_gt hL hM4 hρ₀_cont hρ₀_pos
      ⟨R, hR, fun x hx ↦ sub_eq_zero.mp (eq_zero_of_tsupport_subset_Ioo hρ₀_supp hx)⟩
  have hL1 : Real.sqrt (8 * sSup (Set.range ρ₀)) < L / 2 * sInf (Set.range ρ₀) :=
    lt_of_le_of_lt (le_max_left _ _) hL_large
  have hL2 : 16 * σ_tilde * sSup (Set.range ρ₀) < L / 2 * sInf (Set.range ρ₀) :=
    lt_of_le_of_lt (le_max_right _ _) hL_large
  have hF0_c : 16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) < weightedMomentum ρ u 0 := by
    have hmul : 16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) <
        L / 2 * sInf (Set.range ρ₀) * M ^ 2 := by
      have := mul_lt_mul_of_pos_right hL2 (sq_pos_of_pos hM_pos)
      linarith
    exact hmul.trans hF0_gt
  have hF0_sqrt : M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀)) < weightedMomentum ρ u 0 := by
    have hmul : M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀)) <
        L / 2 * sInf (Set.range ρ₀) * M ^ 2 := by
      have := mul_lt_mul_of_pos_right hL1 (sq_pos_of_pos hM_pos)
      linarith
    exact hmul.trans hF0_gt
  have h8c2c3 : 8 * c₂ / c₃ = 16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) := by
    rw [hc₂, hc₃]
    field_simp [hM_pos.ne', hsup_pos.ne']
    ring
  have hF0_8c : 8 * c₂ / c₃ < weightedMomentum ρ u 0 := h8c2c3.symm ▸ hF0_c
  have hF0_strict1 : c₁ < weightedMomentum ρ u 0 := by
    have h4 : 8 * c₂ / c₃ = 4 * c₁ := by rw [hc₁]; ring
    linarith
  have hF0_strict2 : M * (1 + c₂ * 0) <
      c₃ / (2 * (1 + c₂ * 0) ^ 3) * (weightedMomentum ρ u 0) ^ 2 := by
    have hsq : (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) ^ 2 <
        (weightedMomentum ρ u 0) ^ 2 := by
      have hpos_lhs : 0 ≤ M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀)) := by positivity
      nlinarith
    have hrw : (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) ^ 2 =
        8 * sSup (Set.range ρ₀) * M ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hrw] at hsq
    have hcalc : c₃ / 2 * (8 * sSup (Set.range ρ₀) * M ^ 4) = 2 * M := by
      rw [hc₃]
      field_simp [hsup_pos.ne', hM_pos.ne']
      ring
    have hlt : 2 * M < c₃ / 2 * (weightedMomentum ρ u 0) ^ 2 := by
      rw [← hcalc]
      exact mul_lt_mul_of_pos_left hsq (by positivity)
    simp only [mul_zero, add_zero, one_pow, mul_one]
    linarith
  -- Now prove both a-priori estimates on `[0, T)` by contradiction at the first exit time `s*`.
  refine ⟨fun t ht ↦ ?_, hF0_8c, max_lt hF0_c hF0_sqrt⟩
  by_contra hnot
  let g : ℝ → ℝ := fun s ↦ min (weightedMomentum ρ u s - c₁)
    (c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2 - M * (1 + c₂ * s))
  have ht_nn : 0 ≤ t := (TauCeti.mem_quasilinearTimeDom_iff.mp ht).1
  have hF_cont : ContinuousOn (weightedMomentum ρ u) (Icc 0 t) :=
    continuousOn_weightedMomentum hγ hτ hM_pos hsol hsupp_M ht
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ weightedMomentum ρ u s - c₁) (Icc 0 t) :=
      hF_cont.sub continuousOn_const
    have hrat : ContinuousOn (fun s ↦ c₃ / (2 * (1 + c₂ * s) ^ 3)) (Icc 0 t) :=
      continuousOn_const.div
        (continuousOn_const.mul
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 3))
        fun s hs ↦ by
          have hpos : 0 < 1 + c₂ * s := by nlinarith [hs.1]
          positivity
    have h2 : ContinuousOn
        (fun s ↦ c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2 -
          M * (1 + c₂ * s)) (Icc 0 t) :=
      (hrat.mul (hF_cont.pow 2)).sub
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
    exact fun s hs ↦ (h1 s hs).min (h2 s hs)
  let Sbad : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have ht_bad : t ∈ Sbad := by
    refine ⟨⟨ht_nn, le_rfl⟩, ?_⟩
    dsimp only [g]
    by_contra hgt
    push Not at hgt
    have h1 : 0 < weightedMomentum ρ u t - c₁ := (lt_min_iff.mp hgt).1
    have h2 : 0 < c₃ / (2 * (1 + c₂ * t) ^ 3) * (weightedMomentum ρ u t) ^ 2 -
        M * (1 + c₂ * t) := (lt_min_iff.mp hgt).2
    exact hnot ⟨by linarith, by linarith⟩
  have hSbad_ne : Sbad.Nonempty := ⟨t, ht_bad⟩
  have hSbad_bdd : BddBelow Sbad := ⟨0, fun s hs ↦ hs.1.1⟩
  have hSbad_closed : IsClosed Sbad := by
    have hpre : Sbad = Icc 0 t ∩ g ⁻¹' Iic 0 := by ext s; simp [Sbad]
    rw [hpre]
    exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set sstar : ℝ := sInf Sbad
  have hsstar_mem : sstar ∈ Sbad := hSbad_closed.csInf_mem hSbad_ne hSbad_bdd
  have hP_sstar : ∀ r ∈ Icc 0 sstar,
      c₁ ≤ weightedMomentum ρ u r ∧
        M * (1 + c₂ * r) ≤ c₃ / (2 * (1 + c₂ * r) ^ 3) * (weightedMomentum ρ u r) ^ 2 := by
    have hg_nonneg : ∀ r ∈ Icc 0 sstar, 0 ≤ g r := by
      intro r hr
      rcases hr.2.lt_or_eq with hlt | rfl
      · by_contra hneg
        push Not at hneg
        have hr_bad : r ∈ Sbad := ⟨⟨hr.1, hlt.le.trans hsstar_mem.1.2⟩, hneg.le⟩
        exact not_lt_of_ge (csInf_le hSbad_bdd hr_bad) hlt
      · rcases hsstar_mem.1.1.lt_or_eq with hs_pos | hs_zero
        · have hsub_ico : Ico 0 sstar ⊆ Icc 0 t := fun r hr ↦
            ⟨hr.1, hr.2.le.trans hsstar_mem.1.2⟩
          have hmem_cl : sstar ∈ closure (Ico 0 sstar) := by
            rw [closure_Ico hs_pos.ne]
            exact right_mem_Icc.mpr hs_pos.le
          have hcont_at : ContinuousWithinAt g (Ico 0 sstar) sstar :=
            (hg_cont sstar hsstar_mem.1).mono hsub_ico
          have hne_nhds : (𝓝[Ico 0 sstar] sstar).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
          have hev : ∀ᶠ r in 𝓝[Ico 0 sstar] sstar, 0 ≤ g r := by
            refine eventually_nhdsWithin_of_forall fun r hr ↦ ?_
            by_contra hneg
            push Not at hneg
            have hr_bad : r ∈ Sbad := ⟨hsub_ico hr, hneg.le⟩
            exact not_lt_of_ge (csInf_le hSbad_bdd hr_bad) hr.2
          exact ge_of_tendsto hcont_at hev
        · rw [← hs_zero]
          dsimp only [g]
          exact le_min (by linarith) (by linarith)
    intro r hr
    have hgr := hg_nonneg r hr
    exact ⟨by linarith [le_min_iff.mp hgr |>.1], by linarith [le_min_iff.mp hgr |>.2]⟩
  have hstrict := bootstrap_step hγ hτ hM_pos hσt hσt_ge hsup_pos hσt_inv hc₂ hc₃ hc₁ hsol
    (fun x ↦ ⟨(hinit x).1, (hinit x).2.2⟩) hsupp_M hmass0 hentropy hF0_8c
    (mem_timeDom_of_le ht hsstar_mem.1) hP_sstar
  have hg_pos : 0 < g sstar := lt_min (by linarith [hstrict.1]) (by linarith [hstrict.2])
  linarith [hsstar_mem.2]

/-- Finite-time blow-up for any `C¹_b` classical solution (`IsC1BoundedSolOn`) of the relaxed
compressible Navier–Stokes equations in divergence form with Theorem 2.4 initial data
`(ρ₀, blowUpVelocity L M, S₀)`. -/
theorem blowUp_of_isC1BoundedSolOn {γ τ R σ_tilde L M : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hR : 0 < R) (hσt : 0 < σ_tilde) (hL : 0 < L)
    (hM_ge : max 4 R ≤ M)
    (hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x)
    (hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R)
    (hS₀_supp : tsupport S₀ ⊆ Ioo (-R) R)
    (hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1))
    (hσt_sq : σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹)
    (hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
      L / 2 * sInf (Set.range ρ₀))
    (hM_large : initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) :
    T < ⊤ ∧
      max (16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
        (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) <
        ∫ x : ℝ, x * ρ₀ x * u 0 x := by
  set c₂ : ℝ := σ_tilde / M with hc₂
  set c₃ : ℝ := (2 * sSup (Set.range ρ₀) * M ^ 3)⁻¹ with hc₃
  set c₁ : ℝ := 2 * c₂ / c₃ with hc₁
  obtain ⟨hboot, hF0_8c, hF0_thresh⟩ := bootstrap_apriori_estimates hγ hτ hR hσt hL hM_ge
    hρ₀_pos hρ₀_supp hS₀_supp hmass hσt_sq hL_large hM_large hc₂ hc₃ hc₁ hsol hinit
  have hF0_eq : weightedMomentum ρ u 0 = ∫ x : ℝ, x * ρ₀ x * u 0 x := by
    rw [weightedMomentum_apply]
    congr 1; funext x; rw [(hinit x).1]
  refine ⟨?_, hF0_eq ▸ hF0_thresh⟩
  rw [lt_top_iff_ne_top]
  intro hT_top
  have hM4 : 4 ≤ M := (le_max_left 4 R).trans hM_ge
  have hMR : R ≤ M := (le_max_right 4 R).trans hM_ge
  have hM_pos : 0 < M := by linarith
  have hM2 : 2 < M := by linarith
  have hρ₀_cont : Continuous ρ₀ := continuous_rho0_of_sol hsol fun x ↦ (hinit x).1
  have hsup_ge1 : 1 ≤ sSup (Set.range ρ₀) := one_le_sSup_range_of_support hR hρ₀_cont hρ₀_supp
  have hsup_pos : 0 < sSup (Set.range ρ₀) := by linarith
  have hσ_pos : 0 < charSpeed γ τ 1 := charSpeed_pos (zero_lt_one.trans hγ) hτ zero_lt_one
  have hσt_ge : charSpeed γ τ 1 ≤ σ_tilde := by
    have hsq : charSpeed γ τ 1 ^ 2 ≤ σ_tilde ^ 2 := by rw [hσt_sq]; exact le_max_left _ _
    nlinarith
  have hc₂_pos : 0 < c₂ := by rw [hc₂]; exact div_pos hσt hM_pos
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; exact inv_pos.mpr (by positivity)
  have hc₁_pos : 0 < c₁ := by rw [hc₁]; exact div_pos (mul_pos two_pos hc₂_pos) hc₃_pos
  have hF0_pos : 0 < weightedMomentum ρ u 0 := (by positivity : 0 < 8 * c₂ / c₃).trans hF0_8c
  have hinv0 : (weightedMomentum ρ u 0)⁻¹ < c₃ / (8 * c₂) := by
    rw [inv_lt_iff_one_lt_mul₀ hF0_pos]
    have heq : c₃ / (8 * c₂) * (8 * c₂ / c₃) = 1 := by field_simp [hc₂_pos.ne', hc₃_pos.ne']
    have hmul := mul_lt_mul_of_pos_left hF0_8c (by positivity : 0 < c₃ / (8 * c₂))
    rwa [heq] at hmul
  set δ : ℝ := c₃ / (8 * c₂) - (weightedMomentum ρ u 0)⁻¹
  have hδ_pos : 0 < δ := sub_pos.mpr hinv0
  set t₀ : ℝ := (Real.sqrt (c₃ / (4 * c₂ * δ)) + 1) / c₂
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have ht₀_dom : t₀ ∈ TauCeti.quasilinearTimeDom T := by
    rw [hT_top, TauCeti.mem_quasilinearTimeDom_iff]
    exact ⟨ht₀_nn, WithTop.coe_lt_top t₀⟩
  have hsupp_M : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0 := fun x hx ↦ by
    have hxR : R ≤ |x| := hMR.trans hx
    refine ⟨?_, ?_, ?_⟩
    · rw [(hinit x).1]
      exact sub_eq_zero.mp (eq_zero_of_tsupport_subset_Ioo hρ₀_supp hxR)
    · rw [(hinit x).2.1]
      exact blowUpVelocity_eq_zero_of_abs_ge hM2 hx
    · rw [(hinit x).2.2]
      exact eq_zero_of_tsupport_subset_Ioo hS₀_supp hxR
  have hmass0 : 0 ≤ totalExcessMass ρ 0 := by
    rw [totalExcessMass_apply]
    simpa only [show ∀ x, ρ 0 x - 1 = ρ₀ x - 1 from fun x ↦ by rw [(hinit x).1]] using hmass
  have hentropy : initialRelativeEntropy γ τ ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) := by
    have hu_sq : ∫ x : ℝ, u 0 x ^ 2 ≤ 2 * L ^ 2 * M := by
      have heq : (fun x ↦ u 0 x ^ 2) = fun x ↦ (blowUpVelocity L M x) ^ 2 :=
        funext fun x ↦ by rw [(hinit x).2.1]
      rw [heq]
      exact integral_blowUpVelocity_sq_le hL hM2
    have hmul : (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
        sSup (Set.range ρ₀) * L ^ 2 * M := by
      calc (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2)
          ≤ (sSup (Set.range ρ₀) / 2) * (2 * L ^ 2 * M) :=
            mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = sSup (Set.range ρ₀) * L ^ 2 * M := by ring
    linarith
  have hric := riccati_integrated_bound hγ hτ hM_pos hσt hσt_ge hsol
    (fun x ↦ ⟨(hinit x).1, (hinit x).2.2⟩) hsupp_M hmass0 hc₂ hc₃ hc₁ hentropy ht₀_dom
    (fun s hs ↦ (hboot s (mem_timeDom_of_le ht₀_dom hs)).1)
    (fun s hs ↦ (hboot s (mem_timeDom_of_le ht₀_dom hs)).2)
  have hFt₀_pos : 0 < weightedMomentum ρ u t₀ := hc₁_pos.trans_le (hboot t₀ ht₀_dom).1
  have hinv_t₀_pos : 0 < (weightedMomentum ρ u t₀)⁻¹ := inv_pos.mpr hFt₀_pos
  have h1ct : 1 + c₂ * t₀ = Real.sqrt (c₃ / (4 * c₂ * δ)) + 2 := by
    dsimp only [t₀]
    field_simp [hc₂_pos.ne']
    ring
  have hsq_gt : c₃ / (4 * c₂ * δ) < (1 + c₂ * t₀) ^ 2 := by
    rw [h1ct]
    have hsqrt_nn : 0 ≤ Real.sqrt (c₃ / (4 * c₂ * δ)) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (c₃ / (4 * c₂ * δ)) ^ 2 = c₃ / (4 * c₂ * δ) :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hsmall : c₃ / (4 * c₂ * (1 + c₂ * t₀) ^ 2) < δ := by
    have hpos_den : 0 < 4 * c₂ * (1 + c₂ * t₀) ^ 2 := by
      have : 0 < 1 + c₂ * t₀ := by rw [h1ct]; positivity
      positivity
    rw [div_lt_iff₀ hpos_den]
    have hmul := mul_lt_mul_of_pos_left hsq_gt (by positivity : 0 < 4 * c₂ * δ)
    have hcancel : 4 * c₂ * δ * (c₃ / (4 * c₂ * δ)) = c₃ := by
      field_simp [hc₂_pos.ne', hδ_pos.ne']
    rw [hcancel] at hmul
    linarith
  linarith

/-- Finite-time blow-up for any `H²(ℝ)` solution (`IsH2SolOn`) with Theorem 2.4 initial data. -/
theorem blowUp_of_isH2SolOn {γ τ R σ_tilde L M : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hR : 0 < R) (hσt : 0 < σ_tilde) (hL : 0 < L)
    (hM_ge : max 4 R ≤ M)
    (hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x)
    (hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R)
    (hS₀_supp : tsupport S₀ ⊆ Ioo (-R) R)
    (hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1))
    (hσt_sq : σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹)
    (hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
      L / 2 * sInf (Set.range ρ₀))
    (hM_large : initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    (hsol : IsH2SolOn γ τ 1 T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) :
    T < ⊤ ∧
      max (16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
        (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) <
        ∫ x : ℝ, x * ρ₀ x * u 0 x :=
  blowUp_of_isC1BoundedSolOn hγ hτ hR hσt hL hM_ge hρ₀_pos hρ₀_supp hS₀_supp hmass hσt_sq
    hL_large hM_large hsol.isC1BoundedSolOn hinit

/-- **Theorem 2.4 (`arXiv:2202.05634v1`)**: Given `γ > 1`, `τ > 0`, `R > 0`, `ρ_bar = 1`,
initial data `(ρ₀ - 1, S₀) ∈ H²(ℝ)` with `ρ₀ > 0`, `supp (ρ₀ - 1, S₀) ⊂ (-R, R)`, nonnegative
total excess mass, and parameters `(σ_tilde, L, M)` satisfying `(2.5)`, `(2.6)`, and `(2.8)`,
the unique maximal `H²(ℝ)` solution `(ρ, u, S)` with initial data `(ρ₀, blowUpVelocity L M, S₀)`
given by Lemma 2.1 (`cauchy_maximal_h2_solution`) has finite maximal existence time `T < ⊤`, and
its initial weighted momentum strictly exceeds the critical threshold `(2.9)`. -/
theorem blowUp_maximal_h2_solution {γ τ R σ_tilde L M : ℝ} {ρ₀ S₀ : ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hR : 0 < R) (hσt : 0 < σ_tilde) (hL : 0 < L)
    (hM_ge : max 4 R ≤ M)
    (hρ₀_h2 : MemH2 (fun x ↦ ρ₀ x - 1)) (hS₀_h2 : MemH2 S₀)
    (hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x)
    (hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R)
    (hS₀_supp : tsupport S₀ ⊆ Ioo (-R) R)
    (hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1))
    (hσt_sq : σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹)
    (hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
      L / 2 * sInf (Set.range ρ₀))
    (hM_large : initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀)) :
    ∃ (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ),
      IsH2SolOn γ τ 1 T ρ u S ∧
      (∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) ∧
      (∀ (T' : WithTop ℝ) (ρ' u' S' : ℝ → ℝ → ℝ),
        IsH2SolOn γ τ 1 T' ρ' u' S' →
        (∀ x : ℝ, ρ' 0 x = ρ₀ x ∧ u' 0 x = blowUpVelocity L M x ∧ S' 0 x = S₀ x) →
        T' ≤ T ∧
          ∀ t ∈ TauCeti.quasilinearTimeDom T', ∀ x : ℝ,
            ρ' t x = ρ t x ∧ u' t x = u t x ∧ S' t x = S t x) ∧
      T < ⊤ ∧
      max (16 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
        (M ^ 2 * Real.sqrt (8 * sSup (Set.range ρ₀))) <
        ∫ x : ℝ, x * ρ₀ x * u 0 x := by
  have hM2 : 2 < M := by linarith [le_max_left 4 R]
  have hu₀_h2 : MemH2 (blowUpVelocity L M) := blowUpVelocity_mem_h2 hL hM2
  obtain ⟨T, ρ, u, S, hsol, hinit, hmax⟩ :=
    cauchy_maximal_h2_solution hγ hτ zero_lt_one hρ₀_h2 hu₀_h2 hS₀_h2 hρ₀_pos
  obtain ⟨hfin, hthresh⟩ := blowUp_of_isH2SolOn hγ hτ hR hσt hL hM_ge hρ₀_pos hρ₀_supp hS₀_supp
    hmass hσt_sq hL_large hM_large hsol hinit
  exact ⟨T, ρ, u, S, hsol, hinit, hmax, hfin, hthresh⟩

/-! ### Non-degenerate intended-domain witness of Theorem 2.4 -/

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma unitBump_tsupport_subset : tsupport (unitBump : ℝ → ℝ) ⊆ Ioo (-3) 3 := by
  rw [unitBump.tsupport_eq]
  intro x hx
  have habs : |x| ≤ 2 := by simpa [unitBump, Real.dist_eq] using mem_closedBall.mp hx
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

private lemma unitBump_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) :
    unitBump x = 0 := by
  apply unitBump.zero_of_le_dist
  simp only [unitBump, Real.dist_eq, sub_zero]
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma unitBump_one_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    unitBump x = 1 := by
  apply unitBump.one_of_mem_closedBall
  simp only [mem_closedBall, unitBump, Real.dist_eq, sub_zero, abs_le]
  exact hx

private lemma unitBump_sq_integral_bounds :
    (2 : ℝ) ≤ ∫ x : ℝ, (unitBump x) ^ 2 ∧ ∫ x : ℝ, (unitBump x) ^ 2 ≤ 4 := by
  have hint : Integrable (fun x : ℝ ↦ (unitBump x) ^ 2) :=
    (unitBump.continuous.pow 2).integrable_of_hasCompactSupport
      (unitBump.hasCompactSupport.comp_left (sq_eq_zero_iff.mpr rfl))
  have hlow : (2 : ℝ) ≤ ∫ x : ℝ, (unitBump x) ^ 2 := by
    calc (2 : ℝ) = ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
      _ ≤ ∫ x in Icc (-1 : ℝ) 1, (unitBump x) ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hint.integrableOn measurableSet_Icc fun x hx ↦ ?_
          rw [unitBump_one_of_mem_Icc hx]; norm_num
      _ ≤ ∫ x : ℝ, (unitBump x) ^ 2 :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hup : ∫ x : ℝ, (unitBump x) ^ 2 ≤ 4 := by
    have hcompl : ∀ x ∉ Icc (-2 : ℝ) 2, (unitBump x) ^ 2 = 0 := fun x hx ↦ by
      rw [unitBump_zero_of_notMem_Icc hx]; ring
    rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm]
    calc ∫ x in Icc (-2 : ℝ) 2, (unitBump x) ^ 2
        ≤ ∫ _ in Icc (-2 : ℝ) 2, (1 : ℝ) := by
          refine setIntegral_mono_on hint.integrableOn
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ ?_
          have h0 := unitBump.nonneg (x := x)
          have h1 := unitBump.le_one (x := x)
          nlinarith
      _ = 4 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
  exact ⟨hlow, hup⟩

/-- Concrete non-degenerate intended-domain witness establishing joint consistency of all
hypotheses of Theorem 2.4 (`blowUp_maximal_h2_solution`) with nonconstant smooth compactly
supported initial density `ρ₀ = 1 + b` and stress `S₀ = b`, yielding a genuine maximal `H²(ℝ)`
solution that blows up in finite time `0 < T < ⊤`. -/
theorem exists_blowUp_initialData_witness :
    ∃ (γ τ R σ_tilde L M : ℝ) (ρ₀ S₀ : ℝ → ℝ) (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ),
      1 < γ ∧ 0 < τ ∧ 0 < R ∧ 0 < σ_tilde ∧ 0 < L ∧ max 4 R ≤ M ∧
      MemH2 (fun x ↦ ρ₀ x - 1) ∧ MemH2 S₀ ∧
      (∀ x : ℝ, 0 < ρ₀ x) ∧
      ρ₀ 0 ≠ ρ₀ 3 ∧ S₀ 0 ≠ S₀ 3 ∧
      tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R ∧
      tsupport S₀ ⊆ Ioo (-R) R ∧
      0 ≤ ∫ x : ℝ, (ρ₀ x - 1) ∧
      σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹ ∧
      max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
        L / 2 * sInf (Set.range ρ₀) ∧
      initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
        2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) ∧
      IsH2SolOn γ τ 1 T ρ u S ∧
      (∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) ∧
      0 < T ∧ T < ⊤ := by
  let ρ₀ : ℝ → ℝ := fun x ↦ 1 + unitBump x
  let S₀ : ℝ → ℝ := fun x ↦ unitBump x
  have hsub : (fun x ↦ ρ₀ x - 1) = unitBump := funext fun x ↦ by dsimp only [ρ₀]; ring
  have hb_h2 : MemH2 (unitBump : ℝ → ℝ) :=
    memH2_of_contDiff_two_hasCompactSupport unitBump.contDiff unitBump.hasCompactSupport
  have hρ₀_h2 : MemH2 (fun x ↦ ρ₀ x - 1) := hsub.symm ▸ hb_h2
  have hS₀_h2 : MemH2 S₀ := hb_h2
  have hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x := fun x ↦ by
    dsimp only [ρ₀]; linarith [unitBump.nonneg (x := x)]
  have hb0 : unitBump 0 = 1 := unitBump_one_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hb3 : unitBump 3 = 0 := unitBump_zero_of_notMem_Icc (by simp; norm_num)
  have hρ₀_nc : ρ₀ 0 ≠ ρ₀ 3 := by simp [ρ₀, hb0, hb3]
  have hS₀_nc : S₀ 0 ≠ S₀ 3 := by simp [S₀, hb0, hb3]
  have hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-3 : ℝ) 3 :=
    hsub.symm ▸ unitBump_tsupport_subset
  have hS₀_supp : tsupport S₀ ⊆ Ioo (-3 : ℝ) 3 := unitBump_tsupport_subset
  have hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1) := by
    rw [hsub]; exact integral_nonneg fun x ↦ unitBump.nonneg
  have hsup : sSup (Set.range ρ₀) = 2 := by
    apply le_antisymm
    · refine csSup_le ⟨ρ₀ 0, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      dsimp only [ρ₀]; linarith [unitBump.le_one (x := x)]
    · refine le_csSup ⟨2, ?_⟩ ⟨0, by simp [ρ₀, hb0]; norm_num⟩
      rintro _ ⟨x, rfl⟩
      dsimp only [ρ₀]; linarith [unitBump.le_one (x := x)]
  have hinf : sInf (Set.range ρ₀) = 1 := by
    apply le_antisymm
    · refine csInf_le ⟨1, ?_⟩ ⟨3, by simp [ρ₀, hb3]⟩
      rintro _ ⟨x, rfl⟩
      dsimp only [ρ₀]; linarith [unitBump.nonneg (x := x)]
    · refine le_csInf ⟨ρ₀ 0, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      dsimp only [ρ₀]; linarith [unitBump.nonneg (x := x)]
  have hchar : charSpeed 2 1 1 ^ 2 = 3 := by
    rw [charSpeed_sq (by norm_num) one_pos zero_lt_one]
    norm_num
  have hσt_sq : (Real.sqrt 3) ^ 2 = max (charSpeed 2 1 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹ := by
    rw [Real.sq_sqrt (by norm_num), hchar, hsup]
    norm_num
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀)))
      (16 * Real.sqrt 3 * sSup (Set.range ρ₀)) < (130 : ℝ) / 2 * sInf (Set.range ρ₀) := by
    rw [hsup, hinf]
    refine max_lt ?_ ?_
    · rw [show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · linarith
  have hH0_le : initialRelativeEntropy 2 1 ρ₀ S₀ ≤ 8 := by
    rw [initialRelativeEntropy_apply]
    have hfun : (fun x ↦ (pressure 2 (ρ₀ x) - 1 - 2 * (ρ₀ x - 1)) / (2 - 1) +
        1 * ρ₀ x * S₀ x ^ 2 / 2) =
        fun x ↦ (unitBump x) ^ 2 + (1 + unitBump x) * (unitBump x) ^ 2 / 2 := by
      funext x
      have hpos : 0 < ρ₀ x := hρ₀_pos x
      rw [pressure_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [ρ₀, S₀]
      ring
    rw [hfun]
    have hcompl : ∀ x ∉ Icc (-2 : ℝ) 2,
        (unitBump x) ^ 2 + (1 + unitBump x) * (unitBump x) ^ 2 / 2 = 0 := fun x hx ↦ by
      rw [unitBump_zero_of_notMem_Icc hx]; ring
    rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm]
    have hint : IntegrableOn
        (fun x ↦ (unitBump x) ^ 2 + (1 + unitBump x) * (unitBump x) ^ 2 / 2) (Icc (-2) 2) :=
      ((unitBump.continuous.pow 2).add
        (((continuous_const.add unitBump.continuous).mul (unitBump.continuous.pow 2)).div_const
          2)).continuousOn.integrableOn_Icc
    calc ∫ x in Icc (-2 : ℝ) 2, ((unitBump x) ^ 2 + (1 + unitBump x) * (unitBump x) ^ 2 / 2)
        ≤ ∫ _ in Icc (-2 : ℝ) 2, (2 : ℝ) := by
          refine setIntegral_mono_on hint
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ ?_
          have h0 := unitBump.nonneg (x := x)
          have h1 := unitBump.le_one (x := x)
          nlinarith [sq_nonneg (unitBump x)]
      _ = 8 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
  have hM_large : initialRelativeEntropy 2 1 ρ₀ S₀ + sSup (Set.range ρ₀) * (130 : ℝ) ^ 2 * 10000 ≤
      2 * Real.sqrt 3 * (10000 : ℝ) ^ 2 * sSup (Set.range ρ₀) := by
    rw [hsup]; nlinarith
  obtain ⟨T, ρ, u, S, hsol, hinit, _, hfin, _⟩ := blowUp_maximal_h2_solution
    (by norm_num : (1 : ℝ) < 2) one_pos (by norm_num : (0 : ℝ) < 3)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 130)
    (by norm_num : max (4 : ℝ) 3 ≤ 10000) hρ₀_h2 hS₀_h2 hρ₀_pos hρ₀_supp hS₀_supp hmass
    hσt_sq hL_large hM_large
  exact ⟨2, 1, 3, Real.sqrt 3, 130, 10000, ρ₀, S₀, T, ρ, u, S,
    by norm_num, one_pos, by norm_num, Real.sqrt_pos.mpr (by norm_num), by norm_num, by norm_num,
    hρ₀_h2, hS₀_h2, hρ₀_pos, hρ₀_nc, hS₀_nc, hρ₀_supp, hS₀_supp, hmass, hσt_sq, hL_large,
    hM_large, hsol, hinit, hsol.pos_T, hfin⟩

/-! ### Source discrepancy counterexamples -/

private def absPow54 (x : ℝ) : ℝ := |x| ^ (5 / 4 : ℝ)

private def absPow54Deriv (x : ℝ) : ℝ :=
  (5 / 4 : ℝ) * (max x 0) ^ (1 / 4 : ℝ) - (5 / 4 : ℝ) * (max (-x) 0) ^ (1 / 4 : ℝ)

private lemma hasDerivAt_absPow54 (x : ℝ) :
    HasDerivAt absPow54 (absPow54Deriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : absPow54 =ᶠ[𝓝 x] fun y ↦ (-y) ^ (5 / 4 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        simp [absPow54, abs_of_neg hy]
    have hd0 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
    have hd := hd0.rpow_const (p := (5 / 4 : ℝ)) (Or.inl (by linarith))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [absPow54Deriv, max_eq_right hx.le, max_eq_left (by linarith : (0 : ℝ) ≤ -x),
      Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    norm_num
  · have hval : absPow54Deriv 0 = 0 := by simp [absPow54Deriv]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hcongr : (fun t : ℝ ↦ t⁻¹ • (absPow54 (0 + t) - absPow54 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ (t / |t|) * |t| ^ (1 / 4 : ℝ) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have hne : t ≠ 0 := ht
      have habs_pos : 0 < |t| := abs_pos.mpr hne
      simp only [zero_add, absPow54, abs_zero, Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0),
        sub_zero, smul_eq_mul]
      have hpow : |t| ^ (5 / 4 : ℝ) = |t| * |t| ^ (1 / 4 : ℝ) := by
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add habs_pos, Real.rpow_one]
      rw [hpow]
      have hsign : t⁻¹ * |t| = t / |t| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; field_simp [h.ne]
        · rw [abs_of_pos h]; field_simp [h.ne']
      calc t⁻¹ * (|t| * |t| ^ (1 / 4 : ℝ)) = (t⁻¹ * |t|) * |t| ^ (1 / 4 : ℝ) := by ring
        _ = (t / |t|) * |t| ^ (1 / 4 : ℝ) := by rw [hsign]
    rw [tendsto_congr' hcongr]
    have hpow_lim : Tendsto (fun t : ℝ ↦ |t| ^ (1 / 4 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (1 / 4 : ℝ)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) hpow_lim
    have hne : t ≠ 0 := ht
    have hdiv : abs (t / |t|) = 1 := by
      rw [abs_div, abs_abs, div_self (abs_pos.mpr hne).ne']
    rw [Real.norm_eq_abs, abs_mul, hdiv, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  · have hev : absPow54 =ᶠ[𝓝 x] fun y ↦ y ^ (5 / 4 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        simp [absPow54, abs_of_pos hy]
    have hd := (hasDerivAt_id' x).rpow_const (p := (5 / 4 : ℝ)) (Or.inl hx.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [absPow54Deriv, max_eq_left hx.le, max_eq_right (by linarith : -x ≤ 0),
      Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    norm_num

private lemma contDiff_one_absPow54 : ContDiff ℝ 1 absPow54 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_absPow54 x).differentiableAt, ?_⟩
  rw [show deriv absPow54 = absPow54Deriv from funext fun x ↦ (hasDerivAt_absPow54 x).deriv]
  have h1 : Continuous (fun x : ℝ ↦ (max x 0) ^ (1 / 4 : ℝ)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  have h2 : Continuous (fun x : ℝ ↦ (max (-x) 0) ^ (1 / 4 : ℝ)) :=
    (continuous_neg.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  exact (continuous_const.mul h1).sub (continuous_const.mul h2)

/-- Disproof of the `C¹(ℝ)` regularity hypothesis in Theorem 2.4 (`arXiv:2202.05634v1`, line 251)
versus Lemma 2.1 (line 159): there exists a strictly positive `C¹(ℝ)` density `ρ₀` with
`supp (ρ₀ - 1) ⊂ (-3, 3)` and nonnegative excess mass such that `ρ₀ - 1 ∉ H²(ℝ)`. -/
theorem exists_contDiff_one_not_memH2 :
    ∃ ρ₀ : ℝ → ℝ,
      ContDiff ℝ 1 ρ₀ ∧
      (∀ x : ℝ, 0 < ρ₀ x) ∧
      tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-3) 3 ∧
      0 ≤ ∫ x : ℝ, (ρ₀ x - 1) ∧
      ¬ MemH2 (fun x ↦ ρ₀ x - 1) := by
  let f : ℝ → ℝ := fun x ↦ unitBump x * absPow54 x
  let ρ₀ : ℝ → ℝ := fun x ↦ 1 + f x
  have hsub : (fun x ↦ ρ₀ x - 1) = f := funext fun x ↦ by dsimp only [ρ₀]; ring
  refine ⟨ρ₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add ((unitBump.contDiff (n := (1 : ℕ∞))).mul contDiff_one_absPow54)
  · intro x
    have hf_nn : 0 ≤ f x := mul_nonneg unitBump.nonneg (Real.rpow_nonneg (abs_nonneg x) _)
    dsimp only [ρ₀]; linarith
  · rw [hsub]
    refine (tsupport_mul_subset_left (f := (unitBump : ℝ → ℝ)) (g := absPow54)).trans
      unitBump_tsupport_subset
  · rw [hsub]
    exact integral_nonneg fun x ↦ mul_nonneg unitBump.nonneg (Real.rpow_nonneg (abs_nonneg x) _)
  · rw [hsub]
    intro ⟨w, hw⟩
    let v : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := TauCeti.h2DerivToH1L w
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    have hp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp
    obtain ⟨C, hmor_holder⟩ : ∃ C : ℝ≥0,
        HolderWith C (1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0))
          (TauCeti.W1p.morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v hp) :=
      ⟨_, TauCeti.W1p.holderWith_morreyRepresentative
        (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v hp⟩
    have hderiv_eq_toZ : deriv f =
        TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1)
          (v : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1) := by
      funext x
      rw [show f = TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) w from
        funext fun y ↦ (hw y).symm]
      exact deriv_toZeroAtInfty_h2 w x
    have hderiv_eq_mor : deriv f = TauCeti.W1p.morreyRepresentative
        (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v hp := by
      rw [hderiv_eq_toZ]
      refine (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
        (TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1)
          (v : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)).continuous
        (TauCeti.W1p.continuous_morreyRepresentative v hp)).mp ?_
      have h1 := TauCeti.Wkp.value_ae_eq_toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1)
        (v : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)
      rw [TauCeti.Wkp.value_one (v : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)] at h1
      exact h1.symm.trans (TauCeti.W1p.value_ae_eq_morreyRepresentative
        (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v hp)
    have hholder : HolderWith C (1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0)) (deriv f) := by
      rw [hderiv_eq_mor]; exact hmor_holder
    have hexp : ((1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 2 := by
      simp only [Module.finrank_self, Nat.cast_one,
        NNReal.coe_sub (by norm_num : (1 : ℝ≥0) / 2 ≤ 1),
        NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
      norm_num
    set a : ℝ := (1 : ℝ) / ((C : ℝ) + 2)
    have ha_pos : 0 < a := by positivity
    have ha_le : a ≤ 1 / 2 := by
      dsimp only [a]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith [C.coe_nonneg]
    set x₀ : ℝ := a ^ 4
    have hx₀_pos : 0 < x₀ := pow_pos ha_pos 4
    have hx₀_lt1 : x₀ < 1 := by
      have : a < 1 := by linarith
      exact pow_lt_one₀ ha_pos.le this (by norm_num)
    have hf_ev : ∀ y ∈ Ioo (-1 : ℝ) 1, f =ᶠ[𝓝 y] absPow54 := fun y hy ↦ by
      have hball : y ∈ ball (0 : ℝ) unitBump.rIn := by
        simpa [unitBump, Real.dist_eq, abs_lt] using hy
      filter_upwards [unitBump.eventuallyEq_one_of_mem_ball hball] with z hz
      simp only [f, hz, Pi.one_apply, one_mul]
    have hd0 : deriv f 0 = 0 := by
      rw [(hf_ev 0 ⟨by norm_num, by norm_num⟩).deriv_eq, (hasDerivAt_absPow54 0).deriv]
      simp [absPow54Deriv]
    have hdx₀ : deriv f x₀ = (5 / 4 : ℝ) * a := by
      rw [(hf_ev x₀ ⟨by linarith, hx₀_lt1⟩).deriv_eq, (hasDerivAt_absPow54 x₀).deriv]
      simp only [absPow54Deriv, max_eq_left hx₀_pos.le,
        max_eq_right (by linarith : -x₀ ≤ 0),
        Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, sub_zero]
      have hpow : x₀ ^ (1 / 4 : ℝ) = a := by
        dsimp only [x₀]
        rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha_pos.le]
        norm_num
      rw [hpow]
    have hdist := hholder.dist_le x₀ 0
    rw [hexp, Real.dist_eq, Real.dist_eq, hd0, hdx₀, sub_zero, sub_zero,
      abs_of_pos (by positivity : 0 < (5 / 4 : ℝ) * a), abs_of_pos hx₀_pos] at hdist
    have hsqrt_x₀ : x₀ ^ (1 / 2 : ℝ) = a ^ 2 := by
      dsimp only [x₀]
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha_pos.le]
      norm_num
    rw [hsqrt_x₀] at hdist
    have hCa : (C : ℝ) * a < 1 := by
      dsimp only [a]
      rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
      linarith
    have hlt : (C : ℝ) * a ^ 2 < (5 / 4 : ℝ) * a := by
      calc (C : ℝ) * a ^ 2 = ((C : ℝ) * a) * a := by ring
        _ < 1 * a := mul_lt_mul_of_pos_right hCa ha_pos
        _ < (5 / 4 : ℝ) * a := by linarith
    linarith

/-- Disproof of the pointwise-in-time `L²` stress bound printed in Eq. `(2.19)` (`main.tex`,
`arXiv:2202.05634v1`, lines 348–352): there exist genuine Theorem 2.4 initial data and a maximal
`H²(ℝ)` solution `(T, ρ, u, S)` with `T < ⊤` satisfying every hypothesis of Theorem 2.4 for which
`\int S^2(t,x)\,dx > H_0 + \frac{\max \rho_0}{2} \|u_{L,M}\|_{L^2}^2` already at `t = 0`. -/
theorem exists_printed_S2_bound_failure :
    ∃ (γ τ R σ_tilde L M : ℝ) (ρ₀ S₀ : ℝ → ℝ) (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ),
      1 < γ ∧ 0 < τ ∧ 0 < R ∧ 0 < σ_tilde ∧ 0 < L ∧ max 4 R ≤ M ∧
      MemH2 (fun x ↦ ρ₀ x - 1) ∧ MemH2 S₀ ∧
      (∀ x : ℝ, 0 < ρ₀ x) ∧
      tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-R) R ∧
      tsupport S₀ ⊆ Ioo (-R) R ∧
      0 ≤ ∫ x : ℝ, (ρ₀ x - 1) ∧
      σ_tilde ^ 2 = max (charSpeed γ τ 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹ ∧
      max (Real.sqrt (8 * sSup (Set.range ρ₀))) (16 * σ_tilde * sSup (Set.range ρ₀)) <
        L / 2 * sInf (Set.range ρ₀) ∧
      initialRelativeEntropy γ τ ρ₀ S₀ + sSup (Set.range ρ₀) * L ^ 2 * M ≤
        2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀) ∧
      IsH2SolOn γ τ 1 T ρ u S ∧
      (∀ x : ℝ, ρ 0 x = ρ₀ x ∧ u 0 x = blowUpVelocity L M x ∧ S 0 x = S₀ x) ∧
      T < ⊤ ∧
      ∃ t ∈ TauCeti.quasilinearTimeDom T,
        initialRelativeEntropy γ τ ρ₀ S₀ +
          (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) <
          ∫ x : ℝ, S t x ^ 2 := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let S₀ : ℝ → ℝ := fun x ↦ 4000 * unitBump x
  have hρ₀_sub : (fun x ↦ ρ₀ x - 1) = (0 : ℝ → ℝ) := funext fun _ ↦ by simp [ρ₀]
  have hρ₀_h2 : MemH2 (fun x ↦ ρ₀ x - 1) := by
    rw [hρ₀_sub]
    exact memH2_of_contDiff_two_hasCompactSupport contDiff_const (HasCompactSupport.zero)
  have hS₀_h2 : MemH2 S₀ :=
    memH2_of_contDiff_two_hasCompactSupport
      (contDiff_const.mul unitBump.contDiff) (unitBump.hasCompactSupport.mul_left)
  have hρ₀_pos : ∀ x : ℝ, 0 < ρ₀ x := fun _ ↦ one_pos
  have hρ₀_supp : tsupport (fun x ↦ ρ₀ x - 1) ⊆ Ioo (-3 : ℝ) 3 := by
    rw [hρ₀_sub, tsupport_zero]; exact empty_subset _
  have hS₀_supp : tsupport S₀ ⊆ Ioo (-3 : ℝ) 3 :=
    (tsupport_mul_subset_right (f := fun _ : ℝ ↦ (4000 : ℝ)) (g := unitBump)).trans
      unitBump_tsupport_subset
  have hmass : 0 ≤ ∫ x : ℝ, (ρ₀ x - 1) := by simp [ρ₀]
  have hrange : Set.range ρ₀ = {(1 : ℝ)} := Set.range_const
  have hsup : sSup (Set.range ρ₀) = 1 := by rw [hrange, csSup_singleton]
  have hinf : sInf (Set.range ρ₀) = 1 := by rw [hrange, csInf_singleton]
  have hchar : charSpeed 2 1 1 ^ 2 = 3 := by
    rw [charSpeed_sq (by norm_num) one_pos zero_lt_one]; norm_num
  have hσt_sq : (Real.sqrt 3) ^ 2 = max (charSpeed 2 1 1 ^ 2) (8 * sSup (Set.range ρ₀))⁻¹ := by
    rw [Real.sq_sqrt (by norm_num), hchar, hsup]; norm_num
  have hsqrt3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hL_large : max (Real.sqrt (8 * sSup (Set.range ρ₀)))
      (16 * Real.sqrt 3 * sSup (Set.range ρ₀)) < (60 : ℝ) / 2 * sInf (Set.range ρ₀) := by
    rw [hsup, hinf]
    refine max_lt ?_ ?_
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
    · have h16 : 16 * Real.sqrt 3 < 30 := by
        have hsq : (16 * Real.sqrt 3) ^ 2 < 30 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      linarith
  have hH0_eq : initialRelativeEntropy 2 1 ρ₀ S₀ = (1 / 2) * (∫ x : ℝ, S₀ x ^ 2) := by
    rw [initialRelativeEntropy_apply]
    have hfun : (fun x ↦ (pressure 2 (ρ₀ x) - 1 - 2 * (ρ₀ x - 1)) / (2 - 1) +
        1 * ρ₀ x * S₀ x ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * S₀ x ^ 2 := by
      funext x
      rw [pressure_apply]
      simp only [ρ₀, Real.one_rpow, sub_self, mul_zero, zero_div, zero_add, one_mul]
      ring
    rw [hfun, integral_const_mul]
  have hS₀_sq_eq : ∫ x : ℝ, S₀ x ^ 2 = (4000 : ℝ) ^ 2 * ∫ x : ℝ, (unitBump x) ^ 2 := by
    have hfun : (fun x ↦ S₀ x ^ 2) = fun x ↦ (4000 : ℝ) ^ 2 * (unitBump x) ^ 2 :=
      funext fun x ↦ by dsimp only [S₀]; ring
    rw [hfun, integral_const_mul]
  obtain ⟨hb_low, hb_up⟩ := unitBump_sq_integral_bounds
  have hS₀_low : 32000000 ≤ ∫ x : ℝ, S₀ x ^ 2 := by rw [hS₀_sq_eq]; linarith
  have hS₀_up : ∫ x : ℝ, S₀ x ^ 2 ≤ 64000000 := by rw [hS₀_sq_eq]; linarith
  have hM_large : initialRelativeEntropy 2 1 ρ₀ S₀ + sSup (Set.range ρ₀) * (60 : ℝ) ^ 2 * 4000 ≤
      2 * Real.sqrt 3 * (4000 : ℝ) ^ 2 * sSup (Set.range ρ₀) := by
    rw [hH0_eq, hsup]; nlinarith
  obtain ⟨T, ρ, u, S, hsol, hinit, _, hfin, _⟩ := blowUp_maximal_h2_solution
    (by norm_num : (1 : ℝ) < 2) one_pos (by norm_num : (0 : ℝ) < 3)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 60)
    (by norm_num : max (4 : ℝ) 3 ≤ 4000) hρ₀_h2 hS₀_h2 hρ₀_pos hρ₀_supp hS₀_supp hmass
    hσt_sq hL_large hM_large
  have h0_dom : (0 : ℝ) ∈ TauCeti.quasilinearTimeDom T :=
    TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
  have hu_sq : ∫ x : ℝ, u 0 x ^ 2 ≤ 2 * (60 : ℝ) ^ 2 * 4000 := by
    have heq : (fun x ↦ u 0 x ^ 2) = fun x ↦ (blowUpVelocity 60 4000 x) ^ 2 :=
      funext fun x ↦ by rw [(hinit x).2.1]
    rw [heq]
    exact integral_blowUpVelocity_sq_le (by norm_num) (by norm_num)
  have hS0_eq : ∫ x : ℝ, S 0 x ^ 2 = ∫ x : ℝ, S₀ x ^ 2 := by
    congr 1; funext x; rw [(hinit x).2.2]
  have hfail : initialRelativeEntropy 2 1 ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) < ∫ x : ℝ, S 0 x ^ 2 := by
    rw [hH0_eq, hsup, hS0_eq]
    linarith
  exact ⟨2, 1, 3, Real.sqrt 3, 60, 4000, ρ₀, S₀, T, ρ, u, S,
    by norm_num, one_pos, by norm_num, Real.sqrt_pos.mpr (by norm_num), by norm_num, by norm_num,
    hρ₀_h2, hS₀_h2, hρ₀_pos, hρ₀_supp, hS₀_supp, hmass, hσt_sq, hL_large, hM_large, hsol, hinit,
    hfin, 0, h0_dom, hfail⟩

end Papers.arxiv_2202_05634
