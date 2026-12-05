module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2203_08634.CriticalManifold
public import Papers.arxiv_2203_08634.GeneralNetworks
public import Papers.arxiv_2203_08634.Models

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Counterexamples for Algebraic Discrepancies in `arXiv:2203.08634v1`

Formalizes compiling counterexamples on genuine dynamical-system carriers demonstrating algebraic
discrepancies in `ade_excitability.tex` (`arXiv:2203.08634v1`):
- Section 3.1, line 770: the Jacobian matrix of the desingularised reduced system (`eq:DRS`,
  line 757) at a fold equilibrium `(v_*, 0)` omits `ηBar`, printing `-ψ''(v_*) * ψ(v_*)` instead
  of `-ψ''(v_*) * (ηBar + ψ(v_*))`; moreover, lines 788–792 claim both folds are folded saddles
  whenever `ηBar < 0`, whereas Regions `I` and `IV` yield folded centers for `ηBar < 0`.
- Section 4.1, line 947: the critical manifold `S_0` of the generalised single-population
  mean-field system (`eq:meanFieldGen`, lines 936–942) is stated using the unshifted function
  `ψ` from `eq:PsiDef` with `tildeJ` instead of `J`, omitting the `tildeGamma` shift in the
  denominators `2 * v + tildeGamma`.
- Section 4.2, `eq:RSbismeanFieldExtppop` (line 1003): differentiating the `k`-th critical
  manifold constraint `Ψ_k(v_1, ..., v_p) + K = 0` (`eq:RSmeanFieldExtppop`, line 992) omits
  the cross-population coupling derivatives `-∑_{j ≠ k} ∂_{v_j} Ψ_k(v) * v_j'`.

## Main declarations

- `Papers.«arxiv-2203.08634».erratum1_drs_jacobian_missing_etaBar`: exact bistable-regime witness
  showing `-ψ''(v_*) * (ηBar + ψ(v_*)) = 77 / 8 > 0` while `-ψ''(v_*) * ψ(v_*) = -143 / 8 < 0`.
- `Papers.«arxiv-2203.08634».erratum1_bistable_etaBar_neg_counterexample`: two-fold-regime witness
  (`c_r = π^2, Δ = 1, J = 5 * π, v_- = -1`) exhibiting negative-`ηBar` folded centers in Region
  `IV` (`ηBar = -2 < 0`) and Region `I` (`ηBar_I = -ψ(v_+) - 1 < 0`).
- `Papers.«arxiv-2203.08634».erratum2_general_psi_missing_gamma_shift`: physical witness at
  `v = -3 / 2`, `r = 1 / π > 0`, `tildeGamma = 2` showing `generalMprPsi 1 2 10 (-3 / 2)`
  differs from the unshifted `mprPsi (π ^ 2) 1 10 (-3 / 2)` and fails `v' = 0`.
- `Papers.«arxiv-2203.08634».erratum3_multipop_reduced_ode_missing_coupling`: two-population
  `IsMultiPopReducedDAESol` trajectory on `Set.Ioo (-δ) δ` (`δ > 0`) with physical negative
  voltages `v i τ < 0` showing `-∂_{v_0} Ψ_0(v(0)) * v_0'(0) ≠ Q(0)`.

## Source correspondence

- `ade_excitability.tex` lines 754–795 (`eq:DRS`, fold Jacobian, and bistable regime).
- `ade_excitability.tex` lines 936–950 (`eq:meanFieldGen` and critical manifold `S_0`).
- `ade_excitability.tex` lines 971–1014 (`eq:RSmeanFieldExtppop` and `eq:RSbismeanFieldExtppop`).
-/

namespace Papers.arxiv_2203_08634

open Real Matrix
open scoped Topology

public section

noncomputable section

private theorem hasDerivAt_inv_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-2 / x ^ 3) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  convert h1.inv hx2 using 1
  field_simp [hx, hx2]

private theorem hasDerivAt_inv_cube {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (u ^ 3)⁻¹) (-3 / x ^ 4) x := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  convert h1.inv hx3 using 1
  field_simp [hx, hx3]

private theorem witnessPsi_eq {v : ℝ} (hv : v ≠ 0) :
    mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v =
      v ^ 2 - (1 / 4) * (v ^ 2)⁻¹ - (5 / 2) * v⁻¹ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [mprPsi_apply]
  field_simp [hpi, hv]

private theorem hasDerivAt_witnessPsi {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (mprPsi (Real.pi ^ 2) 1 (5 * Real.pi))
      (2 * v + (1 / 2) * (v ^ 3)⁻¹ + (5 / 2) * (v ^ 2)⁻¹) v := by
  have h0 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - (1 / 4) * (u ^ 2)⁻¹ - (5 / 2) * u⁻¹)
      (2 * v - (1 / 4) * (-2 / v ^ 3) - (5 / 2) * -(v ^ 2)⁻¹) v := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v)
    have hinv2 := HasDerivAt.const_mul (1 / 4 : ℝ) (hasDerivAt_inv_sq hv)
    have hinv1 := HasDerivAt.const_mul (5 / 2 : ℝ) (hasDerivAt_inv hv)
    exact (hp.sub hinv2).sub hinv1
  have heq : (fun u : ℝ ↦ u ^ 2 - (1 / 4) * (u ^ 2)⁻¹ - (5 / 2) * u⁻¹) =ᶠ[nhds v]
      mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with u hu
    exact (witnessPsi_eq hu).symm
  convert h0.congr_of_eventuallyEq heq.symm using 1
  field_simp [hv]
  ring

/-- Counterexample for `ade_excitability.tex`, Section 3.1, line 770: for the desingularised
reduced system `eq:DRS` (`v' = Q`, `Q' = -ψ'(v) * (ηBar + ψ(v))`) at the lower fold equilibrium
`v_* = -1` with standing parameters `c_r = π^2`, `Δ = 1`, `J = 5 * π`, and bistable drive
`ηBar = -5 < 0`, the true Jacobian `(2, 1)` entry `-ψ''(v_*) * (ηBar + ψ(v_*))` equals `77 / 8 > 0`
(a folded saddle), whereas the formula `-ψ''(v_*) * ψ(v_*)` printed on line 770 omits `ηBar` and
evaluates to `-143 / 8 < 0` (the opposite sign). -/
theorem erratum1_drs_jacobian_missing_etaBar :
    let ψ := mprPsi (Real.pi ^ 2) 1 (5 * Real.pi)
    let ηBar : ℝ := -5
    let v_star : ℝ := -1
    deriv ψ v_star = 0 ∧
    deriv (fun v ↦ -(deriv ψ v) * (ηBar + ψ v)) v_star = 77 / 8 ∧
    -(deriv (deriv ψ) v_star) * (ηBar + ψ v_star) = 77 / 8 ∧
    -(deriv (deriv ψ) v_star) * ψ v_star = -143 / 8 ∧
    0 < -(deriv (deriv ψ) v_star) * (ηBar + ψ v_star) ∧
    -(deriv (deriv ψ) v_star) * ψ v_star < 0 := by
  dsimp only
  set ψ := mprPsi (Real.pi ^ 2) 1 (5 * Real.pi)
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hd1_eq : deriv ψ =ᶠ[nhds (-1 : ℝ)]
      fun v : ℝ ↦ 2 * v + (1 / 2) * (v ^ 3)⁻¹ + (5 / 2) * (v ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hm1] with v hv
    exact (hasDerivAt_witnessPsi hv).deriv
  have hd1_val : deriv ψ (-1) = 0 := by
    rw [hd1_eq.eq_of_nhds]
    norm_num
  have hd2_aux : HasDerivAt (fun v : ℝ ↦ 2 * v + (1 / 2) * (v ^ 3)⁻¹ + (5 / 2) * (v ^ 2)⁻¹)
      (2 * 1 + (1 / 2) * (-3 / (-1 : ℝ) ^ 4) + (5 / 2) * (-2 / (-1 : ℝ) ^ 3)) (-1) := by
    have ht1 := HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (-1 : ℝ))
    have ht2 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_inv_cube hm1)
    have ht3 := HasDerivAt.const_mul (5 / 2 : ℝ) (hasDerivAt_inv_sq hm1)
    exact (ht1.add ht2).add ht3
  have hd2_at : HasDerivAt (deriv ψ) (11 / 2) (-1) := by
    convert hd2_aux.congr_of_eventuallyEq hd1_eq using 1
    norm_num
  have hd2_val : deriv (deriv ψ) (-1) = 11 / 2 := hd2_at.deriv
  have hψ_val : ψ (-1) = 13 / 4 := by
    dsimp only [ψ]
    rw [witnessPsi_eq hm1]
    norm_num
  have hrhs_at : HasDerivAt (fun v ↦ -(deriv ψ v) * (-5 + ψ v))
      (-(11 / 2) * (-5 + ψ (-1)) + -(deriv ψ (-1)) *
        (0 + (2 * (-1) + (1 / 2) * ((-1 : ℝ) ^ 3)⁻¹ + (5 / 2) * ((-1 : ℝ) ^ 2)⁻¹))) (-1) := by
    exact HasDerivAt.mul (HasDerivAt.neg hd2_at)
      ((hasDerivAt_const (-1 : ℝ) (-5 : ℝ)).add (hasDerivAt_witnessPsi hm1))
  have hrhs_val : deriv (fun v ↦ -(deriv ψ v) * (-5 + ψ v)) (-1) = 77 / 8 := by
    rw [hrhs_at.deriv, hψ_val, hd1_val]
    norm_num
  refine ⟨hd1_val, hrhs_val, ?_, ?_, ?_, ?_⟩
  · rw [hd2_val, hψ_val]
    norm_num
  · rw [hd2_val, hψ_val]
    norm_num
  · rw [hd2_val, hψ_val]
    norm_num
  · rw [hd2_val, hψ_val]
    norm_num

/-- Counterexample for `ade_excitability.tex`, Section 3.1, lines 788–792: in the two-fold regime
`c_r = π^2`, `Δ = 1`, `J = 5 * π` (where `v_- = -1`, `ψ(v_-) = 13 / 4`, `η_- = -13 / 4`), negative
drives `ηBar < 0` outside the strict bistable interval `(η_+, η_-)` produce folded centers rather
than folded saddles: Region `IV` (`ηBar = -2 < 0`) makes `v_-` a folded center, and Region `I`
(`ηBar_I = -ψ(v_+) - 1 < 0`) makes `v_+` a folded center. -/
theorem erratum1_bistable_etaBar_neg_counterexample :
    1024 * (Real.pi ^ 2) ^ 3 * (1 : ℝ) ^ 2 < 27 * Real.pi ^ 2 * (5 * Real.pi) ^ 4 ∧
    ∃ v_minus v_plus : ℝ,
      v_minus < v_plus ∧ v_plus < 0 ∧
      mprPsiDeriv (Real.pi ^ 2) 1 (5 * Real.pi) v_minus = 0 ∧
      mprPsiDeriv (Real.pi ^ 2) 1 (5 * Real.pi) v_plus = 0 ∧
      v_minus = -1 ∧
      (IsFoldedCenter (Real.pi ^ 2) 1 (5 * Real.pi) (-2) v_minus ∧
        ¬ IsFoldedSaddle (Real.pi ^ 2) 1 (5 * Real.pi) (-2) v_minus) ∧
      (let ηBar_I := -mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v_plus - 1
       ηBar_I < 0 ∧
       IsFoldedCenter (Real.pi ^ 2) 1 (5 * Real.pi) ηBar_I v_plus ∧
       ¬ IsFoldedSaddle (Real.pi ^ 2) 1 (5 * Real.pi) ηBar_I v_plus) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi6_pos : 0 < Real.pi ^ 6 := by positivity
  have htwo : 1024 * (Real.pi ^ 2) ^ 3 * (1 : ℝ) ^ 2 < 27 * Real.pi ^ 2 * (5 * Real.pi) ^ 4 := by
    rw [show 1024 * (Real.pi ^ 2) ^ 3 * (1 : ℝ) ^ 2 = 1024 * Real.pi ^ 6 by ring,
      show 27 * Real.pi ^ 2 * (5 * Real.pi) ^ 4 = 16875 * Real.pi ^ 6 by ring]
    linarith
  obtain ⟨v_minus, v_plus, hlt, hplus_neg, hminus, hplus, huniq⟩ :=
    exists_two_folds_of_large_coupling (by positivity) one_pos (by positivity) htwo
  have hm1_deriv : mprPsiDeriv (Real.pi ^ 2) 1 (5 * Real.pi) (-1) = 0 := by
    simp only [mprPsiDeriv_apply]
    field_simp [hpi]
    ring
  have hm1_second : mprPsiSecondDeriv (Real.pi ^ 2) 1 (5 * Real.pi) (-1) = 11 / 2 := by
    simp only [mprPsiSecondDeriv_apply]
    field_simp [hpi]
    ring
  have hψ''_plus : mprPsiSecondDeriv (Real.pi ^ 2) 1 (5 * Real.pi) v_plus < 0 :=
    (mprPsiSecondDeriv_fold_signs one_pos (by positivity) hlt hplus_neg hminus hplus).2
  have hv_minus_eq : v_minus = -1 := by
    rcases huniq (-1) (by norm_num) hm1_deriv with h | h
    · exact h.symm
    · exfalso
      rw [← h, hm1_second] at hψ''_plus
      linarith
  have hm1_psi : mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v_minus = 13 / 4 := by
    rw [hv_minus_eq, mprPsi_apply]
    field_simp [hpi]
    ring
  have hIV : -mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v_minus < -2 := by
    rw [hm1_psi]
    norm_num
  have hIV_center : IsFoldedCenter (Real.pi ^ 2) 1 (5 * Real.pi) (-2) v_minus :=
    ((folded_singularity_four_regimes (ηBar := -2) one_pos (by positivity)
      hlt hplus_neg hminus hplus).2.2.2 hIV).2
  have hIV_not_saddle : ¬ IsFoldedSaddle (Real.pi ^ 2) 1 (5 * Real.pi) (-2) v_minus := by
    intro hs
    exact lt_asymm ((isFoldedCenter_iff ..).mp hIV_center).2.2
      ((isFoldedSaddle_iff ..).mp hs).2.2
  have hthresh := fold_thresholds_ordered_neg one_pos (by positivity) hlt hplus_neg hminus hplus
  let ηBar_I := -mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v_plus - 1
  have hηI_neg : ηBar_I < 0 := by
    dsimp only [ηBar_I]
    linarith [hthresh.1, hthresh.2]
  have hI : ηBar_I < -mprPsi (Real.pi ^ 2) 1 (5 * Real.pi) v_plus := by
    dsimp only [ηBar_I]
    linarith
  have hI_center : IsFoldedCenter (Real.pi ^ 2) 1 (5 * Real.pi) ηBar_I v_plus :=
    ((folded_singularity_four_regimes (ηBar := ηBar_I) one_pos (by positivity)
      hlt hplus_neg hminus hplus).1 hI).1
  have hI_not_saddle : ¬ IsFoldedSaddle (Real.pi ^ 2) 1 (5 * Real.pi) ηBar_I v_plus := by
    intro hs
    exact lt_asymm ((isFoldedCenter_iff ..).mp hI_center).2.2
      ((isFoldedSaddle_iff ..).mp hs).2.2
  exact ⟨htwo, v_minus, v_plus, hlt, hplus_neg, hminus, hplus, hv_minus_eq,
    ⟨hIV_center, hIV_not_saddle⟩, ⟨hηI_neg, hI_center, hI_not_saddle⟩⟩

/-- Counterexample for `ade_excitability.tex`, Section 4.1, line 947: for the generalised
mean-field system `eq:meanFieldGen` with `Δ = 1`, `tildeGamma = 2`, `tildeJ = 10`, and `τ_s = 1`,
at the physical point `v = -3 / 2` and `r = s = 1 / π > 0` (where `r' = 0` and `s' = 0`), the true
critical-manifold value `generalMprPsi 1 2 10 (-3 / 2) = 5 / 4 + 10 / π` differs from the unshifted
function `mprPsi (π ^ 2) 1 10 (-3 / 2) = 77 / 36 + 10 / (3 * π)` stated on line 947, so
`K = -mprPsi (π ^ 2) 1 10 (-3 / 2)` fails the fast voltage equilibrium `v' = 0`. -/
theorem erratum2_general_psi_missing_gamma_shift :
    let Δ : ℝ := 1
    let tildeGamma : ℝ := 2
    let tildeJ : ℝ := 10
    let v : ℝ := -3 / 2
    let r : ℝ := -Δ / (Real.pi * (2 * v + tildeGamma))
    0 < r ∧
    Δ / Real.pi + 2 * r * v + tildeGamma * r = 0 ∧
    generalMprPsi Δ tildeGamma tildeJ v = 5 / 4 + 10 / Real.pi ∧
    mprPsi (Real.pi ^ 2) Δ tildeJ v = 77 / 36 + 10 / (3 * Real.pi) ∧
    generalMprPsi Δ tildeGamma tildeJ v ≠ mprPsi (Real.pi ^ 2) Δ tildeJ v ∧
    v ^ 2 - Real.pi ^ 2 * r ^ 2 + (-mprPsi (Real.pi ^ 2) Δ tildeJ v) + tildeJ * r ≠ 0 := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hr_val : (-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2)) = 1 / Real.pi := by
    field_simp [hpi]
    ring
  have hr_pos : 0 < (-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2)) := by
    rw [hr_val]
    positivity
  have hr_eq : (1 : ℝ) / Real.pi +
      2 * ((-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2))) * (-3 / 2) +
      2 * ((-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2))) = 0 := by
    rw [hr_val]
    field_simp [hpi]
    ring
  have hgen : generalMprPsi 1 2 10 (-3 / 2) = 5 / 4 + 10 / Real.pi := by
    rw [generalMprPsi_apply]
    field_simp [hpi]
    ring
  have hunshifted : mprPsi (Real.pi ^ 2) 1 10 (-3 / 2) = 77 / 36 + 10 / (3 * Real.pi) := by
    rw [mprPsi_apply]
    field_simp [hpi]
    ring
  have hdiff_pos : 0 < (5 / 4 + 10 / Real.pi) - (77 / 36 + 10 / (3 * Real.pi)) := by
    have hrewrite : (5 / 4 + 10 / Real.pi) - (77 / 36 + 10 / (3 * Real.pi)) =
        (60 - 8 * Real.pi) / (9 * Real.pi) := by
      field_simp [hpi]
      ring
    rw [hrewrite]
    exact div_pos (by linarith) (by positivity)
  have hne : generalMprPsi 1 2 10 (-3 / 2) ≠ mprPsi (Real.pi ^ 2) 1 10 (-3 / 2) := by
    rw [hgen, hunshifted]
    linarith
  have hv_rhs : (-3 / 2 : ℝ) ^ 2 -
      Real.pi ^ 2 * ((-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2))) ^ 2 +
      (-mprPsi (Real.pi ^ 2) 1 10 (-3 / 2)) +
      10 * ((-1 : ℝ) / (Real.pi * (2 * (-3 / 2 : ℝ) + 2))) ≠ 0 := by
    rw [hr_val, hunshifted]
    have hpos : 0 < (-3 / 2 : ℝ) ^ 2 - Real.pi ^ 2 * (1 / Real.pi) ^ 2 +
        -(77 / 36 + 10 / (3 * Real.pi)) + 10 * (1 / Real.pi) := by
      have hrewrite : (-3 / 2 : ℝ) ^ 2 - Real.pi ^ 2 * (1 / Real.pi) ^ 2 +
          -(77 / 36 + 10 / (3 * Real.pi)) + 10 * (1 / Real.pi) =
          (60 - 8 * Real.pi) / (9 * Real.pi) := by
        field_simp [hpi]
        ring
      rw [hrewrite]
      exact div_pos (by linarith) (by positivity)
    exact hpos.ne'
  exact ⟨hr_pos, hr_eq, hgen, hunshifted, hne, hv_rhs⟩

private lemma contDiffAt_multiPopConstraintMap {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) {K₀ : ℝ} {v₀ : Fin p → ℝ}
    (hv₀ : ∀ i : Fin p, 2 * v₀ i + tildeGamma i ≠ 0) :
    ContDiffAt ℝ 1 (fun (x : ℝ × (Fin p → ℝ)) (i : Fin p) ↦
      multiPopPsi k Δ tildeGamma ηBar tildeJ i x.2 + (if i = k then x.1 else 0)) (K₀, v₀) := by
  let U : Set (ℝ × (Fin p → ℝ)) := ⋂ i : Fin p, {x | 2 * x.2 i + tildeGamma i ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage
    ((continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const)
  refine (contDiffOn_pi.mpr fun i ↦ ?_).contDiffAt (hU_open.mem_nhds (Set.mem_iInter.mpr hv₀))
  have hvj : ∀ j : Fin p, ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ x.2 j) U := fun j ↦
    ((contDiff_pi.mp (contDiff_snd : ContDiff ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ x.2))) j).contDiffOn
  have hden : ∀ j : Fin p,
      ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ 2 * x.2 j + tildeGamma j) U :=
    fun j ↦ (contDiffOn_const.mul (hvj j)).add contDiffOn_const
  have hden_ne : ∀ j : Fin p, ∀ x ∈ U, 2 * x.2 j + tildeGamma j ≠ 0 :=
    fun j x hx ↦ Set.mem_iInter.mp hx j
  have hsum : ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦
      ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * x.2 j + tildeGamma j))) U := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty =>
      simpa using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ × (Fin p → ℝ) ↦ (0 : ℝ)) U)
    | @insert j s hj ih =>
      simpa [Finset.sum_insert hj] using (contDiffOn_const.div (contDiffOn_const.mul (hden j))
        fun x hx ↦ mul_ne_zero Real.pi_ne_zero (hden_ne j x hx)).add ih
  have hfor : ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ if i = k then x.1 else 0) U := by
    split_ifs; exacts [contDiff_fst.contDiffOn, contDiffOn_const]
  exact (((((hvj i).pow 2).sub (contDiffOn_const.div ((hden i).pow 2)
    fun x hx ↦ pow_ne_zero 2 (hden_ne i x hx))).add contDiffOn_const).sub hsum).add hfor

private lemma hasFDerivAt_multiPopConstraintMap {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) {K₀ : ℝ} {v₀ : Fin p → ℝ}
    (hv₀ : ∀ i : Fin p, 2 * v₀ i + tildeGamma i ≠ 0) :
    HasFDerivAt (fun (x : ℝ × (Fin p → ℝ)) (i : Fin p) ↦
        multiPopPsi k Δ tildeGamma ηBar tildeJ i x.2 + (if i = k then x.1 else 0))
      (ContinuousLinearMap.pi fun i ↦
        (if i = k then ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ) else 0) +
        ∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ i j v₀ •
          ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))))
      (K₀, v₀) := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  let pK : (ℝ × (Fin p → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)
  let pv : Fin p → (ℝ × (Fin p → ℝ)) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))
  have hdiag : HasFDerivAt (fun x : ℝ × (Fin p → ℝ) ↦ generalMprPsi (Δ i) (tildeGamma i) 0 (x.2 i))
      (generalMprPsiDeriv (Δ i) (tildeGamma i) 0 (v₀ i) • pv i) (K₀, v₀) := by
    simpa [Function.comp_def, pv] using
      (hasDerivAt_generalMprPsi (Δ := Δ i) (tildeJ := 0) (hv₀ i)).comp_hasFDerivAt
        (K₀, v₀) (pv i).hasFDerivAt
  have hoff : HasFDerivAt
      (fun x : ℝ × (Fin p → ℝ) ↦
        ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * x.2 j + tildeGamma j)))
      (∑ j : Fin p,
        (-2 * tildeJ i j * Δ j / (Real.pi * (2 * v₀ j + tildeGamma j) ^ 2)) • pv j) (K₀, v₀) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u + tildeGamma j) 2 (v₀ j) := by
      simpa using ((hasDerivAt_id (v₀ j)).const_mul 2).add_const (tildeGamma j)
    have hinv : HasDerivAt (fun u : ℝ ↦ (tildeJ i j * Δ j / Real.pi) * (2 * u + tildeGamma j)⁻¹)
        (-2 * tildeJ i j * Δ j / (Real.pi * (2 * v₀ j + tildeGamma j) ^ 2)) (v₀ j) := by
      convert (hlin.inv (hv₀ j)).const_mul (tildeJ i j * Δ j / Real.pi) using 1
      field_simp [Real.pi_ne_zero, hv₀ j]
    convert hinv.comp_hasFDerivAt (K₀, v₀) (pv j).hasFDerivAt using 1
    · ext x; simp [pv, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc, mul_comm]
  have hfor : HasFDerivAt (fun x : ℝ × (Fin p → ℝ) ↦ if i = k then x.1 else 0)
      (if i = k then pK else 0) (K₀, v₀) := by
    split_ifs; exacts [pK.hasFDerivAt, hasFDerivAt_const _ _]
  convert ((hdiag.add_const (if i = k then (0 : ℝ) else ηBar i)).sub hoff).add hfor using 1
  · ext x; simp [multiPopPsi_apply, generalMprPsi_apply]
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [add_apply, sub_apply, sum_apply, smul_apply, pv, pK,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, multiPopPsiPartial_apply, generalMprPsiDeriv_apply]
    have hite : (∑ j : Fin p,
        (if j = i then 2 * v₀ i + 4 * (Δ i) ^ 2 / (2 * v₀ i + tildeGamma i) ^ 3 else 0) *
          y.2 j) = (2 * v₀ i + 4 * (Δ i) ^ 2 / (2 * v₀ i + tildeGamma i) ^ 3) * y.2 i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    simp only [add_mul, Finset.sum_add_distrib, hite, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    ring_nf

/-- Counterexample for `ade_excitability.tex`, Section 4.2, `eq:RSbismeanFieldExtppop`
(line 1003): for a two-population (`p = 2`, forced index `k = 0`) coupled system with `Δ = (1, 1)`,
`tildeGamma = (0, 0)`, `ηBar = (-5, 0)`, and off-diagonal coupling `J̃` (`J̃ 0 1 = J̃ 1 0 = 1`,
`J̃ i i = 0`), there exists a genuine `IsMultiPopReducedDAESol` trajectory `(v, K, Q)` on an open
interval `Set.Ioo (-δ) δ` (`δ > 0`) with physical negative voltages `v i τ < 0` (hence positive
firing rates `r_i(τ) > 0`), yet the truncated derivative `-∂_{v_0} Ψ_0(v(0)) * v_0'(0)` printed in
`eq:RSbismeanFieldExtppop` fails to equal `Q(0)` because the omitted cross-population coupling
term `-∂_{v_1} Ψ_0(v(0)) * v_1'(0)` is nonzero. -/
theorem erratum3_multipop_reduced_ode_missing_coupling :
    let Δ : Fin 2 → ℝ := ![1, 1]
    let tildeGamma : Fin 2 → ℝ := ![0, 0]
    let tildeJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let ηBar : Fin 2 → ℝ := ![-5, 0]
    ∃ δ > (0 : ℝ), ∃ (v : Fin 2 → ℝ → ℝ) (K Q : ℝ → ℝ) (v0' : ℝ),
      IsMultiPopReducedDAESol (0 : Fin 2) Δ tildeGamma ηBar tildeJ v K Q (Set.Ioo (-δ) δ) ∧
      (∀ τ ∈ Set.Ioo (-δ) δ, ∀ i : Fin 2, v i τ < 0) ∧
      HasDerivAt (v 0) v0' 0 ∧
      -(deriv (fun u ↦
          multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ 0
            (Function.update (fun i ↦ v i 0) 0 u))
        (v 0 0)) * v0' ≠ Q 0 := by
  dsimp only
  set Δ : Fin 2 → ℝ := ![1, 1]
  set tildeGamma : Fin 2 → ℝ := ![0, 0]
  set tildeJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  set ηBar : Fin 2 → ℝ := ![-5, 0]
  let v₀ : Fin 2 → ℝ := ![-2 / (3 * Real.pi), -1 / 2]
  let K₀ : ℝ := -multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ 0 v₀
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htg : ∀ i : Fin 2, tildeGamma i = 0 := by
    rw [Fin.forall_fin_two]
    simp [tildeGamma]
  have hv₀_neg : ∀ i : Fin 2, v₀ i < 0 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [v₀, Matrix.cons_val_zero]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    · simp only [v₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hv₀_ne : ∀ i : Fin 2, 2 * v₀ i + tildeGamma i ≠ 0 := by
    intro i
    rw [htg i, add_zero]
    linarith [hv₀_neg i]
  have hcrit_eq : ∀ i : Fin 2,
      multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ i v₀ + (if i = 0 then K₀ else 0) = 0 := by
    rw [Fin.forall_fin_two]
    refine ⟨by simp [K₀], ?_⟩
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp only [multiPopPsi_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, Δ, tildeGamma, ηBar, tildeJ, v₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hpi]
    ring
  have hJ01 : multiPopPsiPartial Δ tildeGamma tildeJ 0 1 v₀ = 2 / Real.pi := by
    simp only [multiPopPsiPartial_apply, Fin.reduceEq, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hpi]
    ring
  have hJ10 : multiPopPsiPartial Δ tildeGamma tildeJ 1 0 v₀ = 9 * Real.pi / 8 := by
    simp only [multiPopPsiPartial_apply, Fin.reduceEq, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
      Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [hpi]
    ring
  have hJ11 : multiPopPsiPartial Δ tildeGamma tildeJ 1 1 v₀ = -5 := by
    simp only [multiPopPsiPartial_apply, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hJ00 : multiPopPsiPartial Δ tildeGamma tildeJ 0 0 v₀ =
      -4 / (3 * Real.pi) - 27 * Real.pi ^ 3 / 16 := by
    simp only [multiPopPsiPartial_apply, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
      Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [hpi]
    ring
  let J_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ multiPopPsiPartial Δ tildeGamma tildeJ i j v₀
  have hdet : IsUnit J_mat.det := by
    rw [Matrix.det_fin_two]
    simp only [J_mat, Matrix.of_apply, Fin.isValue, hJ00, hJ11, hJ01, hJ10]
    have hrew : (-4 / (3 * Real.pi) - 27 * Real.pi ^ 3 / 16) * -5 -
        2 / Real.pi * (9 * Real.pi / 8) =
        20 / (3 * Real.pi) + (135 * Real.pi ^ 3 - 36) / 16 := by
      field_simp [hpi]
      ring
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hpi3 : (8 : ℝ) ≤ Real.pi ^ 3 := by nlinarith [Real.two_le_pi, hpi2]
    have hpos : 0 < 20 / (3 * Real.pi) + (135 * Real.pi ^ 3 - 36) / 16 := by
      have h1 : 0 < 20 / (3 * Real.pi) := by positivity
      linarith
    rw [hrew]
    exact Ne.isUnit hpos.ne'
  let G : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
    multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ i x.2 + (if i = 0 then x.1 else 0)
  let G' : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
    (if i = 0 then ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) else 0) +
    ∑ j : Fin 2, multiPopPsiPartial Δ tildeGamma tildeJ i j v₀ •
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))
  have hG_strict : HasStrictFDerivAt G G' (K₀, v₀) :=
    (contDiffAt_multiPopConstraintMap (0 : Fin 2) Δ tildeGamma ηBar tildeJ hv₀_ne).hasStrictFDerivAt
      (hasFDerivAt_multiPopConstraintMap (0 : Fin 2) Δ tildeGamma ηBar tildeJ hv₀_ne) one_ne_zero
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    (J_mat.toLinearEquiv (Pi.basisFun ℝ (Fin 2)) hdet).toContinuousLinearEquiv
  have hG'_inr : G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ) =
      (e : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := by
    ext w i
    have he1 : (e : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) w =
        (J_mat.toLinearEquiv (Pi.basisFun ℝ (Fin 2)) hdet) w := rfl
    rw [he1, congrFun (Matrix.toLinearEquiv_basisFun_apply J_mat hdet w) i]
    simp only [G', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, J_mat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    split_ifs <;> simp
  have hG_inv : (G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).IsInvertible := by
    rw [hG'_inr]
    exact ContinuousLinearMap.isInvertible_equiv
  let φ : ℝ → (Fin 2 → ℝ) := hG_strict.implicitFunctionOfProdDomain hG_inv
  have hφ_K₀ : φ K₀ = v₀ :=
    ((hG_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hG_inv).self_of_nhds).mp rfl
  have hφ_eq : ∀ᶠ K_val in 𝓝 K₀, G (K_val, φ K_val) = 0 := by
    filter_upwards [hG_strict.eventually_apply_implicitFunctionOfProdDomain hG_inv] with
      K_val hK_val
    rw [hK_val]
    ext i
    exact hcrit_eq i
  have hφ_neg : ∀ᶠ K_val in 𝓝 K₀, ∀ i : Fin 2, φ K_val i < 0 := by
    let U : Set (Fin 2 → ℝ) := ⋂ i : Fin 2, {w | w i < 0}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_apply i)
    have hmem := (hG_strict.tendsto_implicitFunctionOfProdDomain hG_inv).eventually
      (hU_open.mem_nhds (Set.mem_iInter.mpr hv₀_neg))
    filter_upwards [hmem] with K_val hK_val
    exact Set.mem_iInter.mp hK_val
  let K : ℝ → ℝ := fun τ ↦ ηBar 0 + (K₀ - ηBar 0) * Real.cos τ + Real.sin τ
  let Q : ℝ → ℝ := fun τ ↦ -(K₀ - ηBar 0) * Real.sin τ + Real.cos τ
  have hK_0 : K 0 = K₀ := by simp [K]
  have hQ_0 : Q 0 = 1 := by simp [Q]
  have hosc : ∀ τ : ℝ, HasDerivAt K (Q τ) τ ∧ HasDerivAt Q (-(K τ - ηBar 0)) τ := fun τ ↦ by
    have hc := (Real.hasDerivAt_cos τ).const_mul (K₀ - ηBar 0)
    have hs := Real.hasDerivAt_sin τ
    have hs' := (Real.hasDerivAt_sin τ).const_mul (-(K₀ - ηBar 0))
    have hc' := Real.hasDerivAt_cos τ
    refine ⟨(((hasDerivAt_const τ (ηBar 0)).add hc).add hs).congr_deriv (by ring),
      (hs'.add hc').congr_deriv (by ring)⟩
  have hev_τ : ∀ᶠ τ in 𝓝 (0 : ℝ), (∀ i : Fin 2, φ (K τ) i < 0) ∧
      ∀ i : Fin 2, multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ i (φ (K τ)) +
        (if i = 0 then K τ else 0) = 0 := by
    have htend : Filter.Tendsto K (𝓝 (0 : ℝ)) (𝓝 K₀) := by
      simpa [hK_0] using (hosc 0).1.continuousAt.tendsto
    filter_upwards [htend.eventually (hφ_neg.and hφ_eq)] with τ ⟨h1, h2⟩
    exact ⟨h1, fun i ↦ congrFun h2 i⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_τ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let v : Fin 2 → ℝ → ℝ := fun i τ ↦ φ (K τ) i
  have hv_0 : (fun m ↦ v m 0) = v₀ := by
    ext m
    simp [v, hK_0, hφ_K₀]
  have hsol : IsMultiPopReducedDAESol (0 : Fin 2) Δ tildeGamma ηBar tildeJ v K Q
      (Set.Ioo (-δ) δ) := by
    rw [isMultiPopReducedDAESol_iff]
    intro τ hτ
    obtain ⟨hneg_τ, hPsi_τ⟩ := hball τ hτ
    refine ⟨fun i ↦ ?_, hPsi_τ, (hosc τ).1, (hosc τ).2⟩
    rw [htg i, add_zero]
    linarith [hneg_τ i]
  have hφ_strict := hG_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hG_inv
  have hφ_at : HasFDerivAt φ
      (-(G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).inverse ∘L
        G' ∘L ContinuousLinearMap.inl ℝ ℝ (Fin 2 → ℝ)) (K 0) := by
    rw [hK_0]
    exact hφ_strict.hasFDerivAt
  have hφ_comp : HasDerivAt (fun τ ↦ φ (K τ))
      ((-(G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).inverse ∘L
        G' ∘L ContinuousLinearMap.inl ℝ ℝ (Fin 2 → ℝ)) (Q 0)) 0 :=
    hφ_at.comp_hasDerivAt 0 (hosc 0).1
  let v' : Fin 2 → ℝ :=
    (-(G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).inverse ∘L
      G' ∘L ContinuousLinearMap.inl ℝ ℝ (Fin 2 → ℝ)) (Q 0)
  have hdv : ∀ i : Fin 2, HasDerivAt (v i) (v' i) 0 := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      0 hφ_comp
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hv_ne_0 : ∀ j : Fin 2, 2 * v j 0 + tildeGamma j ≠ 0 := fun j ↦ by
    rw [show v j 0 = v₀ j from congrFun hv_0 j]
    exact hv₀_ne j
  have hcons := multiPop_reduced_constraint_deriv (0 : Fin 2) Δ tildeGamma ηBar tildeJ
    hv_ne_0 hdv (hosc 0).1
  have hev_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i : Fin 2,
      multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ i (fun j ↦ v j u) +
        (if i = 0 then K u else 0) = 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun u hu ↦ (hball u hu).2
  have heq1 : ∑ j : Fin 2,
      multiPopPsiPartial Δ tildeGamma tildeJ 1 j (fun m ↦ v m 0) * v' j = 0 :=
    hcons.1 1 (by decide) (hev_nhds.mono fun u hu ↦ hu 1)
  have heq0 : -(∑ j : Fin 2,
      multiPopPsiPartial Δ tildeGamma tildeJ 0 j (fun m ↦ v m 0) * v' j) = Q 0 :=
    hcons.2 (hev_nhds.mono fun u hu ↦ by simpa using hu 0)
  let v_slice : Fin 2 → ℝ → ℝ := fun j u ↦ if j = 0 then u else v j 0
  have hv_slice_eq : ∀ u : ℝ, Function.update (fun i ↦ v i 0) 0 u = fun j ↦ v_slice j u := by
    intro u
    ext j
    fin_cases j <;> simp [v_slice]
  have hv_slice_0 : ∀ j : Fin 2, v_slice j (v 0 0) = v j 0 := fun j ↦ by
    fin_cases j <;> simp [v_slice]
  have hdv_slice : ∀ j : Fin 2, HasDerivAt (v_slice j) (if j = 0 then 1 else 0) (v 0 0) := by
    intro j
    fin_cases j
    · simpa [v_slice] using hasDerivAt_pow 1 (v 0 0)
    · simpa [v_slice] using hasDerivAt_const (v 0 0) (v 1 0)
  have hv_slice_ne : ∀ j : Fin 2, 2 * v_slice j (v 0 0) + tildeGamma j ≠ 0 := fun j ↦ by
    rw [hv_slice_0 j]
    exact hv_ne_0 j
  have hderiv_slice : deriv (fun u ↦
      multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ 0
        (Function.update (fun i ↦ v i 0) 0 u)) (v 0 0) =
      multiPopPsiPartial Δ tildeGamma tildeJ 0 0 v₀ := by
    have hd := hasDerivAt_multiPopPsi_comp (0 : Fin 2) Δ tildeGamma ηBar tildeJ 0
      hv_slice_ne hdv_slice
    have hd' : HasDerivAt (fun u ↦
        multiPopPsi (0 : Fin 2) Δ tildeGamma ηBar tildeJ 0
          (Function.update (fun i ↦ v i 0) 0 u))
        (∑ j : Fin 2,
          multiPopPsiPartial Δ tildeGamma tildeJ 0 j (fun m ↦ v_slice m (v 0 0)) *
            (if j = 0 then 1 else 0)) (v 0 0) := by
      simpa [hv_slice_eq] using hd
    rw [hd'.deriv]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero,
      add_zero]
    congr 1
    ext m
    exact (hv_slice_0 m).trans (congrFun hv_0 m)
  refine ⟨δ, hδ, v, K, Q, v' 0, hsol, fun τ hτ ↦ (hball τ hτ).1, hdv 0, ?_⟩
  intro hfalse
  rw [hderiv_slice] at hfalse
  rw [hv_0] at heq0 heq1
  simp only [Fin.sum_univ_two, Fin.isValue, hJ01] at heq0
  simp only [Fin.sum_univ_two, Fin.isValue, hJ10, hJ11] at heq1
  have hv1' : (2 / Real.pi) * v' 1 = 0 := by linarith
  have hv1'_zero : v' 1 = 0 := (mul_eq_zero.mp hv1').resolve_left (by positivity)
  have hv0' : (9 * Real.pi / 8) * v' 0 = 0 := by
    rw [hv1'_zero, mul_zero, add_zero] at heq1
    exact heq1
  have hv0'_zero : v' 0 = 0 := (mul_eq_zero.mp hv0').resolve_left (by positivity)
  rw [hv0'_zero, mul_zero, hQ_0] at hfalse
  exact zero_ne_one hfalse

end

end

end Papers.arxiv_2203_08634
