module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import Papers.arxiv_2212_01975.ControlAndLegendre
public import Papers.arxiv_2212_01975.RateFunctional

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Optimal Hamiltonian Paths and Appendix 3 Witnesses (`arXiv:2212.01975`, §5.5 & App. 3)

Section 5.5, Appendix 3, and Figures 2--3 of Pechersky, Presman, and Yambartsev
(*"Sojourn times of Markov symmetric processes in continuous time"*, `arXiv:2212.01975`,
`1DCase_v20_2nd_revision.tex`):

* Closed-form parabolic extremal paths `parabolaPath`, adjoint momentum `adjointKappa`, and
  verification of the Hamiltonian ODE system (`parabolaPath_ode`, `adjointKappa_ode`,
  `optimalPath_ode`).
* Complete 5-regime boundary solution `optimalPath`, `optimalC1`, `optimalC2` solving the
  Appendix 3 quadratic `\reff{qua-eq}` (`optimalC1_quad_eq`), boundary matching
  (`optimalPath_zero`, `optimalPath_T`), `[0, 1]`-admissibility (`optimalPath_mem_Icc`), and
  smoothness (`optimalPath_contDiff`).
* Exact action evaluation (`rateFunctional_optimalPath_eq`), global action optimality over all
  boundary-matched paths (`optimalPath_le_rateFunctional`,
  `optimalPath_le_rateFunctional_of_contDiffOn`), and Figures 2--3 numerical witnesses
  (`fig2_witnesses`, `fig3_witnesses`).

## Source correspondence

* Section 5.5 (Hamiltonian ODE system): `parabolaPath_ode`, `adjointKappa_ode`,
  `optimalPath_ode`.
* Appendix 3 (`\reff{qua-eq}`, all 5 boundary regimes): `optimalC1_quad_eq`,
  `optimalPath_zero`, `optimalPath_T`, `optimalPath_mem_Icc`,
  `rateFunctional_optimalPath_eq`, `optimalPath_le_rateFunctional`,
  `optimalPath_le_rateFunctional_of_contDiffOn`.
* Appendix 3 (Figures 2--3): `fig2_witnesses`, `fig3_witnesses`.

## Formalization Notes

Figure 2's caption (`1DCase_v20_2nd_revision.tex:1000`) prints `{01, 0.3, 0.5, 0.9}` for
`{0.1, 0.3, 0.5, 0.9}` (matches Figure 2 plot and main text at line 997); Figure 3's caption
(`1DCase_v20_2nd_revision.tex:1006`) prints `x(0) = 0` for `x(0) = 0.5` (matches Figure 3 plot
and main text at lines 1023, 1032, and 1040).
-/

public section
noncomputable section
namespace Papers.arxiv_2212_01975
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Hamiltonian ODE system and Appendix 3 optimal parabolic paths -/
section HamiltonianODEs

/-- Parabolic path `\gamma(t) = (\lambda t - c_1)(\lambda t - c_1 + 1) c_2` (Section 5.5). -/
def parabolaPath (lam c1 c2 t : ℝ) : ℝ := (lam * t - c1) * (lam * t - c1 + 1) * c2

/-- Definitional expansion of `parabolaPath`. -/
theorem parabolaPath_def (lam c1 c2 t : ℝ) :
    parabolaPath lam c1 c2 t = (lam * t - c1) * (lam * t - c1 + 1) * c2 := by rfl

/-- Adjoint variable `z(t) = 1 / (\lambda t - c_1) + 1` (Section 5.5). -/
def adjointZ (lam c1 t : ℝ) : ℝ := 1 / (lam * t - c1) + 1

/-- Definitional expansion of `adjointZ`. -/
theorem adjointZ_def (lam c1 t : ℝ) : adjointZ lam c1 t = 1 / (lam * t - c1) + 1 := by rfl

/-- Adjoint momentum `\kappa(t) = \ln z(t)` (Section 5.5). -/
def adjointKappa (lam c1 t : ℝ) : ℝ := Real.log (adjointZ lam c1 t)

/-- Definitional expansion of `adjointKappa`. -/
theorem adjointKappa_def (lam c1 t : ℝ) :
    adjointKappa lam c1 t = Real.log (adjointZ lam c1 t) := by rfl

private lemma adjointZ_eq {lam c1 t : ℝ} (hu : lam * t - c1 ≠ 0) :
    adjointZ lam c1 t = (lam * t - c1 + 1) / (lam * t - c1) := by
  rw [adjointZ_def]; field_simp [hu]; ring

private lemma adjointZ_add_one_ne_zero {lam c1 t : ℝ} (hu : lam * t - c1 ≠ 0)
    (hz : 0 < adjointZ lam c1 t) : lam * t - c1 + 1 ≠ 0 := fun h ↦ by
  rw [adjointZ_eq hu, h, zero_div] at hz; exact lt_irrefl 0 hz

/-- Exact derivative of `parabolaPath`. -/
theorem parabolaPath_hasDerivAt (lam c1 c2 t : ℝ) :
    HasDerivAt (parabolaPath lam c1 c2) (lam * (2 * (lam * t - c1) + 1) * c2) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ lam * s - c1) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).sub_const c1
  change HasDerivAt (fun s ↦ (lam * s - c1) * (lam * s - c1 + 1) * c2) _ t
  convert (hu.mul (hu.add_const 1)).mul_const c2 using 1; ring

/-- First Hamiltonian ODE `\dot{\gamma} = \lambda \gamma (e^\kappa - e^{-\kappa})` for
`parabolaPath` and `adjointKappa`. -/
theorem parabolaPath_ode {lam c1 c2 t : ℝ} (hu : lam * t - c1 ≠ 0) (hz : 0 < adjointZ lam c1 t) :
    deriv (parabolaPath lam c1 c2) t =
      lam * parabolaPath lam c1 c2 t *
        (Real.exp (adjointKappa lam c1 t) - Real.exp (-adjointKappa lam c1 t)) := by
  have hu1 := adjointZ_add_one_ne_zero hu hz
  rw [(parabolaPath_hasDerivAt lam c1 c2 t).deriv, adjointKappa_def, Real.exp_neg, Real.exp_log hz,
    parabolaPath_def, adjointZ_eq hu]
  field_simp [hu, hu1]; ring

/-- Exact derivative of `adjointKappa`. -/
theorem adjointKappa_hasDerivAt {lam c1 t : ℝ} (hu : lam * t - c1 ≠ 0)
    (hz : 0 < adjointZ lam c1 t) :
    HasDerivAt (adjointKappa lam c1) (-lam / ((lam * t - c1) * (lam * t - c1 + 1))) t := by
  have hu1 := adjointZ_add_one_ne_zero hu hz
  have hu_d : HasDerivAt (fun s : ℝ ↦ lam * s - c1) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).sub_const c1
  have hz_d : HasDerivAt (adjointZ lam c1) (-lam / (lam * t - c1) ^ 2) t := by
    rw [show adjointZ lam c1 = fun s ↦ (lam * s - c1)⁻¹ + 1 by ext s; simp [adjointZ_def]]
    convert (hu_d.inv hu).add_const 1 using 1
  change HasDerivAt (fun s ↦ Real.log (adjointZ lam c1 s)) _ t
  convert hz_d.log hz.ne' using 1; rw [adjointZ_eq hu]; field_simp [hu, hu1]

/-- Second Hamiltonian ODE `\dot{\kappa} = -\lambda (e^\kappa + e^{-\kappa} - 2)` for
`adjointKappa`. -/
theorem adjointKappa_ode {lam c1 t : ℝ} (hu : lam * t - c1 ≠ 0) (hz : 0 < adjointZ lam c1 t) :
    deriv (adjointKappa lam c1) t =
      -lam * (Real.exp (adjointKappa lam c1 t) + Real.exp (-adjointKappa lam c1 t) - 2) := by
  have hu1 := adjointZ_add_one_ne_zero hu hz
  rw [(adjointKappa_hasDerivAt hu hz).deriv, adjointKappa_def, Real.exp_neg, Real.exp_log hz,
    adjointZ_eq hu]
  field_simp [hu, hu1]; ring

private lemma constPath_ode (lam c t : ℝ) :
    deriv (fun _ : ℝ ↦ c) t = lam * c * (Real.exp 0 - Real.exp (-0)) ∧
    deriv (fun _ : ℝ ↦ (0 : ℝ)) t = -lam * (Real.exp 0 + Real.exp (-0) - 2) := by
  simp only [deriv_const', neg_zero, Real.exp_zero, sub_self, mul_zero, true_and]; ring

/-- Discriminant of the Appendix 3 quadratic equation `\reff{qua-eq}`. -/
def optimalDiscr (lam T x0 xT : ℝ) : ℝ :=
  (1 / 2 - lam * T * x0 / (xT - x0)) ^ 2 + lam * T * (lam * T + 1) * x0 / (xT - x0)

/-- Definitional expansion of `optimalDiscr`. -/
theorem optimalDiscr_def (lam T x0 xT : ℝ) :
    optimalDiscr lam T x0 xT =
      (1 / 2 - lam * T * x0 / (xT - x0)) ^ 2 + lam * T * (lam * T + 1) * x0 / (xT - x0) := by rfl

/-- Parameter `c_1` in Appendix 3 covering all 5 boundary regimes. -/
def optimalC1 (lam T x0 xT : ℝ) : ℝ :=
  if x0 = xT then 0 else if x0 = 0 then 0 else if xT = 0 then lam * T + 1
  else if x0 < xT then 1 / 2 - lam * T * x0 / (xT - x0) - Real.sqrt (optimalDiscr lam T x0 xT)
  else 1 / 2 - lam * T * x0 / (xT - x0) + Real.sqrt (optimalDiscr lam T x0 xT)

/-- Definitional expansion of `optimalC1`. -/
theorem optimalC1_def (lam T x0 xT : ℝ) :
    optimalC1 lam T x0 xT =
      if x0 = xT then 0 else if x0 = 0 then 0 else if xT = 0 then lam * T + 1
      else if x0 < xT then 1 / 2 - lam * T * x0 / (xT - x0) - Real.sqrt (optimalDiscr lam T x0 xT)
      else 1 / 2 - lam * T * x0 / (xT - x0) + Real.sqrt (optimalDiscr lam T x0 xT) := by rfl

/-- Parameter `c_2` in Appendix 3 covering all 5 boundary regimes. -/
def optimalC2 (lam T x0 xT : ℝ) : ℝ :=
  if x0 = xT then x0 else if x0 = 0 then xT / (lam * T * (lam * T + 1))
  else if xT = 0 then x0 / (lam * T * (lam * T + 1))
  else x0 / (optimalC1 lam T x0 xT * (optimalC1 lam T x0 xT - 1))

/-- Definitional expansion of `optimalC2`. -/
theorem optimalC2_def (lam T x0 xT : ℝ) :
    optimalC2 lam T x0 xT =
      if x0 = xT then x0 else if x0 = 0 then xT / (lam * T * (lam * T + 1))
      else if xT = 0 then x0 / (lam * T * (lam * T + 1))
      else x0 / (optimalC1 lam T x0 xT * (optimalC1 lam T x0 xT - 1)) := by rfl

/-- Closed-form Appendix 3 optimal path `\gamma(t)` for boundary values `(x_0, x_T)` on `[0, T]`. -/
def optimalPath (lam T x0 xT t : ℝ) : ℝ :=
  if x0 = xT then x0 else parabolaPath lam (optimalC1 lam T x0 xT) (optimalC2 lam T x0 xT) t

/-- Definitional expansion of `optimalPath`. -/
theorem optimalPath_def (lam T x0 xT t : ℝ) :
    optimalPath lam T x0 xT t = if x0 = xT then x0
      else parabolaPath lam (optimalC1 lam T x0 xT) (optimalC2 lam T x0 xT) t := by rfl

/-- Closed-form optimal adjoint momentum `\kappa(t)` on `(0, T)`. -/
def optimalKappa (lam T x0 xT t : ℝ) : ℝ :=
  if x0 = xT then 0 else adjointKappa lam (optimalC1 lam T x0 xT) t

/-- Definitional expansion of `optimalKappa`. -/
theorem optimalKappa_def (lam T x0 xT t : ℝ) :
    optimalKappa lam T x0 xT t =
      if x0 = xT then 0 else adjointKappa lam (optimalC1 lam T x0 xT) t := by rfl

/-- Exact minimum rate-functional action `I(\gamma^*)` across all 5 cases. -/
def optimalAction (lam T x0 xT : ℝ) : ℝ :=
  if x0 = xT then 0 else if x0 = 0 then xT * Real.log (1 / (lam * T) + 1)
  else if xT = 0 then x0 * Real.log (1 / (lam * T) + 1)
  else optimalKappa lam T x0 xT T * xT - optimalKappa lam T x0 xT 0 * x0

/-- Definitional expansion of `optimalAction`. -/
theorem optimalAction_def (lam T x0 xT : ℝ) :
    optimalAction lam T x0 xT =
      if x0 = xT then 0 else if x0 = 0 then xT * Real.log (1 / (lam * T) + 1)
      else if xT = 0 then x0 * Real.log (1 / (lam * T) + 1)
      else optimalKappa lam T x0 xT T * xT - optimalKappa lam T x0 xT 0 * x0 := by rfl

private lemma optimalC1_x0 {lam T x0 xT : ℝ} (hne : x0 ≠ xT) (h0 : x0 = 0) :
    optimalC1 lam T x0 xT = 0 := by rw [optimalC1_def, ite_eq_right hne, ite_eq_left h0]
private lemma optimalC1_xT {lam T x0 xT : ℝ} (hne : x0 ≠ xT) (h0 : x0 ≠ 0) (hT0 : xT = 0) :
    optimalC1 lam T x0 xT = lam * T + 1 := by
  rw [optimalC1_def, ite_eq_right hne, ite_eq_right h0, ite_eq_left hT0]
private lemma optimalC2_x0 {lam T x0 xT : ℝ} (hne : x0 ≠ xT) (h0 : x0 = 0) :
    optimalC2 lam T x0 xT = xT / (lam * T * (lam * T + 1)) := by
  rw [optimalC2_def, ite_eq_right hne, ite_eq_left h0]
private lemma optimalC2_xT {lam T x0 xT : ℝ} (hne : x0 ≠ xT) (h0 : x0 ≠ 0) (hT0 : xT = 0) :
    optimalC2 lam T x0 xT = x0 / (lam * T * (lam * T + 1)) := by
  rw [optimalC2_def, ite_eq_right hne, ite_eq_right h0, ite_eq_left hT0]
private lemma optimalC2_ne {lam T x0 xT : ℝ} (hne : x0 ≠ xT) (h0 : x0 ≠ 0) (hT0 : xT ≠ 0) :
    optimalC2 lam T x0 xT = x0 / (optimalC1 lam T x0 xT * (optimalC1 lam T x0 xT - 1)) := by
  rw [optimalC2_def, ite_eq_right hne, ite_eq_right h0, ite_eq_right hT0]

private lemma optimalDiscr_eq {lam T x0 xT : ℝ} (hne : x0 ≠ xT) :
    optimalDiscr lam T x0 xT = 1 / 4 + (lam * T) ^ 2 * x0 * xT / (xT - x0) ^ 2 := by
  have hsub : xT - x0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [optimalDiscr_def]; field_simp [hsub]; ring

/-- Verification that `optimalC1` satisfies the Appendix 3 quadratic equation `\reff{qua-eq}`. -/
theorem optimalC1_quad_eq {lam T x0 xT : ℝ} (_hlam : 0 < lam) (_hT : 0 < T) (hx0 : 0 < x0)
    (hxT : 0 < xT) (hne : x0 ≠ xT) :
    let c1 := optimalC1 lam T x0 xT
    c1 ^ 2 + c1 * (2 * lam * T * x0 / (xT - x0) - 1) -
      lam * T * (lam * T + 1) * x0 / (xT - x0) = 0 := by
  have hsub : xT - x0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hD : 0 ≤ optimalDiscr lam T x0 xT := by rw [optimalDiscr_eq hne]; positivity
  set b := 1 / 2 - lam * T * x0 / (xT - x0)
  have hexp : (optimalC1 lam T x0 xT - b) ^ 2 =
      b ^ 2 + lam * T * (lam * T + 1) * x0 / (xT - x0) := by
    rw [optimalC1_def, ite_eq_right hne, ite_eq_right hx0.ne', ite_eq_right hxT.ne']
    split_ifs <;> [rw [show b - Real.sqrt (optimalDiscr lam T x0 xT) - b =
        -Real.sqrt (optimalDiscr lam T x0 xT) by ring, neg_sq, Real.sq_sqrt hD, optimalDiscr_def];
      rw [show b + Real.sqrt (optimalDiscr lam T x0 xT) - b =
        Real.sqrt (optimalDiscr lam T x0 xT) by ring, Real.sq_sqrt hD, optimalDiscr_def]]
  have hid : ∀ c1 : ℝ, c1 ^ 2 + c1 * (2 * lam * T * x0 / (xT - x0) - 1) -
      lam * T * (lam * T + 1) * x0 / (xT - x0) =
      (c1 - b) ^ 2 - (b ^ 2 + lam * T * (lam * T + 1) * x0 / (xT - x0)) :=
    fun c1 ↦ by dsimp [b]; field_simp [hsub]; ring
  dsimp only; rw [hid, hexp, sub_self]

private lemma optimalC1_bounds {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) :
    (x0 < xT ∧ x0 ≠ 0 → optimalC1 lam T x0 xT < 0) ∧
    (xT < x0 ∧ xT ≠ 0 → lam * T + 1 < optimalC1 lam T x0 xT) := by
  have hsq : x0 ≠ 0 → xT ≠ 0 → 1 / 2 < Real.sqrt (optimalDiscr lam T x0 xT) := fun h0 hT0 ↦ by
    have hD : 1 / 4 < optimalDiscr lam T x0 xT := by
      rw [optimalDiscr_eq hne]
      have hx0' := lt_of_le_of_ne hx0 (Ne.symm h0); have hxT' := lt_of_le_of_ne hxT (Ne.symm hT0)
      linarith [show 0 < (lam * T) ^ 2 * x0 * xT / (xT - x0) ^ 2 by positivity]
    simpa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num] using Real.sqrt_lt_sqrt (by norm_num) hD
  refine ⟨fun ⟨hlt, hx0n⟩ ↦ ?_, fun ⟨hlt, hxTn⟩ ↦ ?_⟩
  · have hxTn : xT ≠ 0 := by linarith
    have hf : 0 < lam * T * x0 / (xT - x0) := div_pos (mul_pos (mul_pos hlam hT)
      (lt_of_le_of_ne hx0 (Ne.symm hx0n))) (sub_pos.mpr hlt)
    rw [optimalC1_def, ite_eq_right hne, ite_eq_right hx0n, ite_eq_right hxTn, ite_eq_left hlt]
    linarith [hsq hx0n hxTn]
  · have hx0n : x0 ≠ 0 := by linarith
    have hf : lam * T < -(lam * T * x0 / (xT - x0)) := by
      rw [show -(lam * T * x0 / (xT - x0)) = lam * T * (x0 / (x0 - xT)) by
        field_simp [sub_ne_zero.mpr hlt.ne', sub_ne_zero.mpr hlt.ne]; ring]
      exact lt_mul_of_one_lt_right (mul_pos hlam hT)
        ((one_lt_div (sub_pos.mpr hlt)).mpr (by linarith [lt_of_le_of_ne hxT (Ne.symm hxTn)]))
    rw [optimalC1_def, ite_eq_right hne, ite_eq_right hx0n, ite_eq_right hxTn,
      ite_eq_right (not_lt.mpr hlt.le)]
    linarith [hsq hx0n hxTn]

private lemma optimalC1_mul_sub_one_ne_zero {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) (h0 : x0 ≠ 0) (hT0 : xT ≠ 0) :
    optimalC1 lam T x0 xT * (optimalC1 lam T x0 xT - 1) ≠ 0 := by
  have hb := optimalC1_bounds hlam hT hx0 hxT hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hc1 := hb.1 ⟨hlt, h0⟩; nlinarith
  · have hc1 := hb.2 ⟨hlt, hT0⟩; nlinarith [mul_pos hlam hT]

private lemma optimalC1_symm {lam T x0 xT : ℝ} (hne : x0 ≠ xT) :
    optimalC1 lam T xT x0 = lam * T + 1 - optimalC1 lam T x0 xT := by
  by_cases h0 : x0 = 0
  · subst h0; rw [optimalC1_xT hne.symm (Ne.symm hne) rfl, optimalC1_x0 hne rfl]; ring
  by_cases hT0 : xT = 0
  · subst hT0; rw [optimalC1_x0 hne.symm rfl, optimalC1_xT hne h0 rfl]; ring
  have hs1 : xT - x0 ≠ 0 := sub_ne_zero.mpr hne.symm; have hs2 : x0 - xT ≠ 0 := sub_ne_zero.mpr hne
  have hD : optimalDiscr lam T xT x0 = optimalDiscr lam T x0 xT := by
    rw [optimalDiscr_eq hne.symm, optimalDiscr_eq hne]; field_simp [hs1, hs2]; ring
  have hlin : (1 / 2 - lam * T * xT / (x0 - xT)) + (1 / 2 - lam * T * x0 / (xT - x0)) =
      lam * T + 1 := by field_simp [hs1, hs2]; ring
  rw [optimalC1_def, optimalC1_def, ite_eq_right hne.symm, ite_eq_right hne, ite_eq_right hT0,
    ite_eq_right h0, ite_eq_right h0, ite_eq_right hT0, hD]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]; linarith
  · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le)]; linarith

private lemma optimalC2_symm {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) :
    optimalC2 lam T xT x0 = optimalC2 lam T x0 xT := by
  by_cases h0 : x0 = 0
  · subst h0; rw [optimalC2_xT hne.symm (Ne.symm hne) rfl, optimalC2_x0 hne rfl]
  by_cases hT0 : xT = 0
  · subst hT0; rw [optimalC2_x0 hne.symm rfl, optimalC2_xT hne h0 rfl]
  set c1 := optimalC1 lam T x0 xT; set c1' := optimalC1 lam T xT x0
  have hc1' : c1' = lam * T + 1 - c1 := optimalC1_symm hne
  have hc1n := optimalC1_mul_sub_one_ne_zero hlam hT hx0 hxT hne h0 hT0
  have hc1'n := optimalC1_mul_sub_one_ne_zero hlam hT hxT hx0 hne.symm hT0 h0
  have hq := optimalC1_quad_eq hlam hT (lt_of_le_of_ne hx0 (Ne.symm h0))
    (lt_of_le_of_ne hxT (Ne.symm hT0)) hne
  have hid : c1' * (c1' - 1) * x0 = xT * (c1 * (c1 - 1)) := by
    have hq' := congrArg (· * (xT - x0)) hq; rw [zero_mul] at hq'
    field_simp [sub_ne_zero.mpr hne.symm] at hq'; rw [hc1']; linarith
  rw [optimalC2_ne hne.symm hT0 h0, optimalC2_ne hne h0 hT0, div_eq_div_iff hc1'n hc1n]; linarith

private lemma optimalPath_symm {lam T x0 xT t : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) :
    optimalPath lam T xT x0 (T - t) = optimalPath lam T x0 xT t := by
  by_cases heq : x0 = xT
  · simp [optimalPath_def, heq]
  · rw [optimalPath_def, optimalPath_def, ite_eq_right (Ne.symm heq), ite_eq_right heq,
      parabolaPath_def, parabolaPath_def, optimalC1_symm heq, optimalC2_symm hlam hT hx0 hxT heq]
    ring

private lemma optimalKappa_symm {lam T x0 xT t : ℝ} (hne : x0 ≠ xT)
    (hu : lam * t - optimalC1 lam T x0 xT ≠ 0) (hz : 0 < adjointZ lam (optimalC1 lam T x0 xT) t) :
    optimalKappa lam T xT x0 (T - t) = -optimalKappa lam T x0 xT t := by
  have hu1 := adjointZ_add_one_ne_zero hu hz
  rw [optimalKappa_def, optimalKappa_def, ite_eq_right hne.symm, ite_eq_right hne,
    adjointKappa_def, adjointKappa_def, adjointZ_def, adjointZ_def, optimalC1_symm hne,
    ← Real.log_inv]
  congr 1; set u : ℝ := lam * t - optimalC1 lam T x0 xT
  have hden : lam * (T - t) - (lam * T + 1 - optimalC1 lam T x0 xT) = -(u + 1) := by dsimp [u]; ring
  have hu1' : -(u + 1) ≠ 0 := neg_ne_zero.mpr hu1
  have hu1'' : 1 + u ≠ 0 := fun h ↦ hu1 (by linarith)
  change 1 / (lam * (T - t) - (lam * T + 1 - optimalC1 lam T x0 xT)) + 1 = (1 / u + 1)⁻¹
  rw [hden]; field_simp [hu, hu1, hu1', hu1'']; ring

private lemma optimal_u_z_pos_of_mem_Icc {lam T x0 xT t : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) (ht : t ∈ Set.Icc 0 T)
    (h0t : t = 0 → x0 ≠ 0) (hTt : t = T → xT ≠ 0) :
    lam * t - optimalC1 lam T x0 xT ≠ 0 ∧ 0 < adjointZ lam (optimalC1 lam T x0 xT) t := by
  have hb := optimalC1_bounds hlam hT hx0 hxT hne
  by_cases h0 : x0 = 0
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ h0t h.symm h0
    rw [adjointZ_def, optimalC1_x0 hne h0, sub_zero]; exact ⟨(mul_pos hlam ht0).ne', by positivity⟩
  by_cases hT0 : xT = 0
  · have htT : t < T := lt_of_le_of_ne ht.2 fun h ↦ hTt h hT0
    rw [optimalC1_xT hne h0 hT0, adjointZ_def]
    have h1 : lam * t - (lam * T + 1) ≠ 0 := by nlinarith [hlam, htT]
    have h2 : 0 < lam * (T - t) := mul_pos hlam (sub_pos.mpr htT)
    rw [show 1 / (lam * t - (lam * T + 1)) + 1 = (lam * (T - t)) / (lam * (T - t) + 1) by
      field_simp [h1, (by positivity : lam * (T - t) + 1 ≠ 0)]; ring]
    exact ⟨h1, div_pos h2 (by positivity)⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hu : 0 < lam * t - optimalC1 lam T x0 xT := by nlinarith [hlam, ht.1, hb.1 ⟨hlt, h0⟩]
    exact ⟨hu.ne', by rw [adjointZ_def]; positivity⟩
  · have hu : lam * t - optimalC1 lam T x0 xT < -1 := by nlinarith [hlam, ht.2, hb.2 ⟨hlt, hT0⟩]
    have hne0 : lam * t - optimalC1 lam T x0 xT ≠ 0 := by linarith
    rw [adjointZ_eq hne0]; exact ⟨hne0, div_pos_of_neg_of_neg (by linarith) (by linarith)⟩

/-- Exact initial value `optimalPath lam T x0 xT 0 = x0`. -/
theorem optimalPath_zero {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) : optimalPath lam T x0 xT 0 = x0 := by
  rw [optimalPath_def]; split_ifs with heq
  · rfl
  · rw [parabolaPath_def, mul_zero, zero_sub]
    by_cases h0 : x0 = 0
    · rw [optimalC1_x0 heq h0]; simp [h0]
    by_cases hT0 : xT = 0
    · rw [optimalC1_xT heq h0 hT0, optimalC2_xT heq h0 hT0]
      have hden : lam * T * (lam * T + 1) ≠ 0 := by positivity
      field_simp [hden]; ring
    · have hc1n := optimalC1_mul_sub_one_ne_zero hlam hT hx0 hxT heq h0 hT0
      rw [optimalC2_ne heq h0 hT0, show -optimalC1 lam T x0 xT * (-optimalC1 lam T x0 xT + 1) =
        optimalC1 lam T x0 xT * (optimalC1 lam T x0 xT - 1) by ring, mul_div_cancel₀ _ hc1n]

/-- Exact terminal value `optimalPath lam T x0 xT T = xT`. -/
theorem optimalPath_T {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) : optimalPath lam T x0 xT T = xT := by
  simpa [sub_self] using (optimalPath_symm hlam hT hxT hx0 (t := 0)).trans
    (optimalPath_zero hlam hT hxT hx0)

private lemma optimalC2_pos {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) : 0 < optimalC2 lam T x0 xT := by
  have hb := optimalC1_bounds hlam hT hx0 hxT hne
  by_cases h0 : x0 = 0
  · rw [optimalC2_x0 hne h0]; exact div_pos (lt_of_le_of_ne hxT (h0 ▸ hne)) (by positivity)
  by_cases hT0 : xT = 0
  · rw [optimalC2_xT hne h0 hT0]; exact div_pos (lt_of_le_of_ne hx0 (Ne.symm h0)) (by positivity)
  rw [optimalC2_ne hne h0 hT0]; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hc1 := hb.1 ⟨hlt, h0⟩
    exact div_pos (lt_of_le_of_ne hx0 (Ne.symm h0)) (mul_pos_of_neg_of_neg hc1 (by linarith))
  · have hc1 := hb.2 ⟨hlt, hT0⟩; have : 1 < optimalC1 lam T x0 xT := by nlinarith [mul_pos hlam hT]
    exact div_pos (lt_of_le_of_ne hx0 (Ne.symm h0)) (mul_pos (by linarith) (by linarith))

private lemma optimalPath_mem_Icc_of_lt {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hxT : xT ∈ Set.Icc (0 : ℝ) 1) (hlt : x0 < xT) :
    ∀ t ∈ Set.Icc 0 T, optimalPath lam T x0 xT t ∈ Set.Icc (0 : ℝ) 1 := by
  have hc2 := optimalC2_pos hlam hT hx0.1 hxT.1 hlt.ne
  have hc1 : optimalC1 lam T x0 xT ≤ 0 := by
    by_cases h0 : x0 = 0
    · rw [optimalC1_x0 hlt.ne h0]
    · exact ((optimalC1_bounds hlam hT hx0.1 hxT.1 hlt.ne).1 ⟨hlt, h0⟩).le
  have hf : optimalPath lam T x0 xT = fun s ↦
      (lam * s - optimalC1 lam T x0 xT) * (lam * s - optimalC1 lam T x0 xT + 1) *
        optimalC2 lam T x0 xT := by
    ext s; rw [optimalPath_def, ite_eq_right hlt.ne, parabolaPath_def]
  have hm : MonotoneOn (optimalPath lam T x0 xT) (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (by rw [hf]; fun_prop)
      (by rw [hf]; fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [show optimalPath lam T x0 xT = parabolaPath lam (optimalC1 lam T x0 xT)
      (optimalC2 lam T x0 xT) by ext r; rw [optimalPath_def, ite_eq_right hlt.ne],
      (parabolaPath_hasDerivAt lam _ _ s).deriv]
    have : 0 ≤ lam * s - optimalC1 lam T x0 xT := by nlinarith [hlam, hs.1]
    positivity
  intro t ht; exact ⟨hx0.1.trans ((optimalPath_zero hlam hT hx0.1 hxT.1).symm.trans_le
    (hm ⟨le_rfl, hT.le⟩ ht ht.1)), (hm ht ⟨hT.le, le_rfl⟩ ht.2).trans
    ((optimalPath_T hlam hT hx0.1 hxT.1).le.trans hxT.2)⟩

/-- `[0, 1]`-admissibility of `optimalPath` on `[0, T]`. -/
theorem optimalPath_mem_Icc {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hxT : xT ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ∈ Set.Icc 0 T, optimalPath lam T x0 xT t ∈ Set.Icc (0 : ℝ) 1 := by
  intro t ht; rcases lt_trichotomy x0 xT with hlt | rfl | hgt
  · exact optimalPath_mem_Icc_of_lt hlam hT hx0 hxT hlt t ht
  · simpa [optimalPath_def] using hx0
  · rw [← optimalPath_symm hlam hT hx0.1 hxT.1]
    exact optimalPath_mem_Icc_of_lt hlam hT hxT hx0 hgt (T - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `optimalPath` on `ℝ`. -/
theorem optimalPath_contDiff (lam T x0 xT : ℝ) : ContDiff ℝ ⊤ (optimalPath lam T x0 xT) := by
  by_cases heq : x0 = xT
  · rw [show optimalPath lam T x0 xT = fun _ ↦ x0 by ext s; simp [optimalPath_def, heq]]
    exact contDiff_const
  · rw [show optimalPath lam T x0 xT = fun s ↦
      (lam * s - optimalC1 lam T x0 xT) * (lam * s - optimalC1 lam T x0 xT + 1) *
        optimalC2 lam T x0 xT by ext s; rw [optimalPath_def, ite_eq_right heq, parabolaPath_def]]
    fun_prop

/-- `optimalPath` and `optimalKappa` satisfy the Hamiltonian ODE system on `(0, T)`. -/
theorem optimalPath_ode {lam T x0 xT t : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (ht : t ∈ Set.Ioo 0 T) :
    deriv (optimalPath lam T x0 xT) t =
      lam * optimalPath lam T x0 xT t *
        (Real.exp (optimalKappa lam T x0 xT t) - Real.exp (-optimalKappa lam T x0 xT t)) ∧
    deriv (optimalKappa lam T x0 xT) t =
      -lam * (Real.exp (optimalKappa lam T x0 xT t) +
        Real.exp (-optimalKappa lam T x0 xT t) - 2) := by
  by_cases heq : x0 = xT
  · have h1 : optimalPath lam T x0 xT = fun _ ↦ x0 := by ext s; simp [optimalPath_def, heq]
    have h2 : optimalKappa lam T x0 xT = fun _ ↦ 0 := by ext s; simp [optimalKappa_def, heq]
    rw [h1, h2]; exact constPath_ode lam x0 t
  · obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hx0 hxT heq (Set.Ioo_subset_Icc_self ht)
      (fun h ↦ absurd h ht.1.ne') (fun h ↦ absurd h ht.2.ne)
    have h1 : optimalPath lam T x0 xT =
        parabolaPath lam (optimalC1 lam T x0 xT) (optimalC2 lam T x0 xT) := by
      ext s; simp [optimalPath_def, heq]
    have h2 : optimalKappa lam T x0 xT = adjointKappa lam (optimalC1 lam T x0 xT) := by
      ext s; simp [optimalKappa_def, heq]
    rw [h1, h2]; exact ⟨parabolaPath_ode hu hz, adjointKappa_ode hu hz⟩

private lemma optimalPath_pos_Ioo {lam T x0 xT t : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) (ht : t ∈ Set.Ioo 0 T) :
    0 < optimalPath lam T x0 xT t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc2 := optimalC2_pos hlam hT hx0 hxT hne
    have hc1 : optimalC1 lam T x0 xT ≤ 0 := by
      by_cases h0 : x0 = 0
      · rw [optimalC1_x0 hne h0]
      · exact ((optimalC1_bounds hlam hT hx0 hxT hne).1 ⟨hlt, h0⟩).le
    have hu : 0 < lam * t - optimalC1 lam T x0 xT := by nlinarith [hlam, ht.1]
    rw [optimalPath_def, ite_eq_right hne, parabolaPath_def]
    exact mul_pos (mul_pos hu (by linarith)) hc2
  · rw [← optimalPath_symm hlam hT hx0 hxT]; have hc2 := optimalC2_pos hlam hT hxT hx0 hne.symm
    have hc1 : optimalC1 lam T xT x0 ≤ 0 := by
      by_cases hT0 : xT = 0
      · rw [optimalC1_x0 hne.symm hT0]
      · exact ((optimalC1_bounds hlam hT hxT hx0 hne.symm).1 ⟨hgt, hT0⟩).le
    have hu : 0 < lam * (T - t) - optimalC1 lam T xT x0 := by nlinarith [hlam, ht.2]
    rw [optimalPath_def, ite_eq_right hne.symm, parabolaPath_def]
    exact mul_pos (mul_pos hu (by linarith)) hc2

private lemma optimalKappa_contDiffAt {lam T x0 xT t : ℝ} (hne : x0 ≠ xT)
    (hu : lam * t - optimalC1 lam T x0 xT ≠ 0) (hz : 0 < adjointZ lam (optimalC1 lam T x0 xT) t) :
    ContDiffAt ℝ 1 (optimalKappa lam T x0 xT) t := by
  rw [show optimalKappa lam T x0 xT =
    fun s ↦ Real.log (1 / (lam * s - optimalC1 lam T x0 xT) + 1) by
      ext s; rw [optimalKappa_def, ite_eq_right hne, adjointKappa_def, adjointZ_def]]
  exact (((contDiffAt_const (c := (1 : ℝ))).div (((contDiffAt_const (c := lam)).mul
    contDiffAt_id).sub (contDiffAt_const (c := optimalC1 lam T x0 xT))) hu).add
    (contDiffAt_const (c := (1 : ℝ)))).log hz.ne'

private lemma ofReal_integral_le_lintegral_ofReal' {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  calc ENNReal.ofReal (∫ x, f x ∂μ)
      ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) := ENNReal.ofReal_le_ofReal
        (integral_mono hf (hf.sup (integrable_zero _ _ _)) fun _ ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ := ofReal_integral_eq_lintegral_ofReal
        (hf.sup (integrable_zero _ _ _)) (ae_of_all _ fun _ ↦ le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        congr with x; by_cases hx : 0 ≤ f x
        · rw [max_eq_left hx]
        · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

private lemma calib_Ioc_integral {lam T x0 xT a b : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    {η : ℝ → ℝ} (hAC : AbsolutelyContinuousOnInterval η a b) :
    IntegrableOn (fun t ↦ optimalKappa lam T x0 xT t * deriv η t -
      hamiltonian lam (η t) (optimalKappa lam T x0 xT t)) (Set.Ioc a b) volume ∧
    optimalKappa lam T x0 xT b * η b - optimalKappa lam T x0 xT a * η a =
      ∫ t in Set.Ioc a b, (optimalKappa lam T x0 xT t * deriv η t -
        hamiltonian lam (η t) (optimalKappa lam T x0 xT t)) ∧
    ENNReal.ofReal (optimalKappa lam T x0 xT b * η b - optimalKappa lam T x0 xT a * η a) ≤
      ∫⁻ t in Set.Ioc a b, lagrangian lam (η t) (deriv η t) := by
  set κ := optimalKappa lam T x0 xT
  have hCont_κ : ContDiffOn ℝ 1 κ (uIcc a b) := by
    rw [uIcc_of_le hab]; intro t ht
    obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hx0 hxT hne
      ⟨(ha.trans_le ht.1).le, (ht.2.trans_lt hb).le⟩
      (fun h ↦ absurd h (ha.trans_le ht.1).ne') (fun h ↦ absurd h (ht.2.trans_lt hb).ne)
    exact (optimalKappa_contDiffAt hne hu hz).contDiffWithinAt
  have hAC_κ : AbsolutelyContinuousOnInterval κ a b := hCont_κ.absolutelyContinuousOnInterval
  have hder_eq : ∀ t ∈ Set.Ioo a b, deriv κ t * η t + κ t * deriv η t =
      κ t * deriv η t - hamiltonian lam (η t) (κ t) := fun t ht ↦ by
    have hode := (optimalPath_ode hlam hT hx0 hxT ⟨ha.trans ht.1, ht.2.trans hb⟩).2
    dsimp [κ] at hode ⊢; rw [hode, hamiltonian_def]; ring
  have hint1 : IntegrableOn (fun t ↦ deriv κ t * η t + κ t * deriv η t) (Set.Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hAC_κ.intervalIntegrable_deriv.mul_continuousOn hAC.continuousOn).add
      (hAC.intervalIntegrable_deriv.continuousOn_mul hAC_κ.continuousOn)
  have hint2 : IntegrableOn (fun t ↦ κ t * deriv η t - hamiltonian lam (η t) (κ t))
      (Set.Ioc a b) volume := by
    refine hint1.congr_fun_ae ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo hder_eq
  have hint_eq : κ b * η b - κ a * η a =
      ∫ t in Set.Ioc a b, (κ t * deriv η t - hamiltonian lam (η t) (κ t)) := by
    rw [← hAC_κ.integral_deriv_mul_eq_sub hAC, intervalIntegral.integral_of_le hab,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hder_eq
  refine ⟨hint2, hint_eq, ?_⟩
  rw [hint_eq]
  refine (ofReal_integral_le_lintegral_ofReal' hint2).trans (lintegral_mono fun t ↦ ?_)
  rw [lagrangian_def]
  exact le_iSup (fun k ↦ ENNReal.ofReal (k * deriv η t - hamiltonian lam (η t) k)) (κ t)

private lemma log_one_div_add_one_mul_le_two_lintegral {lam T a b : ℝ} (hlam : 0 < lam)
    (hT : 0 < T) {η : ℝ → ℝ} (hfin : rateFunctional lam T η ≠ ∞)
    (hprop : AbsolutelyContinuousOnInterval η 0 T ∧ ∀ r ∈ Set.Icc 0 T, η r ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hvan : η a = 0 ∨ η b = 0)
    (hexp : Real.exp 2 ≤ 1 / (lam * (b - a)) + 1) :
    Real.log (1 / (lam * (b - a)) + 1) * (if η a = 0 then η b else η a) ≤
      2 * (∫⁻ r in Set.Ioc a b, lagrangian lam (η r) (deriv η r)).toReal := by
  classical
  set c : ℝ := b - a; have hc : 0 < c := sub_pos.mpr hab
  set κ : ℝ := Real.log (1 / (lam * c) + 1)
  have hκ2 : 2 ≤ κ := (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hexp)
  have hκp : 0 < κ := by linarith
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩
    (hprop.1.continuousOn.mono (by rw [uIcc_of_le hT.le]; exact Set.Icc_subset_Icc ha hb))
  have hηr₀ : 0 ≤ η r₀ := (hprop.2 r₀ ⟨ha.trans hr₀.1, hr₀.2.trans hb⟩).1
  have hfin_Ioc : ∫⁻ r in Set.Ioc a b, lagrangian lam (η r) (deriv η r) ≠ ∞ := by
    have hr := hfin; rw [rateFunctional_def, ite_eq_left hprop] at hr
    exact ne_top_of_le_ne_top hr (lintegral_mono_set (Set.Ioc_subset_Ioc ha hb))
  have hH : 0 ≤ hamiltonian lam 1 κ := hamiltonian_nonneg hlam.le zero_le_one κ
  let e : ℝ := if η a = 0 then a else b
  have he_mem : e ∈ Set.Icc a b := by
    dsimp [e]; split_ifs <;> [exact ⟨le_rfl, hab.le⟩; exact ⟨hab.le, le_rfl⟩]
  have hηe : η e = 0 := by
    dsimp [e]; split_ifs with h
    · exact h
    · exact hvan.resolve_left h
  have hle_max : (if η a = 0 then η b else η a) ≤ η r₀ := by
    split_ifs <;> [exact hmax ⟨hab.le, le_rfl⟩; exact hmax ⟨le_rfl, hab.le⟩]
  set u := min e r₀; set v := max e r₀
  have huv : |η v - η u| = η r₀ := by
    rcases le_total e r₀ with h | h <;> simp [u, v, h, hηe, abs_of_nonneg hηr₀]
  have hof := (rateFunctional_abs_sub_mul_le hlam.le hT.le hηr₀ hfin
    (ha.trans (le_min he_mem.1 hr₀.1)) min_le_max ((max_le he_mem.2 hr₀.2).trans hb)
    (fun r hr ↦ hmax ⟨(le_min he_mem.1 hr₀.1).trans hr.1,
      hr.2.trans (max_le he_mem.2 hr₀.2)⟩) hκp.le).trans (add_le_add
    (lintegral_mono_set (Set.Ioc_subset_Ioc (le_min he_mem.1 hr₀.1) (max_le he_mem.2 hr₀.2)))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (show max e r₀ - min e r₀ ≤ c by
        change max e r₀ - min e r₀ ≤ b - a
        linarith [le_min he_mem.1 hr₀.1, max_le he_mem.2 hr₀.2, he_mem.1, he_mem.2, hr₀.1, hr₀.2])
      (mul_nonneg hηr₀ hH))))
  rw [huv, ← ENNReal.ofReal_toReal hfin_Ioc, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hηr₀ hH) hc.le), ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hηr₀ hH) hc.le))] at hof
  have h1 : hamiltonian lam 1 κ * c ≤ 1 := by
    have hz : 0 < 1 / (lam * c) + 1 := by positivity
    rw [hamiltonian_def, mul_one, Real.exp_neg, Real.exp_log hz]
    have hc1 : 1 + lam * c ≠ 0 := by positivity
    rw [show lam * (1 / (lam * c) + 1 + (1 / (lam * c) + 1)⁻¹ - 2) * c =
      1 - (lam * c) / (1 + lam * c) by field_simp [hlam.ne', hc.ne', hc1]; ring]
    linarith [show 0 ≤ (lam * c) / (1 + lam * c) by positivity]
  nlinarith [hηr₀, hκ2, mul_le_mul_of_nonneg_left hle_max hκp.le]

private lemma rateFunctional_rev_le {lam T : ℝ} (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hfin : rateFunctional lam T η ≠ ∞) :
    rateFunctional lam T (fun t ↦ η (T - t)) = rateFunctional lam T η := by
  classical
  have hprop := rateFunctional_ne_top_elim hfin; let η' : ℝ → ℝ := fun t ↦ η (T - t)
  have hmem' : ∀ t ∈ Set.Icc 0 T, η' t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht ↦ hprop.2 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hAC' : AbsolutelyContinuousOnInterval η' 0 T := by
    have hf : IntervalIntegrable (fun s ↦ -deriv η (T - s)) volume 0 T := by
      have h1 := (hprop.1.intervalIntegrable_deriv.comp_sub_left T).symm.neg
      rwa [sub_self, sub_zero] at h1
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ η T) 0 T :=
      (contDiffOn_const (c := η T)).absolutelyContinuousOnInterval
    have hi : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in 0..t, -deriv η (T - s)) 0 T :=
      hf.absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    refine (AbsolutelyContinuousOnInterval.add hc hi).congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hsub : uIcc (T - t) T ⊆ uIcc 0 T := by
      rw [uIcc_of_le (by linarith [ht.1] : T - t ≤ T), uIcc_of_le hT]
      exact Set.Icc_subset_Icc (by linarith [ht.2]) le_rfl
    have heq : ∫ s in 0..t, -deriv η (T - s) = η (T - t) - η T := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (deriv η) T,
        sub_zero, (hprop.1.mono hsub).integral_deriv_eq_sub]; ring
    dsimp [η']; linarith
  rw [rateFunctional_def, rateFunctional_def, ite_eq_left ⟨hAC', hmem'⟩, ite_eq_left hprop,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T →
      lagrangian lam (η' t) (deriv η' t) = lagrangian lam (η (T - t)) (deriv η (T - t)) := by
    filter_upwards [(volume.measurePreserving_sub_left T).quasiMeasurePreserving.ae
      hprop.1.ae_differentiableAt] with t hdiff ht
    have hs := hdiff (by rw [uIcc_of_le hT]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hder : deriv η' t = -deriv η (T - t) := by
      change deriv (η ∘ fun s ↦ T - s) t = -deriv η (T - t)
      simpa only [mul_neg_one] using (hs.hasDerivAt.comp t ((hasDerivAt_id t).const_sub T)).deriv
    rw [hder, lagrangian_neg_vel]
  rw [setLIntegral_congr_fun_ae measurableSet_Ioo hae]
  let e : ℝ ≃ᵐ ℝ := ⟨⟨fun t ↦ T - t, fun t ↦ T - t, sub_sub_cancel T, sub_sub_cancel T⟩,
    measurable_const.sub measurable_id, measurable_const.sub measurable_id⟩
  have hpre : (e ⁻¹' Set.Ioo 0 T) = Set.Ioo 0 T := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    change (0 < T - t ∧ T - t < T) ↔ (0 < t ∧ t < T)
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  calc ∫⁻ t in Set.Ioo 0 T, lagrangian lam (η (T - t)) (deriv η (T - t))
      = ∫⁻ t in e ⁻¹' Set.Ioo 0 T, lagrangian lam (η (e t)) (deriv η (e t)) := by rw [hpre]; rfl
    _ = ∫⁻ s in Set.Ioo 0 T, lagrangian lam (η s) (deriv η s) :=
        (volume.measurePreserving_sub_left T).setLIntegral_comp_preimage_emb e.measurableEmbedding
          (fun s ↦ lagrangian lam (η s) _) _

private lemma boundary_limit_left {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT)
    {η : ℝ → ℝ} (hfin : rateFunctional lam T η ≠ ∞) (hη0 : η 0 = x0) :
    Tendsto (fun a ↦ optimalKappa lam T x0 xT a * η a) (𝓝[>] 0)
      (𝓝 (if x0 = 0 then 0 else optimalKappa lam T x0 xT 0 * x0)) := by
  classical
  have hprop := rateFunctional_ne_top_elim hfin
  by_cases h0 : x0 = 0
  · rw [ite_eq_left h0]
    have hκ_eq : ∀ a, optimalKappa lam T x0 xT a = Real.log (1 / (lam * a) + 1) := fun a ↦ by
      rw [optimalKappa_def, ite_eq_right hne, adjointKappa_def, adjointZ_def,
        optimalC1_x0 hne h0, sub_zero]
    have htend_int : Tendsto (fun a : ℝ ↦ ∫⁻ r in Set.Ioc 0 a, lagrangian lam (η r) (deriv η r))
        (𝓝[>] 0) (𝓝 0) := by
      have hfin' : ∫⁻ r in Set.Ioc 0 T, lagrangian lam (η r) (deriv η r) ≠ ∞ := by
        rw [rateFunctional_def, ite_eq_left hprop] at hfin; exact hfin
      have hm : Tendsto ((volume.restrict (Set.Ioc 0 T)) ∘ Set.Ioc 0) (𝓝[>] 0) (𝓝 0) := by
        rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 from ENNReal.ofReal_zero.symm]
        refine (ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hT] with a ha
        rw [Function.comp_apply, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ha.2.le), Real.volume_Ioc, sub_zero]; rfl
      refine (tendsto_setLIntegral_zero hfin' hm).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with a ha
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ha.2.le)]
    have htend_r : Tendsto (fun a : ℝ ↦
        2 * (∫⁻ r in Set.Ioc 0 a, lagrangian lam (η r) (deriv η r)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_int)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_r ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hT] with a ha
      rw [hκ_eq]; have : 0 < 1 / (lam * a) := div_pos one_pos (mul_pos hlam ha.1)
      exact mul_nonneg (Real.log_nonneg (by linarith)) (hprop.2 a ⟨ha.1.le, ha.2.le⟩).1
    · filter_upwards [Filter.inter_mem (Ioo_mem_nhdsGT hT)
        (Ioo_mem_nhdsGT (by positivity : 0 < 1 / (lam * Real.exp 2)))] with a ⟨ha, ha2⟩
      have hexp : Real.exp 2 < 1 / (lam * a) := (lt_div_iff₀ (mul_pos hlam ha.1)).mpr
        (by rw [show Real.exp 2 * (lam * a) = a * (lam * Real.exp 2) by ring]
            exact (lt_div_iff₀ (mul_pos hlam (Real.exp_pos 2))).mp ha2.2)
      have hbd := log_one_div_add_one_mul_le_two_lintegral hlam hT hfin hprop le_rfl ha.1 ha.2.le
        (Or.inl (hη0.trans h0)) (by simp only [sub_zero]; linarith)
      rw [hκ_eq]; simpa [hη0, h0] using hbd
  · rw [ite_eq_right h0]
    obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hx0 hxT hne ⟨le_rfl, hT.le⟩
      (fun _ ↦ h0) (fun h ↦ absurd h.symm hT.ne')
    have hη_c : ContinuousOn η (Set.Icc 0 T) := by
      simpa [uIcc_of_le hT.le] using hprop.1.continuousOn
    have hη_gt : Tendsto η (𝓝[>] 0) (𝓝 x0) := by
      rw [← hη0]; exact (hη_c 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hT) Set.Ioo_subset_Icc_self)))
    exact (((optimalKappa_contDiffAt hne hu hz).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds).mul hη_gt

private lemma right_lim_of_left {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) {f g : ℝ → ℝ}
    (hlim : Tendsto (fun t ↦ optimalKappa lam T xT x0 t * f t) (𝓝[>] 0)
      (𝓝 (if xT = 0 then 0 else optimalKappa lam T xT x0 0 * xT)))
    (hfg : ∀ t ∈ Set.Ioo 0 T, g t = f (T - t)) :
    Tendsto (fun t ↦ optimalKappa lam T x0 xT t * g t) (𝓝[<] T)
      (𝓝 (if xT = 0 then 0 else optimalKappa lam T x0 xT T * xT)) := by
  have hsub : Tendsto (fun b : ℝ ↦ T - b) (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto (fun b : ℝ ↦ T - b) (𝓝 T) (𝓝 0) by
      simpa using (tendsto_const_nhds (x := T)).sub
        (tendsto_id : Tendsto id (𝓝 T) (𝓝 T))).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hb ↦ sub_pos.mpr hb⟩
  have hrev := (hlim.comp hsub).neg
  have heq : -(if xT = 0 then (0 : ℝ) else optimalKappa lam T xT x0 0 * xT) =
      if xT = 0 then 0 else optimalKappa lam T x0 xT T * xT := by
    by_cases hT0 : xT = 0
    · simp [hT0]
    · obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hxT hx0 hne.symm ⟨le_rfl, hT.le⟩
        (fun _ ↦ hT0) (fun h ↦ absurd h.symm hT.ne')
      have hk := optimalKappa_symm hne.symm hu hz (t := 0); rw [sub_zero] at hk
      rw [ite_eq_right hT0, ite_eq_right hT0, hk]; ring
  rw [heq] at hrev; refine hrev.congr' ?_; filter_upwards [Ioo_mem_nhdsLT hT] with b hb
  obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hxT hx0 hne.symm (t := T - b)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (fun _ ↦ by linarith [hb.2]) (fun _ ↦ by linarith [hb.1])
  have hk := optimalKappa_symm hne.symm hu hz (t := T - b)
  rw [sub_sub_cancel] at hk; dsimp only [Function.comp_apply]; rw [hk, hfg b hb]; ring

private lemma optimalAction_eq_sub {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hne : x0 ≠ xT) :
    optimalAction lam T x0 xT = (if xT = 0 then 0 else optimalKappa lam T x0 xT T * xT) -
      (if x0 = 0 then 0 else optimalKappa lam T x0 xT 0 * x0) := by
  rw [optimalAction_def, ite_eq_right hne]
  by_cases h0 : x0 = 0
  · have hT0 : xT ≠ 0 := fun h ↦ hne (h0.trans h.symm)
    rw [ite_eq_left h0, ite_eq_right hT0, ite_eq_left h0, optimalKappa_def, ite_eq_right hne,
      optimalC1_x0 hne h0, adjointKappa_def, adjointZ_def, sub_zero, sub_zero, mul_comm]
  by_cases hT0 : xT = 0
  · have hid : 1 / -(lam * T + 1) + 1 = (1 / (lam * T) + 1)⁻¹ := by
      have h1 : lam * T ≠ 0 := (mul_pos hlam hT).ne'; have h2 : lam * T + 1 ≠ 0 := by positivity
      have h3 : -(lam * T + 1) ≠ 0 := neg_ne_zero.mpr h2; field_simp [h1, h2, h3]; ring
    rw [ite_eq_right h0, ite_eq_left hT0, ite_eq_left hT0, ite_eq_right h0, optimalKappa_def,
      ite_eq_right hne, adjointKappa_def, adjointZ_def, optimalC1_xT hne h0 hT0, mul_zero,
      zero_sub, zero_sub, hid, Real.log_inv]; ring
  · rw [ite_eq_right h0, ite_eq_right hT0, ite_eq_right hT0, ite_eq_right h0]

private def seqA (T : ℝ) (n : ℕ) : ℝ := T / (n + 3 : ℝ)
private def seqB (T : ℝ) (n : ℕ) : ℝ := T - T / (n + 3 : ℝ)

private lemma seq_bounds {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < seqA T n ∧ seqA T n < seqB T n ∧ seqB T n < T := by
  have ha : 0 < seqA T n := by dsimp [seqA]; positivity
  refine ⟨ha, ?_, sub_lt_self T ha⟩
  dsimp [seqA, seqB]; rw [lt_sub_iff_add_lt, ← two_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

private lemma seq_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (seqA T) atTop (𝓝[>] 0) ∧ Tendsto (seqB T) atTop (𝓝[<] T) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds.div_atTop hadd :
      Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 3)) atTop (𝓝 0)),
      Eventually.of_forall fun n ↦ (seq_bounds hT n).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto (fun n : ℕ ↦ T - T / ((n : ℝ) + 3)) atTop (𝓝 T) by
      simpa using (tendsto_const_nhds (x := T)).sub (tendsto_const_nhds.div_atTop hadd)),
      Eventually.of_forall fun n ↦ (seq_bounds hT n).2.2⟩⟩

private lemma optimalPath_lim_left {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : 0 ≤ x0) (hxT : 0 ≤ xT) (hne : x0 ≠ xT) :
    Tendsto (fun t ↦ optimalKappa lam T x0 xT t * optimalPath lam T x0 xT t) (𝓝[>] 0)
      (𝓝 (if x0 = 0 then 0 else optimalKappa lam T x0 xT 0 * x0)) := by
  by_cases h0 : x0 = 0
  · rw [ite_eq_left h0]
    have hbd : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt (lam * u + (lam * u) ^ 2) * (lam * u + 1) *
        optimalC2 lam T x0 xT) (𝓝[>] 0) (𝓝 0) :=
      (show Tendsto (fun u : ℝ ↦ 2 * Real.sqrt (lam * u + (lam * u) ^ 2) * (lam * u + 1) *
          optimalC2 lam T x0 xT) (𝓝 0) (𝓝 0) by
        simpa using (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.sqrt (lam * u + (lam * u) ^ 2) *
          (lam * u + 1) * optimalC2 lam T x0 xT).continuousAt (x := (0 : ℝ)) |>.tendsto).mono_left
        nhdsWithin_le_nhds
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_).congr
        fun t ↦ by rw [optimalKappa_def, optimalPath_def, ite_eq_right hne, ite_eq_right hne,
      adjointKappa_def, adjointZ_def, parabolaPath_def, optimalC1_x0 hne h0, sub_zero]
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have : 0 < 1 / (lam * u) := div_pos one_pos (mul_pos hlam hu)
      exact mul_nonneg (Real.log_nonneg (by linarith))
        (mul_nonneg (by positivity) (optimalC2_pos hlam hT hx0 hxT hne).le)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have hlu : 0 < lam * u := mul_pos hlam hu
      have hy : 1 ≤ 1 / (lam * u) + 1 := by linarith [div_pos one_pos hlu]
      have hlog : Real.log (1 / (lam * u) + 1) ≤ 2 * Real.sqrt (1 / (lam * u) + 1) := by
        have hs : 0 < Real.sqrt (1 / (lam * u) + 1) := Real.sqrt_pos.mpr (by linarith)
        have h1 : Real.log (1 / (lam * u) + 1) = 2 * Real.log (Real.sqrt (1 / (lam * u) + 1)) := by
          calc Real.log (1 / (lam * u) + 1) = Real.log (Real.sqrt (1 / (lam * u) + 1) ^ 2) := by
                rw [Real.sq_sqrt (by linarith)]
            _ = 2 * Real.log (Real.sqrt (1 / (lam * u) + 1)) := by rw [Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hs]
      have hrt :
          (lam * u) * Real.sqrt (1 / (lam * u) + 1) = Real.sqrt (lam * u + (lam * u) ^ 2) := by
        conv_lhs => arg 1; rw [← Real.sqrt_sq hlu.le]
        rw [← Real.sqrt_mul (sq_nonneg _), show (lam * u) ^ 2 * (1 / (lam * u) + 1) =
          lam * u + (lam * u) ^ 2 by field_simp [hlu.ne']]
      have hc2 := (optimalC2_pos hlam hT hx0 hxT hne).le
      calc Real.log (1 / (lam * u) + 1) * (lam * u * (lam * u + 1) * optimalC2 lam T x0 xT)
          ≤ 2 * Real.sqrt (1 / (lam * u) + 1) * (lam * u * (lam * u + 1) * optimalC2 lam T x0 xT) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = 2 * ((lam * u) * Real.sqrt (1 / (lam * u) + 1)) * (lam * u + 1) *
              optimalC2 lam T x0 xT := by ring
        _ = _ := by rw [hrt]
  · rw [ite_eq_right h0]
    obtain ⟨hu, hz⟩ := optimal_u_z_pos_of_mem_Icc hlam hT hx0 hxT hne ⟨le_rfl, hT.le⟩
      (fun _ ↦ h0) (fun h ↦ absurd h.symm hT.ne')
    have hm := (((optimalKappa_contDiffAt hne hu hz).continuousAt.fun_mul
      (optimalPath_contDiff lam T x0 xT).continuous.continuousAt).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [optimalPath_zero hlam hT hx0 hxT] at hm

/-- Exact action formula
`rateFunctional lam T (optimalPath lam T x0 xT) = ENNReal.ofReal (optimalAction ...)`. -/
theorem rateFunctional_optimalPath_eq {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hxT : xT ∈ Set.Icc (0 : ℝ) 1) :
    rateFunctional lam T (optimalPath lam T x0 xT) =
      ENNReal.ofReal (optimalAction lam T x0 xT) := by
  classical
  set γ := optimalPath lam T x0 xT
  have hAC : AbsolutelyContinuousOnInterval γ 0 T :=
    (((optimalPath_contDiff lam T x0 xT).of_le le_top).contDiffOn).absolutelyContinuousOnInterval
  rw [rateFunctional_def, ite_eq_left ⟨hAC, optimalPath_mem_Icc hlam hT hx0 hxT⟩]
  by_cases heq : x0 = xT
  · subst heq; have hconst : γ = fun _ ↦ x0 := by ext t; simp [γ, optimalPath_def]
    have h0_pt : lagrangian lam x0 0 = 0 := by
      rcases eq_or_lt_of_le hx0.1 with h0 | hp
      · rw [← h0, lagrangian_zero_zero]
      · rw [lagrangian_eq_ofReal_lagrangianReal hlam hp,
          (lagrangianReal_eq_zero_iff hlam hp 0).mpr rfl, ENNReal.ofReal_zero]
    rw [hconst]; simp [deriv_const', h0_pt, optimalAction_def]
  · have ha_anti : Antitone (seqA T) := fun m n hmn ↦
      div_le_div_of_nonneg_left hT.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 3)
    have hb_mono : Monotone (seqB T) := fun m n hmn ↦ sub_le_sub_left (ha_anti hmn) T
    have hunion : (⋃ n : ℕ, Set.Ioc (seqA T n) (seqB T n)) = Set.Ioo 0 T := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (seq_bounds hT n).1 h1,
          lt_of_le_of_lt h2 (seq_bounds hT n).2.2⟩, fun ⟨h0, hT'⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (lt_min h0 (sub_pos.mpr hT')) hT)
      have hbd : seqA T n < min t (T - t) := calc
        seqA T n = T / ((n : ℝ) + 3) := rfl
        _ < T / ((n : ℝ) + 1) := div_lt_div_of_pos_left hT (by positivity) (by linarith)
        _ = T * (1 / ((n : ℝ) + 1)) := by ring
        _ < T * (min t (T - t) / T) := mul_lt_mul_of_pos_left hn hT
        _ = min t (T - t) := by field_simp [hT.ne']
      exact ⟨n, hbd.trans_le (min_le_left _ _),
        by have hle := hbd.trans_le (min_le_right _ _); dsimp [seqB]; dsimp [seqA] at hle; linarith⟩
    have hdir : Directed (· ⊆ ·) (fun n ↦ Set.Ioc (seqA T n) (seqB T n)) := fun m n ↦
      ⟨max m n, Set.Ioc_subset_Ioc (ha_anti (le_max_left m n)) (hb_mono (le_max_left m n)),
        Set.Ioc_subset_Ioc (ha_anti (le_max_right m n)) (hb_mono (le_max_right m n))⟩
    have hpiece : ∀ n : ℕ, ∫⁻ t in Set.Ioc (seqA T n) (seqB T n), lagrangian lam (γ t) (deriv γ t) =
        ENNReal.ofReal (optimalKappa lam T x0 xT (seqB T n) * γ (seqB T n) -
          optimalKappa lam T x0 xT (seqA T n) * γ (seqA T n)) := fun n ↦ by
      have hsb := seq_bounds hT n
      obtain ⟨hint_b, hcal, _⟩ := calib_Ioc_integral hlam hT hx0.1 hxT.1 heq hsb.1 hsb.2.1.le
        hsb.2.2 (hAC.mono (by rw [uIcc_of_le hsb.2.1.le, uIcc_of_le hT.le]
                              exact Set.Icc_subset_Icc hsb.1.le hsb.2.2.le))
      have hpt : ∀ t ∈ Set.Ioc (seqA T n) (seqB T n),
          lagrangian lam (γ t) (deriv γ t) =
            ENNReal.ofReal (optimalKappa lam T x0 xT t * deriv γ t -
              hamiltonian lam (γ t) (optimalKappa lam T x0 xT t)) ∧
          0 ≤ optimalKappa lam T x0 xT t * deriv γ t -
            hamiltonian lam (γ t) (optimalKappa lam T x0 xT t) := fun t ht ↦ by
        have htI : t ∈ Set.Ioo 0 T := ⟨lt_trans hsb.1 ht.1, lt_of_le_of_lt ht.2 hsb.2.2⟩
        have hpos := optimalPath_pos_Ioo hlam hT hx0.1 hxT.1 heq htI
        have hfy := (fenchel_young_lagrangian_eq_iff hlam hpos (optimalKappa lam T x0 xT t)
          (deriv γ t)).mpr (optimalPath_ode hlam hT hx0.1 hxT.1 htI).1
        exact ⟨by rw [lagrangian_eq_ofReal_lagrangianReal hlam hpos]; congr 1; linarith,
          by linarith [lagrangianReal_nonneg hlam hpos (deriv γ t)]⟩
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ (hpt t ht).1),
        ← ofReal_integral_eq_lintegral_ofReal hint_b
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ (hpt t ht).2)), hcal]
    have hsup : (∫⁻ t in Set.Ioc 0 T, lagrangian lam (γ t) (deriv γ t)) =
        ⨆ n : ℕ, ENNReal.ofReal (optimalKappa lam T x0 xT (seqB T n) * γ (seqB T n) -
          optimalKappa lam T x0 xT (seqA T n) * γ (seqA T n)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hunion,
        setLIntegral_iUnion_of_directed _ hdir]
      simp_rw [hpiece]
    have hmono : Monotone fun n ↦ ENNReal.ofReal
        (optimalKappa lam T x0 xT (seqB T n) * γ (seqB T n) -
          optimalKappa lam T x0 xT (seqA T n) * γ (seqA T n)) := fun m n hmn ↦ by
      dsimp only; rw [← hpiece m, ← hpiece n]
      exact lintegral_mono_set (Set.Ioc_subset_Ioc (ha_anti hmn) (hb_mono hmn))
    have hlim_a := optimalPath_lim_left hlam hT hx0.1 hxT.1 heq
    have hlim_b := right_lim_of_left hlam hT hx0.1 hxT.1 heq
      (optimalPath_lim_left hlam hT hxT.1 hx0.1 (Ne.symm heq))
      (fun t _ ↦ (optimalPath_symm hlam hT hx0.1 hxT.1).symm)
    have hlim_diff := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hlim_b.comp (seq_tendsto hT).2).sub (hlim_a.comp (seq_tendsto hT).1))
    rw [← optimalAction_eq_sub hlam hT heq] at hlim_diff
    rw [hsup]; exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim_diff

/-- Global action-minimizing optimality of `optimalPath` over ALL paths `η : ℝ → ℝ` with
`η 0 = x0` and `η T = xT` (infinite-action paths automatically satisfy `≤ ∞`). -/
theorem optimalPath_le_rateFunctional {lam T x0 xT : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hxT : xT ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ → ℝ} (h0 : η 0 = x0) (hT_eq : η T = xT) :
    rateFunctional lam T (optimalPath lam T x0 xT) ≤ rateFunctional lam T η := by
  classical
  by_cases hfin : rateFunctional lam T η = ∞; · rw [hfin]; exact le_top
  rw [rateFunctional_optimalPath_eq hlam hT hx0 hxT]
  by_cases heq : x0 = xT
  · simp [optimalAction_def, heq]
  have hprop := rateFunctional_ne_top_elim hfin
  have hle_n : ∀ n : ℕ, ENNReal.ofReal (optimalKappa lam T x0 xT (seqB T n) * η (seqB T n) -
      optimalKappa lam T x0 xT (seqA T n) * η (seqA T n)) ≤ rateFunctional lam T η := fun n ↦ by
    have hsb := seq_bounds hT n
    refine (calib_Ioc_integral hlam hT hx0.1 hxT.1 heq hsb.1 hsb.2.1.le hsb.2.2
      (hprop.1.mono (by rw [uIcc_of_le hsb.2.1.le, uIcc_of_le hT.le]
                        exact Set.Icc_subset_Icc hsb.1.le hsb.2.2.le))).2.2.trans ?_
    rw [rateFunctional_def, ite_eq_left hprop]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc hsb.1.le hsb.2.2.le)
  have hlim_r := right_lim_of_left hlam hT hx0.1 hxT.1 heq
    (boundary_limit_left hlam hT hxT.1 hx0.1 (Ne.symm heq)
      (by rwa [rateFunctional_rev_le hT.le hfin]) (by simpa using hT_eq))
    (fun t _ ↦ by rw [sub_sub_cancel])
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hlim_r.comp (seq_tendsto hT).2).sub
      ((boundary_limit_left hlam hT hx0.1 hxT.1 heq hfin h0).comp (seq_tendsto hT).1))
  rw [← optimalAction_eq_sub hlam hT heq] at hlim
  exact isClosed_Iic.mem_of_tendsto hlim (Eventually.of_forall hle_n)

/-- Global action-minimizing optimality of `optimalPath` over `C^1` `[0, 1]`-valued paths on
`[0, T]` with matching boundary conditions (Appendix 3). -/
theorem optimalPath_le_rateFunctional_of_contDiffOn {lam T x0 xT : ℝ} (hlam : 0 < lam)
    (hT : 0 < T) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hxT : xT ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ → ℝ} (_hη : ContDiffOn ℝ 1 η (Set.Icc 0 T))
    (_hmem : ∀ t ∈ Set.Icc 0 T, η t ∈ Set.Icc (0 : ℝ) 1) (h0 : η 0 = x0) (hT_eq : η T = xT) :
    rateFunctional lam T (optimalPath lam T x0 xT) ≤ rateFunctional lam T η :=
  optimalPath_le_rateFunctional hlam hT hx0 hxT h0 hT_eq

/-- Figure 2 numerical witnesses (`T = 2, lam = 1, x(0) = 0, x(2) ∈ {0.1, 0.3, 0.5, 0.9}`):
closed-form trajectories `t (t + 1) x_2 / 6`, admissibility, action `x_2 \ln(3/2)`, and global
optimality. -/
theorem fig2_witnesses :
    ∀ x2 ∈ ({(0.1 : ℝ), 0.3, 0.5, 0.9} : Set ℝ),
      (∀ t : ℝ, optimalPath 1 2 0 x2 t = t * (t + 1) * (x2 / 6)) ∧
      optimalPath 1 2 0 x2 0 = 0 ∧ optimalPath 1 2 0 x2 2 = x2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, optimalPath 1 2 0 x2 t ∈ Set.Icc (0 : ℝ) 1) ∧
      rateFunctional 1 2 (optimalPath 1 2 0 x2) = ENNReal.ofReal (x2 * Real.log (3 / 2)) ∧
      ∀ η : ℝ → ℝ, η 0 = 0 → η 2 = x2 →
        rateFunctional 1 2 (optimalPath 1 2 0 x2) ≤ rateFunctional 1 2 η := by
  intro x2 hx2
  have hm : x2 ∈ Set.Icc (0 : ℝ) 1 := by rcases hx2 with rfl | rfl | rfl | rfl <;> norm_num
  have hn : (0 : ℝ) ≠ x2 := by rcases hx2 with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨fun t ↦ ?_, optimalPath_zero one_pos (by norm_num) le_rfl hm.1,
    optimalPath_T one_pos (by norm_num) le_rfl hm.1,
    optimalPath_mem_Icc one_pos (by norm_num) ⟨le_rfl, zero_le_one⟩ hm, ?_,
    fun η h0 h2 ↦
      optimalPath_le_rateFunctional one_pos (by norm_num) ⟨le_rfl, zero_le_one⟩ hm h0 h2⟩
  · rw [optimalPath_def, ite_eq_right hn, parabolaPath_def, optimalC1_x0 hn rfl,
      optimalC2_x0 hn rfl]; ring
  · rw [rateFunctional_optimalPath_eq one_pos (by norm_num) ⟨le_rfl, zero_le_one⟩ hm,
      optimalAction_def, ite_eq_right hn, ite_eq_left rfl]; norm_num

/-- Figure 3 numerical witnesses (`T = 2, lam = 1, x(0) = 0.5, x(2) ∈ {0, 0.3, 0.5, 0.7, 1}`):
exact parabolic parameters, boundary values, `[0, 1]`-admissibility, and global optimality. -/
theorem fig3_witnesses :
    (∀ t : ℝ, optimalPath 1 2 (1 / 2) 0 t = (t - 3) * (t - 2) / 12) ∧
    (∀ t : ℝ, optimalPath 1 2 (1 / 2) (1 / 2) t = 1 / 2) ∧
    optimalC1 1 2 (1 / 2) (3 / 10) = (11 + Real.sqrt 61) / 2 ∧
    optimalC1 1 2 (1 / 2) (7 / 10) = -(9 + Real.sqrt 141) / 2 ∧
    optimalC1 1 2 (1 / 2) 1 = -(3 + Real.sqrt 33) / 2 ∧
    ∀ x2 ∈ ({(0 : ℝ), 0.3, 0.5, 0.7, 1} : Set ℝ),
      optimalPath 1 2 0.5 x2 0 = 0.5 ∧ optimalPath 1 2 0.5 x2 2 = x2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, optimalPath 1 2 0.5 x2 t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ η : ℝ → ℝ, η 0 = 0.5 → η 2 = x2 →
        rateFunctional 1 2 (optimalPath 1 2 0.5 x2) ≤ rateFunctional 1 2 η := by
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun t ↦ ?_, fun t ↦ by simp [optimalPath_def], ?_, ?_, ?_, fun x2 hx2 ↦ ?_⟩
  · rw [optimalPath_def, ite_eq_right (by norm_num), parabolaPath_def,
      optimalC1_xT (by norm_num) (by norm_num) rfl,
      optimalC2_xT (by norm_num) (by norm_num) rfl]; ring
  · rw [optimalC1_def, optimalDiscr_def]; norm_num [hsq4]; ring
  · rw [optimalC1_def, optimalDiscr_def]; norm_num [hsq4]; ring
  · rw [optimalC1_def, optimalDiscr_def]; norm_num [hsq4]; ring
  · have hm : x2 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hx2 with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨optimalPath_zero one_pos (by norm_num) (by norm_num) hm.1,
      optimalPath_T one_pos (by norm_num) (by norm_num) hm.1,
      optimalPath_mem_Icc one_pos (by norm_num) (by norm_num) hm,
      fun η h0 h2 ↦ optimalPath_le_rateFunctional one_pos (by norm_num) (by norm_num) hm h0 h2⟩

end HamiltonianODEs

end Papers.arxiv_2212_01975

end
