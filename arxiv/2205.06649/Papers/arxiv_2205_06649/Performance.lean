module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_06649.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Performance Analysis and Scalability Bounds for Space-Time DD-4D-Var

Standard Lean axioms Lean 4 formalization of Section 6 (`lines 1095–1296`) of Luisa D'Amore,
Emil Constantinescu, and Luisa Carracciuolo, *A scalable space-time domain decomposition approach
for solving large-scale nonlinear regularized inverse ill-posed problems in 4D variational data
assimilation* (`DD4DVARrevisedversion2021.tex`).

## Main declarations

* **Local time complexity (`lines 1116–1139`)**:
  `Papers.«arxiv-2205.06649».localAlgTimeCost`,
  `Papers.«arxiv-2205.06649».localAlgTimeCost_def`,
  `Papers.«arxiv-2205.06649».localAlgTimeCost_apply`,
  `Papers.«arxiv-2205.06649».localAlgTimeCost_nonneg`,
  `Papers.«arxiv-2205.06649».localAlgTimeCost_isBigO`,
  `Papers.«arxiv-2205.06649».localAlgTimeCost_isBigO_sq`.
* **Iteration counts & Erratum 7a (`lines 1140–1152`)**:
  `Papers.«arxiv-2205.06649».maxInnerIter`, `Papers.«arxiv-2205.06649».maxOuterIter`,
  `Papers.«arxiv-2205.06649».rhoDD`,
  `Papers.«arxiv-2205.06649».rhoDD_lt_rhoGlobal_of_lt`,
  `Papers.«arxiv-2205.06649».rhoDD_lt_rhoGlobal_of_common_max`,
  `Papers.«arxiv-2205.06649».rhoDD_lt_rhoGlobal_counterexample`.
* **Scale-up bounds, polynomial attenuation & Erratum 7b (`\eqref{scaleup}`,
  `\label{corscaleup}`)**:
  `Papers.«arxiv-2205.06649».scaleupFactor_ge_of_polynomial_bounds`,
  `Papers.«arxiv-2205.06649».scaleupFactor_ge_of_uniformGrid`,
  `Papers.«arxiv-2205.06649».weakScaleupAlpha_pos`,
  `Papers.«arxiv-2205.06649».weakScaleupAlpha_le_one`,
  `Papers.«arxiv-2205.06649».weakScaleupAlpha_lt_one`,
  `Papers.«arxiv-2205.06649».weakScaleupAlpha_monomial_self`,
  `Papers.«arxiv-2205.06649».tendsto_weakScaleupAlpha_monomial_qp`,
  `Papers.«arxiv-2205.06649».tendsto_weakScaleupAlpha_qp`,
  `Papers.«arxiv-2205.06649».tendsto_weakScaleupAlpha_nloc`,
  `Papers.«arxiv-2205.06649».tendsto_scaleup_nloc`,
  `Papers.«arxiv-2205.06649».tendsto_scaleup_nloc_pos`,
  `Papers.«arxiv-2205.06649».tendsto_scaleup_qp_diverges`,
  `Papers.«arxiv-2205.06649».printedScaleupAlpha`,
  `Papers.«arxiv-2205.06649».printedScaleupAlpha_counterexample`.
* **Surface-to-volume ratio & strong/weak scaling (`\label{surfacetovolume}`)**:
  `Papers.«arxiv-2205.06649».ddSurfaceToVolume_of_uniform`,
  `Papers.«arxiv-2205.06649».strong_scaling_surface_to_volume_mono`,
  `Papers.«arxiv-2205.06649».strong_scaling_monomial_scaleup_mono`,
  `Papers.«arxiv-2205.06649».weak_scaling_surface_to_volume_strict_anti`.
* **Measured scale-up & Erratum 7c (`\eqref{measurscale}`, `\eqref{Eq_relScale}`)**:
  `Papers.«arxiv-2205.06649».parallelMeasuredScaleup`,
  `Papers.«arxiv-2205.06649».parallelMeasuredScaleup_eq_overheadAlpha_mul`,
  `Papers.«arxiv-2205.06649».scaleup_parallel_eq_overheadAlpha_mul`,
  `Papers.«arxiv-2205.06649».measured_scaleup_interval_of_speedup`,
  `Papers.«arxiv-2205.06649».measured_scaleup_interval_counterexample`,
  `Papers.«arxiv-2205.06649».exists_performance_swe_witness`.

## Source correspondence

* Section 6 local time-complexity bound (`lines 1123–1139`): `localAlgTimeCost`,
  `localAlgTimeCost_isBigO`, `localAlgTimeCost_isBigO_sq`.
* Section 6 Iteration count definition & bound (`lines 1140–1152`): `maxInnerIter`,
  `maxOuterIter`, `rhoDD`, `rhoDD_lt_rhoGlobal_of_lt`, `rhoDD_lt_rhoGlobal_of_common_max`,
  `rhoDD_lt_rhoGlobal_counterexample`.
* Section 6 Scale-up Proposition (`\eqref{scaleup}`, `lines 1163–1178`) & Corollaries
  (`\label{corscaleup}`, `lines 1181–1217`): `scaleupFactor_ge_of_polynomial_bounds`,
  `scaleupFactor_ge_of_uniformGrid`, `weakScaleupAlpha_pos`, `weakScaleupAlpha_le_one`,
  `weakScaleupAlpha_lt_one`, `weakScaleupAlpha_monomial_self`,
  `tendsto_weakScaleupAlpha_monomial_qp`, `tendsto_weakScaleupAlpha_qp`,
  `tendsto_weakScaleupAlpha_nloc`, `tendsto_scaleup_nloc`, `tendsto_scaleup_nloc_pos`,
  `tendsto_scaleup_qp_diverges`, `printedScaleupAlpha_counterexample`.
* Section 6 Surface-to-volume Theorem (`\eqref{surfacetovolume}`, `lines 1221–1234`) & Strong/Weak
  Scaling Summary (`lines 1289–1296`): `ddSurfaceToVolume_of_uniform`,
  `strong_scaling_surface_to_volume_mono`, `strong_scaling_monomial_scaleup_mono`,
  `weak_scaling_surface_to_volume_strict_anti`.
* Section 6 Measured Scale-up (`\eqref{measurscale}`, `\eqref{Eq_relScale}`, `\eqref{alpha}`,
  `lines 1236–1285`): `parallelMeasuredScaleup`,
  `parallelMeasuredScaleup_eq_overheadAlpha_mul`, `scaleup_parallel_eq_overheadAlpha_mul`,
  `measured_scaleup_interval_of_speedup`, `measured_scaleup_interval_counterexample`.

## Formalization Notes

* Iteration product max inequality (`lines 1148–1150`): `∀ j i, m_{ji} * l_{ji} < m_G * l_G` does
  not imply `(max m_{ji}) * (max l_{ji}) < m_G * l_G` without factorwise bounds or a shared
  maximizing subdomain (`Erratum 7a`, proved in `rhoDD_lt_rhoGlobal_counterexample`).
* Scale-up attenuation & asymptotic limit (`lines 1172–1174, 1197`): `\eqref{scaleup}` mixes
  `1 / N` and `1 / N_{loc}^d` in the numerator and writes `(QP / N_{loc})^k` in the denominator
  so the printed ratio tends to `0 ∉ (0, 1]` as `QP → ∞`, and weak scaling (`N_{loc}` fixed,
  `QP → ∞`) grows as `QP^{d-1}` rather than converging to `β * N_{loc}^{d-1}` (`Erratum 7b`,
  proved in `printedScaleupAlpha_counterexample` and `tendsto_scaleup_qp_diverges`).
* Measured scale-up interval (`lines 1239, 1254–1255, 1270–1284`): fails both at `s_{loc} = 1`
  with positive overhead (`< Sc`) and when `sv ≥ 1 - 1 / s_{loc}` or `(s_{loc}, sv) = (QP, 0)`,
  whereas the repaired strict interval holds under `1 < s_{loc} ≤ QP`, `0 ≤ sv < 1 - 1 / s_{loc}`,
  and `s_{loc} < QP ∨ 0 < sv` (`Erratum 7c`, proved in
  `measured_scaleup_interval_counterexample` and `measured_scaleup_interval_of_speedup`).
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2205_06649

/-! ### Local Time Complexity & Iteration Bounds (Erratum 7a) -/

section ComplexityAndIterations

/-- Model-guided local algorithm time cost `l * (T_tlm n + m * (T_tlm n + T_adj n))` for `l`
outer and `m` inner steps at local problem size `n`. -/
def localAlgTimeCost (m l : ℕ) (T_tlm T_adj : ℝ → ℝ) (n : ℝ) : ℝ :=
  (l : ℝ) * (T_tlm n + (m : ℝ) * (T_tlm n + T_adj n))

/-- Definitional equation for `localAlgTimeCost`. -/
theorem localAlgTimeCost_def (m l : ℕ) (T_tlm T_adj : ℝ → ℝ) (n : ℝ) :
    localAlgTimeCost m l T_tlm T_adj n =
      (l : ℝ) * (T_tlm n + (m : ℝ) * (T_tlm n + T_adj n)) := rfl

@[simp, grind =]
theorem localAlgTimeCost_apply (m l : ℕ) (T_tlm T_adj : ℝ → ℝ) (n : ℝ) :
    localAlgTimeCost m l T_tlm T_adj n =
      (l : ℝ) * (T_tlm n + (m : ℝ) * (T_tlm n + T_adj n)) := rfl

/-- Nonnegativity of `localAlgTimeCost` when `0 ≤ T_tlm n` and `0 ≤ T_adj n`. -/
theorem localAlgTimeCost_nonneg (m l : ℕ) {T_tlm T_adj : ℝ → ℝ} {n : ℝ}
    (htlm : 0 ≤ T_tlm n) (hadj : 0 ≤ T_adj n) :
    0 ≤ localAlgTimeCost m l T_tlm T_adj n := by
  rw [localAlgTimeCost_def]
  positivity

/-- Local time complexity bound `T(A^{loc}) = O(m * l * P(N_loc))` when `0 < m`, `0 < l`, and
both tangent-linear and adjoint sweeps are `O(P(N_loc))`. -/
theorem localAlgTimeCost_isBigO {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {P : Polynomial ℝ} {T_tlm T_adj : ℝ → ℝ}
    (htlm : T_tlm =O[atTop] fun n ↦ P.eval n)
    (hadj : T_adj =O[atTop] fun n ↦ P.eval n) :
    localAlgTimeCost m l T_tlm T_adj =O[atTop] fun n ↦ (m : ℝ) * (l : ℝ) * P.eval n := by
  have h1 : (fun n ↦ (m : ℝ) * (T_tlm n + T_adj n)) =O[atTop] fun n ↦ P.eval n := by
    obtain ⟨c, hc⟩ := (htlm.add hadj).bound
    refine IsBigO.of_bound ((m : ℝ) * c) (hc.mono fun n hn ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hn) (Nat.cast_nonneg m)
  have htot : localAlgTimeCost m l T_tlm T_adj =O[atTop] fun n ↦ P.eval n := by
    obtain ⟨c, hc⟩ := (htlm.add h1).bound
    refine IsBigO.of_bound ((l : ℝ) * c) (hc.mono fun n hn ↦ ?_)
    rw [localAlgTimeCost_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg l),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hn) (Nat.cast_nonneg l)
  have hml0 : (m : ℝ) * (l : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hl.ne')
  obtain ⟨c, hc⟩ := htot.bound
  refine IsBigO.of_bound (c / ((m : ℝ) * (l : ℝ))) (hc.mono fun n hn ↦ ?_)
  have hmlPos : 0 < (m : ℝ) * (l : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hmlPos.le]
  calc
    |localAlgTimeCost m l T_tlm T_adj n| ≤ c * |P.eval n| := by simpa [Real.norm_eq_abs] using hn
    _ = c / ((m : ℝ) * (l : ℝ)) * ((m : ℝ) * (l : ℝ) * |P.eval n|) := by field_simp

/-- Quadratic specialization `T(A^{loc}) = O(m * l * n^2)` when `4 * T_tlm ≤ T_adj` eventually and
`T_adj = O(n^2)` (reflecting a degree-2 discretization scheme). -/
theorem localAlgTimeCost_isBigO_sq {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {T_tlm T_adj : ℝ → ℝ}
    (htlmNonneg : ∀ᶠ n in atTop, 0 ≤ T_tlm n)
    (hfour : ∀ᶠ n in atTop, 4 * T_tlm n ≤ T_adj n)
    (hadj : T_adj =O[atTop] fun n ↦ n ^ 2) :
    localAlgTimeCost m l T_tlm T_adj =O[atTop] fun n ↦ (m : ℝ) * (l : ℝ) * n ^ 2 := by
  have htlmBound : T_tlm =O[atTop] fun n ↦ T_adj n := by
    refine IsBigO.of_bound (1 / 4) (htlmNonneg.and hfour |>.mono fun n ⟨hn, hf⟩ ↦ ?_)
    have hadj0 : 0 ≤ T_adj n := by linarith
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg hadj0]; linarith
  have htlmP : T_tlm =O[atTop] fun n ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval n := by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using htlmBound.trans hadj
  have hadjP : T_adj =O[atTop] fun n ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval n := by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hadj
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    localAlgTimeCost_isBigO hm hl htlmP hadjP

/-- Maximum inner-loop iteration count across `Q × P` subdomains. -/
def maxInnerIter {Q P : ℕ} (mLoc : Fin Q → Fin P → ℕ) : ℕ :=
  Finset.univ.sup fun p : Fin Q × Fin P ↦ mLoc p.1 p.2

/-- Definitional equation for `maxInnerIter`. -/
theorem maxInnerIter_def {Q P : ℕ} (mLoc : Fin Q → Fin P → ℕ) :
    maxInnerIter mLoc = Finset.univ.sup fun p : Fin Q × Fin P ↦ mLoc p.1 p.2 := rfl

@[simp, grind =]
theorem maxInnerIter_apply {Q P : ℕ} (mLoc : Fin Q → Fin P → ℕ) :
    maxInnerIter mLoc = Finset.univ.sup fun p : Fin Q × Fin P ↦ mLoc p.1 p.2 := rfl

/-- Maximum outer-loop iteration count across `Q × P` subdomains. -/
def maxOuterIter {Q P : ℕ} (lLoc : Fin Q → Fin P → ℕ) : ℕ :=
  Finset.univ.sup fun p : Fin Q × Fin P ↦ lLoc p.1 p.2

/-- Definitional equation for `maxOuterIter`. -/
theorem maxOuterIter_def {Q P : ℕ} (lLoc : Fin Q → Fin P → ℕ) :
    maxOuterIter lLoc = Finset.univ.sup fun p : Fin Q × Fin P ↦ lLoc p.1 p.2 := rfl

@[simp, grind =]
theorem maxOuterIter_apply {Q P : ℕ} (lLoc : Fin Q → Fin P → ℕ) :
    maxOuterIter lLoc = Finset.univ.sup fun p : Fin Q × Fin P ↦ lLoc p.1 p.2 := rfl

/-- Worst-case total DD iteration count `ρ^{DD} = (max m_{ji}) * (max l_{ji})`. -/
def rhoDD {Q P : ℕ} (mLoc lLoc : Fin Q → Fin P → ℕ) : ℕ :=
  maxInnerIter mLoc * maxOuterIter lLoc

/-- Definitional equation for `rhoDD`. -/
theorem rhoDD_def {Q P : ℕ} (mLoc lLoc : Fin Q → Fin P → ℕ) :
    rhoDD mLoc lLoc = maxInnerIter mLoc * maxOuterIter lLoc := rfl

@[simp, grind =]
theorem rhoDD_apply {Q P : ℕ} (mLoc lLoc : Fin Q → Fin P → ℕ) :
    rhoDD mLoc lLoc = maxInnerIter mLoc * maxOuterIter lLoc := rfl

/-- Repaired iteration bound: if every subdomain strictly improves both `m_{ji} < m_G` and
`l_{ji} < l_G`, then `rhoDD mLoc lLoc < mG * lG`. -/
theorem rhoDD_lt_rhoGlobal_of_lt {Q P : ℕ} (hQ : 0 < Q) (hP : 0 < P)
    (mLoc lLoc : Fin Q → Fin P → ℕ) (mG lG : ℕ)
    (hm : ∀ j i, mLoc j i < mG) (hl : ∀ j i, lLoc j i < lG) :
    rhoDD mLoc lLoc < mG * lG := by
  have hmMax : maxInnerIter mLoc < mG := by
    rw [maxInnerIter_def, Finset.sup_lt_iff (Nat.pos_of_ne_zero fun h ↦ by
      have := hm ⟨0, hQ⟩ ⟨0, hP⟩; omega)]
    intro p _; exact hm p.1 p.2
  have hlMax : maxOuterIter lLoc < lG := by
    rw [maxOuterIter_def, Finset.sup_lt_iff (Nat.pos_of_ne_zero fun h ↦ by
      have := hl ⟨0, hQ⟩ ⟨0, hP⟩; omega)]
    intro p _; exact hl p.1 p.2
  rw [rhoDD_def]
  exact Nat.mul_lt_mul_of_lt_of_lt hmMax hlMax

/-- Repaired iteration bound under a shared maximizer: if a single subdomain attains both
`maxInnerIter` and `maxOuterIter`, then `∀ j i, m_{ji} * l_{ji} < mG * lG` gives
`rhoDD < mG * lG`. -/
theorem rhoDD_lt_rhoGlobal_of_common_max {Q P : ℕ} (mLoc lLoc : Fin Q → Fin P → ℕ) (mG lG : ℕ)
    (j₀ : Fin Q) (i₀ : Fin P)
    (hmMax : maxInnerIter mLoc = mLoc j₀ i₀)
    (hlMax : maxOuterIter lLoc = lLoc j₀ i₀)
    (hprod : ∀ j i, mLoc j i * lLoc j i < mG * lG) :
    rhoDD mLoc lLoc < mG * lG := by
  rw [rhoDD_def, hmMax, hlMax]; exact hprod j₀ i₀

/-- Erratum 7a disproof: local product bounds `∀ j i, m_{ji} * l_{ji} < m_G * l_G` do not prevent
`rhoDD > m_G * l_G` (`16 > 9` for `(1, 4)` and `(4, 1)` vs `(3, 3)`). -/
theorem rhoDD_lt_rhoGlobal_counterexample :
    ∃ (Q P mG lG : ℕ) (mLoc lLoc : Fin Q → Fin P → ℕ),
      0 < Q ∧ 0 < P ∧ (∀ j i, mLoc j i * lLoc j i < mG * lG) ∧
      mG * lG < rhoDD mLoc lLoc := by
  let mLoc : Fin 1 → Fin 2 → ℕ := fun _ i ↦ if i = 0 then 1 else 4
  let lLoc : Fin 1 → Fin 2 → ℕ := fun _ i ↦ if i = 0 then 4 else 1
  refine ⟨1, 2, 3, 3, mLoc, lLoc, by decide, by decide, fun j i ↦ ?_, ?_⟩
  · fin_cases j; fin_cases i <;> decide
  · have hm : maxInnerIter mLoc = 4 := by
      rw [maxInnerIter_def]; apply le_antisymm
      · refine Finset.sup_le fun p _ ↦ ?_
        rcases p with ⟨j, i⟩; fin_cases j; fin_cases i <;> decide
      · exact Finset.le_sup (f := fun p : Fin 1 × Fin 2 ↦ mLoc p.1 p.2) (Finset.mem_univ (0, 1))
    have hl : maxOuterIter lLoc = 4 := by
      rw [maxOuterIter_def]; apply le_antisymm
      · refine Finset.sup_le fun p _ ↦ ?_
        rcases p with ⟨j, i⟩; fin_cases j; fin_cases i <;> decide
      · exact Finset.le_sup (f := fun p : Fin 1 × Fin 2 ↦ lLoc p.1 p.2) (Finset.mem_univ (0, 0))
    rw [rhoDD_def, hm, hl]; decide

end ComplexityAndIterations

/-! ### Scale-Up Factor, Limits & Erratum 7b -/

section ScaleUpAndLimits

/-- Polynomial scale-up lower bound (`\eqref{scaleup}`):
`Sc_{QP} ≥ (ρ_G / ρ_{DD}) * weakScaleupAlpha P N_{loc} QP * QP ^ (deg(P) - 1)` when `1 ≤ deg(P)`,
`0 < QP`, `0 < ρ_{DD}`, `0 ≤ ρ_G`, `0 ≤ P(QP * N_{loc})`, and `0 < P(N_{loc})`. -/
theorem scaleupFactor_ge_of_polynomial_bounds {QP : ℕ} (hQP : 0 < QP)
    {P : Polynomial ℝ} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    {N_loc rhoG rhoDD T_G T_loc : ℝ}
    (hPN : 0 < P.eval N_loc) (hPQPN : 0 ≤ P.eval ((QP : ℝ) * N_loc))
    (hrhoG : 0 ≤ rhoG) (hrhoDD : 0 < rhoDD)
    (hTG : rhoG * P.eval ((QP : ℝ) * N_loc) ≤ T_G)
    (hTlocPos : 0 < T_loc) (hTloc : T_loc ≤ rhoDD * P.eval N_loc) :
    (rhoG / rhoDD) * weakScaleupAlpha P N_loc QP * (QP : ℝ) ^ (P.natDegree - 1) ≤
      scaleupFactor QP T_G T_loc := by
  have hQPpos : (0 : ℝ) < QP := Nat.cast_pos.mpr hQP
  rw [scaleupFactor_eq_of_ne_zero hQP T_G hTlocPos.ne',
    weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hP, hPN.ne'⟩⟩)]
  have hnumNonneg : 0 ≤ rhoG * P.eval ((QP : ℝ) * N_loc) := mul_nonneg hrhoG hPQPN
  have hdenPos : 0 < (QP : ℝ) * T_loc := mul_pos hQPpos hTlocPos
  have hdenLe : (QP : ℝ) * T_loc ≤ (QP : ℝ) * (rhoDD * P.eval N_loc) :=
    mul_le_mul_of_nonneg_left hTloc hQPpos.le
  have h1 : rhoG * P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) * (rhoDD * P.eval N_loc)) ≤
      rhoG * P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) * T_loc) :=
    div_le_div_of_nonneg_left hnumNonneg hdenPos hdenLe
  have h2 : rhoG * P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) * T_loc) ≤ T_G / ((QP : ℝ) * T_loc) :=
    div_le_div_of_nonneg_right hTG hdenPos.le
  refine le_trans ?_ (h1.trans h2)
  have hQP0 : (QP : ℝ) ≠ 0 := hQPpos.ne'
  have hrhoDD0 : rhoDD ≠ 0 := hrhoDD.ne'
  have hPN0 : P.eval N_loc ≠ 0 := hPN.ne'
  have hpow : (QP : ℝ) ^ P.natDegree = (QP : ℝ) * (QP : ℝ) ^ (P.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hdeg, pow_succ']
  rw [hpow]
  have hpow0 : (QP : ℝ) ^ (P.natDegree - 1) ≠ 0 := pow_ne_zero _ hQP0
  have heq : (rhoG / rhoDD) * (P.eval ((QP : ℝ) * N_loc) /
      (((QP : ℝ) * (QP : ℝ) ^ (P.natDegree - 1)) * P.eval N_loc)) *
      (QP : ℝ) ^ (P.natDegree - 1) =
      rhoG * P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) * (rhoDD * P.eval N_loc)) := by field_simp
  exact heq.le

/-- Uniform-grid scale-up lower bound (`\eqref{scaleup}`, `lines 1163–1170`):
for a uniform decomposition `g : UniformDecompGrid` (`hg : g.IsUniform`), nonzero polynomial `P`
with `1 ≤ P.natDegree`, positive `P(N_loc)` and `P(N)`, positive local iteration bound
`0 < rhoDDVal`, positive local runtime `0 < T_loc ≤ rhoDDVal * P(N_loc)`, and global runtime
`rhoG * P(N) ≤ T_G`, the scale-up factor satisfies
`(rhoG / rhoDDVal) * weakScaleupAlpha P N_loc QP * QP ^ (deg(P) - 1) ≤ scaleupFactor QP T_G T_loc`
where `N_loc = g.localNodes`, `QP = g.subdomainCount`, `rhoG = mG * lG`, and
`rhoDDVal = rhoDD mLoc lLoc`. -/
theorem scaleupFactor_ge_of_uniformGrid (g : UniformDecompGrid) (hg : g.IsUniform)
    {P : Polynomial ℝ} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    (mLoc lLoc : Fin g.q → Fin g.p → ℕ) (mG lG : ℕ) {T_G T_loc : ℝ}
    (hPN : 0 < P.eval (g.localNodes : ℝ))
    (hPQPN : 0 ≤ P.eval ((g.subdomainCount : ℝ) * (g.localNodes : ℝ)))
    (hrhoDD : 0 < (rhoDD mLoc lLoc : ℝ))
    (hTG : ((mG * lG : ℕ) : ℝ) * P.eval (g.totalNodes : ℝ) ≤ T_G)
    (hTlocPos : 0 < T_loc)
    (hTloc : T_loc ≤ (rhoDD mLoc lLoc : ℝ) * P.eval (g.localNodes : ℝ)) :
    let N_loc : ℝ := (g.localNodes : ℝ)
    let QP : ℕ := g.subdomainCount
    let rhoG : ℝ := ((mG * lG : ℕ) : ℝ)
    let rhoDDVal : ℝ := (rhoDD mLoc lLoc : ℝ)
    (rhoG / rhoDDVal) * weakScaleupAlpha P N_loc QP * (QP : ℝ) ^ (P.natDegree - 1) ≤
      scaleupFactor QP T_G T_loc := by
  have hQP : 0 < g.subdomainCount := by
    rw [g.subdomainCount_def]
    exact Nat.mul_pos hg.1 hg.2.1
  have hTG' : ((mG * lG : ℕ) : ℝ) *
      P.eval ((g.subdomainCount : ℝ) * (g.localNodes : ℝ)) ≤ T_G := by
    rw [g.totalNodes_eq_subdomainCount_mul_localNodes_of_isUniform hg,
      Nat.cast_mul g.subdomainCount g.localNodes] at hTG
    exact hTG
  exact scaleupFactor_ge_of_polynomial_bounds hQP hP hdeg hPN hPQPN
    (by positivity) hrhoDD hTG' hTlocPos hTloc

private lemma eval_pos_of_leadingCoeff_pos {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    (hc : ∀ k, 0 ≤ P.coeff k) {x : ℝ} (hx : 0 < x) : 0 < P.eval x := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hrest : 0 ≤ ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hx.le k)
  have htop : 0 < P.coeff P.natDegree * x ^ P.natDegree :=
    mul_pos hlead (pow_pos hx P.natDegree)
  linarith

/-- Positivity of `weakScaleupAlpha` for complexity polynomials with nonnegative coefficients,
positive leading coefficient, `0 < N_loc`, and `0 < QP`. -/
theorem weakScaleupAlpha_pos {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    (hc : ∀ k, 0 ≤ P.coeff k) {N_loc : ℝ} (hN : 0 < N_loc) {QP : ℕ} (hQP : 0 < QP) :
    0 < weakScaleupAlpha P N_loc QP := by
  have hP0 : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlead.ne'
  have hPN : 0 < P.eval N_loc := eval_pos_of_leadingCoeff_pos hlead hc hN
  have hQPpos : (0 : ℝ) < QP := Nat.cast_pos.mpr hQP
  have hPQPN : 0 < P.eval ((QP : ℝ) * N_loc) :=
    eval_pos_of_leadingCoeff_pos hlead hc (mul_pos hQPpos hN)
  rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hP0, hPN.ne'⟩⟩)]
  positivity

/-- Upper bound `weakScaleupAlpha ≤ 1` for complexity polynomials with nonnegative coefficients,
positive leading coefficient, `0 < N_loc`, and `0 < QP`. -/
theorem weakScaleupAlpha_le_one {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    (hc : ∀ k, 0 ≤ P.coeff k) {N_loc : ℝ} (hN : 0 < N_loc) {QP : ℕ} (hQP : 0 < QP) :
    weakScaleupAlpha P N_loc QP ≤ 1 := by
  have hP0 : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlead.ne'
  have hPN : 0 < P.eval N_loc := eval_pos_of_leadingCoeff_pos hlead hc hN
  have hQP1 : (1 : ℝ) ≤ QP := by exact_mod_cast hQP
  rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hP0, hPN.ne'⟩⟩),
    div_le_one (mul_pos (pow_pos (by linarith) _) hPN), Polynomial.eval_eq_sum_range,
    Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [mul_pow]
  have hpow : (QP : ℝ) ^ k ≤ (QP : ℝ) ^ P.natDegree := pow_le_pow_right₀ hQP1 hk
  have hnonneg : 0 ≤ P.coeff k * N_loc ^ k := mul_nonneg (hc k) (pow_nonneg hN.le k)
  calc
    P.coeff k * ((QP : ℝ) ^ k * N_loc ^ k) = (QP : ℝ) ^ k * (P.coeff k * N_loc ^ k) := by ring
    _ ≤ (QP : ℝ) ^ P.natDegree * (P.coeff k * N_loc ^ k) :=
      mul_le_mul_of_nonneg_right hpow hnonneg

/-- Strict upper bound `weakScaleupAlpha < 1` when `1 < QP` and `P` has a positive lower-degree
coefficient. -/
theorem weakScaleupAlpha_lt_one {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    (hc : ∀ k, 0 ≤ P.coeff k) {N_loc : ℝ} (hN : 0 < N_loc) {QP : ℕ} (hQP : 1 < QP)
    (hlow : ∃ k < P.natDegree, 0 < P.coeff k) :
    weakScaleupAlpha P N_loc QP < 1 := by
  have hP0 : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlead.ne'
  have hPN : 0 < P.eval N_loc := eval_pos_of_leadingCoeff_pos hlead hc hN
  have hQP1 : (1 : ℝ) < QP := by exact_mod_cast hQP
  rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨by omega, not_or.mpr ⟨hP0, hPN.ne'⟩⟩),
    div_lt_one (mul_pos (pow_pos (by linarith) _) hPN), Polynomial.eval_eq_sum_range,
    Polynomial.eval_eq_sum_range, Finset.mul_sum]
  obtain ⟨k₀, hk₀lt, hk₀pos⟩ := hlow
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [mul_pow]
    have hpow : (QP : ℝ) ^ k ≤ (QP : ℝ) ^ P.natDegree := pow_le_pow_right₀ hQP1.le hk
    have hnonneg : 0 ≤ P.coeff k * N_loc ^ k := mul_nonneg (hc k) (pow_nonneg hN.le k)
    calc
      P.coeff k * ((QP : ℝ) ^ k * N_loc ^ k) = (QP : ℝ) ^ k * (P.coeff k * N_loc ^ k) := by ring
      _ ≤ (QP : ℝ) ^ P.natDegree * (P.coeff k * N_loc ^ k) :=
        mul_le_mul_of_nonneg_right hpow hnonneg
  · rw [mul_pow]
    have hpow : (QP : ℝ) ^ k₀ < (QP : ℝ) ^ P.natDegree := pow_lt_pow_right₀ hQP1 hk₀lt
    have hpos : 0 < P.coeff k₀ * N_loc ^ k₀ := mul_pos hk₀pos (pow_pos hN k₀)
    calc
      P.coeff k₀ * ((QP : ℝ) ^ k₀ * N_loc ^ k₀) = (QP : ℝ) ^ k₀ * (P.coeff k₀ * N_loc ^ k₀) := by
        ring
      _ < (QP : ℝ) ^ P.natDegree * (P.coeff k₀ * N_loc ^ k₀) :=
        mul_lt_mul_of_pos_right hpow hpos

/-- Corollary (`lines 1181–1184`, self-scaling specialization): for a pure monomial
`Polynomial.monomial d c` (`c ≠ 0`) and `0 < N_loc`, evaluating `weakScaleupAlpha` at
`QP = N_loc` equals `1`. -/
theorem weakScaleupAlpha_monomial_self {d N_loc : ℕ} {c : ℝ} (hc : c ≠ 0) (hN : 0 < N_loc) :
    weakScaleupAlpha (Polynomial.monomial d c) (N_loc : ℝ) N_loc = 1 :=
  weakScaleupAlpha_monomial hc (Nat.cast_ne_zero.mpr hN.ne') hN

/-- Corollary (`lines 1181–1184`, `QP → ∞` limit for pure monomial): for a pure monomial
`Polynomial.monomial d c` (`c ≠ 0`) and `N_loc ≠ 0`, `weakScaleupAlpha` converges to `1` as
`QP → ∞`. -/
theorem tendsto_weakScaleupAlpha_monomial_qp {d : ℕ} {c N_loc : ℝ} (hc : c ≠ 0)
    (hN : N_loc ≠ 0) :
    Tendsto (fun QP : ℕ ↦ weakScaleupAlpha (Polynomial.monomial d c) N_loc QP) atTop (𝓝 1) := by
  have hev : ∀ᶠ QP : ℕ in atTop,
      weakScaleupAlpha (Polynomial.monomial d c) N_loc QP = 1 := by
    filter_upwards [eventually_ge_atTop 1] with QP hQP
    exact weakScaleupAlpha_monomial hc hN hQP
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Weak-scaling limit of `weakScaleupAlpha P N_loc QP` as `QP → ∞` with `N_loc` fixed:
converges to `P.leadingCoeff * N_loc ^ deg(P) / P(N_loc)`. -/
theorem tendsto_weakScaleupAlpha_qp {P : Polynomial ℝ} (hP : P ≠ 0)
    {N_loc : ℝ} (hPN : P.eval N_loc ≠ 0) :
    Tendsto (fun QP : ℕ ↦ weakScaleupAlpha P N_loc QP) atTop
      (𝓝 (P.leadingCoeff * N_loc ^ P.natDegree / P.eval N_loc)) := by
  have hev : ∀ᶠ QP : ℕ in atTop, weakScaleupAlpha P N_loc QP =
      (∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) / P.eval N_loc := by
    filter_upwards [eventually_ge_atTop 1] with QP hQP
    have hQP0 : (QP : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨by omega, not_or.mpr ⟨hP, hPN⟩⟩),
      ← div_div]
    congr 1
    rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hksub : (QP : ℝ) ^ ((k : ℤ) - P.natDegree) = (QP : ℝ) ^ k / (QP : ℝ) ^ P.natDegree := by
      rw [zpow_sub₀ hQP0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [mul_pow, hksub]; ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hsumEq : (fun QP : ℕ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) =
      fun QP : ℕ ↦ (∑ k ∈ Finset.range P.natDegree,
        P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) +
        P.leadingCoeff * N_loc ^ P.natDegree := by
    ext QP; rw [Finset.sum_range_succ, sub_self, zpow_zero, mul_one, Polynomial.leadingCoeff]
  have hsumLow : Tendsto (fun QP : ℕ ↦ ∑ k ∈ Finset.range P.natDegree,
      P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) atTop (𝓝 0) := by
    suffices h : ∀ m ≤ P.natDegree, Tendsto (fun QP : ℕ ↦ ∑ k ∈ Finset.range m,
        P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) atTop (𝓝 0) from
      h P.natDegree le_rfl
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hklt : k < P.natDegree := hm
      have hterm : Tendsto (fun QP : ℕ ↦
          P.coeff k * N_loc ^ k * ((QP : ℝ) ^ ((k : ℤ) - P.natDegree))) atTop (𝓝 0) := by
        have hpow : Tendsto (fun QP : ℕ ↦ (QP : ℝ) ^ ((k : ℤ) - P.natDegree)) atTop (𝓝 0) :=
          (tendsto_zpow_atTop_zero (by omega)).comp tendsto_natCast_atTop_atTop
        simpa only [mul_zero] using tendsto_const_nhds.mul hpow
      simpa only [Finset.sum_range_succ, add_zero] using (ih (by omega)).add hterm
  have hnum := (hsumLow.add tendsto_const_nhds).congr (fun QP ↦ by
    rw [← congrFun hsumEq QP])
  simpa only [zero_add] using hnum.div_const (P.eval N_loc)

/-- Weak-scaling limit value lies in `(0, 1]` for complexity polynomials with nonnegative
coefficients, positive leading coefficient, and `0 < N_loc`. -/
theorem weakScaleupAlpha_qp_limit_mem_Ioc {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    (hc : ∀ k, 0 ≤ P.coeff k) {N_loc : ℝ} (hN : 0 < N_loc) :
    P.leadingCoeff * N_loc ^ P.natDegree / P.eval N_loc ∈ Set.Ioc 0 1 := by
  have hPN : 0 < P.eval N_loc := eval_pos_of_leadingCoeff_pos hlead hc hN
  refine ⟨div_pos (mul_pos hlead (pow_pos hN _)) hPN, ?_⟩
  rw [div_le_one hPN, Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    ← Polynomial.leadingCoeff]
  have hrest : 0 ≤ ∑ k ∈ Finset.range P.natDegree, P.coeff k * N_loc ^ k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hN.le k)
  linarith

/-- Corollary `\label{corscaleup}` (large-local-size limit): for any fixed `0 < QP` and nonzero
polynomial `P`, `weakScaleupAlpha P N_loc QP → 1` as `N_loc → ∞`. -/
theorem tendsto_weakScaleupAlpha_nloc {P : Polynomial ℝ} (hP : P ≠ 0) {QP : ℕ} (hQP : 0 < QP) :
    Tendsto (fun N_loc : ℝ ↦ weakScaleupAlpha P N_loc QP) atTop (𝓝 1) := by
  let q : Polynomial ℝ := Polynomial.C (QP : ℝ) * Polynomial.X
  let P1 : Polynomial ℝ := P.comp q
  let Q1 : Polynomial ℝ := Polynomial.C ((QP : ℝ) ^ P.natDegree) * P
  have hQPpos : (0 : ℝ) < QP := Nat.cast_pos.mpr hQP
  have hqnat : q.natDegree = 1 := Polynomial.natDegree_C_mul_X (QP : ℝ) hQPpos.ne'
  have hqlead : q.leadingCoeff = (QP : ℝ) := by
    dsimp only [q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hqdeg : q.degree = 1 := Polynomial.degree_C_mul_X hQPpos.ne'
  have hP1lead : P1.leadingCoeff = P.leadingCoeff * (QP : ℝ) ^ P.natDegree := by
    dsimp only [P1]; rw [Polynomial.leadingCoeff_comp (by omega), hqlead]
  have hQ1lead : Q1.leadingCoeff = (QP : ℝ) ^ P.natDegree * P.leadingCoeff := by
    dsimp only [Q1]; rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hdeg : P1.degree = Q1.degree := by
    have h1 : P1.degree = P.degree := by
      dsimp only [P1]
      rw [Polynomial.degree_comp (by rw [hqdeg]; exact zero_lt_one), hqdeg, mul_one]
    have h2 : Q1.degree = P.degree := by
      dsimp only [Q1]
      rw [Polynomial.degree_mul, Polynomial.degree_C (pow_ne_zero _ hQPpos.ne'), zero_add]
    rw [h1, h2]
  have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg
  have hdiv1 : P1.leadingCoeff / Q1.leadingCoeff = 1 := by
    rw [hP1lead, hQ1lead]
    have hlead0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hpow0 : (QP : ℝ) ^ P.natDegree ≠ 0 := pow_ne_zero _ hQPpos.ne'
    field_simp
  rw [hdiv1] at hlim
  refine hlim.congr' ((Polynomial.eventually_atTop_not_isRoot hP).mono fun N_loc hN ↦ ?_)
  have hPN0 : P.eval N_loc ≠ 0 := hN
  dsimp only
  rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hP, hPN0⟩⟩)]
  dsimp only [P1, Q1, q]
  simp [Polynomial.eval_comp]

/-- Corollary `\label{corscaleup}` (part 2): for fixed `QP > 0`, as `N_loc → ∞`, the asymptotic
scale-up lower bound converges to `(ρ_G / ρ_DD) * QP ^ (deg(P) - 1)`. -/
theorem tendsto_scaleup_nloc {P : Polynomial ℝ} (hP : P ≠ 0) {QP : ℕ} (hQP : 0 < QP)
    (rhoG rhoDD : ℝ) :
    Tendsto (fun N_loc : ℝ ↦
      (rhoG / rhoDD) * weakScaleupAlpha P N_loc QP * (QP : ℝ) ^ (P.natDegree - 1))
      atTop (𝓝 ((rhoG / rhoDD) * (QP : ℝ) ^ (P.natDegree - 1))) := by
  have h := ((tendsto_const_nhds (x := rhoG / rhoDD)).mul
    (tendsto_weakScaleupAlpha_nloc hP hQP)).mul_const ((QP : ℝ) ^ (P.natDegree - 1))
  simpa only [mul_one] using h

/-- Positivity of the fixed-`QP` asymptotic scale-up limit (`const ≠ 0` in Corollary
`\label{corscaleup}`, `line 1199`): `(ρ_G / ρ_DD) * QP ^ (deg(P) - 1) > 0` when `0 < ρ_G`,
`0 < ρ_DD`, and `0 < QP`. -/
theorem tendsto_scaleup_nloc_pos {P : Polynomial ℝ} {QP : ℕ} (hQP : 0 < QP)
    {rhoG rhoDD : ℝ} (hrhoG : 0 < rhoG) (hrhoDD : 0 < rhoDD) :
    0 < (rhoG / rhoDD) * (QP : ℝ) ^ (P.natDegree - 1) := by
  positivity

/-- Erratum 7b growth divergence: for degree `1 < deg(P)` (such as quadratic `deg(P) = 2`) with
`N_loc` fixed and `0 < ρ_G / ρ_DD`, weak scaling `QP → ∞` sends the scale-up lower bound to
`+∞` (not a finite constant `β * N_loc^{d-1}`, which arises only at `QP = N_loc`). -/
theorem tendsto_scaleup_qp_diverges {P : Polynomial ℝ} (hP : P ≠ 0) (hdeg : 1 < P.natDegree)
    (hlead : 0 < P.leadingCoeff) {N_loc rhoG rhoDD : ℝ} (hN : 0 < N_loc)
    (hPN : 0 < P.eval N_loc) (hrho : 0 < rhoG / rhoDD) :
    Tendsto (fun QP : ℕ ↦
      (rhoG / rhoDD) * weakScaleupAlpha P N_loc QP * (QP : ℝ) ^ (P.natDegree - 1))
      atTop atTop := by
  have hα : Tendsto (fun QP : ℕ ↦ (rhoG / rhoDD) * weakScaleupAlpha P N_loc QP) atTop
      (𝓝 ((rhoG / rhoDD) * (P.leadingCoeff * N_loc ^ P.natDegree / P.eval N_loc))) :=
    (tendsto_weakScaleupAlpha_qp hP hPN.ne').const_mul (rhoG / rhoDD)
  have hcPos : 0 < (rhoG / rhoDD) * (P.leadingCoeff * N_loc ^ P.natDegree / P.eval N_loc) :=
    mul_pos hrho (div_pos (mul_pos hlead (pow_pos hN _)) hPN)
  have hpow : Tendsto (fun QP : ℕ ↦ ((QP : ℝ) ^ (P.natDegree - 1))) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  exact hα.pos_mul_atTop hcPos hpow

/-- Literally printed degree-2 attenuation ratio from `\eqref{scaleup}` (`line 1172`). -/
noncomputable def printedScaleupAlpha (a0 a1 a2 N_loc QP : ℝ) : ℝ :=
  (a2 + a1 / (QP * N_loc) + a0 / N_loc ^ 2) /
    (a2 + a1 * (QP / N_loc) + a0 * (QP / N_loc) ^ 2)

/-- Definitional equation for `printedScaleupAlpha`. -/
theorem printedScaleupAlpha_def (a0 a1 a2 N_loc QP : ℝ) :
    printedScaleupAlpha a0 a1 a2 N_loc QP =
      (a2 + a1 / (QP * N_loc) + a0 / N_loc ^ 2) /
        (a2 + a1 * (QP / N_loc) + a0 * (QP / N_loc) ^ 2) := rfl

@[simp, grind =]
theorem printedScaleupAlpha_apply (a0 a1 a2 N_loc QP : ℝ) :
    printedScaleupAlpha a0 a1 a2 N_loc QP =
      (a2 + a1 / (QP * N_loc) + a0 / N_loc ^ 2) /
        (a2 + a1 * (QP / N_loc) + a0 * (QP / N_loc) ^ 2) := rfl

/-- Erratum 7b disproof: `printedScaleupAlpha` disagrees with `weakScaleupAlpha` at
`(1, 1, 1, 2, 4)` and decays to `0` as `QP → ∞` whenever `a_0 ≠ 0`, violating `β ∈ (0, 1]`. -/
theorem printedScaleupAlpha_counterexample :
    printedScaleupAlpha 1 1 1 2 4 ≠
      weakScaleupAlpha (Polynomial.X ^ 2 + Polynomial.X + 1) 2 4 ∧
    Tendsto (fun QP : ℕ ↦ printedScaleupAlpha 1 0 1 2 QP) atTop (𝓝 0) := by
  constructor
  · rw [printedScaleupAlpha_def, weakScaleupAlpha_def]
    have hP : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) ≠ 0 := by
      intro h; have := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h; simp at this
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).natDegree = 2 := by
      compute_degree!
    have hev2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).eval 2 = 7 := by norm_num
    have hev8 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).eval (4 * 2) = 73 := by
      norm_num
    rw [ite_eq_right (not_or.mpr ⟨by decide, not_or.mpr ⟨hP, by rw [hev2]; norm_num⟩⟩),
      hdeg, hev2]
    norm_num [hev8]
  · have heq : (fun QP : ℕ ↦ printedScaleupAlpha 1 0 1 2 QP) =
        fun QP : ℕ ↦ (5 / 4 : ℝ) / (1 + (QP : ℝ) ^ 2 / 4) := by
      ext QP; rw [printedScaleupAlpha_def]; ring
    rw [heq]
    have hden : Tendsto (fun QP : ℕ ↦ 1 + (QP : ℝ) ^ 2 / 4) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num))
    exact tendsto_const_nhds.div_atTop hden

end ScaleUpAndLimits

/-! ### Surface-to-Volume Ratio, Scaling Tradeoffs & Measured Scale-Up (Erratum 7c) -/

section SurfaceToVolumeAndMeasured

/-- Surface-to-volume ratio theorem (`\label{surfacetovolume}`, `lines 1221–1234`) for a uniform
bidirectional decomposition: `S / V = 2 * (1 / D_t + 1 / D_s)`. -/
theorem ddSurfaceToVolume_of_uniform {g : UniformDecompGrid} (hg : g.IsUniform) :
    g.ddSurfaceToVolume = 2 * ((g.dtSteps : ℝ)⁻¹ + (g.dsNodes : ℝ)⁻¹) :=
  g.ddSurfaceToVolume_eq_of_isUniform hg

/-- Strong scaling (surface-to-volume): for fixed global size `(M, K)`, increasing subdomain counts
`(q₁, p₁) ≤ (q₂, p₂)` shrinks `(D_t, D_s)` and monotonically increases `ddSurfaceToVolume`. -/
theorem strong_scaling_surface_to_volume_mono {g₁ g₂ : UniformDecompGrid}
    (hg₁ : g₁.IsUniform) (hg₂ : g₂.IsUniform) (hM : g₁.M = g₂.M) (hK : g₁.K = g₂.K)
    (hq : g₁.q ≤ g₂.q) (hp : g₁.p ≤ g₂.p) :
    g₁.ddSurfaceToVolume ≤ g₂.ddSurfaceToVolume := by
  have hdt : g₂.dtSteps ≤ g₁.dtSteps := by
    by_contra hlt; push Not at hlt
    have h1 : g₂.q * g₂.dtSteps = g₁.q * g₁.dtSteps := by rw [← hg₁.2.2.2.2.1, ← hg₂.2.2.2.2.1, hM]
    have hlt2 : g₁.q * g₁.dtSteps < g₂.q * g₂.dtSteps :=
      lt_of_le_of_lt (Nat.mul_le_mul_right g₁.dtSteps hq) (Nat.mul_lt_mul_of_pos_left hlt hg₂.1)
    omega
  have hds : g₂.dsNodes ≤ g₁.dsNodes := by
    by_contra hlt; push Not at hlt
    have h1 : g₂.p * g₂.dsNodes = g₁.p * g₁.dsNodes := by rw [← hg₁.2.2.2.2.2, ← hg₂.2.2.2.2.2, hK]
    have hlt2 : g₁.p * g₁.dsNodes < g₂.p * g₂.dsNodes :=
      lt_of_le_of_lt (Nat.mul_le_mul_right g₁.dsNodes hp) (Nat.mul_lt_mul_of_pos_left hlt hg₂.2.1)
    omega
  rw [g₁.ddSurfaceToVolume_eq_of_isUniform hg₁, g₂.ddSurfaceToVolume_eq_of_isUniform hg₂]
  have hdtR : (g₁.dtSteps : ℝ)⁻¹ ≤ (g₂.dtSteps : ℝ)⁻¹ :=
    (inv_le_inv₀ (Nat.cast_pos.mpr hg₁.2.2.1) (Nat.cast_pos.mpr hg₂.2.2.1)).mpr
      (by exact_mod_cast hdt)
  have hdsR : (g₁.dsNodes : ℝ)⁻¹ ≤ (g₂.dsNodes : ℝ)⁻¹ :=
    (inv_le_inv₀ (Nat.cast_pos.mpr hg₁.2.2.2.1) (Nat.cast_pos.mpr hg₂.2.2.2.1)).mpr
      (by exact_mod_cast hds)
  linarith

/-- Strong scaling (scale-up): for fixed global complexity `P(N)` of a pure degree-`d` polynomial
(`1 < d`, `P(N) = c * N^d`) under fixed `N = QP * N_loc`, increasing `QP₁ < QP₂` strictly increases
the scale-up ratio `P(N) / (QP * P(N / QP)) = QP^{d-1}`. -/
theorem strong_scaling_monomial_scaleup_mono {d : ℕ} (hd : 1 < d) {c N : ℝ} (hc : 0 < c)
    (hN : 0 < N) {QP₁ QP₂ : ℕ} (hQP1 : 0 < QP₁) (hlt : QP₁ < QP₂) :
    scaleupFactor QP₁ (c * N ^ d) (c * (N / QP₁) ^ d) <
      scaleupFactor QP₂ (c * N ^ d) (c * (N / QP₂) ^ d) := by
  have hQP2 : 0 < QP₂ := lt_trans hQP1 hlt
  have hT1 : c * (N / QP₁) ^ d ≠ 0 :=
    (mul_pos hc (pow_pos (div_pos hN (Nat.cast_pos.mpr hQP1)) d)).ne'
  have hT2 : c * (N / QP₂) ^ d ≠ 0 :=
    (mul_pos hc (pow_pos (div_pos hN (Nat.cast_pos.mpr hQP2)) d)).ne'
  rw [scaleupFactor_eq_of_ne_zero hQP1 _ hT1, scaleupFactor_eq_of_ne_zero hQP2 _ hT2]
  have hid : ∀ {q : ℕ}, 0 < q → c * N ^ d / ((q : ℝ) * (c * (N / q) ^ d)) = (q : ℝ) ^ (d - 1) := by
    intro q hq
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hqpow : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
    rw [div_pow, hqpow]
    have hc0 : c ≠ 0 := hc.ne'
    have hN0 : N ^ d ≠ 0 := (pow_pos hN d).ne'
    have hqd0 : (q : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hq0
    field_simp
  rw [hid hQP1, hid hQP2]
  exact pow_lt_pow_left₀ (by exact_mod_cast hlt) (by positivity) (by omega)

/-- Weak scaling (surface-to-volume): for fixed subdomain count `(q, p)`, strictly increasing local
block sizes `(D_t, D_s)` strictly decreases `ddSurfaceToVolume`. -/
theorem weak_scaling_surface_to_volume_strict_anti {g₁ g₂ : UniformDecompGrid}
    (hg₁ : g₁.IsUniform) (hg₂ : g₂.IsUniform)
    (hdt : g₁.dtSteps < g₂.dtSteps) (hds : g₁.dsNodes < g₂.dsNodes) :
    g₂.ddSurfaceToVolume < g₁.ddSurfaceToVolume := by
  rw [g₁.ddSurfaceToVolume_eq_of_isUniform hg₁, g₂.ddSurfaceToVolume_eq_of_isUniform hg₂]
  have hdtR : (g₂.dtSteps : ℝ)⁻¹ < (g₁.dtSteps : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Nat.cast_pos.mpr hg₂.2.2.1) (Nat.cast_pos.mpr hg₁.2.2.1)).mpr
      (by exact_mod_cast hdt)
  have hdsR : (g₂.dsNodes : ℝ)⁻¹ < (g₁.dsNodes : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Nat.cast_pos.mpr hg₂.2.2.2.1) (Nat.cast_pos.mpr hg₁.2.2.2.1)).mpr
      (by exact_mod_cast hds)
  linarith

/-- Guarded measured parallel software scale-up incorporating local speedup `s_loc` (`line 1254`):
`T_flop / (QP * (T_flop / s_loc + T_oh))`. -/
noncomputable def parallelMeasuredScaleup (QP : ℕ) (s_loc T_flop T_oh : ℝ) : ℝ :=
  if QP = 0 ∨ s_loc = 0 ∨ T_flop / s_loc + T_oh = 0 then 0
  else T_flop / ((QP : ℝ) * (T_flop / s_loc + T_oh))

/-- Definitional equation for `parallelMeasuredScaleup`. -/
theorem parallelMeasuredScaleup_def (QP : ℕ) (s_loc T_flop T_oh : ℝ) :
    parallelMeasuredScaleup QP s_loc T_flop T_oh =
      if QP = 0 ∨ s_loc = 0 ∨ T_flop / s_loc + T_oh = 0 then 0
      else T_flop / ((QP : ℝ) * (T_flop / s_loc + T_oh)) := rfl

@[simp, grind =]
theorem parallelMeasuredScaleup_apply (QP : ℕ) (s_loc T_flop T_oh : ℝ) :
    parallelMeasuredScaleup QP s_loc T_flop T_oh =
      if QP = 0 ∨ s_loc = 0 ∨ T_flop / s_loc + T_oh = 0 then 0
      else T_flop / ((QP : ℝ) * (T_flop / s_loc + T_oh)) := rfl

/-- Exact overhead factorization (`\eqref{alpha}`): when `0 < QP`, `0 < s_loc`, `0 < T_flop`, and
`0 ≤ T_oh`, `parallelMeasuredScaleup QP s_loc T_flop T_oh = overheadAlpha s_loc (T_oh / T_flop) *
(1 / QP)`. At `s_loc = 1`, this reduces to `Defs.measuredScaleup`. -/
theorem parallelMeasuredScaleup_eq_overheadAlpha_mul {QP : ℕ} (hQP : 0 < QP)
    {s_loc T_flop T_oh : ℝ} (hs : 0 < s_loc) (hflop : 0 < T_flop) (hoh : 0 ≤ T_oh) :
    parallelMeasuredScaleup QP s_loc T_flop T_oh =
      overheadAlpha s_loc (T_oh / T_flop) * (1 / (QP : ℝ)) := by
  have hden0 : 0 < T_flop / s_loc + T_oh := add_pos_of_pos_of_nonneg (div_pos hflop hs) hoh
  have hden1 : 0 < 1 + s_loc * (T_oh / T_flop) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le (div_nonneg hoh hflop.le))
  rw [parallelMeasuredScaleup_def,
    ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hs.ne', hden0.ne'⟩⟩),
    overheadAlpha_def, ite_eq_right hden1.ne']
  have hQP0 : (QP : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQP).ne'
  field_simp

/-- Multiplicative relation `\eqref{Eq_relScale}` against general ideal scale-up `Sc`:
if `T_G = QP * Sc * T_flop` and local parallel runtime is `T_flop / s_loc + T_oh`, then
`scaleupFactor QP T_G (T_flop / s_loc + T_oh) = overheadAlpha s_loc (T_oh / T_flop) * Sc`. -/
theorem scaleup_parallel_eq_overheadAlpha_mul {QP : ℕ} (hQP : 0 < QP)
    {s_loc T_flop T_oh Sc : ℝ} (hs : 0 < s_loc) (hflop : 0 < T_flop) (hoh : 0 ≤ T_oh) :
    scaleupFactor QP ((QP : ℝ) * Sc * T_flop) (T_flop / s_loc + T_oh) =
      overheadAlpha s_loc (T_oh / T_flop) * Sc := by
  have hden0 : 0 < T_flop / s_loc + T_oh := add_pos_of_pos_of_nonneg (div_pos hflop hs) hoh
  have hden1 : 0 < 1 + s_loc * (T_oh / T_flop) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le (div_nonneg hoh hflop.le))
  rw [scaleupFactor_eq_of_ne_zero hQP _ hden0.ne', overheadAlpha_def, ite_eq_right hden1.ne']
  have hQP0 : (QP : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQP).ne'
  field_simp

/-- Repaired measured scale-up interval (`lines 1270–1278`, Erratum 7c): under `1 < s_loc ≤ QP`,
low relative overhead `0 ≤ sv < 1 - 1 / s_loc`, positive `Sc`, and `s_loc < QP ∨ 0 < sv`, the
factor `overheadAlpha s_loc sv * Sc` lies strictly in `(Sc, QP * Sc)`. -/
theorem measured_scaleup_interval_of_speedup {QP : ℕ} {s_loc sv Sc : ℝ}
    (hs1 : 1 < s_loc) (hsQP : s_loc ≤ QP) (hsv0 : 0 ≤ sv) (hsv1 : sv < 1 - 1 / s_loc)
    (hstrict : s_loc < QP ∨ 0 < sv) (hSc : 0 < Sc) :
    Sc < overheadAlpha s_loc sv * Sc ∧ overheadAlpha s_loc sv * Sc < (QP : ℝ) * Sc := by
  have hlow : 1 < overheadAlpha s_loc sv := one_lt_overheadAlpha hs1 hsv0 hsv1
  have hhigh : overheadAlpha s_loc sv < (QP : ℝ) := by
    rcases hstrict with hlt | hsvPos
    · have hs0 : 0 < s_loc := by linarith
      have hden : 0 < 1 + s_loc * sv := by nlinarith
      have hle : overheadAlpha s_loc sv ≤ s_loc := by
        rw [overheadAlpha_def, ite_eq_right hden.ne', div_le_iff₀ hden]
        exact le_mul_of_one_le_right hs0.le (le_add_of_nonneg_right (mul_nonneg hs0.le hsv0))
      exact hle.trans_lt hlt
    · exact (overheadAlpha_lt_of_one_lt (by linarith) hsvPos).trans_le hsQP
  exact ⟨lt_mul_of_one_lt_left hSc hlow, mul_lt_mul_of_pos_right hhigh hSc⟩

/-- Erratum 7c disproof: `s_loc ∈ [1, QP]` fails the lower bound `Sc < overheadAlpha * Sc` both
at `s_loc = 1` (`sv > 0` gives `< Sc`) and under high overhead `sv ≥ 1 - 1 / s_loc`, and fails the
strict upper bound `< QP * Sc` at `s_loc = QP, sv = 0`. -/
theorem measured_scaleup_interval_counterexample :
    (∀ Sc > 0, overheadAlpha 1 (1 / 2) * Sc < Sc) ∧
    (∀ Sc > 0, overheadAlpha 2 (1 / 2) * Sc = Sc) ∧
    (∀ Sc : ℝ, overheadAlpha 4 0 * Sc = (4 : ℝ) * Sc) := by
  refine ⟨fun Sc hSc ↦ ?_, fun Sc _ ↦ ?_, fun Sc ↦ ?_⟩
  · exact mul_lt_of_lt_one_left hSc (overheadAlpha_lt_one_of_one (by norm_num))
  · rw [overheadAlpha_def, ite_eq_right (by norm_num)]; norm_num
  · rw [overheadAlpha_def, ite_eq_right (by norm_num)]; norm_num

/-- Non-degenerate intended-domain witness matching Table `\label{my-label2}` and the Section 7 SWE
GPU configuration (`n_loc = 32`, `QP = 64 = 8 * 8`, `D_t = 32`, `D_s = 3072 = 32 * 32 * 3`,
`s_loc = 15.3`, quadratic complexity polynomial `P(x) = 2x^2 + 3x + 5`), verifying all joint
uniform-grid, scale-up, attenuation, surface-to-volume, and overhead-interval bounds. -/
theorem exists_performance_swe_witness :
    ∃ (g : UniformDecompGrid) (P : Polynomial ℝ),
      g.IsUniform ∧ g.subdomainCount = 64 ∧ g.localNodes = 98304 ∧
      g.ddSurfaceToVolume = 2 * ((32 : ℝ)⁻¹ + (3072 : ℝ)⁻¹) ∧
      weakScaleupAlpha P (g.localNodes : ℝ) g.subdomainCount ∈ Set.Ioo 0 1 ∧
      (1 : ℝ) * (15.3 : ℝ) ∈ Set.Ioo 1 (64 : ℝ) ∧
      (1 : ℝ) < overheadAlpha 15.3 0.05 * 1 ∧
      overheadAlpha 15.3 0.05 * 1 < (64 : ℝ) * 1 := by
  let g : UniformDecompGrid :=
    { M := 256, K := 24576, q := 8, p := 8, dtSteps := 32, dsNodes := 3072 }
  let P : Polynomial ℝ :=
    Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hg : g.IsUniform := by
    rw [g.isUniform_iff]; dsimp only [g]
    exact ⟨by omega, by omega, by omega, by omega, by norm_num, by norm_num⟩
  have hsub : g.subdomainCount = 64 := by rw [g.subdomainCount_def]; norm_num [g]
  have hloc : g.localNodes = 98304 := by rw [g.localNodes_def]; norm_num [g]
  have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hc0 : P.coeff 0 = 5 := by simp [P]
  have hc1 : P.coeff 1 = 3 := by simp [P]
  have hc2 : P.coeff 2 = 2 := by simp [P]
  have hlead : 0 < P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, hc2]; norm_num
  have hc : ∀ k, 0 ≤ P.coeff k := fun k ↦ by
    rcases lt_trichotomy k 2 with hk | rfl | hk
    · interval_cases k <;> [rw [hc0]; rw [hc1]] <;> norm_num
    · rw [hc2]; norm_num
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk)]
  have hlow : ∃ k < P.natDegree, 0 < P.coeff k := ⟨0, by omega, by rw [hc0]; norm_num⟩
  have hlocPos : (0 : ℝ) < (g.localNodes : ℝ) := by rw [hloc]; norm_num
  have hsubPos : 0 < g.subdomainCount := by rw [hsub]; omega
  have hsub1 : 1 < g.subdomainCount := by rw [hsub]; omega
  have hα : weakScaleupAlpha P (g.localNodes : ℝ) g.subdomainCount ∈ Set.Ioo 0 1 :=
    ⟨weakScaleupAlpha_pos hlead hc hlocPos hsubPos,
      weakScaleupAlpha_lt_one hlead hc hlocPos hsub1 hlow⟩
  have hoh := measured_scaleup_interval_of_speedup (QP := 64) (s_loc := 15.3) (sv := 0.05)
    (Sc := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num)
  refine ⟨g, P, hg, hsub, hloc, ?_, hα, ⟨by norm_num, by norm_num⟩, hoh.1, hoh.2⟩
  simpa [g] using ddSurfaceToVolume_of_uniform hg

end SurfaceToVolumeAndMeasured

end Papers.arxiv_2205_06649

end
