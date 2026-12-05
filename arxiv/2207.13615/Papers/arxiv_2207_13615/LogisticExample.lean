module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2207_13615.Defs
public import Papers.arxiv_2207_13615.JacobiIdentities
public import Papers.arxiv_2207_13615.HamiltonianODE
public import Papers.arxiv_2207_13615.PeriodicDDE

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Logistic Distributed Delay Differential Equation: Explicit Period-2 Solutions

Explicit elliptic solutions, hyperbolic Hamiltonian correspondence, minimal-period and non-constant
period-2 characterizations, SSPS nonexistence verification, and counterexamples to unguarded
literal readings for `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` with `r > 0`
(`main.tex`, `arXiv:2207.13615v3`, Section 5.2 and Appendix C.2).

## Main declarations

* Explicit profiles (`Papers.arxiv_2207_13615`): `logisticU`, `logisticU_def`, `logisticU_zero`,
  `logisticW`, `logisticW_def`, `logisticW_neg`, `logisticY`, `logisticY_def`, `logisticY_zero`,
  `logisticSumConst`, `logisticSumConst_def`, `logisticSumConst_neg`, `logisticSol`,
  `logisticSol_def`, `logisticSol_neg`, `logisticSol_eq_logisticW_add`.
* Appendix C.2 elliptic lemma: `Papers.arxiv_2207_13615.logisticU_solves_eq_ueq2`.
* Section 5.2 Hamiltonian correspondence & period condition:
  `isSol_exp_sub_one_mul_iff_logistic`, `oddSignCond_sinh_mul`, `locallyLipschitzOn_sinh_mul`,
  `sinh_half_logisticW`, `logisticWY_isHamSol`, `eq_logisticWY_of_isHamSol`,
  `isLeast_periodic_logisticWY_iff`.
* SSPS nonexistence, half-period sum, counterexamples, and non-vacuity witnesses:
  `not_isSSPS_exp_sub_one_mul`, `thm_Ex2_trivial_const_counterexample`,
  `thm_Ex2_standing_nonvacuity`, `thm_Ex2_lipschitz_domain_nonvacuity`,
  `logisticSol_add_sub_one_eq`.
* Section 5.2 integral identity and period-`2` classifications:
  `integral_logisticSol_exp_sub_one`, `integral_logisticSol_neg_exp_sub_one`, `isSol_logisticSol`,
  `isSol_logisticDDE_exp_logisticSol`, `eq_shift_logisticSol_of_isSol`,
  `exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff`, `thm_Ex2_repaired`,
  `exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff`, `thm_Ex2_nonconst`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Appendix C.2:
    `logisticU`, `logisticU_solves_eq_ueq2`.
  - Section 5.2:
    `isSol_exp_sub_one_mul_iff_logistic`, `logisticW`, `logisticY`, `oddSignCond_sinh_mul`,
    `locallyLipschitzOn_sinh_mul`, `sinh_half_logisticW`, `logisticWY_isHamSol`,
    `eq_logisticWY_of_isHamSol`, `isLeast_periodic_logisticWY_iff`.
  - Section 5.2:
    `logisticSumConst`, `logisticSol`, `not_isSSPS_exp_sub_one_mul`, `logisticSol_add_sub_one_eq`,
    `integral_logisticSol_exp_sub_one`, `isSol_logisticSol`, `isSol_logisticDDE_exp_logisticSol`,
    `eq_shift_logisticSol_of_isSol`, `exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff`,
    `thm_Ex2_repaired`, `exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff`,
    `thm_Ex2_nonconst`.

## Formalization notes

* In `arXiv:2207.13615v3` (Section 5.2, `main.tex:713-726`), Theorem
  `\label{thm:Ex2}` characterizes period-`2` solutions satisfying `x(t) + x(t - 1) = c` for some
  `c : ℝ`, noting at `main.tex:636` that `f(x) = r (e^x - 1)` is not odd
  (`not_isSSPS_exp_sub_one_mul`, `logisticSol_add_sub_one_eq`, `logisticSumConst_neg`).
* Under the unguarded literal reading of Definition 1 (`main.tex:194-197`, `Function.Periodic x 2`
  without excluding constants or requiring minimal period `2`), the zero equilibrium `x ≡ 0`
  satisfies `IsSol`, `Function.Periodic · 2`, and `x(t) + x(t - 1) = 0` for all `r > 0` (including
  `r = 1 < π² / 2`), and for `r = 50 > 9 π² / 2` odd-harmonic rescalings
  `t ↦ logisticSol k (3 * t)` satisfy `IsSol`, `Function.Periodic · 2`, and
  `x(t) + x(t - 1) = c` with minimal positive period `2 / 3` rather than `2`
  (`thm_Ex2_trivial_const_counterexample`).
* Excluding constant solutions restores the threshold equivalence `↔ π² / 2 < r`
  (`exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff`, `thm_Ex2_nonconst`), and requiring
  minimal positive period `2` yields full existence and uniqueness up to time translation
  (`exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff`, `thm_Ex2_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-! ### 1. Definitions & API -/

/-- Auxiliary elliptic cosine profile `u(t) = α cn(β t, k)` for the transformed logistic
Hamiltonian system. -/
noncomputable def logisticU (α β k t : ℝ) : ℝ :=
  α * TauCeti.Real.jacobiCn k (β * t)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.logisticU`. -/
theorem logisticU_def (α β k t : ℝ) :
    logisticU α β k t = α * TauCeti.Real.jacobiCn k (β * t) :=
  rfl

/-- Evaluation of `Papers.arxiv_2207_13615.logisticU` at `t = 0`. -/
@[simp]
theorem logisticU_zero (α β k : ℝ) : logisticU α β k 0 = α := by
  simp only [logisticU_def, mul_zero, TauCeti.Real.jacobiCn_zero, mul_one]

/-- First component `w(t) = log((dn(β t, k) + k cn(β t, k)) / (dn(β t, k) - k cn(β t, k)))`
of the hyperbolic Hamiltonian orbit. -/
noncomputable def logisticW (β k t : ℝ) : ℝ :=
  Real.log ((TauCeti.Real.jacobiDn k (β * t) + k * TauCeti.Real.jacobiCn k (β * t)) /
    (TauCeti.Real.jacobiDn k (β * t) - k * TauCeti.Real.jacobiCn k (β * t)))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.logisticW`. -/
theorem logisticW_def (β k t : ℝ) :
    logisticW β k t =
      Real.log ((TauCeti.Real.jacobiDn k (β * t) + k * TauCeti.Real.jacobiCn k (β * t)) /
        (TauCeti.Real.jacobiDn k (β * t) - k * TauCeti.Real.jacobiCn k (β * t))) :=
  rfl

/-- Evenness of `Papers.arxiv_2207_13615.logisticW` in `t`. -/
theorem logisticW_neg (β k t : ℝ) : logisticW β k (-t) = logisticW β k t := by
  simp only [logisticW_def, mul_neg, TauCeti.Real.jacobiDn_neg, TauCeti.Real.jacobiCn_neg]

/-- Second component `y(t) = 2 β k sn(β t, k)` of the hyperbolic Hamiltonian orbit. -/
noncomputable def logisticY (β k t : ℝ) : ℝ :=
  2 * β * k * TauCeti.Real.jacobiSn k (β * t)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.logisticY`. -/
theorem logisticY_def (β k t : ℝ) :
    logisticY β k t = 2 * β * k * TauCeti.Real.jacobiSn k (β * t) :=
  rfl

/-- Evaluation of `Papers.arxiv_2207_13615.logisticY` at `t = 0`. -/
@[simp]
theorem logisticY_zero (β k : ℝ) : logisticY β k 0 = 0 := by
  simp only [logisticY_def, mul_zero, TauCeti.Real.jacobiSn_zero]

/-- Constant half-period sum `c(k) = 2 log(K(k)(1 - k²) / (2 E(k) - K(k)(1 - k²)))` for the
period-`2` solution `logisticSol k`. -/
noncomputable def logisticSumConst (k : ℝ) : ℝ :=
  2 * Real.log (TauCeti.Real.legendreK k * (1 - k ^ 2) /
    (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2)))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.logisticSumConst`. -/
theorem logisticSumConst_def (k : ℝ) :
    logisticSumConst k =
      2 * Real.log (TauCeti.Real.legendreK k * (1 - k ^ 2) /
        (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2))) :=
  rfl

/-- Helper positivity bounds for `k ∈ (0, 1)`. -/
private lemma logistic_param_bounds {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    k ^ 2 < 1 ∧ 0 < 1 - k ^ 2 ∧ 0 < TauCeti.Real.legendreK k ∧
      0 < TauCeti.Real.legendreK k * (1 - k ^ 2) ∧
      TauCeti.Real.legendreK k * (1 - k ^ 2) <
        2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2) ∧
      0 < 2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk2
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk2
  have hKE := one_sub_sq_mul_legendreK_lt_legendreEc hk.1.ne' hk2
  have hnum : 0 < TauCeti.Real.legendreK k * (1 - k ^ 2) := mul_pos hK h1k
  have hlt : TauCeti.Real.legendreK k * (1 - k ^ 2) <
      2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2) := by
    linarith
  exact ⟨hk2, h1k, hK, hnum, hlt, lt_trans hnum hlt⟩

/-- Strict negativity of `Papers.arxiv_2207_13615.logisticSumConst k` for `k ∈ (0, 1)`. -/
theorem logisticSumConst_neg {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    logisticSumConst k < 0 := by
  obtain ⟨_, _, _, hnum, hlt, hden⟩ := logistic_param_bounds hk
  rw [logisticSumConst_def]
  have hdiv_pos : 0 < TauCeti.Real.legendreK k * (1 - k ^ 2) /
      (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2)) :=
    div_pos hnum hden
  have hdiv_lt : TauCeti.Real.legendreK k * (1 - k ^ 2) /
      (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2)) < 1 :=
    (div_lt_one hden).mpr hlt
  have hlog : Real.log (TauCeti.Real.legendreK k * (1 - k ^ 2) /
      (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2))) < 0 :=
    Real.log_neg hdiv_pos hdiv_lt
  linarith

/-- Value of `exp (logisticSumConst k / 2)` for `k ∈ (0, 1)`. -/
private lemma exp_half_logisticSumConst {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (logisticSumConst k / 2) =
      TauCeti.Real.legendreK k * (1 - k ^ 2) /
        (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2)) := by
  obtain ⟨_, _, _, hnum, _, hden⟩ := logistic_param_bounds hk
  rw [logisticSumConst_def]
  have hhalf : 2 * Real.log (TauCeti.Real.legendreK k * (1 - k ^ 2) /
      (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2))) / 2 =
      Real.log (TauCeti.Real.legendreK k * (1 - k ^ 2) /
        (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2))) := by
    ring
  rw [hhalf, Real.exp_log (div_pos hnum hden)]

/-- Explicit period-`2` solution `x(t)` of the logistic distributed delay differential equation for
elliptic modulus `k ∈ (0, 1)`. -/
noncomputable def logisticSol (k t : ℝ) : ℝ :=
  Real.log (TauCeti.Real.legendreK k *
    (TauCeti.Real.jacobiDn k (2 * TauCeti.Real.legendreK k * t) +
      k * TauCeti.Real.jacobiCn k (2 * TauCeti.Real.legendreK k * t)) ^ 2 /
    (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2)))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.logisticSol`. -/
theorem logisticSol_def (k t : ℝ) :
    logisticSol k t =
      Real.log (TauCeti.Real.legendreK k *
        (TauCeti.Real.jacobiDn k (2 * TauCeti.Real.legendreK k * t) +
          k * TauCeti.Real.jacobiCn k (2 * TauCeti.Real.legendreK k * t)) ^ 2 /
        (2 * TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k * (1 - k ^ 2))) :=
  rfl

/-- Evenness of `Papers.arxiv_2207_13615.logisticSol` in `t`. -/
theorem logisticSol_neg (k t : ℝ) : logisticSol k (-t) = logisticSol k t := by
  simp only [logisticSol_def, mul_neg, TauCeti.Real.jacobiDn_neg, TauCeti.Real.jacobiCn_neg]

/-- Decomposition `logisticSol k t = logisticW (2 * K(k)) k t + logisticSumConst k / 2` for
`k ∈ (0, 1)`. -/
theorem logisticSol_eq_logisticW_add {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    logisticSol k t = logisticW (2 * TauCeti.Real.legendreK k) k t + logisticSumConst k / 2 := by
  obtain ⟨hk2, h1k, hK, _, _, hden⟩ := logistic_param_bounds hk
  set K := TauCeti.Real.legendreK k
  set E := TauCeti.Real.legendreEc k
  set d := TauCeti.Real.jacobiDn k (2 * K * t)
  set c := TauCeti.Real.jacobiCn k (2 * K * t)
  have hadd : 0 < d + k * c := jacobiDn_add_mul_jacobiCn_pos hk2 (2 * K * t)
  have hsub : 0 < d - k * c := jacobiDn_sub_mul_jacobiCn_pos hk2 (2 * K * t)
  have hprod : (d + k * c) * (d - k * c) = 1 - k ^ 2 := by
    have hsq := jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk2.le (2 * K * t)
    dsimp [d, c]
    linarith [show (d + k * c) * (d - k * c) = d ^ 2 - k ^ 2 * c ^ 2 from by ring]
  have h1 : 0 < (d + k * c) / (d - k * c) := div_pos hadd hsub
  have h2 : 0 < K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2)) :=
    div_pos (mul_pos hK h1k) hden
  rw [logisticSol_def, logisticW_def, logisticSumConst_def]
  have hhalf : 2 * Real.log (K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2))) / 2 =
      Real.log (K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2))) := by
    ring
  change Real.log (K * (d + k * c) ^ 2 / (2 * E - K * (1 - k ^ 2))) =
    Real.log ((d + k * c) / (d - k * c)) +
      2 * Real.log (K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2))) / 2
  rw [hhalf, ← Real.log_mul h1.ne' h2.ne']
  congr 1
  rw [← hprod]
  field_simp [hsub.ne', hden.ne']

/-! ### 2. Appendix C.2 Lemma -/

/-- For `γ > 0` and `α > 0`, `logisticU α β k` with `β = √(2 γ (1 + α²))` and
`k = α / √(1 + α²) ∈ (0, 1)` satisfies `(u')² = 2 γ (1 + u²)(α² - u²)`, `u(0) = α`, and has
minimal positive period `4 K(k) / β`. -/
theorem logisticU_solves_eq_ueq2 {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    let β := Real.sqrt (2 * γ * (1 + α ^ 2))
    let k := α / Real.sqrt (1 + α ^ 2)
    k ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t : ℝ, HasDerivAt (logisticU α β k)
        (-α * β * TauCeti.Real.jacobiSn k (β * t) * TauCeti.Real.jacobiDn k (β * t)) t) ∧
      (∀ t : ℝ, (deriv (logisticU α β k) t) ^ 2 =
        2 * γ * (1 + logisticU α β k t ^ 2) * (α ^ 2 - logisticU α β k t ^ 2)) ∧
      logisticU α β k 0 = α ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (logisticU α β k) p}
        (4 * TauCeti.Real.legendreK k / β) := by
  intro β k
  have h1α : 0 < 1 + α ^ 2 := by positivity
  have hsqrt1α_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr h1α
  have hα_lt_sqrt : α < Real.sqrt (1 + α ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hk_mem : k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα hsqrt1α_pos, (div_lt_one hsqrt1α_pos).mpr hα_lt_sqrt⟩
  have hk2 : k ^ 2 < 1 := by nlinarith [hk_mem.1, hk_mem.2]
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hderiv : ∀ t : ℝ, HasDerivAt (logisticU α β k)
      (-α * β * TauCeti.Real.jacobiSn k (β * t) * TauCeti.Real.jacobiDn k (β * t)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul β
    have hcn := ((TauCeti.Real.hasDerivAt_jacobiCn hk2 (β * t)).comp t hlin).const_mul α
    refine (hcn.congr_of_eventuallyEq (.of_forall fun u ↦ (logisticU_def α β k u).symm)).congr_deriv
      ?_
    ring
  have hode : ∀ t : ℝ, (deriv (logisticU α β k) t) ^ 2 =
      2 * γ * (1 + logisticU α β k t ^ 2) * (α ^ 2 - logisticU α β k t ^ 2) := by
    intro t
    rw [(hderiv t).deriv, logisticU_def]
    have hsn2 : TauCeti.Real.jacobiSn k (β * t) ^ 2 =
        1 - TauCeti.Real.jacobiCn k (β * t) ^ 2 := by
      linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (β * t)]
    have hdn2 : TauCeti.Real.jacobiDn k (β * t) ^ 2 =
        1 - k ^ 2 * TauCeti.Real.jacobiSn k (β * t) ^ 2 :=
      TauCeti.Real.jacobiDn_sq hk2.le (β * t)
    have hβ2 : β ^ 2 = 2 * γ * (1 + α ^ 2) := Real.sq_sqrt (by positivity)
    have hk2_eq : k ^ 2 = α ^ 2 / (1 + α ^ 2) := by
      dsimp [k]
      rw [div_pow, Real.sq_sqrt h1α.le]
    calc
      (-α * β * TauCeti.Real.jacobiSn k (β * t) * TauCeti.Real.jacobiDn k (β * t)) ^ 2
          = α ^ 2 * β ^ 2 * TauCeti.Real.jacobiSn k (β * t) ^ 2 *
              TauCeti.Real.jacobiDn k (β * t) ^ 2 := by ring
      _ = α ^ 2 * (2 * γ * (1 + α ^ 2)) * (1 - TauCeti.Real.jacobiCn k (β * t) ^ 2) *
            (1 - (α ^ 2 / (1 + α ^ 2)) * (1 - TauCeti.Real.jacobiCn k (β * t) ^ 2)) := by
          rw [hdn2, hsn2, hβ2, hk2_eq]
      _ = 2 * γ * (1 + (α * TauCeti.Real.jacobiCn k (β * t)) ^ 2) *
            (α ^ 2 - (α * TauCeti.Real.jacobiCn k (β * t)) ^ 2) := by
          field_simp [h1α.ne']
          ring
  have hper : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (logisticU α β k) p}
      (4 * TauCeti.Real.legendreK k / β) := by
    have hcn_per := isLeast_periodic_comp_mul (isLeast_jacobiCn_period hk2) hβ_pos
    have heq_per : ∀ p : ℝ,
        Function.Periodic (logisticU α β k) p ↔
          Function.Periodic (fun t ↦ TauCeti.Real.jacobiCn k (β * t)) p := by
      intro p
      constructor <;> intro hp t
      · exact mul_left_cancel₀ hα.ne' (by simpa only [logisticU_def] using hp t)
      · simp only [logisticU_def, hp t]
    simpa only [heq_per] using hcn_per
  exact ⟨hk_mem, hderiv, hode, logisticU_zero α β k, hper⟩

/-! ### 3. Section 5.2 Hyperbolic Hamiltonian ODE and Period Condition -/

/-- Change-of-variables equivalence (`u(t) = e^{x(t)}`) between the distributed DDE
`x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` and the logistic distributed DDE
`u'(t) = r u(t) (1 - ∫_{0}^{1} u(t-s) ds)` (Section 5.2). -/
theorem isSol_exp_sub_one_mul_iff_logistic (r : ℝ) (x : ℝ → ℝ) :
    IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (x s))
        (r * Real.exp (x t) * (1 - ∫ s in (0 : ℝ)..1, Real.exp (x (t - s)))) t := by
  constructor
  · intro hx t
    have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (x s)) :=
      Real.continuous_exp.comp hx.continuous
    have hint_sub : (∫ s in (0 : ℝ)..1, (Real.exp (x (t - s)) - 1)) =
        (∫ s in (0 : ℝ)..1, Real.exp (x (t - s))) - 1 := by
      have h := intervalIntegral.integral_sub
        ((hcont_exp.comp ((continuous_const (y := t)).sub continuous_id)).intervalIntegrable
          (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one] using h
    refine ((hx t).2).exp.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul, hint_sub]
    ring
  · intro hd t
    refine ⟨Set.mem_univ _, ?_⟩
    have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (x s)) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
    have hint_sub : (∫ s in (0 : ℝ)..1, (Real.exp (x (t - s)) - 1)) =
        (∫ s in (0 : ℝ)..1, Real.exp (x (t - s))) - 1 := by
      have h := intervalIntegral.integral_sub
        ((hcont_exp.comp ((continuous_const (y := t)).sub continuous_id)).intervalIntegrable
          (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one] using h
    have hlog : HasDerivAt x
        ((r * Real.exp (x t) * (1 - ∫ s in (0 : ℝ)..1, Real.exp (x (t - s)))) /
          Real.exp (x t)) t :=
      ((hd t).log (Real.exp_pos (x t)).ne').congr_of_eventuallyEq
        (.of_forall fun s ↦ (Real.log_exp (x s)).symm)
    refine hlog.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul, hint_sub]
    field_simp [(Real.exp_pos (x t)).ne']
    ring

/-- For `γ > 0`, `w ↦ γ * Real.sinh w` satisfies the odd sign condition `(H)` on `ℝ`. -/
theorem oddSignCond_sinh_mul {γ : ℝ} (hγ : 0 < γ) :
    OddSignCond (fun w ↦ γ * Real.sinh w) Set.univ := by
  refine ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro w _
    dsimp only
    rw [Real.sinh_neg, mul_neg]
  · intro w _ hw0
    rcases lt_or_gt_of_ne hw0 with hw_neg | hw_pos
    · have hsinh : Real.sinh w < 0 := Real.sinh_neg_iff.mpr hw_neg
      exact mul_pos_of_neg_of_neg hw_neg (mul_neg_of_pos_of_neg hγ hsinh)
    · have hsinh : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw_pos
      exact mul_pos hw_pos (mul_pos hγ hsinh)

/-- For any `γ : ℝ`, `w ↦ γ * Real.sinh w` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitzOn_sinh_mul (γ : ℝ) :
    LocallyLipschitzOn Set.univ (fun w ↦ γ * Real.sinh w) := by
  have hloc : LocallyLipschitz (fun w : ℝ ↦ γ * Real.sinh w) := by
    intro w₀
    let K : ℝ≥0 := ‖γ‖₊ * ⟨Real.cosh (|w₀| + 1), (Real.cosh_pos _).le⟩
    refine ⟨K, Metric.ball w₀ 1, Metric.ball_mem_nhds w₀ zero_lt_one, ?_⟩
    refine (convex_ball w₀ 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun y _ ↦ ((Real.hasDerivAt_sinh y).const_mul γ).hasDerivWithinAt)
      (fun y hy ↦ ?_)
    have hy_abs : |y| ≤ |w₀| + 1 := by
      have hd : |y - w₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
      calc
        |y| = |(y - w₀) + w₀| := by ring_nf
        _ ≤ |y - w₀| + |w₀| := abs_add_le _ _
        _ ≤ 1 + |w₀| := by linarith
        _ = |w₀| + 1 := by ring
    have hcosh_le : Real.cosh y ≤ Real.cosh (|w₀| + 1) := by
      rw [← Real.cosh_abs y]
      exact Real.cosh_le_cosh.mpr
        (by rwa [abs_abs, abs_of_nonneg (by positivity : 0 ≤ |w₀| + 1)])
    rw [← NNReal.coe_le_coe]
    change ‖γ * Real.cosh y‖ ≤ ‖γ‖ * Real.cosh (|w₀| + 1)
    rw [norm_mul, Real.norm_of_nonneg (Real.cosh_pos y).le]
    exact mul_le_mul_of_nonneg_left hcosh_le (norm_nonneg γ)
  exact hloc.locallyLipschitzOn

/-- Half-argument hyperbolic values of `logisticW` for `k ^ 2 < 1`. -/
private lemma sinh_cosh_half_logisticW {k : ℝ} (hk : k ^ 2 < 1) (β t : ℝ) :
    Real.sinh (logisticW β k t / 2) =
        (k / Real.sqrt (1 - k ^ 2)) * TauCeti.Real.jacobiCn k (β * t) ∧
      Real.cosh (logisticW β k t / 2) =
        TauCeti.Real.jacobiDn k (β * t) / Real.sqrt (1 - k ^ 2) := by
  set d := TauCeti.Real.jacobiDn k (β * t)
  set c := TauCeti.Real.jacobiCn k (β * t)
  set r := Real.sqrt (1 - k ^ 2)
  have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1k
  have hr2 : r ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k.le
  have hadd : 0 < d + k * c := jacobiDn_add_mul_jacobiCn_pos hk (β * t)
  have hsub : 0 < d - k * c := jacobiDn_sub_mul_jacobiCn_pos hk (β * t)
  have hprod : (d + k * c) * (d - k * c) = 1 - k ^ 2 := by
    have hsq := jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le (β * t)
    dsimp [d, c]
    linarith [show (d + k * c) * (d - k * c) = d ^ 2 - k ^ 2 * c ^ 2 from by ring]
  have hsq_eq : (d + k * c) / (d - k * c) = ((d + k * c) / r) ^ 2 := by
    rw [div_pow, hr2, ← hprod]
    field_simp [hadd.ne', hsub.ne']
  have hw_half : logisticW β k t / 2 = Real.log ((d + k * c) / r) := by
    rw [logisticW_def]
    change Real.log ((d + k * c) / (d - k * c)) / 2 = Real.log ((d + k * c) / r)
    rw [hsq_eq, Real.log_pow]
    ring
  have hexp_pos : Real.exp (logisticW β k t / 2) = (d + k * c) / r := by
    rw [hw_half, Real.exp_log (div_pos hadd hr_pos)]
  have hexp_neg : Real.exp (-(logisticW β k t / 2)) = (d - k * c) / r := by
    rw [Real.exp_neg, hexp_pos, inv_div, div_eq_div_iff hadd.ne' hr_pos.ne']
    linarith [show r * r = r ^ 2 from (sq r).symm, hr2, hprod]
  constructor
  · rw [Real.sinh_eq, hexp_pos, hexp_neg]
    ring
  · rw [Real.cosh_eq, hexp_pos, hexp_neg]
    ring

/-- Half-argument hyperbolic sine identity `sinh (logisticW β k t / 2) = (k / √(1 - k²)) cn(β t, k)`
for `k ∈ (0, 1)`. -/
theorem sinh_half_logisticW {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (β t : ℝ) :
    Real.sinh (logisticW β k t / 2) =
      (k / Real.sqrt (1 - k ^ 2)) * TauCeti.Real.jacobiCn k (β * t) :=
  (sinh_cosh_half_logisticW (by nlinarith [hk.1, hk.2]) β t).1

/-- For any `β`, `k` with `k ^ 2 < 1`, `(logisticW β k, logisticY β k)` solves the hyperbolic
Hamiltonian ODE system with parameter `γ = β ^ 2 * (1 - k ^ 2) / 2`. -/
private lemma logisticWY_isHamSol_of_sq_lt_one {k : ℝ} (hk : k ^ 2 < 1) (β : ℝ) :
    IsHamSol (fun w ↦ (β ^ 2 * (1 - k ^ 2) / 2) * Real.sinh w) Set.univ
      (logisticW β k) (logisticY β k) := by
  intro t
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul β
    set d := fun u : ℝ ↦ TauCeti.Real.jacobiDn k (β * u)
    set c := fun u : ℝ ↦ TauCeti.Real.jacobiCn k (β * u)
    set s := fun u : ℝ ↦ TauCeti.Real.jacobiSn k (β * u)
    have hd : HasDerivAt d (-k ^ 2 * s t * c t * β) t :=
      (TauCeti.Real.hasDerivAt_jacobiDn hk (β * t)).comp t hlin
    have hc : HasDerivAt c (-s t * d t * β) t :=
      (TauCeti.Real.hasDerivAt_jacobiCn hk (β * t)).comp t hlin
    have hadd_pos : 0 < d t + k * c t := jacobiDn_add_mul_jacobiCn_pos hk (β * t)
    have hsub_pos : 0 < d t - k * c t := jacobiDn_sub_mul_jacobiCn_pos hk (β * t)
    have hf1 : HasDerivAt (fun u ↦ d u + k * c u)
        (-k ^ 2 * s t * c t * β + k * (-s t * d t * β)) t :=
      hd.add (hc.const_mul k)
    have hf2 : HasDerivAt (fun u ↦ d u - k * c u)
        (-k ^ 2 * s t * c t * β - k * (-s t * d t * β)) t :=
      hd.sub (hc.const_mul k)
    have hlog1 := hf1.log hadd_pos.ne'
    have hlog2 := hf2.log hsub_pos.ne'
    have hdiff := (hlog1.fun_sub hlog2).congr_of_eventuallyEq (f₁ := logisticW β k)
      (.of_forall fun u ↦ by
        rw [logisticW_def, Real.log_div (jacobiDn_add_mul_jacobiCn_pos hk (β * u)).ne'
          (jacobiDn_sub_mul_jacobiCn_pos hk (β * u)).ne'])
    refine hdiff.congr_deriv ?_
    rw [logisticY_def]
    field_simp [hadd_pos.ne', hsub_pos.ne']
    ring
  · have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul β
    have hs := (((TauCeti.Real.hasDerivAt_jacobiSn hk (β * t)).comp t hlin).const_mul
      (2 * β * k)).congr_of_eventuallyEq (f₁ := logisticY β k)
      (.of_forall fun u ↦ (logisticY_def β k u).symm)
    refine hs.congr_deriv ?_
    obtain ⟨hsinh, hcosh⟩ := sinh_cosh_half_logisticW hk β t
    have hsinh_full : Real.sinh (logisticW β k t) =
        2 * Real.sinh (logisticW β k t / 2) * Real.cosh (logisticW β k t / 2) := by
      have h2 := Real.sinh_two_mul (logisticW β k t / 2)
      rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk
    have hr2 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k.le
    dsimp only
    rw [hsinh_full, hsinh, hcosh]
    field_simp [h1k.ne', (Real.sqrt_pos.mpr h1k).ne']
    rw [hr2]

/-- For `γ > 0` and `a > 0`, with `α = sinh(a / 2)`, `β = √(2 γ (1 + α²))`, and
`k = α / √(1 + α²)`, `(logisticW β k, logisticY β k)` is a solution of the hyperbolic Hamiltonian
ODE system `w' = -y`, `y' = 2 γ sinh w` satisfying `w(0) = a` and `y(0) = 0`. -/
theorem logisticWY_isHamSol {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    let α := Real.sinh (a / 2)
    let β := Real.sqrt (2 * γ * (1 + α ^ 2))
    let k := α / Real.sqrt (1 + α ^ 2)
    IsHamSol (fun w ↦ γ * Real.sinh w) Set.univ (logisticW β k) (logisticY β k) ∧
      logisticW β k 0 = a ∧ logisticY β k 0 = 0 := by
  intro α β k
  have h1α : 0 < 1 + α ^ 2 := by positivity
  have hcosh_pos : 0 < Real.cosh (a / 2) := Real.cosh_pos (a / 2)
  have hcosh_sq : 1 + α ^ 2 = Real.cosh (a / 2) ^ 2 := by
    dsimp [α]
    linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
  have hsqrt : Real.sqrt (1 + α ^ 2) = Real.cosh (a / 2) := by
    rw [hcosh_sq, Real.sqrt_sq hcosh_pos.le]
  have hk_eq : k = Real.sinh (a / 2) / Real.cosh (a / 2) := by
    dsimp [k, α]
    rw [hsqrt]
  have hk2 : k ^ 2 < 1 := by
    rw [hk_eq, div_pow, div_lt_one (pow_pos hcosh_pos 2)]
    linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
  have hγ_eq : β ^ 2 * (1 - k ^ 2) / 2 = γ := by
    have hβ2 : β ^ 2 = 2 * γ * (1 + α ^ 2) := Real.sq_sqrt (by positivity)
    have h1k : 1 - k ^ 2 = 1 / (1 + α ^ 2) := by
      dsimp [k]
      rw [div_pow, Real.sq_sqrt h1α.le]
      field_simp [h1α.ne']
      ring
    rw [hβ2, h1k]
    field_simp [h1α.ne']
  have hsol : IsHamSol (fun w ↦ γ * Real.sinh w) Set.univ (logisticW β k) (logisticY β k) := by
    simpa only [hγ_eq] using logisticWY_isHamSol_of_sq_lt_one hk2 β
  have hw0 : logisticW β k 0 = a := by
    rw [logisticW_def, mul_zero, TauCeti.Real.jacobiDn_zero, TauCeti.Real.jacobiCn_zero,
      mul_one, hk_eq]
    have hnum : 1 + Real.sinh (a / 2) / Real.cosh (a / 2) =
        Real.exp (a / 2) / Real.cosh (a / 2) := by
      have hexp : Real.cosh (a / 2) + Real.sinh (a / 2) = Real.exp (a / 2) := by
        rw [Real.cosh_eq, Real.sinh_eq]
        ring
      rw [← hexp]
      field_simp [hcosh_pos.ne']
    have hden : 1 - Real.sinh (a / 2) / Real.cosh (a / 2) =
        Real.exp (-(a / 2)) / Real.cosh (a / 2) := by
      have hexp : Real.cosh (a / 2) - Real.sinh (a / 2) = Real.exp (-(a / 2)) := by
        rw [Real.cosh_eq, Real.sinh_eq]
        ring
      rw [← hexp]
      field_simp [hcosh_pos.ne']
    rw [hnum, hden, div_div_div_cancel_right₀ hcosh_pos.ne', ← Real.exp_sub]
    have ha_eq : a / 2 - -(a / 2) = a := by ring
    rw [ha_eq, Real.log_exp]
  exact ⟨hsol, hw0, logisticY_zero β k⟩

/-- Uniqueness for the hyperbolic Hamiltonian system with initial condition `(w(0), y(0)) = (a, 0)`
(`γ > 0`, `a > 0`): any global solution coincides with `(logisticW β k, logisticY β k)`. -/
theorem eq_logisticWY_of_isHamSol {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) {w y : ℝ → ℝ}
    (h : IsHamSol (fun z ↦ γ * Real.sinh z) Set.univ w y)
    (hw0 : w 0 = a) (hy0 : y 0 = 0) :
    let α := Real.sinh (a / 2)
    let β := Real.sqrt (2 * γ * (1 + α ^ 2))
    let k := α / Real.sqrt (1 + α ^ 2)
    w = logisticW β k ∧ y = logisticY β k := by
  intro α β k
  obtain ⟨hsol, hW0, hY0⟩ := logisticWY_isHamSol hγ ha
  exact IsHamSol.eq_of_eq_at (locallyLipschitzOn_sinh_mul γ) h hsol (hw0.trans hW0.symm)
    (hy0.trans hY0.symm)

/-- For `β > 0` and `k ∈ (0, 1)`, the orbit `(logisticW β k, logisticY β k)` has minimal
positive period `2` if and only if `β = 2 K(k)`. -/
theorem isLeast_periodic_logisticWY_iff {β k : ℝ} (hβ : 0 < β) (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast {p : ℝ | 0 < p ∧
        Function.Periodic (fun t ↦ (logisticW β k t, logisticY β k t)) p} 2 ↔
      β = 2 * TauCeti.Real.legendreK k := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hham := logisticWY_isHamSol_of_sq_lt_one hk2 β
  rw [isLeast_periodic_pair_iff_fst_of_isHamSol hham 2]
  have hper_equiv : ∀ p : ℝ,
      Function.Periodic (logisticW β k) p ↔
        Function.Periodic (fun t ↦ TauCeti.Real.jacobiCn k (β * t)) p := by
    intro p
    have hα_pos : 0 < k / Real.sqrt (1 - k ^ 2) :=
      div_pos hk.1 (Real.sqrt_pos.mpr (sub_pos.mpr hk2))
    constructor <;> intro hp t
    · have h := congrArg (fun u ↦ Real.sinh (u / 2)) (hp t)
      rw [sinh_half_logisticW hk β (t + p), sinh_half_logisticW hk β t] at h
      exact mul_left_cancel₀ hα_pos.ne' h
    · have h : Real.sinh (logisticW β k (t + p) / 2) = Real.sinh (logisticW β k t / 2) := by
        have hpt : TauCeti.Real.jacobiCn k (β * (t + p)) = TauCeti.Real.jacobiCn k (β * t) := hp t
        rw [sinh_half_logisticW hk β (t + p), sinh_half_logisticW hk β t, hpt]
      have hdiv := Real.sinh_strictMono.injective h
      linarith
  simp only [hper_equiv]
  have hcn_min := isLeast_periodic_comp_mul (isLeast_jacobiCn_period hk2) hβ
  constructor
  · intro h2
    have heq := h2.unique hcn_min
    have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk2
    rw [eq_div_iff hβ.ne'] at heq
    linarith
  · intro hβ_eq
    have hdiv : 4 * TauCeti.Real.legendreK k / β = 2 := by
      rw [hβ_eq]
      have hK_ne : TauCeti.Real.legendreK k ≠ 0 := (TauCeti.Real.legendreK_pos hk2).ne'
      field_simp [hK_ne]
      norm_num
    rwa [← hdiv]

/-! ### 4. SSPS Nonexistence, Half-Period Sum, and Period-2 Counterexamples -/

/-- Reduction modulo `2` into `[0, 2]` for any `2`-periodic function. -/
private lemma periodic_two_mem_Icc {x : ℝ → ℝ} (hx : Function.Periodic x 2) (t : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 2, x t = x s := by
  let m : ℤ := ⌊t / 2⌋
  let s : ℝ := t - m * 2
  have hdiv : 0 ≤ t / 2 - m ∧ t / 2 - m < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  exact ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, (hx.sub_int_mul_eq m (x := t)).symm⟩

/-- Non-existence of SSPS for the logistic nonlinearity: for any `r > 0` and any domain
`D ⊆ ℝ`, `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` admits no Special Symmetric Periodic Solution
`x` (`IsSSPS`), because `x(t) + x(t - 1) = 0` forces `x ≡ 0`. -/
theorem not_isSSPS_exp_sub_one_mul {r : ℝ} (hr : 0 < r) (D : Set ℝ) (x : ℝ → ℝ) :
    ¬ IsSSPS (fun z ↦ r * (Real.exp z - 1)) D x := by
  intro hx
  have hf_cont : Continuous (fun z : ℝ ↦ r * (Real.exp z - 1)) :=
    continuous_const.mul (Real.continuous_exp.sub continuous_const)
  have hint2 := integral_two_eq_zero_of_isSol_periodic_two hf_cont.continuousOn hx.isSol
    hx.periodic_two 2
  have hsub2 : (2 : ℝ) - 2 = 0 := sub_self 2
  rw [hsub2, intervalIntegral.integral_const_mul, mul_eq_zero] at hint2
  have hint_exp : (∫ s in (0 : ℝ)..2, (Real.exp (x s) - 1)) = 0 :=
    hint2.resolve_left hr.ne'
  have hg_cont : Continuous (fun s : ℝ ↦ Real.exp (x s) - 1) :=
    (Real.continuous_exp.comp hx.continuous).sub continuous_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 1)
    (hg_cont.intervalIntegrable (μ := volume) 1 2)
  rw [hint_exp] at hsplit
  have hshift : (∫ s in (1 : ℝ)..2, (Real.exp (x s) - 1)) =
      ∫ s in (0 : ℝ)..1, (Real.exp (-x s) - 1) := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun s ↦ Real.exp (x s) - 1) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [zero_add, show (1 : ℝ) + 1 = 2 from by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hx.antiperiod_one s]
  let g : ℝ → ℝ := fun s ↦ Real.exp (x s) + Real.exp (-x s) - 2
  have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; rw [Real.exp_neg]
    have hpos := Real.exp_pos (x s)
    have hsq : 0 ≤ (Real.exp (x s) - 1) ^ 2 / Real.exp (x s) := by positivity
    have heq : (Real.exp (x s) - 1) ^ 2 / Real.exp (x s) =
        Real.exp (x s) + (Real.exp (x s))⁻¹ - 2 := by field_simp [hpos.ne']; ring
    linarith
  have hint_g : (∫ s in (0 : ℝ)..1, g s) = 0 := by
    have hg_neg_cont : Continuous (fun s : ℝ ↦ Real.exp (-x s) - 1) :=
      (Real.continuous_exp.comp hx.continuous.neg).sub continuous_const
    have hadd_int := intervalIntegral.integral_add
      (hg_cont.intervalIntegrable (μ := volume) 0 1)
      (hg_neg_cont.intervalIntegrable (μ := volume) 0 1)
    have hcongr : (∫ s in (0 : ℝ)..1, (Real.exp (x s) - 1 + (Real.exp (-x s) - 1))) =
        ∫ s in (0 : ℝ)..1, g s :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g]; ring
    rw [hcongr] at hadd_int; linarith [hsplit, hshift]
  have hx_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, x s = 0 := fun s hs ↦ by
    by_contra hxs
    have hg_pos : 0 < g s := by
      dsimp only [g]; rw [Real.exp_neg]
      have hpos := Real.exp_pos (x s)
      have hne1 : Real.exp (x s) - 1 ≠ 0 := fun heq ↦
        hxs (Real.exp_injective (by linarith [Real.exp_zero]))
      have hsq : 0 < (Real.exp (x s) - 1) ^ 2 / Real.exp (x s) :=
        div_pos (sq_pos_of_ne_zero hne1) hpos
      have heq : (Real.exp (x s) - 1) ^ 2 / Real.exp (x s) =
          Real.exp (x s) + (Real.exp (x s))⁻¹ - 2 := by field_simp [hpos.ne']; ring
      linarith
    have hg_cont' : Continuous g :=
      ((Real.continuous_exp.comp hx.continuous).add
        (Real.continuous_exp.comp hx.continuous.neg)).sub continuous_const
    obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont'.continuousAt (x := s))
      (g s / 2) (half_pos hg_pos)
    let a : ℝ := max 0 (s - δ / 2)
    let b : ℝ := min 1 (s + δ / 2)
    have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [hs.1]))
      (lt_min (by linarith [hs.2]) (by linarith))
    have hpos_ab : 0 < ∫ u in a..b, g u := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hg_cont'.intervalIntegrable a b) (fun u hu ↦ ?_) hab
      have hdist : dist u s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1, le_max_right (0 : ℝ) (s - δ / 2)],
          by linarith [hu.2, min_le_right (1 : ℝ) (s + δ / 2)]⟩
      linarith [abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)]
    have h0a : 0 ≤ ∫ u in (0 : ℝ)..a, g u :=
      intervalIntegral.integral_nonneg (le_max_left (0 : ℝ) (s - δ / 2)) fun u _ ↦ hg_nonneg u
    have hb1 : 0 ≤ ∫ u in b..1, g u :=
      intervalIntegral.integral_nonneg (min_le_left (1 : ℝ) (s + δ / 2)) fun u _ ↦ hg_nonneg u
    have hsum_int : (∫ u in (0 : ℝ)..a, g u) + (∫ u in a..b, g u) + (∫ u in b..1, g u) =
        ∫ u in (0 : ℝ)..1, g u := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont'.intervalIntegrable _ _)
        (hg_cont'.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hg_cont'.intervalIntegrable _ _) (hg_cont'.intervalIntegrable _ _)]
    linarith
  have hx_all : ∀ t : ℝ, x t = 0 := by
    have hx_Icc2 : ∀ s ∈ Set.Icc (0 : ℝ) 2, x s = 0 := fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · exact hx_Icc s ⟨hs.1, hs1⟩
      · have hanti := hx.antiperiod_one (s - 1)
        rw [sub_add_cancel] at hanti
        rw [hanti, hx_Icc (s - 1) ⟨by linarith, by linarith [hs.2]⟩, neg_zero]
    intro t
    obtain ⟨s, hs_mem, hper⟩ := periodic_two_mem_Icc hx.periodic_two t
    exact hper.trans (hx_Icc2 s hs_mem)
  have hzero : x = fun _ ↦ 0 := funext hx_all
  rw [hzero] at hx
  exact not_isSSPS_zero (fun z ↦ r * (Real.exp z - 1)) D hx

/-- Non-constancy follows whenever a function admits a minimal positive period. -/
private lemma exists_ne_of_isLeast_periodic {x : ℝ → ℝ} {T : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T) : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂ := by
  by_contra hconst; push Not at hconst
  have hx : x = fun _ ↦ x 0 := funext fun t ↦ hconst t 0
  rw [hx] at h; exact not_isLeast_periodic_const (x 0) T h.1.1 h

/-- On any symmetric bounded open interval `(-M, M)`, `z ↦ r * (e^z - 1)` with `r > 0` is globally
Lipschitz with constant `r * e^M`. -/
private lemma lipschitzOnWith_exp_sub_one_mul_Ioo {r M : ℝ} (hr : 0 < r) :
    LipschitzOnWith (⟨r * Real.exp M, by positivity⟩ : ℝ≥0)
      (fun z ↦ r * (Real.exp z - 1)) (Set.Ioo (-M) M) := by
  refine (convex_Ioo (-M) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun z _ ↦ (((Real.hasDerivAt_exp z).sub_const 1).const_mul r).hasDerivWithinAt)
    (fun z hz ↦ ?_)
  change ‖r * Real.exp z‖ ≤ r * Real.exp M
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz.2.le) hr.le

/-- Half-period sum identity for `logisticSol`: for `k ∈ (0, 1)`,
`logisticSol k t + logisticSol k (t - 1) = logisticSumConst k` (where `logisticSumConst k < 0`,
hence nonzero). -/
theorem logisticSol_add_sub_one_eq {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    logisticSol k t + logisticSol k (t - 1) = logisticSumConst k := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk2
  have hsub_w : logisticW (2 * TauCeti.Real.legendreK k) k (t - 1) =
      -logisticW (2 * TauCeti.Real.legendreK k) k t := by
    rw [logisticW_def, logisticW_def]
    have harg : 2 * TauCeti.Real.legendreK k * (t - 1) + 2 * TauCeti.Real.legendreK k =
        2 * TauCeti.Real.legendreK k * t := by ring
    have hdn : TauCeti.Real.jacobiDn k (2 * TauCeti.Real.legendreK k * (t - 1)) =
        TauCeti.Real.jacobiDn k (2 * TauCeti.Real.legendreK k * t) := by
      have hp := TauCeti.Real.jacobiDn_periodic hk2 (2 * TauCeti.Real.legendreK k * (t - 1))
      rw [harg] at hp
      exact hp.symm
    have hcn : TauCeti.Real.jacobiCn k (2 * TauCeti.Real.legendreK k * (t - 1)) =
        -TauCeti.Real.jacobiCn k (2 * TauCeti.Real.legendreK k * t) := by
      have ha := TauCeti.Real.jacobiCn_antiperiodic hk2 (2 * TauCeti.Real.legendreK k * (t - 1))
      rw [harg] at ha
      linarith
    rw [hdn, hcn, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, ← inv_div, Real.log_inv]
  rw [logisticSol_eq_logisticW_add hk t, logisticSol_eq_logisticW_add hk (t - 1), hsub_w]
  ring

/-! ### 5. Section 5.2 Integral Identity and Period-2 Theorems -/

/-- Unit-interval exponential balance `∫_{0}^{1} (e^{logisticSol k t} - 1) dt = 0` for
`k ∈ (0, 1)`. -/
theorem integral_logisticSol_exp_sub_one {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (Real.exp (logisticSol k t) - 1) = 0 := by
  obtain ⟨hk2, _, hK, _, _, hden⟩ := logistic_param_bounds hk
  set K := TauCeti.Real.legendreK k
  set E := TauCeti.Real.legendreEc k
  have hexp_eq : ∀ t : ℝ, Real.exp (logisticSol k t) =
      K * (TauCeti.Real.jacobiDn k (2 * K * t) + k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2 /
        (2 * E - K * (1 - k ^ 2)) := fun t ↦ by
    have hadd := jacobiDn_add_mul_jacobiCn_pos hk2 (2 * K * t)
    rw [logisticSol_def]
    exact Real.exp_log (div_pos (mul_pos hK (sq_pos_of_pos hadd)) hden)
  have hdn_cont : Continuous (fun t : ℝ ↦ TauCeti.Real.jacobiDn k (2 * K * t)) :=
    (TauCeti.Real.continuous_jacobiDn k).comp (continuous_const.mul continuous_id)
  have hcn_cont : Continuous (fun t : ℝ ↦ TauCeti.Real.jacobiCn k (2 * K * t)) :=
    (TauCeti.Real.continuous_jacobiCn k).comp (continuous_const.mul continuous_id)
  have hcongr_exp : (∫ t in (0 : ℝ)..1, (Real.exp (logisticSol k t) - 1)) =
      (K / (2 * E - K * (1 - k ^ 2))) * (∫ t in (0 : ℝ)..1,
        (TauCeti.Real.jacobiDn k (2 * K * t) + k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2) -
        1 := by
    have hcont1 : Continuous (fun t : ℝ ↦ Real.exp (logisticSol k t)) := by
      refine Continuous.congr ?_ fun t ↦ (hexp_eq t).symm
      exact ((continuous_const.mul
        ((hdn_cont.add (continuous_const.mul hcn_cont)).pow 2)).div_const _)
    have hsub := intervalIntegral.integral_sub (hcont1.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    have h2 : (∫ t in (0 : ℝ)..1, Real.exp (logisticSol k t)) = (K / (2 * E - K * (1 - k ^ 2))) *
        ∫ t in (0 : ℝ)..1, (TauCeti.Real.jacobiDn k (2 * K * t) +
          k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hexp_eq t]; ring
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
    rw [hsub, h2]
  have hdn_int : (∫ t in (0 : ℝ)..1, TauCeti.Real.jacobiDn k (2 * K * t) ^ 2) = E / K := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun u ↦ TauCeti.Real.jacobiDn k u ^ 2) (2 * K) (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have heq : (∫ u in (0 : ℝ)..(2 * K), TauCeti.Real.jacobiDn k u ^ 2) = 2 * E :=
      integral_jacobiDn_sq_two_mul_legendreK hk2
    rw [heq] at hcomp; rw [eq_div_iff hK.ne']; linarith
  have hdc_int : (∫ t in (0 : ℝ)..1,
      TauCeti.Real.jacobiDn k (2 * K * t) * TauCeti.Real.jacobiCn k (2 * K * t)) = 0 := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun u ↦ TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiCn k u) (2 * K)
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have heq : (∫ u in (0 : ℝ)..(2 * K),
        TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiCn k u) = 0 :=
      integral_jacobiDn_mul_jacobiCn_two_mul_legendreK hk2
    rw [heq, mul_eq_zero] at hcomp; exact hcomp.resolve_left (by linarith)
  have hmain_int : (∫ t in (0 : ℝ)..1,
      (TauCeti.Real.jacobiDn k (2 * K * t) + k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2) =
      (2 * E - K * (1 - k ^ 2)) / K := by
    have hcongr : (∫ t in (0 : ℝ)..1,
        (TauCeti.Real.jacobiDn k (2 * K * t) + k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2) =
        ∫ t in (0 : ℝ)..1, (2 * TauCeti.Real.jacobiDn k (2 * K * t) ^ 2 +
          2 * k * (TauCeti.Real.jacobiDn k (2 * K * t) *
            TauCeti.Real.jacobiCn k (2 * K * t)) - (1 - k ^ 2)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        have hrel := jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk2.le (2 * K * t); linarith [show
          (TauCeti.Real.jacobiDn k (2 * K * t) + k * TauCeti.Real.jacobiCn k (2 * K * t)) ^ 2 =
          TauCeti.Real.jacobiDn k (2 * K * t) ^ 2 + 2 * k *
          (TauCeti.Real.jacobiDn k (2 * K * t) * TauCeti.Real.jacobiCn k (2 * K * t)) +
          k ^ 2 * TauCeti.Real.jacobiCn k (2 * K * t) ^ 2 from by ring]
    have hdn2 : Continuous (fun t : ℝ ↦ TauCeti.Real.jacobiDn k (2 * K * t) ^ 2) :=
      hdn_cont.pow 2
    have hdc2 : Continuous (fun t : ℝ ↦
        TauCeti.Real.jacobiDn k (2 * K * t) * TauCeti.Real.jacobiCn k (2 * K * t)) :=
      hdn_cont.mul hcn_cont
    have hsum_cont : Continuous (fun t : ℝ ↦ 2 * TauCeti.Real.jacobiDn k (2 * K * t) ^ 2 +
        2 * k * (TauCeti.Real.jacobiDn k (2 * K * t) * TauCeti.Real.jacobiCn k (2 * K * t))) :=
      (hdn2.const_mul 2).add (hdc2.const_mul (2 * k))
    rw [hcongr, intervalIntegral.integral_sub (hsum_cont.intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume) (c := 1 - k ^ 2)),
      intervalIntegral.integral_add ((hdn2.const_mul 2).intervalIntegrable (μ := volume) 0 1)
        ((hdc2.const_mul (2 * k)).intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hdn_int, hdc_int, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_zero, add_zero]; field_simp [hK.ne']
  rw [hcongr_exp, hmain_int]; field_simp [hK.ne', hden.ne']; ring

/-- Reflected unit-interval exponential balance `∫_{0}^{1} (e^{logisticSol k (-s)} - 1) ds = 0`
for `k ∈ (0, 1)`. -/
theorem integral_logisticSol_neg_exp_sub_one {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, (Real.exp (logisticSol k (-s)) - 1) = 0 := by
  simp only [logisticSol_neg, integral_logisticSol_exp_sub_one hk]

/-- Derivative of `u ↦ ∫ s in 0..1, g (u - s)` at `t` for a globally continuous `g`. -/
private lemma hasDerivAt_unit_delay {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s)) (g t - g (t - 1)) t := by
  have hd1 : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hd2 : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..(u - 1), g r) (g (t - 1)) t := by
    have hd_base : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g (t - 1)) (t - 1) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    simpa only [Function.comp_def, mul_one] using
      hd_base.comp t ((hasDerivAt_id' t).sub_const 1)
  have hfun : (fun u ↦ (∫ r in (0 : ℝ)..u, g r) - ∫ r in (0 : ℝ)..(u - 1), g r) =
      fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s) := by
    ext u
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 u)
      (hg.intervalIntegrable 0 (u - 1))]
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left g u (a := (0 : ℝ)) (b := 1)).symm
  rw [← hfun]
  exact hd1.fun_sub hd2

/-- Solution verification for `logisticSol k`: when `k ∈ (0, 1)` and `r = nakataParamFn k`,
`logisticSol k` solves `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` on `ℝ`, has minimal positive
period `2`, and satisfies `x(t) + x(t - 1) = logisticSumConst k < 0`. -/
theorem isSol_logisticSol {r k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hr : r = nakataParamFn k) :
    IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ (logisticSol k) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (logisticSol k) p} 2 ∧
      (∀ t : ℝ, logisticSol k t + logisticSol k (t - 1) = logisticSumConst k) ∧
      logisticSumConst k < 0 := by
  obtain ⟨hk2, _, _, _, _, hden⟩ := logistic_param_bounds hk
  set K := TauCeti.Real.legendreK k
  set E := TauCeti.Real.legendreEc k
  set β := 2 * K
  set c := logisticSumConst k
  set γ := β ^ 2 * (1 - k ^ 2) / 2
  have hham := logisticWY_isHamSol_of_sq_lt_one hk2 β
  have hsol_eq : ∀ t : ℝ, logisticSol k t = logisticW β k t + c / 2 :=
    logisticSol_eq_logisticW_add hk
  have hr_exp : r * Real.exp (c / 2) = γ := by
    rw [hr, nakataParamFn_def]
    dsimp only [c]; rw [exp_half_logisticSumConst hk]
    change 2 * K * (2 * E - (1 - k ^ 2) * K) *
        (K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2))) = (2 * K) ^ 2 * (1 - k ^ 2) / 2
    rw [show 2 * E - (1 - k ^ 2) * K = 2 * E - K * (1 - k ^ 2) from by ring]
    field_simp [hden.ne']
  have hx_deriv : ∀ t : ℝ, HasDerivAt (logisticSol k) (-logisticY β k t) t := fun t ↦ by
    have hfun : (fun u ↦ logisticW β k u + c / 2) = logisticSol k :=
      funext fun u ↦ (hsol_eq u).symm
    simpa only [hfun] using (hham.hasDerivAt_fst t).add_const (c / 2)
  have hx_cont : Continuous (logisticSol k) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  let Y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, r * (Real.exp (logisticSol k (t - s)) - 1)
  have hg_cont : Continuous (fun u : ℝ ↦ r * (Real.exp (logisticSol k u) - 1)) :=
    continuous_const.mul ((Real.continuous_exp.comp hx_cont).sub continuous_const)
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (2 * γ * Real.sinh (logisticW β k t)) t := fun t ↦ by
    have hsub_val : logisticSol k (t - 1) = c / 2 - logisticW β k t := by
      have hsum := logisticSol_add_sub_one_eq hk t; rw [hsol_eq t] at hsum; linarith
    have hdiff_eq : r * (Real.exp (logisticSol k t) - 1) -
        r * (Real.exp (logisticSol k (t - 1)) - 1) = 2 * γ * Real.sinh (logisticW β k t) := by
      rw [hsol_eq t, hsub_val, Real.exp_add, Real.exp_sub, Real.sinh_eq, div_eq_mul_inv,
        Real.exp_neg, ← hr_exp]; ring
    simpa only [Y, hdiff_eq] using hasDerivAt_unit_delay hg_cont t
  have hdiff_const : ∀ t : ℝ, logisticY β k t - Y t = logisticY β k 0 - Y 0 := by
    have hderiv0 : ∀ t : ℝ, HasDerivAt (fun u ↦ logisticY β k u - Y u) 0 t := fun t ↦ by
      have hzero : 2 * (β ^ 2 * (1 - k ^ 2) / 2 * Real.sinh (logisticW β k t)) -
          2 * (β ^ 2 * (1 - k ^ 2) / 2) * Real.sinh (logisticW β k t) = 0 := by ring
      simpa only [γ, hzero] using (hham.hasDerivAt_snd t).fun_sub (hY_deriv t)
    exact fun t ↦ is_const_of_deriv_eq_zero
      (fun u ↦ (hderiv0 u).differentiableAt) (fun u ↦ (hderiv0 u).deriv) t 0
  have hY0 : Y 0 = 0 := by
    dsimp only [Y]; simp only [zero_sub]
    rw [intervalIntegral.integral_const_mul, integral_logisticSol_neg_exp_sub_one hk, mul_zero]
  have hy_eq : ∀ t : ℝ, logisticY β k t = Y t := fun t ↦ by
    have h0 := hdiff_const t; rw [logisticY_zero, hY0, sub_zero] at h0; linarith
  have hsol : IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ (logisticSol k) := fun t ↦
    ⟨Set.mem_univ _, by simpa only [hy_eq t] using hx_deriv t⟩
  have hper_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (logisticSol k) p} 2 := by
    have hwy_min := (isLeast_periodic_logisticWY_iff (by positivity : 0 < β) hk).mpr rfl
    have hw_min := (isLeast_periodic_pair_iff_fst_of_isHamSol hham 2).mp hwy_min
    have hper_eq : ∀ p : ℝ,
        Function.Periodic (logisticSol k) p ↔ Function.Periodic (logisticW β k) p := fun p ↦ by
      constructor <;> intro hp t <;> have ht := hp t
      · rw [hsol_eq (t + p), hsol_eq t] at ht; linarith
      · rw [hsol_eq (t + p), hsol_eq t, ht]
    simpa only [hper_eq] using hw_min
  exact ⟨hsol, hper_min, logisticSol_add_sub_one_eq hk, logisticSumConst_neg hk⟩

/-- Explicit positive minimal period-`2` solution `u(t) = e^{logisticSol k t}` of the logistic
distributed DDE `u'(t) = r u(t) (1 - ∫_{0}^{1} u(t - s) ds)` for `k ∈ (0, 1)` and
`r = nakataParamFn k`. -/
theorem isSol_logisticDDE_exp_logisticSol {r k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r = nakataParamFn k) :
    let u : ℝ → ℝ := fun t ↦ Real.exp (logisticSol k t)
    (∀ t : ℝ, 0 < u t) ∧
      (∀ t : ℝ, HasDerivAt u (r * u t * (1 - ∫ s in (0 : ℝ)..1, u (t - s))) t) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic u p} 2 := by
  intro u
  obtain ⟨hsol, hmin, -, -⟩ := isSol_logisticSol hk hr
  have hper_eq : ∀ p : ℝ, Function.Periodic u p ↔ Function.Periodic (logisticSol k) p := fun p ↦ by
    constructor <;> intro hp t
    · exact Real.exp_strictMono.injective (hp t)
    · exact congrArg Real.exp (hp t)
  exact ⟨fun t ↦ Real.exp_pos _, (isSol_exp_sub_one_mul_iff_logistic r (logisticSol k)).mp hsol,
    by simpa only [hper_eq] using hmin⟩

/-- Solving for the constant shift `d = logisticSumConst k / 2` from the unit-interval exponential
balance `∫_{0}^{1} (e^{logisticW (2 K(k)) k s + d} - 1) ds = 0`. -/
private lemma eq_half_logisticSumConst_of_integral_zero {k d : ℝ}
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hcont : Continuous (logisticW (2 * TauCeti.Real.legendreK k) k))
    (hint : (∫ s in (0 : ℝ)..1,
      (Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s + d) - 1)) = 0) :
    d = logisticSumConst k / 2 := by
  have hsol_int : (∫ s in (0 : ℝ)..1,
      (Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s + logisticSumConst k / 2) - 1)) =
      0 :=
    (intervalIntegral.integral_congr fun s _ ↦ by rw [logisticSol_eq_logisticW_add hk s]).trans
      (integral_logisticSol_exp_sub_one hk)
  have hcont_exp : Continuous (fun s : ℝ ↦
      Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s)) := Real.continuous_exp.comp hcont
  have hI_split : ∀ u : ℝ, (∫ s in (0 : ℝ)..1,
      (Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s + u) - 1)) =
      Real.exp u * (∫ s in (0 : ℝ)..1,
        Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s)) - 1 := fun u ↦ by
    have hsub := intervalIntegral.integral_sub
      ((hcont_exp.const_mul (Real.exp u)).intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    have hcongr : (∫ s in (0 : ℝ)..1,
        (Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s + u) - 1)) =
        ∫ s in (0 : ℝ)..1,
          (Real.exp u * Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s) - 1) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [Real.exp_add, mul_comm]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul] at hsub
    rw [hcongr, hsub]
  set I := ∫ s in (0 : ℝ)..1, Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s)
  have hI1 : Real.exp d * I = 1 := by linarith [hI_split d]
  have hI2 : Real.exp (logisticSumConst k / 2) * I = 1 := by
    linarith [hI_split (logisticSumConst k / 2)]
  have hI_ne : I ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hI2; exact zero_ne_one hI2
  exact Real.exp_injective (mul_right_cancel₀ hI_ne (hI1.trans hI2.symm))

/-- Shift-uniqueness of minimal period-`2` solutions to `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds`
for `r > 0`: any such solution forces `r > π² / 2` and equals a time-translate of
`logisticSol k` for `k ∈ (0, 1)` solving `r = nakataParamFn k`. -/
theorem eq_shift_logisticSol_of_isSol {r : ℝ} (hr : 0 < r) {x : ℝ → ℝ}
    (hx : IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x)
    (hmin : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2) :
    Real.pi ^ 2 / 2 < r ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 1, r = nakataParamFn k →
        ∃ τ : ℝ, ∀ t : ℝ, x t = logisticSol k (t + τ) := by
  let f : ℝ → ℝ := fun z ↦ r * (Real.exp z - 1)
  have hf_lip : LocallyLipschitzOn Set.univ f := locallyLipschitzOn_exp_sub_one_mul r Set.univ
  obtain ⟨c, hc⟩ := isSol_add_sub_one_eq_const_of_periodic_two hf_lip.continuousOn hx hmin.1.2
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_two⟩ hx.continuous.continuousOn
  have ht₀_global : IsMaxOn x Set.univ t₀ := fun t _ ↦ by
    obtain ⟨s, hs_mem, hper⟩ := periodic_two_mem_Icc hmin.1.2 t
    change x t ≤ x t₀; rw [hper]; exact ht₀_max hs_mem
  let x' : ℝ → ℝ := fun t ↦ x (t + t₀)
  have hx' : IsSol f Set.univ x' := hx.shift t₀
  have hx'_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x' p} 2 :=
    isLeast_periodic_shift hmin t₀
  have hc' : ∀ t : ℝ, x' t + x' (t - 1) = c := fun t ↦ by
    dsimp only [x']; simpa only [add_sub_right_comm] using hc (t + t₀)
  have hx'_max0 : IsMaxOn x' Set.univ 0 := fun t _ ↦ by
    change x (t + t₀) ≤ x (0 + t₀); rw [zero_add]; exact ht₀_global (Set.mem_univ (t + t₀))
  let w : ℝ → ℝ := fun t ↦ x' t - c / 2
  let y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, f (x' (t - s))
  have hy0 : y 0 = 0 := by
    have hderiv0 : deriv x' 0 = 0 := (hx'_max0.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hderiv : deriv x' 0 = -y 0 := (hx'.hasDerivAt 0).deriv
    linarith
  let γ : ℝ := r * Real.exp (c / 2)
  have hγ : 0 < γ := mul_pos hr (Real.exp_pos _)
  have hham : IsHamSol (fun z ↦ γ * Real.sinh z) Set.univ w y := fun t ↦ by
    have hg_cont : Continuous (fun u : ℝ ↦ f (x' u)) :=
      hf_lip.continuousOn.comp_continuous hx'.continuous hx'.mem_domain
    refine ⟨Set.mem_univ _, (hx'.hasDerivAt t).sub_const (c / 2), ?_⟩
    have hsub : x' (t - 1) = c / 2 - w t := by dsimp only [w]; linarith [hc' t]
    have hxt : x' t = w t + c / 2 := by dsimp only [w]; ring
    have hdiff : f (x' t) - f (x' (t - 1)) = 2 * (γ * Real.sinh (w t)) := by
      dsimp only [f, γ]
      rw [hxt, hsub, Real.exp_add (w t) (c / 2), Real.exp_sub (c / 2) (w t), Real.sinh_eq,
        div_eq_mul_inv, Real.exp_neg]; ring
    simpa only [y, hdiff] using hasDerivAt_unit_delay hg_cont t
  have hw_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (w t, y t)) p} 2 := by
    rw [isLeast_periodic_pair_iff_fst_of_isHamSol hham 2]
    have hper_eq : ∀ p : ℝ, Function.Periodic w p ↔ Function.Periodic x' p := fun p ↦ by
      constructor <;> intro hp t <;> have ht := hp t <;> dsimp only [w] at * <;> linarith
    simpa only [hper_eq] using hx'_min
  have ha : 0 < w 0 := by
    have hanti := hham.half_period_antiperiodic (oddSignCond_sinh_mul hγ)
      (locallyLipschitzOn_sinh_mul γ).continuousOn hw_min
    have hw1 : w 1 = -w 0 := by
      simpa only [zero_add, show (2 : ℝ) / 2 = 1 from by norm_num] using (hanti 0).1
    have hw_le0 : ∀ t : ℝ, w t ≤ w 0 := fun t ↦ by
      dsimp only [w]; linarith [show x' t ≤ x' 0 from hx'_max0 (Set.mem_univ t)]
    by_contra hle; push Not at hle
    have hw0_eq : w 0 = 0 := le_antisymm hle (by linarith [hw_le0 1, hw1])
    have hw_zero : w = fun _ ↦ 0 := funext fun t ↦ by
      have h1 : w (t + 1) = -w t := by
        simpa only [show (2 : ℝ) / 2 = 1 from by norm_num] using (hanti t).1
      linarith [hw0_eq ▸ hw_le0 t, hw0_eq ▸ hw_le0 (t + 1)]
    have hw_min_fst := (isLeast_periodic_pair_iff_fst_of_isHamSol hham 2).mp hw_min
    rw [hw_zero] at hw_min_fst; exact not_isLeast_periodic_const 0 2 zero_lt_two hw_min_fst
  obtain ⟨hw_eq, hy_eq⟩ := eq_logisticWY_of_isHamSol hγ ha hham rfl hy0
  set α := Real.sinh (w 0 / 2)
  set β := Real.sqrt (2 * γ * (1 + α ^ 2))
  set k := α / Real.sqrt (1 + α ^ 2)
  have h1α : 0 < 1 + α ^ 2 := by positivity
  have hsqrt1α_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr h1α
  have hα_pos : 0 < α := Real.sinh_pos_iff.mpr (half_pos ha)
  have hk_mem : k ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hα_pos hsqrt1α_pos,
    (div_lt_one hsqrt1α_pos).mpr (Real.lt_sqrt_of_sq_lt (by linarith))⟩
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hwy_min : IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t ↦ (logisticW β k t, logisticY β k t)) p} 2 := by
    simpa only [hw_eq, hy_eq] using hw_min
  have hβ_eq : β = 2 * TauCeti.Real.legendreK k :=
    (isLeast_periodic_logisticWY_iff hβ_pos hk_mem).mp hwy_min
  have hc_eq : c / 2 = logisticSumConst k / 2 := by
    have hy0_int : (∫ s in (0 : ℝ)..1,
        (Real.exp (logisticW (2 * TauCeti.Real.legendreK k) k s + c / 2) - 1)) = 0 := by
      have hy0' : y 0 = 0 := hy0
      dsimp only [y, f] at hy0'; simp only [zero_sub] at hy0'
      rw [intervalIntegral.integral_const_mul, mul_eq_zero] at hy0'
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).symm.trans (hy0'.resolve_left hr.ne')
      have hx's : x' (-s) = w (-s) + c / 2 := by dsimp [w]; ring
      rw [hx's, hw_eq, hβ_eq, logisticW_neg]
    exact eq_half_logisticSumConst_of_integral_zero hk_mem
      (by rw [← hβ_eq, ← hw_eq]; exact hham.continuous_fst) hy0_int
  have hr_eq : r = nakataParamFn k := by
    obtain ⟨_, h1k, hK, _, _, hden⟩ := logistic_param_bounds hk_mem
    set K := TauCeti.Real.legendreK k; set E := TauCeti.Real.legendreEc k
    have hβ2_alt : β ^ 2 * (1 - k ^ 2) = 2 * γ := by
      have hβ2 : β ^ 2 = 2 * γ * (1 + α ^ 2) := Real.sq_sqrt (by positivity)
      have h1k_eq : 1 - k ^ 2 = 1 / (1 + α ^ 2) := by
        dsimp [k]; rw [div_pow, Real.sq_sqrt h1α.le]; field_simp [h1α.ne']; ring
      rw [hβ2, h1k_eq]; field_simp [h1α.ne']
    have hexp_c : Real.exp (c / 2) = K * (1 - k ^ 2) / (2 * E - K * (1 - k ^ 2)) := by
      rw [hc_eq]; exact exp_half_logisticSumConst hk_mem
    have hγ_def : γ = r * Real.exp (c / 2) := rfl
    rw [hβ_eq, hγ_def, hexp_c] at hβ2_alt
    rw [nakataParamFn_def]; change r = 2 * K * (2 * E - (1 - k ^ 2) * K)
    rw [show 2 * E - (1 - k ^ 2) * K = 2 * E - K * (1 - k ^ 2) from by ring]
    field_simp [hden.ne', h1k.ne', hK.ne'] at hβ2_alt ⊢; linarith
  have hrpi : Real.pi ^ 2 / 2 < r := (exists_nakataParamFn_eq_iff hr).mp ⟨k, hk_mem, hr_eq⟩
  refine ⟨hrpi, fun k' hk' hrk' ↦ ?_⟩
  have hk_eq : k' = k := strictMonoOn_nakataParamFn.injOn ⟨hk'.1.le, hk'.2⟩
    ⟨hk_mem.1.le, hk_mem.2⟩ (hrk'.symm.trans hr_eq)
  subst hk_eq
  refine ⟨-t₀, fun t ↦ ?_⟩
  have hxt : x t = w (t - t₀) + c / 2 := by dsimp only [w, x']; ring_nf
  rw [hxt, hw_eq, hβ_eq, hc_eq, logisticSol_eq_logisticW_add hk_mem,
    show t - t₀ = t + (-t₀) from by ring]

/-- For `r > 0`, `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` admits a periodic solution of minimal
positive period `2` if and only if `r > π² / 2`. -/
theorem exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2) ↔
      Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨x, hx, hmin⟩
    exact (eq_shift_logisticSol_of_isSol hr hx hmin).1
  · intro hrpi
    obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hrpi
    obtain ⟨hsol, hmin, -⟩ := isSol_logisticSol hk hr_eq
    exact ⟨logisticSol k, hsol, hmin⟩

/-- Minimal period-`2` solution classification for the logistic distributed DDE (`r > 0`):
existence of a minimal period-`2` solution (equivalently with constant unit-delay sum
`x(t) + x(t - 1) = c`) holds if and only if `r > π² / 2`, in which case there is a unique
`k ∈ (0, 1)` solving `r = nakataParamFn k`, `logisticSol k` is a minimal period-`2` solution with
`x(t) + x(t - 1) = logisticSumConst k < 0`, and every minimal period-`2` solution is a time
translate of `logisticSol k`. -/
theorem thm_Ex2_repaired {r : ℝ} (hr : 0 < r) :
    ((∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2) ↔ Real.pi ^ 2 / 2 < r) ∧
      ((∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
          IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
          ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) ↔ Real.pi ^ 2 / 2 < r) ∧
      (Real.pi ^ 2 / 2 < r →
        ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧ r = nakataParamFn k ∧
          IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ (logisticSol k) ∧
          IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (logisticSol k) p} 2 ∧
          (∀ t : ℝ, logisticSol k t + logisticSol k (t - 1) = logisticSumConst k) ∧
          logisticSumConst k < 0 ∧
          (∀ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x →
            IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 →
            ∃ τ : ℝ, ∀ t : ℝ, x t = logisticSol k (t + τ))) := by
  have hiff := exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff hr
  refine ⟨hiff, ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx, hmin, _⟩
      exact hiff.mp ⟨x, hx, hmin⟩
    · intro hrpi
      obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hrpi
      obtain ⟨hsol, hmin, hsum, -⟩ := isSol_logisticSol hk hr_eq
      exact ⟨logisticSol k, hsol, hmin, logisticSumConst k, hsum⟩
  · intro hrpi
    obtain ⟨k, ⟨hk, hr_eq⟩, hk_uniq⟩ := existsUnique_nakataParamFn_eq hrpi
    obtain ⟨hsol, hmin, hsum, hneg⟩ := isSol_logisticSol hk hr_eq
    refine ⟨k, ⟨hk, hr_eq, hsol, hmin, hsum, hneg, ?_⟩, ?_⟩
    · intro x hx hx_min
      exact (eq_shift_logisticSol_of_isSol hr hx hx_min).2 k hk hr_eq
    · rintro k' ⟨hk', hr_eq', -⟩
      exact hk_uniq k' ⟨hk', hr_eq'⟩

/-- Every continuous non-constant `2`-periodic function `x : ℝ → ℝ` has a minimal positive
period `T > 0` dividing `2` as `2 = m * T` for some natural number `m ≥ 1`. -/
private lemma exists_isLeast_periodic_and_nat_mul_two {x : ℝ → ℝ}
    (hx_cont : Continuous x) (hx_ne : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) (hper : Function.Periodic x 2) :
    ∃ T : ℝ, IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T ∧
      ∃ m : ℕ, 1 ≤ m ∧ 2 = (m : ℝ) * T := by
  let S : Set ℝ := {p : ℝ | 0 < p ∧ Function.Periodic x p}
  let T : ℝ := sInf S
  have hSne : S.Nonempty := ⟨2, zero_lt_two, hper⟩
  have hSbd : BddBelow S := ⟨0, fun _ hp ↦ hp.1.le⟩
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne (le_csInf hSne fun _ hp ↦ hp.1.le) fun hT0 ↦ ?_
    have hconst : ∀ t : ℝ, x t = x 0 := fun t ↦ eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := 0)) ε hε
      obtain ⟨p, hpS, hp_lt⟩ := (csInf_lt_iff hSbd hSne).mp (hT0 ▸ hδ_pos)
      let s : ℝ := t - (⌊t / p⌋ : ℤ) * p
      have hs0 : 0 ≤ s := by
        have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (t / p)) hpS.1.le
        rw [div_mul_cancel₀ _ hpS.1.ne'] at hfl
        exact sub_nonneg.mpr hfl
      have hsp : s < p := by
        dsimp only [s]
        have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / p)) hpS.1
        rw [div_mul_cancel₀ _ hpS.1.ne', add_mul, one_mul] at hlt; linarith
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hsp.trans hp_lt
      rw [← hpS.2.sub_int_mul_eq ⌊t / p⌋]; exact (hδ hs_dist).le
    obtain ⟨t₁, t₂, hne⟩ := hx_ne
    exact hne ((hconst t₁).trans (hconst t₂).symm)
  have hT_per : Function.Periodic x T := fun t ↦ eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := t + T)) ε hε
    obtain ⟨p, hpS, hp_lt⟩ := (csInf_lt_iff hSbd hSne).mp (lt_add_of_pos_right T hδ_pos)
    have hTp : T ≤ p := csInf_le hSbd hpS
    have hdist : dist (t + p) (t + T) < δ := by
      rw [Real.dist_eq, show t + p - (t + T) = p - T from by ring,
        abs_of_nonneg (sub_nonneg.mpr hTp)]
      linarith
    rw [dist_comm, ← hpS.2 t]; exact (hδ hdist).le
  have hT_least : IsLeast S T := ⟨⟨hT_pos, hT_per⟩, fun _ hp ↦ csInf_le hSbd hp⟩
  let m : ℕ := ⌊2 / T⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor <| by
    simpa only [Nat.cast_one] using (one_le_div hT_pos).mpr (hT_least.2 ⟨zero_lt_two, hper⟩)
  have hle : (m : ℝ) * T ≤ 2 :=
    (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg zero_le_two hT_pos.le))
  have hlt : 2 < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one (2 / T))
  refine ⟨T, hT_least, m, hm1, sub_eq_zero.mp ?_⟩
  rcases eq_or_lt_of_le (sub_nonneg.mpr hle) with h0 | hr_pos
  · exact h0.symm
  · exfalso
    have hr_per : Function.Periodic x (2 - (m : ℝ) * T) :=
      hper.sub_period (by simpa only [nsmul_eq_mul] using hT_per.nat_mul m)
    linarith [hT_least.2 ⟨hr_pos, hr_per⟩]

/-- For `r > 0`, `x'(t) = -r ∫_{0}^{1} (e^{x(t-s)} - 1) ds` admits a non-constant `2`-periodic
solution if and only if `r > π² / 2`. -/
theorem exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
        (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧ Function.Periodic x 2) ↔
      Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨x, hx, hx_ne, hper2⟩
    obtain ⟨T, hT, m, hm1, hmT⟩ :=
      exists_isLeast_periodic_and_nat_mul_two hx.continuous hx_ne hper2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hf_cont : Continuous (fun z : ℝ ↦ r * (Real.exp z - 1)) :=
      continuous_const.mul (Real.continuous_exp.sub continuous_const)
    obtain ⟨c, hc⟩ := isSol_add_sub_one_eq_const_of_periodic_two hf_cont.continuousOn hx hper2
    have hm_odd : Odd m := by
      by_contra hnot
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
      have hk1 : (k : ℝ) * T = 1 := by
        have hk_cast : (m : ℝ) = 2 * (k : ℝ) := by rw [hk]; push_cast; ring
        rw [hk_cast] at hmT; linarith
      have hper1 : Function.Periodic x 1 := by
        simpa only [nsmul_eq_mul, hk1] using hT.1.2.nat_mul k
      have hconst : ∀ t : ℝ, x t = c / 2 := fun t ↦ by
        have hsub : x (t - 1) = x t := ((periodic_iff_forall_sub_eq x 1).mp hper1 t).symm
        linarith [hc t]
      obtain ⟨t₁, t₂, hne⟩ := hx_ne
      exact hne ((hconst t₁).trans (hconst t₂).symm)
    obtain ⟨k, hk_eq⟩ := hm_odd
    let y : ℝ → ℝ := fun t ↦ x (t / (m : ℝ))
    have hy_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic y p} 2 := by
      have hdiv : T / (1 / (m : ℝ)) = 2 := by
        rw [div_eq_mul_inv, one_div, inv_inv, mul_comm, ← hmT]
      simpa only [y, one_div_mul_eq_div, hdiv] using
        isLeast_periodic_comp_mul hT (a := 1 / (m : ℝ)) (by positivity)
    have hy_sol : IsSol (fun z ↦ (r / (m : ℝ) ^ 2) * (Real.exp z - 1)) Set.univ y := fun t ↦ by
      refine ⟨Set.mem_univ _, ?_⟩
      let g : ℝ → ℝ := fun u ↦ Real.exp (x u) - 1
      have hg_cont : Continuous g := (Real.continuous_exp.comp hx.continuous).sub continuous_const
      have hderiv_raw : HasDerivAt y
          ((-∫ u in (0 : ℝ)..1, r * g (t / (m : ℝ) - u)) * (1 / (m : ℝ))) t :=
        (hx.hasDerivAt (t / (m : ℝ))).comp t
          (by simpa only [one_div] using (hasDerivAt_id' t).div_const (m : ℝ))
      let φ : ℝ → ℝ := fun u ↦ g (t / (m : ℝ) - u)
      have hφ_cont : Continuous φ := hg_cont.comp (continuous_const.sub continuous_id)
      have hφ_per : Function.Periodic φ T := fun u ↦ by
        dsimp only [φ, g]
        rw [show t / (m : ℝ) - (u + T) = (t / (m : ℝ) - u) - T from by ring,
          ← (periodic_iff_forall_sub_eq x T).mp hT.1.2 (t / (m : ℝ) - u)]
      have hint2 : (∫ u in (0 : ℝ)..2, φ u) = 0 := by
        have hsub := intervalIntegral.integral_comp_sub_left g (t / (m : ℝ))
          (a := (0 : ℝ)) (b := 2)
        simp only [sub_zero] at hsub
        have hzero := integral_two_eq_zero_of_isSol_periodic_two hf_cont.continuousOn hx hper2
          (t / (m : ℝ))
        rw [intervalIntegral.integral_const_mul, mul_eq_zero] at hzero
        exact hsub.trans (hzero.resolve_left hr.ne')
      have hintT : (∫ u in (0 : ℝ)..T, φ u) = 0 := by
        have hz := hφ_per.intervalIntegral_add_zsmul_eq (m : ℤ) 0
          (fun _ _ ↦ hφ_cont.intervalIntegrable _ _)
        rw [zero_add, zsmul_eq_mul, Int.cast_natCast, ← hmT, hint2, zero_add, zsmul_eq_mul,
          Int.cast_natCast, eq_comm, mul_eq_zero] at hz
        exact hz.resolve_left hm_pos.ne'
      have hint_tail : (∫ u in (1 / (m : ℝ))..1, φ u) = 0 := by
        have h1_eq : (1 : ℝ) = 1 / (m : ℝ) + (k : ℤ) • T := by
          have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 1 := by rw [hk_eq]; push_cast; ring
          have hT_eq : T = 2 / (m : ℝ) := (eq_div_iff hm_pos.ne').mpr (by linarith)
          rw [zsmul_eq_mul, Int.cast_natCast, hT_eq]
          field_simp [hm_pos.ne']; linarith
        have hz := hφ_per.intervalIntegral_add_zsmul_eq (k : ℤ) (1 / (m : ℝ))
          (fun _ _ ↦ hφ_cont.intervalIntegrable _ _)
        rw [← h1_eq, hφ_per.intervalIntegral_add_eq (1 / (m : ℝ)) 0, zero_add, hintT,
          smul_zero] at hz
        exact hz
      have hint_eq : (∫ u in (0 : ℝ)..1, φ u) = ∫ u in (0 : ℝ)..(1 / (m : ℝ)), φ u := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (μ := volume) 0 (1 / (m : ℝ)))
          (hφ_cont.intervalIntegrable (μ := volume) (1 / (m : ℝ)) 1)
        linarith
      have hscale : (1 / (m : ℝ)) * ∫ s in (0 : ℝ)..1, (Real.exp (y (t - s)) - 1) =
          ∫ u in (0 : ℝ)..(1 / (m : ℝ)), φ u := by
        have hcongr : (∫ s in (0 : ℝ)..1, (Real.exp (y (t - s)) - 1)) =
            ∫ s in (0 : ℝ)..1, φ ((1 / (m : ℝ)) * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [φ, g, y]
            rw [show t / (m : ℝ) - 1 / (m : ℝ) * s = (t - s) / (m : ℝ) from by ring]
        rw [hcongr]
        simpa only [smul_eq_mul, mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left φ (1 / (m : ℝ)) (a := (0 : ℝ)) (b := 1)
      refine hderiv_raw.congr_deriv ?_
      have hcongr_lhs : (-∫ u in (0 : ℝ)..1, r * g (t / (m : ℝ) - u)) * (1 / (m : ℝ)) =
          (-r * ∫ u in (0 : ℝ)..1, φ u) * (1 / (m : ℝ)) := by
        rw [intervalIntegral.integral_const_mul]; change -(r * ∫ u in (0 : ℝ)..1, φ u) * _ = _; ring
      have hcongr_rhs : (-∫ s in (0 : ℝ)..1, (r / (m : ℝ) ^ 2) * (Real.exp (y (t - s)) - 1)) =
          -(r / (m : ℝ) ^ 2) * ∫ s in (0 : ℝ)..1, (Real.exp (y (t - s)) - 1) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hcongr_lhs, hcongr_rhs, hint_eq, ← hscale]; ring
    have hr_div_pi :=
      (eq_shift_logisticSol_of_isSol (div_pos hr (sq_pos_of_pos hm_pos)) hy_sol hy_min).1
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    exact hr_div_pi.trans_le (div_le_self hr.le hm1_real)
  · intro hrpi
    obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hrpi
    obtain ⟨hsol, hmin, -⟩ := isSol_logisticSol hk hr_eq
    exact ⟨logisticSol k, hsol, exists_ne_of_isLeast_periodic hmin, hmin.1.2⟩

/-- Non-constant period-`2` solution equivalence for the logistic distributed DDE (`r > 0`),
including the constant half-period sum condition `x(t) + x(t - 1) = c`. -/
theorem thm_Ex2_nonconst {r : ℝ} (hr : 0 < r) :
    ((∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
        (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧ Function.Periodic x 2) ↔ Real.pi ^ 2 / 2 < r) ∧
      ((∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
          (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧ Function.Periodic x 2 ∧
          ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) ↔ Real.pi ^ 2 / 2 < r) := by
  have hiff := exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff hr
  refine ⟨hiff, ?_⟩
  constructor
  · rintro ⟨x, hx, hne, hper, _⟩
    exact hiff.mp ⟨x, hx, hne, hper⟩
  · intro hrpi
    obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hrpi
    obtain ⟨hsol, hmin, hsum, -⟩ := isSol_logisticSol hk hr_eq
    exact ⟨logisticSol k, hsol, exists_ne_of_isLeast_periodic hmin, hmin.1.2, logisticSumConst k,
      hsum⟩

/-- Counterexamples showing why literal Definition 1 (`Function.Periodic x 2`, without
non-constancy or minimal period `2`) fails the characterization of `logisticSol`:
1. At `r = 1` (`0 < 1` and `¬ π² / 2 < 1`), `x ≡ 0` satisfies `IsSol`, `Function.Periodic · 2`,
   and `x(t) + x(t - 1) = 0`.
2. At `r = 50 > 9 π² / 2`, the odd-harmonic rescaling `t ↦ logisticSol k (3 * t)` (where
   `50 = 9 nakataParamFn k`) is a non-constant `2`-periodic solution satisfying
   `x(t) + x(t - 1) = logisticSumConst k`, yet `2` is not its minimal positive period.
3. Consequently, the unguarded `↔` without non-constancy fails. -/
theorem thm_Ex2_trivial_const_counterexample :
    ((0 : ℝ) < 1 ∧ ¬ Real.pi ^ 2 / 2 < 1 ∧
      let x₀ : ℝ → ℝ := fun _ ↦ 0
      IsSol (fun z ↦ (1 : ℝ) * (Real.exp z - 1)) Set.univ x₀ ∧
        Function.Periodic x₀ 2 ∧ (∀ t : ℝ, x₀ t + x₀ (t - 1) = 0)) ∧
      (9 * Real.pi ^ 2 / 2 < (50 : ℝ) ∧
        ∃ k ∈ Set.Ioo (0 : ℝ) 1, (50 : ℝ) = 9 * nakataParamFn k ∧
          let y : ℝ → ℝ := fun t ↦ logisticSol k (3 * t)
          IsSol (fun z ↦ (50 : ℝ) * (Real.exp z - 1)) Set.univ y ∧
            (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧ Function.Periodic y 2 ∧
            (∀ t : ℝ, y t + y (t - 1) = logisticSumConst k) ∧
            ¬ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic y p} 2) ∧
      ¬ (∀ r : ℝ, 0 < r →
        ((∃ x : ℝ → ℝ, IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
            Function.Periodic x 2 ∧ ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) ↔
          Real.pi ^ 2 / 2 < r)) := by
  have hnot_pi : ¬ Real.pi ^ 2 / 2 < (1 : ℝ) := by nlinarith [Real.pi_gt_three]
  have h0_sol : IsSol (fun z ↦ (1 : ℝ) * (Real.exp z - 1)) Set.univ (fun _ : ℝ ↦ (0 : ℝ)) :=
    isSol_zero_of_map_zero (Set.mem_univ 0) (by simp)
  have hpi50 : 9 * Real.pi ^ 2 / 2 < (50 : ℝ) := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  obtain ⟨k, ⟨hk, hr9⟩, -⟩ := existsUnique_nakataParamFn_eq (r := 50 / 9) (by linarith)
  obtain ⟨hsol, hmin, hsum, -⟩ := isSol_logisticSol hk hr9
  have hf_cont : ContinuousOn (fun z : ℝ ↦ (50 / 9 : ℝ) * (Real.exp z - 1)) Set.univ :=
    (continuous_const.mul (Real.continuous_exp.sub continuous_const)).continuousOn
  obtain ⟨hy_param, _⟩ := isParamSol_odd_rescaling hf_cont hsol hmin.1.2 2 (by norm_num)
  have h3 : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have hy_sol : IsSol (fun z ↦ (50 : ℝ) * (Real.exp z - 1)) Set.univ
      (fun t ↦ logisticSol k (3 * t)) := fun t ↦ by
    have hpt := hy_param t
    rw [h3] at hpt
    refine ⟨Set.mem_univ _, hpt.2.congr_deriv ?_⟩
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hper_notmin := not_isLeast_periodic_two_of_odd_rescaling hmin.1.2 (n := 2) le_rfl
  have hy_min := isLeast_periodic_odd_rescaling hmin 2 (by norm_num)
  rw [h3] at hper_notmin hy_min
  have hy_sum : ∀ t : ℝ, logisticSol k (3 * t) + logisticSol k (3 * (t - 1)) =
      logisticSumConst k := fun t ↦ by
    have harg : 3 * (t - 1) = (3 * t - 1) - 2 := by ring
    rw [harg, ← (periodic_iff_forall_sub_eq (logisticSol k) 2).mp hmin.1.2 (3 * t - 1)]
    exact hsum (3 * t)
  refine ⟨⟨zero_lt_one, hnot_pi, h0_sol, fun _ ↦ rfl, fun _ ↦ by norm_num⟩,
    ⟨hpi50, k, hk, by linarith, hy_sol, exists_ne_of_isLeast_periodic hy_min,
      hper_notmin.1, hy_sum, hper_notmin.2⟩, fun h ↦ ?_⟩
  exact hnot_pi ((h 1 zero_lt_one).mp ⟨fun _ ↦ 0, h0_sol, fun _ ↦ rfl, 0, fun _ ↦ by norm_num⟩)

/-- Standing-hypothesis non-vacuity witness for Section 5.2: for
`r = 10 > π² / 2`, `f(z) = r(e^z - 1)` is locally Lipschitz on `ℝ`, and the logistic distributed DDE
admits an explicit non-constant solution of minimal positive period `2` with
`x(t) + x(t - 1) = c < 0`. -/
theorem thm_Ex2_standing_nonvacuity :
    ∃ (r : ℝ) (x : ℝ → ℝ) (c : ℝ),
      0 < r ∧ Real.pi ^ 2 / 2 < r ∧
      LocallyLipschitzOn Set.univ (fun z ↦ r * (Real.exp z - 1)) ∧
      IsSol (fun z ↦ r * (Real.exp z - 1)) Set.univ x ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
      (∀ t : ℝ, x t + x (t - 1) = c) ∧
      c < 0 := by
  have hpi : Real.pi ^ 2 / 2 < (10 : ℝ) := by nlinarith [Real.pi_pos, Real.pi_le_four]
  obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hpi
  obtain ⟨hsol, hmin, hsum, hneg⟩ := isSol_logisticSol hk hr_eq
  exact ⟨10, logisticSol k, logisticSumConst k, by norm_num, hpi,
    locallyLipschitzOn_exp_sub_one_mul 10 Set.univ, hsol, hmin, hsum, hneg⟩

/-- Bounded-domain globally Lipschitz non-vacuity witness for the logistic distributed DDE:
for `r = 10 > π² / 2`, there exist a symmetric bounded open interval `D = (-M, M)` containing `0`
on which `z ↦ r * (e^z - 1)` is globally Lipschitz and a `D`-valued solution `x` of minimal
positive period `2` with constant half-period sum `x(t) + x(t - 1) = c < 0`. -/
theorem thm_Ex2_lipschitz_domain_nonvacuity :
    ∃ (r : ℝ) (D : Set ℝ) (K : ℝ≥0) (x : ℝ → ℝ) (c : ℝ),
      0 < r ∧ Real.pi ^ 2 / 2 < r ∧
      IsOpen D ∧ Convex ℝ D ∧ (0 : ℝ) ∈ D ∧ (∀ z ∈ D, -z ∈ D) ∧
      LipschitzOnWith K (fun z ↦ r * (Real.exp z - 1)) D ∧
      IsSol (fun z ↦ r * (Real.exp z - 1)) D x ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
      (∀ t : ℝ, x t + x (t - 1) = c) ∧
      c < 0 := by
  have hpi : Real.pi ^ 2 / 2 < (10 : ℝ) := by nlinarith [Real.pi_pos, Real.pi_le_four]
  obtain ⟨k, ⟨hk, hr_eq⟩, -⟩ := existsUnique_nakataParamFn_eq hpi
  obtain ⟨hsol, hmin, hsum, hneg⟩ := isSol_logisticSol hk hr_eq
  have habs_cont : Continuous (fun t : ℝ ↦ |logisticSol k t|) :=
    continuous_abs.comp hsol.continuous
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_two⟩ habs_cont.continuousOn
  let M : ℝ := |logisticSol k t₀| + 1
  have hM_pos : 0 < M := by positivity
  have hmem : ∀ t : ℝ, logisticSol k t ∈ Set.Ioo (-M) M := fun t ↦ by
    obtain ⟨s, hs, hper⟩ := periodic_two_mem_Icc hmin.1.2 t
    have hle : |logisticSol k t| ≤ |logisticSol k t₀| := by
      rw [hper]
      exact ht₀ hs
    exact abs_lt.mp (by dsimp only [M]; linarith)
  have hsol_D : IsSol (fun z ↦ (10 : ℝ) * (Real.exp z - 1)) (Set.Ioo (-M) M) (logisticSol k) :=
    fun t ↦ ⟨hmem t, (hsol t).2⟩
  refine ⟨10, Set.Ioo (-M) M, ⟨10 * Real.exp M, by positivity⟩, logisticSol k, logisticSumConst k,
    by norm_num, hpi, isOpen_Ioo, convex_Ioo (-M) M, ⟨by linarith, hM_pos⟩,
    fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩,
    lipschitzOnWith_exp_sub_one_mul_Ioo (r := 10) (M := M) (by norm_num),
    hsol_D, hmin, hsum, hneg⟩

end Papers.arxiv_2207_13615

end
