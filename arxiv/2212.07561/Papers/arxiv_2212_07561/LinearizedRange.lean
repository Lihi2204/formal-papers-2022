/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.PeriodDerivative
public import Papers.arxiv_2212_07561.VariationalMinimization
public import PaperLib.Analysis.ODE.Hill.SpectralIndex
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Range and Kernel Analysis of the Linearized Hill Operator

Formalization of Section 3 (`\label{operator}`, `\label{varform}`, `\label{gensol}`,
`\label{1range}`, `\label{phirange}`, and `\label{positivityh}`–`\label{orthogonalityL1}`) of
Giovana Alves and Fábio Natali, *Monotonicity of the period map for the equation
$-\varphi''+\varphi-\varphi^{k}=0$* (`arXiv:2212.07561`), together with a counterexample to the
line-464 claim `\nu = 1 / 2` in Lemma `\label{lemamin}`, proved under standard Lean axioms.

## Main declarations

* **Linearized potential, Hill operator, and quadratic form** (`\label{operator}`):
  `linearizedPotential`, `linearizedPotentialNat`, `linearizedHillOp`, `linearizedHillForm`,
  `linearizedHillOp_deriv_eq_zero`, `linearizedHillOp_deriv_eq_zero_nat`,
  `linearizedHillOp_self_eq`, `linearizedHillOp_self_eq_nat`, `linearizedHillOp_one_eq`,
  `linearizedHillForm_self_neg`, `linearizedHillForm_self_neg_of_odd`.
* **Variation of parameters** (`\label{varform}`, `\label{gensol}`):
  `varParamsParticular`, `contDiff_two_varParamsParticular`,
  `inhomog_linearized_varParamsParticular`, `periodic_varParamsParticular_of_integral_eq_zero`.
* **Range characterization and sign-comparison integral** (`\label{1range}`, `\label{phirange}`,
  `\label{positivityh}`–`\label{orthogonalityL1}`):
  `phi_pow_mem_range_linearizedHillOp`, `phi_pow_mem_range_linearizedHillOp_nat`,
  `one_mem_range_linearizedHillOp_signChanging`,
  `phi_pow_sub_one_mem_range_linearizedHillOp_signChanging`,
  `one_mem_range_linearizedHillOp_pos_of_ker_eq_span`,
  `phi_pow_sub_one_mem_range_linearizedHillOp_pos_of_ker_eq_span`,
  `integral_pos_wave_sub_mul_even_ker_neg`, `integral_pos_wave_sub_mul_even_ker_ne_zero`.
* **Erratum 2 counterexample**:
  `erratum2_minEnergyValue_quarter_three_le_quarter`,
  `erratum2_minEnergyValue_quarter_three_ne_half`.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 3 (lines 279–312, 386–415,
  464, 475–487): linearized operator `\label{operator}`, variation of parameters
  `\label{varform}`–`\label{gensol}`, Lemmas `\label{1range}` and `\label{phirange}`, and
  sign-comparison integral `\label{positivityh}`–`\label{orthogonalityL1}`.
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE AddCircle HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Linearized Potential, Hill Operator, and Quadratic Form (`\label{operator}`) -/

/-- Linearized Hill potential `Q(x) = 1 - k φ(x)^{k - 1}` around a wave profile `φ` (`1 < k`). -/
noncomputable def linearizedPotential (k : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - k * φ x ^ (k - 1)

/-- Functional-level definition of `linearizedPotential`. -/
theorem linearizedPotential_def (k : ℝ) (φ : ℝ → ℝ) :
    linearizedPotential k φ = fun x ↦ 1 - k * φ x ^ (k - 1) := by rfl

/-- Pointwise evaluation of `linearizedPotential`. -/
@[simp, grind =]
theorem linearizedPotential_apply (k : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    linearizedPotential k φ x = 1 - k * φ x ^ (k - 1) := by rfl

/-- Linearized Hill potential `Q(x) = 1 - k φ(x)^{k - 1}` for integer exponent `k : ℕ`. -/
noncomputable def linearizedPotentialNat (k : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - (k : ℝ) * φ x ^ (k - 1)

/-- Functional-level definition of `linearizedPotentialNat`. -/
theorem linearizedPotentialNat_def (k : ℕ) (φ : ℝ → ℝ) :
    linearizedPotentialNat k φ = fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1) := by rfl

/-- Pointwise evaluation of `linearizedPotentialNat`. -/
@[simp, grind =]
theorem linearizedPotentialNat_apply (k : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    linearizedPotentialNat k φ x = 1 - (k : ℝ) * φ x ^ (k - 1) := by rfl

/-- Agreement of `linearizedPotentialNat k φ` with `linearizedPotential (k : ℝ) φ` when `1 ≤ k`. -/
theorem linearizedPotentialNat_eq_linearizedPotential {k : ℕ} (hk1 : 1 ≤ k) (φ : ℝ → ℝ) :
    linearizedPotentialNat k φ = linearizedPotential (k : ℝ) φ := by
  funext x
  simp only [linearizedPotentialNat_apply, linearizedPotential_apply]
  rw [← Nat.cast_one, ← Nat.cast_sub hk1, Real.rpow_natCast]

/-- Linearized periodic Hill operator `ℒ u = -u'' + (1 - k φ^{k - 1}) u` on `H²_per([0, L])`
(`\label{operator}`). -/
noncomputable def linearizedHillOp (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    AddCircle.PeriodicH L 2 →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  HillOperator.hillOp L (AddCircle.liftContinuous L hQ hperQ)

/-- Functional-level definition of `linearizedHillOp`. -/
theorem linearizedHillOp_def (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    linearizedHillOp L k φ hQ hperQ =
      HillOperator.hillOp L (AddCircle.liftContinuous L hQ hperQ) := by rfl

/-- Pointwise evaluation of `linearizedHillOp`. -/
@[simp, grind =]
theorem linearizedHillOp_apply (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) (u : AddCircle.PeriodicH L 2) :
    linearizedHillOp L k φ hQ hperQ u =
      HillOperator.hillOp L (AddCircle.liftContinuous L hQ hperQ) u := by rfl

/-- Associated quadratic form `ℬ(u, v) = ⟨u', v'⟩_{L²} + ⟨(1 - k φ^{k - 1}) u, v⟩_{L²}` on
`H¹_per([0, L])`. -/
noncomputable def linearizedHillForm (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L)
    (u v : AddCircle.PeriodicH L 1) : ℝ :=
  HillOperator.hillForm L (AddCircle.liftContinuous L hQ hperQ) u v

/-- Functional-level definition of `linearizedHillForm`. -/
theorem linearizedHillForm_def (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    linearizedHillForm L k φ hQ hperQ =
      HillOperator.hillForm L (AddCircle.liftContinuous L hQ hperQ) := by rfl

/-- Pointwise evaluation of `linearizedHillForm`. -/
@[simp, grind =]
theorem linearizedHillForm_apply (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L)
    (u v : AddCircle.PeriodicH L 1) :
    linearizedHillForm L k φ hQ hperQ u v =
      HillOperator.hillForm L (AddCircle.liftContinuous L hQ hperQ) u v := by rfl

private lemma hillOp_ofContDiffTwo_eq_liftRealL2 (L : ℝ) [hL : Fact (0 < L)]
    {Q_r f_r u : ℝ → ℝ} (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hfr : Continuous f_r) (hpfr : Function.Periodic f_r L)
    (hucd : ContDiff ℝ 2 u) (huper : Function.Periodic u L)
    (heq : ∀ x : ℝ, -iteratedDeriv 2 u x + Q_r x * u x = f_r x) :
    HillOperator.hillOp L (AddCircle.liftContinuous L hQr hpQr)
      (AddCircle.PeriodicH.ofContDiffTwo L hucd huper) =
      AddCircle.liftRealL2 L hfr hpfr := by
  generalize hu₂ : AddCircle.PeriodicH.ofContDiffTwo L hucd huper = u₂
  rw [HillOperator.hillOp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (-u₂.deriv 2)
      (AddCircle.mulContL2 L (AddCircle.liftContinuous L hQr hpQr) u₂.val),
    Lp.coeFn_neg (u₂.deriv 2),
    AddCircle.coeFn_mulContL2 L (AddCircle.liftContinuous L hQr hpQr) u₂.val,
    AddCircle.coeFn_liftRealL2 L _ _,
    AddCircle.coeFn_liftRealL2 L hucd.continuous huper,
    AddCircle.coeFn_liftRealL2 L hfr hpfr] with x hx1 hx2 hx3 hx4 hx5 hx6
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hx1, Pi.add_apply, hx2, Pi.neg_apply, hx3, ← hu₂,
    AddCircle.PeriodicH.deriv_two_ofContDiffTwo, AddCircle.PeriodicH.val_ofContDiffTwo,
    hx4, hx5, hx6,
    AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe,
    AddCircle.liftContinuous_coe]
  exact heq y

/-- Linearized Hill equation `IsHillSol (linearizedPotential k φ) (deriv φ)` for any positive
solution `φ` of `-φ'' + φ - φ^k = 0`. -/
theorem isHillSol_deriv_of_isPowerWaveSol_of_pos {k : ℝ} {φ : ℝ → ℝ}
    (hsol : IsPowerWaveSol k φ) (hpos : ∀ x : ℝ, 0 < φ x) :
    IsHillSol (linearizedPotential k φ) (deriv φ) := by
  have hdd_eq : deriv (deriv φ) = fun x ↦ φ x - φ x ^ k := funext fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith
  have hdd_c1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    rw [hdd_eq]
    have hφ1 : ContDiff ℝ 1 φ := hsol.contDiff.of_le (by norm_num)
    refine hφ1.sub ?_
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hφ1.contDiffAt).rpow_const_of_ne (hpos x).ne'
  have hdφ_diff : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := φ)).mp hsol.contDiff).2.2.differentiable
      one_ne_zero
  have hp_c2 : ContDiff ℝ 2 (deriv φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdφ_diff, by simp, hdd_c1⟩
  have hφ_diff : Differentiable ℝ φ := hsol.contDiff.differentiable (by decide)
  have hdd_deriv : ∀ x : ℝ,
      HasDerivAt (deriv (deriv φ)) (linearizedPotential k φ x * deriv φ x) x := fun x ↦ by
    have hrhs : HasDerivAt (fun t ↦ φ t - φ t ^ k)
        (linearizedPotential k φ x * deriv φ x) x := by
      have h1 := (hφ_diff x).hasDerivAt
      have h2 := h1.rpow_const (p := k) (Or.inl (hpos x).ne')
      exact (h1.sub h2).congr_deriv (by simp only [linearizedPotential_apply]; ring)
    rwa [← hdd_eq] at hrhs
  rw [isHillSol_iff]
  refine ⟨hp_c2, fun x ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hdd_deriv x).deriv]
  ring

/-- Linearized Hill equation `IsHillSol (linearizedPotentialNat k φ) (deriv φ)` for any integer
exponent `k : ℕ` and solution `φ` of `-φ'' + φ - φ^k = 0`. -/
theorem isHillSol_deriv_of_isPowerWaveSol_nat {k : ℕ} {φ : ℝ → ℝ}
    (hsol : IsPowerWaveSol (k : ℝ) φ) :
    IsHillSol (linearizedPotentialNat k φ) (deriv φ) := by
  have hdd_eq : deriv (deriv φ) = fun x ↦ φ x - φ x ^ k := funext fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      Real.rpow_natCast] at h2
    linarith
  have hdd_c1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    rw [hdd_eq]
    have hφ1 : ContDiff ℝ 1 φ := hsol.contDiff.of_le (by norm_num)
    exact hφ1.sub (hφ1.pow k)
  have hdφ_diff : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := φ)).mp hsol.contDiff).2.2.differentiable
      one_ne_zero
  have hp_c2 : ContDiff ℝ 2 (deriv φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdφ_diff, by simp, hdd_c1⟩
  have hφ_diff : Differentiable ℝ φ := hsol.contDiff.differentiable (by decide)
  have hdd_deriv : ∀ x : ℝ,
      HasDerivAt (deriv (deriv φ)) (linearizedPotentialNat k φ x * deriv φ x) x := fun x ↦ by
    have hrhs : HasDerivAt (fun t ↦ φ t - φ t ^ k)
        (linearizedPotentialNat k φ x * deriv φ x) x := by
      have h1 : HasDerivAt φ (deriv φ x) x := (hφ_diff x).hasDerivAt
      have h2 := HasDerivAt.pow h1 k
      exact (h1.sub h2).congr_deriv (by simp only [linearizedPotentialNat_apply]; ring)
    rwa [← hdd_eq] at hrhs
  rw [isHillSol_iff]
  refine ⟨hp_c2, fun x ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hdd_deriv x).deriv]
  ring

/-- Translation symmetry: `φ'` belongs to `ker(ℒ)` for any positive `L`-periodic solution `φ` of
`-φ'' + φ - φ^k = 0`. -/
theorem linearizedHillOp_deriv_eq_zero (L : ℝ) [hL : Fact (0 < L)] {k : ℝ}
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) (hper : Function.Periodic φ L)
    (hpos : ∀ x : ℝ, 0 < φ x)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    have hp_sol := isHillSol_deriv_of_isPowerWaveSol_of_pos hsol hpos
    linearizedHillOp L k φ hQ hperQ
      (AddCircle.PeriodicH.ofContDiffTwo L (isHillSol_iff _ _ |>.mp hp_sol).1
        hper.deriv) = 0 := by
  intro hp_sol
  rw [linearizedHillOp_apply, HillOperator.hillOp_eq_zero_iff_isHillSol L hQ hperQ]
  simpa [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] using hp_sol

/-- Translation symmetry for integer exponent `k : ℕ` (`1 ≤ k`): `φ'` belongs to `ker(ℒ)` for
any `L`-periodic solution `φ` of `-φ'' + φ - φ^k = 0`. -/
theorem linearizedHillOp_deriv_eq_zero_nat (L : ℝ) [hL : Fact (0 < L)] {k : ℕ} (hk1 : 1 ≤ k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hper : Function.Periodic φ L)
    (hQ : Continuous (linearizedPotential (k : ℝ) φ))
    (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L) :
    have hp_sol := isHillSol_deriv_of_isPowerWaveSol_nat hsol
    linearizedHillOp L (k : ℝ) φ hQ hperQ
      (AddCircle.PeriodicH.ofContDiffTwo L (isHillSol_iff _ _ |>.mp hp_sol).1
        hper.deriv) = 0 := by
  intro hp_sol
  rw [linearizedHillOp_apply, HillOperator.hillOp_eq_zero_iff_isHillSol L hQ hperQ]
  have hp_sol' : IsHillSol (linearizedPotential (k : ℝ) φ) (deriv φ) := by
    rwa [← linearizedPotentialNat_eq_linearizedPotential hk1]
  simpa [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] using hp_sol'

/-- Linearized operator evaluated on `φ` itself: `ℒ(φ) = (1 - k) φ^k` (line 412 of paper). -/
theorem linearizedHillOp_self_eq (L : ℝ) [hL : Fact (0 < L)] {k : ℝ}
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) (hper : Function.Periodic φ L)
    (hpos : ∀ x : ℝ, 0 < φ x)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    have hfk : Continuous (fun x ↦ (1 - k) * φ x ^ k) :=
      continuous_const.mul (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne')
    have hperfk : Function.Periodic (fun x ↦ (1 - k) * φ x ^ k) L := fun x ↦ by
      dsimp only; rw [hper x]
    linearizedHillOp L k φ hQ hperQ (AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper) =
      AddCircle.liftRealL2 L hfk hperfk := by
  intro hfk hperfk
  rw [linearizedHillOp_apply]
  refine hillOp_ofContDiffTwo_eq_liftRealL2 L hQ hperQ hfk hperfk hsol.contDiff hper fun x ↦ ?_
  have hpow : φ x ^ (k - 1) * φ x = φ x ^ k := by
    have h1 := Real.rpow_add_one (hpos x).ne' (k - 1)
    rw [sub_add_cancel] at h1
    exact h1.symm
  have hode := hsol.ode x
  simp only [linearizedPotential_apply]
  calc
    -iteratedDeriv 2 φ x + (1 - k * φ x ^ (k - 1)) * φ x
      = (-iteratedDeriv 2 φ x + φ x - φ x ^ k) + (φ x ^ k - k * (φ x ^ (k - 1) * φ x)) := by
          ring
    _ = 0 + (φ x ^ k - k * φ x ^ k) := by rw [hode, hpow]
    _ = (1 - k) * φ x ^ k := by ring

/-- Linearized operator evaluated on `φ` itself for integer exponent `k : ℕ` (`1 ≤ k`):
`ℒ(φ) = (1 - k) φ^k`. -/
theorem linearizedHillOp_self_eq_nat (L : ℝ) [hL : Fact (0 < L)] {k : ℕ} (hk1 : 1 ≤ k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hper : Function.Periodic φ L)
    (hQ : Continuous (linearizedPotential (k : ℝ) φ))
    (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L) :
    have hfk : Continuous (fun x ↦ (1 - (k : ℝ)) * φ x ^ k) :=
      continuous_const.mul (hsol.contDiff.continuous.pow k)
    have hperfk : Function.Periodic (fun x ↦ (1 - (k : ℝ)) * φ x ^ k) L := fun x ↦ by
      dsimp only; rw [hper x]
    linearizedHillOp L (k : ℝ) φ hQ hperQ (AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper) =
      AddCircle.liftRealL2 L hfk hperfk := by
  intro hfk hperfk
  rw [linearizedHillOp_apply]
  refine hillOp_ofContDiffTwo_eq_liftRealL2 L hQ hperQ hfk hperfk hsol.contDiff hper fun x ↦ ?_
  have hpow : φ x ^ (k - 1) * φ x = φ x ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hode := hsol.ode x
  rw [Real.rpow_natCast] at hode
  have hQx : linearizedPotential (k : ℝ) φ x = 1 - (k : ℝ) * φ x ^ (k - 1) := by
    rw [← linearizedPotentialNat_eq_linearizedPotential hk1, linearizedPotentialNat_apply]
  rw [hQx]
  calc
    -iteratedDeriv 2 φ x + (1 - (k : ℝ) * φ x ^ (k - 1)) * φ x
      = (-iteratedDeriv 2 φ x + φ x - φ x ^ k) + (φ x ^ k - (k : ℝ) * (φ x ^ (k - 1) * φ x)) := by
          ring
    _ = 0 + (φ x ^ k - (k : ℝ) * φ x ^ k) := by rw [hode, hpow]
    _ = (1 - (k : ℝ)) * φ x ^ k := by ring

/-- Linearized operator evaluated on the constant function `1`: `ℒ(1) = 1 - k φ^{k - 1}`
(line 414 of paper). -/
theorem linearizedHillOp_one_eq (L : ℝ) [hL : Fact (0 < L)] (k : ℝ) (φ : ℝ → ℝ)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    linearizedHillOp L k φ hQ hperQ
      (AddCircle.PeriodicH.ofContDiffTwo L (contDiff_const (c := (1 : ℝ))) fun _ ↦ rfl) =
      AddCircle.liftRealL2 L hQ hperQ := by
  rw [linearizedHillOp_apply]
  refine hillOp_ofContDiffTwo_eq_liftRealL2 L hQ hperQ hQ hperQ
    (contDiff_const (c := (1 : ℝ))) (fun _ ↦ rfl) fun x ↦ ?_
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  rw [hd2, neg_zero, zero_add, mul_one]

/-- Negative quadratic form on a positive periodic wave:
`ℬ(φ, φ) = (1 - k) ∫₀ᴸ φ(x)^{k + 1} dx < 0` (`1 < k`). -/
theorem linearizedHillForm_self_neg (L : ℝ) [hL : Fact (0 < L)] {k : ℝ} (hk : 1 < k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) (hper : Function.Periodic φ L)
    (hpos : ∀ x : ℝ, 0 < φ x)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    let u := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper)
    linearizedHillForm L k φ hQ hperQ u u = (1 - k) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) ∧
      linearizedHillForm L k φ hQ hperQ u u < 0 := by
  intro u
  set u₂ := AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper
  have hinner : linearizedHillForm L k φ hQ hperQ u u =
      ⟪linearizedHillOp L k φ hQ hperQ u₂, u.val⟫_ℝ := by
    rw [linearizedHillForm_apply, linearizedHillOp_apply, HillOperator.inner_hillOp_left]
  have huval : u.val = AddCircle.liftRealL2 L hsol.contDiff.continuous hper := by
    rw [AddCircle.PeriodicH.val_toLower, AddCircle.PeriodicH.val_ofContDiffTwo]
  have hint_eq : ∫ x in (0 : ℝ)..L, ((1 - k) * φ x ^ k) * φ x =
      (1 - k) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_add_one (hpos x).ne']
  have hform : linearizedHillForm L k φ hQ hperQ u u =
      (1 - k) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) := by
    rw [hinner, linearizedHillOp_self_eq L hsol hper hpos hQ hperQ, huval]
    exact (AddCircle.inner_liftRealL2 L _ _ _ _).trans hint_eq
  refine ⟨hform, ?_⟩
  rw [hform]
  have hcont : Continuous (fun x ↦ φ x ^ (k + 1)) :=
    hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'
  have hint_pos : 0 < ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) :=
    intervalIntegral.integral_pos hL.out hcont.continuousOn
      (fun x _ ↦ Real.rpow_nonneg (hpos x).le _)
      ⟨0, ⟨le_rfl, hL.out.le⟩, Real.rpow_pos_of_pos (hpos 0) _⟩
  exact mul_neg_of_neg_of_pos (by linarith) hint_pos

/-- Negative quadratic form on a nontrivial odd-power periodic wave:
`ℬ(φ, φ) = (1 - k) ∫₀ᴸ φ(x)^{k + 1} dx < 0` (`k : ℕ`, `1 < k`, `Odd k`, `φ ≠ 0`). -/
theorem linearizedHillForm_self_neg_of_odd (L : ℝ) [hL : Fact (0 < L)] {k : ℕ}
    (hk1 : 1 < k) (hkodd : Odd k) {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ)
    (hper : Function.Periodic φ L) (hφ_ne : φ ≠ 0)
    (hQ : Continuous (linearizedPotential (k : ℝ) φ))
    (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L) :
    let u := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper)
    linearizedHillForm L (k : ℝ) φ hQ hperQ u u =
        (1 - (k : ℝ)) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) ∧
      linearizedHillForm L (k : ℝ) φ hQ hperQ u u < 0 := by
  intro u
  set u₂ := AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper
  have hinner : linearizedHillForm L (k : ℝ) φ hQ hperQ u u =
      ⟪linearizedHillOp L (k : ℝ) φ hQ hperQ u₂, u.val⟫_ℝ := by
    rw [linearizedHillForm_apply, linearizedHillOp_apply, HillOperator.inner_hillOp_left]
  have huval : u.val = AddCircle.liftRealL2 L hsol.contDiff.continuous hper := by
    rw [AddCircle.PeriodicH.val_toLower, AddCircle.PeriodicH.val_ofContDiffTwo]
  have hint_eq : ∫ x in (0 : ℝ)..L, ((1 - (k : ℝ)) * φ x ^ k) * φ x =
      (1 - (k : ℝ)) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_assoc, ← pow_succ]
  have hform : linearizedHillForm L (k : ℝ) φ hQ hperQ u u =
      (1 - (k : ℝ)) * ∫ x in (0 : ℝ)..L, φ x ^ (k + 1) := by
    rw [hinner, linearizedHillOp_self_eq_nat L (Nat.one_le_of_lt hk1) hsol hper hQ hperQ, huval]
    exact (AddCircle.inner_liftRealL2 L _ _ _ _).trans hint_eq
  refine ⟨hform, ?_⟩
  rw [hform]
  obtain ⟨m, rfl⟩ := hkodd
  have hpow_sq : ∀ x : ℝ, φ x ^ (2 * m + 1 + 1) = (φ x ^ (m + 1)) ^ 2 := fun x ↦ by
    rw [← pow_mul]
    congr 1
    omega
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφ_ne
  let n : ℤ := ⌊x₀ / L⌋
  let r : ℝ := x₀ - n * L
  have hr_mem : r ∈ Icc 0 L :=
    ⟨by linarith [(le_div_iff₀ hL.out).mp (Int.floor_le (x₀ / L))],
      by linarith [(div_lt_iff₀ hL.out).mp (Int.lt_floor_add_one (x₀ / L))]⟩
  have hfr : φ r ≠ 0 := by
    have hp := hper.int_mul n r
    have hrx₀ : r + (n : ℝ) * L = x₀ := by dsimp [r]; ring
    rw [hrx₀] at hp
    rwa [← hp]
  have hcont : Continuous (fun x ↦ φ x ^ (2 * m + 1 + 1)) :=
    hsol.contDiff.continuous.pow (2 * m + 1 + 1)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..L, φ x ^ (2 * m + 1 + 1) :=
    intervalIntegral.integral_pos hL.out hcont.continuousOn
      (fun x _ ↦ by rw [hpow_sq]; exact sq_nonneg _)
      ⟨r, hr_mem, by rw [hpow_sq]; exact sq_pos_of_ne_zero (pow_ne_zero (m + 1) hfr)⟩
  have hk_real : (1 : ℝ) < (2 * m + 1 : ℕ) := by exact_mod_cast hk1
  exact mul_neg_of_neg_of_pos (by linarith) hint_pos

/-! ### 2. Variation of Parameters (`\label{varform}`, `\label{gensol}`) -/

/-- Variation-of-parameters particular solution
`h(x) = (∫₀ˣ χ(s) ds) ψ'(x) - (∫₀ˣ ψ'(s) ds) χ(x)` (`\label{varform}`). -/
noncomputable def varParamsParticular (ψ χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, χ s) * deriv ψ x - (∫ s in (0 : ℝ)..x, deriv ψ s) * χ x

/-- Functional-level definition of `varParamsParticular`. -/
theorem varParamsParticular_def (ψ χ : ℝ → ℝ) :
    varParamsParticular ψ χ = fun x ↦
      (∫ s in (0 : ℝ)..x, χ s) * deriv ψ x - (∫ s in (0 : ℝ)..x, deriv ψ s) * χ x := by rfl

/-- Pointwise evaluation of `varParamsParticular`. -/
@[simp, grind =]
theorem varParamsParticular_apply (ψ χ : ℝ → ℝ) (x : ℝ) :
    varParamsParticular ψ χ x =
      (∫ s in (0 : ℝ)..x, χ s) * deriv ψ x - (∫ s in (0 : ℝ)..x, deriv ψ s) * χ x := by rfl

private lemma hasDerivAt_varParamsParticular {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hχ : ContDiff ℝ 2 χ) (x : ℝ) :
    HasDerivAt (varParamsParticular ψ χ)
      ((∫ s in (0 : ℝ)..x, χ s) * deriv (deriv ψ) x -
        (∫ s in (0 : ℝ)..x, deriv ψ s) * deriv χ x) x := by
  have hdψ_cont : Continuous (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψ.continuous_iteratedDeriv 1 (by norm_num)
  have hdψ_diff : Differentiable ℝ (deriv ψ) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := ψ)).mp hψ
    exact h.2.2.differentiable one_ne_zero
  have hA : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, χ s) (χ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable 0 x)
      (hχ.continuous.stronglyMeasurableAtFilter _ _) hχ.continuous.continuousAt
  have hB : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, deriv ψ s) (deriv ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hdψ_cont.intervalIntegrable 0 x)
      (hdψ_cont.stronglyMeasurableAtFilter _ _) hdψ_cont.continuousAt
  have h1 := hA.mul (hdψ_diff x).hasDerivAt
  have h2 := hB.mul (hχ.differentiable (by decide) x).hasDerivAt
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_deriv_varParamsParticular {k : ℕ} {ψ χ : ℝ → ℝ}
    (hψ : IsPowerWaveSol (k : ℝ) ψ) (hχ : IsHillSol (linearizedPotentialNat k ψ) χ)
    (hW0 : hillWronskian (deriv ψ) χ 0 = 1) (x : ℝ) :
    HasDerivAt (deriv (varParamsParticular ψ χ))
      (linearizedPotentialNat k ψ x * varParamsParticular ψ χ x - 1) x := by
  have hψcd := hψ.contDiff
  have hχcd := (isHillSol_iff _ _ |>.mp hχ).1
  have hp_sol := isHillSol_deriv_of_isPowerWaveSol_nat hψ
  have hp_cd := (isHillSol_iff _ _ |>.mp hp_sol).1
  have hdψ_cont : Continuous (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψcd.continuous_iteratedDeriv 1 (by norm_num)
  have hddψ_diff : Differentiable ℝ (deriv (deriv ψ)) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := deriv ψ)).mp hp_cd
    exact h.2.2.differentiable one_ne_zero
  have hdχ_diff : Differentiable ℝ (deriv χ) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := χ)).mp hχcd
    exact h.2.2.differentiable one_ne_zero
  have hA : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, χ s) (χ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hχcd.continuous.intervalIntegrable 0 x)
      (hχcd.continuous.stronglyMeasurableAtFilter _ _) hχcd.continuous.continuousAt
  have hB : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, deriv ψ s) (deriv ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hdψ_cont.intervalIntegrable 0 x)
      (hdψ_cont.stronglyMeasurableAtFilter _ _) hdψ_cont.continuousAt
  have hderiv_eq : deriv (varParamsParticular ψ χ) = fun t ↦
      (∫ s in (0 : ℝ)..t, χ s) * deriv (deriv ψ) t -
        (∫ s in (0 : ℝ)..t, deriv ψ s) * deriv χ t :=
    funext fun t ↦ (hasDerivAt_varParamsParticular hψcd hχcd t).deriv
  rw [hderiv_eq]
  have h1 := hA.mul (hddψ_diff x).hasDerivAt
  have h2 := hB.mul (hdχ_diff x).hasDerivAt
  have hp2 : deriv (deriv (deriv ψ)) x = linearizedPotentialNat k ψ x * deriv ψ x := by
    have h := (isHillSol_iff _ _ |>.mp hp_sol).2 x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith
  have hχ2 : deriv (deriv χ) x = linearizedPotentialNat k ψ x * χ x := by
    have h := (isHillSol_iff _ _ |>.mp hχ).2 x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith
  have hWx : hillWronskian (deriv ψ) χ x = 1 :=
    (HillOperator.hillWronskian_eq_const hp_sol hχ x 0).trans hW0
  rw [hillWronskian_apply] at hWx
  refine (h1.sub h2).congr_deriv ?_
  rw [hp2, hχ2]
  simp only [varParamsParticular_apply]
  linarith [show χ x * (linearizedPotentialNat k ψ x * deriv ψ x) +
      (∫ s in (0 : ℝ)..x, χ s) * (linearizedPotentialNat k ψ x * deriv ψ x) -
      (deriv ψ x * (linearizedPotentialNat k ψ x * χ x) +
        (∫ s in (0 : ℝ)..x, deriv ψ s) * (linearizedPotentialNat k ψ x * χ x)) =
      linearizedPotentialNat k ψ x *
        ((∫ s in (0 : ℝ)..x, χ s) * deriv ψ x - (∫ s in (0 : ℝ)..x, deriv ψ s) * χ x) by ring,
    show χ x * deriv (deriv ψ) x - deriv ψ x * deriv χ x =
      -(deriv ψ x * deriv χ x - deriv (deriv ψ) x * χ x) by ring]

/-- Classical `C²` regularity of the variation-of-parameters particular solution
`varParamsParticular ψ χ`. -/
theorem contDiff_two_varParamsParticular {k : ℕ} {ψ χ : ℝ → ℝ}
    (hψ : IsPowerWaveSol (k : ℝ) ψ) (hχ : IsHillSol (linearizedPotentialNat k ψ) χ)
    (hW0 : hillWronskian (deriv ψ) χ 0 = 1) :
    ContDiff ℝ 2 (varParamsParticular ψ χ) := by
  have hψcd := hψ.contDiff
  have hχcd := (isHillSol_iff _ _ |>.mp hχ).1
  have hd1 : Differentiable ℝ (varParamsParticular ψ χ) := fun x ↦
    (hasDerivAt_varParamsParticular hψcd hχcd x).differentiableAt
  have hd2 : Differentiable ℝ (deriv (varParamsParticular ψ χ)) := fun x ↦
    (hasDerivAt_deriv_varParamsParticular hψ hχ hW0 x).differentiableAt
  have hQ_cont : Continuous (linearizedPotentialNat k ψ) :=
    continuous_const.sub (continuous_const.mul (hψcd.continuous.pow (k - 1)))
  have hdd_cont : Continuous (deriv (deriv (varParamsParticular ψ χ))) := by
    have heq : deriv (deriv (varParamsParticular ψ χ)) = fun x ↦
        linearizedPotentialNat k ψ x * varParamsParticular ψ χ x - 1 :=
      funext fun x ↦ (hasDerivAt_deriv_varParamsParticular hψ hχ hW0 x).deriv
    rw [heq]
    exact (hQ_cont.mul hd1.continuous).sub continuous_const
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd2, by simp, contDiff_zero.mpr hdd_cont⟩

/-- Inhomogeneous linearized ODE (`\label{gensol}`): `h := varParamsParticular ψ χ` satisfies
`-h'' + (1 - k ψ^{k - 1}) h = 1` on `ℝ`. -/
theorem inhomog_linearized_varParamsParticular {k : ℕ} {ψ χ : ℝ → ℝ}
    (hψ : IsPowerWaveSol (k : ℝ) ψ) (hχ : IsHillSol (linearizedPotentialNat k ψ) χ)
    (hW0 : hillWronskian (deriv ψ) χ 0 = 1) (x : ℝ) :
    -iteratedDeriv 2 (varParamsParticular ψ χ) x +
      (1 - (k : ℝ) * ψ x ^ (k - 1)) * varParamsParticular ψ χ x = 1 := by
  have h2 := (hasDerivAt_deriv_varParamsParticular hψ hχ hW0 x).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h2]
  simp only [linearizedPotentialNat_apply]
  ring

/-- Periodicity criterion for `varParamsParticular ψ χ`: if `ψ` and `χ` are `L`-periodic and
`∫₀ᴸ χ(s) ds = 0`, then `varParamsParticular ψ χ` is `L`-periodic. -/
theorem periodic_varParamsParticular_of_integral_eq_zero {L : ℝ} {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hχ : Continuous χ)
    (hperψ : Function.Periodic ψ L) (hperχ : Function.Periodic χ L)
    (hmean : ∫ s in (0 : ℝ)..L, χ s = 0) :
    Function.Periodic (varParamsParticular ψ χ) L := by
  have hdψ_cont : Continuous (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψ.continuous_iteratedDeriv 1 (by norm_num)
  have hperdψ : Function.Periodic (deriv ψ) L := hperψ.deriv
  have hmean_dψ : ∫ s in (0 : ℝ)..L, deriv ψ s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hψ.differentiable one_ne_zero x).hasDerivAt)
      (hdψ_cont.intervalIntegrable 0 L)]
    have hL0 := hperψ 0
    rw [zero_add] at hL0
    linarith
  intro x
  simp only [varParamsParticular_apply, hperdψ x, hperχ x]
  have hA : ∫ s in (0 : ℝ)..(x + L), χ s = ∫ s in (0 : ℝ)..x, χ s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hχ.intervalIntegrable (μ := volume) 0 L) (hχ.intervalIntegrable (μ := volume) L (x + L))
    have h2 : ∫ s in L..(x + L), χ s = ∫ s in (0 : ℝ)..x, χ s := by
      have hshift := intervalIntegral.integral_comp_add_right χ L (a := 0) (b := x)
      rw [zero_add] at hshift
      rw [← hshift]
      exact intervalIntegral.integral_congr fun s _ ↦ hperχ s
    linarith
  have hB : ∫ s in (0 : ℝ)..(x + L), deriv ψ s = ∫ s in (0 : ℝ)..x, deriv ψ s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hdψ_cont.intervalIntegrable (μ := volume) 0 L)
      (hdψ_cont.intervalIntegrable (μ := volume) L (x + L))
    have h2 : ∫ s in L..(x + L), deriv ψ s = ∫ s in (0 : ℝ)..x, deriv ψ s := by
      have hshift := intervalIntegral.integral_comp_add_right (deriv ψ) L (a := 0) (b := x)
      rw [zero_add] at hshift
      rw [← hshift]
      exact intervalIntegral.integral_congr fun s _ ↦ hperdψ s
    linarith
  rw [hA, hB]

/-! ### 3. Range of the Linearized Operator (`\label{1range}`, `\label{phirange}`) -/

/-- Unconditional membership `φ^k ∈ range(ℒ)` for positive `L`-periodic solutions (`1 < k`,
Lemma `\label{phirange}`). -/
theorem phi_pow_mem_range_linearizedHillOp (L : ℝ) [hL : Fact (0 < L)] {k : ℝ} (hk : 1 < k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) (hper : Function.Periodic φ L)
    (hpos : ∀ x : ℝ, 0 < φ x)
    (hQ : Continuous (linearizedPotential k φ))
    (hperQ : Function.Periodic (linearizedPotential k φ) L) :
    have hpow : Continuous (fun x ↦ φ x ^ k) :=
      hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'
    have hperpow : Function.Periodic (fun x ↦ φ x ^ k) L := fun x ↦ by
      change φ (x + L) ^ k = φ x ^ k; rw [hper x]
    AddCircle.liftRealL2 L hpow hperpow ∈ Set.range (linearizedHillOp L k φ hQ hperQ) := by
  intro hpow hperpow
  let u₂ := AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper
  refine ⟨(1 - k)⁻¹ • u₂, ?_⟩
  rw [map_smul, linearizedHillOp_self_eq L hsol hper hpos hQ hperQ]
  have hsmul : AddCircle.liftRealL2 L
      (continuous_const.mul (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'))
      (fun x ↦ by change (1 - k) * φ (x + L) ^ k = (1 - k) * φ x ^ k; rw [hper x]) =
      (1 - k) • AddCircle.liftRealL2 L hpow hperpow := by
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_liftRealL2 L
        (continuous_const.mul (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'))
        (fun x ↦ by change (1 - k) * φ (x + L) ^ k = (1 - k) * φ x ^ k; rw [hper x]),
      Lp.coeFn_smul (1 - k) (AddCircle.liftRealL2 L hpow hperpow),
      AddCircle.coeFn_liftRealL2 L hpow hperpow] with x hx1 hx2 hx3
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hx1, hx2, Pi.smul_apply, hx3, AddCircle.liftContinuous_coe, smul_eq_mul]
    exact AddCircle.liftContinuous_coe L _ _ y
  rw [hsmul, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- Unconditional membership `φ^k ∈ range(ℒ)` for integer-power `L`-periodic solutions
(`k : ℕ`, `1 < k`, Lemma `\label{phirange}`). -/
theorem phi_pow_mem_range_linearizedHillOp_nat (L : ℝ) [hL : Fact (0 < L)] {k : ℕ} (hk1 : 1 < k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hper : Function.Periodic φ L)
    (hQ : Continuous (linearizedPotential (k : ℝ) φ))
    (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L) :
    have hpow : Continuous (fun x ↦ φ x ^ k) := hsol.contDiff.continuous.pow k
    have hperpow : Function.Periodic (fun x ↦ φ x ^ k) L := fun x ↦ by
      change φ (x + L) ^ k = φ x ^ k; rw [hper x]
    AddCircle.liftRealL2 L hpow hperpow ∈
      Set.range (linearizedHillOp L (k : ℝ) φ hQ hperQ) := by
  intro hpow hperpow
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  let u₂ := AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper
  refine ⟨(1 - (k : ℝ))⁻¹ • u₂, ?_⟩
  rw [map_smul, linearizedHillOp_self_eq_nat L (Nat.one_le_of_lt hk1) hsol hper hQ hperQ]
  have hsmul : AddCircle.liftRealL2 L (continuous_const.mul (hsol.contDiff.continuous.pow k))
      (fun x ↦ by
        change (1 - (k : ℝ)) * φ (x + L) ^ k = (1 - (k : ℝ)) * φ x ^ k; rw [hper x]) =
      (1 - (k : ℝ)) • AddCircle.liftRealL2 L hpow hperpow := by
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_liftRealL2 L
        (continuous_const.mul (hsol.contDiff.continuous.pow k))
        (fun x ↦ by
          change (1 - (k : ℝ)) * φ (x + L) ^ k = (1 - (k : ℝ)) * φ x ^ k; rw [hper x]),
      Lp.coeFn_smul (1 - (k : ℝ)) (AddCircle.liftRealL2 L hpow hperpow),
      AddCircle.coeFn_liftRealL2 L hpow hperpow] with x hx1 hx2 hx3
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hx1, hx2, Pi.smul_apply, hx3, AddCircle.liftContinuous_coe, smul_eq_mul]
    exact AddCircle.liftContinuous_coe L _ _ y
  rw [hsmul, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

private lemma isHillSol_eq_linear_comb {Q p₀ yBar p : ℝ → ℝ} (hQ : Continuous Q)
    (hp₀ : IsHillSol Q p₀) (hyBar : IsHillSol Q yBar) (hp : IsHillSol Q p)
    (hW0 : hillWronskian p₀ yBar 0 = 1) :
    ∃ c₁ c₂ : ℝ, p = fun x ↦ c₁ * p₀ x + c₂ * yBar x := by
  let c₁ : ℝ := p 0 * deriv yBar 0 - yBar 0 * deriv p 0
  let c₂ : ℝ := p₀ 0 * deriv p 0 - deriv p₀ 0 * p 0
  have hcomb_sol : IsHillSol Q (fun x ↦ c₁ * p₀ x + c₂ * yBar x) := by
    have h1 := (hp₀.smul c₁).add (hyBar.smul c₂)
    exact h1
  have hdp₀ : Differentiable ℝ p₀ :=
    (isHillSol_iff _ _ |>.mp hp₀).1.differentiable (by decide)
  have hdyBar : Differentiable ℝ yBar :=
    (isHillSol_iff _ _ |>.mp hyBar).1.differentiable (by decide)
  have hW : p₀ 0 * deriv yBar 0 - deriv p₀ 0 * yBar 0 = 1 := by
    simpa [hillWronskian_apply] using hW0
  have h0 : (fun x ↦ c₁ * p₀ x + c₂ * yBar x) 0 = p 0 := by
    dsimp only [c₁, c₂]
    calc (p 0 * deriv yBar 0 - yBar 0 * deriv p 0) * p₀ 0 +
            (p₀ 0 * deriv p 0 - deriv p₀ 0 * p 0) * yBar 0
        = p 0 * (p₀ 0 * deriv yBar 0 - deriv p₀ 0 * yBar 0) := by ring
      _ = p 0 := by rw [hW, mul_one]
  have hd0 : deriv (fun x ↦ c₁ * p₀ x + c₂ * yBar x) 0 = deriv p 0 := by
    have hder : HasDerivAt (fun x ↦ c₁ * p₀ x + c₂ * yBar x)
        (c₁ * deriv p₀ 0 + c₂ * deriv yBar 0) 0 :=
      ((hdp₀ 0).hasDerivAt.const_mul c₁).add ((hdyBar 0).hasDerivAt.const_mul c₂)
    rw [hder.deriv]
    dsimp only [c₁, c₂]
    calc (p 0 * deriv yBar 0 - yBar 0 * deriv p 0) * deriv p₀ 0 +
            (p₀ 0 * deriv p 0 - deriv p₀ 0 * p 0) * deriv yBar 0
        = deriv p 0 * (p₀ 0 * deriv yBar 0 - deriv p₀ 0 * yBar 0) := by ring
      _ = deriv p 0 := by rw [hW, mul_one]
  exact ⟨c₁, c₂, (hcomb_sol.eq_of_init_eq hQ hp h0 hd0).symm⟩

private lemma isHillSol_comp_sub_const {Q u : ℝ → ℝ} (hu : IsHillSol Q u) (r : ℝ) :
    IsHillSol (fun t ↦ Q (t - r)) (fun t ↦ u (t - r)) := by
  obtain ⟨hcd, heq⟩ := (isHillSol_iff _ _).1 hu
  rw [isHillSol_iff]
  refine ⟨hcd.comp (contDiff_id.sub contDiff_const), fun t ↦ ?_⟩
  have hd1 : deriv (fun s ↦ u (s - r)) = fun s ↦ deriv u (s - r) :=
    funext fun s ↦ deriv_comp_sub_const u r s
  have hd2 : deriv (deriv (fun s ↦ u (s - r))) t = deriv (deriv u) (t - r) := by
    rw [hd1]; exact deriv_comp_sub_const (deriv u) r t
  have h2 := heq (t - r)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2 ⊢
  rw [hd2]; exact h2

private lemma deriv_zero_eq_zero_of_even {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    deriv f 0 = 0 := by
  have heq : (fun x ↦ f (-x)) = f := funext heven
  have hd := congrFun (congrArg deriv heq) 0
  have hdL : deriv (fun x ↦ f (-x)) 0 = -deriv f 0 := by
    change deriv (f ∘ Neg.neg) 0 = -deriv f 0
    simpa using ((hf (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0)).deriv
  rw [hdL] at hd
  linarith

private lemma deriv_even_of_odd {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hodd : ∀ x : ℝ, f (-x) = -f x) (x : ℝ) :
    deriv f (-x) = deriv f x := by
  have heq : (fun t ↦ f (-t)) = fun t ↦ -f t := funext hodd
  have hd := congrFun (congrArg deriv heq) x
  have hdL : deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
    change deriv (f ∘ Neg.neg) x = -deriv f (-x)
    simpa using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv
  have hdR : deriv (fun t ↦ -f t) x = -deriv f x := deriv.neg
  rw [hdL, hdR] at hd
  linarith

private lemma integral_eq_zero_of_periodic_odd {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ s in (0 : ℝ)..L, f s = 0 := by
  have h1 : ∫ s in (0 : ℝ)..L, f s = ∫ s in (-L)..(0 : ℝ), f s := by
    have hsub := intervalIntegral.integral_comp_sub_right f L (a := 0) (b := L)
    simp only [zero_sub, sub_self] at hsub
    have hper' : ∫ s in (0 : ℝ)..L, f (s - L) = ∫ s in (0 : ℝ)..L, f s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hp := hper (s - L)
      rw [sub_add_cancel] at hp
      exact hp.symm
    linarith
  have h2 : ∫ s in (-L)..(0 : ℝ), f s = -∫ s in (0 : ℝ)..L, f s := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := L) f
    rw [neg_zero] at hcomp
    rw [hcomp.symm]
    have hodd' : ∫ s in (0 : ℝ)..L, f (-s) = ∫ s in (0 : ℝ)..L, -f s :=
      intervalIntegral.integral_congr fun s _ ↦ hodd s
    rw [hodd', intervalIntegral.integral_neg]
  linarith

/-- Lemma `\label{1range}` for the sign-changing periodic family (`k : ℕ`, `1 < k`, `Odd k`,
`0 < B`): the constant function `1` lies in `range(ℒ)` unconditionally. -/
theorem one_mem_range_linearizedHillOp_signChanging {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let L := signChangingPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos⟩
    let hQ : Continuous (linearizedPotential (k : ℝ) φ) := by
      rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
      exact continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))
    let hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L := fun x ↦ by
      dsimp only [φ, L]
      simp only [linearizedPotential_apply]
      rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
    AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) ∈
      Set.range (linearizedHillOp L (k : ℝ) φ hQ hperQ) := by
  intro φ L hL hQ hperQ
  have hspec := isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hB
  have hp : IsHillSol (linearizedPotential (k : ℝ) φ) (deriv φ) := by
    rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
    exact hspec.1
  let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
  have hyBar : IsHillSol (linearizedPotential (k : ℝ) φ) yBar :=
    normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1
  have hW0 : hillWronskian (deriv φ) yBar 0 = 1 :=
    hillWronskian_normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1 0
  have hW : hillWronskian (deriv φ) yBar 0 ≠ 0 := by rw [hW0]; exact one_ne_zero
  set θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar hW
  by_cases hθ : θ = 0
  · have hperyBar : Function.Periodic yBar L :=
      (floquetShift_eq_zero_iff_periodic hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar hW).1 hθ
    let ψ : ℝ → ℝ := fun t ↦ φ (t - L / 4)
    let χ₀ : ℝ → ℝ := fun t ↦ yBar (t - L / 4)
    have hψ_sol : IsPowerWaveSol (k : ℝ) ψ :=
      (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).sub_const (L / 4)
    have hψ_per : Function.Periodic ψ L := fun t ↦ by
      simp only [ψ, φ, L]
      convert (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic (t - L / 4) using 2
      ring
    have hψ_odd : ∀ t : ℝ, ψ (-t) = -ψ t := signChangingPeriodicProfile_sub_quarter_odd hk1 hB
    have hQψ_eq : linearizedPotentialNat k ψ =
        fun t ↦ linearizedPotential (k : ℝ) φ (t - L / 4) := by
      funext t
      rw [linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
      rfl
    have heven_k1 : Even (k - 1) := Nat.Odd.sub_odd hkodd odd_one
    have hQψ_even : ∀ t : ℝ, linearizedPotentialNat k ψ (-t) = linearizedPotentialNat k ψ t :=
      fun t ↦ by
        simp only [linearizedPotentialNat_apply, hψ_odd t, heven_k1.neg_pow]
    have hχ₀_sol : IsHillSol (linearizedPotentialNat k ψ) χ₀ := by
      rw [hQψ_eq]; exact isHillSol_comp_sub_const hyBar (L / 4)
    have hχ₀_per : Function.Periodic χ₀ L := fun t ↦ by
      simp only [χ₀]; convert hperyBar (t - L / 4) using 2; ring
    let χ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (χ₀ t - χ₀ (-t))
    have hχ_sol : IsHillSol (linearizedPotentialNat k ψ) χ := by
      have hneg := hχ₀_sol.neg_arg hQψ_even
      have hχ_eq : χ = (1 / 2 : ℝ) • (χ₀ - fun t ↦ χ₀ (-t)) := funext fun t ↦ by
        simp [χ, smul_eq_mul]
      rw [hχ_eq]
      exact (hχ₀_sol.sub hneg).smul (1 / 2 : ℝ)
    have hχ_cd : ContDiff ℝ 2 χ := (isHillSol_iff _ _ |>.mp hχ_sol).1
    have hχ_per : Function.Periodic χ L := fun t ↦ by
      dsimp only [χ]
      have hp1 := hχ₀_per t
      have hp2 := hχ₀_per (-t - L)
      rw [show -t - L + L = -t by ring] at hp2
      rw [hp1, show -(t + L) = -t - L by ring, hp2]
    have hχ_odd : ∀ t : ℝ, χ (-t) = -χ t := fun t ↦ by
      dsimp only [χ]; rw [neg_neg]; ring
    have hχ_mean : ∫ s in (0 : ℝ)..L, χ s = 0 :=
      integral_eq_zero_of_periodic_odd hχ_per hχ_odd
    have hψ_diff : Differentiable ℝ ψ := hψ_sol.contDiff.differentiable (by decide)
    have hdψ_even : ∀ t : ℝ, deriv ψ (-t) = deriv ψ t := deriv_even_of_odd hψ_diff hψ_odd
    have hdψ_diff : Differentiable ℝ (deriv ψ) :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := ψ)).mp hψ_sol.contDiff).2.2.differentiable
        one_ne_zero
    have hddψ_zero : deriv (deriv ψ) 0 = 0 := deriv_zero_eq_zero_of_even hdψ_diff hdψ_even
    have hχ₀_diff : Differentiable ℝ χ₀ :=
      (isHillSol_iff _ _ |>.mp hχ₀_sol).1.differentiable (by decide)
    have hdχ_zero : deriv χ 0 = deriv χ₀ 0 := by
      have h1 : HasDerivAt χ₀ (deriv χ₀ 0) 0 := (hχ₀_diff 0).hasDerivAt
      have h2 : HasDerivAt (fun t ↦ χ₀ (-t)) (-deriv χ₀ 0) 0 := by
        change HasDerivAt (χ₀ ∘ Neg.neg) (-deriv χ₀ 0) 0
        simpa using ((hχ₀_diff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0))
      have h3 : HasDerivAt χ ((1 / 2 : ℝ) * (deriv χ₀ 0 - -deriv χ₀ 0)) 0 :=
        (h1.sub h2).const_mul (1 / 2 : ℝ)
      rw [h3.deriv]; ring
    have hdψ_zero : deriv ψ 0 = deriv φ (-L / 4) := by
      have h1 := deriv_comp_sub_const φ (L / 4) 0
      simpa [ψ, zero_sub, neg_div] using h1
    have hdχ₀_zero : deriv χ₀ 0 = deriv yBar (-L / 4) := by
      have h1 := deriv_comp_sub_const yBar (L / 4) 0
      simpa [χ₀, zero_sub, neg_div] using h1
    have hddφ_quarter : deriv (deriv φ) (-L / 4) = 0 := by
      have hd_fn : deriv ψ = fun t ↦ deriv φ (t - L / 4) :=
        funext fun t ↦ deriv_comp_sub_const φ (L / 4) t
      have h1 := deriv_comp_sub_const (deriv φ) (L / 4) 0
      rw [← hd_fn] at h1
      simpa [zero_sub, neg_div, hddψ_zero] using h1.symm
    have hW_ψχ : hillWronskian (deriv ψ) χ 0 = 1 := by
      rw [hillWronskian_apply, hddψ_zero, zero_mul, sub_zero, hdψ_zero, hdχ_zero, hdχ₀_zero]
      have hW_orig := hillWronskian_normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1 (-L / 4)
      rw [hillWronskian_apply, hddφ_quarter, zero_mul, sub_zero] at hW_orig
      exact hW_orig
    let h := varParamsParticular ψ χ
    have hh_cd : ContDiff ℝ 2 h := contDiff_two_varParamsParticular hψ_sol hχ_sol hW_ψχ
    have hh_ode : ∀ x : ℝ, -iteratedDeriv 2 h x + (1 - (k : ℝ) * ψ x ^ (k - 1)) * h x = 1 :=
      inhomog_linearized_varParamsParticular hψ_sol hχ_sol hW_ψχ
    have hh_per : Function.Periodic h L :=
      periodic_varParamsParticular_of_integral_eq_zero (hψ_sol.contDiff.of_le (by norm_num))
        hχ_cd.continuous hψ_per hχ_per hχ_mean
    let hTilt : ℝ → ℝ := fun t ↦ h (t + L / 4)
    have hhTilt_cd : ContDiff ℝ 2 hTilt := hh_cd.comp (contDiff_id.add contDiff_const)
    have hhTilt_per : Function.Periodic hTilt L := fun t ↦ by
      dsimp only [hTilt]
      convert hh_per (t + L / 4) using 2
      ring
    have hhTilt_ode : ∀ t : ℝ,
        -iteratedDeriv 2 hTilt t + linearizedPotential (k : ℝ) φ t * hTilt t = 1 := fun t ↦ by
      have hd1 : deriv hTilt = fun s ↦ deriv h (s + L / 4) :=
        funext fun s ↦ deriv_comp_add_const h (L / 4) s
      have hd2 : iteratedDeriv 2 hTilt t = iteratedDeriv 2 h (t + L / 4) := by
        have hL2 : iteratedDeriv 2 hTilt t = deriv (deriv hTilt) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hR2 : iteratedDeriv 2 h (t + L / 4) = deriv (deriv h) (t + L / 4) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hL2, hR2, hd1, deriv_comp_add_const (deriv h) (L / 4) t]
      have hQ_shift : linearizedPotential (k : ℝ) φ t = 1 - (k : ℝ) * ψ (t + L / 4) ^ (k - 1) := by
        rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
        simp only [linearizedPotentialNat_apply, ψ, add_sub_cancel_right]
      rw [hd2, hQ_shift]
      exact hh_ode (t + L / 4)
    refine ⟨AddCircle.PeriodicH.ofContDiffTwo L hhTilt_cd hhTilt_per, ?_⟩
    rw [linearizedHillOp_apply]
    exact hillOp_ofContDiffTwo_eq_liftRealL2 L hQ hperQ continuous_const (fun _ ↦ rfl)
      hhTilt_cd hhTilt_per hhTilt_ode
  · have horth : ∀ p : ℝ → ℝ, IsHillSol (linearizedPotential (k : ℝ) φ) p →
        Function.Periodic p L → ∫ x in (0 : ℝ)..L, (1 : ℝ) * p x = 0 := by
      intro p hp_sol hp_per
      obtain ⟨c₁, c₂, rfl⟩ := isHillSol_eq_linear_comb hQ hp hyBar hp_sol hW0
      have hc₂ : c₂ = 0 := by
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hspec.2.2.1
        have hpL : c₁ * deriv φ (x₀ + L) + c₂ * yBar (x₀ + L) =
            c₁ * deriv φ x₀ + c₂ * yBar x₀ := hp_per x₀
        have hdφL : deriv φ (x₀ + L) = deriv φ x₀ := hspec.2.1 x₀
        have hyL : yBar (x₀ + L) = yBar x₀ + θ * deriv φ x₀ :=
          floquetShift_spec hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar hW x₀
        rw [hdφL, hyL] at hpL
        have hprod : (c₂ * θ) * deriv φ x₀ = 0 := by linarith
        exact mul_eq_zero.mp (mul_eq_zero.mp hprod |>.resolve_right hx₀) |>.resolve_right hθ
      simp only [hc₂, zero_mul, add_zero, one_mul]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦
            ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.differentiable
              (by decide) x).hasDerivAt)
          ((isHillSol_iff _ _ |>.mp hp).1.continuous.intervalIntegrable 0 L)]
      have hφL : signChangingPeriodicProfile k B L = signChangingPeriodicProfile k B 0 := by
        simpa [φ, L] using (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic 0
      rw [hφL, sub_self, mul_zero]
    obtain ⟨u, hucd, huper, hueq⟩ :=
      (HillOperator.exists_contDiff_hillOp_eq_of_ortho L hQ hperQ continuous_const
        (fun _ ↦ rfl)).2 horth
    refine ⟨AddCircle.PeriodicH.ofContDiffTwo L hucd huper, ?_⟩
    rw [linearizedHillOp_apply]
    exact hillOp_ofContDiffTwo_eq_liftRealL2 L hQ hperQ continuous_const (fun _ ↦ rfl)
      hucd huper hueq

/-- Lemma `\label{phirange}` (`φ^{k - 1} ∈ range(ℒ)`) for the sign-changing periodic family
(`k : ℕ`, `1 < k`, `Odd k`, `0 < B`). -/
theorem phi_pow_sub_one_mem_range_linearizedHillOp_signChanging {k : ℕ} (hk1 : 1 < k)
    (hkodd : Odd k) {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let L := signChangingPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos⟩
    let hQ : Continuous (linearizedPotential (k : ℝ) φ) := by
      rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
      exact continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))
    let hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L := fun x ↦ by
      dsimp only [φ, L]
      simp only [linearizedPotential_apply]
      rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
    let hpow : Continuous (fun x ↦ φ x ^ (k - 1)) :=
      (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)
    let hperpow : Function.Periodic (fun x ↦ φ x ^ (k - 1)) L := fun x ↦ by
      dsimp only [φ, L]
      rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
    AddCircle.liftRealL2 L hpow hperpow ∈
      Set.range (linearizedHillOp L (k : ℝ) φ hQ hperQ) := by
  intro φ L hL hQ hperQ hpow hperpow
  obtain ⟨u₁, hu₁⟩ := one_mem_range_linearizedHillOp_signChanging hk1 hkodd hB
  let uOne := AddCircle.PeriodicH.ofContDiffTwo L (contDiff_const (c := (1 : ℝ))) (fun _ ↦ rfl)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hk1).ne'
  refine ⟨(k : ℝ)⁻¹ • (u₁ - uOne), ?_⟩
  rw [map_smul, map_sub, hu₁, linearizedHillOp_one_eq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (k : ℝ)⁻¹
      (AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) -
        AddCircle.liftRealL2 L hQ hperQ),
    Lp.coeFn_sub (AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl))
      (AddCircle.liftRealL2 L hQ hperQ),
    AddCircle.coeFn_liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl),
    AddCircle.coeFn_liftRealL2 L hQ hperQ,
    AddCircle.coeFn_liftRealL2 L hpow hperpow] with x hx1 hx2 hx3 hx4 hx5
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hx1, Pi.smul_apply, hx2, Pi.sub_apply, hx3, hx4, hx5]
  simp only [AddCircle.liftContinuous_coe, smul_eq_mul]
  have h1y : (AddCircle.liftContinuous L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl))
      (y : AddCircle L) = 1 :=
    AddCircle.liftContinuous_coe L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) y
  have hQy : linearizedPotential (k : ℝ) φ y = 1 - (k : ℝ) * φ y ^ (k - 1) := by
    rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
      linearizedPotentialNat_apply]
  rw [h1y, hQy]
  field_simp
  ring

/-- Lemma `\label{1range}` for the positive periodic family
(`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`): if `ker(ℒ)` is spanned by `φ'`, then `1 ∈ range(ℒ)`. -/
theorem one_mem_range_linearizedHillOp_pos_of_ker_eq_span {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    let hQ : Continuous (linearizedPotential k φ) := by
      rw [linearizedPotential_def]
      exact continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
          fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))
    let hperQ : Function.Periodic (linearizedPotential k φ) L := fun x ↦ by
      dsimp only [φ, L]
      simp only [linearizedPotential_apply]
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    (∀ p : AddCircle.PeriodicH L 2,
        linearizedHillOp L k φ hQ hperQ p = 0 →
          ∃ c : ℝ, ∀ x : ℝ, p.toContinuousMap L (by decide) x = c * deriv φ x) →
      AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) ∈
        Set.range (linearizedHillOp L k φ hQ hperQ) := by
  intro φ L hL hQ hperQ hker
  have hp_sol := isHillSol_deriv_of_isPowerWaveSol_of_pos
    (isPowerWaveSol_posPeriodicProfile hk hB) (posPeriodicProfile_pos hk hB)
  have hperp : Function.Periodic (deriv φ) L :=
    (isLeastPosPeriod_posPeriodicProfile hk hB).periodic.deriv
  rw [linearizedHillOp_def, HillOperator.mem_range_hillOp_iff]
  intro p hp_ker
  obtain ⟨c, hc⟩ := hker p hp_ker
  have hp_eq : p.val = c • AddCircle.liftRealL2 L (isHillSol_iff _ _ |>.mp hp_sol).1.continuous
      hperp := by
    rw [← AddCircle.PeriodicH.liftRealL2_toContinuousMap L (by decide) p]
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_liftRealL2 L
        ((p.toContinuousMap L (by decide)).continuous.comp (AddCircle.continuous_mk' L))
        (AddCircle.PeriodicH.periodic_toContinuousMap_coe L p (by decide)),
      Lp.coeFn_smul c (AddCircle.liftRealL2 L (isHillSol_iff _ _ |>.mp hp_sol).1.continuous hperp),
      AddCircle.coeFn_liftRealL2 L (isHillSol_iff _ _ |>.mp hp_sol).1.continuous hperp]
      with x hx1 hx2 hx3
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hx1, hx2, Pi.smul_apply, hx3, AddCircle.liftContinuous_coe, smul_eq_mul]
    have hpy : (AddCircle.liftContinuous L
        ((p.toContinuousMap L (by decide)).continuous.comp (AddCircle.continuous_mk' L))
        (AddCircle.PeriodicH.periodic_toContinuousMap_coe L p (by decide)))
        (y : AddCircle L) = p.toContinuousMap L (by decide) (y : AddCircle L) :=
      AddCircle.liftContinuous_coe L _ _ y
    rw [hpy]
    exact hc y
  rw [hp_eq, inner_smul_right,
    AddCircle.inner_liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl)
      (isHillSol_iff _ _ |>.mp hp_sol).1.continuous hperp]
  simp only [one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.differentiable
      (by decide) x).hasDerivAt)
    ((isHillSol_iff _ _ |>.mp hp_sol).1.continuous.intervalIntegrable 0 L)]
  have hφL : posPeriodicProfile k B L = posPeriodicProfile k B 0 := by
    simpa [φ, L] using (isLeastPosPeriod_posPeriodicProfile hk hB).periodic 0
  rw [hφL, sub_self, mul_zero]

/-- Lemma `\label{phirange}` (`φ^{k - 1} ∈ range(ℒ)`) for the positive periodic family
(`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`) when `ker(ℒ)` is spanned by `φ'`. -/
theorem phi_pow_sub_one_mem_range_linearizedHillOp_pos_of_ker_eq_span {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    let hQ : Continuous (linearizedPotential k φ) := by
      rw [linearizedPotential_def]
      exact continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
          fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))
    let hperQ : Function.Periodic (linearizedPotential k φ) L := fun x ↦ by
      dsimp only [φ, L]
      simp only [linearizedPotential_apply]
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    let hpow : Continuous (fun x ↦ φ x ^ (k - 1)) :=
      (isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
        fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'
    let hperpow : Function.Periodic (fun x ↦ φ x ^ (k - 1)) L := fun x ↦ by
      dsimp only [φ, L]
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    (∀ p : AddCircle.PeriodicH L 2,
        linearizedHillOp L k φ hQ hperQ p = 0 →
          ∃ c : ℝ, ∀ x : ℝ, p.toContinuousMap L (by decide) x = c * deriv φ x) →
      AddCircle.liftRealL2 L hpow hperpow ∈
        Set.range (linearizedHillOp L k φ hQ hperQ) := by
  intro φ L hL hQ hperQ hpow hperpow hker
  obtain ⟨u₁, hu₁⟩ := one_mem_range_linearizedHillOp_pos_of_ker_eq_span hk hB hker
  let uOne := AddCircle.PeriodicH.ofContDiffTwo L (contDiff_const (c := (1 : ℝ))) (fun _ ↦ rfl)
  have hk_ne : k ≠ 0 := (zero_lt_one.trans hk).ne'
  refine ⟨k⁻¹ • (u₁ - uOne), ?_⟩
  rw [map_smul, map_sub, hu₁, linearizedHillOp_one_eq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul k⁻¹
      (AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) -
        AddCircle.liftRealL2 L hQ hperQ),
    Lp.coeFn_sub (AddCircle.liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl))
      (AddCircle.liftRealL2 L hQ hperQ),
    AddCircle.coeFn_liftRealL2 L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl),
    AddCircle.coeFn_liftRealL2 L hQ hperQ,
    AddCircle.coeFn_liftRealL2 L hpow hperpow] with x hx1 hx2 hx3 hx4 hx5
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hx1, Pi.smul_apply, hx2, Pi.sub_apply, hx3, hx4, hx5]
  simp only [AddCircle.liftContinuous_coe, smul_eq_mul, linearizedPotential_apply]
  have h1y : (AddCircle.liftContinuous L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl))
      (y : AddCircle L) = 1 :=
    AddCircle.liftContinuous_coe L (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) y
  rw [h1y]
  field_simp
  ring

/-- Sign-comparison integral (`\label{positivityh}`–`\label{orthogonalityL1}`): for the positive
periodic wave `φ = posPeriodicProfile k B` (which attains its minimum at `0` and strictly
increases on `[0, L / 2]`), if `yBar` is continuous and even with symmetric sign change at
`±x₀` (`0 < x₀ < L / 2`), positive on `(-x₀, x₀)` and negative on
`[-L / 2, -x₀) ∪ (x₀, L / 2)`, then
`∫_{-L/2}^{L/2} φ(x)^{k - 1} (φ(x) - φ(x₀)) yBar(x) dx < 0`. -/
theorem integral_pos_wave_sub_mul_even_ker_neg {k B x₀ : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) {yBar : ℝ → ℝ}
    (hy_cont : Continuous yBar)
    (hy_even : ∀ x : ℝ, yBar (-x) = yBar x)
    (hx₀ : x₀ ∈ Set.Ioo 0 (posPeriodMap k B / 2))
    (hy_in : ∀ x ∈ Set.Ioo (-x₀) x₀, 0 < yBar x)
    (hy_out : ∀ x ∈ Set.Ico (-posPeriodMap k B / 2) (-x₀) ∪ Set.Ioo x₀ (posPeriodMap k B / 2),
      yBar x < 0) :
    ∫ x in (-posPeriodMap k B / 2)..(posPeriodMap k B / 2),
      posPeriodicProfile k B x ^ (k - 1) *
        (posPeriodicProfile k B x - posPeriodicProfile k B x₀) * yBar x < 0 := by
  set φ := posPeriodicProfile k B
  set L := posPeriodMap k B
  have hLpos : 0 < L := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
  have hφ_cd := (isPowerWaveSol_posPeriodicProfile hk hB).contDiff
  have hφ_pos := posPeriodicProfile_pos hk hB
  have hφ_even := posPeriodicProfile_even hk hB
  have hderiv_pos : ∀ x ∈ Set.Ioo 0 (L / 2), 0 < deriv φ x := by
    intro x hx
    have hdd := isHillSol_deriv_posPeriodicProfile hk hB
    have hzeros := (deriv_posPeriodicProfile_eq_zero_iff hk hB).1
    have hne : deriv φ x ≠ 0 := by
      intro hz
      have hmem : x ∈ {t ∈ Set.Ico 0 L | deriv φ t = 0} :=
        ⟨⟨hx.1.le, by linarith [hx.2]⟩, hz⟩
      rw [hzeros] at hmem
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2]
    have hdφ_cont : Continuous (deriv φ) := by
      simpa [iteratedDeriv_one] using hφ_cd.continuous_iteratedDeriv 1 (by norm_num)
    have hcont_d : ContinuousOn (deriv φ) (Set.Ioo 0 (L / 2)) := hdφ_cont.continuousOn
    have hpos_near : ∃ c ∈ Set.Ioo 0 (L / 2), 0 < deriv φ c := by
      have hdd0 : 0 < deriv (deriv φ) 0 := hdd.2.2.2.2
      have hlim := ((isHillSol_iff _ _ |>.mp hdd.1).1.differentiable (by decide) 0).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hlim
      have hev := hlim.eventually (Ioi_mem_nhds hdd0)
      have hnhds : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Set.Ioo (-L / 2) (L / 2) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      obtain ⟨t, ht_slope, ht_lower, ht_upper⟩ := (hev.and hnhds).exists
      simp only [zero_add, hdd.2.2.2.1, sub_zero, smul_eq_mul] at ht_slope
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · refine ⟨-t, ⟨neg_pos.mpr ht_neg, by linarith⟩, ?_⟩
        have hd_odd : deriv φ (-t) = -deriv φ t := by
          have heq : (fun s ↦ φ (-s)) = φ := funext hφ_even
          have hd := congrFun (congrArg deriv heq) t
          have hdL : deriv (fun s ↦ φ (-s)) t = -deriv φ (-t) := by
            change deriv (φ ∘ Neg.neg) t = -deriv φ (-t)
            simpa using ((hφ_cd.differentiable (by decide) (-t)).hasDerivAt.comp t
              (hasDerivAt_neg t)).deriv
          rw [hdL] at hd; linarith
        have hdt_neg : deriv φ t < 0 := by
          by_contra hge
          have : t⁻¹ * deriv φ t ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) (not_lt.mp hge)
          linarith
        linarith
      · have : (0 : ℝ)⁻¹ * deriv φ 0 = 0 := by simp
        linarith
      · refine ⟨t, ⟨ht_pos, ht_upper⟩, ?_⟩
        have htinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
        exact (mul_pos_iff_of_pos_left htinv).mp ht_slope
    obtain ⟨c, hc, hfc⟩ := hpos_near
    by_contra hle
    have hfx : deriv φ x < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
    have hconn : IsConnected (Set.Icc (min c x) (max c x)) := isConnected_Icc min_le_max
    have hsub : Set.Icc (min c x) (max c x) ⊆ Set.Ioo 0 (L / 2) :=
      Set.Icc_subset_Ioo (lt_min hc.1 hx.1) (max_lt hc.2 hx.2)
    have h0_mem : (0 : ℝ) ∈ (deriv φ) '' Set.Icc (min c x) (max c x) := by
      refine hconn.image _ (hcont_d.mono hsub) |>.Icc_subset
        ⟨x, ⟨min_le_right c x, le_max_right c x⟩, rfl⟩
        ⟨c, ⟨min_le_left c x, le_max_left c x⟩, rfl⟩
        ⟨hfx.le, hfc.le⟩
    obtain ⟨z, hz_mem, hdz⟩ := h0_mem
    have hz_ioo := hsub hz_mem
    have hmem : z ∈ {t ∈ Set.Ico 0 L | deriv φ t = 0} :=
      ⟨⟨hz_ioo.1.le, by linarith [hz_ioo.2]⟩, hdz⟩
    rw [hzeros] at hmem
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl <;> linarith [hz_ioo.1, hz_ioo.2]
  have hmono : StrictMonoOn φ (Set.Icc 0 (L / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (L / 2)) hφ_cd.continuous.continuousOn
      (by simpa [interior_Icc] using hderiv_pos)
  let g : ℝ → ℝ := fun x ↦ φ x ^ (k - 1) * (φ x - φ x₀) * yBar x
  have hg_cont : Continuous g :=
    ((hφ_cd.continuous.rpow_const fun x ↦ Or.inl (hφ_pos x).ne').mul
      (hφ_cd.continuous.sub continuous_const)).mul hy_cont
  have hg_nonpos : ∀ x ∈ Set.Icc (-L / 2) (L / 2), g x ≤ 0 := by
    intro x hx
    have hφ_abs : φ |x| = φ x := by
      rcases le_total 0 x with h0x | hx0'
      · rw [abs_of_nonneg h0x]
      · rw [abs_of_nonpos hx0']; exact hφ_even x
    have habs_mem : |x| ∈ Set.Icc 0 (L / 2) :=
      ⟨abs_nonneg x, abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
    have hx₀_mem : x₀ ∈ Set.Icc 0 (L / 2) := ⟨hx₀.1.le, hx₀.2.le⟩
    have hpow_pos : 0 < φ x ^ (k - 1) := Real.rpow_pos_of_pos (hφ_pos x) _
    rcases lt_trichotomy |x| x₀ with hlt | heq | hgt
    · have hφ_lt : φ x < φ x₀ := by
        rw [← hφ_abs]; exact hmono habs_mem hx₀_mem hlt
      have hx_in : x ∈ Set.Ioo (-x₀) x₀ := abs_lt.mp hlt
      have hy_pos : 0 < yBar x := hy_in x hx_in
      have hprod : φ x ^ (k - 1) * (φ x - φ x₀) * yBar x < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpow_pos (sub_neg.mpr hφ_lt)) hy_pos
      exact hprod.le
    · have hφ_eq : φ x = φ x₀ := by rw [← hφ_abs, heq]
      simp [g, hφ_eq]
    · have hφ_gt : φ x₀ < φ x := by
        rw [← hφ_abs]; exact hmono hx₀_mem habs_mem hgt
      have hy_neg : yBar x < 0 := by
        rcases le_total 0 x with h0x | hx0'
        · rw [abs_of_nonneg h0x] at hgt
          rcases lt_or_eq_of_le hx.2 with hx_lt | hx_eq
          · exact hy_out x (Or.inr ⟨hgt, hx_lt⟩)
          · have hev := hy_even (L / 2)
            rw [← neg_div] at hev
            rw [hx_eq, ← hev]
            exact hy_out (-L / 2) (Or.inl ⟨le_rfl, by linarith [hx₀.1]⟩)
        · rw [abs_of_nonpos hx0'] at hgt
          exact hy_out x (Or.inl ⟨hx.1, by linarith⟩)
      have hprod : φ x ^ (k - 1) * (φ x - φ x₀) * yBar x < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hpow_pos (sub_pos.mpr hφ_gt)) hy_neg
      exact hprod.le
  have hg0_neg : g 0 < 0 := by
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-x₀) x₀ := ⟨by linarith [hx₀.1], hx₀.1⟩
    have hφ_lt : φ 0 < φ x₀ := hmono ⟨le_rfl, by linarith⟩ ⟨hx₀.1.le, hx₀.2.le⟩ hx₀.1
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (hφ_pos 0) _) (sub_neg.mpr hφ_lt))
      (hy_in 0 h0_in)
  have hneg_pos : 0 < ∫ x in (-L / 2)..(L / 2), -g x :=
    intervalIntegral.integral_pos (by linarith) hg_cont.neg.continuousOn
      (fun x hx ↦ neg_nonneg.mpr (hg_nonpos x (Ioc_subset_Icc_self hx)))
      ⟨0, ⟨by linarith, by linarith⟩, neg_pos.mpr hg0_neg⟩
  rw [intervalIntegral.integral_neg] at hneg_pos
  linarith

/-- Nonvanishing corollary of `integral_pos_wave_sub_mul_even_ker_neg`
(`\label{orthogonalityL1}`). -/
theorem integral_pos_wave_sub_mul_even_ker_ne_zero {k B x₀ : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) {yBar : ℝ → ℝ}
    (hy_cont : Continuous yBar)
    (hy_even : ∀ x : ℝ, yBar (-x) = yBar x)
    (hx₀ : x₀ ∈ Set.Ioo 0 (posPeriodMap k B / 2))
    (hy_in : ∀ x ∈ Set.Ioo (-x₀) x₀, 0 < yBar x)
    (hy_out : ∀ x ∈ Set.Ico (-posPeriodMap k B / 2) (-x₀) ∪ Set.Ioo x₀ (posPeriodMap k B / 2),
      yBar x < 0) :
    ∫ x in (-posPeriodMap k B / 2)..(posPeriodMap k B / 2),
      posPeriodicProfile k B x ^ (k - 1) *
        (posPeriodicProfile k B x - posPeriodicProfile k B x₀) * yBar x ≠ 0 :=
  (integral_pos_wave_sub_mul_even_ker_neg hk hB hy_cont hy_even hx₀ hy_in hy_out).ne

/-! ### 4. Erratum 2 Counterexample (`minEnergyValue L k = 1 / 2` Claim at Line 464) -/

/-- Erratum 2 counterexample to the line-464 claim `\nu = 1 / 2` in Lemma `\label{lemamin}`:
for `L = 1 / 4` and `k = 3`, evaluating `energyFunctionalD (1 / 4)` and
`powerConstraintInt (1 / 4) 3` on the constant function `c = (1 / 4) ^ (-(1 / 4))` gives
`minEnergyValue (1 / 4) 3 ≤ 1 / 4`. -/
theorem erratum2_minEnergyValue_quarter_three_le_quarter :
    have : Fact ((0 : ℝ) < 1 / 4) := ⟨by norm_num⟩
    minEnergyValue (1 / 4) 3 ≤ 1 / 4 := by
  intro _
  let c : ℝ := (1 / 4 : ℝ) ^ (-(1 / 4 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  let u : PeriodicH (1 / 4 : ℝ) 1 :=
    c • PeriodicH.toLower (1 / 4 : ℝ) (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ))) (fun _ ↦ rfl))
  have hu_cmap : ∀ x : ℝ, u.toContinuousMap (1 / 4 : ℝ) le_rfl (x : AddCircle (1 / 4 : ℝ)) = c := by
    intro x
    dsimp only [u]
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, PeriodicH.toContinuousMap_toLower]
    have h1x : ((PeriodicH.toContinuousMap (1 / 4 : ℝ) (by decide : 1 ≤ 2))
        (PeriodicH.ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ))) (fun _ ↦ rfl)))
        (x : AddCircle (1 / 4 : ℝ)) = 1 :=
      PeriodicH.toContinuousMap_ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ)))
        (fun _ ↦ rfl) x
    rw [h1x, mul_one]
  have hpow4 : c ^ (4 : ℝ) = 4 := by
    dsimp only [c]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hcon : powerConstraintInt (1 / 4 : ℝ) 3 u = 1 := by
    rw [powerConstraintInt_eq_intervalIntegral]
    have hfn : (fun x : ℝ ↦
        |u.toContinuousMap (1 / 4 : ℝ) le_rfl (x : AddCircle (1 / 4 : ℝ))| ^ ((3 : ℝ) + 1)) =
        fun _ : ℝ ↦ (4 : ℝ) := by
      funext x
      rw [hu_cmap x, abs_of_pos hc_pos, show (3 : ℝ) + 1 = 4 by norm_num, hpow4]
    rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hcsq : c ^ 2 = 2 := by
    have hc4_nat : (c ^ 2) ^ 2 = 2 ^ 2 := by
      have h4 : c ^ (4 : ℕ) = 4 := by
        simpa [Real.rpow_natCast] using hpow4
      rw [← pow_mul, show 2 * 2 = 4 by norm_num]
      norm_num [h4]
    have hdiff : (c ^ 2 - 2) * (c ^ 2 + 2) = 0 := by
      calc (c ^ 2 - 2) * (c ^ 2 + 2) = (c ^ 2) ^ 2 - 2 ^ 2 := by ring
        _ = 0 := by rw [hc4_nat, sub_self]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith [sq_nonneg c]
  have henergy : energyFunctionalD (1 / 4 : ℝ) u = 1 / 4 := by
    dsimp only [u]
    rw [energyFunctionalD_smul, energyFunctionalD_eq_integral_of_lifts (1 / 4 : ℝ) _
      (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl)
      (continuous_const (y := (0 : ℝ))) (fun _ ↦ rfl)
      (by
        rw [PeriodicH.val_toLower]
        exact PeriodicH.val_ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ)))
          (fun _ ↦ rfl))
      (by
        have hd1 : (PeriodicH.toLower (1 / 4 : ℝ) (by decide : 1 ≤ 2)
            (PeriodicH.ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ)))
              (fun _ ↦ rfl))).deriv 1 =
            (PeriodicH.ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ)))
              (fun _ ↦ rfl)).deriv 1 := by
          apply realL2ToCircleSobolev0_injective (1 / 4 : ℝ); ext n
          rw [PeriodicH.deriv_of_le le_rfl, PeriodicH.deriv_of_le (by decide : 1 ≤ 2),
            coeff_realL2ToCircleSobolev0_periodicIterDeriv,
            coeff_realL2ToCircleSobolev0_periodicIterDeriv, PeriodicH.val_toLower]
        rw [hd1]
        refine (PeriodicH.deriv_one_ofContDiffTwo (1 / 4 : ℝ) (contDiff_const (c := (1 : ℝ)))
          (fun _ ↦ rfl)).trans ?_
        congr 1; ext x; simp)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hcsq]
    norm_num
  exact (minEnergyValue_le (1 / 4 : ℝ) hcon).trans henergy.le

/-- Erratum 2 corollary: `minEnergyValue (1 / 4) 3 ≠ 1 / 2`. -/
theorem erratum2_minEnergyValue_quarter_three_ne_half :
    have : Fact ((0 : ℝ) < 1 / 4) := ⟨by norm_num⟩
    minEnergyValue (1 / 4) 3 ≠ 1 / 2 := by
  intro _
  have hle := erratum2_minEnergyValue_quarter_three_le_quarter
  linarith

end Papers.arxiv_2212_07561
