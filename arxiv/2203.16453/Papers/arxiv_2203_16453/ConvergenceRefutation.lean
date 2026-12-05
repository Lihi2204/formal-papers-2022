module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Nasresfahani, M. R. Eslahchi,
   "Numerical convergence and stability analysis for a nonlinear mathematical model of prostate
   cancer", arXiv:2203.16453, https://arxiv.org/abs/2203.16453. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2203_16453.DiscreteScheme
public import Papers.arxiv_2203_16453.DiscreteTrajectory
public import Papers.arxiv_2203_16453.Model
public import Papers.arxiv_2203_16453.SpectralBasis
public import Papers.arxiv_2203_16453.TimeDiscretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Convergence, Stability, and Sobolev Inverse Claims

Formalizes under standard Lean axioms:
1. Persistence of the `O(h)` global radius error for any `IsDiscreteTumorSequence` agreeing at
   `pAp 1 = 1` (`not_convergenceTheorem`), refuting Theorem 3.1.
2. Refutation of Theorem 4.1 (`not_stabilityTheorem`) via `ε₁ = ε₂ = 0`,
   and refutation of the unweighted inverse inequality (Eq. (35)) on
   `neumannPolySubspace` (`not_generalSobolev`).
3. Standing-hypothesis joint non-vacuity (`standingHypotheses_nonvacuous`) and boundary checks
   for Numerical Examples 1 and 2 (`example1_bc_check`, `example2_bc_check`).

## Main declarations

* `not_convergenceTheorem`, `not_stabilityTheorem`, `not_generalSobolev`
* `standingHypotheses_nonvacuous`, `example1_bc_check`, `example2_bc_check`

## Source correspondence

* `elsarticle-template.tex:387-400` (Theorem 3.1, `arXiv:2203.16453`):
  refutation of the claimed $O(h^2 + K(N)^{1/2})$ convergence bound.
* `elsarticle-template.tex:426-429` (Eq. (35)): refutation of the constant
  $L^\infty \le M_5 L^2$ Sobolev bound on `neumannPolySubspace`.
* `elsarticle-template.tex:453-462` (Theorem 4.1): refutation of the
  claimed $O(h^2 + \varepsilon^* + K(N)^{1/2})$ stability bound.
* `elsarticle-template.tex:490-508, 626-629` (Examples 1 and 2): Neumann and velocity boundary
  condition checks.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology

namespace Papers.arxiv_2203_16453

/-! ### Stability of arbitrary step-1 perturbations and refutations of Theorems 1 & 2 -/

section ConvergenceAndStabilityRefutation

private lemma exp_one_third_lt : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
  have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hle
  have h3 : (3 / 2 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (not_lt.mp hle) 3
  linarith

private lemma discrete_perturb_propagation {M N : ℕ} (hM : 4 ≤ M)
    {pPoly : ℕ → ℝ[X]} {pAp : ℕ → ℝ → ℝ} {v1Ap RAp : ℕ → ℝ}
    (hseq : IsDiscreteTumorSequence (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
      (1 / 10) 1 1 1 M N (fun _ ↦ 1) pPoly pAp v1Ap RAp)
    (hp1 : pAp 1 = fun _ ↦ 1)
    (hδ1 : |RAp 1 - exactR (timeStep 1 M)| ≤ 1 / 12) :
    ∀ k ≤ M, pAp k = (fun _ ↦ 1) ∧
      |RAp k - exactDiscreteR M k| ≤ 3 * |RAp 1 - exactR (timeStep 1 M)| ∧
      (1 ≤ k →
        pAp (k - 1) = (fun _ ↦ 1) ∧
        |RAp (k - 1) - exactDiscreteR M (k - 1)| ≤ 3 * |RAp 1 - exactR (timeStep 1 M)| ∧
        |(RAp k - exactDiscreteR M k) - (1 / 3) * (RAp (k - 1) - exactDiscreteR M (k - 1))| ≤
          (1 + timeStep 1 M / 3) ^ (k - 1) * |RAp 1 - exactR (timeStep 1 M)| ∧
        |RAp k - exactDiscreteR M k| ≤
          (3 / 2) * (1 + timeStep 1 M / 3) ^ (k - 1) * |RAp 1 - exactR (timeStep 1 M)|) := by
  rw [isDiscreteTumorSequence_def] at hseq
  rcases hseq with ⟨_, _, hR0, hp0, hv1_eq, hstep⟩
  have hMpos : (0 : ℝ) < M := by positivity
  have hhpos : 0 < timeStep 1 M := by rw [timeStep_apply]; positivity
  have hhstar_pos : 0 < halfModifiedStep (timeStep 1 M) := by
    rw [halfModifiedStep_apply]; positivity
  have hexp_bound : ∀ j ≤ M, (1 + timeStep 1 M / 3) ^ j ≤ 3 / 2 := by
    intro j hj
    have h1 : 1 + timeStep 1 M / 3 ≤ Real.exp (timeStep 1 M / 3) :=
      (add_comm (timeStep 1 M / 3) 1) ▸ Real.add_one_le_exp (timeStep 1 M / 3)
    have hpow : (1 + timeStep 1 M / 3) ^ j ≤ (Real.exp (timeStep 1 M / 3)) ^ j :=
      pow_le_pow_left₀ (by positivity) h1 j
    have hexp_j : (Real.exp (timeStep 1 M / 3)) ^ j =
        Real.exp ((j : ℝ) * (timeStep 1 M / 3)) := by
      rw [← Real.exp_nat_mul]
    have hj_le : (j : ℝ) * (timeStep 1 M / 3) ≤ 1 / 3 := by
      rw [timeStep_apply]
      have hjR : (j : ℝ) ≤ M := by exact_mod_cast hj
      calc (j : ℝ) * (1 / M / 3) ≤ (M : ℝ) * (1 / M / 3) := by gcongr
        _ = 1 / 3 := by field_simp [hMpos.ne']
    exact hpow.trans ((hexp_j ▸ Real.exp_le_exp.mpr hj_le).trans exp_one_third_lt.le)
  have hexact_bounds := (exactDiscreteR_bounds (by omega : 2 ≤ M)).2
  intro k hkM
  induction k with
  | zero =>
    refine ⟨hp0, ?_, fun h ↦ by omega⟩
    rw [hR0, exactDiscreteR_zero, sub_self, abs_zero]
    positivity
  | succ m ih =>
    obtain ⟨hm_p, hm_bd, hm_rest⟩ := ih (by omega)
    rcases eq_or_ne m 0 with rfl | hm0
    · refine ⟨hp1, ?_, fun _ ↦ ?_⟩
      · rw [exactDiscreteR_one]
        linarith [abs_nonneg (RAp 1 - exactR (timeStep 1 M))]
      · refine ⟨hp0, ?_, ?_, ?_⟩
        · rw [hR0, exactDiscreteR_zero, sub_self, abs_zero]
          positivity
        · have hδ0 : RAp 0 - exactDiscreteR M 0 = 0 := by
            rw [hR0, exactDiscreteR_zero, sub_self]
          rw [Nat.zero_add, Nat.sub_self, pow_zero, one_mul, hδ0, mul_zero, sub_zero,
            exactDiscreteR_one]
        · rw [Nat.zero_add, exactDiscreteR_one, Nat.sub_self, pow_zero, mul_one]
          linarith [abs_nonneg (RAp 1 - exactR (timeStep 1 M))]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨hm_prev_p, hm_prev_bd, hm_Δ, hm_δ⟩ := hm_rest hm1
      obtain ⟨hp_next_eq, hR_next_eq, hP_step⟩ := hstep m hm1 (by omega : m < M)
      have hv1_m : v1Ap m = RAp m * exactGamma (meshPoint 1 M m) := by
        rw [hv1_eq m (by omega), hm_p, discreteV1_const_one]
      have hv1_prev : v1Ap (m - 1) = RAp (m - 1) * exactGamma (meshPoint 1 M (m - 1)) := by
        rw [hv1_eq (m - 1) (by omega), hm_prev_p, discreteV1_const_one]
      have hdisc_next : exactDiscreteR M (m + 1) =
          rStepUpdate (halfModifiedStep (timeStep 1 M))
            (exactDiscreteR M (m - 1)) (exactDiscreteR M m)
            (exactDiscreteR M m * exactGamma (meshPoint 1 M m)) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [hm']
        simp [exactDiscreteR_succ_succ]
      have hΔ_next_eq :
          (RAp (m + 1) - exactDiscreteR M (m + 1)) -
            (1 / 3) * (RAp m - exactDiscreteR M m) =
          ((RAp m - exactDiscreteR M m) -
            (1 / 3) * (RAp (m - 1) - exactDiscreteR M (m - 1))) +
          halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) *
            (RAp m - exactDiscreteR M m) := by
        rw [hR_next_eq, hdisc_next, rStepUpdate_apply, rStepUpdate_apply, hv1_m]
        ring
      have hg_m := exactGamma_bounds (meshPoint 1 M m) (meshPoint_unit_mem_Icc (by omega))
      have hg_m_nn : 0 ≤ exactGamma (meshPoint 1 M m) := by linarith [hg_m.1]
      have hg_m_le : exactGamma (meshPoint 1 M m) ≤ 1 / 3 := hg_m.2
      have hΔ_next_bd :
          |(RAp (m + 1) - exactDiscreteR M (m + 1)) -
            (1 / 3) * (RAp m - exactDiscreteR M m)| ≤
          (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by
        rw [hΔ_next_eq]
        have hterm2 :
            |halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) *
              (RAp m - exactDiscreteR M m)| ≤
            (timeStep 1 M / 3) * (1 + timeStep 1 M / 3) ^ (m - 1) *
              |RAp 1 - exactR (timeStep 1 M)| := by
          rw [abs_mul, abs_mul, abs_of_pos hhstar_pos, abs_of_nonneg hg_m_nn]
          have hcoeff : halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) ≤
              2 * timeStep 1 M / 9 := by
            rw [halfModifiedStep_apply]; nlinarith [hg_m_le]
          calc halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) *
                |RAp m - exactDiscreteR M m|
              ≤ (2 * timeStep 1 M / 9) *
                  ((3 / 2) * (1 + timeStep 1 M / 3) ^ (m - 1) *
                    |RAp 1 - exactR (timeStep 1 M)|) :=
                mul_le_mul hcoeff hm_δ (abs_nonneg _) (by positivity)
            _ = (timeStep 1 M / 3) * (1 + timeStep 1 M / 3) ^ (m - 1) *
                  |RAp 1 - exactR (timeStep 1 M)| := by ring
        have htri := (abs_add_le
          ((RAp m - exactDiscreteR M m) - (1 / 3) * (RAp (m - 1) - exactDiscreteR M (m - 1)))
          (halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) *
            (RAp m - exactDiscreteR M m))).trans (add_le_add hm_Δ hterm2)
        have hpow_eq : (1 + timeStep 1 M / 3) ^ m =
            (1 + timeStep 1 M / 3) * (1 + timeStep 1 M / 3) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        have hrhs : (1 + timeStep 1 M / 3) ^ (m - 1) * |RAp 1 - exactR (timeStep 1 M)| +
            (timeStep 1 M / 3) * (1 + timeStep 1 M / 3) ^ (m - 1) *
              |RAp 1 - exactR (timeStep 1 M)| =
            (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by
          rw [hpow_eq]; ring
        exact htri.trans_eq hrhs
      have hδ_next_eq : RAp (m + 1) - exactDiscreteR M (m + 1) =
          (1 / 3) * (RAp m - exactDiscreteR M m) +
            ((RAp (m + 1) - exactDiscreteR M (m + 1)) -
              (1 / 3) * (RAp m - exactDiscreteR M m)) := by ring
      have hpow_mono : (1 + timeStep 1 M / 3) ^ (m - 1) ≤ (1 + timeStep 1 M / 3) ^ m :=
        pow_le_pow_right₀ (by linarith [hhpos]) (by omega)
      have hδ_next_bd :
          |RAp (m + 1) - exactDiscreteR M (m + 1)| ≤
          (3 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by
        have hterm1 : |(1 / 3) * (RAp m - exactDiscreteR M m)| ≤
            (1 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
          calc (1 / 3 : ℝ) * |RAp m - exactDiscreteR M m|
              ≤ (1 / 3 : ℝ) * ((3 / 2) * (1 + timeStep 1 M / 3) ^ (m - 1) *
                  |RAp 1 - exactR (timeStep 1 M)|) :=
                mul_le_mul_of_nonneg_left hm_δ (by norm_num)
            _ ≤ (1 / 3 : ℝ) * ((3 / 2) * (1 + timeStep 1 M / 3) ^ m *
                  |RAp 1 - exactR (timeStep 1 M)|) := by gcongr
            _ = (1 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by ring
        rw [hδ_next_eq]
        have htri := (abs_add_le
          ((1 / 3) * (RAp m - exactDiscreteR M m))
          ((RAp (m + 1) - exactDiscreteR M (m + 1)) - (1 / 3) * (RAp m - exactDiscreteR M m))).trans
            (add_le_add hterm1 hΔ_next_bd)
        have hrhs : (1 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| +
            (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| =
            (3 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| := by ring
        exact htri.trans_eq hrhs
      have hδ_next_3 :
          |RAp (m + 1) - exactDiscreteR M (m + 1)| ≤
          3 * |RAp 1 - exactR (timeStep 1 M)| := by
        have hexp := hexp_bound m (by omega)
        have h1 : (3 / 2) * (1 + timeStep 1 M / 3) ^ m * |RAp 1 - exactR (timeStep 1 M)| ≤
            (3 / 2) * (3 / 2) * |RAp 1 - exactR (timeStep 1 M)| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by norm_num)) (abs_nonneg _)
        linarith [abs_nonneg (RAp 1 - exactR (timeStep 1 M))]
      have hR_box : ∀ j ≤ M, |RAp j - exactDiscreteR M j| ≤ 3 * |RAp 1 - exactR (timeStep 1 M)| →
          3 / 4 ≤ RAp j ∧ RAp j ≤ 7 / 4 := fun j hj hbd ↦ by
        obtain ⟨h1, h2⟩ := hexact_bounds j hj
        have h3 := (exactR_le_exp_third (meshPoint_unit_mem_Icc hj)).trans exp_one_third_lt.le
        have habs : |RAp j - exactDiscreteR M j| ≤ 1 / 4 := by linarith
        rcases abs_le.mp habs with ⟨hl, hr⟩
        exact ⟨by linarith, by linarith⟩
      have hRm_box := hR_box m (by omega) hm_bd
      have hRprev_box := hR_box (m - 1) (by omega) hm_prev_bd
      have hRnext_box := hR_box (m + 1) hkM hδ_next_3
      have hRnext_pos : 0 < RAp (m + 1) := by linarith [hRnext_box.1]
      have hg_prev := exactGamma_bounds (meshPoint 1 M (m - 1)) (meshPoint_unit_mem_Icc (by omega))
      have hv_m_bd : 0 ≤ v1Ap m ∧ v1Ap m ≤ 7 / 12 := by
        rw [hv1_m]
        exact ⟨mul_nonneg (by linarith [hRm_box.1]) hg_m_nn, by nlinarith [hRm_box.2, hg_m_le]⟩
      have hv_prev_bd : 0 ≤ v1Ap (m - 1) ∧ v1Ap (m - 1) ≤ 7 / 12 := by
        rw [hv1_prev]
        exact ⟨mul_nonneg (by linarith [hRprev_box.1]) (by linarith [hg_prev.1]),
          by nlinarith [hRprev_box.2, hg_prev.2]⟩
      have hCFL : halfModifiedStep (timeStep 1 M) * |2 * v1Ap m - v1Ap (m - 1)| /
          |RAp (m + 1)| < 2 := by
        rw [abs_of_pos hRnext_pos]
        have hnum : |2 * v1Ap m - v1Ap (m - 1)| ≤ 7 / 4 := by
          rw [abs_le]
          refine ⟨by linarith [hv_m_bd.1, hv_prev_bd.2], by linarith [hv_m_bd.2, hv_prev_bd.1]⟩
        have hMinv : 1 / (M : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)
        have hhstar_le : halfModifiedStep (timeStep 1 M) ≤ 1 / 6 := by
          rw [halfModifiedStep_apply, timeStep_apply]
          linarith
        have hprod : halfModifiedStep (timeStep 1 M) * |2 * v1Ap m - v1Ap (m - 1)| ≤ 7 / 24 :=
          (mul_le_mul hhstar_le hnum (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hdiv := div_le_div_of_nonneg_right hprod
          (by linarith [hRnext_box.1] : (0 : ℝ) ≤ RAp (m + 1))
        have hdiv2 : (7 / 24 : ℝ) / RAp (m + 1) ≤ (7 / 24) / (3 / 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRnext_box.1
        linarith
      obtain ⟨_, _, huniq⟩ := existsUnique_isDiscretePStep_of_small_step
        (1 / 100) (1 / 2) 1 (1 / 10) 2 (1 / 10) 1 1 (N := N)
        hhstar_pos one_pos hRnext_pos.ne' hCFL (pAp m) (pAp (m - 1))
      have hp_one : pPoly (m + 1) = 1 := by
        have h1 : IsDiscretePStep (1 / 100) (1 / 2) 1 (1 / 10) 2 (1 / 10) 1 1 N
            (meshPoint 1 M m) (meshPoint 1 M (m - 1)) (halfModifiedStep (timeStep 1 M))
            (v1Ap m) (v1Ap (m - 1)) (RAp (m + 1)) (pAp m) (pAp (m - 1)) 1 := by
          rw [hm_p, hm_prev_p]
          exact isDiscretePStep_const_one _ _ _ _ _ _ _ _ _ _ _ _ _ _
        exact (huniq _ hP_step).trans (huniq 1 h1).symm
      have hp_next : pAp (m + 1) = fun _ ↦ 1 := by
        rw [hp_next_eq, hp_one]; ext _; simp
      refine ⟨hp_next, hδ_next_3, fun _ ↦ ?_⟩
      rw [Nat.add_sub_cancel]
      exact ⟨hm_p, hm_bd, hΔ_next_bd, hδ_next_bd⟩

/-- Refutation of `Theorem \ref{convergencetheorem}` (`elsarticle-template.tex:387-400`) on the
smooth exact solution `(exactP, exactV, exactR)`: for no constants `M₃ > 0`, `M₄ > 0`, and
spectral error `K(N) → 0` can any `IsDiscreteTumorSequence` with `pAp 1 = exactP(·, h)` satisfy
the claimed $O(h^2 + K(N)^{1/2})$ error bound. -/
theorem not_convergenceTheorem :
    ¬ ∃ M₃ > 0, ∃ M₄ > 0, ∃ K : ℕ → ℝ,
      Filter.Tendsto K Filter.atTop (nhds 0) ∧
      ∃ M₀ N₀ : ℕ, ∀ M ≥ M₀, ∀ N ≥ N₀,
        ∃ pPoly : ℕ → ℝ[X], ∃ pAp : ℕ → ℝ → ℝ, ∃ v1Ap RAp : ℕ → ℝ,
          IsDiscreteTumorSequence (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
            (1 / 10) 1 1 1 M N (fun _ ↦ 1) pPoly pAp v1Ap RAp ∧
          (∀ ρ, pAp 1 ρ = exactP ρ (timeStep 1 M)) ∧
          ∀ k ≤ M,
            weightedNorm 0 0
              (fun ρ ↦ deriv (pAp k) ρ - deriv (fun x ↦ exactP x (meshPoint 1 M k)) ρ) +
            |RAp k - exactR (meshPoint 1 M k)| ≤
              M₃ * Real.exp (M₄ * 1) * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by
  rintro ⟨M₃, hM₃, M₄, _, K, hK, M₀, N₀, hbound⟩
  set B : ℝ := M₃ * Real.exp (M₄ * 1)
  have hB : 0 < B := mul_pos hM₃ (Real.exp_pos _)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max (M₀ : ℝ) 4) (960 * B))
  have hM0 : M₀ ≤ M := by
    have : (M₀ : ℝ) ≤ M := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hM_gt.le
    exact_mod_cast this
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ M := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hM_gt.le
    exact_mod_cast this
  have hM_B : 960 * B < M := (le_max_right _ _).trans_lt hM_gt
  have hMpos : (0 : ℝ) < M := by positivity
  have hsqrt : Filter.Tendsto (fun N ↦ Real.sqrt (K N)) Filter.atTop (nhds 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hK
  have hε_pos : 0 < min (1 / (24 * B)) (1 / (960 * B * M)) := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsqrt) _ hε_pos
  set N := max N₀ N₁
  obtain ⟨pPoly, pAp, v1Ap, RAp, hseq, hp1_pt, hxi⟩ := hbound M hM0 N (le_max_left _ _)
  have hp1 : pAp 1 = fun _ ↦ 1 := by ext ρ; simpa [exactP_apply] using hp1_pt ρ
  have hsqrtN_bd : Real.sqrt (K N) < min (1 / (24 * B)) (1 / (960 * B * M)) := by
    have hdist := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
    exact hdist
  have hsqrtN_1 : B * Real.sqrt (K N) < 1 / 24 := by
    have hlt := lt_of_lt_of_le hsqrtN_bd (min_le_left _ _)
    calc B * Real.sqrt (K N) < B * (1 / (24 * B)) := mul_lt_mul_of_pos_left hlt hB
      _ = 1 / 24 := by field_simp [hB.ne']
  have hsqrtN_2 : 4 * B * Real.sqrt (K N) < 1 / (240 * (M : ℝ)) := by
    have hlt := lt_of_lt_of_le hsqrtN_bd (min_le_right _ _)
    calc 4 * B * Real.sqrt (K N) < 4 * B * (1 / (960 * B * M)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 1 / (240 * (M : ℝ)) := by field_simp [hB.ne', hMpos.ne']; ring
  have hstep2_1 : B * (timeStep 1 M) ^ 2 < 1 / 24 := by
    rw [timeStep_apply]
    have h2 : B / (M : ℝ) < 1 / 960 := by rw [div_lt_div_iff₀ hMpos (by norm_num)]; linarith
    have h3 : (1 : ℝ) / M ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM4)
    calc B * (1 / (M : ℝ)) ^ 2 = (B / M) * (1 / M) := by ring
      _ < (1 / 960) * (1 / M) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ ≤ (1 / 960) * (1 / 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ < 1 / 24 := by norm_num
  have hstep2_2 : 4 * B * (timeStep 1 M) ^ 2 < 1 / (240 * (M : ℝ)) := by
    rw [timeStep_apply]
    have h2 : 4 * B / (M : ℝ) < 1 / 240 := by rw [div_lt_div_iff₀ hMpos (by norm_num)]; linarith
    calc 4 * B * (1 / (M : ℝ)) ^ 2 = (4 * B / M) * (1 / M) := by ring
      _ < (1 / 240) * (1 / M) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 1 / (240 * (M : ℝ)) := by ring
  have hxi1 := hxi 1 (by omega)
  have hwn1 : 0 ≤ weightedNorm 0 0
      (fun ρ ↦ deriv (pAp 1) ρ - deriv (fun x ↦ exactP x (meshPoint 1 M 1)) ρ) :=
    weightedNorm_nonneg _ _ _
  have hm1_t : meshPoint 1 M 1 = timeStep 1 M := by simp [meshPoint_apply, timeStep_apply]
  have hR_err_1 : |RAp 1 - exactR (timeStep 1 M)| ≤ B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by
    have h : |RAp 1 - exactR (meshPoint 1 M 1)| ≤
        B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by
      dsimp only [B]; linarith
    rwa [hm1_t] at h
  have hδ1 : |RAp 1 - exactR (timeStep 1 M)| ≤ 1 / 12 := by
    linarith [show B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) =
      B * (timeStep 1 M) ^ 2 + B * Real.sqrt (K N) by ring]
  have hprop := discrete_perturb_propagation hM4 hseq hp1 hδ1 M le_rfl
  have hδM : |RAp M - exactDiscreteR M M| ≤ 3 * (B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N))) :=
    hprop.2.1.trans (mul_le_mul_of_nonneg_left hR_err_1 (by norm_num))
  have hxiM := hxi M le_rfl
  have hwnM : 0 ≤ weightedNorm 0 0
      (fun ρ ↦ deriv (pAp M) ρ - deriv (fun x ↦ exactP x (meshPoint 1 M M)) ρ) :=
    weightedNorm_nonneg _ _ _
  have hmM_t : meshPoint 1 M M = 1 := by
    rw [meshPoint_apply, mul_one_div, div_self hMpos.ne']
  have hR_err_M : |RAp M - exactR 1| ≤ B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by
    have h : |RAp M - exactR (meshPoint 1 M M)| ≤
        B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by
      dsimp only [B]; linarith
    rwa [hmM_t] at h
  have hlb := discrete_error_lower_bound (by omega : 2 ≤ M)
  have htri : |exactDiscreteR M M - exactR 1| ≤
      |RAp M - exactDiscreteR M M| + |RAp M - exactR 1| := by
    have heq : exactDiscreteR M M - exactR 1 =
        (RAp M - exactR 1) - (RAp M - exactDiscreteR M M) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by rw [add_comm])
  have hsum : 4 * B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) < 1 / (120 * (M : ℝ)) := by
    have h4 : 4 * B * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) =
        4 * B * (timeStep 1 M) ^ 2 + 4 * B * Real.sqrt (K N) := by ring
    have hdiv : (1 : ℝ) / (240 * M) + 1 / (240 * M) = 1 / (120 * M) := by ring
    linarith
  linarith

/-- Refutation of `Theorem \ref{stabilitytheorem}` (`elsarticle-template.tex:453-462`):
setting `ε₁ = ε₂ = 0` (`SolvesPerturbedTumorProblem` reduces to `SolvesFrontFixedTumorProblem`)
and `ε* = (timeStep 1 M) ^ 2 > 0` reduces the claimed stability bound to
`not_convergenceTheorem`. -/
theorem not_stabilityTheorem :
    ¬ ∃ M₃ > 0, ∃ M₄ > 0, ∃ K : ℕ → ℝ,
      Filter.Tendsto K Filter.atTop (nhds 0) ∧
      ∃ M₀ N₀ : ℕ, ∀ M ≥ M₀, ∀ N ≥ N₀, ∀ εStar > 0,
        ∀ ε₁ ε₂ : ℝ → ℝ → ℝ, (∀ ρ t, |ε₁ ρ t| < εStar) → (∀ ρ t, |ε₂ ρ t| < εStar) →
          SolvesPerturbedTumorProblem (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
            (1 / 10) 1 1 1 (fun _ ↦ 1) exactP exactV exactR ε₁ ε₂ →
          ∃ pPoly : ℕ → ℝ[X], ∃ pAp : ℕ → ℝ → ℝ, ∃ v1Ap RAp : ℕ → ℝ,
            IsDiscreteTumorSequence (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
              (1 / 10) 1 1 1 M N (fun _ ↦ 1) pPoly pAp v1Ap RAp ∧
            (∀ ρ, pAp 1 ρ = exactP ρ (timeStep 1 M)) ∧
            ∀ k ≤ M,
              weightedNorm 0 0
                (fun ρ ↦ deriv (pAp k) ρ - deriv (fun x ↦ exactP x (meshPoint 1 M k)) ρ) +
              |RAp k - exactR (meshPoint 1 M k)| ≤
                M₃ * Real.exp (M₄ * 1) * ((timeStep 1 M) ^ 2 + εStar + Real.sqrt (K N)) := by
  rintro ⟨M₃, hM₃, M₄, hM₄, K, hK, M₀, N₀, hstab⟩
  apply not_convergenceTheorem
  refine ⟨2 * M₃, by linarith, M₄, hM₄, K, hK, max M₀ 1, N₀, ?_⟩
  intro M hM N hN
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hstep_pos : 0 < (timeStep 1 M) ^ 2 := by
    rw [timeStep_apply]
    have : (0 : ℝ) < M := by positivity
    positivity
  have hsol0 : SolvesPerturbedTumorProblem (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
      (1 / 10) 1 1 1 (fun _ ↦ 1) exactP exactV exactR (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    (solvesFrontFixed_iff_solvesPerturbed_zero _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ ↦ 1) exactP exactV exactR).mp exactSolution_solvesFrontFixed
  obtain ⟨pPoly, pAp, v1Ap, RAp, hseq, hp1, hxi⟩ :=
    hstab M hM0 N hN ((timeStep 1 M) ^ 2) hstep_pos (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ by simpa using hstep_pos) (fun _ _ ↦ by simpa using hstep_pos) hsol0
  refine ⟨pPoly, pAp, v1Ap, RAp, hseq, hp1, fun k hk ↦ ?_⟩
  have hsqrt_nn : 0 ≤ Real.sqrt (K N) := Real.sqrt_nonneg _
  have hexp_pos : 0 < Real.exp (M₄ * 1) := Real.exp_pos _
  calc weightedNorm 0 0
          (fun ρ ↦ deriv (pAp k) ρ - deriv (fun x ↦ exactP x (meshPoint 1 M k)) ρ) +
        |RAp k - exactR (meshPoint 1 M k)|
      ≤ M₃ * Real.exp (M₄ * 1) * ((timeStep 1 M) ^ 2 + (timeStep 1 M) ^ 2 + Real.sqrt (K N)) :=
        hxi k hk
    _ ≤ M₃ * Real.exp (M₄ * 1) * (2 * ((timeStep 1 M) ^ 2 + Real.sqrt (K N))) := by
        gcongr; linarith
    _ = 2 * M₃ * Real.exp (M₄ * 1) * ((timeStep 1 M) ^ 2 + Real.sqrt (K N)) := by ring

/-- Refutation of the constant $L^\infty \le M_5 L^2$ inequality `(\ref{generalsobolev})`
(`elsarticle-template.tex:426-429`) on `neumannPolySubspace`, via
`u_m(X) = (1 - X ^ 2) ^ (m + 2)`. -/
theorem not_generalSobolev :
    ¬ ∃ M₅ > 0, ∀ N : ℕ, ∀ u ∈ neumannPolySubspace N, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      |u.eval ρ| ≤ M₅ * weightedNorm 0 0 (fun x ↦ u.eval x) := by
  rintro ⟨M₅, hM₅, hbd⟩
  set δ : ℝ := 1 / (8 * M₅ ^ 2 + 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg M₅]
  have hδ_lt : δ < 1 := by linarith
  have h2δ : 2 * δ < 1 / (4 * M₅ ^ 2) := by
    calc 2 * δ = 1 / (4 * M₅ ^ 2 + 2) := by dsimp only [δ]; field_simp; ring
      _ < 1 / (4 * M₅ ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
  have hbase_nn : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hbase_lt : 1 - δ ^ 2 < 1 := by nlinarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 - δ ^ 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
  have hε : 0 < 1 / (8 * M₅ ^ 2) := by positivity
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htend) _ hε
  have hpow_lt : (1 - δ ^ 2) ^ (2 * m₀ + 4) < 1 / (8 * M₅ ^ 2) := by
    have h := hm₀ (2 * m₀ + 4) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hbase_nn _)] at h
    exact h
  let u : ℝ[X] := (1 - Polynomial.X ^ 2) ^ (m₀ + 2)
  have hu_deg : u.natDegree ≤ (2 * m₀ + 2) + 2 := by
    dsimp only [u]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hd : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    nlinarith
  have hu_deriv : u.derivative =
      ((m₀ : ℝ[X]) + 2) * (1 - Polynomial.X ^ 2) ^ (m₀ + 1) * (-2 * Polynomial.X) := by
    dsimp only [u]
    simp only [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, mul_one]
    push_cast
    simp only [map_add, map_natCast, map_ofNat]
    ring
  have hu_neg : u.derivative.eval (-1) = 0 := by
    rw [hu_deriv]; simp [zero_pow (by omega : m₀ + 1 ≠ 0)]
  have hu_one : u.derivative.eval 1 = 0 := by
    rw [hu_deriv]; simp [zero_pow (by omega : m₀ + 1 ≠ 0)]
  have hu_mem : u ∈ neumannPolySubspace (2 * m₀ + 2) := by
    rw [mem_neumannPolySubspace_iff]
    exact ⟨hu_deg, hu_neg, hu_one⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hineq := hbd (2 * m₀ + 2) u hu_mem 0 h0_mem
  have hu_zero : u.eval 0 = 1 := by simp [u]
  rw [hu_zero, abs_one] at hineq
  have hu_sq_eq : (fun x : ℝ ↦ (u.eval x) ^ 2) = fun x ↦ (1 - x ^ 2) ^ (2 * m₀ + 4) := by
    ext x
    simp only [u, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [← pow_mul]
    congr 1; omega
  have hcont : Continuous (fun x : ℝ ↦ (1 - x ^ 2) ^ (2 * m₀ + 4)) := by fun_prop
  have hint_left : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (2 * m₀ + 4)) volume (-1) (-δ) :=
    hcont.intervalIntegrable (-1) (-δ)
  have hint_mid : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (2 * m₀ + 4)) volume (-δ) δ :=
    hcont.intervalIntegrable (-δ) δ
  have hint_right : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (2 * m₀ + 4)) volume δ 1 :=
    hcont.intervalIntegrable δ 1
  have hsplit1 :=
    intervalIntegral.integral_add_adjacent_intervals hint_left (hint_mid.trans hint_right)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_mid hint_right
  have hint_left_bd :
      ∫ x in (-1 : ℝ)..(-δ), (1 - x ^ 2) ^ (2 * m₀ + 4) ≤ (1 - δ ^ 2) ^ (2 * m₀ + 4) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ -δ) hint_left
      ((continuous_const (y := (1 - δ ^ 2) ^ (2 * m₀ + 4))).intervalIntegrable (-1) (-δ))
      (fun x hx ↦ by
        have h1x : x ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨hx.1, by linarith [hx.2]⟩
        have hδx : δ ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _)
    have hconst : ∫ _ in (-1 : ℝ)..(-δ), (1 - δ ^ 2) ^ (2 * m₀ + 4) =
        (1 - δ) * (1 - δ ^ 2) ^ (2 * m₀ + 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at hmono
    have hle1 : (1 - δ) * (1 - δ ^ 2) ^ (2 * m₀ + 4) ≤ 1 * (1 - δ ^ 2) ^ (2 * m₀ + 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase_nn _)
    linarith
  have hint_mid_bd : ∫ x in (-δ)..δ, (1 - x ^ 2) ^ (2 * m₀ + 4) ≤ 2 * δ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ) hint_mid
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (-δ) δ)
      (fun x hx ↦ by
        have h1x : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
        have h0x : 0 ≤ 1 - x ^ 2 := by
          have : x ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one, abs_le]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          linarith
        exact pow_le_one₀ h0x h1x)
    have hconst : ∫ _ in (-δ)..δ, (1 : ℝ) = 2 * δ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hint_right_bd :
      ∫ x in δ..1, (1 - x ^ 2) ^ (2 * m₀ + 4) ≤ (1 - δ ^ 2) ^ (2 * m₀ + 4) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : δ ≤ 1) hint_right
      ((continuous_const (y := (1 - δ ^ 2) ^ (2 * m₀ + 4))).intervalIntegrable δ 1)
      (fun x hx ↦ by
        have h1x : x ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
        have hδx : δ ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _)
    have hconst : ∫ _ in δ..1, (1 - δ ^ 2) ^ (2 * m₀ + 4) =
        (1 - δ) * (1 - δ ^ 2) ^ (2 * m₀ + 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at hmono
    have hle1 : (1 - δ) * (1 - δ ^ 2) ^ (2 * m₀ + 4) ≤ 1 * (1 - δ ^ 2) ^ (2 * m₀ + 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase_nn _)
    linarith
  have hnorm_sq_lt : weightedNormSq 0 0 (fun x ↦ u.eval x) < 1 / (2 * M₅ ^ 2) := by
    rw [weightedNormSq_zero_zero, hu_sq_eq, ← hsplit1, ← hsplit2]
    have hden_eq : 1 / (4 * M₅ ^ 2) + 2 * (1 / (8 * M₅ ^ 2)) = 1 / (2 * M₅ ^ 2) := by
      field_simp [hM₅.ne']; ring
    linarith
  have hsq : 1 ≤ M₅ ^ 2 * weightedNormSq 0 0 (fun x ↦ u.eval x) := by
    have h := pow_le_pow_left₀ zero_le_one hineq 2
    rw [one_pow, mul_pow, weightedNorm_sq] at h
    exact h
  have hM5_lt : M₅ ^ 2 * weightedNormSq 0 0 (fun x ↦ u.eval x) < 1 / 2 := by
    calc M₅ ^ 2 * weightedNormSq 0 0 (fun x ↦ u.eval x)
        < M₅ ^ 2 * (1 / (2 * M₅ ^ 2)) := mul_lt_mul_of_pos_left hnorm_sq_lt (by positivity)
      _ = 1 / 2 := by field_simp [hM₅.ne']
  linarith

end ConvergenceAndStabilityRefutation

/-! ### Standing-hypothesis non-vacuity and numerical-example boundary checks -/

section StandingNonVacuityAndExamples

/-- Joint non-vacuity witness showing that the concrete biological parameters satisfy
`ProstateBiologicalBounds`, `(exactP, exactV, exactR)` satisfies `SolvesFrontFixedTumorProblem`
with smooth `∂²_ρ exactP`, and for every `M ≥ 2` and `N : ℕ`, `exactDiscreteR M` yields a
CFL-admissible `IsDiscreteTumorSequence`. -/
theorem standingHypotheses_nonvacuous :
    ProstateBiologicalBounds concreteAs concreteTheta1 concreteB concreteK
      concreteDelta1 concreteDelta2 concreteW1 concreteW2 concreteBeta1
      concreteDp concreteI ∧
    SolvesFrontFixedTumorProblem concreteAs concreteTheta1 concreteB concreteK
      concreteDelta1 concreteDelta2 concreteW1 concreteW2 concreteBeta1
      concreteDp concreteI concreteT (fun _ ↦ 1) exactP exactV exactR ∧
    (∀ t, ContDiff ℝ ⊤ (fun ρ : ℝ ↦ deriv (fun x ↦ deriv (fun y ↦ exactP y t) x) ρ)) ∧
    (∀ M ≥ 2, ∀ N : ℕ,
      IsDiscreteTumorSequence concreteAs concreteTheta1 concreteB concreteK
        concreteDelta1 concreteDelta2 concreteW1 concreteW2 concreteBeta1
        concreteDp concreteI concreteT M N (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun k ↦ exactDiscreteR M k * exactGamma (meshPoint 1 M k)) (exactDiscreteR M) ∧
      ∀ n, 1 ≤ n → n < M →
        halfModifiedStep (timeStep 1 M) *
          |2 * (exactDiscreteR M n * exactGamma (meshPoint 1 M n)) -
            exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1))| /
          |exactDiscreteR M (n + 1)| < 2) := by
  refine ⟨concreteParams_prostateBiologicalBounds, ?_, contDiff_exactP_space_deriv2, ?_⟩
  · simpa only [concreteAs_def, concreteTheta1_def, concreteB_def, concreteK_def,
      concreteDelta1_def, concreteDelta2_def, concreteW1_def, concreteW2_def,
      concreteBeta1_def, concreteDp_def, concreteI_def, concreteT_def] using
      exactSolution_solvesFrontFixed
  · intro M hM N
    refine ⟨?_, fun n hn1 hnM ↦ exactDiscreteR_cfl_lt_two hM hn1 hnM⟩
    simpa only [concreteAs_def, concreteTheta1_def, concreteB_def, concreteK_def,
      concreteDelta1_def, concreteDelta2_def, concreteW1_def, concreteW2_def,
      concreteBeta1_def, concreteDp_def, concreteI_def, concreteT_def] using
      exactDiscreteR_isDiscreteTumorSequence (by omega : 1 ≤ M) N

/-- Boundary-condition check for Numerical Example 1 (`elsarticle-template.tex:507`):
`p₁(ρ, t) = (exp t + 1)(ρ³ / 3 - ρ)` satisfies homogeneous Neumann BCs at `±1`, whereas the
printed velocity `v₁(ρ, t) = -(exp(ρ + 1) + 1) / ((exp 2 + 1)(t + 1)²)` satisfies `v₁(-1, t) < 0`
(so `v₁(-1, t) ≠ 0`). -/
theorem example1_bc_check (t : ℝ) (ht : 0 ≤ t) :
    let p₁ : ℝ → ℝ → ℝ := fun ρ s ↦ (Real.exp s + 1) * (ρ ^ 3 / 3 - ρ)
    let v₁ : ℝ → ℝ → ℝ := fun ρ s ↦
      -(Real.exp (ρ + 1) + 1) / ((Real.exp 2 + 1) * (s + 1) ^ 2)
    deriv (fun x ↦ p₁ x t) (-1) = 0 ∧ deriv (fun x ↦ p₁ x t) 1 = 0 ∧ v₁ (-1) t < 0 := by
  intro p₁ v₁
  have hp_deriv : ∀ ρ : ℝ,
      HasDerivAt (fun x ↦ p₁ x t) ((Real.exp t + 1) * (ρ ^ 2 - 1)) ρ := fun ρ ↦ by
    have h := ((((hasDerivAt_id ρ).pow 3).div_const 3).sub (hasDerivAt_id ρ)).const_mul
      (Real.exp t + 1)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hp_deriv (-1)).deriv]; norm_num
  · rw [(hp_deriv 1).deriv]; norm_num
  · dsimp only [v₁]
    have hden : 0 < (Real.exp 2 + 1) * (t + 1) ^ 2 := by positivity
    rw [div_neg_iff]
    right
    exact ⟨by norm_num, hden⟩

/-- Boundary-condition check for Numerical Example 2 (`elsarticle-template.tex:628`):
`p₂(ρ, t) = exp t * (ρ⁴ - 2ρ²)` satisfies homogeneous Neumann BCs at `±1` and
`v₂(ρ, t) = -(sin(π ρ / 2) + 1) / (2(t + 1)²)` satisfies `v₂(-1, t) = 0`. -/
theorem example2_bc_check (t : ℝ) :
    let p₂ : ℝ → ℝ → ℝ := fun ρ s ↦ Real.exp s * (ρ ^ 4 - 2 * ρ ^ 2)
    let v₂ : ℝ → ℝ → ℝ := fun ρ s ↦
      -(Real.sin (Real.pi * ρ / 2) + 1) / (2 * (s + 1) ^ 2)
    deriv (fun x ↦ p₂ x t) (-1) = 0 ∧ deriv (fun x ↦ p₂ x t) 1 = 0 ∧ v₂ (-1) t = 0 := by
  intro p₂ v₂
  have hp_deriv : ∀ ρ : ℝ,
      HasDerivAt (fun x ↦ p₂ x t) (Real.exp t * (4 * ρ ^ 3 - 4 * ρ)) ρ := fun ρ ↦ by
    have h := (((hasDerivAt_id ρ).pow 4).sub (((hasDerivAt_id ρ).pow 2).const_mul 2)).const_mul
      (Real.exp t)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hp_deriv (-1)).deriv]; norm_num
  · rw [(hp_deriv 1).deriv]; norm_num
  · dsimp only [v₂]
    have harg : Real.pi * (-1 : ℝ) / 2 = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    norm_num

end StandingNonVacuityAndExamples

end Papers.arxiv_2203_16453
