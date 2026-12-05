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

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2203_16453.DiscreteScheme
public import Papers.arxiv_2203_16453.Model
public import Papers.arxiv_2203_16453.SpectralBasis
public import Papers.arxiv_2203_16453.TimeDiscretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Lemma 1 and Canonical Exact-Start Discrete Trajectory

Formalizes under standard Lean axioms:
1. Refutation of `Lemma \ref{lemma1}` (`not_exists_lemma1_auxPoly`, `not_lemma1`): no spectral
   polynomial family `p₁^N` vanishing at `t = 0` can approximate `I_N^{0,0} p(·, 0)` on the
   smooth solution `(exactP, exactV, exactR)` (`exactP ≡ 1`).
2. Construction, monotonicity, CFL-admissibility, and `Ω(1 / M)` global radius error lower bound
   for the canonical exact-start discrete trajectory `exactDiscreteR`.

## Main declarations

* `not_exists_lemma1_auxPoly`, `not_lemma1`
* `discreteV1_const_one`, `exactDiscreteR`, `exactDiscreteR_isDiscreteTumorSequence`
* `meshPoint_unit_mem_Icc`, `exactR_le_exp_third`, `exactR_lt_three_halves`
* `exactDiscreteR_bounds`, `exactDiscreteR_cfl_lt_two`, `discrete_error_lower_bound`

## Source correspondence

* `elsarticle-template.tex:301-320` (`Lemma \ref{lemma1}`, `arXiv:2203.16453`): refutation of the
  zero-initial-value spectral approximation claim.
* `elsarticle-template.tex:256-288, 387-400`: exact-start trajectory for the discrete scheme
  and global `O(h)` radius error lower bound.

## Formalization Notes

* `elsarticle-template.tex:301-320` (`Lemma \ref{lemma1}`): requires `p₁^N(ρ, 0) = 0` while
  claiming `‖I_N^{0,0} p - p₁^N‖_{w^{0,0}} → 0`, which fails whenever `p₀ ≢ 0` (`not_lemma1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology

namespace Papers.arxiv_2203_16453

/-! ### Refutation of Lemma 1 -/

section Lemma1Refutation

/-- Core contradiction for `Lemma \ref{lemma1}` at `t = 0`: on `exactP ≡ 1`, any function family
vanishing on `[-1, 1]` at `t = 0` stays at squared $L^2(-1, 1)$ distance `2` from
`I_N^{0,0}(exactP(·, 0)) = 1`. -/
theorem not_exists_lemma1_auxPoly :
    ¬ ∃ p₁ : ℕ → ℝ → ℝ → ℝ,
      (∀ N : ℕ, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, p₁ N ρ 0 = 0) ∧
      Filter.Tendsto
        (fun N ↦ weightedNormSq 0 0
          (fun ρ ↦ (Quadrature.gaussLobattoInterp N (fun x ↦ exactP x 0)).eval ρ - p₁ N ρ 0))
        Filter.atTop (nhds 0) := by
  rintro ⟨p₁, hp0, htend⟩
  have hconst : ∀ N : ℕ,
      weightedNormSq 0 0
        (fun ρ ↦ (Quadrature.gaussLobattoInterp N (fun x ↦ exactP x 0)).eval ρ - p₁ N ρ 0) =
        2 := by
    intro N
    rw [weightedNormSq_zero_zero]
    have hint_interp : Quadrature.gaussLobattoInterp N (fun x ↦ exactP x 0) = 1 := by
      simpa only [exactP_apply, Polynomial.eval_one] using
        Quadrature.gaussLobattoInterp_poly (p := N) (q := 1) (by simp)
    rw [hint_interp]
    have hcongr : Set.EqOn
        (fun ρ : ℝ ↦ ((1 : ℝ[X]).eval ρ - p₁ N ρ 0) ^ 2)
        (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (-1) 1) := by
      intro ρ hρ
      have hρ' : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hρ
      simp [hp0 N ρ hρ']
    rw [intervalIntegral.integral_congr hcongr]
    simp; norm_num
  simp_rw [hconst] at htend
  have hzero : (2 : ℝ) = 0 := tendsto_const_nhds_iff.mp htend
  norm_num at hzero

/-- Refutation of the full spectral auxiliary polynomial statement in `Lemma \ref{lemma1}`
(`elsarticle-template.tex:301-320`) on the valid smooth solution `(exactP, exactV, exactR)`
(`ProstateBiologicalBounds`, `SolvesFrontFixedTumorProblem`, `ContDiff` of `∂²_ρ exactP`). -/
theorem not_lemma1 :
    ¬ ∃ p₁ : ℕ → ℝ → ℝ → ℝ,
      (∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q : ℝ[X],
        q ∈ neumannPolySubspace N ∧
          Quadrature.gaussLobattoInterp N (fun ρ ↦ p₁ N ρ t) = q ∧
          ∀ ρ, q.eval ρ = p₁ N ρ t) ∧
      (∀ N : ℕ, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, p₁ N ρ 0 = 0) ∧
      Filter.Tendsto
        (fun N ↦
          weightedNormSq 0 0 (fun ρ ↦
            (Quadrature.gaussLobattoInterp N (fun x ↦
              deriv (fun y ↦ exactP y 0) x - deriv (fun y ↦ p₁ N y 0) x)).eval ρ) +
          weightedNormSq 0 0 (fun ρ ↦
            (Quadrature.gaussLobattoInterp N (fun x ↦ exactP x 0)).eval ρ - p₁ N ρ 0) +
          weightedNormSq 0 0 (fun ρ ↦
            (Quadrature.gaussLobattoInterp N (fun x ↦
              (deriv (fun y ↦ exactP y 0) x - deriv (fun y ↦ p₁ N y 0) x) /
                (x + 1))).eval ρ) +
          weightedNormSq 0 0 (fun ρ ↦
            (Quadrature.gaussLobattoInterp N (fun x ↦
              deriv (fun y ↦ deriv (fun z ↦ exactP z 0) y) x -
                deriv (fun y ↦ deriv (fun z ↦ p₁ N z 0) y) x)).eval ρ))
        Filter.atTop (nhds 0) := by
  rintro ⟨p₁, _, hp0, htend⟩
  apply not_exists_lemma1_auxPoly
  refine ⟨p₁, hp0, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend ?_ ?_
  · intro N; exact weightedNormSq_nonneg 0 0 _
  · intro N
    have h0 := weightedNormSq_nonneg 0 0 (fun ρ ↦ (Quadrature.gaussLobattoInterp N (fun x ↦
      deriv (fun y ↦ exactP y 0) x - deriv (fun y ↦ p₁ N y 0) x)).eval ρ)
    have h2 := weightedNormSq_nonneg 0 0 (fun ρ ↦ (Quadrature.gaussLobattoInterp N (fun x ↦
      (deriv (fun y ↦ exactP y 0) x - deriv (fun y ↦ p₁ N y 0) x) / (x + 1))).eval ρ)
    have h3 := weightedNormSq_nonneg 0 0 (fun ρ ↦ (Quadrature.gaussLobattoInterp N (fun x ↦
      deriv (fun y ↦ deriv (fun z ↦ exactP z 0) y) x -
        deriv (fun y ↦ deriv (fun z ↦ p₁ N z 0) y) x)).eval ρ)
    linarith

end Lemma1Refutation

/-! ### Exact-start discrete trajectory, monotonicity, and `O(h)` error lower bound -/

section ConcreteDiscreteTrajectory

/-- Evaluation of `discreteV1` on the constant unit density `p ≡ 1` with the concrete parameter
tuple (`I = 1`). -/
theorem discreteV1_const_one (t RVal : ℝ) :
    discreteV1 (1 / 100) (1 / 2) (1 / 2) 1 (1 / 10) (1 / 5) 2 (1 / 2) t RVal (fun _ ↦ 1) =
      RVal * exactGamma t := by
  rw [discreteV1_def]
  simp only [tumorVelocityRhs_apply]
  have hrhs : adProlifRate (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) * 1 + 1 - 1 -
      adApoptosisRate (1 / 10) 2 1 (androgenLevel (1 / 100) (1 / 2) t) * 1 -
      aiApoptosisRate (1 / 5) (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) * (1 - 1) =
      3 * exactGamma t := by
    rw [exactGamma_apply]; ring
  simp_rw [hrhs]
  have hfun : (fun ρ : ℝ ↦ (ρ + 1) ^ 2 * (3 * exactGamma t)) =
      fun ρ ↦ (3 * exactGamma t) * (ρ + 1) ^ 2 := by
    ext ρ; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hd : ∀ ρ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3 / 3) ((ρ + 1) ^ 2) ρ := fun ρ _ ↦ by
    have h := (((hasDerivAt_id ρ).add_const 1).pow 3).div_const 3
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ (ρ + 1) ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous fun ρ : ℝ ↦ (ρ + 1) ^ 2).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h83 : ((1 : ℝ) + 1) ^ 3 / 3 - ((-1 : ℝ) + 1) ^ 3 / 3 = 8 / 3 := by norm_num
  rw [hftc, h83]
  ring

/-- Canonical discrete radius trajectory initialized with zero step-1 error
`R_0^{ap} = 1`, `R_1^{ap} = exactR (1 / M)` alongside `p^{ap} ≡ 1`. -/
def exactDiscreteR (M : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => exactR (timeStep 1 M)
  | n + 2 =>
      rStepUpdate (halfModifiedStep (timeStep 1 M))
        (exactDiscreteR M n) (exactDiscreteR M (n + 1))
        (exactDiscreteR M (n + 1) * exactGamma (meshPoint 1 M (n + 1)))

@[simp] theorem exactDiscreteR_zero (M : ℕ) : exactDiscreteR M 0 = 1 := by rfl

@[simp] theorem exactDiscreteR_one (M : ℕ) :
    exactDiscreteR M 1 = exactR (timeStep 1 M) := by rfl

@[simp] theorem exactDiscreteR_succ_succ (M n : ℕ) :
    exactDiscreteR M (n + 2) =
      rStepUpdate (halfModifiedStep (timeStep 1 M))
        (exactDiscreteR M n) (exactDiscreteR M (n + 1))
        (exactDiscreteR M (n + 1) * exactGamma (meshPoint 1 M (n + 1))) := by rfl

/-- Verification that `(fun _ ↦ 1, fun _ _ ↦ 1, ..., exactDiscreteR M)` is a full
discrete tumor trajectory `IsDiscreteTumorSequence` for every `M ≥ 1` and `N : ℕ`. -/
theorem exactDiscreteR_isDiscreteTumorSequence {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    IsDiscreteTumorSequence (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
      (1 / 10) 1 1 1 M N (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun k ↦ exactDiscreteR M k * exactGamma (meshPoint 1 M k)) (exactDiscreteR M) := by
  rw [isDiscreteTumorSequence_def]
  refine ⟨one_pos, hM, rfl, rfl, ?_, ?_⟩
  · intro n _
    exact (discreteV1_const_one (meshPoint 1 M n) (exactDiscreteR M n)).symm
  · intro n hn1 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨?_, ?_, ?_⟩
    · ext ρ; simp
    · simp [exactDiscreteR_succ_succ]
    · exact isDiscretePStep_const_one (1 / 100) (1 / 2) 1 (1 / 10) 2 (1 / 10) 1 N
        (meshPoint 1 M (m + 1)) (meshPoint 1 M m) (halfModifiedStep (timeStep 1 M))
        (exactDiscreteR M (m + 1) * exactGamma (meshPoint 1 M (m + 1)))
        (exactDiscreteR M m * exactGamma (meshPoint 1 M m))
        (exactDiscreteR M (m + 2))

/-- Unit-interval membership `meshPoint 1 M k ∈ [0, 1]` whenever `k ≤ M`. -/
theorem meshPoint_unit_mem_Icc {M k : ℕ} (hk : k ≤ M) :
    meshPoint 1 M k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meshPoint_apply]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  · have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    have hkR : (k : ℝ) ≤ M := Nat.cast_le.mpr hk
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div]
    exact (div_le_one hMposR).mpr hkR

/-- Upper bound `exactR t ≤ exp(1 / 3)` for `t ∈ [0, 1]`. -/
theorem exactR_le_exp_third {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    exactR t ≤ Real.exp (1 / 3) := by
  rw [exactR_apply]
  refine Real.exp_le_exp.mpr ?_
  have hint1 : IntervalIntegrable exactGamma volume 0 t :=
    contDiff_exactGamma.continuous.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 3 : ℝ)) volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have hle : ∫ s in (0 : ℝ)..t, exactGamma s ≤ ∫ _ in (0 : ℝ)..t, (1 / 3 : ℝ) := by
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
    exact (exactGamma_bounds s ⟨hs.1, hs.2.trans ht.2⟩).2
  have hconst : (∫ _ in (0 : ℝ)..t, (1 / 3 : ℝ)) = t / 3 := by
    simp; ring
  linarith [ht.2]

private lemma exp_one_third_lt : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
  have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hle
  have h3 : (3 / 2 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (not_lt.mp hle) 3
  linarith

/-- Strict upper bound `exactR t < 3 / 2` for `t ∈ [0, 1]`. -/
theorem exactR_lt_three_halves {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    exactR t < 3 / 2 :=
  (exactR_le_exp_third ht).trans_lt exp_one_third_lt

private lemma exactDiscreteR_error_induction {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M →
      let e : ℕ → ℝ := fun j ↦ exactR (meshPoint 1 M j) - exactDiscreteR M j
      let d : ℕ → ℝ := fun j ↦ e j - (1 / 3) * e (j - 1)
      ((k : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 ≤ d k ∧ d k ≤ e k := by
  intro k hk1 hkM
  induction k with
  | zero => omega
  | succ m ih =>
    intro e d
    rcases eq_or_ne m 0 with rfl | hm0
    · have he0 : e 0 = 0 := by simp [e, meshPoint_apply, exactR_apply]
      have he1 : e 1 = 0 := by
        simp [e, meshPoint_apply, timeStep_apply, exactDiscreteR_one]
      have hd1 : d 1 = 0 := by simp [d, he0, he1]
      rw [hd1, he1]
      norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmM : m ≤ M := by omega
      obtain ⟨hd_lb, hd_le⟩ := ih hm1 hmM
      have hm_nn : 0 ≤ ((m : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 := by
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        positivity
      have hd_nn : 0 ≤ d m := hm_nn.trans hd_lb
      have he_nn : 0 ≤ e m := hd_nn.trans hd_le
      have hMpos : (0 : ℝ) < M := by positivity
      have hhpos : 0 < timeStep 1 M := by rw [timeStep_apply]; positivity
      have htl : 0 ≤ meshPoint 1 M m - timeStep 1 M := by
        rw [meshPoint_apply, timeStep_apply]
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith [div_pos one_pos hMpos]
      have htr : meshPoint 1 M m + timeStep 1 M ≤ 1 := by
        rw [meshPoint_apply, timeStep_apply]
        have hm1M : (m : ℝ) + 1 ≤ M := by exact_mod_cast hkM
        rw [show (m : ℝ) * (1 / M) + 1 / M = ((m : ℝ) + 1) / M by ring]
        exact (div_le_one hMpos).mpr hm1M
      have htrunc := neg_rTimeTruncationErr_exactR_ge hhpos htl htr
      have hR_id := rTimeTruncationErr_identity exactR (exactV 1)
        (t := meshPoint 1 M m) (h := timeStep 1 M) hhpos.ne'
      have hV : exactV 1 (meshPoint 1 M m) =
          exactR (meshPoint 1 M m) * exactGamma (meshPoint 1 M m) := by
        rw [exactV_apply]; ring
      have ht_add : meshPoint 1 M m + timeStep 1 M = meshPoint 1 M (m + 1) := by
        rw [meshPoint_apply, meshPoint_apply, timeStep_apply]; push_cast; ring
      have ht_sub : meshPoint 1 M m - timeStep 1 M = meshPoint 1 M (m - 1) := by
        rw [meshPoint_apply, meshPoint_apply, timeStep_apply, Nat.cast_sub hm1]; ring
      rw [ht_add, ht_sub, hV] at hR_id
      have hdisc : exactDiscreteR M (m + 1) =
          exactDiscreteR M m - (exactDiscreteR M (m - 1) - exactDiscreteR M m) / 3 +
            halfModifiedStep (timeStep 1 M) *
              (exactDiscreteR M m * exactGamma (meshPoint 1 M m)) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [hm']
        simp [exactDiscreteR_succ_succ, rStepUpdate_apply]
      have hd_eq : d (m + 1) =
          d m + halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) * e m +
            halfModifiedStep (timeStep 1 M) *
              (-rTimeTruncationErr exactR (exactV 1) (meshPoint 1 M m) (timeStep 1 M)) := by
        dsimp only [d, e]
        rw [Nat.add_sub_cancel]
        linarith
      have hgamma_nn : 0 ≤ exactGamma (meshPoint 1 M m) := by
        linarith [(exactGamma_bounds (meshPoint 1 M m) (meshPoint_unit_mem_Icc hmM)).1]
      have hhstar_pos : 0 < halfModifiedStep (timeStep 1 M) := by
        rw [halfModifiedStep_apply]; positivity
      have hterm1_nn :
          0 ≤ halfModifiedStep (timeStep 1 M) * exactGamma (meshPoint 1 M m) * e m :=
        mul_nonneg (mul_nonneg hhstar_pos.le hgamma_nn) he_nn
      have hterm2_lb : (timeStep 1 M) ^ 2 / 60 ≤
          halfModifiedStep (timeStep 1 M) *
            (-rTimeTruncationErr exactR (exactV 1) (meshPoint 1 M m) (timeStep 1 M)) := by
        have hscaled := mul_le_mul_of_nonneg_left htrunc hhstar_pos.le
        rw [halfModifiedStep_apply] at hscaled ⊢
        linarith
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 = ((m : ℝ) - 1) + 1 := by push_cast; ring
      have hsplit : (((m : ℝ) - 1) + 1) * (timeStep 1 M) ^ 2 / 60 =
          ((m : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 + (timeStep 1 M) ^ 2 / 60 := by ring
      have hd_lb' : ((m : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 ≤ d m := hd_lb
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hcast, hsplit]
        linarith
      · have he_next : e (m + 1) = d (m + 1) + (1 / 3) * e m := by
          dsimp only [d]; rw [Nat.add_sub_cancel]; ring
        linarith

/-- Monotonicity and two-sided enclosure `1 ≤ exactDiscreteR M k ≤ exactR (t_k) < 3 / 2`
for `k ≤ M` (`2 ≤ M`). -/
theorem exactDiscreteR_bounds {M : ℕ} (hM : 2 ≤ M) :
    (∀ k < M, exactDiscreteR M k ≤ exactDiscreteR M (k + 1)) ∧
      (∀ k ≤ M, 1 ≤ exactDiscreteR M k ∧ exactDiscreteR M k ≤ exactR (meshPoint 1 M k)) := by
  have hle_exact : ∀ k ≤ M, exactDiscreteR M k ≤ exactR (meshPoint 1 M k) := by
    intro k hkM
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [meshPoint_apply, exactR_apply]
    · obtain ⟨hd_lb, hd_le⟩ := exactDiscreteR_error_induction hM k hk1 hkM
      have hk_nn : 0 ≤ ((k : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 := by
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        positivity
      linarith
  have hmono_and_lb : ∀ k ≤ M, 1 ≤ exactDiscreteR M k ∧
      (∀ j < k, exactDiscreteR M j ≤ exactDiscreteR M (j + 1)) := by
    intro k hkM
    induction k with
    | zero => exact ⟨le_rfl, fun j hj ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hm_lb, hm_mono⟩ := ih (by omega)
      rcases eq_or_ne m 0 with rfl | hm0
      · have hR1 : 1 ≤ exactDiscreteR M 1 := by
          rw [exactDiscreteR_one]
          exact exactR_ge_one (timeStep 1 M) (by
            simpa [meshPoint_apply, timeStep_apply] using
              meshPoint_unit_mem_Icc (M := M) (k := 1) (by omega))
        refine ⟨hR1, fun j hj ↦ ?_⟩
        obtain rfl : j = 0 := by omega
        simpa [exactDiscreteR_zero] using hR1
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hstep : exactDiscreteR M (m' + 1) ≤ exactDiscreteR M (m' + 2) := by
          rw [exactDiscreteR_succ_succ, rStepUpdate_apply]
          have hprev := hm_mono m' (by omega)
          have hgamma := (exactGamma_bounds (meshPoint 1 M (m' + 1))
            (meshPoint_unit_mem_Icc (by omega))).1
          have hhstar : 0 ≤ halfModifiedStep (timeStep 1 M) := by
            rw [halfModifiedStep_apply, timeStep_apply]; positivity
          have hprod : 0 ≤ halfModifiedStep (timeStep 1 M) *
              (exactDiscreteR M (m' + 1) * exactGamma (meshPoint 1 M (m' + 1))) :=
            mul_nonneg hhstar (mul_nonneg (zero_le_one.trans hm_lb) (by linarith))
          linarith
        refine ⟨hm_lb.trans hstep, fun j hj ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · exact hm_mono j hjlt
        · exact hstep
  refine ⟨fun k hk ↦ (hmono_and_lb M le_rfl).2 k hk,
    fun k hk ↦ ⟨(hmono_and_lb k hk).1, hle_exact k hk⟩⟩

/-- CFL small-step condition along `exactDiscreteR M` at every step `1 ≤ n < M` (`M ≥ 2`). -/
theorem exactDiscreteR_cfl_lt_two {M : ℕ} (hM : 2 ≤ M) {n : ℕ} (hn1 : 1 ≤ n) (hnM : n < M) :
    halfModifiedStep (timeStep 1 M) *
      |2 * (exactDiscreteR M n * exactGamma (meshPoint 1 M n)) -
        exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1))| /
      |exactDiscreteR M (n + 1)| < 2 := by
  obtain ⟨hmono, hbounds⟩ := exactDiscreteR_bounds hM
  have hRn_mono : exactDiscreteR M n ≤ exactDiscreteR M (n + 1) := hmono n hnM
  have hRn_prev : exactDiscreteR M (n - 1) ≤ exactDiscreteR M n := by
    have h := hmono (n - 1) (by omega)
    simpa [Nat.sub_add_cancel hn1] using h
  have hRnext_pos : 0 < exactDiscreteR M (n + 1) := by
    linarith [(hbounds (n + 1) (by omega)).1]
  have hRn_nn : 0 ≤ exactDiscreteR M n := by linarith [(hbounds n (by omega)).1]
  have hRprev_nn : 0 ≤ exactDiscreteR M (n - 1) := by linarith [(hbounds (n - 1) (by omega)).1]
  have hg1 := exactGamma_bounds (meshPoint 1 M n) (meshPoint_unit_mem_Icc (by omega))
  have hg0 := exactGamma_bounds (meshPoint 1 M (n - 1)) (meshPoint_unit_mem_Icc (by omega))
  have hv1_ub : 0 ≤ exactDiscreteR M n * exactGamma (meshPoint 1 M n) ∧
      exactDiscreteR M n * exactGamma (meshPoint 1 M n) ≤ exactDiscreteR M (n + 1) / 3 := by
    refine ⟨mul_nonneg hRn_nn (by linarith [hg1.1]), ?_⟩
    nlinarith [hg1.2, hRn_mono]
  have hv0_ub : 0 ≤ exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1)) ∧
      exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1)) ≤
        exactDiscreteR M (n + 1) / 3 := by
    refine ⟨mul_nonneg hRprev_nn (by linarith [hg0.1]), ?_⟩
    nlinarith [hg0.2, hRn_prev, hRn_mono]
  have habs_diff : |2 * (exactDiscreteR M n * exactGamma (meshPoint 1 M n)) -
      exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1))| ≤
      exactDiscreteR M (n + 1) := by
    rw [abs_le]
    refine ⟨by linarith [hv1_ub.1, hv0_ub.2], by linarith [hv1_ub.2, hv0_ub.1]⟩
  rw [abs_of_pos hRnext_pos]
  have hMinv : 1 / (M : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)
  have hhstar_le : halfModifiedStep (timeStep 1 M) ≤ 1 / 3 := by
    rw [halfModifiedStep_apply, timeStep_apply]
    linarith
  have hhstar_nn : 0 ≤ halfModifiedStep (timeStep 1 M) := by
    rw [halfModifiedStep_apply, timeStep_apply]; positivity
  calc halfModifiedStep (timeStep 1 M) *
        |2 * (exactDiscreteR M n * exactGamma (meshPoint 1 M n)) -
          exactDiscreteR M (n - 1) * exactGamma (meshPoint 1 M (n - 1))| /
        exactDiscreteR M (n + 1)
      ≤ halfModifiedStep (timeStep 1 M) * exactDiscreteR M (n + 1) / exactDiscreteR M (n + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_diff hhstar_nn) hRnext_pos.le
    _ = halfModifiedStep (timeStep 1 M) := mul_div_cancel_right₀ _ hRnext_pos.ne'
    _ ≤ 1 / 3 := hhstar_le
    _ < 2 := by norm_num

/-- Linear global error lower bound `1 / (120 * M) ≤ |exactDiscreteR M M - exactR 1|`
at `t = 1` for all `M ≥ 2`. -/
theorem discrete_error_lower_bound {M : ℕ} (hM : 2 ≤ M) :
    1 / (120 * (M : ℝ)) ≤ |exactDiscreteR M M - exactR 1| := by
  obtain ⟨hd_lb, hd_le⟩ := exactDiscreteR_error_induction hM M (by omega) le_rfl
  have hMpos : (0 : ℝ) < M := by positivity
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have htM : meshPoint 1 M M = 1 := by
    rw [meshPoint_apply, mul_one_div, div_self hMpos.ne']
  have heM : ((M : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 ≤ exactR 1 - exactDiscreteR M M := by
    have h := hd_lb.trans hd_le
    dsimp only at h
    rwa [htM] at h
  have hfrac : 1 / (120 * (M : ℝ)) ≤ ((M : ℝ) - 1) * (timeStep 1 M) ^ 2 / 60 := by
    rw [timeStep_apply]
    have hstep : 1 / (120 * (M : ℝ)) = 1 * (1 / (M : ℝ)) / 120 := by field_simp [hMpos.ne']
    have hcalc : ((M : ℝ) - 1) * (1 / M) ^ 2 / 60 =
        (2 * ((M : ℝ) - 1) / M) * (1 / M) / 120 := by
      field_simp [hMpos.ne']; ring
    have h2m : 1 ≤ 2 * ((M : ℝ) - 1) / M := (one_le_div hMpos).mpr (by linarith)
    nlinarith [div_nonneg one_pos.le hMpos.le]
  exact (hfrac.trans heM).trans (by rw [abs_sub_comm]; exact le_abs_self _)

end ConcreteDiscreteTrajectory

end Papers.arxiv_2203_16453
