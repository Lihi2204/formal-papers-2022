module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02329.InverseOptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Box-Constrained Inverse Optimal Control and Log-Barrier Smoothing (Section 5.3)

Formalizes box-constrained discrete-time LTI Inverse Optimal Control non-smoothness/non-convexity
and log-barrier smoothing (Section 5.3, lines 37 & 87) of
Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`), building on
`Papers.arxiv_2205_02329.InverseOptimalControl`:

1. **Box-constrained LTI IOC non-smoothness & non-convexity**: 1-step witness
   `nonconvex_boxConstrained_ioc_witness` showing `uStar(p) = max (-1) (min 1 (p / 2))` is the
   unique box-constrained minimizer on `boxControlSet 1`, fails `DifferentiableAt ℝ` (and
   `ContDiffAt ℝ 2`) at `p = 2`, and induces a non-convex upper loss `p ↦ 2 * (uStar p) ^ 2`.
2. **Log-barrier smoothed box-constrained IOC**: `logBarrierBoxIOCObj`, proved `ContDiffOn ℝ ⊤`
   (`contDiffOn_logBarrierBoxIOCObj`) and `StrictConvexOn ℝ` (`strictConvexOn_logBarrierBoxIOCObj`)
   on the strict interior `{U | ∀ t i, |U t i| < u_lim}` for `α > 0`.
3. **Joint 2-step double-integrator witness**: `logBarrierBoxIOCObj_fin2_witness` instantiating
   `logBarrierBoxIOCObj` on `N = 2`, `XIdx = Fin 2`, `UIdx = Fin 1` (`A = !![1, 1; 0, 1]`,
   `B = !![0; 1]`) and simultaneously verifying `Q.PosSemidef`, `R.PosDef`, `α > 0`, strict
   interior feasibility, `ContDiffOn ℝ ⊤`, and `StrictConvexOn ℝ`.

## Main declarations

- `Papers.arxiv_2205_02329.nonconvex_boxConstrained_ioc_witness`
- `Papers.arxiv_2205_02329.logBarrierBoxIOCObj`,
  `Papers.arxiv_2205_02329.logBarrierBoxIOCObj_def`
- `Papers.arxiv_2205_02329.contDiffOn_logBarrierBoxIOCObj`,
  `Papers.arxiv_2205_02329.strictConvexOn_logBarrierBoxIOCObj`
- `Papers.arxiv_2205_02329.logBarrierBoxIOCObj_fin2_witness`

## Source correspondence

Corresponds to `sections/experiments.tex` (Section 5.3, lines
37–51 & 87).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix ContDiff

/-! ### 1. Box-Constrained LTI IOC Non-Smoothness & Non-Convexity Witness -/

section BoxConstrainedWitness

/-- **Section 5.3 (`experiments.tex:37, 87`)**: 1-step (`N = 1`, `XIdx = UIdx = Fin 1`, `A = 0`,
`B = 1`, `x₀ = 0`, `Q = 1`, `R = 1`, `u_lim = 1`, `X_e = 0`, `U_e = 0`, `X_ref = 0`)
box-constrained LTI IOC witness where `uStar(p) = max (-1) (min 1 (p / 2))` is the unique global
minimizer on `boxControlSet 1`, fails `DifferentiableAt ℝ` (and `ContDiffAt ℝ 2`) at `p = 2`, and
makes `p ↦ 2 * (uStar p) ^ 2` non-convex on `ℝ`. -/
theorem nonconvex_boxConstrained_ioc_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : Fin 1 → ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X_e : Fin 2 → (Fin 1 → ℝ) := 0
    let U_e : Fin 1 → (Fin 1 → ℝ) := 0
    let X_ref : Fin 1 → (Fin 1 → ℝ) := 0
    let U_ref : ℝ → (Fin 1 → (Fin 1 → ℝ)) := fun p _ _ ↦ p
    let uStar : ℝ → ℝ := fun p ↦ max (-1) (min 1 (p / 2))
    let UStar : ℝ → (Fin 1 → (Fin 1 → ℝ)) := fun p _ _ ↦ uStar p
    let upperObj : ℝ → ℝ := fun p ↦
      ∑ t : Fin 2, ∑ i : Fin 1,
        (X_e t i - ltiRollout A B x₀ (UStar p) t i) ^ 2 +
      ∑ t : Fin 1, ∑ j : Fin 1,
        (U_e t j - UStar p t j) ^ 2
    (∀ p, UStar p ∈ boxControlSet (1 : ℝ)) ∧
    (∀ p, ∀ U ∈ boxControlSet (1 : ℝ), U ≠ UStar p →
      ltiIOCLowerObj A B x₀ Q R (UStar p) X_ref (U_ref p) <
        ltiIOCLowerObj A B x₀ Q R U X_ref (U_ref p)) ∧
    ¬ DifferentiableAt ℝ uStar 2 ∧
    ¬ ContDiffAt ℝ 2 uStar 2 ∧
    upperObj = (fun p ↦ 2 * (uStar p) ^ 2) ∧
    ¬ ConvexOn ℝ Set.univ upperObj := by
  intro A B x₀ Q R X_e U_e X_ref U_ref uStar UStar upperObj
  have hmem : ∀ p, UStar p ∈ boxControlSet (1 : ℝ) := fun p ↦ by
    rw [mem_boxControlSet_iff]
    intro t i
    simp only [UStar, uStar, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hobj_eval : ∀ (p : ℝ) (U : Fin 1 → (Fin 1 → ℝ)),
      ltiIOCLowerObj A B x₀ Q R U X_ref (U_ref p) =
        (U 0 0) ^ 2 + (U 0 0 - p) ^ 2 := fun p U ↦ by
    simp [ltiIOCLowerObj_def, A, B, x₀, Q, R, X_ref, U_ref, ltiRollout_succ,
      ltiStateStep_def, dotProduct, sq]
  have hmin : ∀ p, ∀ U ∈ boxControlSet (1 : ℝ), U ≠ UStar p →
      ltiIOCLowerObj A B x₀ Q R (UStar p) X_ref (U_ref p) <
        ltiIOCLowerObj A B x₀ Q R U X_ref (U_ref p) := by
    intro p U hU hne
    rw [hobj_eval, hobj_eval]
    have hu_bounds : -1 ≤ U 0 0 ∧ U 0 0 ≤ 1 :=
      abs_le.mp ((mem_boxControlSet_iff 1 U).mp hU 0 0)
    have hu_ne : U 0 0 ≠ uStar p := fun h ↦ hne (by ext t i; fin_cases t; fin_cases i; exact h)
    have hsq : (uStar p - p / 2) ^ 2 < (U 0 0 - p / 2) ^ 2 := by
      by_cases hp1 : p / 2 < -1
      · have hstar : uStar p = -1 := by
          simp [uStar, min_eq_right (by linarith : p / 2 ≤ 1), le_of_lt hp1]
        rw [hstar] at hu_ne ⊢
        have hlt : -1 < U 0 0 := lt_of_le_of_ne hu_bounds.1 (Ne.symm hu_ne)
        nlinarith
      · push Not at hp1
        by_cases hp2 : p / 2 ≤ 1
        · have hstar : uStar p = p / 2 := by simp [uStar, min_eq_right hp2, hp1]
          rw [hstar] at hu_ne ⊢
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)
        · push Not at hp2
          have hstar : uStar p = 1 := by simp [uStar, min_eq_left (le_of_lt hp2)]
          rw [hstar] at hu_ne ⊢
          have hlt : U 0 0 < 1 := lt_of_le_of_ne hu_bounds.2 hu_ne
          nlinarith
    change (uStar p) ^ 2 + (uStar p - p) ^ 2 < (U 0 0) ^ 2 + (U 0 0 - p) ^ 2
    linarith
  have hnot_diff : ¬ DifferentiableAt ℝ uStar 2 := by
    intro hdiff
    have hd : HasDerivAt uStar (deriv uStar 2) 2 := hdiff.hasDerivAt
    have hright : Tendsto (fun n : ℕ ↦
        ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ * (uStar (2 + 1 / ((n : ℝ) + 1)) - uStar 2))
        atTop (𝓝 (deriv uStar 2)) := by
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun n ↦ div_ne_zero one_ne_zero (by positivity)⟩
      simpa only [Function.comp_def, smul_eq_mul] using hd.tendsto_slope_zero.comp hseq
    have hright_val : (fun n : ℕ ↦
        ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ * (uStar (2 + 1 / ((n : ℝ) + 1)) - uStar 2)) =
        fun _ ↦ (0 : ℝ) := by
      funext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 + 1 / ((n : ℝ) + 1)) / 2 := by linarith
      have hn : uStar (2 + 1 / ((n : ℝ) + 1)) = 1 := by
        simp only [uStar, min_eq_left hge1]; norm_num
      have h2 : uStar 2 = 1 := by norm_num [uStar]
      rw [hn, h2, sub_self, mul_zero]
    rw [hright_val] at hright
    have hd0 : deriv uStar 2 = 0 := tendsto_nhds_unique hright tendsto_const_nhds
    have hleft : Tendsto (fun n : ℕ ↦
        (-((1 : ℝ) / ((n : ℝ) + 1)))⁻¹ * (uStar (2 + -((1 : ℝ) / ((n : ℝ) + 1))) - uStar 2))
        atTop (𝓝 (deriv uStar 2)) := by
      have hseq : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have h0 : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (-(0 : ℝ))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.neg
        rw [neg_zero] at h0
        exact ⟨h0, Filter.Eventually.of_forall fun n ↦
          neg_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity))⟩
      simpa only [Function.comp_def, smul_eq_mul] using hd.tendsto_slope_zero.comp hseq
    have hleft_val : ∀ n : ℕ,
        (-((1 : ℝ) / ((n : ℝ) + 1)))⁻¹ * (uStar (2 + -((1 : ℝ) / ((n : ℝ) + 1))) - uStar 2) =
          1 / 2 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by positivity)
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmid_lo : (-1 : ℝ) ≤ (2 + -((1 : ℝ) / ((n : ℝ) + 1))) / 2 := by linarith
      have hmid_hi : (2 + -((1 : ℝ) / ((n : ℝ) + 1))) / 2 ≤ 1 := by linarith
      have hn : uStar (2 + -((1 : ℝ) / ((n : ℝ) + 1))) =
          (2 + -((1 : ℝ) / ((n : ℝ) + 1))) / 2 := by
        simp only [uStar, min_eq_right hmid_hi, max_eq_right hmid_lo]
      have h2 : uStar 2 = 1 := by norm_num [uStar]
      have hne0 : (-((1 : ℝ) / ((n : ℝ) + 1))) ≠ 0 := by linarith
      rw [hn, h2]; field_simp; ring
    simp_rw [hleft_val] at hleft
    have hd_half : deriv uStar 2 = 1 / 2 := tendsto_nhds_unique hleft tendsto_const_nhds
    linarith
  have hnot_c2 : ¬ ContDiffAt ℝ 2 uStar 2 := fun hc ↦
    hnot_diff (hc.differentiableAt (by norm_num))
  have hupper_eq : upperObj = fun p ↦ 2 * (uStar p) ^ 2 := by
    funext p
    have h1 : ltiRollout A B x₀ (UStar p) (1 : Fin 2) 0 = uStar p := by
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, ltiRollout_succ]
      simp [Fin.castSucc, ltiRollout_zero, ltiStateStep_apply, A, B, x₀, UStar]
    simp only [upperObj, Fin.sum_univ_two, Fin.sum_univ_one, ltiRollout_zero, h1,
      A, B, x₀, X_e, U_e, UStar, Pi.zero_apply, zero_sub, neg_sq]
    ring
  have hnonconv : ¬ ConvexOn ℝ Set.univ upperObj := by
    rw [hupper_eq]
    intro hconv
    have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [uStar, smul_eq_mul] at h
    norm_num at h
  exact ⟨hmem, hmin, hnot_diff, hnot_c2, hupper_eq, hnonconv⟩

end BoxConstrainedWitness

/-! ### 2. Log-Barrier Smoothed Box-Constrained IOC (Section 5.3) -/

section LogBarrierIOC

variable {N : ℕ} {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]

/-- **Section 5.3 (`experiments.tex:87`)**: log-barrier smoothed lower-level objective for
box-constrained discrete-time LTI IOC with refinement constant `α > 0`. -/
noncomputable def logBarrierBoxIOCObj (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (α u_lim : ℝ) (U : Fin N → (UIdx → ℝ))
    (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) : ℝ :=
  ltiIOCLowerObj A B x₀ Q R U X_ref U_ref +
    ∑ t : Fin N, ∑ i : UIdx,
      (logBarrier α (U t i - u_lim) + logBarrier α (-U t i - u_lim))

/-- Definitional expansion of `Papers.arxiv_2205_02329.logBarrierBoxIOCObj`. -/
theorem logBarrierBoxIOCObj_def (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (α u_lim : ℝ) (U : Fin N → (UIdx → ℝ))
    (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    logBarrierBoxIOCObj A B x₀ Q R α u_lim U X_ref U_ref =
      ltiIOCLowerObj A B x₀ Q R U X_ref U_ref +
        ∑ t : Fin N, ∑ i : UIdx,
          (logBarrier α (U t i - u_lim) + logBarrier α (-U t i - u_lim)) := by rfl

private lemma contDiff_ltiRollout (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (t : Fin (N + 1)) :
    ContDiff ℝ ⊤ (fun U : Fin N → (UIdx → ℝ) ↦ ltiRollout A B x₀ U t) := by
  induction t using Fin.induction with
  | zero => simpa only [ltiRollout_zero] using contDiff_const
  | succ t ih =>
    rw [contDiff_pi]; intro i
    simp only [ltiRollout_succ, ltiStateStep_apply, Matrix.mulVec, dotProduct]
    refine (ContDiff.sum fun j _ ↦ contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) j : (XIdx → ℝ) →L[ℝ] ℝ).contDiff.comp ih)).add
      (ContDiff.sum fun k _ ↦ contDiff_const.mul
        (((ContinuousLinearMap.proj (R := ℝ) k : (UIdx → ℝ) →L[ℝ] ℝ).contDiff).comp
          (ContinuousLinearMap.proj (R := ℝ) t : (Fin N → (UIdx → ℝ)) →L[ℝ] (UIdx → ℝ)).contDiff))

/-- **Section 5.3 (`experiments.tex:87`)**: for `α > 0`, `logBarrierBoxIOCObj` is `C^∞`
(`ContDiffOn ℝ ⊤`) on the strict box interior `{U | ∀ t i, |U t i| < u_lim}`. -/
theorem contDiffOn_logBarrierBoxIOCObj (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    {α : ℝ} (hα : 0 < α) (u_lim : ℝ)
    (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    ContDiffOn ℝ ⊤
      (fun U : Fin N → (UIdx → ℝ) ↦ logBarrierBoxIOCObj A B x₀ Q R α u_lim U X_ref U_ref)
      {U | ∀ t i, |U t i| < u_lim} := by
  have hlower : ContDiff ℝ ⊤
      (fun U : Fin N → (UIdx → ℝ) ↦ ltiIOCLowerObj A B x₀ Q R U X_ref U_ref) := by
    simp_rw [ltiIOCLowerObj_def]
    refine ContDiff.sum fun t _ ↦ ContDiff.add ?_ ?_
    · refine ContDiff.sum fun i _ ↦ ?_
      have hd : ContDiff ℝ ⊤ (fun U : Fin N → (UIdx → ℝ) ↦
          ltiRollout A B x₀ U t.succ i - X_ref t i) :=
        ((ContinuousLinearMap.proj (R := ℝ) i : (XIdx → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_ltiRollout A B x₀ t.succ)).sub contDiff_const
      exact hd.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
        (((ContinuousLinearMap.proj (R := ℝ) j : (XIdx → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_ltiRollout A B x₀ t.succ)).sub contDiff_const))
    · refine ContDiff.sum fun i _ ↦ ?_
      have hcoord : ContDiff ℝ ⊤ (fun U : Fin N → (UIdx → ℝ) ↦ U t i) :=
        (ContinuousLinearMap.proj (R := ℝ) i : (UIdx → ℝ) →L[ℝ] ℝ).contDiff.comp
          (ContinuousLinearMap.proj (R := ℝ) t : (Fin N → (UIdx → ℝ)) →L[ℝ] (UIdx → ℝ)).contDiff
      exact (hcoord.sub contDiff_const).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul
          (((ContinuousLinearMap.proj (R := ℝ) j : (UIdx → ℝ) →L[ℝ] ℝ).contDiff.comp
            (ContinuousLinearMap.proj (R := ℝ) t :
              (Fin N → (UIdx → ℝ)) →L[ℝ] (UIdx → ℝ)).contDiff).sub contDiff_const))
  have hbar : ContDiffOn ℝ ⊤ (fun U : Fin N → (UIdx → ℝ) ↦
      ∑ t : Fin N, ∑ i : UIdx,
        (logBarrier α (U t i - u_lim) + logBarrier α (-U t i - u_lim)))
      {U | ∀ t i, |U t i| < u_lim} := by
    refine ContDiffOn.sum fun t _ ↦ ContDiffOn.sum fun i _ ↦ ?_
    have hcoord : ContDiff ℝ ⊤ (fun U : Fin N → (UIdx → ℝ) ↦ U t i) :=
      (ContinuousLinearMap.proj (R := ℝ) i : (UIdx → ℝ) →L[ℝ] ℝ).contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) t : (Fin N → (UIdx → ℝ)) →L[ℝ] (UIdx → ℝ)).contDiff
    refine ContDiffOn.add ?_ ?_
    · exact (contDiffOn_logBarrier hα).comp (hcoord.sub contDiff_const).contDiffOn
        fun U hU ↦ sub_neg.mpr (abs_lt.mp (hU t i)).2
    · exact (contDiffOn_logBarrier hα).comp (hcoord.neg.sub contDiff_const).contDiffOn
        fun U hU ↦ by have h1 := (abs_lt.mp (hU t i)).1; change -U t i - u_lim < 0; linarith
  simp_rw [logBarrierBoxIOCObj_def]
  exact hlower.contDiffOn.add hbar

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hS
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma quad_convex_identity {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M)
    {a b : ℝ} (hab : a + b = 1) (w₁ w₂ : ι → ℝ) :
    dotProduct (a • w₁ + b • w₂) (M *ᵥ (a • w₁ + b • w₂)) +
      a * b * dotProduct (w₁ - w₂) (M *ᵥ (w₁ - w₂)) =
    a * dotProduct w₁ (M *ᵥ w₁) + b * dotProduct w₂ (M *ᵥ w₂) := by
  have hcross : dotProduct w₂ (M *ᵥ w₁) = dotProduct w₁ (M *ᵥ w₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  have ha_sub : a ^ 2 - a = -(a * b) := by
    have : a = 1 - b := by linarith
    rw [this]; ring
  have hb_sub : b ^ 2 - b = -(a * b) := by
    have : b = 1 - a := by linarith
    rw [this]; ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hcross]
  linear_combination (dotProduct w₁ (M *ᵥ w₁)) * ha_sub + (dotProduct w₂ (M *ᵥ w₂)) * hb_sub

/-- **Section 5.3**: when `Q.PosSemidef`, `R.PosDef`, and `α > 0`, `logBarrierBoxIOCObj` is
strictly convex (`StrictConvexOn ℝ`) on the strict box interior `{U | ∀ t i, |U t i| < u_lim}`. -/
theorem strictConvexOn_logBarrierBoxIOCObj
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.PosSemidef)
    {R : Matrix UIdx UIdx ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) (u_lim : ℝ)
    (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    StrictConvexOn ℝ {U | ∀ t i, |U t i| < u_lim}
      (fun U : Fin N → (UIdx → ℝ) ↦ logBarrierBoxIOCObj A B x₀ Q R α u_lim U X_ref U_ref) := by
  classical
  let S : Set (Fin N → (UIdx → ℝ)) := {U | ∀ t i, |U t i| < u_lim}
  have hS_conv : Convex ℝ S := by
    intro U hU V hV a b ha hb hab t i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; simpa using hV t i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc |a * U t i + b * V t i|
          ≤ |a * U t i| + |b * V t i| := abs_add_le _ _
        _ = a * |U t i| + b * |V t i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * u_lim + b * u_lim := by
            have h1 := mul_lt_mul_of_pos_left (hU t i) ha_pos
            have h2 := mul_le_mul_of_nonneg_left (le_of_lt (hV t i)) hb
            linarith
        _ = u_lim := by linear_combination u_lim * hab
  have hlower_sc : StrictConvexOn ℝ S
      (fun U : Fin N → (UIdx → ℝ) ↦ ltiIOCLowerObj A B x₀ Q R U X_ref U_ref) := by
    refine ⟨hS_conv, fun U _ V _ hUV a b ha hb hab ↦ ?_⟩
    have hQ_symm : Qᵀ = Q := by
      ext i j
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian.eq i) j
    have hR_symm : Rᵀ = R := by
      ext i j
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR.isHermitian.eq i) j
    have hroll_aff : ∀ t : Fin N,
        ltiRollout A B x₀ (a • U + b • V) t.succ - X_ref t =
          a • (ltiRollout A B x₀ U t.succ - X_ref t) +
            b • (ltiRollout A B x₀ V t.succ - X_ref t) := fun t ↦ by
      ext i
      simp only [ltiRollout_eq_zeroInput_add_linear, ltiForcedRollout_add,
        ltiForcedRollout_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(ltiZeroInputRollout A x₀ t.succ i - X_ref t i) * hab
    have hctrl_aff : ∀ t : Fin N,
        (a • U + b • V) t - U_ref t =
          a • (U t - U_ref t) + b • (V t - U_ref t) := fun t ↦ by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination U_ref t i * hab
    have hterm_le : ∀ t : Fin N,
        dotProduct (ltiRollout A B x₀ (a • U + b • V) t.succ - X_ref t)
            (Q *ᵥ (ltiRollout A B x₀ (a • U + b • V) t.succ - X_ref t)) +
          dotProduct ((a • U + b • V) t - U_ref t)
            (R *ᵥ ((a • U + b • V) t - U_ref t)) ≤
        a * (dotProduct (ltiRollout A B x₀ U t.succ - X_ref t)
            (Q *ᵥ (ltiRollout A B x₀ U t.succ - X_ref t)) +
          dotProduct (U t - U_ref t) (R *ᵥ (U t - U_ref t))) +
        b * (dotProduct (ltiRollout A B x₀ V t.succ - X_ref t)
            (Q *ᵥ (ltiRollout A B x₀ V t.succ - X_ref t)) +
          dotProduct (V t - U_ref t) (R *ᵥ (V t - U_ref t))) := fun t ↦ by
      rw [hroll_aff t, hctrl_aff t]
      have hq_id := quad_convex_identity hQ_symm hab (ltiRollout A B x₀ U t.succ - X_ref t)
        (ltiRollout A B x₀ V t.succ - X_ref t)
      have hr_id := quad_convex_identity hR_symm hab (U t - U_ref t) (V t - U_ref t)
      have hq_nn : 0 ≤ dotProduct
          ((ltiRollout A B x₀ U t.succ - X_ref t) - (ltiRollout A B x₀ V t.succ - X_ref t))
          (Q *ᵥ ((ltiRollout A B x₀ U t.succ - X_ref t) -
            (ltiRollout A B x₀ V t.succ - X_ref t))) := by
        simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
      have hr_nn : 0 ≤ dotProduct ((U t - U_ref t) - (V t - U_ref t))
          (R *ᵥ ((U t - U_ref t) - (V t - U_ref t))) := by
        simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
      have hab_pos : 0 < a * b := mul_pos ha hb
      nlinarith
    have hex : ∃ t₀ : Fin N, U t₀ ≠ V t₀ := by
      by_contra h
      push Not at h
      exact hUV (funext h)
    rcases hex with ⟨t₀, ht₀⟩
    have hterm_lt :
        dotProduct (ltiRollout A B x₀ (a • U + b • V) t₀.succ - X_ref t₀)
            (Q *ᵥ (ltiRollout A B x₀ (a • U + b • V) t₀.succ - X_ref t₀)) +
          dotProduct ((a • U + b • V) t₀ - U_ref t₀)
            (R *ᵥ ((a • U + b • V) t₀ - U_ref t₀)) <
        a * (dotProduct (ltiRollout A B x₀ U t₀.succ - X_ref t₀)
            (Q *ᵥ (ltiRollout A B x₀ U t₀.succ - X_ref t₀)) +
          dotProduct (U t₀ - U_ref t₀) (R *ᵥ (U t₀ - U_ref t₀))) +
        b * (dotProduct (ltiRollout A B x₀ V t₀.succ - X_ref t₀)
            (Q *ᵥ (ltiRollout A B x₀ V t₀.succ - X_ref t₀)) +
          dotProduct (V t₀ - U_ref t₀) (R *ᵥ (V t₀ - U_ref t₀))) := by
      rw [hroll_aff t₀, hctrl_aff t₀]
      have hq_id := quad_convex_identity hQ_symm hab (ltiRollout A B x₀ U t₀.succ - X_ref t₀)
        (ltiRollout A B x₀ V t₀.succ - X_ref t₀)
      have hr_id := quad_convex_identity hR_symm hab (U t₀ - U_ref t₀) (V t₀ - U_ref t₀)
      have hq_nn : 0 ≤ dotProduct
          ((ltiRollout A B x₀ U t₀.succ - X_ref t₀) -
            (ltiRollout A B x₀ V t₀.succ - X_ref t₀))
          (Q *ᵥ ((ltiRollout A B x₀ U t₀.succ - X_ref t₀) -
            (ltiRollout A B x₀ V t₀.succ - X_ref t₀))) := by
        simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
      have hdiff_ne : (U t₀ - U_ref t₀) - (V t₀ - U_ref t₀) ≠ 0 := by
        simpa [sub_sub_sub_cancel_right] using sub_ne_zero.mpr ht₀
      have hr_pos : 0 < dotProduct ((U t₀ - U_ref t₀) - (V t₀ - U_ref t₀))
          (R *ᵥ ((U t₀ - U_ref t₀) - (V t₀ - U_ref t₀))) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hdiff_ne
      have hab_pos : 0 < a * b := mul_pos ha hb
      nlinarith
    simp only [ltiIOCLowerObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun t _ ↦ hterm_le t) ⟨t₀, Finset.mem_univ t₀, hterm_lt⟩
  have hbar_conv : ConvexOn ℝ S (fun U : Fin N → (UIdx → ℝ) ↦
      ∑ t : Fin N, ∑ i : UIdx,
        (logBarrier α (U t i - u_lim) + logBarrier α (-U t i - u_lim))) := by
    refine convexOn_finset_sum hS_conv Finset.univ _ fun t _ ↦
      convexOn_finset_sum hS_conv Finset.univ _ fun i _ ↦ ConvexOn.add ?_ ?_
    · refine ⟨hS_conv, fun U hU V hV a b ha hb hab ↦ ?_⟩
      dsimp only
      have hc := (strictConvexOn_logBarrier hα).convexOn.2
        (sub_neg.mpr (abs_lt.mp (hU t i)).2) (sub_neg.mpr (abs_lt.mp (hV t i)).2) ha hb hab
      have harg : (a • U + b • V) t i - u_lim =
          a • (U t i - u_lim) + b • (V t i - u_lim) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination u_lim * hab
      rwa [harg]
    · refine ⟨hS_conv, fun U hU V hV a b ha hb hab ↦ ?_⟩
      dsimp only
      have hU' : -U t i - u_lim < 0 := by have := (abs_lt.mp (hU t i)).1; linarith
      have hV' : -V t i - u_lim < 0 := by have := (abs_lt.mp (hV t i)).1; linarith
      have hc := (strictConvexOn_logBarrier hα).convexOn.2 hU' hV' ha hb hab
      have harg : -(a • U + b • V) t i - u_lim =
          a • (-U t i - u_lim) + b • (-V t i - u_lim) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination u_lim * hab
      rwa [harg]
  simp_rw [logBarrierBoxIOCObj_def]
  exact hlower_sc.add_convexOn hbar_conv

/-- **Section 5.3 (`experiments.tex:87`)**: concrete nontrivial 2-step (`N = 2`, `XIdx = Fin 2`,
`UIdx = Fin 1`) double-integrator witness for `logBarrierBoxIOCObj` with `A = !![1, 1; 0, 1]`,
`B = !![0; 1]`, `x₀ = 0`, `Q = 1`, `R = 1`, `α = 10`, `u_lim = 1`, `X_ref = 0`, `U_ref = 0`,
`U₀ = 0`, simultaneously verifying `Q.PosSemidef`, `R.PosDef`, `(0 : ℝ) < 10`, strict box interior
membership, `ContDiffOn ℝ ⊤`, and `StrictConvexOn ℝ`. -/
theorem logBarrierBoxIOCObj_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let x₀ : Fin 2 → ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 10
    let u_lim : ℝ := 1
    let X_ref : Fin 2 → (Fin 2 → ℝ) := 0
    let U_ref : Fin 2 → (Fin 1 → ℝ) := 0
    let U₀ : Fin 2 → (Fin 1 → ℝ) := 0
    Q.PosSemidef ∧
    R.PosDef ∧
    (0 : ℝ) < 10 ∧
    U₀ ∈ {U : Fin 2 → (Fin 1 → ℝ) | ∀ t i, |U t i| < 1} ∧
    ContDiffOn ℝ ⊤
      (fun U : Fin 2 → (Fin 1 → ℝ) ↦ logBarrierBoxIOCObj A B x₀ Q R α u_lim U X_ref U_ref)
      {U | ∀ t i, |U t i| < u_lim} ∧
    StrictConvexOn ℝ {U | ∀ t i, |U t i| < u_lim}
      (fun U : Fin 2 → (Fin 1 → ℝ) ↦
        logBarrierBoxIOCObj A B x₀ Q R α u_lim U X_ref U_ref) := by
  intro A B x₀ Q R α u_lim X_ref U_ref U₀
  have hQ : Q.PosSemidef := by
    dsimp only [Q]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x ↦ by
      simp only [star_trivial, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hR : R.PosDef := by
    dsimp only [R]
    exact Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ by
      simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
      exact mul_self_pos.mpr hx0
  have hα : (0 : ℝ) < α := by norm_num [α]
  have hU₀ : U₀ ∈ {U : Fin 2 → (Fin 1 → ℝ) | ∀ t i, |U t i| < 1} := fun t i ↦ by
    norm_num [U₀]
  exact ⟨hQ, hR, hα, hU₀,
    contDiffOn_logBarrierBoxIOCObj A B x₀ Q R hα u_lim X_ref U_ref,
    strictConvexOn_logBarrierBoxIOCObj A B x₀ hQ hR hα u_lim X_ref U_ref⟩

end LogBarrierIOC

end Papers.arxiv_2205_02329
