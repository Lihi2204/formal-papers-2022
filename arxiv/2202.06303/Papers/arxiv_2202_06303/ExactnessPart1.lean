module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_06303.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2202_06303.Convexity

/-!
# Global Convexity and Hyperbolic Relaxation Exactness (Part 1)

Formalization of global convexity of the relaxed energy-efficient train control (EETC) formulations
(concluding Subsection 2.3) together with flat-start first-segment mechanics and Part 1 of the
relaxation exactness proof (Section 3 and Subsection 3.1) from Shaofeng Lu, Minling Feng, and
Kunpeng Wu, *On the Exactness of an Energy-efficient Train Control model based on Convex
Optimization* (`arXiv:2202.06303v1`, lines 295–484).

## Main declarations

* **Global convexity of the relaxed EETC formulations**:
  `Papers.arxiv_2202_06303.convex_setOf_isRelaxedFeasible`,
  `Papers.arxiv_2202_06303.convex_setOf_isFullRelaxedFeasible`,
  `Papers.arxiv_2202_06303.convexOn_relaxedObjective`,
  `Papers.arxiv_2202_06303.convexOn_fullRelaxedObjective`.
* **Flat-start first-segment mechanics**:
  `Papers.arxiv_2202_06303.firstSegWork_eq_of_flatStart`,
  `Papers.arxiv_2202_06303.firstSegWork_pos_of_flatStart`,
  `Papers.arxiv_2202_06303.firstSegForce_pos_of_flatStart`.
* **Part 1 backward recurrence steps, calculus, and monotonicity**:
  `Papers.arxiv_2202_06303.part1InitBetaVar`, `Papers.arxiv_2202_06303.part1VelStep`,
  `Papers.arxiv_2202_06303.part1BetaStep`, `Papers.arxiv_2202_06303.part1AlphaStep`,
  `Papers.arxiv_2202_06303.hasDerivAt_part1VelStep`,
  `Papers.arxiv_2202_06303.strictMonoOn_part1VelStep`,
  `Papers.arxiv_2202_06303.hasDerivAt_part1AlphaStep`,
  `Papers.arxiv_2202_06303.strictMonoOn_part1AlphaStep`,
  `Papers.arxiv_2202_06303.part1BetaChain`, `Papers.arxiv_2202_06303.part1VelChain`,
  `Papers.arxiv_2202_06303.part1AlphaChain`, `Papers.arxiv_2202_06303.part1AlphaSum`,
  `Papers.arxiv_2202_06303.part1PerturbTraj`,
  `Papers.arxiv_2202_06303.exists_part1_strict_descent`.
* **Sharp Part 1 hyperbolic exactness theorems**:
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_zero_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_zero_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_isFullRelaxedOptimal`.
* **Steep-downhill power-boundary saturation counterexample**:
  `Papers.arxiv_2202_06303.part1CounterParams`,
  `Papers.arxiv_2202_06303.part1CounterParams_isPhysical`,
  `Papers.arxiv_2202_06303.part1CounterParams_flatStart`,
  `Papers.arxiv_2202_06303.part1CounterRelaxedWitness`,
  `Papers.arxiv_2202_06303.part1CounterRelaxedWitness_spec`,
  `Papers.arxiv_2202_06303.part1Counterexample`.

## Source correspondence

* `arXiv:2202.06303v1`, Subsection 2.3 (line 302):
  `Papers.arxiv_2202_06303.convex_setOf_isRelaxedFeasible`,
  `Papers.arxiv_2202_06303.convex_setOf_isFullRelaxedFeasible`,
  `Papers.arxiv_2202_06303.convexOn_relaxedObjective`,
  `Papers.arxiv_2202_06303.convexOn_fullRelaxedObjective`.
* `arXiv:2202.06303v1`, Section 3 (Assumption 1 and Remark 1, lines 323–343):
  `Papers.arxiv_2202_06303.firstSegWork_eq_of_flatStart`,
  `Papers.arxiv_2202_06303.firstSegWork_pos_of_flatStart`,
  `Papers.arxiv_2202_06303.firstSegForce_pos_of_flatStart`.
* `arXiv:2202.06303v1`, Subsection 3.1 (Equations (25)–(35) and Remarks 2–5, lines 354–484):
  `Papers.arxiv_2202_06303.part1InitBetaVar`, `Papers.arxiv_2202_06303.part1VelStep`,
  `Papers.arxiv_2202_06303.part1BetaStep`,
  `Papers.arxiv_2202_06303.part1AlphaStep`, `Papers.arxiv_2202_06303.part1BetaChain`,
  `Papers.arxiv_2202_06303.part1VelChain`,
  `Papers.arxiv_2202_06303.part1AlphaChain`, `Papers.arxiv_2202_06303.part1AlphaSum`,
  `Papers.arxiv_2202_06303.part1PerturbTraj`,
  `Papers.arxiv_2202_06303.exists_part1_strict_descent`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_zero_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_zero_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_isRelaxedOptimal`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_isFullRelaxedOptimal`.

## Formalization Notes

In `arXiv:2202.06303v1`, Subsection 3.1 (Equations (25)–(35), lines 356–484) and Remark 1
(lines 340–343), the perturbation for segment `i > 1` (`0 < i.val` in
0-indexed `Fin N`) maintains `F_i \Delta d` constant while decreasing `\alpha_i` to
`\tilde{\alpha}_i = \alpha_i - \varepsilon_{i,\alpha}` in order to
offset the increases in `\alpha_1, \dots, \alpha_{i-1}`. While increasing `\alpha_n` (`1 \le n < i`)
with constant `F_n` automatically preserves `-P_{b,\max}\alpha_n \le F_n \le P_{t,\max}\alpha_n`,
decreasing `\alpha_i` with constant `F_i` preserves `-P_{b,\max}\tilde{\alpha}_i \le F_i \le
P_{t,\max}\tilde{\alpha}_i` only when neither power bound is active at segment `i`
(`-P_{b,\max}\alpha_i < F_i < P_{t,\max}\alpha_i`; for `i = 1`, `\varepsilon_{1,\alpha} = 0` and
`0 < \tilde{F}_1 < F_1`, so no power-slack hypothesis is needed on the first segment). On a steep
downhill second segment (`\Delta H_2 < 0`), regenerative braking power can saturate
`-P_{b,\max}\alpha_2 = F_2` at the global optimum, forcing `1 < \alpha_2 v_2` strictly and creating
a strict relaxation gap between the relaxed and nonconvex problems
(`Papers.arxiv_2202_06303.part1CounterParams`, `Papers.arxiv_2202_06303.part1Counterexample`)
even when all physical
conditions, `M g \Delta H_1 = 0`, and `v_N^2 < \beta_N` hold.
-/

public section

namespace Papers.arxiv_2202_06303

/-! ### 1. Global Convexity of the Relaxed Feasible Sets and Objective -/

private theorem finset_sum_smul_add {N : ℕ} (c : ℝ) (f g : Fin N → ℝ) (a b : ℝ) :
    (∑ i : Fin N, c * (a * f i + b * g i)) =
      a * (∑ i : Fin N, c * f i) + b * (∑ i : Fin N, c * g i) := by
  calc
    (∑ i : Fin N, c * (a * f i + b * g i)) =
        ∑ i : Fin N, (a * (c * f i) + b * (c * g i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin N, a * (c * f i)) + ∑ i : Fin N, b * (c * g i) := Finset.sum_add_distrib
    _ = a * (∑ i : Fin N, c * f i) + b * (∑ i : Fin N, c * g i) := by
      simp only [Finset.mul_sum]

private theorem convex_le_const {x y c a b : ℝ} (hx : x ≤ c) (hy : y ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y ≤ c :=
  calc
    a * x + b * y ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

private theorem convex_const_le {x y c a b : ℝ} (hx : c ≤ x) (hy : c ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : c ≤ a * x + b * y :=
  calc
    c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring
    _ ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The feasible set `{S : RelaxedTraj N | IsRelaxedFeasible P S}` of the literal relaxed EETC
formulation is convex over `ℝ` for arbitrary parameters `P : TrainParams N`. -/
theorem convex_setOf_isRelaxedFeasible {N : ℕ} (P : TrainParams N) :
    Convex ℝ {S : RelaxedTraj N | IsRelaxedFeasible P S} := by
  intro S hS T hT a b ha hb hab
  rw [Set.mem_ofPred_eq, isRelaxedFeasible_iff] at hS hT ⊢
  rcases hS with ⟨hSv0, hSβ0, hSv, hSβnn, hSα, hSsq, hSβlim, hStime, hSfd, hSwork, hSF, hSP, hSE⟩
  rcases hT with ⟨hTv0, hTβ0, hTv, hTβnn, hTα, hTsq, hTβlim, hTtime, hTfd, hTwork, hTF, hTP, hTE⟩
  have hhyp : ∀ i : Fin N,
      0 < (a • S + b • T).v i.succ ∧ 1 / (a • S + b • T).v i.succ ≤ (a • S + b • T).α i := by
    intro i
    have hmem := convex_posHyperbolicEpigraph (x := (S.v i.succ, S.α i)) ⟨hSv i, hSα i⟩
      (y := (T.v i.succ, T.α i)) ⟨hTv i, hTα i⟩ ha hb hab
    simpa [smul_eq_mul] using hmem
  refine ⟨by simp [hSv0, hTv0], by simp [hSβ0, hTβ0], fun i ↦ (hhyp i).1, ?_,
    fun i ↦ (hhyp i).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [RelaxedTraj.add_beta, RelaxedTraj.smul_beta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hSβnn i)) (mul_nonneg hb (hTβnn i))
  · intro i hi
    have hmem := convex_sqLeEpigraph (x := (S.v i.succ, S.β i.succ)) (hSsq i hi)
      (y := (T.v i.succ, T.β i.succ)) (hTsq i hi) ha hb hab
    simpa [smul_eq_mul] using hmem
  · intro i
    simp only [RelaxedTraj.add_beta, RelaxedTraj.smul_beta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact convex_le_const (hSβlim i) (hTβlim i) ha hb hab
  · simp only [RelaxedTraj.add_alpha, RelaxedTraj.smul_alpha, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [finset_sum_smul_add P.segLen S.α T.α a b, hStime, hTtime]
    linear_combination P.totalTime * hab
  · intro i
    simp only [RelaxedTraj.add_fd, RelaxedTraj.smul_fd, RelaxedTraj.add_v, RelaxedTraj.smul_v,
      RelaxedTraj.add_beta, RelaxedTraj.smul_beta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hSfd i, hTfd i, TrainParams.relaxedDavisDrag_def]
    linear_combination P.davisA * hab
  · intro i
    simp only [RelaxedTraj.add_F, RelaxedTraj.smul_F, RelaxedTraj.add_beta, RelaxedTraj.smul_beta,
      RelaxedTraj.add_fd, RelaxedTraj.smul_fd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * (hSwork i) + b * (hTwork i) +
      (P.mass * P.gravity * P.altDiff i) * hab
  · intro i
    simp only [RelaxedTraj.add_F, RelaxedTraj.smul_F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨convex_const_le (hSF i).1 (hTF i).1 ha hb hab,
      convex_le_const (hSF i).2 (hTF i).2 ha hb hab⟩
  · intro i
    simp only [RelaxedTraj.add_F, RelaxedTraj.smul_F, RelaxedTraj.add_alpha,
      RelaxedTraj.smul_alpha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hSP i).1, (hTP i).1], by nlinarith [(hSP i).2, (hTP i).2]⟩
  · intro i
    simp only [RelaxedTraj.add_F, RelaxedTraj.smul_F, RelaxedTraj.add_E, RelaxedTraj.smul_E,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv : (a * S.F i + b * T.F i) * P.segLen / P.tractEff =
        a * (S.F i * P.segLen / P.tractEff) + b * (T.F i * P.segLen / P.tractEff) := by
      simp only [div_eq_mul_inv]; ring
    rw [hdiv]
    exact ⟨by nlinarith [(hSE i).1, (hTE i).1], by nlinarith [(hSE i).2, (hTE i).2]⟩

/-- The feasible set `{S : RelaxedTraj N | IsFullRelaxedFeasible P S}` of the full-horizon relaxed
EETC formulation is convex over `ℝ` for arbitrary parameters `P : TrainParams N`. -/
theorem convex_setOf_isFullRelaxedFeasible {N : ℕ} (P : TrainParams N) :
    Convex ℝ {S : RelaxedTraj N | IsFullRelaxedFeasible P S} := by
  intro S hS T hT a b ha hb hab
  rw [Set.mem_ofPred_eq, isFullRelaxedFeasible_iff] at hS hT ⊢
  refine ⟨convex_setOf_isRelaxedFeasible P hS.1 hT.1 ha hb hab, fun i ↦ ?_⟩
  have hmem := convex_sqLeEpigraph (x := (S.v i.succ, S.β i.succ)) (hS.2 i)
    (y := (T.v i.succ, T.β i.succ)) (hT.2 i) ha hb hab
  simpa [smul_eq_mul] using hmem

/-- The total energy objective `RelaxedTraj.objective` is convex on the literal relaxed feasible
set `{S : RelaxedTraj N | IsRelaxedFeasible P S}`. -/
theorem convexOn_relaxedObjective {N : ℕ} (P : TrainParams N) :
    ConvexOn ℝ {S : RelaxedTraj N | IsRelaxedFeasible P S} RelaxedTraj.objective :=
  (RelaxedTraj.objectiveLinearMap.convexOn (convex_setOf_isRelaxedFeasible P)).congr
    fun S _ ↦ RelaxedTraj.objectiveLinearMap_apply S

/-- The total energy objective `RelaxedTraj.objective` is convex on the full-horizon relaxed
feasible set `{S : RelaxedTraj N | IsFullRelaxedFeasible P S}`. -/
theorem convexOn_fullRelaxedObjective {N : ℕ} (P : TrainParams N) :
    ConvexOn ℝ {S : RelaxedTraj N | IsFullRelaxedFeasible P S} RelaxedTraj.objective :=
  (RelaxedTraj.objectiveLinearMap.convexOn (convex_setOf_isFullRelaxedFeasible P)).congr
    fun S _ ↦ RelaxedTraj.objectiveLinearMap_apply S

/-! ### 2. First-Segment Flat-Start Mechanics -/

/-- Under the flat-start condition `P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0` on a relaxed
feasible trajectory `S`, the first-segment mechanical work equals
`0.5 * P.mass * S.β 1 + P.segLen * (P.davisA + P.davisB * S.v 1 + P.davisC * S.β 1)`. -/
theorem firstSegWork_eq_of_flatStart {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) :
    S.F ⟨0, hN⟩ * P.segLen =
      0.5 * P.mass * S.β (⟨0, hN⟩ : Fin N).succ +
        P.segLen *
          (P.davisA + P.davisB * S.v (⟨0, hN⟩ : Fin N).succ +
            P.davisC * S.β (⟨0, hN⟩ : Fin N).succ) := by
  rw [isRelaxedFeasible_iff] at hS
  rcases hS with ⟨_, hβ0, _, _, _, _, _, _, hfd, hwork, _, _, _⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hcast : i₀.castSucc = (0 : Fin (N + 1)) := rfl
  have hw := hwork i₀
  rw [hcast, hβ0, hfd i₀, TrainParams.relaxedDavisDrag_def, hH0] at hw
  linarith

/-- Under physical parameters and flat start on the first segment, first-segment mechanical work
`S.F ⟨0, hN⟩ * P.segLen` is strictly positive for every relaxed feasible trajectory `S`. -/
theorem firstSegWork_pos_of_flatStart {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) :
    0 < S.F ⟨0, hN⟩ * P.segLen := by
  rw [firstSegWork_eq_of_flatStart hN hS hH0]
  rw [isRelaxedFeasible_iff] at hS
  let i₀ : Fin N := ⟨0, hN⟩
  have hv1 : 0 < S.v i₀.succ := hS.2.2.1 i₀
  have hβ1 : 0 ≤ S.β i₀.succ := hS.2.2.2.1 i₀
  have h1 : 0 ≤ 0.5 * P.mass * S.β i₀.succ := mul_nonneg hP.half_mass_pos.le hβ1
  have h2 : 0 < P.segLen * (P.davisA + P.davisB * S.v i₀.succ + P.davisC * S.β i₀.succ) := by
    refine mul_pos hP.segLen_pos ?_
    have hB : 0 < P.davisB * S.v i₀.succ := mul_pos hP.davisB_pos hv1
    have hC : 0 ≤ P.davisC * S.β i₀.succ := mul_nonneg hP.davisC_pos.le hβ1
    linarith [hP.davisA_nonneg]
  linarith

/-- Under physical parameters and flat start on the first segment, the first-segment tractive
force `S.F ⟨0, hN⟩` is strictly positive for every relaxed feasible trajectory `S`. -/
theorem firstSegForce_pos_of_flatStart {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) :
    0 < S.F ⟨0, hN⟩ :=
  pos_of_mul_pos_left (firstSegWork_pos_of_flatStart hN hP hS hH0) hP.segLen_pos.le

/-! ### 3. Part 1 Backward Recurrence Steps, Derivatives, and Monotonicity -/

/-- Initial backward `β`-variation `(P.segLen * P.davisB / (0.5 * P.mass)) * εv` induced at node
`i - 1` by a speed reduction `εv` at node `i` so as to keep `F_i * P.segLen` constant. -/
noncomputable def part1InitBetaVar {N : ℕ} (P : TrainParams N) (εv : ℝ) : ℝ :=
  P.segLen * P.davisB / (0.5 * P.mass) * εv

/-- Definitional equation for `Papers.arxiv_2202_06303.part1InitBetaVar`. -/
theorem part1InitBetaVar_def {N : ℕ} (P : TrainParams N) (εv : ℝ) :
    part1InitBetaVar P εv = P.segLen * P.davisB / (0.5 * P.mass) * εv := by rfl

@[simp, grind =]
theorem part1InitBetaVar_zero {N : ℕ} (P : TrainParams N) : part1InitBetaVar P 0 = 0 := by
  simp [part1InitBetaVar_def P]

/-- Work-compensation identity `0.5 * P.mass * part1InitBetaVar P εv = P.segLen * P.davisB * εv`
when `P.mass ≠ 0`. -/
theorem half_mass_mul_part1InitBetaVar {N : ℕ} {P : TrainParams N} (hM : P.mass ≠ 0) (εv : ℝ) :
    0.5 * P.mass * part1InitBetaVar P εv = P.segLen * P.davisB * εv := by
  have h2 : (0.5 : ℝ) * P.mass ≠ 0 := mul_ne_zero (by norm_num) hM
  rw [part1InitBetaVar_def, ← mul_assoc, mul_div_cancel₀ _ h2]

/-- `part1InitBetaVar P` is strictly increasing under `P.IsPhysical`. -/
theorem strictMono_part1InitBetaVar {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical) :
    StrictMono (part1InitBetaVar P) := by
  intro x y hxy
  rw [part1InitBetaVar_def, part1InitBetaVar_def]
  have hc : 0 < P.segLen * P.davisB / (0.5 * P.mass) :=
    div_pos (mul_pos hP.segLen_pos hP.davisB_pos) hP.half_mass_pos
  exact mul_lt_mul_of_pos_left hxy hc

/-- `part1InitBetaVar P εv` is strictly positive for `0 < εv` under `P.IsPhysical`. -/
theorem part1InitBetaVar_pos {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical) {εv : ℝ}
    (hε : 0 < εv) : 0 < part1InitBetaVar P εv := by
  simpa using strictMono_part1InitBetaVar hP hε

/-- `part1InitBetaVar P` is continuous on `ℝ`. -/
theorem continuous_part1InitBetaVar {N : ℕ} (P : TrainParams N) :
    Continuous (part1InitBetaVar P) := by
  rw [funext (part1InitBetaVar_def P)]
  exact continuous_const.mul continuous_id

/-- Speed reduction `vn - √(vn ^ 2 - εβ)` matching a squared-speed reduction `εβ` so that
`(vn - εv) ^ 2 = vn ^ 2 - εβ`. -/
noncomputable def part1VelStep (vn εβ : ℝ) : ℝ := vn - √(vn ^ 2 - εβ)

/-- Definitional equation for `Papers.arxiv_2202_06303.part1VelStep`. -/
theorem part1VelStep_def (vn εβ : ℝ) : part1VelStep vn εβ = vn - √(vn ^ 2 - εβ) := by rfl

@[simp, grind =]
theorem part1VelStep_zero_right (vn : ℝ) (hvn : 0 ≤ vn) : part1VelStep vn 0 = 0 := by
  rw [part1VelStep_def, sub_zero, Real.sqrt_sq hvn, sub_self]

/-- Exact quadratic preservation `(vn - part1VelStep vn εβ) ^ 2 = vn ^ 2 - εβ` when
`εβ ≤ vn ^ 2`. -/
theorem sub_part1VelStep_sq {vn εβ : ℝ} (hε : εβ ≤ vn ^ 2) :
    (vn - part1VelStep vn εβ) ^ 2 = vn ^ 2 - εβ := by
  rw [part1VelStep_def, sub_sub_cancel, Real.sq_sqrt (sub_nonneg.mpr hε)]

/-- Quadratic expansion `εβ = 2 * part1VelStep vn εβ * vn - part1VelStep vn εβ ^ 2` when
`εβ ≤ vn ^ 2`. -/
theorem eq_two_mul_part1VelStep_sub_sq {vn εβ : ℝ} (hε : εβ ≤ vn ^ 2) :
    εβ = 2 * part1VelStep vn εβ * vn - part1VelStep vn εβ ^ 2 := by
  linarith [sub_part1VelStep_sq hε]

/-- Derivative `d(ε_{n,v}) / d(ε_{n,β}) = 1 / (2 * √(vn ^ 2 - εβ))` for `εβ < vn ^ 2`.
Note the factor `1 / 2` from the chain rule on `-√(vn ^ 2 - εβ)`. -/
theorem hasDerivAt_part1VelStep {vn εβ : ℝ} (hε : εβ < vn ^ 2) :
    HasDerivAt (part1VelStep vn) (1 / (2 * √(vn ^ 2 - εβ))) εβ := by
  have hinner : HasDerivAt (fun x : ℝ ↦ vn ^ 2 - x) (0 - 1) εβ :=
    (hasDerivAt_const εβ (vn ^ 2)).sub (hasDerivAt_id' εβ)
  have hsqrt := hinner.sqrt (sub_ne_zero.mpr hε.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ vn - √(vn ^ 2 - x))
      (0 - (0 - 1) / (2 * √(vn ^ 2 - εβ))) εβ :=
    (hasDerivAt_const εβ vn).sub hsqrt
  have heq : (fun x : ℝ ↦ vn - √(vn ^ 2 - x)) = part1VelStep vn :=
    funext fun x ↦ (part1VelStep_def vn x).symm
  rw [heq] at hsub
  exact hsub.congr_deriv (by ring)

/-- `part1VelStep vn` is strictly increasing on `Set.Icc 0 (vn ^ 2)`. -/
theorem strictMonoOn_part1VelStep (vn : ℝ) :
    StrictMonoOn (part1VelStep vn) (Set.Icc 0 (vn ^ 2)) := by
  intro x hx y hy hxy
  rw [part1VelStep_def, part1VelStep_def]
  have hsub : vn ^ 2 - y < vn ^ 2 - x := by linarith
  have hsqrt : √(vn ^ 2 - y) < √(vn ^ 2 - x) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hy.2) hsub
  linarith

/-- For `0 ≤ vn` and `0 < εβ ≤ vn ^ 2`, `0 < part1VelStep vn εβ`. -/
theorem part1VelStep_pos {vn εβ : ℝ} (hvn : 0 ≤ vn) (h0 : 0 < εβ) (hle : εβ ≤ vn ^ 2) :
    0 < part1VelStep vn εβ := by
  have h := strictMonoOn_part1VelStep vn ⟨le_rfl, sq_nonneg vn⟩ ⟨h0.le, hle⟩ h0
  rwa [part1VelStep_zero_right vn hvn] at h

/-- For `εβ < vn ^ 2`, the perturbed speed `vn - part1VelStep vn εβ` remains strictly positive. -/
theorem sub_part1VelStep_pos {vn εβ : ℝ} (hε : εβ < vn ^ 2) :
    0 < vn - part1VelStep vn εβ := by
  rw [part1VelStep_def, sub_sub_cancel]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hε)

/-- `part1VelStep vn` is continuous on `ℝ`. -/
theorem continuous_part1VelStep (vn : ℝ) : Continuous (part1VelStep vn) := by
  rw [funext (part1VelStep_def vn)]
  exact continuous_const.sub ((continuous_const.sub continuous_id).sqrt)

/-- Backward `β`-variation recurrence
`((0.5 * P.mass + P.davisC * P.segLen) * εβ + P.davisB * P.segLen * εv) / (0.5 * P.mass)`
maintaining `F_n * P.segLen` constant across segment `n`. -/
noncomputable def part1BetaStep {N : ℕ} (P : TrainParams N) (εβ εv : ℝ) : ℝ :=
  ((0.5 * P.mass + P.davisC * P.segLen) * εβ + P.davisB * P.segLen * εv) / (0.5 * P.mass)

/-- Definitional equation for `Papers.arxiv_2202_06303.part1BetaStep`. -/
theorem part1BetaStep_def {N : ℕ} (P : TrainParams N) (εβ εv : ℝ) :
    part1BetaStep P εβ εv =
      ((0.5 * P.mass + P.davisC * P.segLen) * εβ + P.davisB * P.segLen * εv) / (0.5 * P.mass) :=
  by rfl

/-- Zero-variation evaluation `part1BetaStep P 0 0 = 0`. -/
@[grind =]
theorem part1BetaStep_zero {N : ℕ} (P : TrainParams N) : part1BetaStep P 0 0 = 0 := by
  simp [part1BetaStep_def P]

/-- Work-invariance identity for `Papers.arxiv_2202_06303.part1BetaStep` when `P.mass ≠ 0`. -/
theorem half_mass_mul_part1BetaStep {N : ℕ} {P : TrainParams N} (hM : P.mass ≠ 0) (εβ εv : ℝ) :
    0.5 * P.mass * part1BetaStep P εβ εv =
      (0.5 * P.mass + P.davisC * P.segLen) * εβ + P.davisB * P.segLen * εv := by
  have h2 : (0.5 : ℝ) * P.mass ≠ 0 := mul_ne_zero (by norm_num) hM
  rw [part1BetaStep_def, mul_div_cancel₀ _ h2]

/-- Joint strict monotonicity of `Papers.arxiv_2202_06303.part1BetaStep` when both variations
increase under
`P.IsPhysical`. -/
theorem part1BetaStep_lt_part1BetaStep {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {εβ₁ εβ₂ εv₁ εv₂ : ℝ} (hβ : εβ₁ < εβ₂) (hv : εv₁ ≤ εv₂) :
    part1BetaStep P εβ₁ εv₁ < part1BetaStep P εβ₂ εv₂ := by
  rw [part1BetaStep_def, part1BetaStep_def]
  refine div_lt_div_of_pos_right ?_ hP.half_mass_pos
  have hc1 : 0 < 0.5 * P.mass + P.davisC * P.segLen :=
    add_pos hP.half_mass_pos (mul_pos hP.davisC_pos hP.segLen_pos)
  have hc2 : 0 ≤ P.davisB * P.segLen := mul_nonneg hP.davisB_pos.le hP.segLen_pos.le
  nlinarith

/-- Strict monotonicity of `part1BetaStep P` in its first argument under `P.IsPhysical`. -/
theorem strictMono_part1BetaStep_left {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical) (εv : ℝ) :
    StrictMono (fun εβ ↦ part1BetaStep P εβ εv) :=
  fun _ _ hβ ↦ part1BetaStep_lt_part1BetaStep hP hβ le_rfl

/-- Strict monotonicity of `part1BetaStep P` in its second argument under `P.IsPhysical`. -/
theorem strictMono_part1BetaStep_right {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical) (εβ : ℝ) :
    StrictMono (fun εv ↦ part1BetaStep P εβ εv) := by
  intro x y hxy
  dsimp only
  rw [part1BetaStep_def, part1BetaStep_def]
  refine div_lt_div_of_pos_right ?_ hP.half_mass_pos
  have hc2 : 0 < P.davisB * P.segLen := mul_pos hP.davisB_pos hP.segLen_pos
  nlinarith

/-- Joint continuity of `part1BetaStep P` on `ℝ × ℝ`. -/
theorem continuous_part1BetaStep {N : ℕ} (P : TrainParams N) :
    Continuous (fun p : ℝ × ℝ ↦ part1BetaStep P p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ part1BetaStep P p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((0.5 * P.mass + P.davisC * P.segLen) * p.1 +
        P.davisB * P.segLen * p.2) / (0.5 * P.mass) :=
    funext fun p ↦ part1BetaStep_def P p.1 p.2
  rw [heq]
  exact (((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).div_const _)

/-- Reciprocal-speed variation `αn * εv / (vn - εv)` preserving `(vn - εv) * (αn + εα) = vn * αn`.
-/
noncomputable def part1AlphaStep (vn αn εv : ℝ) : ℝ := αn * εv / (vn - εv)

/-- Definitional equation for `Papers.arxiv_2202_06303.part1AlphaStep`. -/
theorem part1AlphaStep_def (vn αn εv : ℝ) : part1AlphaStep vn αn εv = αn * εv / (vn - εv) := by rfl

@[simp, grind =]
theorem part1AlphaStep_zero (vn αn : ℝ) : part1AlphaStep vn αn 0 = 0 := by
  simp [part1AlphaStep_def]

/-- Product-preservation identity `(vn - εv) * (αn + part1AlphaStep vn αn εv) = vn * αn` whenever
`vn - εv ≠ 0`. -/
theorem mul_add_part1AlphaStep {vn αn εv : ℝ} (h : vn - εv ≠ 0) :
    (vn - εv) * (αn + part1AlphaStep vn αn εv) = vn * αn := by
  rw [part1AlphaStep_def, mul_add, mul_div_cancel₀ _ h]
  ring

/-- Derivative `d(ε_{n,α}) / d(ε_{n,v}) = vn * αn / (vn - εv) ^ 2` for `εv < vn`. -/
theorem hasDerivAt_part1AlphaStep {vn αn εv : ℝ} (hε : εv < vn) :
    HasDerivAt (part1AlphaStep vn αn) (vn * αn / (vn - εv) ^ 2) εv := by
  have hsub : vn - εv ≠ 0 := sub_ne_zero.mpr hε.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ αn * x) (αn * 1) εv :=
    (hasDerivAt_id' εv).const_mul αn
  have hden : HasDerivAt (fun x : ℝ ↦ vn - x) (0 - 1) εv :=
    (hasDerivAt_const εv vn).sub (hasDerivAt_id' εv)
  have hdiv : HasDerivAt (fun x : ℝ ↦ αn * x / (vn - x))
      ((αn * 1 * (vn - εv) - αn * εv * (0 - 1)) / (vn - εv) ^ 2) εv :=
    hnum.div hden hsub
  have heq : (fun x : ℝ ↦ αn * x / (vn - x)) = part1AlphaStep vn αn :=
    funext fun x ↦ (part1AlphaStep_def vn αn x).symm
  rw [heq] at hdiv
  exact hdiv.congr_deriv (by field_simp [hsub]; ring)

/-- `part1AlphaStep vn αn` is strictly increasing on `Set.Iio vn` when `0 < vn` and `0 < αn`. -/
theorem strictMonoOn_part1AlphaStep {vn αn : ℝ} (hvn : 0 < vn) (hαn : 0 < αn) :
    StrictMonoOn (part1AlphaStep vn αn) (Set.Iio vn) := by
  intro x hx y hy hxy
  have hxpos : 0 < vn - x := sub_pos.mpr hx
  have hypos : 0 < vn - y := sub_pos.mpr hy
  rw [part1AlphaStep_def, part1AlphaStep_def, div_lt_div_iff₀ hxpos hypos]
  nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hxy hvn) hαn]

/-- Continuity of `part1AlphaStep vn αn` on `Set.Iio vn`. -/
theorem continuousOn_part1AlphaStep (vn αn : ℝ) :
    ContinuousOn (part1AlphaStep vn αn) (Set.Iio vn) := by
  rw [funext (part1AlphaStep_def vn αn)]
  exact (continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.sub continuousOn_id) fun _ hx ↦ sub_ne_zero.mpr (Set.mem_Iio.mp hx).ne'

@[simp]
theorem part1BetaStep_zero_left {N : ℕ} (P : TrainParams N) (εv : ℝ) :
    part1BetaStep P 0 εv = part1InitBetaVar P εv := by
  rw [part1BetaStep_def P, part1InitBetaVar_def P]; ring

/-! ### Backward-propagated recurrence chain and strict-descent perturbation -/

/-- Auxiliary backward recurrence computing `(ε_{n,β}, ε_{n,v})` at reverse depth `d` from `i`. -/
noncomputable def part1ChainPair {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, εiv)
  | d + 1 =>
    if _ : d < i.val then
      let p := part1ChainPair P S i εiv d
      let εβ := part1BetaStep P p.1 p.2
      (εβ, part1VelStep (S.v (⟨i.val - 1 - d, by omega⟩ : Fin N).succ) εβ)
    else (0, 0)

/-- Backward-propagated `β`-variation `ε_{n,β}` at segment `n` induced by `ε_{i,v} = εiv`. -/
noncomputable def part1BetaChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) : ℝ :=
  if n.val ≤ i.val then (part1ChainPair P S i εiv (i.val - n.val)).1 else 0

/-- Definitional equation for `Papers.arxiv_2202_06303.part1BetaChain`. -/
theorem part1BetaChain_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) :
    part1BetaChain P S i εiv n =
      if n.val ≤ i.val then (part1ChainPair P S i εiv (i.val - n.val)).1 else 0 := by rfl

/-- Backward-propagated speed variation `ε_{n,v}` at segment `n` induced by `ε_{i,v} = εiv`. -/
noncomputable def part1VelChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) : ℝ :=
  if n.val ≤ i.val then (part1ChainPair P S i εiv (i.val - n.val)).2 else 0

/-- Definitional equation for `Papers.arxiv_2202_06303.part1VelChain`. -/
theorem part1VelChain_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) :
    part1VelChain P S i εiv n =
      if n.val ≤ i.val then (part1ChainPair P S i εiv (i.val - n.val)).2 else 0 := by rfl

/-- Backward-propagated reciprocal-speed increase `ε_{n,α}` for `n < i` (and `0` for `n ≥ i`). -/
noncomputable def part1AlphaChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) : ℝ :=
  if n.val < i.val then part1AlphaStep (S.v n.succ) (S.α n) (part1VelChain P S i εiv n) else 0

/-- Definitional equation for `Papers.arxiv_2202_06303.part1AlphaChain`. -/
theorem part1AlphaChain_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) (n : Fin N) :
    part1AlphaChain P S i εiv n =
      if n.val < i.val then part1AlphaStep (S.v n.succ) (S.α n) (part1VelChain P S i εiv n)
      else 0 := by rfl

/-- Total offsetting reduction `ε_{i,α} = ∑_{n < i} ε_{n,α}` applied to `α_i`. -/
noncomputable def part1AlphaSum {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) : ℝ :=
  ∑ n : Fin N, part1AlphaChain P S i εiv n

/-- Definitional equation for `Papers.arxiv_2202_06303.part1AlphaSum`. -/
theorem part1AlphaSum_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) :
    part1AlphaSum P S i εiv = ∑ n : Fin N, part1AlphaChain P S i εiv n := by rfl

@[simp, grind =]
theorem part1BetaChain_self {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) : part1BetaChain P S i εiv i = 0 := by
  simp [part1BetaChain_def P S, part1ChainPair]

@[simp, grind =]
theorem part1VelChain_self {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) : part1VelChain P S i εiv i = εiv := by
  simp [part1VelChain_def P S, part1ChainPair]

@[simp]
theorem part1AlphaChain_of_ge {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) {n : Fin N} (h : i.val ≤ n.val) :
    part1AlphaChain P S i εiv n = 0 := by
  rw [part1AlphaChain_def P S, ite_eq_right_iff]; intro hlt; omega

/-- For `i < n`, `part1BetaChain` vanishes. -/
theorem part1BetaChain_of_gt {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) {n : Fin N} (h : i.val < n.val) :
    part1BetaChain P S i εiv n = 0 := by
  rw [part1BetaChain_def P S, ite_eq_right_iff]; intro hle; omega

/-- For `i < n`, `part1VelChain` vanishes. -/
theorem part1VelChain_of_gt {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) {n : Fin N} (h : i.val < n.val) :
    part1VelChain P S i εiv n = 0 := by
  rw [part1VelChain_def P S, ite_eq_right_iff]; intro hle; omega

/-- Stepwise recurrence for `part1BetaChain` at `n < i` in terms of `n + 1`. -/
theorem part1BetaChain_step {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) {n : Fin N} (hn : n.val < i.val) :
    part1BetaChain P S i εiv n =
      part1BetaStep P (part1BetaChain P S i εiv ⟨n.val + 1, by omega⟩)
        (part1VelChain P S i εiv ⟨n.val + 1, by omega⟩) := by
  have hle' : n.val + 1 ≤ i.val := hn
  have hsub : i.val - n.val = (i.val - (n.val + 1)) + 1 := by omega
  have hd : i.val - (n.val + 1) < i.val := by omega
  simp only [part1BetaChain_def P S, part1VelChain_def P S, hn.le, hle', ite_true, hsub,
    part1ChainPair]
  split_ifs; rfl

/-- Stepwise formula for `part1VelChain` at `n < i` via `part1VelStep`. -/
theorem part1VelChain_eq_step {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) {n : Fin N} (hn : n.val < i.val) :
    part1VelChain P S i εiv n =
      part1VelStep (S.v n.succ) (part1BetaChain P S i εiv n) := by
  have hsub : i.val - n.val = (i.val - (n.val + 1)) + 1 := by omega
  have hd : i.val - (n.val + 1) < i.val := by omega
  have hfin : (⟨i.val - 1 - (i.val - (n.val + 1)), by omega⟩ : Fin N) = n := by
    ext; dsimp only; omega
  simp only [part1VelChain_def, part1BetaChain_def, hn.le, ite_true, hsub, part1ChainPair,
    dite_eq_ite, hd, hfin]

private theorem part1ChainPair_zero {N : ℕ} (P : TrainParams N) {S : RelaxedTraj N}
    (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i : Fin N) (d : ℕ) :
    part1ChainPair P S i 0 d = (0, 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [part1ChainPair]; split_ifs with hd
    · rw [ih, part1BetaStep_zero, part1VelStep_zero_right _ (hv _)]
    · rfl

/-- At `εiv = 0`, `part1BetaChain` vanishes on every segment when speeds are nonnegative. -/
theorem part1BetaChain_zero_eps {N : ℕ} (P : TrainParams N) {S : RelaxedTraj N}
    (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i n : Fin N) : part1BetaChain P S i 0 n = 0 := by
  simp [part1BetaChain_def, part1ChainPair_zero P hv i]

/-- At `εiv = 0`, `part1VelChain` vanishes on every segment when speeds are nonnegative. -/
theorem part1VelChain_zero_eps {N : ℕ} (P : TrainParams N) {S : RelaxedTraj N}
    (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i n : Fin N) : part1VelChain P S i 0 n = 0 := by
  simp [part1VelChain_def, part1ChainPair_zero P hv i]

/-- At `εiv = 0`, `part1AlphaChain` vanishes on every segment when speeds are nonnegative. -/
theorem part1AlphaChain_zero_eps {N : ℕ} (P : TrainParams N) {S : RelaxedTraj N}
    (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i n : Fin N) : part1AlphaChain P S i 0 n = 0 := by
  simp [part1AlphaChain_def, part1VelChain_zero_eps P hv i n]

/-- At `εiv = 0`, `part1AlphaSum` vanishes when speeds are nonnegative. -/
theorem part1AlphaSum_zero_eps {N : ℕ} (P : TrainParams N) {S : RelaxedTraj N}
    (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i : Fin N) : part1AlphaSum P S i 0 = 0 := by
  simp [part1AlphaSum_def, part1AlphaChain_zero_eps P hv i]

private theorem continuous_part1ChainPair {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (d : ℕ) : Continuous (fun x ↦ part1ChainPair P S i x d) := by
  induction d with
  | zero => exact continuous_const.prodMk continuous_id
  | succ d ih =>
    simp only [part1ChainPair]; split_ifs with hd
    · have hβ := (continuous_part1BetaStep P).comp ih
      exact hβ.prodMk ((continuous_part1VelStep _).comp hβ)
    · exact continuous_const

/-- Continuity of `part1BetaChain P S i · n` on `ℝ`. -/
theorem continuous_part1BetaChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i n : Fin N) : Continuous (fun x ↦ part1BetaChain P S i x n) := by
  by_cases h : n.val ≤ i.val
  · simp only [part1BetaChain_def, h, ite_true]
    exact continuous_fst.comp (continuous_part1ChainPair P S i (i.val - n.val))
  · simp only [part1BetaChain_def, h, ite_false]; exact continuous_const

/-- Continuity of `part1VelChain P S i · n` on `ℝ`. -/
theorem continuous_part1VelChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i n : Fin N) : Continuous (fun x ↦ part1VelChain P S i x n) := by
  by_cases h : n.val ≤ i.val
  · simp only [part1VelChain_def, h, ite_true]
    exact continuous_snd.comp (continuous_part1ChainPair P S i (i.val - n.val))
  · simp only [part1VelChain_def, h, ite_false]; exact continuous_const

private theorem continuousOn_finset_sum_local {ι : Type*} (s : Finset ι) {U : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ j ∈ s, ContinuousOn (f j) U) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) U)
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `part1AlphaChain P S i · n` on any set `U` where `part1VelChain < S.v n.succ`
for `n < i`. -/
theorem continuousOn_part1AlphaChain {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i n : Fin N) {U : Set ℝ}
    (hdom : ∀ x ∈ U, n.val < i.val → part1VelChain P S i x n < S.v n.succ) :
    ContinuousOn (fun x ↦ part1AlphaChain P S i x n) U := by
  by_cases hn : n.val < i.val
  · simp only [part1AlphaChain_def, hn, ite_true]
    exact (continuousOn_part1AlphaStep (S.v n.succ) (S.α n)).comp
      (continuous_part1VelChain P S i n).continuousOn fun x hx ↦ hdom x hx hn
  · simp only [part1AlphaChain_def, hn, ite_false]; exact continuousOn_const

/-- Continuity of `part1AlphaSum P S i` on any set `U` where `part1VelChain < S.v n.succ` for all
`n < i`. -/
theorem continuousOn_part1AlphaSum {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) {U : Set ℝ}
    (hdom : ∀ x ∈ U, ∀ n : Fin N, n.val < i.val → part1VelChain P S i x n < S.v n.succ) :
    ContinuousOn (part1AlphaSum P S i) U := by
  rw [funext (part1AlphaSum_def P S i)]
  exact continuousOn_finset_sum_local Finset.univ fun n _ ↦
    continuousOn_part1AlphaChain P S i n fun x hx hn ↦ hdom x hx n hn

private theorem part1ChainPair_nonneg {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i : Fin N) {x : ℝ} (hx : 0 ≤ x)
    (hβle : ∀ n : Fin N, n.val < i.val → part1BetaChain P S i x n ≤ S.v n.succ ^ 2) :
    ∀ d : ℕ, 0 ≤ (part1ChainPair P S i x d).1 ∧ 0 ≤ (part1ChainPair P S i x d).2 := by
  intro d; induction d with
  | zero => exact ⟨le_rfl, hx⟩
  | succ d ih =>
    simp only [part1ChainPair]; split_ifs with hd
    · let n : Fin N := ⟨i.val - 1 - d, by omega⟩
      have hn : n.val < i.val := by dsimp only [n]; omega
      have hsub : i.val - n.val = d + 1 := by dsimp only [n]; omega
      have hβ_eq : part1BetaStep P (part1ChainPair P S i x d).1 (part1ChainPair P S i x d).2 =
          part1BetaChain P S i x n := by
        simp only [part1BetaChain_def, hn.le, ite_true, hsub, part1ChainPair, hd]; rfl
      have hβ_nn : 0 ≤ part1BetaStep P (part1ChainPair P S i x d).1
          (part1ChainPair P S i x d).2 := by
        rw [part1BetaStep_def]
        have hc1 : 0 ≤ 0.5 * P.mass + P.davisC * P.segLen :=
          add_nonneg hP.half_mass_pos.le (mul_nonneg hP.davisC_pos.le hP.segLen_pos.le)
        exact div_nonneg (add_nonneg (mul_nonneg hc1 ih.1)
          (mul_nonneg (mul_nonneg hP.davisB_pos.le hP.segLen_pos.le) ih.2)) hP.half_mass_pos.le
      have hle_sq : part1BetaStep P (part1ChainPair P S i x d).1 (part1ChainPair P S i x d).2 ≤
          S.v n.succ ^ 2 := hβ_eq ▸ hβle n hn
      have hmono := (strictMonoOn_part1VelStep (S.v n.succ)).monotoneOn
        ⟨le_rfl, sq_nonneg _⟩ ⟨hβ_nn, hle_sq⟩ hβ_nn
      exact ⟨hβ_nn, by rwa [part1VelStep_zero_right _ (hv n)] at hmono⟩
    · exact ⟨le_rfl, le_rfl⟩

private theorem part1ChainPair_lt {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ n : Fin N, 0 ≤ S.v n.succ) (i : Fin N) {δ x y : ℝ}
    (hdom : ∀ z ∈ Set.Ico 0 δ, ∀ n : Fin N, n.val < i.val →
      part1BetaChain P S i z n < S.v n.succ ^ 2)
    (hx : x ∈ Set.Ico 0 δ) (hy : y ∈ Set.Ico 0 δ) (hxy : x < y) :
    ∀ d : ℕ, 1 ≤ d → d ≤ i.val →
      (part1ChainPair P S i x d).1 < (part1ChainPair P S i y d).1 ∧
        (part1ChainPair P S i x d).2 < (part1ChainPair P S i y d).2 := by
  have hx_nn := part1ChainPair_nonneg hP hv i hx.1 fun n hn ↦ (hdom x hx n hn).le
  have hy_nn := part1ChainPair_nonneg hP hv i hy.1 fun n hn ↦ (hdom y hy n hn).le
  intro d hd1 hdi; induction d with
  | zero => omega
  | succ d ih =>
    have hd_lt : d < i.val := by omega
    let n : Fin N := ⟨i.val - 1 - d, by omega⟩
    have hn : n.val < i.val := by dsimp only [n]; omega
    have hsub : i.val - n.val = d + 1 := by dsimp only [n]; omega
    have hβ_lt : (part1ChainPair P S i x (d + 1)).1 < (part1ChainPair P S i y (d + 1)).1 := by
      simp only [part1ChainPair, hd_lt]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact strictMono_part1BetaStep_right hP 0 hxy
      · exact part1BetaStep_lt_part1BetaStep hP (ih hd_pos (by omega)).1
          (ih hd_pos (by omega)).2.le
    have hy_sq : (part1ChainPair P S i y (d + 1)).1 < S.v n.succ ^ 2 := by
      have hy_eq : (part1ChainPair P S i y (d + 1)).1 = part1BetaChain P S i y n := by
        simp only [part1BetaChain_def, hn.le, ite_true, hsub]
      rw [hy_eq]; exact hdom y hy n hn
    refine ⟨hβ_lt, ?_⟩
    have hvx : (part1ChainPair P S i x (d + 1)).2 =
        part1VelStep (S.v n.succ) (part1ChainPair P S i x (d + 1)).1 := by
      simp [part1ChainPair, hd_lt, n]
    have hvy : (part1ChainPair P S i y (d + 1)).2 =
        part1VelStep (S.v n.succ) (part1ChainPair P S i y (d + 1)).1 := by
      simp [part1ChainPair, hd_lt, n]
    rw [hvx, hvy]
    exact strictMonoOn_part1VelStep (S.v n.succ)
      ⟨(hx_nn (d + 1)).1, (hβ_lt.trans hy_sq).le⟩ ⟨(hy_nn (d + 1)).1, hy_sq.le⟩ hβ_lt

/-- For `n < i`, `part1BetaChain P S i · n` is strictly increasing on `Set.Ico 0 δ` whenever
`part1BetaChain < S.v m.succ ^ 2` holds on `Set.Ico 0 δ` for all `m < i`. -/
theorem strictMonoOn_part1BetaChain {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ m : Fin N, 0 ≤ S.v m.succ) {i n : Fin N} (hn : n.val < i.val)
    {δ : ℝ} (hdom : ∀ z ∈ Set.Ico 0 δ, ∀ m : Fin N, m.val < i.val →
      part1BetaChain P S i z m < S.v m.succ ^ 2) :
    StrictMonoOn (fun x ↦ part1BetaChain P S i x n) (Set.Ico 0 δ) := fun x hx y hy hxy ↦ by
  simp only [part1BetaChain_def, hn.le, ite_true]
  exact (part1ChainPair_lt hP hv i hdom hx hy hxy (i.val - n.val) (by omega) (by omega)).1

/-- For `n ≤ i`, `part1VelChain P S i · n` is strictly increasing on `Set.Ico 0 δ` whenever
`part1BetaChain < S.v m.succ ^ 2` holds on `Set.Ico 0 δ` for all `m < i`. -/
theorem strictMonoOn_part1VelChain {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ m : Fin N, 0 ≤ S.v m.succ) {i n : Fin N} (hn : n.val ≤ i.val)
    {δ : ℝ} (hdom : ∀ z ∈ Set.Ico 0 δ, ∀ m : Fin N, m.val < i.val →
      part1BetaChain P S i z m < S.v m.succ ^ 2) :
    StrictMonoOn (fun x ↦ part1VelChain P S i x n) (Set.Ico 0 δ) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hn with h_eq | _
  · have hni : n = i := Fin.ext h_eq; subst hni; simpa using hxy
  · simp only [part1VelChain_def, hn, ite_true]
    exact (part1ChainPair_lt hP hv i hdom hx hy hxy (i.val - n.val) (by omega) (by omega)).2

/-- For `n < i`, `part1AlphaChain P S i · n` is strictly increasing on `Set.Ico 0 δ` under
`P.IsPhysical` and positive `v`, `α`. -/
theorem strictMonoOn_part1AlphaChain {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ m : Fin N, 0 < S.v m.succ) (hα : ∀ m : Fin N, 0 < S.α m)
    {i n : Fin N} (hn : n.val < i.val) {δ : ℝ}
    (hdom : ∀ z ∈ Set.Ico 0 δ, ∀ m : Fin N, m.val < i.val →
      part1BetaChain P S i z m < S.v m.succ ^ 2) :
    StrictMonoOn (fun x ↦ part1AlphaChain P S i x n) (Set.Ico 0 δ) := fun x hx y hy hxy ↦ by
  have hv_lt := strictMonoOn_part1VelChain hP (fun m ↦ (hv m).le) hn.le hdom hx hy hxy
  have hmem_v : ∀ z ∈ Set.Ico 0 δ, part1VelChain P S i z n ∈ Set.Iio (S.v n.succ) := fun z hz ↦ by
    rw [Set.mem_Iio, part1VelChain_eq_step P S i z hn]
    exact sub_lt_self _ (Real.sqrt_pos.mpr (sub_pos.mpr (hdom z hz n hn)))
  simp only [part1AlphaChain_def, hn, ite_true]
  exact strictMonoOn_part1AlphaStep (hv n) (hα n) (hmem_v x hx) (hmem_v y hy) hv_lt

/-- When `0 < i.val`, `part1AlphaSum P S i` is strictly increasing on `Set.Ico 0 δ` under
`P.IsPhysical` and positive `v`, `α`. -/
theorem strictMonoOn_part1AlphaSum {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hv : ∀ m : Fin N, 0 < S.v m.succ) (hα : ∀ m : Fin N, 0 < S.α m)
    {i : Fin N} (hi : 0 < i.val) {δ : ℝ}
    (hdom : ∀ z ∈ Set.Ico 0 δ, ∀ m : Fin N, m.val < i.val →
      part1BetaChain P S i z m < S.v m.succ ^ 2) :
    StrictMonoOn (part1AlphaSum P S i) (Set.Ico 0 δ) := fun x hx y hy hxy ↦ by
  rw [part1AlphaSum_def, part1AlphaSum_def]
  have hle : ∀ m ∈ Finset.univ, part1AlphaChain P S i x m ≤ part1AlphaChain P S i y m := fun m _ ↦
    if hm : m.val < i.val then (strictMonoOn_part1AlphaChain hP hv hα hm hdom hx hy hxy).le
    else by simp [part1AlphaChain_of_ge P S i _ (not_lt.mp hm)]
  exact Finset.sum_lt_sum hle ⟨⟨0, lt_trans hi i.isLt⟩, Finset.mem_univ _,
    strictMonoOn_part1AlphaChain hP hv hα hi hdom hx hy hxy⟩

/-- Perturbed relaxed trajectory generated by a Part 1 speed reduction `εiv` at segment `i`. -/
noncomputable def part1PerturbTraj {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) : RelaxedTraj N :=
  RelaxedTraj.ofVars P
    (fun k ↦ S.v k.succ - part1VelChain P S i εiv k)
    (fun k ↦ if k = i then S.α i - part1AlphaSum P S i εiv
      else S.α k + part1AlphaChain P S i εiv k)
    (fun k ↦ S.β k.succ - part1BetaChain P S i εiv k)

/-- Definitional equation for `Papers.arxiv_2202_06303.part1PerturbTraj`. -/
theorem part1PerturbTraj_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) :
    part1PerturbTraj P S i εiv =
      RelaxedTraj.ofVars P
        (fun k ↦ S.v k.succ - part1VelChain P S i εiv k)
        (fun k ↦ if k = i then S.α i - part1AlphaSum P S i εiv
          else S.α k + part1AlphaChain P S i εiv k)
        (fun k ↦ S.β k.succ - part1BetaChain P S i εiv k) := by rfl

private theorem part1_relaxedWork_orig {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (k : Fin N) :
    P.relaxedSegmentWork (S.v k.succ) (S.β k.castSucc) (S.β k.succ) k = S.F k * P.segLen := by
  rw [isRelaxedFeasible_iff] at hS
  rw [TrainParams.relaxedSegmentWork_def, ← hS.2.2.2.2.2.2.2.2.1 k,
    (hS.2.2.2.2.2.2.2.2.2.1 k).symm]

private theorem part1_perturbWork_pos_idx {N : ℕ} {P : TrainParams N} (hM : P.mass ≠ 0)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) (i : Fin N) (εiv : ℝ)
    {k : Fin N} (hk : 0 < k.val) :
    P.relaxedSegmentWork (S.v k.succ - part1VelChain P S i εiv k)
        (Fin.cases 0 (fun m : Fin N ↦ S.β m.succ - part1BetaChain P S i εiv m) k.castSucc)
        (S.β k.succ - part1BetaChain P S i εiv k) k = S.F k * P.segLen := by
  let n : Fin N := ⟨k.val - 1, by omega⟩
  have hcast : k.castSucc = n.succ := by
    ext; rw [Fin.val_castSucc, Fin.val_succ]; dsimp only [n]; omega
  rw [hcast, Fin.cases_succ]
  have hrec : 0.5 * P.mass * part1BetaChain P S i εiv n =
      (0.5 * P.mass + P.davisC * P.segLen) * part1BetaChain P S i εiv k +
        P.davisB * P.segLen * part1VelChain P S i εiv k := by
    by_cases hki : k.val ≤ i.val
    · have hn_lt : n.val < i.val := by dsimp only [n]; omega
      have hnk : (⟨n.val + 1, by omega⟩ : Fin N) = k := by ext; dsimp only [n]; omega
      rw [part1BetaChain_step P S i εiv hn_lt, hnk, half_mass_mul_part1BetaStep hM]
    · have hk_gt : i.val < k.val := not_le.mp hki
      rw [part1BetaChain_of_gt P S i εiv hk_gt, part1VelChain_of_gt P S i εiv hk_gt]
      rcases eq_or_lt_of_le (show i.val ≤ n.val by dsimp only [n]; omega) with h_eq | h_gt
      · have hni : n = i := Fin.ext h_eq.symm; subst hni; simp
      · rw [part1BetaChain_of_gt P S i εiv h_gt]; ring
  rw [← part1_relaxedWork_orig hS k, hcast, TrainParams.relaxedSegmentWork_def,
    TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def,
    TrainParams.relaxedDavisDrag_def]
  linarith

private theorem part1_sum_alpha_eq {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (εiv : ℝ) :
    (∑ k : Fin N, P.segLen * (if k = i then S.α i - part1AlphaSum P S i εiv
      else S.α k + part1AlphaChain P S i εiv k)) = ∑ k : Fin N, P.segLen * S.α k := by
  have hpt : ∀ k : Fin N,
      (if k = i then S.α i - part1AlphaSum P S i εiv else S.α k + part1AlphaChain P S i εiv k) =
        S.α k + part1AlphaChain P S i εiv k -
          if k = i then part1AlphaSum P S i εiv else 0 := fun k ↦ by
    by_cases hk : k = i
    · simp only [hk, ite_true, part1AlphaChain_of_ge P S i εiv le_rfl]; ring
    · simp [hk]
  calc
    (∑ k : Fin N, P.segLen * (if k = i then S.α i - part1AlphaSum P S i εiv
        else S.α k + part1AlphaChain P S i εiv k))
      = P.segLen * ∑ k : Fin N, (S.α k + part1AlphaChain P S i εiv k -
          if k = i then part1AlphaSum P S i εiv else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k]
    _ = ∑ k : Fin N, P.segLen * S.α k := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [part1AlphaSum_def, Finset.mul_sum]

/-- Part 1 feasible strict-descent lemma: if `S` is relaxed feasible under `P.IsPhysical`, flat
start holds on the first segment with tight initial electrical energy, `1 < S.α i * S.v i.succ`,
and either `i` is the first segment or neither power bound is active at segment `i`, then for a
sufficiently small `εiv > 0` the perturbed trajectory `S̃ = part1PerturbTraj P S i εiv` is relaxed
feasible (preserving full-horizon feasibility if `S` satisfies it), leaves `F_k` unchanged for all
`0 < k.val`, and achieves `S̃.objective < S.objective`. -/
theorem exists_part1_strict_descent {N : ℕ} (hN : 0 < N) {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hE0 : S.E ⟨0, hN⟩ = P.minSegmentEnergy (S.F ⟨0, hN⟩ * P.segLen))
    {i : Fin N} (hstrict : 1 < S.α i * S.v i.succ)
    (hpow : i.val = 0 ∨ (-P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i)) :
    ∃ S' : RelaxedTraj N,
      IsRelaxedFeasible P S' ∧
      (IsFullRelaxedFeasible P S → IsFullRelaxedFeasible P S') ∧
      (∀ k : Fin N, 0 < k.val → S'.F k = S.F k) ∧
      S'.objective < S.objective := by
  have hS_copy := hS
  rw [isRelaxedFeasible_iff] at hS_copy
  rcases hS_copy with ⟨_, hSβ0, hvpos, hβnn, hSα, hSsq, hSβlim, hStime, _, _, hSF, hSP, hSE⟩
  have hv_nn : ∀ m : Fin N, 0 ≤ S.v m.succ := fun m ↦ (hvpos m).le
  have hα_pos : ∀ m : Fin N, 0 < S.α m := fun m ↦ hS.alpha_pos m
  let i₀ : Fin N := ⟨0, hN⟩
  have hW0_pos : 0 < S.F i₀ * P.segLen := firstSegWork_pos_of_flatStart hN hP hS hH0
  let U₁ : Set ℝ := (⋂ n : Fin N, {x : ℝ | n.val < i.val →
      part1BetaChain P S i x n < S.v n.succ ^ 2}) ∩ Set.Iio (S.v i.succ)
  have hU₁_open : IsOpen U₁ := by
    refine (isOpen_iInter_of_finite fun n ↦ ?_).inter isOpen_Iio
    by_cases hn : n.val < i.val
    · simp only [hn, forall_true_left]
      exact isOpen_lt (continuous_part1BetaChain P S i n) continuous_const
    · have heq : {x : ℝ | n.val < i.val → part1BetaChain P S i x n < S.v n.succ ^ 2} =
          Set.univ := by ext x; simp [hn]
      rw [heq]; exact isOpen_univ
  have h0_U₁ : (0 : ℝ) ∈ U₁ := by
    refine ⟨Set.mem_iInter.mpr fun n _ ↦ ?_, hvpos i⟩
    rw [part1BetaChain_zero_eps P hv_nn i n]; exact sq_pos_of_pos (hvpos n)
  have hdom_vel : ∀ x ∈ U₁, ∀ n : Fin N, n.val < i.val →
      part1VelChain P S i x n < S.v n.succ := fun x hx n hn ↦ by
    rw [part1VelChain_eq_step P S i x hn]
    exact sub_lt_self _ (Real.sqrt_pos.mpr (sub_pos.mpr ((Set.mem_iInter.mp hx.1 n) hn)))
  have hcontAt_sum : ContinuousAt (part1AlphaSum P S i) 0 :=
    (continuousOn_part1AlphaSum P S i hdom_vel).continuousAt (IsOpen.mem_nhds hU₁_open h0_U₁)
  let W₀ : ℝ → ℝ := fun x ↦
    P.relaxedSegmentWork (S.v i₀.succ - part1VelChain P S i x i₀) 0
      (S.β i₀.succ - part1BetaChain P S i x i₀) i₀
  have hW₀_cont : Continuous W₀ := by
    have heq : W₀ = fun x ↦ 0.5 * P.mass * (S.β i₀.succ - part1BetaChain P S i x i₀ - 0) +
        (P.davisA + P.davisB * (S.v i₀.succ - part1VelChain P S i x i₀) +
          P.davisC * (S.β i₀.succ - part1BetaChain P S i x i₀)) * P.segLen +
        P.mass * P.gravity * P.altDiff i₀ := by
      funext x; simp only [W₀, TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def]
    rw [heq]
    have hcβ : Continuous (fun x ↦ S.β i₀.succ - part1BetaChain P S i x i₀) :=
      continuous_const.sub (continuous_part1BetaChain P S i i₀)
    have hcv : Continuous (fun x ↦ S.v i₀.succ - part1VelChain P S i x i₀) :=
      continuous_const.sub (continuous_part1VelChain P S i i₀)
    exact ((continuous_const.mul (hcβ.sub continuous_const)).add
      (((continuous_const.add (continuous_const.mul hcv)).add
        (continuous_const.mul hcβ)).mul continuous_const)).add continuous_const
  have hW₀_zero : W₀ 0 = S.F i₀ * P.segLen := by
    simp only [W₀, part1VelChain_zero_eps P hv_nn i i₀, part1BetaChain_zero_eps P hv_nn i i₀,
      sub_zero]
    rw [← hSβ0]; exact part1_relaxedWork_orig hS i₀
  have hprod_ev : ∀ᶠ x in nhds (0 : ℝ),
      1 < (S.v i.succ - x) * (S.α i - part1AlphaSum P S i x) :=
    ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.sub hcontAt_sum)).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show 1 < (S.v i.succ - 0) * (S.α i - part1AlphaSum P S i 0) by
          rw [sub_zero, part1AlphaSum_zero_eps P hv_nn i, sub_zero, mul_comm]; exact hstrict))
  have hW₀_ev : ∀ᶠ x in nhds (0 : ℝ), 0 < W₀ x :=
    hW₀_cont.continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by rw [hW₀_zero]; exact hW0_pos))
  have hpow_ev : ∀ᶠ x in nhds (0 : ℝ),
      i.val = 0 ∨ (-P.maxBrakePower * (S.α i - part1AlphaSum P S i x) < S.F i ∧
        S.F i < P.maxTractPower * (S.α i - part1AlphaSum P S i x)) := by
    rcases hpow with hi0 | ⟨hPlo, hPhi⟩
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inl hi0
    · have h1 : ∀ᶠ x in nhds (0 : ℝ),
          -P.maxBrakePower * (S.α i - part1AlphaSum P S i x) < S.F i :=
        (continuousAt_const.mul (continuousAt_const.sub hcontAt_sum)).eventually
          ((isOpen_lt continuous_id continuous_const).mem_nhds
            (show -P.maxBrakePower * (S.α i - part1AlphaSum P S i 0) < S.F i by
              rw [part1AlphaSum_zero_eps P hv_nn i, sub_zero]; exact hPlo))
      have h2 : ∀ᶠ x in nhds (0 : ℝ),
          S.F i < P.maxTractPower * (S.α i - part1AlphaSum P S i x) :=
        (continuousAt_const.mul (continuousAt_const.sub hcontAt_sum)).eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds
            (show S.F i < P.maxTractPower * (S.α i - part1AlphaSum P S i 0) by
              rw [part1AlphaSum_zero_eps P hv_nn i, sub_zero]; exact hPhi))
      exact (h1.and h2).mono fun _ h ↦ Or.inr h
  have hcomb : ∀ᶠ x in nhds (0 : ℝ), x ∈ U₁ ∧
      1 < (S.v i.succ - x) * (S.α i - part1AlphaSum P S i x) ∧ 0 < W₀ x ∧
      (i.val = 0 ∨ (-P.maxBrakePower * (S.α i - part1AlphaSum P S i x) < S.F i ∧
        S.F i < P.maxTractPower * (S.α i - part1AlphaSum P S i x))) :=
    Filter.Eventually.and (IsOpen.mem_nhds hU₁_open h0_U₁) (hprod_ev.and (hW₀_ev.and hpow_ev))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hcomb
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem_Ico : ε ∈ Set.Ico 0 δ := ⟨hε_pos.le, half_lt_self hδ_pos⟩
  have hIco_ball : ∀ z ∈ Set.Ico 0 δ, z ∈ Metric.ball (0 : ℝ) δ := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; exact hz.2
  have hdom_Ico : ∀ z ∈ Set.Ico 0 δ, ∀ m : Fin N, m.val < i.val →
      part1BetaChain P S i z m < S.v m.succ ^ 2 :=
    fun z hz m hm ↦ Set.mem_iInter.mp (hball (hIco_ball z hz)).1.1 m hm
  obtain ⟨hε_U₁, hε_prod, hε_W₀_pos, hε_pow⟩ := hball (hIco_ball ε hε_mem_Ico)
  have hβ_pos : ∀ m : Fin N, m.val < i.val → 0 < part1BetaChain P S i ε m := fun m hm ↦ by
    have h := strictMonoOn_part1BetaChain hP hv_nn hm hdom_Ico ⟨le_rfl, hδ_pos⟩ hε_mem_Ico hε_pos
    dsimp only at h; rwa [part1BetaChain_zero_eps P hv_nn i m] at h
  have hv_pos_chain : ∀ m : Fin N, m.val ≤ i.val → 0 < part1VelChain P S i ε m := fun m hm ↦ by
    have h := strictMonoOn_part1VelChain hP hv_nn hm hdom_Ico ⟨le_rfl, hδ_pos⟩ hε_mem_Ico hε_pos
    dsimp only at h; rwa [part1VelChain_zero_eps P hv_nn i m] at h
  have hα_pos_chain : ∀ m : Fin N, m.val < i.val → 0 < part1AlphaChain P S i ε m := fun m hm ↦ by
    have h := strictMonoOn_part1AlphaChain hP hvpos hα_pos hm hdom_Ico
      ⟨le_rfl, hδ_pos⟩ hε_mem_Ico hε_pos
    dsimp only at h; rwa [part1AlphaChain_zero_eps P hv_nn i m] at h
  let S' := part1PerturbTraj P S i ε
  have hW₀_lt : W₀ ε < S.F i₀ * P.segLen := by
    rw [← hW₀_zero]
    simp only [W₀, part1VelChain_zero_eps P hv_nn i i₀, part1BetaChain_zero_eps P hv_nn i i₀,
      sub_zero, TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def]
    have hv0_pos : 0 < part1VelChain P S i ε i₀ := hv_pos_chain i₀ (Nat.zero_le _)
    have hβ0_nn : 0 ≤ part1BetaChain P S i ε i₀ :=
      if hi0 : 0 < i.val then (hβ_pos i₀ hi0).le
      else by rw [show i₀ = i from Fin.ext (by dsimp only [i₀]; omega), part1BetaChain_self]
    have h1 : 0 < P.davisB * P.segLen * part1VelChain P S i ε i₀ :=
      mul_pos (mul_pos hP.davisB_pos hP.segLen_pos) hv0_pos
    have h2 : 0 ≤ (0.5 * P.mass + P.davisC * P.segLen) * part1BetaChain P S i ε i₀ :=
      mul_nonneg (add_nonneg hP.half_mass_pos.le (mul_nonneg hP.davisC_pos.le hP.segLen_pos.le))
        hβ0_nn
    linarith
  let W_pert : Fin N → ℝ := fun k ↦
    P.relaxedSegmentWork (S.v k.succ - part1VelChain P S i ε k)
      (Fin.cases 0 (fun m : Fin N ↦ S.β m.succ - part1BetaChain P S i ε m) k.castSucc)
      (S.β k.succ - part1BetaChain P S i ε k) k
  have hW_pert_pos : ∀ k : Fin N, 0 < k.val → W_pert k = S.F k * P.segLen :=
    fun k hk ↦ part1_perturbWork_pos_idx hP.mass_pos.ne' hS i ε hk
  have hv_pert_pos : ∀ k : Fin N, 0 < S.v k.succ - part1VelChain P S i ε k := fun k ↦ by
    rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
    · exact sub_pos.mpr (hdom_vel ε hε_U₁ k hk_lt)
    · rw [Fin.ext hk_eq, part1VelChain_self]; exact sub_pos.mpr hε_U₁.2
    · rw [part1VelChain_of_gt P S i ε hk_gt, sub_zero]; exact hvpos k
  have hsq_pert : ∀ k : Fin N, (S.v k.succ ^ 2 ≤ S.β k.succ) →
      (S.v k.succ - part1VelChain P S i ε k) ^ 2 ≤ S.β k.succ - part1BetaChain P S i ε k := by
    intro k hsq
    rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
    · rw [part1VelChain_eq_step P S i ε hk_lt,
        sub_part1VelStep_sq (hdom_Ico ε hε_mem_Ico k hk_lt).le]
      exact sub_le_sub_right hsq _
    · have hki : k = i := Fin.ext hk_eq
      rw [hki] at hsq ⊢
      rw [part1VelChain_self, part1BetaChain_self, sub_zero]
      exact (show (S.v i.succ - ε) ^ 2 ≤ S.v i.succ ^ 2 by
        nlinarith [sub_pos.mpr hε_U₁.2, hε_pos]).trans hsq
    · rw [part1VelChain_of_gt P S i ε hk_gt, part1BetaChain_of_gt P S i ε hk_gt,
        sub_zero, sub_zero]; exact hsq
  have hS'_feas : IsRelaxedFeasible P S' := by
    dsimp only [S']; rw [part1PerturbTraj_def, isRelaxedFeasible_ofVars_iff hP.segLen_pos]
    refine ⟨hv_pert_pos, ?_, ?_, fun k hk_N ↦ hsq_pert k (hSsq k hk_N), ?_,
      by rw [part1_sum_alpha_eq P S i ε, hStime], ?_, ?_⟩
    · intro k
      by_cases hk_lt : k.val < i.val
      · exact sub_nonneg.mpr ((hdom_Ico ε hε_mem_Ico k hk_lt).le.trans
          (hSsq k (lt_of_le_of_lt hk_lt i.isLt)))
      · rcases eq_or_lt_of_le (not_lt.mp hk_lt) with hk_eq | hk_gt
        · rw [← Fin.ext hk_eq, part1BetaChain_self, sub_zero]; exact hβnn i
        · rw [part1BetaChain_of_gt P S i ε hk_gt, sub_zero]; exact hβnn k
    · intro k; rw [div_le_iff₀ (hv_pert_pos k)]
      by_cases hki : k = i
      · subst hki; simp only [ite_true, part1VelChain_self]; linarith [hε_prod]
      · simp only [hki, ite_false]
        rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
        · rw [part1AlphaChain_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h), mul_comm,
            mul_add_part1AlphaStep (hv_pert_pos k).ne', mul_comm]
          exact hS.one_le_alpha_mul_vel k
        · exact absurd (Fin.ext hk_eq) hki
        · rw [part1AlphaChain_of_ge P S i ε hk_gt.le, part1VelChain_of_gt P S i ε hk_gt,
            add_zero, sub_zero]
          exact hS.one_le_alpha_mul_vel k
    · intro k
      have hβ_nn_k : 0 ≤ part1BetaChain P S i ε k :=
        if hk_lt : k.val < i.val then (hβ_pos k hk_lt).le
        else by
          rcases eq_or_lt_of_le (not_lt.mp hk_lt) with hk_eq | hk_gt
          · rw [← Fin.ext hk_eq, part1BetaChain_self]
          · rw [part1BetaChain_of_gt P S i ε hk_gt]
      linarith [hSβlim k]
    · intro k
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hki₀ : k = i₀ := Fin.ext hk0; rw [hki₀]
        change -P.maxForce ≤ W₀ ε / P.segLen ∧ W₀ ε / P.segLen ≤ P.maxForce
        have hdiv_pos : 0 < W₀ ε / P.segLen := div_pos hε_W₀_pos hP.segLen_pos
        have hdiv_lt : W₀ ε / P.segLen < S.F i₀ := (div_lt_iff₀ hP.segLen_pos).mpr hW₀_lt
        exact ⟨by linarith [hP.maxForce_pos], hdiv_lt.le.trans (hSF i₀).2⟩
      · change -P.maxForce ≤ W_pert k / P.segLen ∧ W_pert k / P.segLen ≤ P.maxForce
        rw [hW_pert_pos k hk_pos, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact hSF k
    · intro k
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hki₀ : k = i₀ := Fin.ext hk0; rw [hki₀]
        have hdiv_pos : 0 < W₀ ε / P.segLen := div_pos hε_W₀_pos hP.segLen_pos
        have hdiv_lt : W₀ ε / P.segLen < S.F i₀ := (div_lt_iff₀ hP.segLen_pos).mpr hW₀_lt
        have hα0_ge : S.α i₀ ≤ (if i₀ = i then S.α i - part1AlphaSum P S i ε
            else S.α i₀ + part1AlphaChain P S i ε i₀) := by
          by_cases h0i : i₀ = i
          · subst h0i
            have hsum0 : part1AlphaSum P S i₀ ε = 0 := by
              rw [part1AlphaSum_def]
              exact Finset.sum_eq_zero fun m _ ↦ part1AlphaChain_of_ge P S i₀ ε (Nat.zero_le m.val)
            simp [hsum0]
          · simp only [h0i, ite_false]
            linarith [hα_pos_chain i₀ (Nat.pos_of_ne_zero fun h0 ↦ h0i (Fin.ext h0.symm))]
        change -P.maxBrakePower * _ ≤ W₀ ε / P.segLen ∧ W₀ ε / P.segLen ≤ P.maxTractPower * _
        refine ⟨?_, hdiv_lt.le.trans ((hSP i₀).2.trans
          (mul_le_mul_of_nonneg_left hα0_ge hP.maxTractPower_pos.le))⟩
        have hneg : -P.maxBrakePower * (if i₀ = i then S.α i - part1AlphaSum P S i ε
            else S.α i₀ + part1AlphaChain P S i ε i₀) < 0 := by
          nlinarith [hP.maxBrakePower_pos, hα_pos i₀]
        linarith
      · change -P.maxBrakePower * _ ≤ W_pert k / P.segLen ∧
          W_pert k / P.segLen ≤ P.maxTractPower * _
        rw [hW_pert_pos k hk_pos, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        by_cases hki : k = i
        · subst hki; simp only [ite_true]
          rcases hε_pow with hi0 | ⟨hlo, hhi⟩
          · omega
          · exact ⟨hlo.le, hhi.le⟩
        · simp only [hki, ite_false]
          have hαc_nn : 0 ≤ part1AlphaChain P S i ε k :=
            if hk_lt : k.val < i.val then (hα_pos_chain k hk_lt).le
            else by rw [part1AlphaChain_of_ge P S i ε (not_lt.mp hk_lt)]
          exact ⟨by nlinarith [(hSP k).1, hP.maxBrakePower_pos],
            by nlinarith [(hSP k).2, hP.maxTractPower_pos]⟩
  refine ⟨S', hS'_feas, fun hfull ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [isFullRelaxedFeasible_iff] at hfull ⊢
    refine ⟨hS'_feas, fun k ↦ ?_⟩
    simpa [S', part1PerturbTraj_def] using hsq_pert k (hfull.2 k)
  · simp only [S', part1PerturbTraj_def, RelaxedTraj.ofVars_F]
    change W_pert k / P.segLen = S.F k
    rw [hW_pert_pos k hk, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
  · rw [RelaxedTraj.objective_def, RelaxedTraj.objective_def]
    have hE_le : ∀ k ∈ Finset.univ, S'.E k ≤ S.E k := fun k _ ↦ by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hki₀ : k = i₀ := Fin.ext hk0; rw [hki₀]
        simp only [S', part1PerturbTraj_def, RelaxedTraj.ofVars_E]
        change P.minSegmentEnergy (W₀ ε) ≤ S.E i₀; rw [hE0]
        exact (P.strictMono_minSegmentEnergy hP.tractEff_pos hP.brakeEff_pos hW₀_lt).le
      · simp only [S', part1PerturbTraj_def, RelaxedTraj.ofVars_E]
        change P.minSegmentEnergy (W_pert k) ≤ S.E k
        rw [hW_pert_pos k hk_pos, TrainParams.minSegmentEnergy_def]
        exact max_le (hSE k).1 (hSE k).2
    have hE0_lt : S'.E i₀ < S.E i₀ := by
      simp only [S', part1PerturbTraj_def, RelaxedTraj.ofVars_E]
      change P.minSegmentEnergy (W₀ ε) < S.E i₀; rw [hE0]
      exact P.strictMono_minSegmentEnergy hP.tractEff_pos hP.brakeEff_pos hW₀_lt
    exact Finset.sum_lt_sum hE_le ⟨i₀, Finset.mem_univ i₀, hE0_lt⟩

/-! ### 4. Sharp Part 1 Hyperbolic Exactness Theorems -/

/-- Sharp Part 1 hyperbolic exactness `S.α i * S.v i.succ = 1` at segment `i` for any literal
relaxed optimum under `P.IsPhysical`, flat start, and either `i.val = 0` or strict power-boundary
slack at segment `i`. -/
theorem alpha_mul_vel_eq_one_of_isRelaxedOptimal {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) (i : Fin N)
    (hpow : i.val = 0 ∨ (-P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i)) :
    S.α i * S.v i.succ = 1 := by
  by_contra hne
  have hgt : 1 < S.α i * S.v i.succ := lt_of_le_of_ne (hopt.1.one_le_alpha_mul_vel i) (Ne.symm hne)
  obtain ⟨S', hS', _, _, hlt⟩ := exists_part1_strict_descent hN hP hopt.1 hH0
    (E_eq_minSegmentEnergy_of_isRelaxedOptimal hP.segLen_pos hopt ⟨0, hN⟩) hgt hpow
  exact (hlt.trans_le (hopt.2 S' hS')).false

/-- Sharp Part 1 hyperbolic exactness `S.α i * S.v i.succ = 1` at segment `i` for any full-horizon
relaxed optimum under `P.IsPhysical`, flat start, and either `i.val = 0` or strict power-boundary
slack at segment `i`. -/
theorem alpha_mul_vel_eq_one_of_isFullRelaxedOptimal {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) (i : Fin N)
    (hpow : i.val = 0 ∨ (-P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i)) :
    S.α i * S.v i.succ = 1 := by
  by_contra hne
  have hgt : 1 < S.α i * S.v i.succ :=
    lt_of_le_of_ne (hopt.1.1.one_le_alpha_mul_vel i) (Ne.symm hne)
  obtain ⟨S', _, hS'full, _, hlt⟩ := exists_part1_strict_descent hN hP hopt.1.1 hH0
    (E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt ⟨0, hN⟩) hgt hpow
  exact (hlt.trans_le (hopt.2 S' (hS'full hopt.1))).false

/-- Unconditional Part 1 hyperbolic exactness on the first segment for any optimal solution of the
literal relaxed EETC formulation under physical parameters and flat start. -/
theorem alpha_mul_vel_eq_one_zero_of_isRelaxedOptimal {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) :
    S.α ⟨0, hN⟩ * S.v (⟨0, hN⟩ : Fin N).succ = 1 :=
  alpha_mul_vel_eq_one_of_isRelaxedOptimal hN hP hopt hH0 ⟨0, hN⟩ (Or.inl rfl)

/-- Unconditional Part 1 hyperbolic exactness on the first segment for any optimal solution of the
full-horizon relaxed EETC formulation under physical parameters and flat start. -/
theorem alpha_mul_vel_eq_one_zero_of_isFullRelaxedOptimal {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) :
    S.α ⟨0, hN⟩ * S.v (⟨0, hN⟩ : Fin N).succ = 1 :=
  alpha_mul_vel_eq_one_of_isFullRelaxedOptimal hN hP hopt hH0 ⟨0, hN⟩ (Or.inl rfl)

/-- Global reciprocal-speed exactness `∀ i, S.α i = 1 / S.v i.succ` at any literal relaxed optimum
whose non-initial segments satisfy strict power-boundary slack. -/
theorem alpha_eq_inv_vel_of_isRelaxedOptimal {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hpow : ∀ i : Fin N, 0 < i.val →
      -P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i)
    (i : Fin N) : S.α i = 1 / S.v i.succ := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  exact eq_one_div_of_mul_eq_one_left
    (alpha_mul_vel_eq_one_of_isRelaxedOptimal hN hP hopt (hH0 hN) i
      ((Nat.eq_zero_or_pos i.val).imp id (hpow i)))

/-- Global reciprocal-speed exactness `∀ i, S.α i = 1 / S.v i.succ` at any full-horizon relaxed
optimum whose non-initial segments satisfy strict power-boundary slack. -/
theorem alpha_eq_inv_vel_of_isFullRelaxedOptimal {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hpow : ∀ i : Fin N, 0 < i.val →
      -P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i)
    (i : Fin N) : S.α i = 1 / S.v i.succ := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  exact eq_one_div_of_mul_eq_one_left
    (alpha_mul_vel_eq_one_of_isFullRelaxedOptimal hN hP hopt (hH0 hN) i
      ((Nat.eq_zero_or_pos i.val).imp id (hpow i)))

/-! ### 5. Counterexample for Power-Boundary Saturation on Steep Downhill -/

/-- Two-segment physical train parameters with a flat first segment and steep downhill second
segment demonstrating power-boundary saturation (`-P_{b,\max} \alpha_2 = F_2`) and strict
hyperbolic relaxation gap `1 < \alpha_2 v_2` at the global optimum. -/
def part1CounterParams : TrainParams 2 where
  segLen := 1
  totalTime := 2
  mass := 2
  gravity := 15
  altDiff := ![0, -5]
  davisA := 1
  davisB := 10
  davisC := 1
  maxForce := 500
  maxBrakePower := 20
  maxTractPower := 500
  tractEff := 1
  brakeEff := 1
  speedLimit := ![10, 7]

/-- Definitional equation for `Papers.arxiv_2202_06303.part1CounterParams`. -/
theorem part1CounterParams_def :
    part1CounterParams =
      ⟨1, 2, 2, 15, ![0, -5], 1, 10, 1, 500, 20, 500, 1, 1, ![10, 7]⟩ := by rfl

/-- `part1CounterParams` satisfies every physical positivity and efficiency condition. -/
theorem part1CounterParams_isPhysical : part1CounterParams.IsPhysical := by
  rw [part1CounterParams_def, TrainParams.isPhysical_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- `part1CounterParams` satisfies the flat-start hypothesis `M g \Delta H_1 = 0`. -/
theorem part1CounterParams_flatStart :
    part1CounterParams.mass * part1CounterParams.gravity *
      part1CounterParams.altDiff ⟨0, by decide⟩ = 0 := by
  rw [part1CounterParams_def]; norm_num

/-- Explicit full-horizon relaxed witness for `part1CounterParams` achieving objective `-9 / 2`
while satisfying `v_2^2 < \beta_2` strictly (`36 < 145 / 4`). -/
noncomputable def part1CounterRelaxedWitness : RelaxedTraj 2 :=
  RelaxedTraj.ofVars part1CounterParams ![1, 6] ![1, 1] ![1, 145 / 4]

/-- Definitional equation for `Papers.arxiv_2202_06303.part1CounterRelaxedWitness`. -/
theorem part1CounterRelaxedWitness_def :
    part1CounterRelaxedWitness =
      RelaxedTraj.ofVars part1CounterParams ![1, 6] ![1, 1] ![1, 145 / 4] := by rfl

private theorem fin2_cases_castSucc_one (v : Fin 2 → ℝ) :
    Fin.cases (motive := fun _ ↦ ℝ) 0 v (⟨1, by decide⟩ : Fin 2).castSucc = v 0 := by rfl

private theorem fin2_cases_castSucc_one' (v : Fin 2 → ℝ) :
    Fin.cases (motive := fun _ ↦ ℝ) 0 v (1 : Fin 2).castSucc = v 0 := by rfl

private theorem part1Counter_nonconvex_feasible :
    IsNonconvexFeasible part1CounterParams
      (NonconvexTraj.ofSpeeds part1CounterParams ![7 / 13, 7]) := by
  rw [isNonconvexFeasible_ofSpeeds_iff part1CounterParams_isPhysical.segLen_pos]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [part1CounterParams_def]
  · simp only [Fin.sum_univ_two, part1CounterParams_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · fin_cases i
    · norm_num [part1CounterParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def]
    · rw [fin2_cases_castSucc_one]
      norm_num [part1CounterParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def]
  · fin_cases i
    · norm_num [part1CounterParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def]
    · rw [fin2_cases_castSucc_one]
      norm_num [part1CounterParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def]

private theorem part1Counter_relaxed_witness_props :
    IsFullRelaxedFeasible part1CounterParams part1CounterRelaxedWitness ∧
      part1CounterRelaxedWitness.v 2 ^ 2 < part1CounterRelaxedWitness.β 2 ∧
      part1CounterRelaxedWitness.objective = -9 / 2 := by
  have hfeas : IsFullRelaxedFeasible part1CounterParams part1CounterRelaxedWitness := by
    rw [part1CounterRelaxedWitness_def,
      isFullRelaxedFeasible_ofVars_iff part1CounterParams_isPhysical.segLen_pos]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [part1CounterParams_def]
    · simp only [Fin.sum_univ_two, part1CounterParams_def, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · fin_cases i
      · norm_num [part1CounterParams_def, TrainParams.relaxedSegmentWork_def,
          TrainParams.relaxedDavisDrag_def]
      · rw [fin2_cases_castSucc_one]
        norm_num [part1CounterParams_def, TrainParams.relaxedSegmentWork_def,
          TrainParams.relaxedDavisDrag_def]
    · fin_cases i
      · norm_num [part1CounterParams_def, TrainParams.relaxedSegmentWork_def,
          TrainParams.relaxedDavisDrag_def]
      · rw [fin2_cases_castSucc_one]
        norm_num [part1CounterParams_def, TrainParams.relaxedSegmentWork_def,
          TrainParams.relaxedDavisDrag_def]
  refine ⟨hfeas, ?_, ?_⟩
  · change part1CounterRelaxedWitness.v (1 : Fin 2).succ ^ 2 <
      part1CounterRelaxedWitness.β (1 : Fin 2).succ
    simp only [part1CounterRelaxedWitness_def, RelaxedTraj.ofVars_v_succ,
      RelaxedTraj.ofVars_beta_succ, Matrix.cons_val_one]; norm_num
  · simp only [part1CounterRelaxedWitness_def, RelaxedTraj.objective_def, Fin.sum_univ_two,
      RelaxedTraj.ofVars_E, part1CounterParams_def, TrainParams.minSegmentEnergy_def,
      TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def]
    rw [fin2_cases_castSucc_one']; norm_num

private theorem part1Counter_exact_lower_bound {S : RelaxedTraj 2}
    (hS : IsRelaxedFeasible part1CounterParams S) (heq : S.α 1 * S.v 2 = 1) :
    -4 < S.objective := by
  have hS0 := hS; rw [isRelaxedFeasible_iff] at hS
  rcases hS with ⟨_, hβ0, hvpos, hβnn, _, _, hβlim, htime, hfd, hwork, _, hP, hE⟩
  have hα1_pos : 0 < S.α 1 := hS0.alpha_pos 1
  have hv1_pos : 0 < S.v 1 := hvpos 0
  have hv2_pos : 0 < S.v 2 := hvpos 1
  have hβ1_nn : 0 ≤ S.β 1 := hβnn 0
  have hβ2_lim : S.β 2 ≤ 49 := by
    have h := hβlim 1
    simp only [part1CounterParams_def, Fin.succ_one_eq_two, Matrix.cons_val_one] at h
    norm_num at h; exact h
  have htime' : S.α 0 + S.α 1 = 2 := by
    simpa [Fin.sum_univ_two, part1CounterParams_def] using htime
  have hα1_lt : S.α 1 < 2 := by linarith [hS0.alpha_pos 0]
  have h2v2_gt : 1 < 2 * S.v 2 := by nlinarith [mul_lt_mul_of_pos_right hα1_lt hv2_pos]
  have hF0_eq : S.F 0 = 2 * S.β 1 + 10 * S.v 1 + 1 := by
    have hw := hwork 0; have hfd0 := hfd 0
    simp only [part1CounterParams_def, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, TrainParams.relaxedDavisDrag_def] at hw hfd0
    linarith [hβ0]
  have hF1_eq : S.F 1 = 2 * S.β 2 - S.β 1 + 10 * S.v 2 - 149 := by
    have hw := hwork 1; have hfd1 := hfd 1
    have hc1 : (1 : Fin 2).castSucc = 1 := rfl
    have hs1 : (1 : Fin 2).succ = 2 := rfl
    rw [hc1, hs1] at hw; rw [hs1] at hfd1
    simp only [part1CounterParams_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      TrainParams.relaxedDavisDrag_def] at hw hfd1
    linarith
  have hP1_lo : -20 * S.α 1 ≤ S.F 1 := by simpa [part1CounterParams_def] using (hP 1).1
  have hquad1 : -20 ≤ S.F 1 * S.v 2 := by nlinarith [mul_le_mul_of_nonneg_right hP1_lo hv2_pos.le]
  have hquad2 : S.F 1 * S.v 2 ≤ 10 * S.v 2 ^ 2 - 51 * S.v 2 :=
    by have := mul_le_mul_of_nonneg_right (show S.F 1 ≤ 10 * S.v 2 - 51 by linarith) hv2_pos.le
       linarith
  have hfac : 0 ≤ 5 * (2 * S.v 2 - 1) * (S.v 2 - 4) := by nlinarith
  have hv2_ge : 4 ≤ S.v 2 := by nlinarith
  have hα1_le : S.α 1 ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hv2_ge hα1_pos.le; linarith
  have hE0 : S.F 0 ≤ S.E 0 := by simpa [part1CounterParams_def] using (hE 0).1
  have hE1 : S.F 1 ≤ S.E 1 := by simpa [part1CounterParams_def] using (hE 1).2
  have hobj : S.objective = S.E 0 + S.E 1 := by
    simp [RelaxedTraj.objective_def, Fin.sum_univ_two]
  have hF0_gt : 1 < S.F 0 := by nlinarith
  linarith

/-- Concrete steep-downhill counterexample to unconditional hyperbolic exactness on segment `1`
(`0`-indexed) when regenerative braking power saturates:
1. Both the nonconvex problem and the literal/full-horizon relaxed problems attain global optima;
2. Every literal (resp. full-horizon) relaxed optimum `S₂` strictly violates `α₁ v₂ = 1`,
   saturates regenerative braking power `-P_{b,\max} α₁ = F₁` at segment `1`, and achieves a
   strictly lower objective than every nonconvex feasible trajectory. -/
theorem part1Counterexample :
    (∃ S₁ : NonconvexTraj 2, IsNonconvexOptimal part1CounterParams S₁) ∧
      (∃ S₂ : RelaxedTraj 2, IsRelaxedOptimal part1CounterParams S₂) ∧
      (∃ S₂ : RelaxedTraj 2, IsFullRelaxedOptimal part1CounterParams S₂) ∧
      (∀ S₂ : RelaxedTraj 2, IsRelaxedOptimal part1CounterParams S₂ →
        1 < S₂.α 1 * S₂.v 2 ∧
        S₂.F 1 = -part1CounterParams.maxBrakePower * S₂.α 1 ∧
        ∀ S₁ : NonconvexTraj 2, IsNonconvexFeasible part1CounterParams S₁ →
          S₂.objective < S₁.objective) ∧
      (∀ S₂ : RelaxedTraj 2, IsFullRelaxedOptimal part1CounterParams S₂ →
        1 < S₂.α 1 * S₂.v 2 ∧
        S₂.F 1 = -part1CounterParams.maxBrakePower * S₂.α 1 ∧
        ∀ S₁ : NonconvexTraj 2, IsNonconvexFeasible part1CounterParams S₁ →
          S₂.objective < S₁.objective) := by
  obtain ⟨hw_full, _, hw_obj⟩ := part1Counter_relaxed_witness_props
  have h_gap_common : ∀ S₂ : RelaxedTraj 2, IsRelaxedFeasible part1CounterParams S₂ →
      S₂.objective ≤ -9 / 2 → 1 < S₂.α 1 * S₂.v 2 ∧ S₂.F 1 < 0 ∧
      ∀ S₁ : NonconvexTraj 2, IsNonconvexFeasible part1CounterParams S₁ →
        S₂.objective < S₁.objective := by
    intro S₂ hS₂ hobj₂
    have hgt : 1 < S₂.α 1 * S₂.v 2 := lt_of_le_of_ne (hS₂.one_le_alpha_mul_vel 1)
      (fun heq ↦ by linarith [part1Counter_exact_lower_bound hS₂ heq.symm])
    have hS₂_copy := hS₂; rw [isRelaxedFeasible_iff] at hS₂_copy
    rcases hS₂_copy with ⟨_, hβ0, hvpos, hβnn, _, _, _, _, hfd, hwork, _, _, hE⟩
    have hF0_eq : S₂.F 0 = 2 * S₂.β 1 + 10 * S₂.v 1 + 1 := by
      have hw := hwork 0; have hfd0 := hfd 0
      simp only [part1CounterParams_def, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, TrainParams.relaxedDavisDrag_def] at hw hfd0
      linarith [hβ0]
    have hE0 : S₂.F 0 ≤ S₂.E 0 := by simpa [part1CounterParams_def] using (hE 0).1
    have hE1 : S₂.F 1 ≤ S₂.E 1 := by simpa [part1CounterParams_def] using (hE 1).2
    have hobj_sum : S₂.objective = S₂.E 0 + S₂.E 1 := by
      simp [RelaxedTraj.objective_def, Fin.sum_univ_two]
    have hv1_pos : 0 < S₂.v 1 := hvpos 0
    have hβ1_nn : 0 ≤ S₂.β 1 := hβnn 0
    have hF0_gt : 1 < S₂.F 0 := by nlinarith
    refine ⟨hgt, by linarith, fun S₁ hS₁ ↦ ?_⟩
    have hv2_S₁ : 0 < S₁.v 2 := (hS₁.2.1 1).1
    have hlt1 : S₁.toRelaxedTraj.α 1 * S₁.toRelaxedTraj.v 2 = 1 := by
      simp only [NonconvexTraj.toRelaxedTraj_alpha, NonconvexTraj.toRelaxedTraj_v]
      change 1 / S₁.v 2 * S₁.v 2 = 1; field_simp [hv2_S₁.ne']
    have hS₁_lb := part1Counter_exact_lower_bound hS₁.isRelaxedFeasible_toRelaxedTraj hlt1
    have hobj_eq : S₁.toRelaxedTraj.objective = S₁.objective := S₁.toRelaxedTraj_objective
    linarith
  have h_sat : ∀ S₂ : RelaxedTraj 2, IsRelaxedFeasible part1CounterParams S₂ → S₂.F 1 < 0 →
      ¬ (-part1CounterParams.maxBrakePower * S₂.α 1 < S₂.F 1 ∧
        S₂.F 1 < part1CounterParams.maxTractPower * S₂.α 1) →
      S₂.F 1 = -part1CounterParams.maxBrakePower * S₂.α 1 := fun S₂ hS₂ hF1 hnot ↦ by
    have hhi : S₂.F 1 < part1CounterParams.maxTractPower * S₂.α 1 :=
      lt_trans hF1 (mul_pos part1CounterParams_isPhysical.maxTractPower_pos (hS₂.alpha_pos 1))
    by_contra hne
    exact hnot ⟨lt_of_le_of_ne (hS₂.2.2.2.2.2.2.2.2.2.2.2.1 1).1 (Ne.symm hne), hhi⟩
  refine ⟨exists_isNonconvexOptimal_of_feasible part1CounterParams_isPhysical
      ⟨_, part1Counter_nonconvex_feasible⟩,
    exists_isRelaxedOptimal_of_feasible part1CounterParams_isPhysical ⟨_, hw_full.1⟩,
    exists_isFullRelaxedOptimal_of_feasible part1CounterParams_isPhysical ⟨_, hw_full⟩, ?_, ?_⟩
  · intro S₂ hopt₂
    obtain ⟨hgt, hF1, hgap⟩ := h_gap_common S₂ hopt₂.1
      (by rw [← hw_obj]; exact hopt₂.2 part1CounterRelaxedWitness hw_full.1)
    exact ⟨hgt, h_sat S₂ hopt₂.1 hF1 fun hpow ↦ hgt.ne'
      (alpha_mul_vel_eq_one_of_isRelaxedOptimal (by decide) part1CounterParams_isPhysical
        hopt₂ part1CounterParams_flatStart 1 (Or.inr hpow)), hgap⟩
  · intro S₂ hopt₂
    obtain ⟨hgt, hF1, hgap⟩ := h_gap_common S₂ hopt₂.1.1
      (by rw [← hw_obj]; exact hopt₂.2 part1CounterRelaxedWitness hw_full)
    exact ⟨hgt, h_sat S₂ hopt₂.1.1 hF1 fun hpow ↦ hgt.ne'
      (alpha_mul_vel_eq_one_of_isFullRelaxedOptimal (by decide) part1CounterParams_isPhysical
        hopt₂ part1CounterParams_flatStart 1 (Or.inr hpow)), hgap⟩

/-- The witness `part1CounterRelaxedWitness` is full-horizon feasible, satisfies the terminal
strict quadratic gap `(v 2)^2 < β 2`, and achieves objective `-9 / 2`. -/
theorem part1CounterRelaxedWitness_spec :
    IsFullRelaxedFeasible part1CounterParams part1CounterRelaxedWitness ∧
      part1CounterRelaxedWitness.v 2 ^ 2 < part1CounterRelaxedWitness.β 2 ∧
      part1CounterRelaxedWitness.objective = -9 / 2 :=
  part1Counter_relaxed_witness_props

end Papers.arxiv_2202_06303
