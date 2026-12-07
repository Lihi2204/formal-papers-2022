module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.Algorithm
public import Papers.arxiv_2208_12094.DecreaseBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Algorithmic Parameter Bounds, Radius Growth, and Unrepaired `(LB)`

Formalization of four counterexamples witnessing compiled-source falsehoods in Manuel Berkemeier
and Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using
Inexact Gradients* (`arXiv:2208.12094v2`):

1. **`cDelta_one_counterexample`**: allowing `c_Δ = 1`
   puts `x + n` on the boundary of the Euclidean trust-region ball so every nonzero feasible
   tangential step leaves the ball, forcing `σ = 0` and refuting `AssSufficientDecrease`.
2. **`step6_max_counterexample`** (Step 7 radius growth update, `.tex:1442-1450`):
   `Δ̄_{k+1} ∈ [Δ_k, max {γ_2 Δ_k, Δ_max}]` allows `Δ̄_{k+1} > Δ_max` whenever
   `γ_2 Δ_k > Δ_max`.
3. **`eps_theta_zero_counterexample`** (criticality-test infeasibility threshold): setting
   `ε_θ = 0` makes `θ_k < ε_θ` unsatisfiable (`θ ≥ 0`), preventing entry into the Criticality
   Routine and breaking `min ε_χ (Δ_k / M) ≤ χ_k`.
4. **`del_bounded_infinite_filter_counterexample`**: a genuine 3D `TrustRegionFilterRun`
   satisfying all standing assumptions with `filterIndices.Infinite` and `1 / 2 < χ_{2, k}` for
   all `k ∈ filterIndices` (where `(LB)` fails only on rejected predecessors `2r ∉ acceptIndices`),
   refuting the literal non-restoration, positive-radius-bound, and `{k_ℓ} ⊆ filterIndices`
   convergence claims without `(LB)` at rejected predecessors.
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section BasicCounterexamples

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private def cDeltaProb : MultiobjectiveProblem 2 1 1 0 where
  obj _ x := x 1
  eqCon _ x := x 0
  ineqCon j _ := Fin.elim0 j

private lemma grad_cDeltaProb_obj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (cDeltaProb.obj 0) x = WithLp.toLp 2 ![0, 1] := by
  have hf : HasFDerivAt (cDeltaProb.obj 0) (proj2 1) x := (proj2 1).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hf.fderiv]
  ext d; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; simp [proj2]

private lemma grad_cDeltaProb_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (cDeltaProb.eqCon 0) x = WithLp.toLp 2 ![1, 0] := by
  have hf : HasFDerivAt (cDeltaProb.eqCon 0) (proj2 0) x := (proj2 0).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hf.fderiv]
  ext d; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; simp [proj2]

private lemma cDeltaProb_mem_linFeas_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ approxLinearizedFeasibleSet cDeltaProb.eqCon cDeltaProb.ineqCon x ↔ y 0 = 0 := by
  rw [mem_approxLinearizedFeasibleSet_iff]
  constructor
  · rintro ⟨hEq, _⟩
    have h0 := hEq 0
    rw [grad_cDeltaProb_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      at h0
    simp only [cDeltaProb, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply] at h0
    linarith
  · intro hy0
    refine ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [grad_cDeltaProb_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [cDeltaProb, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, hy0]
    ring

/-- **Counterexample to `c_Δ = 1`**:
on `f(x₁, x₂) = x₂`, `h(x₁, x₂) = x₁`, at `x = (1, 0)` with `Δ = 1` and `c_Δ = 1`,
`n = (-1, 0)` is the unique compatible normal step and `d = (0, -1)` is a tangential minimizer
with `ω₂ = 1`, yet every feasible trial step `x + n + σ d` in `B₂(x; 1)` forces `σ = 0`, yielding
zero model decrease and violating `AssSufficientDecrease` for every `c_sd > 0`, `W ≥ 1`. -/
theorem cDelta_one_counterexample :
    let prob : MultiobjectiveProblem 2 1 1 0 :=
      { obj := fun _ x ↦ x 1
        eqCon := fun _ x ↦ x 0
        ineqCon := fun j _ ↦ Fin.elim0 j }
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let nStep : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let L := approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x
    IsNormalStep prob.eqCon prob.ineqCon x nStep ∧
      IsCompatibleNormalStep 1 1 (1 / 2) (normTwoSeminorm 2) 1 nStep ∧
      IsTangentialMinimizer prob.obj (x + nStep) L (normTwoSeminorm 2) d ∧
      critVal prob.obj (x + nStep) L (normTwoSeminorm 2) = 1 ∧
      (∀ σ : ℝ, 0 ≤ σ →
        x + (nStep + σ • d) ∈ L ∩ trustRegionBall (normTwoSeminorm 2) x 1 → σ = 0) ∧
      ∀ cSd > 0, ∀ W ≥ 1, ∀ σ : ℝ, 0 ≤ σ →
        x + (nStep + σ • d) ∈ L ∩ trustRegionBall (normTwoSeminorm 2) x 1 →
          ¬ (cSd * critVal prob.obj (x + nStep) L (normTwoSeminorm 2) *
              min (critVal prob.obj (x + nStep) L (normTwoSeminorm 2) / W) (min 1 1) ≤
            maxScalar prob.obj (x + nStep) -
              maxScalar prob.obj (x + (nStep + σ • d))) := by
  dsimp only
  change let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let nStep : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let L := approxLinearizedFeasibleSet cDeltaProb.eqCon cDeltaProb.ineqCon x
    IsNormalStep cDeltaProb.eqCon cDeltaProb.ineqCon x nStep ∧ _
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let nStep : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let L := approxLinearizedFeasibleSet cDeltaProb.eqCon cDeltaProb.ineqCon x
  have hnorm_n : ‖nStep‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [nStep, Fin.sum_univ_two]
  have hn_step : IsNormalStep cDeltaProb.eqCon cDeltaProb.ineqCon x nStep := by
    rw [isNormalStep_iff, cDeltaProb_mem_linFeas_iff]
    refine ⟨by simp [x, nStep], fun v hv ↦ ?_⟩
    rw [cDeltaProb_mem_linFeas_iff] at hv
    have hv0 : v 0 = -1 := by
      have h0 : (x + v) 0 = 0 := hv
      simp only [x, PiLp.add_apply, Matrix.cons_val_zero] at h0; linarith
    rw [hnorm_n, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hv0]
    nlinarith [sq_nonneg (v 1)]
  have hcomp : IsCompatibleNormalStep 1 1 (1 / 2) (normTwoSeminorm 2) 1 nStep := by
    rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply, hnorm_n]; norm_num
  have hcrit : critVal cDeltaProb.obj (x + nStep) L (normTwoSeminorm 2) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [critVal_def]
      have hbd := critRadiusVal_le_norm_gradient_mul (mf := cDeltaProb.obj)
        ((cDeltaProb_mem_linFeas_iff x (x + nStep)).mpr (by simp [x, nStep]))
        (isEquivNorm_normTwoSeminorm 2) zero_le_one (0 : Fin 1)
      have hgn : ‖gradient (cDeltaProb.obj 0) (x + nStep)‖ = 1 := by
        rw [grad_cDeltaProb_obj, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      rw [hgn, one_mul, one_mul] at hbd; exact hbd
    · have hd_norm : ‖d‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [d, Fin.sum_univ_two]
      have hd_L : x + nStep + d ∈ L := by
        rw [cDeltaProb_mem_linFeas_iff]; simp [x, nStep, d]
      have hneg := neg_max_inner_le_critRadiusVal (mf := cDeltaProb.obj)
        (isEquivNorm_normTwoSeminorm 2) hd_L (by rw [normTwoSeminorm_apply, hd_norm])
      have hval : -(Finset.univ.sup' Finset.univ_nonempty
          fun l : Fin 1 ↦ ⟪gradient (cDeltaProb.obj l) (x + nStep), d⟫_ℝ) = 1 := by
        have hsup : (Finset.univ.sup' Finset.univ_nonempty
            fun l : Fin 1 ↦ ⟪gradient (cDeltaProb.obj l) (x + nStep), d⟫_ℝ) =
            ⟪gradient (cDeltaProb.obj 0) (x + nStep), d⟫_ℝ := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro l _
            obtain rfl : l = 0 := Subsingleton.elim l 0; exact le_rfl
          · exact Finset.le_sup' (fun l : Fin 1 ↦ ⟪gradient (cDeltaProb.obj l) (x + nStep), d⟫_ℝ)
              (Finset.mem_univ (0 : Fin 1))
        rw [hsup, grad_cDeltaProb_obj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]
        simp [d]
      rw [← critVal_def, hval] at hneg; exact hneg
  have htang : IsTangentialMinimizer cDeltaProb.obj (x + nStep) L (normTwoSeminorm 2) d := by
    rw [isTangentialMinimizer_iff]
    refine ⟨?_, by rw [normTwoSeminorm_apply, EuclideanSpace.norm_eq]; simp [d, Fin.sum_univ_two],
      ?_⟩
    · rw [cDeltaProb_mem_linFeas_iff]; simp [x, nStep, d]
    · rw [hcrit]
      have hsup : (Finset.univ.sup' Finset.univ_nonempty
          fun l : Fin 1 ↦ ⟪gradient (cDeltaProb.obj l) (x + nStep), d⟫_ℝ) =
          ⟪gradient (cDeltaProb.obj 0) (x + nStep), d⟫_ℝ := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro l _
          obtain rfl : l = 0 := Subsingleton.elim l 0; exact le_rfl
        · exact Finset.le_sup' (fun l : Fin 1 ↦ ⟪gradient (cDeltaProb.obj l) (x + nStep), d⟫_ℝ)
            (Finset.mem_univ (0 : Fin 1))
      rw [hsup, grad_cDeltaProb_obj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [d]
  have hσ_zero : ∀ σ : ℝ, 0 ≤ σ →
      x + (nStep + σ • d) ∈ L ∩ trustRegionBall (normTwoSeminorm 2) x 1 → σ = 0 := by
    intro σ hσ ⟨_, hball⟩
    rw [mem_trustRegionBall_iff, normTwoSeminorm_apply, add_sub_cancel_left] at hball
    have hsq : ‖nStep + σ • d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (nStep + σ • d)]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nStep, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg σ]
  refine ⟨hn_step, hcomp, htang, hcrit, hσ_zero, fun cSd hcSd W hW σ hσ hmem hdec ↦ ?_⟩
  have hcrit' : critVal (fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 1) (x + nStep)
      (approxLinearizedFeasibleSet (fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0)
        (fun j _ ↦ Fin.elim0 j) x) (normTwoSeminorm 2) = 1 := hcrit
  obtain rfl := hσ_zero σ hσ hmem
  rw [zero_smul, add_zero, hcrit', sub_self] at hdec
  have hpos : 0 < cSd * 1 * min (1 / W) (min (1 : ℝ) 1) :=
    mul_pos (mul_pos hcSd zero_lt_one)
      (lt_min (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hW))
        (lt_min zero_lt_one zero_lt_one))
  linarith

/-- **Counterexample to trust-region radius growth cap (Step 7, `.tex:1442-1450`, `max` vs `min`)**:
the iterate update writes `Δ̄_{k+1} ∈ [Δ_k, max {γ_2 Δ_k, Δ_max}]`; for `γ_2 = 2`, `Δ_max = 1`,
and `Δ_k = 3 / 4`, choosing `Δ̄_{k+1} = 5 / 4` satisfies `Δ_k ≤ Δ̄_{k+1} ≤ max (γ_2 Δ_k) Δ_max`
yet violates `Δ̄_{k+1} ≤ Δ_max`. -/
theorem step6_max_counterexample :
    ∃ γ₂ ΔMax Δ ΔBarNext : ℝ,
      1 ≤ γ₂ ∧ 0 < Δ ∧ Δ ≤ ΔMax ∧
      Δ ≤ ΔBarNext ∧ ΔBarNext ≤ max (γ₂ * Δ) ΔMax ∧
      ΔMax < ΔBarNext :=
  ⟨2, 1, 3 / 4, 5 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Counterexample to `0 ≤ ε_θ ≤ δ_n` (Section 3 parameter table and Step 4 criticality test)**:
when `ε_θ = 0`, the criticality test `θ(x) < ε_θ` fails for every problem and point
(by `θ(x) ≥ 0`), and on `f(x) = x₀²` at `x = 0` with `ε_χ = 1/2`, `M = 2`, `Δ̄ = 1`, skipping the
Criticality Routine yields `Δ = Δ̄ = 1`, violating `min ε_χ (Δ / M) ≤ χ`. -/
theorem eps_theta_zero_counterexample :
    (∀ (n K M P : ℕ) (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)),
      ¬ (prob.infeasibility x < 0)) ∧
    ∃ (prob : MultiobjectiveProblem 1 1 0 0) (x : EuclideanSpace ℝ (Fin 1)) (εθ εχ M ΔBar : ℝ),
      εθ = 0 ∧ 0 < εχ ∧ εχ < 1 ∧ 0 < M ∧ 0 < ΔBar ∧
      prob.infeasibility x = 0 ∧ ¬ (prob.infeasibility x < εθ) ∧
      let χ := modCrit (critVal prob.obj x
        (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x) (normTwoSeminorm 1))
      χ = 0 ∧ χ < εχ ∧ M * χ < ΔBar ∧ ¬ (min εχ (ΔBar / M) ≤ χ) := by
  refine ⟨fun _ _ _ _ prob x hlt ↦ not_le_of_gt hlt (prob.infeasibility_nonneg x), ?_⟩
  let prob : MultiobjectiveProblem 1 1 0 0 :=
    { obj := fun _ x ↦ x 0 ^ 2
      eqCon := fun i _ ↦ Fin.elim0 i
      ineqCon := fun j _ ↦ Fin.elim0 j }
  have hθ0 : prob.infeasibility 0 = 0 := by
    rw [prob.infeasibility_eq_zero_iff, prob.isFeasible_iff]
    exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      approxLinearizedFeasibleSet prob.eqCon prob.ineqCon 0 := by
    rw [mem_approxLinearizedFeasibleSet_iff]; exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hgrad0 : gradient (prob.obj 0) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    have hf : HasFDerivAt (prob.obj 0) (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
      let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
      simpa [prob, p0] using (p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow 2
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient, hf.fderiv, map_zero]
  have hω0 : critVal prob.obj (0 : EuclideanSpace ℝ (Fin 1))
      (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon 0) (normTwoSeminorm 1) = 0 := by
    refine le_antisymm ?_ (critVal_nonneg hmem0 (isEquivNorm_normTwoSeminorm 1))
    rw [critVal_def]
    have hbd := critRadiusVal_le_norm_gradient_mul (mf := prob.obj) hmem0
      (isEquivNorm_normTwoSeminorm 1) zero_le_one (0 : Fin 1)
    rw [hgrad0, norm_zero, zero_mul, zero_mul] at hbd
    exact hbd
  refine ⟨prob, 0, 0, 1 / 2, 2, 1, rfl, by norm_num, by norm_num, by norm_num, by norm_num, hθ0,
    by rw [hθ0]; norm_num, ?_⟩
  have hχ0 : modCrit (critVal prob.obj (0 : EuclideanSpace ℝ (Fin 1))
      (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon 0) (normTwoSeminorm 1)) = 0 := by
    rw [hω0, modCrit_apply]; norm_num
  refine ⟨hχ0, by rw [hχ0]; norm_num, by rw [hχ0]; norm_num, by rw [hχ0]; norm_num⟩

end BasicCounterexamples

section UnrepairedLBCounterexample

private noncomputable abbrev proj3 (i : Fin 3) : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private noncomputable def lbCfg : AlgorithmConstants where
  ΔInit := 1 / 2
  ΔMax := 1
  hΔInit_pos := by norm_num
  hΔInit_le := by norm_num
  γ₀ := 1 / 2
  γ₁ := 1 / 2
  γ₂ := 1
  hγ₀_pos := by norm_num
  hγ₀_le_γ₁ := by norm_num
  hγ₁_lt_one := by norm_num
  hone_le_γ₂ := by norm_num
  ν₁ := 1 / 4
  ν₀ := 1 / 2
  hν₁_pos := by norm_num
  hν₁_le_ν₀ := by norm_num
  hν₀_lt_one := by norm_num
  δn := 1
  cUbn := 2
  hδn_pos := by norm_num
  hcUbn_pos := by norm_num
  εχ := 1 / 2
  εθ := 1
  hεχ_pos := by norm_num
  hεχ_lt_one := by norm_num
  hεθ_pos := by norm_num
  hεθ_le_δn := by norm_num
  cDelta := 1 / 2
  cMu := 1
  μ := 1 / 2
  hcDelta_pos := by norm_num
  hcDelta_lt_one := by norm_num
  hcMu_pos := by norm_num
  hμ_pos := by norm_num
  hμ_lt_one := by norm_num
  κθ := 1 / 2
  ψ := 2
  hκθ_pos := by norm_num
  hκθ_lt_one := by norm_num
  hψ_gt := by norm_num
  B := 1 / 4
  M := 1 / 2
  α := 1 / 2
  hB_pos := by norm_num
  hB_lt_M := by norm_num
  hα_pos := by norm_num
  hα_lt_one := by norm_num
  cSd := 1 / 2
  W := 1
  hcSd_pos := by norm_num
  hcSd_lt_one := by norm_num
  hW_ge_one := by norm_num
  γθ := 1 / 2
  hγθ_pos := by norm_num
  hγθ_lt_one := by norm_num

private def lbProb : MultiobjectiveProblem 3 1 1 2 where
  obj _ x := x 1
  eqCon _ x := x 0
  ineqCon j x := if j = 0 then x 2 else -x 2

private lemma gradient_affine3 (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ a * z 0 + b * z 1 + c * z 2 + d) y =
      WithLp.toLp 2 ![a, b, c] := by
  let φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := a • proj3 0 + b • proj3 1 + c • proj3 2
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ a * z 0 + b * z 1 + c * z 2 + d)
      φ y := by
    refine (φ.hasFDerivAt.add_const d).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [φ, proj3, smul_eq_mul]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  rw [toDual_gradient, hf.fderiv]
  ext m
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  simp [φ, proj3, smul_eq_mul]; ring

private noncomputable def lbΔ (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private noncomputable def lbδ (r : ℕ) : ℝ := (1 / 2 : ℝ) * (lbΔ (2 * r)) ^ (3 / 2 : ℝ)

private lemma lbΔ_pos (k : ℕ) : 0 < lbΔ k := by dsimp [lbΔ]; positivity

private lemma lbΔ_le_half (k : ℕ) : lbΔ k ≤ 1 / 2 := by
  dsimp [lbΔ]; rw [pow_succ']
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

private lemma lbΔ_le_one (k : ℕ) : lbΔ k ≤ 1 := (lbΔ_le_half k).trans (by norm_num)

private lemma lbΔ_succ (k : ℕ) : lbΔ (k + 1) = (1 / 2 : ℝ) * lbΔ k := by
  dsimp [lbΔ]; rw [pow_succ']

private lemma lbΔ_add_two (k : ℕ) : lbΔ (k + 2) = (1 / 4 : ℝ) * lbΔ k := by
  rw [lbΔ_succ, lbΔ_succ]; ring

private lemma lbδ_pos (r : ℕ) : 0 < lbδ r :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (lbΔ_pos _) _)

private lemma lbδ_eq_compat (r : ℕ) :
    lbδ r = lbCfg.cDelta * lbΔ (2 * r) * min 1 (lbCfg.cMu * (lbΔ (2 * r)) ^ lbCfg.μ) := by
  have h1 : lbCfg.cMu * (lbΔ (2 * r)) ^ lbCfg.μ ≤ 1 := by
    have hr := Real.rpow_le_one (lbΔ_pos (2 * r)).le (lbΔ_le_one (2 * r)) lbCfg.hμ_pos.le
    simpa [lbCfg] using hr
  rw [min_eq_right h1]
  have hpow : lbΔ (2 * r) * (lbΔ (2 * r)) ^ lbCfg.μ = (lbΔ (2 * r)) ^ (3 / 2 : ℝ) := by
    calc lbΔ (2 * r) * (lbΔ (2 * r)) ^ lbCfg.μ
        = (lbΔ (2 * r)) ^ (1 : ℝ) * (lbΔ (2 * r)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]; rfl
      _ = (lbΔ (2 * r)) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add (lbΔ_pos _) 1 (1 / 2)).symm
      _ = (lbΔ (2 * r)) ^ (3 / 2 : ℝ) := by norm_num
  have hcMu_one : lbCfg.cMu = 1 := rfl
  have hcDelta_half : lbCfg.cDelta = 1 / 2 := rfl
  rw [hcMu_one, one_mul, mul_assoc, hpow, hcDelta_half]; rfl

private lemma lbδ_lt_compat_of_lt {r : ℕ} {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < lbΔ (2 * r)) :
    lbCfg.cDelta * Δ * min 1 (lbCfg.cMu * Δ ^ lbCfg.μ) < lbδ r := by
  have hle1 : Δ ≤ 1 := hΔ_lt.le.trans (lbΔ_le_one _)
  have hrpow1 : lbCfg.cMu * Δ ^ lbCfg.μ ≤ 1 := by
    have hr := Real.rpow_le_one hΔ_pos.le hle1 lbCfg.hμ_pos.le
    simpa [lbCfg] using hr
  rw [min_eq_right hrpow1]
  have hpow : Δ * Δ ^ lbCfg.μ = Δ ^ (3 / 2 : ℝ) := by
    calc Δ * Δ ^ lbCfg.μ = Δ ^ (1 : ℝ) * Δ ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]; rfl
      _ = Δ ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hΔ_pos 1 (1 / 2)).symm
      _ = Δ ^ (3 / 2 : ℝ) := by norm_num
  have hcMu_one : lbCfg.cMu = 1 := rfl
  rw [hcMu_one, one_mul, mul_assoc, hpow]
  have hlt : Δ ^ (3 / 2 : ℝ) < (lbΔ (2 * r)) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow hΔ_pos.le hΔ_lt (by norm_num)
  dsimp [lbδ, lbCfg]; linarith

private lemma lbδ_succ_eq (r : ℕ) : lbδ (r + 1) = (1 / 8 : ℝ) * lbδ r := by
  have hq : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  dsimp [lbδ]
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, lbΔ_add_two,
    Real.mul_rpow (by norm_num) (lbΔ_pos _).le, hq]
  ring

private lemma lbδ_antitone : Antitone lbδ := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [lbδ_succ_eq]; linarith [lbδ_pos r]

private lemma lbδ_le_quarter (r : ℕ) : lbδ r ≤ 1 / 4 := by
  have h0 : lbδ 0 ≤ 1 / 4 := by
    have hpow : (lbΔ 0) ^ (3 / 2 : ℝ) ≤ lbΔ 0 := by
      calc (lbΔ 0) ^ (3 / 2 : ℝ) = lbΔ 0 * (lbΔ 0) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (lbΔ_pos 0),
              Real.rpow_one]
        _ ≤ lbΔ 0 * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (lbΔ_pos 0).le (lbΔ_le_one 0) (by norm_num)) (lbΔ_pos 0).le
        _ = lbΔ 0 := mul_one _
    have hd0 : lbΔ 0 = 1 / 2 := by simp [lbΔ]
    dsimp [lbδ]; linarith
  exact (lbδ_antitone (Nat.zero_le r)).trans h0

private noncomputable def lbX (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![lbδ (k / 2), 0, 0]

private noncomputable def lbN (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-lbδ (k / 2), 0, 0]

private noncomputable def lbMf (k : ℕ) (_ : Fin 1) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if Even k then y 1 + (2 * lbΔ k) * (y 0 - lbδ (k / 2)) else y 1

private noncomputable def lbMh (_ : ℕ) (_ : Fin 1) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := y 0

private noncomputable def lbMg (k : ℕ) (j : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if Even k then (if j = 0 then y 2 - lbΔ k * y 1 else -y 2 - lbΔ k * y 1)
  else lbProb.ineqCon j y

private noncomputable def lbFilterSeq : ℕ → Finset (ℝ × ℝ)
  | 0 => ∅
  | k + 1 =>
    if Odd k then
      addToFilter lbCfg.γθ (lbFilterSeq k) (lbProb.infeasibility (lbX k))
        (lbProb.maxScalar (lbX k))
    else lbFilterSeq k

private lemma lbProb_infeasibility_lbX (k : ℕ) :
    lbProb.infeasibility (lbX k) = lbδ (k / 2) := by
  have h1 : finMaxZero (fun i : Fin 1 ↦ |lbProb.eqCon i (lbX k)|) = lbδ (k / 2) := by
    rw [finMaxZero_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; rintro (none | i) _
      · exact (lbδ_pos _).le
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [lbProb, lbX, abs_of_pos (lbδ_pos _)]
    · have hle := Finset.le_sup'
        (fun o : Option (Fin 1) ↦ Option.elim o 0 fun i ↦ |lbProb.eqCon i (lbX k)|)
        (Finset.mem_univ (some (0 : Fin 1)))
      have hval : Option.elim (some (0 : Fin 1)) 0 (fun i ↦ |lbProb.eqCon i (lbX k)|) =
          lbδ (k / 2) := by
        simp [lbProb, lbX, abs_of_pos (lbδ_pos _)]
      rwa [hval] at hle
  have h2 : finMaxZero (fun j : Fin 2 ↦ lbProb.ineqCon j (lbX k)) = 0 := by
    rw [finMaxZero_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; rintro (none | j) _
      · exact le_rfl
      · fin_cases j <;> simp [lbProb, lbX]
    · exact Finset.le_sup'
        (fun o : Option (Fin 2) ↦ Option.elim o 0 fun j ↦ lbProb.ineqCon j (lbX k))
        (Finset.mem_univ none)
  rw [lbProb.infeasibility_def, h1, h2]
  exact max_eq_left (lbδ_pos _).le

private lemma lbProb_maxScalar_zero (x : EuclideanSpace ℝ (Fin 3)) :
    lbProb.maxScalar x = x 1 := by
  rw [lbProb.maxScalar_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro l _; simp [lbProb]
  · exact Finset.le_sup' (fun l : Fin 1 ↦ lbProb.obj l x) (Finset.mem_univ 0)

private lemma lbX_zero : ∀ k, lbX k + lbN k = 0 := fun k ↦ by
  ext m; fin_cases m <;> simp [lbX, lbN]

private lemma norm_lbN (k : ℕ) : ‖lbN k‖ = lbδ (k / 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, lbN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.norm_eq_abs, abs_neg, abs_zero, abs_of_pos (lbδ_pos _)]
  norm_num [Real.sqrt_sq (lbδ_pos _).le]

private lemma norm_lbX (k : ℕ) : ‖lbX k‖ = lbδ (k / 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, lbX, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.norm_eq_abs, abs_zero, abs_of_pos (lbδ_pos _)]
  norm_num [Real.sqrt_sq (lbδ_pos _).le]

private lemma grad_lbProb_obj (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbProb.obj 0) y = WithLp.toLp 2 ![0, 1, 0] := by
  have heq : lbProb.obj 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦ 0 * z 0 + 1 * z 1 + 0 * z 2 + 0 := by
    ext z; simp [lbProb]
  rw [heq, gradient_affine3]

private lemma grad_lbProb_eq (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbProb.eqCon 0) y = WithLp.toLp 2 ![1, 0, 0] := by
  have heq : lbProb.eqCon 0 =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 * z 0 + 0 * z 1 + 0 * z 2 + 0 := by
    ext z; simp [lbProb]
  rw [heq, gradient_affine3]

private lemma grad_lbProb_ineq_zero (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbProb.ineqCon 0) y = WithLp.toLp 2 ![0, 0, 1] := by
  have heq : lbProb.ineqCon 0 =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ 0 * z 0 + 0 * z 1 + 1 * z 2 + 0 := by
    ext z; simp [lbProb]
  rw [heq, gradient_affine3]

private lemma grad_lbProb_ineq_one (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbProb.ineqCon 1) y = WithLp.toLp 2 ![0, 0, -1] := by
  have heq : lbProb.ineqCon 1 =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ 0 * z 0 + 0 * z 1 + (-1) * z 2 + 0 := by
    ext z; simp [lbProb]
  rw [heq, gradient_affine3]

private lemma grad_lbProb_ineq (j : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbProb.ineqCon j) y =
      if j = 0 then WithLp.toLp 2 ![0, 0, 1] else WithLp.toLp 2 ![0, 0, -1] := by
  fin_cases j
  · exact grad_lbProb_ineq_zero y
  · exact grad_lbProb_ineq_one y

private lemma grad_lbMf (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbMf k 0) y =
      if Even k then WithLp.toLp 2 ![2 * lbΔ k, 1, 0] else WithLp.toLp 2 ![0, 1, 0] := by
  by_cases hk : Even k
  · have heq : lbMf k 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦
        (2 * lbΔ k) * z 0 + 1 * z 1 + 0 * z 2 + (-(2 * lbΔ k * lbδ (k / 2))) := by
      ext z; simp [lbMf, hk]; ring
    rw [heq, gradient_affine3, ite_eq_left hk]
  · have heq : lbMf k 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦ 0 * z 0 + 1 * z 1 + 0 * z 2 + 0 := by
      ext z; simp [lbMf, hk]
    rw [heq, gradient_affine3, ite_eq_right hk]

private lemma grad_lbMh (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbMh k 0) y = WithLp.toLp 2 ![1, 0, 0] := by
  have heq : lbMh k 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 * z 0 + 0 * z 1 + 0 * z 2 + 0 := by
    ext z; simp [lbMh]
  rw [heq, gradient_affine3]

private lemma grad_lbMg (k : ℕ) (j : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (lbMg k j) y =
      if Even k then
        (if j = 0 then WithLp.toLp 2 ![0, -lbΔ k, 1] else WithLp.toLp 2 ![0, -lbΔ k, -1])
      else gradient (lbProb.ineqCon j) y := by
  by_cases hk : Even k
  · rw [ite_eq_left hk]
    fin_cases j
    · dsimp
      have heq : lbMg k 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦
          0 * z 0 + (-lbΔ k) * z 1 + 1 * z 2 + 0 := by
        ext z; simp [lbMg, hk]; ring
      rw [heq, gradient_affine3]
    · dsimp
      have heq : lbMg k 1 = fun z : EuclideanSpace ℝ (Fin 3) ↦
          0 * z 0 + (-lbΔ k) * z 1 + (-1) * z 2 + 0 := by
        ext z; simp [lbMg, hk]; ring
      rw [heq, gradient_affine3]
  · rw [ite_eq_right hk]
    have heq : lbMg k j = lbProb.ineqCon j := by ext z; simp [lbMg, hk]
    rw [heq]

private lemma lb_mem_linFeas_even {k : ℕ} (hk : Even k) (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) ↔
      y 0 = 0 ∧ y 2 - lbΔ k * y 1 ≤ 0 ∧ -y 2 - lbΔ k * y 1 ≤ 0 := by
  rw [mem_approxLinearizedFeasibleSet_iff]
  constructor
  · rintro ⟨hEq, hIn⟩
    have h0 := hEq 0
    rw [grad_lbMh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0
    change lbδ (k / 2) + ((y 0 - lbδ (k / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0 at h0
    have hy0 : y 0 = 0 := by linarith
    refine ⟨hy0, ?_, ?_⟩
    · have h1 := hIn 0
      rw [grad_lbMg k 0, ite_eq_left hk] at h1
      dsimp at h1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
      have h1' : y 2 ≤ y 1 * lbΔ k := by simpa [lbMg, hk, lbX] using h1
      linarith
    · have h2 := hIn 1
      rw [grad_lbMg k 1, ite_eq_left hk] at h2
      dsimp at h2
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h2
      have h2' : -(y 1 * lbΔ k) ≤ y 2 := by simpa [lbMg, hk, lbX] using h2
      linarith
  · rintro ⟨hy0, hy2a, hy2b⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [grad_lbMh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      change lbδ (k / 2) + ((y 0 - lbδ (k / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0
      linarith
    · fin_cases j
      · dsimp; rw [grad_lbMg k 0, ite_eq_left hk]
        dsimp
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        have hy2a' : y 2 ≤ y 1 * lbΔ k := by linarith
        simpa [lbMg, hk, lbX] using hy2a'
      · dsimp; rw [grad_lbMg k 1, ite_eq_left hk]
        dsimp
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        have hy2b' : -(y 1 * lbΔ k) ≤ y 2 := by linarith
        simpa [lbMg, hk, lbX] using hy2b'

private lemma lb_mem_linFeas_odd {k : ℕ} (hk : Odd k) (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) ↔ y 0 = 0 ∧ y 2 = 0 := by
  have hk_not : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  rw [mem_approxLinearizedFeasibleSet_iff]
  constructor
  · rintro ⟨hEq, hIn⟩
    have h0 := hEq 0
    rw [grad_lbMh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0
    change lbδ (k / 2) + ((y 0 - lbδ (k / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0 at h0
    have hy0 : y 0 = 0 := by linarith
    have h1 := hIn 0
    have h2 := hIn 1
    rw [grad_lbMg k 0, ite_eq_right hk_not, grad_lbProb_ineq_zero,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
    rw [grad_lbMg k 1, ite_eq_right hk_not, grad_lbProb_ineq_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h2
    have h1_ev : lbMg k 0 (lbX k) = 0 := by simp [lbMg, hk_not, lbProb, lbX]
    have h2_ev : lbMg k 1 (lbX k) = 0 := by simp [lbMg, hk_not, lbProb, lbX]
    rw [h1_ev] at h1; rw [h2_ev] at h2
    change 0 + ((y 0 - lbδ (k / 2)) * 0 + (y 1 - 0) * 0 + (y 2 - 0) * 1) ≤ 0 at h1
    change 0 + ((y 0 - lbδ (k / 2)) * 0 + (y 1 - 0) * 0 + (y 2 - 0) * (-1)) ≤ 0 at h2
    exact ⟨hy0, by linarith⟩
  · rintro ⟨hy0, hy2⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [grad_lbMh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      change lbδ (k / 2) + ((y 0 - lbδ (k / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0
      linarith
    · fin_cases j
      · dsimp; rw [grad_lbMg k 0, ite_eq_right hk_not, grad_lbProb_ineq_zero,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [lbMg, hk_not, lbProb, lbX, hy2]
      · dsimp; rw [grad_lbMg k 1, ite_eq_right hk_not, grad_lbProb_ineq_one,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [lbMg, hk_not, lbProb, lbX, hy2]

private lemma lb_zero_mem_linFeas (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) := by
  by_cases hk : Even k
  · rw [lb_mem_linFeas_even hk]; simp
  · rw [lb_mem_linFeas_odd (Nat.not_even_iff_odd.mp hk)]; simp

private lemma lb_isNormalStep_all (k : ℕ) :
    IsNormalStep (lbMh k) (lbMg k) (lbX k) (lbN k) ∧
    ∀ v, lbX k + v ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) →
      lbδ (k / 2) ≤ ‖v‖ := by
  have hmem : lbX k + lbN k ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) := by
    rw [lbX_zero]; exact lb_zero_mem_linFeas k
  have hlb : ∀ v, lbX k + v ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) →
      lbδ (k / 2) ≤ ‖v‖ := fun v hv ↦ by
    have hv0 : (lbX k + v) 0 = 0 := by
      by_cases hk : Even k
      · exact ((lb_mem_linFeas_even hk _).mp hv).1
      · exact ((lb_mem_linFeas_odd (Nat.not_even_iff_odd.mp hk) _).mp hv).1
    have hv_eq : v 0 = -lbδ (k / 2) := by
      simp only [lbX, PiLp.add_apply, Matrix.cons_val_zero] at hv0; linarith
    have hsq : (lbδ (k / 2)) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, hv_eq]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    exact le_of_sq_le_sq hsq (norm_nonneg v)
  refine ⟨(isNormalStep_iff ..).mpr ⟨hmem, fun v hv ↦ ?_⟩, hlb⟩
  rw [norm_lbN]
  exact pow_le_pow_left₀ (lbδ_pos _).le (hlb v hv) 2

private lemma lb_isNormalStep_prob_lb (k : ℕ) :
    ∀ v, lbX k + v ∈ approxLinearizedFeasibleSet lbProb.eqCon lbProb.ineqCon (lbX k) →
      lbδ (k / 2) ≤ ‖v‖ := by
  intro v hv
  have hodd : Odd (2 * (k / 2) + 1) := ⟨k / 2, rfl⟩
  have hEq : approxLinearizedFeasibleSet lbProb.eqCon lbProb.ineqCon (lbX k) =
      approxLinearizedFeasibleSet (lbMh (2 * (k / 2) + 1)) (lbMg (2 * (k / 2) + 1)) (lbX k) := by
    ext y
    have hX : lbX (2 * (k / 2) + 1) = lbX k := by
      dsimp [lbX]; rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega]
    rw [mem_approxLinearizedFeasibleSet_iff, ← hX, lb_mem_linFeas_odd hodd]
    constructor
    · rintro ⟨hEq, hIn⟩
      have h0 := hEq 0
      rw [grad_lbProb_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        at h0
      change lbδ ((2 * (k / 2) + 1) / 2) +
          ((y 0 - lbδ ((2 * (k / 2) + 1) / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0 at h0
      have hy0 : y 0 = 0 := by linarith
      have h1 := hIn 0; have h2 := hIn 1
      rw [grad_lbProb_ineq_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three] at h1
      rw [grad_lbProb_ineq_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three] at h2
      have h1_ev : lbProb.ineqCon 0 (lbX (2 * (k / 2) + 1)) = 0 := by simp [lbProb, lbX]
      have h2_ev : lbProb.ineqCon 1 (lbX (2 * (k / 2) + 1)) = 0 := by simp [lbProb, lbX]
      rw [h1_ev] at h1; rw [h2_ev] at h2
      change 0 + ((y 0 - lbδ ((2 * (k / 2) + 1) / 2)) * 0 + (y 1 - 0) * 0 + (y 2 - 0) * 1) ≤ 0
        at h1
      change 0 + ((y 0 - lbδ ((2 * (k / 2) + 1) / 2)) * 0 + (y 1 - 0) * 0 + (y 2 - 0) * (-1)) ≤ 0
        at h2
      exact ⟨hy0, by linarith⟩
    · rintro ⟨hy0, hy2⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [grad_lbProb_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        change lbδ ((2 * (k / 2) + 1) / 2) +
            ((y 0 - lbδ ((2 * (k / 2) + 1) / 2)) * 1 + (y 1 - 0) * 0 + (y 2 - 0) * 0) = 0
        linarith
      · fin_cases j
        · dsimp; rw [grad_lbProb_ineq_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three]
          simp [lbProb, lbX, hy2]
        · dsimp; rw [grad_lbProb_ineq_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three]
          simp [lbProb, lbX, hy2]
  have hX : lbX (2 * (k / 2) + 1) = lbX k := by
    dsimp [lbX]; rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega]
  have hv_mem : lbX (2 * (k / 2) + 1) + v ∈
      approxLinearizedFeasibleSet (lbMh (2 * (k / 2) + 1)) (lbMg (2 * (k / 2) + 1))
        (lbX (2 * (k / 2) + 1)) := by
    rw [hX, ← hEq]; exact hv
  simpa [show (2 * (k / 2) + 1) / 2 = k / 2 by omega] using
    (lb_isNormalStep_all (2 * (k / 2) + 1)).2 v hv_mem

private lemma lb_critVal_even {k : ℕ} (hk : Even k) :
    critVal (lbMf k) (lbX k + lbN k) (approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k))
      (normTwoSeminorm 3) = 0 := by
  have hxN : lbX k + lbN k ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) :=
    (lb_isNormalStep_all k).1.mem
  refine le_antisymm ?_ (critVal_nonneg hxN (isEquivNorm_normTwoSeminorm 3))
  rw [critVal_def, critRadiusVal_def, neg_nonpos]
  refine le_csInf ⟨0, 0, by simpa using hxN, by simp, by simp⟩ ?_
  rintro _ ⟨d, hdL, _, rfl⟩
  rw [lbX_zero, zero_add, lb_mem_linFeas_even hk] at hdL
  have hd1 : 0 ≤ d 1 := by
    have : 0 ≤ lbΔ k * d 1 := by linarith [hdL.2.1, hdL.2.2]
    exact nonneg_of_mul_nonneg_right this (lbΔ_pos k)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), d⟫_ℝ) =
      ⟪gradient (lbMf k 0) 0, d⟫_ℝ := by
    rw [lbX_zero]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro l _
      obtain rfl : l = 0 := Subsingleton.elim l 0; exact le_rfl
    · exact Finset.le_sup' (fun l : Fin 1 ↦ ⟪gradient (lbMf k l) 0, d⟫_ℝ)
        (Finset.mem_univ (0 : Fin 1))
  rw [hsup, grad_lbMf k 0, ite_eq_left hk,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  change (d 0 * (2 * lbΔ k) + d 1 * 1 + d 2 * 0) ≥ 0
  rw [hdL.1]
  linarith

private lemma lb_critVal_odd {k : ℕ} (hk : Odd k) :
    critVal (lbMf k) (lbX k + lbN k) (approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k))
      (normTwoSeminorm 3) = 1 := by
  have hk_not : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  have hxN : lbX k + lbN k ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) :=
    (lb_isNormalStep_all k).1.mem
  refine le_antisymm ?_ ?_
  · rw [critVal_def]
    have hbd := critRadiusVal_le_norm_gradient_mul (mf := lbMf k) hxN
      (isEquivNorm_normTwoSeminorm 3) zero_le_one (0 : Fin 1)
    have hgn : ‖gradient (lbMf k 0) (lbX k + lbN k)‖ = 1 := by
      rw [grad_lbMf k, ite_eq_right hk_not, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    rw [hgn, one_mul, one_mul] at hbd; exact hbd
  · let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
    have hd_norm : ‖d‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [d, Fin.sum_univ_three]
    have hd_L : lbX k + lbN k + d ∈ approxLinearizedFeasibleSet (lbMh k) (lbMg k) (lbX k) := by
      rw [lbX_zero, zero_add, lb_mem_linFeas_odd hk]; simp [d]
    have hneg := neg_max_inner_le_critRadiusVal (mf := lbMf k) (isEquivNorm_normTwoSeminorm 3)
      hd_L (by rw [normTwoSeminorm_apply, hd_norm])
    have hsup : (Finset.univ.sup' Finset.univ_nonempty
        fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), d⟫_ℝ) =
        ⟪gradient (lbMf k 0) (lbX k + lbN k), d⟫_ℝ := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro l _
        obtain rfl : l = 0 := Subsingleton.elim l 0; exact le_rfl
      · exact Finset.le_sup' (fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), d⟫_ℝ)
          (Finset.mem_univ (0 : Fin 1))
    have hval : -(Finset.univ.sup' Finset.univ_nonempty
        fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), d⟫_ℝ) = 1 := by
      rw [hsup, grad_lbMf k, ite_eq_right hk_not,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [d]
    rw [← critVal_def, hval] at hneg; exact hneg

private lemma lbFilterSeq_mem (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ lbFilterSeq k) :
    ∃ i : ℕ, 2 * i + 1 < k ∧ p = (lbδ i, 0) := by
  induction k generalizing p with
  | zero => exact absurd hp (Finset.notMem_empty p)
  | succ k ih =>
    dsimp [lbFilterSeq] at hp
    by_cases hk : Odd k
    · rw [ite_eq_left hk] at hp
      have hsub := addToFilter_subset_insert lbCfg.γθ (lbFilterSeq k)
        (lbProb.infeasibility (lbX k)) (lbProb.maxScalar (lbX k)) hp
      rcases Finset.mem_insert.mp hsub with rfl | hp'
      · obtain ⟨i, hi⟩ := hk
        refine ⟨i, by omega, ?_⟩
        rw [lbProb_infeasibility_lbX, lbProb_maxScalar_zero]
        simp [lbX, show k / 2 = i by omega]
      · obtain ⟨i, hi, rfl⟩ := ih hp'
        exact ⟨i, by omega, rfl⟩
    · rw [ite_eq_right hk] at hp
      obtain ⟨i, hi, rfl⟩ := ih hp
      exact ⟨i, by omega, rfl⟩

private noncomputable def lbRun : TrustRegionFilterRun 3 1 1 2 lbProb lbCfg where
  xSeq := lbX
  nSeq := lbN
  dSeq _ := 0
  σSeq _ := 1
  ΔBarSeq := lbΔ
  ΔSeq := lbΔ
  νTr _ := normTwoSeminorm 3
  νProb _ := normTwoSeminorm 3
  mf := lbMf
  mg := lbMg
  mh := lbMh
  filterSeq := lbFilterSeq
  restoreIndices := {k : ℕ | Odd k}
  acceptIndices := ∅
  filterIndices := {k : ℕ | Odd k}
  critBreakIndices := {k : ℕ | Even k}
  critBreakMh _ := lbProb.eqCon
  critBreakMg _ := lbProb.ineqCon
  hF0 := rfl
  hΔBar0 := by simp [lbΔ, lbCfg]
  hΔ_pos := lbΔ_pos
  hΔ_le_ΔBar _ := le_rfl
  hΔBar_le_ΔMax k := (lbΔ_le_half k).trans (by norm_num [lbCfg])
  hrestore_subset_filter _ h := h
  hrestore_disjoint_accept := Set.disjoint_iff.mpr fun _ h ↦ h.2
  hrestore_step k hk := by
    obtain ⟨r, rfl⟩ := hk
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · dsimp [lbFilterSeq]; rw [ite_eq_left ⟨r, rfl⟩]
    · rw [isAcceptablePair_def]
      intro p hp
      obtain ⟨i, hi, rfl⟩ := lbFilterSeq_mem (2 * r + 1 + 1) hp
      left
      have hir : i ≤ r := by omega
      have hnext : lbδ (r + 1) ≤ (1 / 2 : ℝ) * lbδ i := by
        calc lbδ (r + 1) = (1 / 8 : ℝ) * lbδ r := lbδ_succ_eq r
          _ ≤ (1 / 2 : ℝ) * lbδ r := by linarith [lbδ_pos r]
          _ ≤ (1 / 2 : ℝ) * lbδ i := mul_le_mul_of_nonneg_left (lbδ_antitone hir) (by norm_num)
      rw [lbProb_infeasibility_lbX]
      have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      rw [hdiv]
      dsimp [lbCfg]; linarith
    · simp only [Set.mem_ofPred_eq, Nat.not_odd_iff_even]
      exact ⟨r + 1, by ring⟩
    · intro nCand hnCand
      rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply]
      have hbd : lbδ r ≤ ‖nCand‖ := by
        simpa [show (2 * r + 1) / 2 = r by omega] using
          (lb_isNormalStep_all (2 * r + 1)).2 nCand hnCand.mem
      have hlt := lbδ_lt_compat_of_lt (r := r) (lbΔ_pos (2 * r + 1))
        (by rw [lbΔ_succ]; linarith [lbΔ_pos (2 * r)])
      exact not_le_of_gt (hlt.trans_le hbd)
  hnonrestore_normal k hk := by
    have hk_even : Even k := Nat.not_odd_iff_even.mp hk
    obtain ⟨r, hr⟩ := hk_even
    have hk2 : 2 * (k / 2) = k := by omega
    refine ⟨(lb_isNormalStep_all k).1, ?_⟩
    rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply, norm_lbN, ← hk2, ← lbδ_eq_compat, hk2]
  hnonrestore_tangent k hk := by
    have hk_even : Even k := Nat.not_odd_iff_even.mp hk
    rw [isTangentialMinimizer_iff]
    refine ⟨by simpa using (lb_isNormalStep_all k).1.mem, by simp [normTwoSeminorm_apply], ?_⟩
    rw [lb_critVal_even hk_even]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty
        fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
        0 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro l _; simp
      · exact (Finset.le_sup'
          (fun l : Fin 1 ↦ ⟪gradient (lbMf k l) (lbX k + lbN k), (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
          (Finset.mem_univ (0 : Fin 1))).trans' (by simp)
    rw [hsup, neg_zero]
  hnonrestore_step_mem k hk := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · simp only [smul_zero, add_zero]
      exact (lb_isNormalStep_all k).1.mem
    · rw [mem_trustRegionBall_iff, smul_zero, add_zero, add_sub_cancel_left,
        normTwoSeminorm_apply, norm_lbN]
      have hk_even : Even k := Nat.not_odd_iff_even.mp hk
      obtain ⟨r, hr⟩ := hk_even
      have hk2 : 2 * (k / 2) = k := by omega
      have h1 := lbδ_eq_compat (k / 2)
      dsimp [lbCfg] at h1; rw [hk2] at h1
      have hle1 : min (1 : ℝ) (1 * lbΔ k ^ (1 / 2 : ℝ)) ≤ 1 := min_le_left _ _
      calc lbδ (k / 2) = 1 / 2 * lbΔ k * min 1 (1 * lbΔ k ^ (1 / 2 : ℝ)) := h1
        _ ≤ 1 / 2 * lbΔ k * 1 := mul_le_mul_of_nonneg_left hle1 (by linarith [lbΔ_pos k])
        _ ≤ lbΔ k := by linarith [lbΔ_pos k]
  hnonrestore_crit_radius k hk := by
    have hk_even : Even k := Nat.not_odd_iff_even.mp hk
    rw [lb_critVal_even hk_even, modCrit_apply]
    simp [lbCfg, (lbΔ_pos k).le]
  hcrit_break_imp k hk := by
    have hk_even : Even k := hk
    obtain ⟨r, hr⟩ := hk_even
    have hk2 : 2 * (k / 2) = k := by omega
    refine ⟨Nat.not_odd_iff_even.mpr hk, ?_, fun nB hnB ↦ ?_⟩
    · rw [lbProb_infeasibility_lbX]; exact (lbδ_le_quarter (k / 2)).trans_lt (by norm_num [lbCfg])
    · rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply]
      have hbd : lbδ (k / 2) ≤ ‖nB‖ := lb_isNormalStep_prob_lb k nB hnB.mem
      have hlt := lbδ_lt_compat_of_lt (r := k / 2) (mul_pos lbCfg.hα_pos (lbΔ_pos k))
        (by rw [hk2]; dsimp [lbCfg]; linarith [lbΔ_pos k])
      exact not_le_of_gt (hlt.trans_le hbd)
  hnonrestore_crit_test k hk _ hnot := False.elim (hnot (Nat.not_odd_iff_even.mp hk))
  hnonrestore_accept_iff k hk := by
    have hk_even : Even k := Nat.not_odd_iff_even.mp hk
    have ⟨r, hr⟩ := hk_even
    have hk2 : 2 * (k / 2) = k := by omega
    refine ⟨fun h ↦ False.elim h, fun ⟨_, hrat⟩ ↦ ?_⟩
    have hxtr : lbX k + (lbN k + (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))) = 0 := by
      simp [lbX_zero]
    rw [hxtr, lbProb_infeasibility_lbX, lbProb_maxScalar_zero, lbProb_maxScalar_zero] at hrat
    have hm_x : maxScalar (lbMf k) (lbX k) = 0 := by
      refine le_antisymm ?_ ?_
      · rw [maxScalar_le_iff]; intro l; simp [lbMf, hk_even, lbX]
      · exact (le_maxScalar (lbMf k) (lbX k) 0).trans' (by simp [lbMf, hk_even, lbX])
    have hm_0 : maxScalar (lbMf k) 0 = -(2 * lbΔ k * lbδ (k / 2)) := by
      refine le_antisymm ?_ ?_
      · rw [maxScalar_le_iff]; intro l; simp [lbMf, hk_even]
      · exact (le_maxScalar (lbMf k) 0 0).trans' (by simp [lbMf, hk_even])
    rw [hm_x, hm_0, sub_neg_eq_add, zero_add] at hrat
    have hsw : lbCfg.κθ * lbδ (k / 2) ^ lbCfg.ψ ≤ 2 * lbΔ k * lbδ (k / 2) := by
      have hδ_le_Δ : lbδ (k / 2) ≤ lbΔ k := by
        calc lbδ (k / 2)
            = lbCfg.cDelta * lbΔ (2 * (k / 2)) *
                min 1 (lbCfg.cMu * (lbΔ (2 * (k / 2))) ^ lbCfg.μ) := lbδ_eq_compat (k / 2)
          _ ≤ lbCfg.cDelta * lbΔ (2 * (k / 2)) * 1 := by
              refine mul_le_mul_of_nonneg_left (min_le_left _ _) ?_
              dsimp [lbCfg]; exact mul_nonneg (by norm_num) (lbΔ_pos _).le
          _ = lbCfg.cDelta * lbΔ k * 1 := by rw [hk2]
          _ ≤ lbΔ k := by dsimp [lbCfg]; linarith [lbΔ_pos k]
      norm_num [lbCfg]
      nlinarith [lbδ_pos (k / 2), lbΔ_pos k]
    have h0_le : lbCfg.ν₁ ≤ (0 - 0) / (2 * lbΔ k * lbδ (k / 2)) := by
      simpa [lbX] using hrat hsw
    rw [sub_self, zero_div] at h0_le
    dsimp [lbCfg] at h0_le; linarith
  hnonrestore_reject k hk _ := by
    have hk_even : Even k := Nat.not_odd_iff_even.mp hk
    obtain ⟨r, hr⟩ := hk_even
    have hk_not : ¬ Odd k := hk
    refine ⟨?_, hk_not, ?_, ?_, ?_⟩
    · dsimp [lbX]; rw [show (k + 1) / 2 = k / 2 by omega]
    · dsimp [lbFilterSeq]; rw [ite_eq_right hk_not]
    · rw [lbΔ_succ]; dsimp [lbCfg]; exact le_rfl
    · rw [lbΔ_succ]; dsimp [lbCfg]; exact le_rfl
  hnonrestore_accept _ h := False.elim h

private lemma lbRun_covering_subset : lbRun.covering ⊆ Metric.closedBall 0 1 := by
  intro y hy
  rw [lbRun.mem_covering_iff] at hy
  obtain ⟨k, hk⟩ := hy
  dsimp only [lbRun] at hk
  rw [normTwoSeminorm_apply] at hk
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_norm : ‖lbX k‖ = lbδ (k / 2) := norm_lbX k
  calc ‖y‖ = ‖(y - lbX k) + lbX k‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - lbX k‖ + ‖lbX k‖ := norm_add_le _ _
    _ ≤ lbΔ k + lbδ (k / 2) := add_le_add hk hx_norm.le
    _ ≤ 1 / 2 + 1 / 4 := add_le_add (lbΔ_le_half k) (lbδ_le_quarter (k / 2))
    _ ≤ 1 := by norm_num

private lemma lbRun_assClosedBoundedSmooth :
    AssClosedBoundedSmooth lbProb lbRun.covering 1 1 1 := by
  rw [assClosedBoundedSmooth_iff]
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, lbRun_covering_subset, ?_⟩
  rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
    isSmoothLipGradFamilyOn_def]
  simp only [isSmoothLipGradOn_def]
  refine ⟨⟨zero_lt_one, fun l ↦ ⟨zero_lt_one, Set.univ, isOpen_univ, Set.subset_univ _,
        ((proj3 1).contDiff (n := 2)).contDiffOn,
        (isLipschitz_proj3_1 l).2.lipschitzOnWith⟩⟩,
      ⟨zero_lt_one, fun j ↦ ⟨zero_lt_one, Set.univ, isOpen_univ, Set.subset_univ _,
        ?_, (isLipschitz_ineq j).2.lipschitzOnWith⟩⟩,
      ⟨zero_lt_one, fun i ↦ ⟨zero_lt_one, Set.univ, isOpen_univ, Set.subset_univ _,
        ?_, (isLipschitz_eq i).2.lipschitzOnWith⟩⟩⟩
  · fin_cases j
    · exact ((proj3 2).contDiff (n := 2)).contDiffOn
    · exact ((-proj3 2).contDiff (n := 2)).contDiffOn
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ((proj3 0).contDiff (n := 2)).contDiffOn
where
  isLipschitz_proj3_1 (l : Fin 1) :
      Differentiable ℝ (lbProb.obj l) ∧
        LipschitzWith (Real.toNNReal 1) (gradient (lbProb.obj l)) := by
    refine ⟨(proj3 1).differentiable, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    obtain rfl : l = 0 := Subsingleton.elim l 0
    rw [grad_lbProb_obj, grad_lbProb_obj, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  isLipschitz_ineq (j : Fin 2) :
      Differentiable ℝ (lbProb.ineqCon j) ∧
        LipschitzWith (Real.toNNReal 1) (gradient (lbProb.ineqCon j)) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    · fin_cases j
      · exact (proj3 2).differentiable
      · exact (-proj3 2).differentiable
    · rw [grad_lbProb_ineq, grad_lbProb_ineq, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  isLipschitz_eq (i : Fin 1) :
      Differentiable ℝ (lbProb.eqCon i) ∧
        LipschitzWith (Real.toNNReal 1) (gradient (lbProb.eqCon i)) := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨(proj3 0).differentiable, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [grad_lbProb_eq, grad_lbProb_eq, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg

private lemma lbRun_isUniformlyEquivNorms :
    IsUniformlyEquivNorms 1 lbRun.νTr lbRun.νProb := by
  rw [isUniformlyEquivNorms_def]
  exact ⟨le_rfl, fun _ ↦ ⟨isEquivNorm_normTwoSeminorm 3, isEquivNorm_normTwoSeminorm 3⟩⟩

private lemma lbRun_isFullyLinearProblemModels :
    IsFullyLinearProblemModels lbProb.obj lbProb.ineqCon lbProb.eqCon
      lbRun.mf lbRun.mg lbRun.mh lbRun.covering lbRun.xSeq lbRun.ΔSeq lbRun.νTr
      1 1 1 1 2 2 1 2 2 1 2 2 1 := by
  rw [isFullyLinearProblemModels_def]
  dsimp only [lbRun]
  simp only [isEnlargedConstants_def, isFullyLinearVecOn_def, isFullyLinearOn_def,
    isInterpolatingVecAt_def]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun k ↦ ⟨?_, ?_, ?_, fun l ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun l ↦ ⟨by norm_num, by norm_num, by norm_num,
        ?_, ?_, fun y hy ↦ ?_⟩⟩
    · intro z
      by_cases hk : Even k
      · have heq : lbMf k l = fun w : EuclideanSpace ℝ (Fin 3) ↦
            w 1 + (2 * lbΔ k) * (w 0 - lbδ (k / 2)) := by ext w; simp [lbMf, hk]
        rw [heq]
        exact ((proj3 1).differentiableAt).add
          ((((proj3 0).differentiableAt).sub_const _).const_mul _)
      · have heq : lbMf k l = fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1 := by ext w; simp [lbMf, hk]
        rw [heq]; exact (proj3 1).differentiableAt
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      obtain rfl : l = 0 := Subsingleton.elim l 0
      rw [grad_lbMf, grad_lbMf, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
    · obtain rfl : l = 0 := Subsingleton.elim l 0
      have hball : ‖y - lbX k‖ ≤ lbΔ k := by simpa [normTwoSeminorm_apply] using hy.1
      by_cases hk : Even k
      · have hdiff : gradient (lbProb.obj 0) y - gradient (lbMf k 0) y =
            WithLp.toLp 2 ![-(2 * lbΔ k), 0, 0] := by
          rw [grad_lbProb_obj, grad_lbMf, ite_eq_left hk]
          ext m; fin_cases m <;> simp
        have hΔ2_nn : 0 ≤ 2 * lbΔ k := by linarith [lbΔ_pos k]
        have hgn : ‖gradient (lbProb.obj 0) y - gradient (lbMf k 0) y‖ = 2 * lbΔ k := by
          rw [hdiff, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Real.norm_eq_abs, abs_neg, abs_zero, abs_mul, abs_two,
            abs_of_pos (lbΔ_pos k)]
          norm_num [Real.sqrt_sq hΔ2_nn]
        have hy0 : |y 0 - lbδ (k / 2)| ≤ lbΔ k := by
          have hle : |(y - lbX k) 0| ≤ ‖y - lbX k‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - lbX k) 0
          simpa [lbX] using hle.trans hball
        refine ⟨hgn.le, ?_⟩
        calc |lbProb.obj 0 y - lbMf k 0 y| = 2 * lbΔ k * |y 0 - lbδ (k / 2)| := by
              simp [lbProb, lbMf, hk, abs_mul, abs_of_pos (lbΔ_pos k)]
          _ ≤ 2 * lbΔ k * lbΔ k := mul_le_mul_of_nonneg_left hy0 hΔ2_nn
          _ = 2 * (lbΔ k) ^ 2 := by ring
      · rw [grad_lbProb_obj, grad_lbMf, ite_eq_right hk, sub_self, norm_zero]
        refine ⟨by linarith [lbΔ_pos k], ?_⟩
        simp only [lbProb, lbMf, hk, ↓reduceIte, sub_self, abs_zero]
        positivity
  · refine ⟨by norm_num, by norm_num, by norm_num, fun j ↦ ⟨by norm_num, by norm_num, by norm_num,
        ?_, ?_, fun y hy ↦ ?_⟩⟩
    · intro z
      by_cases hk : Even k
      · fin_cases j <;> dsimp
        · have heq : lbMg k 0 = fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2 - lbΔ k * w 1 := by
            ext w; simp [lbMg, hk]
          rw [heq]
          exact ((proj3 2).differentiableAt).sub (((proj3 1).differentiableAt).const_mul _)
        · have heq : lbMg k 1 = fun w : EuclideanSpace ℝ (Fin 3) ↦ -w 2 - lbΔ k * w 1 := by
            ext w; simp [lbMg, hk]
          rw [heq]; exact ((-proj3 2).differentiableAt).sub
            (((proj3 1).differentiableAt).const_mul _)
      · fin_cases j <;> dsimp
        · have heq : lbMg k 0 = fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2 := by
            ext w; simp [lbMg, hk, lbProb]
          rw [heq]; exact (proj3 2).differentiableAt
        · have heq : lbMg k 1 = fun w : EuclideanSpace ℝ (Fin 3) ↦ -w 2 := by
            ext w; simp [lbMg, hk, lbProb]
          rw [heq]; exact (-proj3 2).differentiableAt
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [grad_lbMg, grad_lbMg, grad_lbProb_ineq, grad_lbProb_ineq, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
    · have hball : ‖y - lbX k‖ ≤ lbΔ k := by simpa [normTwoSeminorm_apply] using hy.1
      by_cases hk : Even k
      · have hy1 : |y 1| ≤ lbΔ k := by
          have hle : |(y - lbX k) 1| ≤ ‖y - lbX k‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - lbX k) 1
          simpa [lbX] using hle.trans hball
        have hval : |lbProb.ineqCon j y - lbMg k j y| ≤ 2 * (lbΔ k) ^ 2 := by
          have hdiff : lbProb.ineqCon j y - lbMg k j y = lbΔ k * y 1 := by
            fin_cases j <;> simp [lbProb, lbMg, hk]
          rw [hdiff, abs_mul, abs_of_pos (lbΔ_pos k)]
          calc lbΔ k * |y 1| ≤ lbΔ k * lbΔ k := mul_le_mul_of_nonneg_left hy1 (lbΔ_pos k).le
            _ ≤ 2 * (lbΔ k) ^ 2 := by nlinarith [lbΔ_pos k]
        have hgrad : ‖gradient (lbProb.ineqCon j) y - gradient (lbMg k j) y‖ ≤ 2 * lbΔ k := by
          have hdiff : gradient (lbProb.ineqCon j) y - gradient (lbMg k j) y =
              WithLp.toLp 2 ![0, lbΔ k, 0] := by
            fin_cases j <;> dsimp <;>
              rw [grad_lbProb_ineq, grad_lbMg, ite_eq_left hk] <;>
              ext m <;> fin_cases m <;> simp
          rw [hdiff, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Real.norm_eq_abs, abs_zero, abs_of_pos (lbΔ_pos k)]
          norm_num [Real.sqrt_sq (lbΔ_pos k).le]; linarith [lbΔ_pos k]
        exact ⟨hgrad, hval⟩
      · rw [grad_lbMg, ite_eq_right hk, sub_self, norm_zero]
        refine ⟨by linarith [lbΔ_pos k], ?_⟩
        simp only [lbMg, hk, ↓reduceIte, lbProb, sub_self, abs_zero]
        positivity
  · refine ⟨by norm_num, by norm_num, by norm_num, fun i ↦ ⟨by norm_num, by norm_num, by norm_num,
        fun z ↦ ?_, ?_, fun y hy ↦ ?_⟩⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have heq : lbMh k 0 = fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0 := rfl
      rw [heq]; exact (proj3 0).differentiableAt
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [grad_lbMh, grad_lbMh, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [grad_lbProb_eq, grad_lbMh, sub_self, norm_zero]
      refine ⟨by linarith [lbΔ_pos k], ?_⟩
      simp only [lbProb, lbMh, sub_self, abs_zero]
      positivity
  · obtain rfl : l = 0 := Subsingleton.elim l 0
    by_cases hk : Even k <;> simp [lbMf, hk, lbProb, lbX]
  · fin_cases j <;> by_cases hk : Even k <;> simp [lbMg, hk, lbProb, lbX]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [lbMh, lbProb]

private lemma lbRun_assHessNormBounded :
    AssHessNormBounded lbRun.mf lbRun.xSeq lbRun.ΔSeq lbRun.νTr 1 := by
  rw [assHessNormBounded_iff]
  dsimp only [lbRun]
  refine ⟨zero_lt_one, fun k l ↦ ?_⟩
  have hflk := ((isFullyLinearProblemModels_def ..).mp lbRun_isFullyLinearProblemModels).2.2.2 k
  have hmfl := (isFullyLinearOn_def ..).mp (((isFullyLinearVecOn_def ..).mp hflk.1).2.2.2 l)
  exact ⟨fun z _ ↦ hmfl.2.2.2.1 z, hmfl.2.2.2.2.1.lipschitzOnWith⟩

private lemma lbRun_normalStepsBounded : lbRun.NormalStepsBounded := by
  rw [lbRun.normalStepsBounded_iff]
  dsimp only [lbRun]
  intro k
  refine ⟨(assNormalStepExistsBounded_iff ..).mpr fun _ ↦ ?_, fun _ ↦ ?_⟩
  · refine ⟨lbN k, (lb_isNormalStep_all k).1, ?_⟩
    rw [normTwoSeminorm_apply, norm_lbN, lbProb_infeasibility_lbX]
    dsimp [lbCfg]; linarith [lbδ_pos (k / 2)]
  · rw [assNormalStepExistsBounded_iff]
    intro _
    refine ⟨lbN k, (isNormalStep_iff ..).mpr ⟨?_, fun v hv ↦ ?_⟩, ?_⟩
    · rw [mem_approxLinearizedFeasibleSet_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [grad_lbProb_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [lbProb, lbX, lbN]
      · fin_cases j
        · dsimp; rw [grad_lbProb_ineq_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three]
          simp [lbProb, lbX, lbN]
        · dsimp; rw [grad_lbProb_ineq_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three]
          simp [lbProb, lbX, lbN]
    · rw [norm_lbN]
      exact pow_le_pow_left₀ (lbδ_pos _).le (lb_isNormalStep_prob_lb k v hv) 2
    · rw [normTwoSeminorm_apply, norm_lbN, lbProb_infeasibility_lbX]
      dsimp [lbCfg]; linarith [lbδ_pos (k / 2)]

private lemma lbRun_assSufficientDecrease :
    AssSufficientDecrease lbRun.mf lbRun.mg lbRun.mh lbRun.xSeq lbRun.nSeq lbRun.dSeq
      lbRun.σSeq lbRun.ΔSeq lbRun.restoreIndices lbCfg.cSd lbCfg.W := by
  rw [assSufficientDecrease_iff]
  intro k hk
  have hk_even : Even k := Nat.not_odd_iff_even.mp hk
  dsimp only [lbRun]
  rw [lb_critVal_even hk_even]
  simp

private lemma lbRun_chi_odd {k : ℕ} (hk : Odd k) :
    lbRun.χ k = 1 ∧ lbRun.χTwo k = 1 := by
  have hω : lbRun.ω k = 1 := by
    rw [lbRun.ω_def, lbRun.xN_def, lbRun.linFeas_def]
    exact lb_critVal_odd hk
  have hω2 : lbRun.ωTwo k = 1 := by
    rw [lbRun.ωTwo_def, lbRun.xN_def, lbRun.linFeas_def]
    exact lb_critVal_odd hk
  rw [lbRun.χ_def, lbRun.χTwo_def, hω, hω2, modCrit_apply]
  norm_num

/-- **Counterexample to unrepaired non-restoration,
bounded-radius, and infinite-filter subsequence claims**:
`lbRun` is a `TrustRegionFilterRun` satisfying every standing assumption (`AssClosedBoundedSmooth`,
`IsUniformlyEquivNorms`, `IsFullyLinearProblemModels`, `AssHessNormBounded`,
`AssSufficientDecrease`, and `NormalStepsBounded`) with `lbRun.filterIndices.Infinite` and
`(1 / 2 : ℝ) < lbRun.χTwo k` for every `k ∈ lbRun.filterIndices` (because `(LB)` fails only at
rejected predecessors `2 * r ∉ acceptIndices`), yet:
1. `ΔSeq` is NOT bounded away from `0` on `filterIndices`
   (`Tendsto (fun r ↦ ΔSeq (2 * r + 1)) atTop (𝓝 0)`), refuting the bounded-radius claim without
   `(LB)` on rejected predecessors;
2. NO subsequence `{φ r} ⊆ filterIndices` satisfies `χ (φ r) → 0` (every `k ∈ filterIndices` has
   `χ k = 1`), refuting the literal `{k_ℓ} ⊆ filterIndices` claim without `(LB)` on rejected
   predecessors;
3. infinitely many `k > 0` satisfy `(1 / 2) < χ_{2, k}`, `Δ_k ≤ deltaRestore`, and
   `θ_k ≤ min deltaTheta δ_n` while `k ∈ restoreIndices`, refuting the non-restoration claim
   without `(LB)` on the rejected predecessor `k - 1`. -/
theorem del_bounded_infinite_filter_counterexample :
    ∃ (prob : MultiobjectiveProblem 3 1 1 2) (C : AlgorithmConstants)
      (run : TrustRegionFilterRun 3 1 1 2 prob C)
      (c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ),
      AssClosedBoundedSmooth prob run.covering Lf Lg Lh ∧
      IsUniformlyEquivNorms c run.νTr run.νProb ∧
      IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
        run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
        c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH ∧
      AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H ∧
      AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
        run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W ∧
      run.NormalStepsBounded ∧
      0 < cUbj ∧
      (∀ k, (∀ l, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj) ∧
            (∀ i, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj) ∧
            (∀ j, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj)) ∧
      0 < ε ∧
      run.filterIndices.Infinite ∧
      (∀ k ∈ run.filterIndices, ε < run.χTwo k) ∧
      Tendsto (fun r ↦ run.ΔSeq (2 * r + 1)) atTop (𝓝 0) ∧
      (¬ ∃ ΔMin > 0, ∀ k ∈ run.filterIndices, ΔMin ≤ run.ΔSeq k) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ r, φ r ∈ run.filterIndices) ∧
        Tendsto (run.χ ∘ φ) atTop (𝓝 0)) ∧
      ∃ k > 0, k ∈ run.restoreIndices ∧ ε < run.χTwo k ∧
        run.ΔSeq k ≤ deltaRestore C c cUbj H ef (cUbθConst C c Lg Lh edotG edotH cUbj) ε ∧
        run.θ k ≤ min (deltaTheta C (cUbθConst C c Lg Lh edotG edotH cUbj) ε) C.δn := by
  have hZ_inf : lbRun.filterIndices.Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩
  have hΔ_odd_lim : Tendsto (fun r ↦ lbRun.ΔSeq (2 * r + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r ↦ (1 / 4 : ℝ) ^ r * (1 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_const (1 / 4 : ℝ)
    refine hpow.congr fun r ↦ ?_
    dsimp [lbRun, lbΔ]
    rw [show 2 * r + 1 + 1 = 2 * r + 2 by ring, pow_add, pow_mul]
    norm_num
  have hgrad : ∀ k, (∀ l : Fin 1, ‖gradient (lbRun.mf k l) (lbRun.xSeq k)‖ ≤ 2) ∧
      (∀ i : Fin 1, ‖gradient (lbProb.eqCon i) (lbRun.xSeq k)‖ ≤ 2) ∧
      (∀ j : Fin 2, ‖gradient (lbProb.ineqCon j) (lbRun.xSeq k)‖ ≤ 2) := fun k ↦ by
    refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain rfl : l = 0 := Subsingleton.elim l 0
      dsimp [lbRun]; rw [grad_lbMf]
      by_cases hk : Even k
      · rw [ite_eq_left hk, EuclideanSpace.norm_eq]
        have hsum : (∑ i : Fin 3,
            ‖(WithLp.toLp 2 ![2 * lbΔ k, 1, 0] : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2) =
            (2 * lbΔ k) ^ 2 + 1 ^ 2 := by
          simp [Fin.sum_univ_three]
        rw [hsum]
        have hle : (2 * lbΔ k) ^ 2 + 1 ^ 2 ≤ 2 ^ 2 := by
          nlinarith [lbΔ_pos k, lbΔ_le_half k]
        exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (by norm_num)).le
      · rw [ite_eq_right hk, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      dsimp [lbRun]; rw [grad_lbProb_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    · dsimp [lbRun]; rw [grad_lbProb_ineq]
      fin_cases j <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hθ_lim : Tendsto lbRun.θ atTop (𝓝 0) := by
    have hθ_ev : ∀ k, lbRun.θ k = lbδ (k / 2) := fun k ↦ by
      rw [lbRun.θ_def]; exact lbProb_infeasibility_lbX k
    have hpow : Tendsto (fun r ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (2 * r)) atTop (𝓝 0) := by
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)).congr fun r ↦ ?_
        rw [pow_mul]; norm_num
      have hmul : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * r)))
          atTop (𝓝 0) := by
        simpa using ((h2.const_mul (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ))
      refine hmul.congr fun r ↦ ?_
      rw [pow_succ']
    have hδ_lim : Tendsto lbδ atTop (𝓝 0) := by
      refine squeeze_zero (fun r ↦ (lbδ_pos r).le) (fun r ↦ ?_) hpow
      dsimp [lbδ, lbΔ]
      have hpos : 0 < (1 / 2 : ℝ) ^ (2 * r + 1) := by positivity
      have hle1 : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1)) ^ (3 / 2 : ℝ)
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) *
              ((1 / 2 : ℝ) ^ (2 * r + 1)) ^ (1 / 2 : ℝ)) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) * 1) := by
            gcongr; exact Real.rpow_le_one hpos.le hle1 (by norm_num)
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1)) := by ring
    have hdiv_top : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    exact (hδ_lim.comp hdiv_top).congr fun k ↦ (hθ_ev k).symm
  set cUbθ := cUbθConst lbCfg 1 1 1 2 2 2
  have hcUbθ_pos : 0 < cUbθ := cUbθConst_pos zero_lt_one (by norm_num) (by norm_num)
  have hδR_pos : 0 < deltaRestore lbCfg 1 2 1 2 cUbθ (1 / 2) :=
    deltaRestore_pos zero_lt_one (by norm_num) zero_lt_one (by norm_num) hcUbθ_pos (by norm_num)
  have hδθ_pos : 0 < min (deltaTheta lbCfg cUbθ (1 / 2)) lbCfg.δn :=
    lt_min (deltaTheta_pos hcUbθ_pos (by norm_num)) lbCfg.hδn_pos
  have hev_Δ := hΔ_odd_lim.eventually (Iic_mem_nhds hδR_pos)
  have hev_θ := (hθ_lim.comp (tendsto_atTop_mono (fun r : ℕ ↦ by omega : ∀ r, r ≤ 2 * r + 1)
    tendsto_id)).eventually (Iic_mem_nhds hδθ_pos)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hev_Δ.and hev_θ)
  refine ⟨lbProb, lbCfg, lbRun, 1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1 / 2,
    lbRun_assClosedBoundedSmooth, lbRun_isUniformlyEquivNorms, lbRun_isFullyLinearProblemModels,
    lbRun_assHessNormBounded, lbRun_assSufficientDecrease, lbRun_normalStepsBounded,
    by norm_num, hgrad, by norm_num, hZ_inf, ?_, hΔ_odd_lim, ?_, ?_,
    2 * R + 1, by omega, ⟨R, rfl⟩, ?_, (hR R le_rfl).1, (hR R le_rfl).2⟩
  · intro k hk
    rw [(lbRun_chi_odd hk).2]
    norm_num
  · rintro ⟨ΔMin, hΔMin_pos, hbd⟩
    obtain ⟨r, hr⟩ := eventually_atTop.mp (hΔ_odd_lim.eventually (Iio_mem_nhds hΔMin_pos))
    have hle := hbd (2 * r + 1) ⟨r, rfl⟩
    linarith [hr r le_rfl]
  · rintro ⟨φ, _, hφ_Z, hφ_lim⟩
    have h1 : Tendsto (lbRun.χ ∘ φ) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun r ↦ ((lbRun_chi_odd (hφ_Z r)).1).symm
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hφ_lim h1
    norm_num at h01
  · rw [(lbRun_chi_odd ⟨R, rfl⟩).2]; norm_num

end UnrepairedLBCounterexample

end Papers.arxiv_2208_12094
