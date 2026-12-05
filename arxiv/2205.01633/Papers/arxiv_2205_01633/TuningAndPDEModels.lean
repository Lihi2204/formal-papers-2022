/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01633.ProximalADMM
public import Papers.arxiv_2205_01633.ApplicationConvergence

import Mathlib.Probability.Independence.Integration

/-!
# Comparison Iterate Sequences and Automated Hyper-Parameter Tuning Models

Section 4 constructions and non-vacuity witnesses for Pougkakiotis and Kalogerias, *A Zeroth-order
Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`):

1. **Multi-step iterate sequences & SPSA Rademacher unbiasedness**: `dszProxSGIterate`,
   `uniZProxSGIterate`, `spsaIterate`, `proxSSGIterate` (with `_zero`/`_succ` identities), and
   `integral_spsaEst_affine_rademacher` using `TauCeti.Probability.rademacherMeasure` (continuous
   PDE optimal control is formalized in `PDEOptimalControl.lean`).
2. **`pADMM` residual reduction & automated tuning grids**: `pADMMPrimalResidual`,
   `pADMMResidualReduction`, `DiscretizedPDEInstance`, `pADMMTuningIntegrand`, `tuningTrainGrid`
   (`card = 80`), `tuningOutGrid` (`card = 96`), `disjoint_tuningTrainGrid_tuningOutGrid`, and
   `exists_nontrivial_pADMMTuningIntegrand_witness`.
3. **Unconditional non-degenerate witness for `empiricalTuning_zProxSG_endToEnd`**:
   `exists_nonconvex_empiricalTuning_zProxSG_endToEnd` using
   `TauCeti.Probability.empiricalMeasureOfFintype` and `Optimization.expectedObjective`.
-/

public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Multi-Step Comparison Trajectories and SPSA Rademacher Unbiasedness -/

section ComparisonTrajectories

/-- Recursive iterate sequence `{x_t}_{t ≥ 0}` of Double-Smoothing `DSZ-ProxSG`. -/
@[expose] def dszProxSGIterate {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U₁ U₂ : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦ dszProxSGStep F r μ₁ μ₂ (α t)
      (dszProxSGIterate F r μ₁ μ₂ α x₀ U₁ U₂ ξ t ω) (U₁ t ω) (U₂ t ω) (ξ t ω)
/-- Initial iterate identity for `dszProxSGIterate`. -/
@[simp, grind =] theorem dszProxSGIterate_zero {E Ω Ξ : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U₁ U₂ : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    dszProxSGIterate F r μ₁ μ₂ α x₀ U₁ U₂ ξ 0 ω = x₀ := rfl
/-- One-step recursion identity for `dszProxSGIterate`. -/
@[simp, grind =] theorem dszProxSGIterate_succ {E Ω Ξ : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U₁ U₂ : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    dszProxSGIterate F r μ₁ μ₂ α x₀ U₁ U₂ ξ (t + 1) ω = dszProxSGStep F r μ₁ μ₂ (α t)
      (dszProxSGIterate F r μ₁ μ₂ α x₀ U₁ U₂ ξ t ω) (U₁ t ω) (U₂ t ω) (ξ t ω) := rfl

/-- Recursive iterate sequence `{x_t}_{t ≥ 0}` of Uniform-Smoothing `UniZ-ProxSG`. -/
@[expose] def uniZProxSGIterate {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦
      uniZProxSGStep F r μ (α t) (uniZProxSGIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω)
/-- Initial iterate identity for `uniZProxSGIterate`. -/
@[simp, grind =] theorem uniZProxSGIterate_zero {E Ω Ξ : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    uniZProxSGIterate F r μ α x₀ U ξ 0 ω = x₀ := rfl
/-- One-step recursion identity for `uniZProxSGIterate`. -/
@[simp, grind =] theorem uniZProxSGIterate_succ {E Ω Ξ : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    uniZProxSGIterate F r μ α x₀ U ξ (t + 1) ω =
      uniZProxSGStep F r μ (α t) (uniZProxSGIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω) := rfl

/-- Recursive iterate sequence `{x_t}_{t ≥ 0}` of `SPSA` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spsaIterate {d : ℕ} {Ω Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EReal) (μ : ℝ) (α : ℕ → ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (U : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦ spsaStep F r μ (α t) (spsaIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω)
/-- Initial iterate identity for `spsaIterate`. -/
@[simp, grind =] theorem spsaIterate_zero {d : ℕ} {Ω Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal) (μ : ℝ)
    (α : ℕ → ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (U : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) (ω : Ω) : spsaIterate F r μ α x₀ U ξ 0 ω = x₀ := rfl
/-- One-step recursion identity for `spsaIterate`. -/
@[simp, grind =] theorem spsaIterate_succ {d : ℕ} {Ω Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal) (μ : ℝ)
    (α : ℕ → ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (U : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    spsaIterate F r μ α x₀ U ξ (t + 1) ω =
      spsaStep F r μ (α t) (spsaIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω) := rfl

/-- Recursive iterate sequence `{x_t}_{t ≥ 0}` of Proximal Stochastic Subgradient (`ProxSSG`). -/
@[expose] def proxSSGIterate {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (G : E → Ξ → E) (r : E → EReal) (α : ℕ → ℝ≥0) (x₀ : E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦
      let x_t := proxSSGIterate G r α x₀ ξ t ω; proxSSGStep r (α t) x_t (G x_t (ξ t ω))
/-- Initial iterate identity for `proxSSGIterate`. -/
@[simp, grind =] theorem proxSSGIterate_zero {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (G : E → Ξ → E) (r : E → EReal) (α : ℕ → ℝ≥0) (x₀ : E) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    proxSSGIterate G r α x₀ ξ 0 ω = x₀ := rfl
/-- One-step recursion identity for `proxSSGIterate`. -/
@[simp, grind =] theorem proxSSGIterate_succ {E Ω Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (G : E → Ξ → E) (r : E → EReal) (α : ℕ → ℝ≥0) (x₀ : E) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    proxSSGIterate G r α x₀ ξ (t + 1) ω = proxSSGStep r (α t)
      (proxSSGIterate G r α x₀ ξ t ω) (G (proxSSGIterate G r α x₀ ξ t ω) (ξ t ω)) := rfl

private lemma ae_pi_rademacher {d : ℕ} :
    ∀ᵐ u : Fin d → ℝ ∂(Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)),
      ∀ j : Fin d, u j = 1 ∨ u j = -1 :=
  ae_all_iff.2 fun j ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) j).map_eq

/-- **Exact gradient unbiasedness of SPSA on affine objectives under Rademacher perturbations**:
under `P = Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)`, for any
`a x : EuclideanSpace ℝ (Fin d)`, `c : ℝ`, `μ ≠ 0`, and `z : Ξ`,
`∫ u, spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x (WithLp.toLp 2 u) z ∂P = a`. -/
theorem integral_spsaEst_affine_rademacher {d : ℕ} {Ξ : Type*}
    (a x : EuclideanSpace ℝ (Fin d)) (c : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (z : Ξ) :
    ∫ u : Fin d → ℝ, spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x (WithLp.toLp 2 u) z
      ∂(Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) = a := by
  set P : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  set g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x (WithLp.toLp 2 u) z
  have hg_meas : Measurable g := by
    refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    have hinner (s : ℝ) : Measurable (fun u : Fin d → ℝ ↦ ⟪a, x + s • WithLp.toLp 2 u⟫ + c) := by
      rw [show (fun u : Fin d → ℝ ↦ ⟪a, x + s • WithLp.toLp 2 u⟫ + c) =
          fun u ↦ (∑ j : Fin d, (x j + s * u j) * a j) + c by
        ext u; rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]]
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.add (measurable_const.mul (measurable_pi_apply j))).mul
          measurable_const).add measurable_const
    simp_rw [fun u : Fin d → ℝ ↦ show ⟪a, x - μ • WithLp.toLp 2 u⟫ + c =
      ⟪a, x + (-μ) • WithLp.toLp 2 u⟫ + c by rw [neg_smul, sub_eq_add_neg]]
    exact ((hinner μ).sub (hinner (-μ))).div (measurable_const.mul (measurable_pi_apply i))
  have hg_ae : ∀ᵐ u ∂P, ∀ i : Fin d, g u i = a i + ∑ j ∈ Finset.univ.erase i, a j * (u j / u i) :=
    ae_pi_rademacher.mono fun u hu i ↦ spsaEst_affine_coord a c hμ x (WithLp.toLp 2 u) z hu i
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (Real.sqrt ((d : ℝ) * (∑ j : Fin d, |a j|) ^ 2)) ?_
    filter_upwards [ae_pi_rademacher, hg_ae] with u hu hgu
    have hcoord_bd (i : Fin d) : |g u i| ≤ ∑ j : Fin d, |a j| := by
      rw [hgu i]
      calc |a i + ∑ j ∈ Finset.univ.erase i, a j * (u j / u i)|
          ≤ |a i| + ∑ j ∈ Finset.univ.erase i, |a j * (u j / u i)| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ = |a i| + ∑ j ∈ Finset.univ.erase i, |a j| := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases hu j with hj | hj <;> rcases hu i with hi | hi <;> simp [hj, hi]
        _ = ∑ j : Fin d, |a j| :=
            Finset.add_sum_erase Finset.univ (fun j ↦ |a j|) (Finset.mem_univ i)
    refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖g u i‖ ^ 2 = ∑ i : Fin d, |g u i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin d, (∑ j : Fin d, |a j|) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord_bd i) 2
      _ = (d : ℝ) * (∑ j : Fin d, |a j|) ^ 2 := by simp
  have hindep : iIndepFun (fun k (u : Fin d → ℝ) ↦ u k) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hint_coord_zero (k : Fin d) : ∫ u : Fin d → ℝ, u k ∂P = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) k
    have hm : Measurable (fun u : Fin d → ℝ ↦ u k) := measurable_pi_apply k
    have h1 : ∫ x : Fin d → ℝ, id (x k) ∂P = ∫ y : ℝ, id y ∂(P.map (fun f : Fin d → ℝ ↦ f k)) :=
      (integral_map hm.aemeasurable aestronglyMeasurable_id).symm
    rw [hmp.map_eq] at h1; exact h1.trans TauCeti.Probability.integral_id_rademacherMeasure
  ext i
  have hproj : (∫ u, g u ∂P) i = ∫ u, g u i ∂P := by
    let ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i (1 : ℝ))
    have hℓ : ∀ y : EuclideanSpace ℝ (Fin d), ℓ y = y i := fun y ↦ by
      change ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = y i
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    simpa only [hℓ] using (ℓ.integral_comp_comm hg_int).symm
  rw [hproj]
  have hcongr : ∫ u, g u i ∂P = ∫ u, (a i + ∑ j ∈ Finset.univ.erase i, a j * (u j * (u i)⁻¹)) ∂P :=
    integral_congr_ae (hg_ae.mono fun u hgu ↦ by simp only [hgu i, div_eq_mul_inv])
  have hprod_int (j : Fin d) : Integrable (fun u : Fin d → ℝ ↦ u j * (u i)⁻¹) P :=
    Integrable.of_bound
      ((measurable_pi_apply j).mul (measurable_pi_apply i).inv).aestronglyMeasurable 1
      (ae_pi_rademacher.mono fun u hu ↦ by
        rcases hu j with hj | hj <;> rcases hu i with hi | hi <;> simp [hj, hi])
  have hsum_int (s : Finset (Fin d)) :
      Integrable (fun u : Fin d → ℝ ↦ ∑ j ∈ s, a j * (u j * (u i)⁻¹)) P ∧
      ∫ u : Fin d → ℝ, (∑ j ∈ s, a j * (u j * (u i)⁻¹)) ∂P =
        ∑ j ∈ s, ∫ u : Fin d → ℝ, a j * (u j * (u i)⁻¹) ∂P := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert k s' hks ih =>
        have hk := (hprod_int k).const_mul (a k)
        refine ⟨by simpa only [Finset.sum_insert hks] using hk.fun_add ih.1, ?_⟩
        simp only [Finset.sum_insert hks]; rw [integral_add hk ih.1, ih.2]
  rw [hcongr, integral_add (integrable_const _) (hsum_int _).1, (hsum_int _).2]
  have hsum_zero : ∑ j ∈ Finset.univ.erase i, ∫ u : Fin d → ℝ, a j * (u j * (u i)⁻¹) ∂P = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hindep_ji : IndepFun (fun u : Fin d → ℝ ↦ u j) (fun u : Fin d → ℝ ↦ (u i)⁻¹) P :=
      (hindep.indepFun (Finset.ne_of_mem_erase hj)).comp measurable_id measurable_inv
    have hint_mul := hindep_ji.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply j).aestronglyMeasurable (measurable_pi_apply i).inv.aestronglyMeasurable
    rw [integral_const_mul, hint_mul, hint_coord_zero j, zero_mul, mul_zero]
  simp [hsum_zero, integral_const, probReal_univ]

end ComparisonTrajectories

/-! ### 2. `pADMM` Residual Reduction and Automated Hyper-Parameter Tuning Grids -/

section AutomatedTuningModels

/-- Euclidean primal residual `√(‖A x - b‖² + ‖w - x‖²)` of a `pADMMState`. -/
@[expose] def pADMMPrimalResidual {n m : ℕ}
  (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : pADMMState n m) : ℝ :=
  Real.sqrt (‖A s.x - b‖ ^ 2 + ‖s.w - s.x‖ ^ 2)
/-- Pointwise evaluation formula for `pADMMPrimalResidual`. -/
@[simp, grind =] theorem pADMMPrimalResidual_apply {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : pADMMState n m) :
    pADMMPrimalResidual A b s = Real.sqrt (‖A s.x - b‖ ^ 2 + ‖s.w - s.x‖ ^ 2) := rfl
/-- Nonnegativity of `pADMMPrimalResidual`. -/
theorem pADMMPrimalResidual_nonneg {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : pADMMState n m) :
    0 ≤ pADMMPrimalResidual A b s := Real.sqrt_nonneg _

/-- Relative primal residual reduction `r_k / r_0` after `k` steps of Algorithm `pADMM`. -/
@[expose] def pADMMResidualReduction {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (σ γ : ℝ) (s₀ : pADMMState n m) (k : ℕ) : ℝ :=
  pADMMPrimalResidual A b (pADMMIterate c Q R_x d lo hi A b σ γ s₀ k) / pADMMPrimalResidual A b s₀
/-- Pointwise evaluation formula for `pADMMResidualReduction`. -/
@[simp, grind =] theorem pADMMResidualReduction_apply {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (σ γ : ℝ) (s₀ : pADMMState n m) (k : ℕ) :
    pADMMResidualReduction c Q R_x d lo hi A b σ γ s₀ k =
      pADMMPrimalResidual A b (pADMMIterate c Q R_x d lo hi A b σ γ s₀ k) /
        pADMMPrimalResidual A b s₀ := rfl
/-- Nonnegativity of `pADMMResidualReduction`. -/
theorem pADMMResidualReduction_nonneg {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (σ γ : ℝ) (s₀ : pADMMState n m) (k : ℕ) :
    0 ≤ pADMMResidualReduction c Q R_x d lo hi A b σ γ s₀ k :=
  div_nonneg (pADMMPrimalResidual_nonneg _ _ _) (pADMMPrimalResidual_nonneg _ _ _)

/-- Discretized PDE-constrained quadratic program instance `(c, Q, d, lo, hi, A, b, s₀)` for
`pADMM` hyper-parameter tuning. -/
@[ext]
structure DiscretizedPDEInstance (n m : ℕ) where
  /-- Linear cost vector `c ∈ ℝⁿ`. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Quadratic Hessian operator `Q : ℝⁿ →L[ℝ] ℝⁿ`. -/
  Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Diagonal `ℓ₁` regularization weight vector `d ∈ ℝⁿ`. -/
  d : Fin n → ℝ
  /-- Box lower-bound vector `lo ∈ ℝⁿ`. -/
  lo : Fin n → ℝ
  /-- Box upper-bound vector `hi ∈ ℝⁿ`. -/
  hi : Fin n → ℝ
  /-- Linear equality constraint operator `A : ℝⁿ →L[ℝ] ℝᵐ`. -/
  A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Right-hand side vector `b ∈ ℝᵐ`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Initial `pADMM` state `(x₀, y₀, z₀)`. -/
  s₀ : pADMMState n m

/-- Sample residual-reduction integrand `F(σ, inst; k)` using `R_x = σ_hat • I_n - Off(inst.Q)`. -/
@[expose] def pADMMTuningIntegrand {n m : ℕ} (inst : DiscretizedPDEInstance n m)
    (σ_hat γ : ℝ) (k : ℕ) (σ : ℝ) : ℝ :=
  pADMMResidualReduction inst.c inst.Q (pADMMProxMetric σ_hat inst.Q)
    inst.d inst.lo inst.hi inst.A inst.b σ γ inst.s₀ k
/-- Pointwise evaluation formula for `pADMMTuningIntegrand`. -/
@[simp, grind =] theorem pADMMTuningIntegrand_apply {n m : ℕ} (inst : DiscretizedPDEInstance n m)
    (σ_hat γ : ℝ) (k : ℕ) (σ : ℝ) :
    pADMMTuningIntegrand inst σ_hat γ k σ = pADMMResidualReduction inst.c inst.Q
      (pADMMProxMetric σ_hat inst.Q) inst.d inst.lo inst.hi inst.A inst.b σ γ inst.s₀ k := rfl
/-- Nonnegativity of `pADMMTuningIntegrand`. -/
theorem pADMMTuningIntegrand_nonneg {n m : ℕ} (inst : DiscretizedPDEInstance n m)
    (σ_hat γ : ℝ) (k : ℕ) (σ : ℝ) : 0 ≤ pADMMTuningIntegrand inst σ_hat γ k σ :=
  pADMMResidualReduction_nonneg _ _ _ _ _ _ _ _ _ _ _ _

/-- Population automated tuning objective instantiated with `pADMMTuningIntegrand`. -/
theorem automatedTuningObj_pADMM_apply {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : Ω → DiscretizedPDEInstance n m)
    (σ_hat γ σ_min σ_max : ℝ) (k : ℕ) (σ : ℝ) :
    automatedTuningObj P (fun s inst ↦ pADMMTuningIntegrand inst σ_hat γ k s) ξ σ_min σ_max σ =
      ((∫ ω, pADMMPrimalResidual (ξ ω).A (ξ ω).b (pADMMIterate (ξ ω).c (ξ ω).Q
          (pADMMProxMetric σ_hat (ξ ω).Q) (ξ ω).d (ξ ω).lo (ξ ω).hi (ξ ω).A (ξ ω).b σ γ
          (ξ ω).s₀ k) / pADMMPrimalResidual (ξ ω).A (ξ ω).b (ξ ω).s₀ ∂P : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max) σ := by
  rw [automatedTuningObj_apply, Optimization.expectedObjective_apply]; rfl

/-- Empirical automated tuning objective instantiated with `pADMMTuningIntegrand`. -/
theorem empiricalTuningObj_pADMM_apply {n m N : ℕ} (ξ : Fin N → DiscretizedPDEInstance n m)
    (σ_hat γ σ_min σ_max : ℝ) (k : ℕ) (σ : ℝ) :
    empiricalTuningObj (fun s inst ↦ pADMMTuningIntegrand inst σ_hat γ k s) ξ σ_min σ_max σ =
      (((N : ℝ)⁻¹ * ∑ j : Fin N, pADMMPrimalResidual (ξ j).A (ξ j).b
          (pADMMIterate (ξ j).c (ξ j).Q (pADMMProxMetric σ_hat (ξ j).Q)
            (ξ j).d (ξ j).lo (ξ j).hi (ξ j).A (ξ j).b σ γ (ξ j).s₀ k) /
          pADMMPrimalResidual (ξ j).A (ξ j).b (ξ j).s₀ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max) σ := rfl

/-- Training grid `ℬ₁ = ℬ₂ = {0, 10⁻², 10⁻⁴, 10⁻⁶}` of regularization parameters. -/
@[expose] def tuningTrainB1 : Finset ℝ :=
  {0, (10 : ℝ) ^ (-2 : ℤ), (10 : ℝ) ^ (-4 : ℤ), (10 : ℝ) ^ (-6 : ℤ)}
/-- Training grid `ℳ = {(2³+1)², (2⁴+1)², (2⁵+1)², (2⁶+1)², (2⁷+1)²}` of problem sizes. -/
@[expose] def tuningTrainM : Finset ℕ :=
  {(2 ^ 3 + 1) ^ 2, (2 ^ 4 + 1) ^ 2, (2 ^ 5 + 1) ^ 2, (2 ^ 6 + 1) ^ 2, (2 ^ 7 + 1) ^ 2}
/-- Cartesian product training grid `ℬ₁ × ℬ₁ × ℳ` of `(β₁, β₂, n)` triples. -/
@[expose] def tuningTrainGrid : Finset (ℝ × ℝ × ℕ) := tuningTrainB1 ×ˢ tuningTrainB1 ×ˢ tuningTrainM
/-- Cardinality `|tuningTrainGrid| = 4 * 4 * 5 = 80`. -/
theorem tuningTrainGrid_card : tuningTrainGrid.card = 80 := by
  have hB1 : tuningTrainB1.card = 4 := by
    rw [tuningTrainB1, Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [tuningTrainGrid, Finset.card_product, Finset.card_product, hB1,
    show tuningTrainM.card = 5 by decide]

/-- Out-of-sample grid `ℬ̂₁ = ℬ̂₂ = {10⁻³, 5·10⁻³, 10⁻⁵, 5·10⁻⁵}`. -/
@[expose] def tuningOutB1 : Finset ℝ :=
  {(10 : ℝ) ^ (-3 : ℤ), 5 * (10 : ℝ) ^ (-3 : ℤ), (10 : ℝ) ^ (-5 : ℤ), 5 * (10 : ℝ) ^ (-5 : ℤ)}
/-- Out-of-sample grid `ℳ̂ = {(2³+1)², ..., (2⁸+1)²}` of problem sizes. -/
@[expose] def tuningOutM : Finset ℕ :=
  {(2 ^ 3 + 1) ^ 2, (2 ^ 4 + 1) ^ 2, (2 ^ 5 + 1) ^ 2, (2 ^ 6 + 1) ^ 2, (2 ^ 7 + 1) ^ 2,
    (2 ^ 8 + 1) ^ 2}
/-- Cartesian product out-of-sample grid `ℬ̂₁ × ℬ̂₁ × ℳ̂` of `(β₁, β₂, n)` triples. -/
@[expose] def tuningOutGrid : Finset (ℝ × ℝ × ℕ) := tuningOutB1 ×ˢ tuningOutB1 ×ˢ tuningOutM
/-- Cardinality `|tuningOutGrid| = 4 * 4 * 6 = 96`. -/
theorem tuningOutGrid_card : tuningOutGrid.card = 96 := by
  have hB1 : tuningOutB1.card = 4 := by
    rw [tuningOutB1, Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [tuningOutGrid, Finset.card_product, Finset.card_product, hB1,
    show tuningOutM.card = 6 by decide]

/-- Disjointness of `tuningTrainGrid` and `tuningOutGrid`. -/
theorem disjoint_tuningTrainGrid_tuningOutGrid : Disjoint tuningTrainGrid tuningOutGrid := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  rw [tuningTrainGrid, Finset.mem_product] at hp1; rw [tuningOutGrid, Finset.mem_product] at hp2
  simp only [tuningTrainB1, tuningOutB1, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  rcases hp1.1 with h1 | h1 | h1 | h1 <;> rcases hp2.1 with h2 | h2 | h2 | h2 <;>
    (norm_num at h1 h2; linarith)

/-- **Non-degenerate joint-hypothesis witness for `DiscretizedPDEInstance` and
`pADMMTuningIntegrand`**: on `n = 2`, `m = 1` with `Q = [[2, 1], [1, 2]]`, `A x = ![x 0 + x 1]`,
`b = ![1]`, `c = ![-9 / 5, -9 / 5]`, `d = ![1, 1]`, `lo = ![-2, -2]`, `hi = ![1.5, 1.5]`, and zero
initial state `s₀`, the instance has `inst.A ≠ 0`, `offDiagOp inst.Q ≠ 0`,
`0 < pADMMPrimalResidual inst.A inst.b inst.s₀`, `0 ≤ pADMMTuningIntegrand inst 2 1.618 1 1`, and
`pADMMTuningIntegrand inst 2 1.618 1 1 = 3 / 5`. -/
theorem exists_nontrivial_pADMMTuningIntegrand_witness :
    ∃ inst : DiscretizedPDEInstance 2 1,
      inst.A ≠ 0 ∧ (∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, inst.Q v⟫ = ⟪inst.Q u, v⟫) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪u, inst.Q u⟫) ∧ offDiagOp inst.Q ≠ 0 ∧
      ‖offDiagOp inst.Q‖ < 2 ∧ (∀ i : Fin 2, inst.lo i < inst.hi i) ∧
      0 < pADMMPrimalResidual inst.A inst.b inst.s₀ ∧
      0 ≤ pADMMTuningIntegrand inst 2 1.618 1 1 ∧
      pADMMTuningIntegrand inst 2 1.618 1 1 = 3 / 5 := by
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
        map_smul' := fun r x ↦ by
          ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 + x 1
        map_add' := fun x y ↦ by ext i; simp; ring
        map_smul' := fun r x ↦ by ext i; simp; ring }
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-9 / 5, -9 / 5]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let d : Fin 2 → ℝ := fun _ ↦ 1; let lo : Fin 2 → ℝ := fun _ ↦ -2; let hi : Fin 2 → ℝ :=
    fun _ ↦ 1.5
  let s₀ : pADMMState 2 1 := { x := 0, w := 0, y₁ := 0, y₂ := 0 }
  let inst : DiscretizedPDEInstance 2 1 :=
    { c := c, Q := Q, d := d, lo := lo, hi := hi, A := A, b := b, s₀ := s₀ }
  have hQ0 (x : EuclideanSpace ℝ (Fin 2)) : Q x 0 = 2 * x 0 + x 1 := rfl
  have hQ1 (x : EuclideanSpace ℝ (Fin 2)) : Q x 1 = x 0 + 2 * x 1 := rfl
  have hA0 (x : EuclideanSpace ℝ (Fin 2)) : A x 0 = x 0 + x 1 := rfl
  have hc0 : c 0 = -9 / 5 := rfl; have hc1 : c 1 = -9 / 5 := rfl; have hb0 : b 0 = 1 := rfl
  have hQ_symm (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, Q v⟫ = ⟪Q u, v⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hQ0, hQ1]; ring
  have hQ_psd (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪u, Q u⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, hQ0, hQ1]
    nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)]
  have hoff0 (x : EuclideanSpace ℝ (Fin 2)) : offDiagOp Q x 0 = x 1 := by
    simp [offDiagOp_apply, PiLp.sub_apply, Optimization.diagCLM_apply, hQ0, EuclideanSpace.single]
  have hoff1 (x : EuclideanSpace ℝ (Fin 2)) : offDiagOp Q x 1 = x 0 := by
    simp [offDiagOp_apply, PiLp.sub_apply, Optimization.diagCLM_apply, hQ1, EuclideanSpace.single]
  have hoff_ne : offDiagOp Q ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun T ↦ T (EuclideanSpace.single 0 (1 : ℝ)) 1) h0
    rw [hoff1] at hval; simp [EuclideanSpace.single] at hval
  have hoff_norm : ‖offDiagOp Q‖ < (2 : ℝ) := by
    have hle : ‖offDiagOp Q‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hoff0, hoff1]; linarith
    linarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun T ↦ T (EuclideanSpace.single 0 (1 : ℝ)) 0) h0
    simp [A, EuclideanSpace.single] at hval
  have hlohi_lt (i : Fin 2) : lo i < hi i := by norm_num [lo, hi]
  have hr0 : pADMMPrimalResidual A b s₀ = 1 := by
    have hsq : ‖A s₀.x - b‖ ^ 2 + ‖s₀.w - s₀.x‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [s₀, map_zero, zero_sub, sub_self, Real.norm_eq_abs, sq_abs, PiLp.neg_apply, hb0]
      norm_num
    rw [pADMMPrimalResidual_apply, hsq, Real.sqrt_sq zero_le_one]
  let R_x := pADMMProxMetric 2 Q; set s₁ := pADMMStep c Q R_x d lo hi A b 1 1.618 s₀
  have hopt := pADMMStep_optimality_pADMMProxMetric c hoff_norm d lo hi
    (fun i ↦ (hlohi_lt i).le) A b zero_lt_one 1.618 hQ_symm hQ_psd s₀
  have hs₁_w : s₁.w = 0 := by
    obtain ⟨hw_min, _⟩ := pADMM_w_subproblem_eq_proj_proximalMap c Q d lo hi
      (fun i ↦ (hlohi_lt i).le) A b zero_lt_one s₀.x s₀.y₁ s₀.y₂
    have hzero : (WithLp.toLp 2 fun i : Fin 2 ↦
        max (lo i) (min (hi i) (Real.softThreshold (|d i| / 1) (s₀.x i + 1⁻¹ * s₀.y₂ i)))) =
        (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; simp only [s₀, lo, hi, d, PiLp.zero_apply, zero_add, mul_zero, abs_one, div_one,
        Real.softThreshold_zero_right_of_nonneg zero_le_one]; norm_num
    rw [hzero] at hw_min; exact ((hopt.2.1 0).1 ((hw_min 0).2 rfl)).symm
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
  have hx0 : xStar 0 = 2 / 5 := rfl; have hx1 : xStar 1 = 2 / 5 := rfl
  have hbij := (pADMM_x_operator_bijective A hQ_psd hopt.1 zero_le_one).2
  have hnorm : pADMM_x_operator Q R_x A 1 s₁.x = pADMM_x_rhs c R_x A b 1 s₀.x 0 s₀.y₁ s₀.y₂ := by
    have h := hopt.2.2.2.1; rw [hs₁_w] at h; exact h
  have hinner_single (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      ⟪EuclideanSpace.single i (1 : ℝ), z⟫ = z i := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  have hAdj (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) : (A.adjoint y) i = y 0 := by
    rw [← hinner_single (A.adjoint y) i, ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply, Fin.sum_univ_one]
    fin_cases i <;> simp [A, EuclideanSpace.single]
  have hQe0 : Q (EuclideanSpace.single 0 (1 : ℝ)) 0 = 2 := by rw [hQ0]; simp [EuclideanSpace.single]
  have hQe1 : Q (EuclideanSpace.single 1 (1 : ℝ)) 1 = 2 := by rw [hQ1]; simp [EuclideanSpace.single]
  have hOp_eq : pADMM_x_operator Q R_x A 1 xStar =
      pADMM_x_rhs c R_x A b 1 s₀.x 0 s₀.y₁ s₀.y₂ := by
    ext i; rw [pADMM_x_operator_pADMMProxMetric_apply, pADMM_x_rhs_def]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      s₀, map_zero, zero_sub, one_mul, hAdj]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hQe0, hA0, hc0, hb0, hx0, hx1]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, hQe1, hA0, hc1, hb0, hx0, hx1]; norm_num
  have hs₁_x : s₁.x = xStar := hbij.1 (hnorm.trans hOp_eq.symm)
  have hr1 : pADMMPrimalResidual A b s₁ = 3 / 5 := by
    have hsq : ‖A s₁.x - b‖ ^ 2 + ‖s₁.w - s₁.x‖ ^ 2 = (3 / 5) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two,
        hs₁_w, hs₁_x]
      simp only [PiLp.sub_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs, hA0, hb0, hx0, hx1]
      norm_num
    rw [pADMMPrimalResidual_apply, hsq, Real.sqrt_sq (by norm_num)]
  have hinteg_eq : pADMMTuningIntegrand inst 2 1.618 1 1 = 3 / 5 := by
    rw [pADMMTuningIntegrand_apply, pADMMResidualReduction_apply, pADMMIterate_succ,
      pADMMIterate_zero]
    change pADMMPrimalResidual A b s₁ / pADMMPrimalResidual A b s₀ = 3 / 5; rw [hr1, hr0, div_one]
  exact ⟨inst, hA_ne, hQ_symm, hQ_psd, hoff_ne, hoff_norm, hlohi_lt, hr0 ▸ zero_lt_one,
    pADMMTuningIntegrand_nonneg inst 2 1.618 1 1, hinteg_eq⟩

end AutomatedTuningModels

/-! ### 3. Unconditional Non-Degenerate Witness for Empirical Automated Tuning -/

section EmpiricalTuningWitness

private def rationalBell (c s : ℝ) : ℝ := 1 / (1 + (s - c) ^ 2)

private lemma rationalBell_nonneg (c s : ℝ) : 0 ≤ rationalBell c s := by
  dsimp only [rationalBell]; positivity

private lemma abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  linarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x,
    show (|x| - 1) ^ 2 = |x| ^ 2 - 2 * |x| + 1 by ring]

private lemma not_convexOn_rationalBell (c : ℝ) : ¬ ConvexOn ℝ Set.univ (rationalBell c) := by
  intro hcvx
  have hc := hcvx.2 (mem_univ (c + 2)) (mem_univ (c - 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (c + 2) + (1 / 2 : ℝ) • (c - 2) = c := by ring
  rw [hmid] at hc; dsimp only [rationalBell] at hc; norm_num at hc

private lemma lipschitzWith_rationalBell (c : ℝ) : LipschitzWith 2 (rationalBell c) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]; dsimp only [rationalBell]; set u := s - c; set v := t - c
  have hdiff : 1 / (1 + u ^ 2) - 1 / (1 + v ^ 2) =
      (v - u) * (v + u) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
    field_simp [show 1 + u ^ 2 ≠ 0 by positivity, show 1 + v ^ 2 ≠ 0 by positivity]; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (1 + u ^ 2) * (1 + v ^ 2)),
    div_le_iff₀ (by positivity), NNReal.coe_ofNat,
    show |v - u| = |s - t| by rw [show v - u = -(s - t) by dsimp [u, v]; ring, abs_neg]]
  have hsum : |v + u| ≤ 2 * ((1 + u ^ 2) * (1 + v ^ 2)) :=
    calc |v + u| ≤ |v| + |u| := abs_add_le v u
      _ ≤ (1 + v ^ 2) + (1 + u ^ 2) := add_le_add (abs_le_one_add_sq v) (abs_le_one_add_sq u)
      _ ≤ 2 * ((1 + u ^ 2) * (1 + v ^ 2)) := by
          have : 0 ≤ u ^ 2 * v ^ 2 := by positivity
          linarith [sq_nonneg u, sq_nonneg v]
  calc |s - t| * |v + u| ≤ |s - t| * (2 * ((1 + u ^ 2) * (1 + v ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2 * |s - t| * ((1 + u ^ 2) * (1 + v ^ 2)) := by ring

private lemma rationalBell_num_le (u v w : ℝ) :
    1 - w * (u + v) - u * v ≤ 4 * ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) := by
  have h1 : 0 ≤ (2 * w + u) ^ 2 + (2 * w + v) ^ 2 + (2 * u + v) ^ 2 := by positivity
  have h2 : 0 ≤ u ^ 2 * v ^ 2 + u ^ 2 * w ^ 2 + v ^ 2 * w ^ 2 + u ^ 2 * v ^ 2 * w ^ 2 := by
    positivity
  linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]

private lemma isWeaklyConvex_rationalBell (c : ℝ) : IsWeaklyConvex 8 (rationalBell c) := by
  rw [isWeaklyConvex_iff]; refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, rationalBell, Real.norm_eq_abs, sq_abs]
  set u := s - c; set v := t - c; set w := a * u + b * v
  have hw_eq : a * s + b * t - c = w := by
    have : c = (a + b) * c := by rw [hab, one_mul]
    dsimp [u, v, w]; linarith
  rw [hw_eq]
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have hw : 0 < 1 + w ^ 2 := by positivity
  have hquad : a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2 = a * b * (u - v) ^ 2 := by
    have hst : s - t = u - v := by dsimp [u, v]; ring
    calc a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2
        = (a + b) * (a * s ^ 2 + b * t ^ 2) - (a * s + b * t) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by rw [← hst]; ring
  have hfrac : 1 / (1 + w ^ 2) - (a * (1 / (1 + u ^ 2)) + b * (1 / (1 + v ^ 2))) =
      a * b * (u - v) ^ 2 * (1 - w * (u + v) - u * v) /
        ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) := by
    field_simp [hu.ne', hv.ne', hw.ne']; have ha_sub : a = 1 - b := by linarith
    subst ha_sub; dsimp [w]; ring
  have hfrac_le : 1 / (1 + w ^ 2) - (a * (1 / (1 + u ^ 2)) + b * (1 / (1 + v ^ 2))) ≤
      4 * (a * b * (u - v) ^ 2) := by
    rw [hfrac, div_le_iff₀ (by positivity)]
    calc a * b * (u - v) ^ 2 * (1 - w * (u + v) - u * v)
        ≤ a * b * (u - v) ^ 2 * (4 * ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2))) :=
          mul_le_mul_of_nonneg_left (rationalBell_num_le u v w) (by positivity)
      _ = 4 * (a * b * (u - v) ^ 2) * ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) := by ring
  linarith [show (8 / 2 : ℝ) * (a * s ^ 2 + b * t ^ 2) = 4 * (a * s ^ 2 + b * t ^ 2) by ring,
    show (8 / 2 : ℝ) * (a * s + b * t) ^ 2 = 4 * (a * s + b * t) ^ 2 by ring]

/-- **Unconditional non-degenerate witness for `empiricalTuning_zProxSG_endToEnd`**:
with `m = 2`, `Ξ = Fin 2`, `[σ_min, σ_max] = [10⁻², 10²]`, `μ = 5 * 10⁻¹⁰`, `σ₀ = 1`, and the
nonconvex smooth weakly convex two-instance integrand `F s j = (1 + (s - j)²)⁻¹`, every hypothesis
and convergence rate conclusion of `empiricalTuning_zProxSG_endToEnd` holds for all `T : ℕ`. -/
theorem exists_nonconvex_empiricalTuning_zProxSG_endToEnd (T : ℕ) :
    let F : ℝ → Fin 2 → ℝ := fun s j ↦ 1 / (1 + (s - (j : ℝ)) ^ 2)
    let ξ : Fin 2 → Fin 2 := id
    let σ_min : ℝ := 1 / 100; let σ_max : ℝ := 100; let ρ : ℝ := 8
    let μ : ℝ := 5 * (10 : ℝ) ^ (-10 : ℤ); let Δ : ℝ := 2; let L : ℝ≥0 := 2; let σ₀ : ℝ := 1
    ¬ ConvexOn ℝ Set.univ (fun s ↦ F s 0) ∧ ¬ ConvexOn ℝ Set.univ (fun s ↦ F s 1) ∧
      (let Q : Measure (Fin 2) :=
        (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure (Fin 2))
      let P : Measure ((ℕ → ℝ) × (ℕ → Fin 2)) :=
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian ℝ)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
      let U : ℕ → ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ := fun t ω ↦ ω.1 t
      let ξ_proc : ℕ → ((ℕ → ℝ) × (ℕ → Fin 2)) → Fin 2 := fun t ω ↦ ω.2 t
      let r : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)
      let C : Fin 2 → ℝ := fun _ ↦ (L : ℝ)
      let γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
      let α : ℝ≥0 := zProxSGConstStep 1 ρ Δ (L : ℝ) T
      let P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
      let σ_out : ((ℕ → ℝ) × (ℕ → Fin 2)) × ℕ → ℝ :=
        fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc p.2 p.1
      let fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ_proc 0))
      let σhat_out : ((ℕ → ℝ) × (ℕ → Fin 2)) × ℕ → ℝ :=
        fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (σ_out p)
      let M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
        ((L : ℝ) * Real.sqrt ((Δ * ρ * 3) / ((T : ℝ) + 1)))
      IsProbabilityMeasure P ∧ IsStochasticWeaklyConvex P F (ξ_proc 0) ρ C ∧
        IsZProxSGProcess P F r ρ C U ξ_proc ∧
        compositeObj (Optimization.expectedObjective P F (ξ_proc 0)) r =
          empiricalTuningObj F ξ σ_min σ_max ∧
        (∀ t ω, zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc t ω ∈ Set.Icc σ_min σ_max) ∧
        (∀ p, σhat_out p ∈ Set.Icc σ_min σ_max) ∧
        ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ) (σhat_out p)‖
          ∂P_out ≤ 2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ)) / ρ) ∧
        ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ) (σhat_out p)‖ ^ 2
          ∂P_out ≤ 4 * (M + 4 * ρ * μ * (L : ℝ))) := by
  dsimp only
  set F : ℝ → Fin 2 → ℝ := fun s j ↦ 1 / (1 + (s - (j : ℝ)) ^ 2)
  set ξ : Fin 2 → Fin 2 := id
  set σ_min : ℝ := 1 / 100; set σ_max : ℝ := 100; set ρ : ℝ := 8
  set μ : ℝ := 5 * (10 : ℝ) ^ (-10 : ℤ); set Δ : ℝ := 2; set L : ℝ≥0 := 2; set σ₀ : ℝ := 1
  have hnc0 : ¬ ConvexOn ℝ Set.univ (fun s ↦ F s 0) := by
    convert not_convexOn_rationalBell 0 using 2; ext s; simp [F, rationalBell]
  have hnc1 : ¬ ConvexOn ℝ Set.univ (fun s ↦ F s 1) := by
    convert not_convexOn_rationalBell 1 using 2; ext s; simp [F, rationalBell]
  have hF_meas : Measurable (Function.uncurry F) := Measurable.div measurable_const
    (measurable_const.add ((measurable_fst.sub ((measurable_from_top :
      Measurable (fun j : Fin 2 ↦ (j : ℝ))).comp measurable_snd)).pow_const 2))
  have hF_wc (j : Fin 2) : IsWeaklyConvex ρ (fun s : ℝ ↦ F s (ξ j)) :=
    isWeaklyConvex_rationalBell (j : ℝ)
  have hF_lip (j : Fin 2) : LipschitzWith L (fun s : ℝ ↦ F s (ξ j)) :=
    lipschitzWith_rationalBell (j : ℝ)
  have hF_min (j : Fin 2) (s : ℝ) : (0 : ℝ) ≤ F s (ξ j) := rationalBell_nonneg (j : ℝ) s
  have hσ₀ : σ₀ ∈ Set.Icc σ_min σ_max := ⟨by norm_num [σ₀, σ_min], by norm_num [σ₀, σ_max]⟩
  have hμ : 0 < μ := by norm_num [μ]
  have hΔ_ge : TauCeti.moreauEnvelope (compositeObj (gaussianSmoothedFun μ
      (Optimization.expectedObjective
        (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure (Fin 2)) F id))
      (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)))
      ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ σ₀ - 0 ≤ Δ := by
    set Q : Measure (Fin 2) := (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure (Fin 2))
    have hQ_prob : IsProbabilityMeasure Q := inferInstance
    set f₀ := Optimization.expectedObjective Q F id; set fμ := gaussianSmoothedFun μ f₀
    set r := VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)
    set γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
    have hr_ccp : IsClosedConvexProper r :=
      isClosedConvexProper_charIndicator_Icc (by norm_num [σ_min, σ_max])
    have hf₀_formula (s : ℝ) : f₀ s = (1 / 2 : ℝ) * (F s 0 + F s 1) := by
      dsimp only [f₀, Q]; rw [Optimization.expectedObjective_apply,
        TauCeti.Probability.integral_empiricalMeasureOfFintype
          (Measurable.of_discrete.stronglyMeasurable), Fintype.card_fin, Fin.sum_univ_two]
      norm_num [ξ]
    have hf₀_lip : LipschitzWith L f₀ := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, hf₀_formula s₁, hf₀_formula s₂]
      have h0 := (hF_lip 0).dist_le_mul s₁ s₂; have h1 := (hF_lip 1).dist_le_mul s₁ s₂
      rw [Real.dist_eq, Real.dist_eq] at h0 h1; dsimp only [ξ, id_eq] at h0 h1
      have htri : |(1 / 2 : ℝ) * (F s₁ 0 + F s₁ 1) - (1 / 2 : ℝ) * (F s₂ 0 + F s₂ 1)| ≤
          (1 / 2 : ℝ) * (|F s₁ 0 - F s₂ 0| + |F s₁ 1 - F s₂ 1|) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num), show (F s₁ 0 + F s₁ 1) -
          (F s₂ 0 + F s₂ 1) = (F s₁ 0 - F s₂ 0) + (F s₁ 1 - F s₂ 1) by ring]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      linarith
    have hf₀_wc : IsWeaklyConvex ρ f₀ := by
      rw [isWeaklyConvex_iff]; refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
      simp only [hf₀_formula, smul_eq_mul]
      have h0 := (isWeaklyConvex_iff.1 (hF_wc 0)).2 (mem_univ s₁) (mem_univ s₂) ha hb hab
      have h1 := (isWeaklyConvex_iff.1 (hF_wc 1)).2 (mem_univ s₁) (mem_univ s₂) ha hb hab
      simp only [smul_eq_mul, ξ, id_eq] at h0 h1; linarith
    have hfμ_wc : IsWeaklyConvex ρ fμ := hf₀_wc.gaussianSmoothedFun hf₀_lip μ
    have hfμ_cont : Continuous fμ := (contDiff_gaussianSmoothedFun hf₀_lip hμ).continuous
    have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 (by positivity : 0 < 2 * ρ))
    have hργ : 0 < 1 - ρ * (γ : ℝ) := by change 0 < 1 - 8 * (2 * (8 : ℝ))⁻¹; norm_num
    have hσ₀_top : r σ₀ ≠ ⊤ := by
      simp only [r, VariationalAnalysis.charIndicator_of_mem hσ₀, ne_eq, EReal.zero_ne_top,
        not_false_eq_true]
    have hle_self := moreauEnvelope_compositeObj_add_le_self hfμ_wc hfμ_cont.lowerSemicontinuous
      hr_ccp hγ_pos hργ hσ₀_top
    have hnn : 0 ≤ ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖σ₀ - TauCeti.proximalMap (compositeObj fμ r) γ σ₀‖ ^ 2 := by positivity
    have hrσ₀ : (r σ₀).toReal = 0 := by
      simp only [r, VariationalAnalysis.charIndicator_of_mem hσ₀, EReal.toReal_zero]
    have happrox := abs_gaussianSmoothedFun_sub_le_of_nonneg hf₀_lip hμ.le σ₀
    rw [Module.finrank_self] at happrox
    have hf₀_le : f₀ σ₀ ≤ 1 := by
      rw [hf₀_formula]
      simp only [F, σ₀, Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one]
      norm_num
    have hμ_le : μ * (L : ℝ) * Real.sqrt (1 : ℕ) ≤ 1 := by
      simp only [Nat.cast_one, Real.sqrt_one, mul_one, L, NNReal.coe_ofNat, μ]; norm_num
    linarith [(abs_le.1 happrox).2]
  exact ⟨hnc0, hnc1, empiricalTuning_zProxSG_endToEnd F ξ
    (by norm_num [σ_min, σ_max]) (by norm_num [ρ]) (by norm_num [L]) hμ (by norm_num [Δ])
    hF_meas hF_wc hF_lip hF_min hσ₀ T hΔ_ge⟩

end EmpiricalTuningWitness

end Papers.arxiv_2205_01633
