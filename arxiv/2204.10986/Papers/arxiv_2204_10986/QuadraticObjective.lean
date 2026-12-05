module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2204_10986.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Objective Reduction Regret for Convex Quadratic Objectives in OPMM

This module formalizes the objective reduction regret analysis of the Online Proximal Method of
Multipliers (OPMM) when each loss function agrees on `C` with its positive-semidefinite quadratic
approximation (`f_t = q_0^t`), together with a concrete counterexample demonstrating that convexity
of the quadratic-approximation augmented Lagrangian is required for the bound and a positive
non-vacuity witness in dimension two.

## Main declarations

- **Optimal solution set**: `optimalSet`, `optimalSet_def`,
  `mem_optimalSet_iff`, `optimalSet_isCompact`,
  `optimalSet_nonempty`.
- **Objective reduction regret (repaired)**: `regret_quadratic_obj_pointwise`,
  `regret_quadratic_obj`.
- **Counterexample without augmented-Lagrangian convexity**:
  `counterexample_prop_qua_obj_without_convexity`.
- **Joint non-vacuity witness**: `regret_quadratic_obj_witness`.

## Source correspondence

Anchored to `arXiv:2204.10986v2` (`PMM_Nonconvex_Online_v2.tex`, Section 3):
- Proposition 10 (repaired with Assumption B4; see `README.md`): `optimalSet`,
  `regret_quadratic_obj_pointwise`, `regret_quadratic_obj`.
- Necessity of Assumption B4 in Proposition 10:
  `counterexample_prop_qua_obj_without_convexity`.
-/

namespace Papers.arxiv_2204_10986

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

/-! ### Optimal solution set -/

/-- Set of optimal solutions `S^* = argmin_{z ∈ Φ} ∑_{t=0}^{T-1} f_t(z)` over the feasible set
`Φ = feasibleSet C g`. -/
def optimalSet {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ feasibleSet C g | IsMinOn (fun w ↦ ∑ t ∈ Finset.range T, f t w) (feasibleSet C g) z}

/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℕ) :
    optimalSet C f g T =
      {z ∈ feasibleSet C g |
        IsMinOn (fun w ↦ ∑ t ∈ Finset.range T, f t w) (feasibleSet C g) z} := rfl

@[simp, grind =]
theorem mem_optimalSet_iff {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {T : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ optimalSet C f g T ↔
      z ∈ feasibleSet C g ∧
        IsMinOn (fun w ↦ ∑ t ∈ Finset.range T, f t w) (feasibleSet C g) z := Iff.rfl

private lemma feasibleSet_isCompact {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hC : IsCompact C)
    (hg : ∀ i : Fin p, ContinuousOn (g i) C) :
    IsCompact (feasibleSet C g) := by
  have hclosed : IsClosed (feasibleSet C g) := by
    have heq : feasibleSet C g = C ∩ ⋂ i : Fin p, (C ∩ g i ⁻¹' Set.Iic 0) := by
      ext x
      simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_Iic]
      exact ⟨fun ⟨hxC, hgx⟩ ↦ ⟨hxC, fun i ↦ ⟨hxC, hgx i⟩⟩, fun ⟨hxC, h⟩ ↦ ⟨hxC, fun i ↦ (h i).2⟩⟩
    rw [heq]
    exact hC.isClosed.inter (isClosed_iInter fun i ↦
      (hg i).preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic)
  exact hC.of_isClosed_subset hclosed fun _ hx ↦ (mem_feasibleSet_iff.mp hx).1

private lemma continuousOn_finset_sum {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (f : ι → E → ℝ) (C : Set E) (hf : ∀ i ∈ s, ContinuousOn (f i) C) :
    ContinuousOn (fun w ↦ ∑ i ∈ s, f i w) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When `C` is compact, the feasible set `feasibleSet C g` is nonempty, and all constraints `g i`
and losses `f t` (`t < T`) are continuous on `C`, the optimal set `optimalSet C f g T` is
nonempty. -/
theorem optimalSet_nonempty {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact C) (hPhi_ne : (feasibleSet C g).Nonempty)
    (hg : ∀ i : Fin p, ContinuousOn (g i) C) (hf : ∀ t < T, ContinuousOn (f t) C) :
    (optimalSet C f g T).Nonempty := by
  have hPhi_comp : IsCompact (feasibleSet C g) := feasibleSet_isCompact hC hg
  have hF_cont : ContinuousOn (fun w ↦ ∑ t ∈ Finset.range T, f t w) (feasibleSet C g) :=
    (continuousOn_finset_sum (Finset.range T) f C fun t ht ↦ hf t (Finset.mem_range.mp ht)).mono
      (fun _ hx ↦ (mem_feasibleSet_iff.mp hx).1)
  obtain ⟨z, hzPhi, hzMin⟩ := hPhi_comp.exists_isMinOn hPhi_ne hF_cont
  exact ⟨z, mem_optimalSet_iff.mpr ⟨hzPhi, hzMin⟩⟩

/-- When `C` is compact and all constraints `g i` and losses `f t` (`t < T`) are continuous on `C`,
the optimal set `optimalSet C f g T` is compact. -/
theorem optimalSet_isCompact {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact C) (hg : ∀ i : Fin p, ContinuousOn (g i) C)
    (hf : ∀ t < T, ContinuousOn (f t) C) :
    IsCompact (optimalSet C f g T) := by
  by_cases hPhi_ne : (feasibleSet C g).Nonempty
  · have hPhi_comp : IsCompact (feasibleSet C g) := feasibleSet_isCompact hC hg
    have hF_cont : ContinuousOn (fun w ↦ ∑ t ∈ Finset.range T, f t w) (feasibleSet C g) :=
      (continuousOn_finset_sum (Finset.range T) f C
        fun t ht ↦ hf t (Finset.mem_range.mp ht)).mono
        (fun _ hx ↦ (mem_feasibleSet_iff.mp hx).1)
    obtain ⟨z₀, hz₀⟩ := optimalSet_nonempty hC hPhi_ne hg hf
    obtain ⟨hz₀_phi, hz₀_min⟩ := mem_optimalSet_iff.mp hz₀
    have heq : optimalSet C f g T =
        feasibleSet C g ∩
          (fun w ↦ ∑ t ∈ Finset.range T, f t w) ⁻¹' Set.Iic (∑ t ∈ Finset.range T, f t z₀) := by
      ext z
      simp only [mem_optimalSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      refine ⟨fun ⟨hz, hmin⟩ ↦ ⟨hz, hmin hz₀_phi⟩, fun ⟨hz, hle⟩ ↦ ⟨hz, fun w hw ↦ ?_⟩⟩
      exact hle.trans (hz₀_min hw)
    have hclosed : IsClosed (optimalSet C f g T) := by
      rw [heq]
      exact hF_cont.preimage_isClosed_of_isClosed hPhi_comp.isClosed isClosed_Iic
    exact hPhi_comp.of_isClosed_subset hclosed fun _ hz ↦ (mem_optimalSet_iff.mp hz).1
  · have hemp : optimalSet C f g T = ∅ := by
      ext z
      simp only [mem_optimalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz
      exact (hPhi_ne ⟨z, hz⟩).elim
    rw [hemp]
    exact isCompact_empty

/-! ### Private algebraic and analytic helpers -/

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Θ.toEuclideanLin u, u⟫_ℝ := by
  rw [real_inner_comm]
  change 0 ≤ ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Θ u⟫_ℝ
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hΘ.dotProduct_mulVec_nonneg u.ofLp

private lemma div_two_mul_norm_add_smul_sq {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    (1 / (2 * σ)) * ‖u + σ • v‖ ^ 2 =
      (1 / (2 * σ)) * ‖u‖ ^ 2 + ⟪u, v⟫_ℝ + (σ / 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp [hσne]

private lemma continuousOn_of_lipschitzOn {E : Type*} [NormedAddCommGroup E] {C : Set E}
    {h : E → ℝ} {κ : ℝ} (hlip : ∀ a ∈ C, ∀ b ∈ C, |h a - h b| ≤ κ * ‖a - b‖) :
    ContinuousOn h C := by
  refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_
  refine ⟨ε / (max κ 0 + 1), by positivity, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hlip y hy x hx
  rw [← dist_eq_norm] at h1
  have hpos : (0 : ℝ) < max κ 0 + 1 := by positivity
  have h2 : κ * dist y x ≤ (max κ 0 + 1) * dist y x :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left κ 0]) dist_nonneg
  have h3 : (max κ 0 + 1) * dist y x < (max κ 0 + 1) * (ε / (max κ 0 + 1)) :=
    mul_lt_mul_of_pos_left hxy hpos
  rw [mul_div_cancel₀ _ hpos.ne'] at h3
  linarith

/-! ### Part A: Objective reduction regret under convex augmented Lagrangian -/

/-- Pointwise objective reduction regret bound for an OPMM trajectory when each loss `f t` equals
its positive-semidefinite quadratic approximation on the convex set `C`, the constraint quadratic
approximations minorize `g`, and each augmented Lagrangian `y ↦ augLagrangian ... y (lam t)` is
convex on `C`. -/
theorem regret_quadratic_obj_pointwise {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_f ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hσ : 0 < σ) (hα : 0 < α) (hT : 0 < T) (hC : Convex ℝ C)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ t < T, DifferentiableAt ℝ (f t) (x t))
    (hlip_f : ∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hpsd : ∀ t < T, (Θ₀ t).PosSemidef)
    (hq : ∀ t < T, ∀ i : Fin p, ∀ w ∈ C, quadApprox (g i) (Θ t i) (x t) w ≤ g i w)
    (hf_quad : ∀ t < T, ∀ w ∈ C, f t w = quadApprox (f t) (Θ₀ t) (x t) w)
    (hconv : ∀ t < T, ConvexOn ℝ C (fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t)))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ feasibleSet C g) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z +
        κ_f ^ 2 / α + σ * ν_g ^ 2 / 2 + α / (2 * (T : ℝ)) * ‖z - x 0‖ ^ 2 := by
  obtain ⟨hlam0, _, hstep_traj⟩ := (isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj
  obtain ⟨hzC, hzg⟩ := mem_feasibleSet_iff.mp hz
  have hterm : ∀ t ∈ Finset.range T,
      f t (x t) ≤
        f t z + κ_f ^ 2 / α + (1 / (2 * σ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
          σ * ν_g ^ 2 / 2 + (α / 2) * (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hsub_eq_obj :
        opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t) =
          fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t) +
            (α / 2) * ‖y - x t‖ ^ 2 :=
      funext fun y ↦ opmmSubproblemObj_def _ _ _ _ _ _ _ _ y
    have hmin : IsMinOn
        (fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t) + (α / 2) * ‖y - x t‖ ^ 2)
        C (x (t + 1)) := hsub_eq_obj ▸ (hstep_traj t).2.1
    have hprox := prox_isMinOn_ineq hC (hconv t ht) hα.le (hstep_traj t).1 hmin hzC
    rw [augLagrangian_def, augLagrangian_def, ← (hstep_traj t).2.2, ← hf_quad t ht z hzC] at hprox
    have hq_pos :
        ‖posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) z)‖ ≤
          ‖lam t + σ • constraintVec g z‖ := by
      have hcoord : ∀ i : Fin p,
          (lam t + σ • quadApproxVec g (Θ t) (x t) z) i ≤ (lam t + σ • constraintVec g z) i := by
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quadApproxVec_apply,
          constraintVec_apply]
        linarith [mul_le_mul_of_nonneg_left (hq t ht i z hzC) hσ.le]
      exact (norm_posPartVec_le_norm_posPartVec_of_le hcoord).trans (norm_posPartVec_le _)
    have hpen_le :
        (1 / (2 * σ)) * ‖posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) z)‖ ^ 2 ≤
          (1 / (2 * σ)) * ‖lam t‖ ^ 2 + ⟪lam t, constraintVec g z⟫_ℝ +
            (σ / 2) * ‖constraintVec g z‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hq_pos 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / (2 * σ))
      rwa [div_two_mul_norm_add_smul_sq hσ] at hmul
    have hinner_nonpos : ⟪lam t, constraintVec g z⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [constraintVec_apply, RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonpos_of_nonneg (hzg i) (htraj.lam_nonneg t i)
    have hg_sq : (σ / 2) * ‖constraintVec g z‖ ^ 2 ≤ σ * ν_g ^ 2 / 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bd z hzC) 2
      nlinarith
    have hgrad_bd : |⟪gradient (f t) (x t), x (t + 1) - x t⟫_ℝ| ≤ κ_f * ‖x (t + 1) - x t‖ :=
      abs_inner_grad_sub_le_of_lipschitzOn hC (htraj.mem_C t) (htraj.mem_C (t + 1))
        (htraj.mem_C t) (hdiff_f t ht).hasGradientAt (hlip_f t ht)
    have hquad_nonneg :
        0 ≤ ⟪(Θ₀ t).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef (hpsd t ht) (x (t + 1) - x t)
    have hdiff_bound :
        f t (x t) - quadApprox (f t) (Θ₀ t) (x t) (x (t + 1)) -
          (α / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤ κ_f ^ 2 / α := by
      rw [quadApprox_def]
      have hneg_inner : -⟪gradient (f t) (x t), x (t + 1) - x t⟫_ℝ ≤ κ_f * ‖x (t + 1) - x t‖ := by
        linarith [(abs_le.mp hgrad_bd).1]
      have hamgm : κ_f * ‖x (t + 1) - x t‖ - (α / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤ κ_f ^ 2 / α := by
        have hmul : (4 * α) * (κ_f * ‖x (t + 1) - x t‖ - (α / 4) * ‖x (t + 1) - x t‖ ^ 2) ≤
            (4 * α) * (κ_f ^ 2 / α) := by
          have hrhs : (4 * α) * (κ_f ^ 2 / α) = 4 * κ_f ^ 2 := by field_simp [hα.ne']
          rw [hrhs]
          nlinarith [sq_nonneg (2 * κ_f - α * ‖x (t + 1) - x t‖)]
        exact le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * α)
      linarith
    have hprox_nn : 0 ≤ (α / 4) * ‖x (t + 1) - x t‖ ^ 2 := by positivity
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele_lam : ∑ t ∈ Finset.range T, (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) ≤ 0 := by
    rw [Finset.sum_range_sub' (fun t ↦ ‖lam t‖ ^ 2) T, hlam0, norm_zero, zero_pow two_ne_zero]
    nlinarith [sq_nonneg ‖lam T‖]
  have htele_x : ∑ t ∈ Finset.range T, (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) ≤ ‖z - x 0‖ ^ 2 := by
    rw [Finset.sum_range_sub' (fun t ↦ ‖z - x t‖ ^ 2) T]
    nlinarith [sq_nonneg ‖z - x T‖]
  have hrhs_le :
      ∑ t ∈ Finset.range T,
          (f t z + κ_f ^ 2 / α + (1 / (2 * σ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
            σ * ν_g ^ 2 / 2 + (α / 2) * (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2)) ≤
        ∑ t ∈ Finset.range T, f t z + (T : ℝ) * (κ_f ^ 2 / α) + (T : ℝ) * (σ * ν_g ^ 2 / 2) +
          (α / 2) * ‖z - x 0‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have h1 : (1 / (2 * σ)) * ∑ t ∈ Finset.range T, (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) htele_lam
    have h2 : (α / 2) * ∑ t ∈ Finset.range T, (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) ≤
        (α / 2) * ‖z - x 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_left htele_x (by positivity)
    linarith
  have htot : ∑ t ∈ Finset.range T, f t (x t) ≤
      ∑ t ∈ Finset.range T, f t z + (T : ℝ) * (κ_f ^ 2 / α) + (T : ℝ) * (σ * ν_g ^ 2 / 2) +
        (α / 2) * ‖z - x 0‖ ^ 2 := hsum.trans hrhs_le
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hrhs_eq :
      (1 / (T : ℝ)) *
          (∑ t ∈ Finset.range T, f t z + (T : ℝ) * (κ_f ^ 2 / α) +
            (T : ℝ) * (σ * ν_g ^ 2 / 2) + (α / 2) * ‖z - x 0‖ ^ 2) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z +
          κ_f ^ 2 / α + σ * ν_g ^ 2 / 2 + α / (2 * (T : ℝ)) * ‖z - x 0‖ ^ 2 := by
    field_simp [hTne]
  linarith

/-- Objective reduction regret bound `O(T^(-1/2))` for an OPMM trajectory with step sizes
`σ = T^(-1/2)` and `α = T^(1/2)` when each loss `f t` equals its positive-semidefinite quadratic
approximation on the convex compact set `C`, the constraint quadratic approximations minorize `g`,
and each augmented Lagrangian `y ↦ augLagrangian ... y (lam t)` is convex on `C`. -/
theorem regret_quadratic_obj {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_f ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hσ : σ = (T : ℝ) ^ (-(1 / 2 : ℝ))) (hα : α = (T : ℝ) ^ ((1 / 2 : ℝ)))
    (hC : Convex ℝ C) (hC_compact : IsCompact C)
    (hg_cont : ∀ i : Fin p, ContinuousOn (g i) C) (hPhi_ne : (feasibleSet C g).Nonempty)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ t < T, DifferentiableAt ℝ (f t) (x t))
    (hlip_f : ∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hpsd : ∀ t < T, (Θ₀ t).PosSemidef)
    (hq : ∀ t < T, ∀ i : Fin p, ∀ w ∈ C, quadApprox (g i) (Θ t i) (x t) w ≤ g i w)
    (hf_quad : ∀ t < T, ∀ w ∈ C, f t w = quadApprox (f t) (Θ₀ t) (x t) w)
    (hconv : ∀ t < T, ConvexOn ℝ C (fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t) -
        sInf ((fun z ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z) '' feasibleSet C g) ≤
      (κ_f ^ 2 + (1 / 2) * ν_g ^ 2 +
        (1 / 2) * Metric.infDist (x 0) (optimalSet C f g T) ^ 2) *
        (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hσ_pos : 0 < σ := hσ ▸ Real.rpow_pos_of_pos hT_pos _
  have hα_pos : 0 < α := hα ▸ Real.rpow_pos_of_pos hT_pos _
  have hf_cont : ∀ t < T, ContinuousOn (f t) C := fun t ht ↦
    continuousOn_of_lipschitzOn (hlip_f t ht)
  have hopt_comp : IsCompact (optimalSet C f g T) := optimalSet_isCompact hC_compact hg_cont hf_cont
  have hopt_ne : (optimalSet C f g T).Nonempty :=
    optimalSet_nonempty hC_compact hPhi_ne hg_cont hf_cont
  obtain ⟨zStar, hzStar_opt, hdist_eq⟩ := hopt_comp.exists_infDist_eq_dist hopt_ne (x 0)
  obtain ⟨hzStar_phi, hzStar_min⟩ := mem_optimalSet_iff.mp hzStar_opt
  have hinf_eq :
      sInf ((fun z ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z) '' feasibleSet C g) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t zStar := by
    refine IsLeast.csInf_eq ⟨⟨zStar, hzStar_phi, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact mul_le_mul_of_nonneg_left (hzStar_min hw) (by positivity)
  have hnorm_eq : ‖zStar - x 0‖ = Metric.infDist (x 0) (optimalSet C f g T) := by
    rw [hdist_eq, dist_comm, dist_eq_norm]
  have hpt := regret_quadratic_obj_pointwise hσ_pos hα_pos hT hC htraj hdiff_f hlip_f hg_bd hpsd
    hq hf_quad hconv hzStar_phi
  have hinv_alpha : κ_f ^ 2 / α = κ_f ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hα, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
  have halpha_div : α / (2 * (T : ℝ)) = (1 / 2) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hrpow : (T : ℝ) ^ ((1 / 2 : ℝ)) / (T : ℝ) = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_sub hT_pos]
      norm_num
    calc α / (2 * (T : ℝ)) = (1 / 2) * ((T : ℝ) ^ ((1 / 2 : ℝ)) / (T : ℝ)) := by rw [hα]; ring
      _ = (1 / 2) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]
  rw [hnorm_eq, hinv_alpha, halpha_div, hσ] at hpt
  rw [hinf_eq]
  linarith

/-! ### Part B: Counterexample without augmented-Lagrangian convexity -/

private abbrev vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl

private lemma norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  refine (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg (u 0))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def ceGVal (u : ℝ) : ℝ := (24 / 5 : ℝ) * u * (1 - u) - (1 / 20 : ℝ)

private noncomputable def ceH (a l u : ℝ) : ℝ :=
  (3 / 10 : ℝ) * u + 3 * max 0 (l + (1 / 6 : ℝ) * ceGVal u) ^ 2 + 3 * (u - a) ^ 2

private lemma max_zero_sq_sub_mono {l r₁ r₂ : ℝ} (hl : 0 ≤ l) (hr : r₁ ≤ r₂) :
    max 0 r₂ ^ 2 - max 0 r₁ ^ 2 ≤ max 0 (l + r₂) ^ 2 - max 0 (l + r₁) ^ 2 := by
  rcases le_total 0 r₁ with hr₁ | hr₁
  · have hr₂ : 0 ≤ r₂ := hr₁.trans hr
    rw [max_eq_right hr₁, max_eq_right hr₂, max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rcases le_total 0 r₂ with hr₂ | hr₂
    · rw [max_eq_left hr₁, max_eq_right hr₂, max_eq_right (by linarith)]
      have hbd : max 0 (l + r₁) ≤ l := max_le hl (by linarith)
      have hsq : max 0 (l + r₁) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (le_max_left 0 _) hbd 2
      nlinarith
    · rw [max_eq_left hr₁, max_eq_left hr₂]
      have hle : max 0 (l + r₁) ≤ max 0 (l + r₂) := max_le_max_left 0 (by linarith)
      have hsq := pow_le_pow_left₀ (le_max_left 0 _) hle 2
      linarith

private lemma ceH_trap_low_lam_poly {δ₁ δ₂ ga gu : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 < δ₂)
    (hsum : δ₁ + δ₂ ≤ 1 / 10) (hga : 359 / 500 - (84 / 25) * δ₁ ≤ ga)
    (hgu : 359 / 500 + (12 / 5) * δ₂ ≤ gu) :
    0 < 3 * (δ₁ + δ₂) - 3 / 10 + (2 / 5) * (3 / 5 + δ₁ - δ₂) * (gu + ga) := by
  have hpos_m : 0 < 3 / 5 + δ₁ - δ₂ := by linarith
  have hsum_lb : 718 / 500 - (84 / 25) * δ₁ + (12 / 5) * δ₂ ≤ gu + ga := by linarith
  have hprod : (3 / 5 + δ₁ - δ₂) * (718 / 500 - (84 / 25) * δ₁ + (12 / 5) * δ₂) ≤
      (3 / 5 + δ₁ - δ₂) * (gu + ga) :=
    mul_le_mul_of_nonneg_left hsum_lb hpos_m.le
  have hδ₁_sq : δ₁ ^ 2 ≤ (1 / 10) * δ₁ := by
    have : 0 ≤ δ₁ * (1 / 10 - δ₁) := mul_nonneg hδ₁ (by linarith)
    linarith
  have hδ₂_sq : δ₂ ^ 2 ≤ (1 / 10) * δ₂ := by
    have : 0 ≤ δ₂ * (1 / 10 - δ₂) := mul_nonneg hδ₂.le (by linarith)
    linarith
  have hδ₁₂ : 0 ≤ δ₁ * δ₂ := mul_nonneg hδ₁ hδ₂.le
  have h_id :
      3 * (δ₁ + δ₂) - 3 / 10 +
        (2 / 5) * (3 / 5 + δ₁ - δ₂) * (718 / 500 - (84 / 25) * δ₁ + (12 / 5) * δ₂) =
      279 / 6250 + (346 / 125) * δ₁ + (1876 / 625) * δ₂ +
        (288 / 125) * δ₁ * δ₂ - (168 / 125) * δ₁ ^ 2 - (24 / 25) * δ₂ ^ 2 := by ring
  linarith

private lemma ceH_trap_low_lam {a l u : ℝ} (ha0 : 4 / 5 ≤ a) (ha1 : a ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 3 / 10) (hu0 : 0 ≤ u) (hu1 : u < 4 / 5) :
    ceH a l a < ceH a l u := by
  by_cases hu_mid : 1 / 5 ≤ u
  · have hg_diff : ceGVal u - ceGVal a = (24 / 5) * (a - u) * (a + u - 1) := by
      dsimp [ceGVal]; ring
    have hg_le : ceGVal a ≤ ceGVal u := by nlinarith
    have hmono := max_zero_sq_sub_mono hl0
      (mul_le_mul_of_nonneg_left hg_le (by norm_num : (0 : ℝ) ≤ 1 / 6))
    by_cases hd : 1 / 10 < a - u
    · have hpen_nn : 0 ≤ max 0 ((1 / 6 : ℝ) * ceGVal u) ^ 2 -
          max 0 ((1 / 6 : ℝ) * ceGVal a) ^ 2 := by
        have hle := max_le_max_left (0 : ℝ)
          (mul_le_mul_of_nonneg_left hg_le (by norm_num : (0 : ℝ) ≤ 1 / 6))
        have hsq := pow_le_pow_left₀ (le_max_left 0 _) hle 2
        linarith
      dsimp [ceH]
      nlinarith
    · push Not at hd
      set δ₁ : ℝ := a - 4 / 5
      set δ₂ : ℝ := 4 / 5 - u
      have hδ₁ : 0 ≤ δ₁ := sub_nonneg.mpr ha0
      have hδ₂ : 0 < δ₂ := sub_pos.mpr hu1
      have hδ_sum : δ₁ + δ₂ ≤ 1 / 10 := by dsimp [δ₁, δ₂]; linarith
      have hga_eq : ceGVal a = 359 / 500 - (72 / 25) * δ₁ - (24 / 5) * δ₁ ^ 2 := by
        dsimp [ceGVal, δ₁]; ring
      have hgu_eq : ceGVal u = 359 / 500 + (72 / 25) * δ₂ - (24 / 5) * δ₂ ^ 2 := by
        dsimp [ceGVal, δ₂]; ring
      have hga_lb : 359 / 500 - (84 / 25) * δ₁ ≤ ceGVal a := by
        have : 0 ≤ δ₁ * (1 / 10 - δ₁) := mul_nonneg hδ₁ (by linarith)
        linarith
      have hgu_lb : 359 / 500 + (12 / 5) * δ₂ ≤ ceGVal u := by
        have : 0 ≤ δ₂ * (1 / 10 - δ₂) := mul_nonneg hδ₂.le (by linarith)
        linarith
      have hga_pos : 0 ≤ ceGVal a := by linarith
      have hgu_pos : 0 ≤ ceGVal u := by linarith
      have hfac := ceH_trap_low_lam_poly hδ₁ hδ₂ hδ_sum hga_lb hgu_lb
      have hid : 3 * (u - a) ^ 2 + (3 / 10) * (u - a) +
          3 * (((1 / 6) * ceGVal u) ^ 2 - ((1 / 6) * ceGVal a) ^ 2) =
          (δ₁ + δ₂) * (3 * (δ₁ + δ₂) - 3 / 10 +
            (2 / 5) * (3 / 5 + δ₁ - δ₂) * (ceGVal u + ceGVal a)) := by
        have hgu_sub : ceGVal u - ceGVal a = (24 / 5) * (δ₁ + δ₂) * (3 / 5 + δ₁ - δ₂) := by
          dsimp [ceGVal, δ₁, δ₂]; ring
        calc 3 * (u - a) ^ 2 + (3 / 10) * (u - a) +
              3 * (((1 / 6) * ceGVal u) ^ 2 - ((1 / 6) * ceGVal a) ^ 2)
            = 3 * (δ₁ + δ₂) ^ 2 - (3 / 10) * (δ₁ + δ₂) +
                (1 / 12) * (ceGVal u - ceGVal a) * (ceGVal u + ceGVal a) := by
              dsimp [δ₁, δ₂]; ring
          _ = (δ₁ + δ₂) * (3 * (δ₁ + δ₂) - 3 / 10 +
                (2 / 5) * (3 / 5 + δ₁ - δ₂) * (ceGVal u + ceGVal a)) := by
              rw [hgu_sub]; ring
      have hpos_diff := mul_pos (by linarith : 0 < δ₁ + δ₂) hfac
      rw [max_eq_right (by positivity : (0 : ℝ) ≤ (1 / 6) * ceGVal u),
        max_eq_right (by positivity : (0 : ℝ) ≤ (1 / 6) * ceGVal a)] at hmono
      dsimp [ceH]
      linarith
  · push Not at hu_mid
    have hga_ub : ceGVal a ≤ 359 / 500 := by
      have hdiff : 359 / 500 - ceGVal a = (24 / 5) * (a - 4 / 5) * (a - 1 / 5) := by
        dsimp [ceGVal]; ring
      nlinarith
    have hmax_a : max 0 (l + (1 / 6 : ℝ) * ceGVal a) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have hsq_a : max 0 (l + (1 / 6 : ℝ) * ceGVal a) ^ 2 ≤ 1 / 4 := by
      have h := pow_le_pow_left₀ (le_max_left 0 _) hmax_a 2
      linarith
    dsimp [ceH]
    nlinarith [sq_nonneg (max 0 (l + (1 / 6 : ℝ) * ceGVal u))]

private lemma ceH_trap_high_lam {a l u : ℝ} (ha0 : 4 / 5 ≤ a)
    (hl : 3 / 10 < l) (hu0 : 0 ≤ u) (hu1 : u < 4 / 5) :
    ceH a l 1 < ceH a l u := by
  have hg1 : ceGVal 1 = -(1 / 20 : ℝ) := by dsimp [ceGVal]; norm_num
  have hgu_ge : -(1 / 20 : ℝ) ≤ ceGVal u := by dsimp [ceGVal]; nlinarith
  have hpos1 : 0 < l + (1 / 6 : ℝ) * ceGVal 1 := by rw [hg1]; linarith
  have hposu : 0 < l + (1 / 6 : ℝ) * ceGVal u := by linarith
  dsimp [ceH]
  rw [max_eq_right hpos1.le, max_eq_right hposu.le, hg1]
  by_cases hu_mid : 1 / 5 ≤ u
  · have hgu_lb : 359 / 500 ≤ ceGVal u := by
      have hdiff : ceGVal u - 359 / 500 = (24 / 5) * (u - 1 / 5) * (4 / 5 - u) := by
        dsimp [ceGVal]; ring
      nlinarith
    have hpen : 27 / 100 < 3 * ((l + (1 / 6) * ceGVal u) ^ 2 - (l + (1 / 6) * -(1 / 20)) ^ 2) := by
      have hfac : 3 * ((l + (1 / 6) * ceGVal u) ^ 2 - (l + (1 / 6) * -(1 / 20)) ^ 2) =
          (1 / 2) * (ceGVal u + 1 / 20) * (2 * l + (1 / 6) * (ceGVal u - 1 / 20)) := by ring
      rw [hfac]
      nlinarith
    have hpoly :
        3 * (u - a) ^ 2 - 3 * (1 - a) ^ 2 - (3 / 10) * (1 - u) + 27 / 100 =
          (6 / 5 + 6 * (4 / 5 - u)) * (a - 4 / 5) + 3 * (4 / 5 - u - 1 / 20) ^ 2 + 33 / 400 := by
      ring
    nlinarith [sq_nonneg (4 / 5 - u - 1 / 20)]
  · push Not at hu_mid
    have hpen_nn : 0 ≤ (l + (1 / 6) * ceGVal u) ^ 2 - (l + (1 / 6) * -(1 / 20)) ^ 2 := by
      nlinarith
    nlinarith

/-- Counterexample showing that omitting convexity of the quadratic-approximation augmented
Lagrangian allows the `O(T^(-1/2))` objective reduction regret bound to fail strictly, even when
all standing assumptions (nonempty convex compact domain, nonempty feasible set, feasible initial
point), Lipschitz and smoothness assumptions, Slater's condition, positive-semidefinite objective
Hessian, exact quadratic approximations (`f_t = q_0^t` and `q_i^t = g_i`), matrix norm bounds, and
the exact OPMM trajectory conditions hold simultaneously. -/
theorem counterexample_prop_qua_obj_without_convexity :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (Θ : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (lam : ℕ → EuclideanSpace ℝ (Fin 1))
      (T : ℕ) (κ_f κ_g ν_g L_f L_g ε₀ κ_q : ℝ) (xHat : EuclideanSpace ℝ (Fin 1)),
      0 < T ∧
      C.Nonempty ∧ Convex ℝ C ∧ IsCompact C ∧
      (feasibleSet C g).Nonempty ∧
      x 0 ∈ feasibleSet C g ∧
      0 < κ_f ∧ 0 < κ_g ∧ 0 < ν_g ∧ 0 < L_f ∧ 0 < L_g ∧ 0 < ε₀ ∧ 0 < κ_q ∧
      (∀ t a, a ∈ C → ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖) ∧
      (∀ i a, a ∈ C → ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖) ∧
      (∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g) ∧
      (∀ t a, a ∈ C → DifferentiableAt ℝ (f t) a) ∧
      (∀ t, ContinuousOn (fun a ↦ gradient (f t) a) C) ∧
      (∀ t a, a ∈ C → ∀ b ∈ C, ‖gradient (f t) a - gradient (f t) b‖ ≤ L_f * ‖a - b‖) ∧
      (∀ i, ContinuousOn (g i) C) ∧
      (∀ i a, a ∈ C → DifferentiableAt ℝ (g i) a) ∧
      (∀ i, ContinuousOn (fun a ↦ gradient (g i) a) C) ∧
      (∀ i a, a ∈ C → ∀ b ∈ C, ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖) ∧
      xHat ∈ C ∧ (∀ i, g i xHat ≤ -ε₀) ∧
      (∀ t, (Θ₀ t).IsSymm ∧ (Θ₀ t).PosSemidef) ∧
      (∀ t i, (Θ t i).IsSymm) ∧
      (∀ t i z, z ∈ C → quadApprox (g i) (Θ t i) (x t) z ≤ g i z) ∧
      (∀ t, ‖Θ₀ t‖ ≤ κ_q) ∧ (∀ t i, ‖Θ t i‖ ≤ κ_q) ∧
      (∀ t z, z ∈ C → f t z = quadApprox (f t) (Θ₀ t) (x t) z) ∧
      IsOPMMTrajectory C f g Θ₀ Θ ((T : ℝ) ^ (-(1 / 2 : ℝ))) ((T : ℝ) ^ ((1 / 2 : ℝ))) x lam ∧
      (κ_f ^ 2 + (1 / 2) * ν_g ^ 2 +
          (1 / 2) * Metric.infDist (x 0) (optimalSet C f g T) ^ 2) *
          (T : ℝ) ^ (-(1 / 2 : ℝ)) <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t) -
          sInf ((fun z ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z) '' feasibleSet C g) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (3 / 10 : ℝ) * y 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ ceGVal (y 0)
  let Θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let Θ : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (-(48 / 5 : ℝ)) • (1 : Matrix _ _ ℝ)
  let T : ℕ := 36
  let σ : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
  let α : ℝ := (T : ℝ) ^ ((1 / 2 : ℝ))
  have hα_val : α = 6 := by
    dsimp [α, T]
    rw [show (36 : ℝ) = (6 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hσ_val : σ = 1 / 6 := by
    dsimp [σ, T]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 36)]
    change α⁻¹ = 1 / 6
    rw [hα_val]; norm_num
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hC_conv : Convex ℝ C := by
    intro a ha b hb s t hs ht hst
    change (s • a + t • b) 0 ∈ Set.Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  have hvec1_cont : Continuous vec1 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hC_comp : IsCompact C := by
    have hC_img : C = vec1 '' Set.Icc (0 : ℝ) 1 := by
      ext y
      constructor
      · intro hy
        refine ⟨y 0, hy, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩
        exact hr
    rw [hC_img]
    exact isCompact_Icc.image hvec1_cont
  have hcoord0 : ∀ y : EuclideanSpace ℝ (Fin 1),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1) y = y 0 := fun y ↦ by
    rw [InnerProductSpace.toDual_apply_apply, inner_fin1, vec1_apply, one_mul]
  have hf_grad : ∀ t a, HasGradientAt (f t) (vec1 (3 / 10)) a := fun t a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : f t = fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (vec1 (3 / 10)) y := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, inner_fin1, vec1_apply]
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 (3 / 10))).hasFDerivAt
  have hf_grad_eq : ∀ t a, gradient (f t) a = vec1 (3 / 10) := fun t a ↦ (hf_grad t a).gradient
  have hg_grad : ∀ i a, HasGradientAt (g i) (vec1 ((24 / 5) * (1 - 2 * a 0))) a := fun i a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1)
    have hscalar : HasDerivAt ceGVal ((24 / 5 : ℝ) * (1 - 2 * a 0)) (a 0) := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (24 / 5 : ℝ) * r) (24 / 5) (a 0) := by
        simpa using (hasDerivAt_id (a 0)).const_mul (24 / 5 : ℝ)
      have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (a 0) := by
        simpa using (hasDerivAt_id (a 0)).const_sub (1 : ℝ)
      have h3 : HasDerivAt (fun r : ℝ ↦ (24 / 5 : ℝ) * r * (1 - r) - 1 / 20)
          ((24 / 5) * (1 - a 0) + (24 / 5) * a 0 * (-1)) (a 0) :=
        (h1.mul h2).sub_const (1 / 20 : ℝ)
      have hval : (24 / 5 : ℝ) * (1 - a 0) + (24 / 5) * a 0 * (-1) =
          (24 / 5 : ℝ) * (1 - 2 * a 0) := by ring
      rw [hval] at h3
      exact h3
    have hscalar' : HasDerivAt ceGVal ((24 / 5 : ℝ) * (1 - 2 * a 0)) (L a) := by
      rw [hcoord0 a]; exact hscalar
    have hcomp : HasFDerivAt (fun y ↦ ceGVal (L y)) (((24 / 5 : ℝ) * (1 - 2 * a 0)) • L) a :=
      hscalar'.comp_hasFDerivAt a L.hasFDerivAt
    have hL_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (vec1 ((24 / 5) * (1 - 2 * a 0))) = ((24 / 5 : ℝ) * (1 - 2 * a 0)) • L := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, L, smul_apply, smul_eq_mul,
        inner_fin1, one_mul]
    have hfun : g i = fun y ↦ ceGVal (L y) := by ext y; simp only [g, L, hcoord0]
    rw [hfun, hL_eq]
    exact hcomp
  have hg_grad_eq : ∀ i a, gradient (g i) a = vec1 ((24 / 5) * (1 - 2 * a 0)) := fun i a ↦
    (hg_grad i a).gradient
  have hq0_eq : ∀ t a z, quadApprox (f t) (Θ₀ t) a z = f t z := fun t a z ↦ by
    rw [quadApprox_def, hf_grad_eq t a, inner_fin1, vec1_apply]
    simp only [Θ₀, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, add_zero,
      PiLp.sub_apply, f]
    ring
  have hqi_eq : ∀ t i a z, quadApprox (g i) (Θ t i) a z = g i z := fun t i a z ↦ by
    rw [quadApprox_def, hg_grad_eq i a, inner_fin1, vec1_apply]
    have hlin : (Θ t i).toEuclideanLin (z - a) = (-(48 / 5 : ℝ)) • (z - a) := by
      change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (Θ t i) (z - a) =
        (-(48 / 5 : ℝ)) • (z - a)
      dsimp only [Θ]
      rw [map_smul, map_one, smul_apply, one_apply_eq_self]
    rw [hlin, real_inner_smul_left, inner_fin1]
    simp only [PiLp.sub_apply, g, ceGVal]
    ring
  have hsub_eq : ∀ t a l y,
      opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α a l y =
        ceH (a 0) (l 0) (y 0) - 3 * (l 0) ^ 2 := fun t a l y ↦ by
    rw [opmmSubproblemObj_def, augLagrangian_eq_sum, hq0_eq t a y, Fin.sum_univ_one,
      hqi_eq t 0 a y, hσ_val, hα_val, norm_fin1 l, norm_fin1 (y - a), sq_abs, sq_abs]
    simp only [f, g, ceH, PiLp.sub_apply]
    ring
  have hex_min : ∀ a l : EuclideanSpace ℝ (Fin 1),
      ∃ y ∈ C, IsMinOn (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l) C y := by
    intro a l
    have hcont : Continuous (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l) := by
      have heq : opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l =
          fun y ↦ ceH (a 0) (l 0) (y 0) - 3 * (l 0) ^ 2 :=
        funext fun y ↦ hsub_eq 0 a l y
      rw [heq]
      have hy0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      have hg_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ceGVal (y 0)) :=
        ((continuous_const.mul hy0).mul (continuous_const.sub hy0)).sub continuous_const
      refine (((continuous_const.mul hy0).add
        (continuous_const.mul ((continuous_const.max
          (continuous_const.add (continuous_const.mul hg_cont))).pow 2))).add
        (continuous_const.mul ((hy0.sub continuous_const).pow 2))).sub continuous_const
    exact hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  let step : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun p ↦
    let xNext := (hex_min p.1 p.2).choose
    (xNext, posPartVec (p.2 + σ • quadApproxVec g (Θ 0) p.1 xNext))
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun t ↦
    Nat.rec (vec1 1, 0) (fun _ p ↦ step p) t
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).1
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).2
  have htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam := by
    rw [isOPMMTrajectory_def]
    refine ⟨rfl, ⟨zero_le_one, le_rfl⟩, fun t ↦ ?_⟩
    have hspec := (hex_min (x t) (lam t)).choose_spec
    exact ⟨hspec.1, hspec.2, rfl⟩
  have htrap : ∀ t : ℕ, 4 / 5 ≤ x t 0 := by
    intro t
    induction t with
    | zero => change (4 / 5 : ℝ) ≤ 1; norm_num
    | succ k ih =>
      by_contra hlt; push Not at hlt
      have hxC : x k ∈ C := htraj.mem_C k
      have hx1C : x (k + 1) ∈ C := htraj.mem_C (k + 1)
      have hlam_nn : 0 ≤ lam k 0 := htraj.lam_nonneg k 0
      have hmin := ((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).2.2 k |>.2.1
      rcases le_or_gt (lam k 0) (3 / 10) with hl_le | hl_gt
      · have hle := hmin hxC
        rw [Set.mem_ofPred_eq] at hle
        rw [hsub_eq k, hsub_eq k] at hle
        linarith [ceH_trap_low_lam ih hxC.2 hlam_nn hl_le hx1C.1 hlt]
      · have h1C : vec1 1 ∈ C := ⟨zero_le_one, le_rfl⟩
        have hle := hmin h1C
        rw [Set.mem_ofPred_eq] at hle
        rw [hsub_eq k, hsub_eq k] at hle
        linarith [ceH_trap_high_lam ih hl_gt hx1C.1 hlt]
  have h0_phi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleSet C g := by
    rw [mem_feasibleSet_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
    change ceGVal 0 ≤ 0
    dsimp [ceGVal]; norm_num
  have hx0_phi : x 0 ∈ feasibleSet C g := by
    rw [mem_feasibleSet_iff]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩
    change ceGVal 1 ≤ 0
    dsimp [ceGVal]; norm_num
  have hopt_eq : optimalSet C f g T = {0} := by
    ext z
    simp only [mem_optimalSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzPhi, hzMin⟩
      have hle := hzMin h0_phi
      rw [Set.mem_ofPred_eq] at hle
      dsimp only [f, T] at hle
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, PiLp.zero_apply,
        mul_zero] at hle
      have hz0_ge : 0 ≤ z 0 := (mem_feasibleSet_iff.mp hzPhi).1.1
      have hz0_eq : z 0 = 0 := by linarith
      ext i; fin_cases i; exact hz0_eq
    · rintro rfl
      refine ⟨h0_phi, fun w hw ↦ ?_⟩
      rw [Set.mem_ofPred_eq]
      dsimp only [f, T]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, PiLp.zero_apply, mul_zero]
      have hw0 : 0 ≤ w 0 := (mem_feasibleSet_iff.mp hw).1.1
      positivity
  have hinfDist : Metric.infDist (x 0) (optimalSet C f g T) = 1 := by
    rw [hopt_eq, Metric.infDist_singleton, dist_zero_right, norm_fin1]
    change |(1 : ℝ)| = 1
    norm_num
  have hsInf_eq :
      sInf ((fun z ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z) '' feasibleSet C g) = 0 := by
    refine IsLeast.csInf_eq ⟨⟨0, h0_phi, by simp [f]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw0 : 0 ≤ w 0 := (mem_feasibleSet_iff.mp hw).1.1
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    dsimp [f]; positivity
  have hsum_ge : (6 / 25 : ℝ) ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t) := by
    have hterm : ∀ t ∈ Finset.range T, (6 / 25 : ℝ) ≤ f t (x t) := fun t _ ↦ by
      dsimp [f]; linarith [htrap t]
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, T] at hsum
    have h36 : (0 : ℝ) < (36 : ℝ) := by norm_num
    change (6 / 25 : ℝ) ≤ (1 / (36 : ℝ)) * ∑ t ∈ Finset.range 36, f t (x t)
    linarith
  have hΘ_norm : ∀ t i, ‖Θ t i‖ ≤ (48 / 5 : ℝ) := fun t i ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (Θ t i) v = (-(48 / 5 : ℝ)) • v := by
      dsimp only [Θ]
      rw [map_smul, map_one, smul_apply, one_apply_eq_self]
    rw [hv, norm_smul, Real.norm_eq_abs]
    norm_num
  refine ⟨C, f, g, Θ₀, Θ, x, lam, T, 3 / 10, 24 / 5, 23 / 20, 1, 48 / 5, 1 / 20, 48 / 5, 0,
    by norm_num, hC_ne, hC_conv, hC_comp, ⟨0, h0_phi⟩, hx0_phi,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htraj, ?_⟩
  · intro t a _ b _
    rw [norm_fin1 (a - b), PiLp.sub_apply]
    dsimp [f]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
  · intro i a ha b hb
    rw [norm_fin1 (a - b), PiLp.sub_apply]
    dsimp [g, ceGVal]
    have hfac : (24 / 5) * a 0 * (1 - a 0) - 1 / 20 - ((24 / 5) * b 0 * (1 - b 0) - 1 / 20) =
        (24 / 5) * (a 0 - b 0) * (1 - a 0 - b 0) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24 / 5)]
    have h1 : |1 - a 0 - b 0| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2, hb.2], by linarith [ha.1, hb.1]⟩
    nlinarith [abs_nonneg (a 0 - b 0)]
  · intro a ha
    rw [norm_fin1, constraintVec_apply]
    dsimp [g, ceGVal]
    rw [abs_le]
    exact ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2, sq_nonneg (a 0 - 1 / 2)]⟩
  · intro t a _; exact (hf_grad t a).differentiableAt
  · intro t
    have heq : (fun a ↦ gradient (f t) a) = fun _ ↦ vec1 (3 / 10) := funext (hf_grad_eq t)
    rw [heq]; exact continuousOn_const
  · intro t a _ b _
    rw [hf_grad_eq t a, hf_grad_eq t b, sub_self, norm_zero]
    positivity
  · intro i
    have hy0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact (((continuous_const.mul hy0).mul (continuous_const.sub hy0)).sub
      continuous_const).continuousOn
  · intro i a _; exact (hg_grad i a).differentiableAt
  · intro i
    have heq : (fun a ↦ gradient (g i) a) = fun a ↦ vec1 ((24 / 5) * (1 - 2 * a 0)) :=
      funext (hg_grad_eq i)
    rw [heq]
    have hy0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact (hvec1_cont.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul hy0)))).continuousOn
  · intro i a _ b _
    rw [hg_grad_eq i a, hg_grad_eq i b, norm_fin1, norm_fin1]
    simp only [PiLp.sub_apply]
    have hfac : (24 / 5 : ℝ) * (1 - 2 * a 0) - (24 / 5 : ℝ) * (1 - 2 * b 0) =
        (-(48 / 5 : ℝ)) * (a 0 - b 0) := by ring
    rw [hfac, abs_mul]
    norm_num
  · exact ⟨le_rfl, zero_le_one⟩
  · intro i; change ceGVal 0 ≤ -(1 / 20 : ℝ); dsimp [ceGVal]; norm_num
  · intro t; exact ⟨Matrix.isSymm_zero, Matrix.PosSemidef.zero⟩
  · intro t i; exact Matrix.IsSymm.smul Matrix.isSymm_one _
  · intro t i z _; rw [hqi_eq t i (x t) z]
  · intro t; simp only [Θ₀, norm_zero]; norm_num
  · exact hΘ_norm
  · intro t z _; rw [hq0_eq t (x t) z]
  · rw [hinfDist, hsInf_eq, sub_zero]
    change ((3 / 10 : ℝ) ^ 2 + 1 / 2 * (23 / 20 : ℝ) ^ 2 + 1 / 2 * 1 ^ 2) * σ <
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t)
    rw [hσ_val]
    linarith

/-! ### Part C: Positive non-vacuity witness in dimension two -/

private abbrev e0Fin2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private lemma inner_e0Fin2 (y : EuclideanSpace ℝ (Fin 2)) : ⟪e0Fin2, y⟫_ℝ = y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
  have hL : InnerProductSpace.toDual ℝ E x =
      (1 / 2 : ℝ) • ((2 : ℕ) • ((innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E))) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  exact hL ▸ h

/-- Joint non-vacuity witness for `regret_quadratic_obj` on a two-dimensional compact
Euclidean ball with strictly convex quadratic objective (`Θ₀ = I₂`) and strictly convex quadratic
constraint (`Θ = I₂`), verifying all hypotheses (including convexity of the augmented Lagrangian)
and deducing the `O(T^(-1/2))` regret bound. -/
theorem regret_quadratic_obj_witness :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (Θ₀ : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (Θ : ℕ → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (lam : ℕ → EuclideanSpace ℝ (Fin 1))
      (T : ℕ) (σ α κ_f ν_g : ℝ),
      0 < T ∧ σ = (T : ℝ) ^ (-(1 / 2 : ℝ)) ∧ α = (T : ℝ) ^ ((1 / 2 : ℝ)) ∧
      Convex ℝ C ∧ IsCompact C ∧
      (∀ i : Fin 1, ContinuousOn (g i) C) ∧ (feasibleSet C g).Nonempty ∧
      IsOPMMTrajectory C f g Θ₀ Θ σ α x lam ∧
      (∀ t < T, DifferentiableAt ℝ (f t) (x t)) ∧
      (∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖) ∧
      (∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g) ∧
      (∀ t < T, (Θ₀ t).PosSemidef) ∧
      (∀ t < T, ∀ i : Fin 1, ∀ w ∈ C, quadApprox (g i) (Θ t i) (x t) w ≤ g i w) ∧
      (∀ t < T, ∀ w ∈ C, f t w = quadApprox (f t) (Θ₀ t) (x t) w) ∧
      (∀ t < T, ConvexOn ℝ C
        (fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t))) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t (x t) -
          sInf ((fun z ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t z) '' feasibleSet C g) ≤
        (κ_f ^ 2 + (1 / 2) * ν_g ^ 2 +
          (1 / 2) * Metric.infDist (x 0) (optimalSet C f g T) ^ 2) *
          (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + y 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 4 : ℝ)
  let Θ₀ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Θ : ℕ → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let T : ℕ := 4
  let σ : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
  let α : ℝ := (T : ℝ) ^ ((1 / 2 : ℝ))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by norm_num [T]
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hT_pos _
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hC_comp : IsCompact C := isCompact_closedBall 0 1
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h1_lin : ∀ u : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u := fun u ↦ by
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 1 u = u
    rw [map_one, one_apply_eq_self]
  have hf_grad : ∀ t a, HasGradientAt (f t) (a + e0Fin2) a := fun t a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0Fin2) a := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
          fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0Fin2 y := by
        ext y; rw [InnerProductSpace.toDual_apply_apply, inner_e0Fin2]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0Fin2).hasFDerivAt
    rw [map_add]
    exact (hasGradientAt_half_norm_sq a).hasFDerivAt.fun_add hlin
  have hg_grad : ∀ i a, HasGradientAt (g i) a a := fun i a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasGradientAt_half_norm_sq a).hasFDerivAt.sub_const (1 / 4 : ℝ)
  have hf_quad_all : ∀ t a w, f t w = quadApprox (f t) (Θ₀ t) a w := fun t a w ↦ by
    rw [quadApprox_def, (hf_grad t a).gradient, h1_lin]
    have hnorm : ‖w‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, w - a⟫_ℝ + ‖w - a‖ ^ 2 := by
      have hw : w = a + (w - a) := by abel
      conv_lhs => rw [hw]
      exact norm_add_sq_real a (w - a)
    have hlin : w 0 = a 0 + ⟪e0Fin2, w - a⟫_ℝ := by
      rw [inner_e0Fin2, PiLp.sub_apply]; ring
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    dsimp [f]
    linarith
  have hg_quad_all : ∀ t i a w, quadApprox (g i) (Θ t i) a w = g i w := fun t i a w ↦ by
    rw [quadApprox_def, (hg_grad i a).gradient, h1_lin, real_inner_self_eq_norm_sq]
    have hnorm : ‖w‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, w - a⟫_ℝ + ‖w - a‖ ^ 2 := by
      have hw : w = a + (w - a) := by abel
      conv_lhs => rw [hw]
      exact norm_add_sq_real a (w - a)
    dsimp [g]
    linarith
  have hex_min : ∀ a : EuclideanSpace ℝ (Fin 2), ∀ l : EuclideanSpace ℝ (Fin 1),
      ∃ y ∈ C, IsMinOn (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l) C y := by
    intro a l
    have hcont : Continuous (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l) := by
      have heq : opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0) σ α a l =
          fun y ↦ f 0 y + (1 / (2 * σ)) * (max 0 (l 0 + σ * g 0 y) ^ 2 - ‖l‖ ^ 2) +
            (α / 2) * ‖y - a‖ ^ 2 := by
        ext y
        rw [opmmSubproblemObj_def, augLagrangian_eq_sum, ← hf_quad_all 0 a y, Fin.sum_univ_one,
          hg_quad_all 0 0 a y]
      rw [heq]
      have hf_cont : Continuous (f 0) :=
        (continuous_const.mul (continuous_norm.pow 2)).add
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      have hg_cont : Continuous (g 0) :=
        (continuous_const.mul (continuous_norm.pow 2)).sub continuous_const
      exact (hf_cont.add (continuous_const.mul
        (((continuous_const.max (continuous_const.add
          (continuous_const.mul hg_cont))).pow 2).sub continuous_const))).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    exact hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  let xInit : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)
  have hxInit_C : xInit ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xInit]
    norm_num
  let step : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun p ↦
    let xNext := (hex_min p.1 p.2).choose
    (xNext, posPartVec (p.2 + σ • quadApproxVec g (Θ 0) p.1 xNext))
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun t ↦
    Nat.rec (xInit, 0) (fun _ p ↦ step p) t
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (seq t).1
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (seq t).2
  have htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam := by
    rw [isOPMMTrajectory_def]
    refine ⟨rfl, hxInit_C, fun t ↦ ?_⟩
    have hspec := (hex_min (x t) (lam t)).choose_spec
    exact ⟨hspec.1, hspec.2, rfl⟩
  have hg_cont : ∀ i : Fin 1, ContinuousOn (g i) C := fun _ ↦
    ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const).continuousOn
  have hPhi_ne : (feasibleSet C g).Nonempty := by
    refine ⟨0, mem_feasibleSet_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun _ ↦ ?_⟩⟩
    dsimp [g]; norm_num
  have hdiff_f : ∀ t < T, DifferentiableAt ℝ (f t) (x t) := fun t _ ↦
    (hf_grad t (x t)).differentiableAt
  have hlip_f : ∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ (2 : ℝ) * ‖a - b‖ := by
    intro t _ a ha b hb
    have ha_le : ‖a‖ ≤ 1 := by simpa [C] using ha
    have hb_le : ‖b‖ ≤ 1 := by simpa [C] using hb
    have he0_norm : ‖e0Fin2‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have hdiff : f t a - f t b =
        (1 / 2 : ℝ) * (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) + ⟪e0Fin2, a - b⟫_ℝ := by
      rw [inner_e0Fin2, PiLp.sub_apply]
      dsimp [f]; ring
    rw [hdiff]
    have h1 : |(1 / 2 : ℝ) * (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖)| ≤ ‖a - b‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
      have htri : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
      nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg (‖a‖ - ‖b‖)]
    have h2 : |⟪e0Fin2, a - b⟫_ℝ| ≤ ‖a - b‖ := by
      simpa [he0_norm] using abs_real_inner_le_norm e0Fin2 (a - b)
    exact (abs_add_le _ _).trans (by linarith)
  have hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ (1 / 2 : ℝ) := by
    intro a ha
    have ha_le : ‖a‖ ≤ 1 := by simpa [C] using ha
    rw [norm_fin1, constraintVec_apply]
    dsimp [g]
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg ‖a‖], by nlinarith [norm_nonneg a]⟩
  have hpsd : ∀ t < T, (Θ₀ t).PosSemidef := fun _ _ ↦ Matrix.PosSemidef.one
  have hq : ∀ t < T, ∀ i : Fin 1, ∀ w ∈ C, quadApprox (g i) (Θ t i) (x t) w ≤ g i w :=
    fun t _ i w _ ↦ (hg_quad_all t i (x t) w).le
  have hf_quad : ∀ t < T, ∀ w ∈ C, f t w = quadApprox (f t) (Θ₀ t) (x t) w :=
    fun t _ w _ ↦ hf_quad_all t (x t) w
  have hconv : ∀ t < T,
      ConvexOn ℝ C (fun y ↦ augLagrangian (f t) g (Θ₀ t) (Θ t) σ (x t) y (lam t)) :=
    fun t _ ↦ (convexOn_augLagrangian_of_posSemidef (f t) g hσ_pos Matrix.PosSemidef.one
      (fun _ ↦ Matrix.PosSemidef.one) (x t) (lam t)).subset (Set.subset_univ C) hC_conv
  have hreg := regret_quadratic_obj (by norm_num : 0 < T) rfl rfl hC_conv hC_comp hg_cont hPhi_ne
    htraj hdiff_f hlip_f hg_bd hpsd hq hf_quad hconv
  exact ⟨C, f, g, Θ₀, Θ, x, lam, T, σ, α, 2, 1 / 2, by norm_num, rfl, rfl, hC_conv, hC_comp,
    hg_cont, hPhi_ne, htraj, hdiff_f, hlip_f, hg_bd, hpsd, hq, hf_quad, hconv, hreg⟩

end

end Papers.arxiv_2204_10986
