module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09090.GradientAndSmoothness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-!
# Global Convergence Analysis of Riemannian Conjugate Gradient (RCG)

Formalizes Section IV-A (Theorems 1–2, Proposition 2, and repaired Remark 1) and Appendices B–D
of Wu–Kim–Shim (`arXiv:2203.09090v1`).

## Main declarations

- **Theorem 1 (Zoutendijk condition, Eq. (44), Appendix B Eqs. (69)–(75))**:
  `descent_of_strongWolfe`, `zoutendijk_step_le`, `zoutendijk_step_le_of_pos`,
  `sum_zoutendijk_le_of_descent`, `sum_zoutendijk_le`, `theorem_1_zoutendijk_of_descent`,
  `theorem_1_zoutendijk`.
- **Proposition 2 (Fletcher–Reeves descent bound, Eq. (45), Appendix C Eqs. (76)–(79))**:
  `proposition_2_mul`, `proposition_2`.
- **Theorem 2 (Global convergence of RCG, Eq. (46), Appendix D Eqs. (80)–(90))**:
  `rcg_dir_normSq_step_le`, `rcg_dir_normSq_le_sum`, `summable_grad_pow_four_div_dir_normSq`,
  `theorem_2_rcg_convergence`.
- **Repaired Remark 1 (Stationary accumulation point)**: `continuous_prodNorm`,
  `theorem_2_stationary_accumulation`.

## Source correspondence

- `bare_jrnl.tex`: Section IV-A (`L675–711`, Theorem 1 Eq. (44), Proposition 2 Eq. (45),
  Theorem 2 Eq. (46), Remark 1), Appendix B (`L980–1003`, Eqs. (69)–(75)), Appendix C
  (`L1006–1024`, Eqs. (76)–(79)), Appendix D (`L1027–1059`, Eqs. (80)–(90)).

## Mathematical remarks

- Concerning Remark 1 (`bare_jrnl.tex:709-711`), `liminf ‖grad_M L(x_i)‖ = 0` together with
  compactness of `M_θ × M_W` yields a stationary accumulation point (`grad_M L(x^*) = 0`), not
  necessarily a local minimizer (see `theorem_2_stationary_accumulation`).
-/

public section

namespace Papers.arxiv_2203_09090

open Filter Finset
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

private lemma prodInner_zero_left {N M K : ℕ}
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner (0 : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) v = 0 := by
  simpa using prodInner_smul_left (0 : ℝ) v v

private lemma prodInner_zero_right {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u (0 : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) = 0 := by
  rw [prodInner_comm]; exact prodInner_zero_left u

private lemma prodNormSq_neg {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq (-u) = prodNormSq u := by
  rw [← prodNorm_sq, prodNorm_neg, prodNorm_sq]

private def prodToEucCLM {N M K : ℕ} :
    ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →L[ℝ]
      EuclideanSpace ℂ (Fin N ⊕ (Fin M × Fin K)) :=
  ({ toFun := prodToEuc
     map_add' := prodToEuc_add
     map_smul' := fun c u ↦ by rw [prodToEuc_smul, RingHom.id_apply] } :
    ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin N ⊕ (Fin M × Fin K))).toContinuousLinearMap

/-- Continuity of `prodNorm` on `(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ`. -/
theorem continuous_prodNorm {N M K : ℕ} :
    Continuous (prodNorm : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ → ℝ) := by
  have heq : (prodNorm : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ → ℝ) =
      fun x ↦ ‖prodToEucCLM x‖ := by
    ext x
    exact (norm_prodToEuc x).symm
  rw [heq]
  exact continuous_norm.comp prodToEucCLM.continuous

/-! ### 1. Zoutendijk Condition (Theorem 1, Eq. (44), Appendix B Eqs. (69)–(75)) -/

section Zoutendijk

/-- When `0 < c₂`, the strong Wolfe curvature condition implies that `D` is a descent direction:
`prodInner (riemannianGradL ... x) D ≤ 0`. -/
theorem descent_of_strongWolfe {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {α : ℝ}
    (hc₂ : 0 < c₂)
    (hsw : SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α) :
    prodInner (riemannianGradL d G u rMin p lmbd x) D ≤ 0 := by
  have hcurv :=
    ((satisfiesRiemannianStrongWolfe_def d G u σSq rMin p lmbd c₁ c₂ x D α).mp hsw).2.2
  have hnonneg : 0 ≤ -c₂ * prodInner (riemannianGradL d G u rMin p lmbd x) D :=
    (abs_nonneg _).trans hcurv
  nlinarith

/-- One-step Zoutendijk decrease bound (Appendix B Eqs. (69)–(74)). -/
theorem zoutendijk_step_le {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ K_lip : ℝ} {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {α : ℝ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hK : 0 < K_lip)
    (hLip : prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D)) -
        riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) ≤
      K_lip * prodNorm (α • D))
    (hdesc : prodInner (riemannianGradL d G u rMin p lmbd x) D ≤ 0)
    (hsw : SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α) :
    risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
      risLagrangianProd d G u σSq rMin p lmbd x -
        (c₁ * (1 - c₂) / K_lip) *
          (prodInner (riemannianGradL d G u rMin p lmbd x) D ^ 2 / prodNormSq D) := by
  rcases ((satisfiesRiemannianStrongWolfe_iff_eq42 d G u σSq rMin p lmbd hx hD).mp hsw) with
    ⟨hα, harm, hcurv⟩
  set g0 := riemannianGradL d G u rMin p lmbd x
  set g1 := riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D))
  by_cases hD0 : D = 0
  · subst hD0
    have h0 : prodInner g0 (0 : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) = 0 :=
      prodInner_zero_right g0
    rw [h0, smul_zero, prodRetract_zero hx.1 hx.2]
    norm_num
  · have hD_sq_pos : 0 < prodNormSq D :=
      lt_of_le_of_ne (prodNormSq_nonneg D) (Ne.symm (mt (prodNormSq_eq_zero_iff D).mp hD0))
    have hcurv_low : c₂ * prodInner g0 D ≤ prodInner g1 D := by
      have habs := (abs_le.mp hcurv).1
      linarith
    have h69 : (c₂ - 1) * prodInner g0 D ≤ prodInner (g1 - g0) D := by
      rw [prodInner_sub_left]; linarith
    have h70 : g1 - g0 = g1 - riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0) := by
      rw [prodRetract_zero hx.1 hx.2]
    have h71 : prodInner (g1 - g0) D ≤ prodNorm (g1 - g0) * prodNorm D :=
      (le_abs_self _).trans (abs_prodInner_le_prodNorm_mul (g1 - g0) D)
    have h72_step : prodNorm (g1 - g0) * prodNorm D ≤ α * K_lip * prodNormSq D := by
      rw [h70]
      have hL' : prodNorm (g1 - riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) ≤
          K_lip * (α * prodNorm D) := by
        simpa [prodNorm_smul, abs_of_pos hα] using hLip
      calc prodNorm (g1 - riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) *
            prodNorm D
          ≤ (K_lip * (α * prodNorm D)) * prodNorm D :=
            mul_le_mul_of_nonneg_right hL' (prodNorm_nonneg D)
        _ = α * K_lip * prodNorm D ^ 2 := by ring
        _ = α * K_lip * prodNormSq D := by rw [prodNorm_sq]
    have h72 : (1 - c₂) * (-prodInner g0 D) ≤ α * K_lip * prodNormSq D := by linarith
    have hcoeff_nonneg : 0 ≤ c₁ * (-prodInner g0 D) := mul_nonneg hc₁.le (neg_nonneg.mpr hdesc)
    have hmul := mul_le_mul_of_nonneg_left h72 hcoeff_nonneg
    have hdenom_pos : 0 < K_lip * prodNormSq D := mul_pos hK hD_sq_pos
    have h74_step : (c₁ * (1 - c₂) / K_lip) * (prodInner g0 D ^ 2 / prodNormSq D) ≤
        -(c₁ * α * prodInner g0 D) := by
      have heq1 : (c₁ * (1 - c₂) / K_lip) * (prodInner g0 D ^ 2 / prodNormSq D) =
          (c₁ * (-prodInner g0 D) * ((1 - c₂) * (-prodInner g0 D))) /
            (K_lip * prodNormSq D) := by
        field_simp [hK.ne', hD_sq_pos.ne']
      have heq2 : -(c₁ * α * prodInner g0 D) =
          (c₁ * (-prodInner g0 D) * (α * K_lip * prodNormSq D)) / (K_lip * prodNormSq D) := by
        field_simp [hK.ne', hD_sq_pos.ne']
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_right hmul hdenom_pos.le
    linarith

/-- One-step Zoutendijk decrease bound when `0 < c₂` (deriving descent automatically). -/
theorem zoutendijk_step_le_of_pos {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ K_lip : ℝ} {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {α : ℝ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂ : c₂ < 1) (hK : 0 < K_lip)
    (hLip : prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D)) -
        riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) ≤
      K_lip * prodNorm (α • D))
    (hsw : SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α) :
    risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
      risLagrangianProd d G u σSq rMin p lmbd x -
        (c₁ * (1 - c₂) / K_lip) *
          (prodInner (riemannianGradL d G u rMin p lmbd x) D ^ 2 / prodNormSq D) :=
  zoutendijk_step_le hx hD hc₁ hc₂ hK hLip (descent_of_strongWolfe hc₂_pos hsw) hsw

/-- Partial-sum Zoutendijk bound for general descent Strong Wolfe trajectories (Appendix B Eq.
(75)). -/
theorem sum_zoutendijk_le_of_descent {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ K_lip L_star : ℝ}
    {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (hx : ∀ i : ℕ, xSeq i ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : ∀ i : ℕ, DSeq i ∈ prodTangentSet (xSeq i).1 (xSeq i).2)
    (hstep : ∀ i : ℕ, xSeq (i + 1) = prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i))
    (hsw : ∀ i : ℕ,
      SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ (xSeq i) (DSeq i) (αSeq i))
    (hdesc : ∀ i : ℕ, prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ≤ 0)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hK : 0 < K_lip)
    (hLip : ∀ i : ℕ, prodNorm (riemannianGradL d G u rMin p lmbd
        (prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i)) -
        riemannianGradL d G u rMin p lmbd (prodRetract (xSeq i).1 (xSeq i).2 0)) ≤
      K_lip * prodNorm (αSeq i • DSeq i))
    (hL : ∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      L_star ≤ risLagrangianProd d G u σSq rMin p lmbd x)
    (I : ℕ) :
    ∑ i ∈ Finset.range I,
      prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 / prodNormSq (DSeq i) ≤
      K_lip * (risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) - L_star) / (c₁ * (1 - c₂)) := by
  set C : ℝ := c₁ * (1 - c₂) / K_lip
  have hC_pos : 0 < C := div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hK
  have hterm (i : ℕ) :
      C * (prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
          prodNormSq (DSeq i)) ≤
        risLagrangianProd d G u σSq rMin p lmbd (xSeq i) -
          risLagrangianProd d G u σSq rMin p lmbd (xSeq (i + 1)) := by
    have hz := zoutendijk_step_le (hx i) (hD i) hc₁ hc₂ hK (hLip i) (hdesc i) (hsw i)
    rw [← hstep i] at hz
    linarith
  have hsum :
      C * ∑ i ∈ Finset.range I,
        prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
          prodNormSq (DSeq i) ≤
        risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) -
          risLagrangianProd d G u σSq rMin p lmbd (xSeq I) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range I,
          C * (prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
            prodNormSq (DSeq i))
        ≤ ∑ i ∈ Finset.range I,
            (risLagrangianProd d G u σSq rMin p lmbd (xSeq i) -
              risLagrangianProd d G u σSq rMin p lmbd (xSeq (i + 1))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) -
            risLagrangianProd d G u σSq rMin p lmbd (xSeq I) :=
          Finset.sum_range_sub' (fun i ↦ risLagrangianProd d G u σSq rMin p lmbd (xSeq i)) I
  have hbound : C * ∑ i ∈ Finset.range I,
        prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
          prodNormSq (DSeq i) ≤
      risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) - L_star :=
    hsum.trans (sub_le_sub_left (hL (xSeq I) (hx I)) _)
  calc ∑ i ∈ Finset.range I,
        prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
          prodNormSq (DSeq i)
      ≤ (risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) - L_star) / C :=
        (le_div_iff₀' hC_pos).mpr hbound
    _ = K_lip * (risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) - L_star) /
          (c₁ * (1 - c₂)) := by
        dsimp [C]; field_simp [hK.ne', hc₁.ne', (sub_pos.mpr hc₂).ne']

/-- Partial-sum Zoutendijk bound for RCG trajectories with `0 < c₁`, `0 < c₂ < 1`
(Appendix B Eq. (75)). -/
theorem sum_zoutendijk_le {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ K_lip L_star : ℝ}
    {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂ : c₂ < 1) (hK : 0 < K_lip)
    (hLip : ∀ i : ℕ, prodNorm (riemannianGradL d G u rMin p lmbd
        (prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i)) -
        riemannianGradL d G u rMin p lmbd (prodRetract (xSeq i).1 (xSeq i).2 0)) ≤
      K_lip * prodNorm (αSeq i • DSeq i))
    (hL : ∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      L_star ≤ risLagrangianProd d G u σSq rMin p lmbd x)
    (I : ℕ) :
    ∑ i ∈ Finset.range I,
      prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 / prodNormSq (DSeq i) ≤
      K_lip * (risLagrangianProd d G u σSq rMin p lmbd (xSeq 0) - L_star) / (c₁ * (1 - c₂)) :=
  sum_zoutendijk_le_of_descent h.mem_manifold h.mem_tangent h.step_pt h.wolfe
    (fun i ↦ descent_of_strongWolfe hc₂_pos (h.wolfe i)) hc₁ hc₂ hK hLip hL I

/-- **Theorem 1 (Zoutendijk condition for general descent Strong Wolfe trajectories)**:
`∑' i, ⟨grad_M L(x_i), D_i⟩^2 / ‖D_i‖^2 < ∞` for `0 < c₁`, `c₂ < 1` (Eq. (44)). -/
theorem theorem_1_zoutendijk_of_descent {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (hx : ∀ i : ℕ, xSeq i ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : ∀ i : ℕ, DSeq i ∈ prodTangentSet (xSeq i).1 (xSeq i).2)
    (hstep : ∀ i : ℕ, xSeq (i + 1) = prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i))
    (hsw : ∀ i : ℕ,
      SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ (xSeq i) (DSeq i) (αSeq i))
    (hdesc : ∀ i : ℕ, prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ≤ 0)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    Summable (fun i : ℕ ↦ prodInner
      (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 / prodNormSq (DSeq i)) := by
  obtain ⟨K_lip, hK, hLip⟩ := riemannianGradL_prodRetract_lipschitz_uniform d G u rMin p lmbd
  obtain ⟨L_star, hL⟩ := risLagrangianProd_bddBelow d G u σSq rMin p lmbd
  exact summable_of_sum_range_le
    (fun i ↦ div_nonneg (sq_nonneg _) (prodNormSq_nonneg _))
    (sum_zoutendijk_le_of_descent hx hD hstep hsw hdesc hc₁ hc₂ hK
      (fun i ↦ hLip (xSeq i) (hx i) (αSeq i • DSeq i) (smul_mem_prodTangentSet _ (hD i))) hL)

/-- **Theorem 1 (`bare_jrnl.tex:675-684`, Eq. (44)) — Zoutendijk condition for RCG**:
for any `IsRCGTrajectory` with `0 < c₁`, `0 < c₂`, `c₂ < 1`,
`∑' i, ⟨grad_M L(x_i), D_i⟩^2 / ‖D_i‖^2 < ∞`. -/
theorem theorem_1_zoutendijk {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂ : c₂ < 1) :
    Summable (fun i : ℕ ↦ prodInner
      (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 / prodNormSq (DSeq i)) :=
  theorem_1_zoutendijk_of_descent h.mem_manifold h.mem_tangent h.step_pt h.wolfe
    (fun i ↦ descent_of_strongWolfe hc₂_pos (h.wolfe i)) hc₁ hc₂

end Zoutendijk

/-! ### 2. Fletcher–Reeves Descent Bound (Proposition 2, Eq. (45), Appendix C Eqs. (76)–(79)) -/

section Proposition2

/-- **Proposition 2 (multiplicative form, valid for all `i : ℕ`)**:
for an RCG trajectory with `0 ≤ c₂ < 1 / 2`,
`-(1 / (1 - c₂)) * ‖g_i‖² ≤ ⟨g_i, D_i⟩ ≤ ((2 * c₂ - 1) / (1 - c₂)) * ‖g_i‖²`. -/
theorem proposition_2_mul {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) (i : ℕ) :
    -(1 / (1 - c₂)) * prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) ≤
        prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ∧
      prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ≤
        ((2 * c₂ - 1) / (1 - c₂)) * prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) := by
  set g : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
    fun k ↦ riemannianGradL d G u rMin p lmbd (xSeq k)
  have h1c_pos : 0 < 1 - c₂ := by linarith
  induction i with
  | zero =>
    have hD0 : prodInner (g 0) (DSeq 0) = -prodNormSq (g 0) := by
      rw [h.init_dir, prodInner_neg_right, prodNormSq_def]
    have hg0_nonneg : 0 ≤ prodNormSq (g 0) := prodNormSq_nonneg (g 0)
    have hlow : -(1 / (1 - c₂)) ≤ -1 := by
      rw [neg_le_neg_iff, le_div_iff₀ h1c_pos, one_mul]; linarith
    have hhigh : -1 ≤ (2 * c₂ - 1) / (1 - c₂) := by
      rw [le_div_iff₀ h1c_pos]; linarith
    rw [hD0]
    exact ⟨by nlinarith, by nlinarith⟩
  | succ i ih =>
    by_cases hgi : g i = 0
    · have hsucc := h.eq_of_grad_eq_zero hgi (Nat.le_succ i)
      have hg1 : g (i + 1) = 0 := hsucc.2
      have hn1 : prodNormSq (g (i + 1)) = 0 := (prodNormSq_eq_zero_iff _).mpr hg1
      have hin1 : prodInner (g (i + 1)) (DSeq (i + 1)) = 0 := by
        rw [hg1, prodInner_zero_left]
      rw [hn1, hin1]
      norm_num
    · have hgi_pos : 0 < prodNormSq (g i) :=
        lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hgi))
      have hcurv :=
        ((satisfiesRiemannianStrongWolfe_def d G u σSq rMin p lmbd c₁ c₂
          (xSeq i) (DSeq i) (αSeq i)).mp (h.wolfe i)).2.2
      rw [← h.step_pt i] at hcurv
      set t : ℝ :=
        prodInner (g (i + 1)) (prodProj (xSeq (i + 1)).1 (xSeq (i + 1)).2 (DSeq i))
      have ht_abs : |t| ≤ -c₂ * prodInner (g i) (DSeq i) := hcurv
      have hbound_c : -c₂ * prodInner (g i) (DSeq i) ≤
          (c₂ / (1 - c₂)) * prodNormSq (g i) := by
        have hmul := mul_le_mul_of_nonneg_left ih.1 hc₂_nonneg
        have heq : c₂ * (-(1 / (1 - c₂)) * prodNormSq (g i)) =
            -((c₂ / (1 - c₂)) * prodNormSq (g i)) := by ring
        linarith
      have ht_bounds : -(c₂ / (1 - c₂)) * prodNormSq (g i) ≤ t ∧
          t ≤ (c₂ / (1 - c₂)) * prodNormSq (g i) := by
        have habs := abs_le.mp ht_abs
        exact ⟨by linarith, by linarith⟩
      have hβ_nonneg : 0 ≤ rcgBeta (g i) (g (i + 1)) := rcgBeta_nonneg (g i) (g (i + 1))
      have hβ_mul : rcgBeta (g i) (g (i + 1)) * prodNormSq (g i) = prodNormSq (g (i + 1)) := by
        rw [rcgBeta_def]
        exact div_mul_cancel₀ _ hgi_pos.ne'
      have hinner_eq : prodInner (g (i + 1)) (DSeq (i + 1)) =
          -prodNormSq (g (i + 1)) + rcgBeta (g i) (g (i + 1)) * t := by
        rw [h.step_dir i, rcgNextDir_def, prodInner_add_right, prodInner_neg_right,
          prodInner_smul_right, prodNormSq_def]
      have hleft_mul : -(c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) ≤
          rcgBeta (g i) (g (i + 1)) * t := by
        calc -(c₂ / (1 - c₂)) * prodNormSq (g (i + 1))
            = rcgBeta (g i) (g (i + 1)) * (-(c₂ / (1 - c₂)) * prodNormSq (g i)) := by
              rw [← mul_assoc, mul_comm (rcgBeta (g i) (g (i + 1))) _, mul_assoc, hβ_mul]
          _ ≤ rcgBeta (g i) (g (i + 1)) * t :=
              mul_le_mul_of_nonneg_left ht_bounds.1 hβ_nonneg
      have hright_mul : rcgBeta (g i) (g (i + 1)) * t ≤
          (c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by
        calc rcgBeta (g i) (g (i + 1)) * t
            ≤ rcgBeta (g i) (g (i + 1)) * ((c₂ / (1 - c₂)) * prodNormSq (g i)) :=
              mul_le_mul_of_nonneg_left ht_bounds.2 hβ_nonneg
          _ = (c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by
              rw [← mul_assoc, mul_comm (rcgBeta (g i) (g (i + 1))) _, mul_assoc, hβ_mul]
      have hid1 : -1 - c₂ / (1 - c₂) = -(1 / (1 - c₂)) := by
        field_simp [h1c_pos.ne']; ring
      have hid2 : -1 + c₂ / (1 - c₂) = (2 * c₂ - 1) / (1 - c₂) := by
        field_simp [h1c_pos.ne']; ring
      rw [hinner_eq]
      constructor
      · calc -(1 / (1 - c₂)) * prodNormSq (g (i + 1))
            = -prodNormSq (g (i + 1)) + -(c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by
              rw [← hid1]; ring
          _ ≤ -prodNormSq (g (i + 1)) + rcgBeta (g i) (g (i + 1)) * t := by linarith
      · calc -prodNormSq (g (i + 1)) + rcgBeta (g i) (g (i + 1)) * t
            ≤ -prodNormSq (g (i + 1)) + (c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by linarith
          _ = ((2 * c₂ - 1) / (1 - c₂)) * prodNormSq (g (i + 1)) := by
              rw [← hid2]; ring

/-- **Proposition 2 (`bare_jrnl.tex:687-696`, Eq. (45)) — Fletcher–Reeves descent bound**:
when `grad_M L(x_i) ≠ 0` and `0 ≤ c₂ < 1 / 2`,
`-(1 / (1 - c₂)) ≤ ⟨grad_M L(x_i), D_i⟩ / ‖grad_M L(x_i)‖² ≤ (2 * c₂ - 1) / (1 - c₂)`. -/
theorem proposition_2 {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) {i : ℕ}
    (hgi : riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0) :
    -(1 / (1 - c₂)) ≤
        prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) /
          prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) ∧
      prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) /
          prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) ≤
        (2 * c₂ - 1) / (1 - c₂) := by
  have hpos : 0 < prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) :=
    lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hgi))
  have hmul := proposition_2_mul h hc₂_nonneg hc₂_lt i
  exact ⟨(le_div_iff₀ hpos).mpr hmul.1, (div_le_iff₀ hpos).mpr hmul.2⟩

end Proposition2

/-! ### 3. Global Convergence of RCG (Theorem 2, Eq. (46), Appendix D Eqs. (80)–(90)) -/

section Theorem2Convergence

/-- Recurrence bound on search-direction squared norms (Appendix D Eqs. (80)–(87)). -/
theorem rcg_dir_normSq_step_le {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) {i : ℕ}
    (hgi : riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0) :
    prodNormSq (DSeq (i + 1)) ≤
      ((1 + c₂) / (1 - c₂)) * prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) +
        (prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) /
          prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i))) ^ 2 * prodNormSq (DSeq i) := by
  set g : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
    fun k ↦ riemannianGradL d G u rMin p lmbd (xSeq k)
  set P_D := prodProj (xSeq (i + 1)).1 (xSeq (i + 1)).2 (DSeq i)
  set β : ℝ := rcgBeta (g i) (g (i + 1))
  have h1c_pos : 0 < 1 - c₂ := by linarith
  have hgi_pos : 0 < prodNormSq (g i) :=
    lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hgi))
  have hβ_nonneg : 0 ≤ β := rcgBeta_nonneg (g i) (g (i + 1))
  have hexp : prodNormSq (DSeq (i + 1)) =
      prodNormSq (g (i + 1)) - 2 * β * prodInner (g (i + 1)) P_D + β ^ 2 * prodNormSq P_D := by
    rw [h.step_dir i, rcgNextDir_def, prodNormSq_add, prodNormSq_neg, prodInner_neg_left,
      prodInner_smul_right, prodNormSq_smul]
    ring
  have hcurv :=
    ((satisfiesRiemannianStrongWolfe_def d G u σSq rMin p lmbd c₁ c₂
      (xSeq i) (DSeq i) (αSeq i)).mp (h.wolfe i)).2.2
  rw [← h.step_pt i] at hcurv
  have h82 : |prodInner (g (i + 1)) P_D| ≤ (c₂ / (1 - c₂)) * prodNormSq (g i) := by
    have hlow := (proposition_2_mul h hc₂_nonneg hc₂_lt i).1
    have hmul := mul_le_mul_of_nonneg_left hlow hc₂_nonneg
    have heq : c₂ * (-(1 / (1 - c₂)) * prodNormSq (g i)) =
        -((c₂ / (1 - c₂)) * prodNormSq (g i)) := by
      ring
    linarith [hcurv]
  have hcross : -2 * β * prodInner (g (i + 1)) P_D ≤
      (2 * c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by
    have hneg_le : -prodInner (g (i + 1)) P_D ≤ |prodInner (g (i + 1)) P_D| := neg_le_abs _
    have h1 : -2 * β * prodInner (g (i + 1)) P_D ≤
        2 * β * ((c₂ / (1 - c₂)) * prodNormSq (g i)) := by
      have h2 := mul_le_mul_of_nonneg_left (hneg_le.trans h82) (by linarith : 0 ≤ 2 * β)
      linarith
    have hβ_mul : β * prodNormSq (g i) = prodNormSq (g (i + 1)) := by
      dsimp [β]; rw [rcgBeta_def]; exact div_mul_cancel₀ _ hgi_pos.ne'
    calc -2 * β * prodInner (g (i + 1)) P_D
        ≤ 2 * β * ((c₂ / (1 - c₂)) * prodNormSq (g i)) := h1
      _ = (2 * c₂ / (1 - c₂)) * (β * prodNormSq (g i)) := by ring
      _ = (2 * c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) := by rw [hβ_mul]
  have hproj : β ^ 2 * prodNormSq P_D ≤ β ^ 2 * prodNormSq (DSeq i) :=
    mul_le_mul_of_nonneg_left
      (prodProj_normSq_le (h.mem_manifold (i + 1)).1 (h.mem_manifold (i + 1)).2 (DSeq i))
      (sq_nonneg β)
  have hid : (1 : ℝ) + 2 * c₂ / (1 - c₂) = (1 + c₂) / (1 - c₂) := by
    field_simp [h1c_pos.ne']; ring
  have hβ_eq : β = prodNormSq (g (i + 1)) / prodNormSq (g i) := rcgBeta_def (g i) (g (i + 1))
  rw [hexp, ← hβ_eq]
  calc prodNormSq (g (i + 1)) - 2 * β * prodInner (g (i + 1)) P_D + β ^ 2 * prodNormSq P_D
      ≤ prodNormSq (g (i + 1)) + (2 * c₂ / (1 - c₂)) * prodNormSq (g (i + 1)) +
          β ^ 2 * prodNormSq (DSeq i) := by linarith
    _ = ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) + β ^ 2 * prodNormSq (DSeq i) := by
        rw [← hid]; ring

/-- Inductive bound on `‖D_i‖²` (Appendix D Eq. (88)). -/
theorem rcg_dir_normSq_le_sum {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) {i : ℕ}
    (hgnz : ∀ j ≤ i, riemannianGradL d G u rMin p lmbd (xSeq j) ≠ 0) :
    prodNormSq (DSeq i) ≤
      ((1 + c₂) / (1 - c₂)) *
        prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) ^ 2 *
        ∑ j ∈ Finset.range (i + 1),
          (prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq j)))⁻¹ := by
  set g : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
    fun k ↦ riemannianGradL d G u rMin p lmbd (xSeq k)
  have h1c_pos : 0 < 1 - c₂ := by linarith
  have hC_ge1 : 1 ≤ (1 + c₂) / (1 - c₂) := by
    rw [le_div_iff₀ h1c_pos]; linarith
  induction i with
  | zero =>
    have hg0 : g 0 ≠ 0 := hgnz 0 le_rfl
    have hg0_pos : 0 < prodNormSq (g 0) :=
      lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hg0))
    have hD0 : prodNormSq (DSeq 0) = prodNormSq (g 0) := by
      rw [h.init_dir, prodNormSq_neg]
    rw [hD0, Finset.range_one, Finset.sum_singleton]
    have hrhs : prodNormSq (g 0) ^ 2 * (prodNormSq (g 0))⁻¹ = prodNormSq (g 0) := by
      field_simp [hg0_pos.ne']
    rw [mul_assoc, hrhs]
    exact le_mul_of_one_le_left (prodNormSq_nonneg _) hC_ge1
  | succ i ih =>
    have hgnz_i : ∀ j ≤ i, g j ≠ 0 := fun j hj ↦ hgnz j (hj.trans (Nat.le_succ i))
    have hi := ih hgnz_i
    have hgi : g i ≠ 0 := hgnz i (Nat.le_succ i)
    have hgi1 : g (i + 1) ≠ 0 := hgnz (i + 1) le_rfl
    have hgi_pos : 0 < prodNormSq (g i) :=
      lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hgi))
    have hgi1_pos : 0 < prodNormSq (g (i + 1)) :=
      lt_of_le_of_ne (prodNormSq_nonneg _) (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hgi1))
    have hstep := rcg_dir_normSq_step_le h hc₂_nonneg hc₂_lt hgi
    have hratio_nonneg : 0 ≤ (prodNormSq (g (i + 1)) / prodNormSq (g i)) ^ 2 := sq_nonneg _
    have hterm2 : (prodNormSq (g (i + 1)) / prodNormSq (g i)) ^ 2 * prodNormSq (DSeq i) ≤
        ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) ^ 2 *
          ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹ := by
      calc (prodNormSq (g (i + 1)) / prodNormSq (g i)) ^ 2 * prodNormSq (DSeq i)
          ≤ (prodNormSq (g (i + 1)) / prodNormSq (g i)) ^ 2 *
              (((1 + c₂) / (1 - c₂)) * prodNormSq (g i) ^ 2 *
                ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹) :=
            mul_le_mul_of_nonneg_left hi hratio_nonneg
        _ = ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) ^ 2 *
              ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹ := by
            field_simp [hgi_pos.ne']
    have hterm1 : prodNormSq (g (i + 1)) =
        prodNormSq (g (i + 1)) ^ 2 * (prodNormSq (g (i + 1)))⁻¹ := by
      field_simp [hgi1_pos.ne']
    calc prodNormSq (DSeq (i + 1))
        ≤ ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) +
            (prodNormSq (g (i + 1)) / prodNormSq (g i)) ^ 2 * prodNormSq (DSeq i) := hstep
      _ ≤ ((1 + c₂) / (1 - c₂)) * (prodNormSq (g (i + 1)) ^ 2 * (prodNormSq (g (i + 1)))⁻¹) +
            ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) ^ 2 *
              ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹ := by
          rw [← hterm1]; exact add_le_add le_rfl hterm2
      _ = ((1 + c₂) / (1 - c₂)) * prodNormSq (g (i + 1)) ^ 2 *
            ∑ j ∈ Finset.range (i + 2), (prodNormSq (g j))⁻¹ := by
          rw [Finset.sum_range_succ _ (i + 1)]; ring

/-- Summability of `‖grad_M L(x_i)‖^4 / ‖D_i‖^2` combining Theorem 1 and Proposition 2
(Appendix D `bare_jrnl.tex:1057`). -/
theorem summable_grad_pow_four_div_dir_normSq {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) :
    Summable (fun i : ℕ ↦
      prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)) ^ 4 / prodNormSq (DSeq i)) := by
  have h1c_pos : 0 < 1 - c₂ := by linarith
  have h12c_pos : 0 < 1 - 2 * c₂ := by linarith
  have hc₂_lt1 : c₂ < 1 := by linarith
  have hdesc (i : ℕ) : prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ≤ 0 := by
    have hhi := (proposition_2_mul h hc₂_nonneg hc₂_lt i).2
    have hcoeff : (2 * c₂ - 1) / (1 - c₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) h1c_pos.le
    exact hhi.trans (mul_nonpos_of_nonpos_of_nonneg hcoeff (prodNormSq_nonneg _))
  have hz := theorem_1_zoutendijk_of_descent h.mem_manifold h.mem_tangent h.step_pt h.wolfe
    hdesc hc₁ hc₂_lt1
  set κ : ℝ := ((1 - c₂) / (1 - 2 * c₂)) ^ 2
  have hz_scaled : Summable (fun i : ℕ ↦
      κ * (prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) ^ 2 /
        prodNormSq (DSeq i))) := hz.mul_left κ
  refine Summable.of_nonneg_of_le
    (fun i ↦ div_nonneg (pow_nonneg (prodNorm_nonneg _) 4) (prodNormSq_nonneg _))
    (fun i ↦ ?_) hz_scaled
  set g := riemannianGradL d G u rMin p lmbd (xSeq i)
  have hhi := (proposition_2_mul h hc₂_nonneg hc₂_lt i).2
  have hpos_neg : ((1 - 2 * c₂) / (1 - c₂)) * prodNormSq g ≤ -prodInner g (DSeq i) := by
    rw [show (1 - 2 * c₂) / (1 - c₂) = -((2 * c₂ - 1) / (1 - c₂)) by ring, neg_mul]
    exact neg_le_neg hhi
  have hcoef_nonneg : 0 ≤ ((1 - 2 * c₂) / (1 - c₂)) * prodNormSq g :=
    mul_nonneg (div_nonneg h12c_pos.le h1c_pos.le) (prodNormSq_nonneg g)
  have hsq : ((1 - 2 * c₂) / (1 - c₂)) ^ 2 * prodNormSq g ^ 2 ≤ prodInner g (DSeq i) ^ 2 := by
    calc ((1 - 2 * c₂) / (1 - c₂)) ^ 2 * prodNormSq g ^ 2
        = (((1 - 2 * c₂) / (1 - c₂)) * prodNormSq g) ^ 2 := by ring
      _ ≤ (-prodInner g (DSeq i)) ^ 2 := pow_le_pow_left₀ hcoef_nonneg hpos_neg 2
      _ = prodInner g (DSeq i) ^ 2 := neg_sq _
  have hpow4 : prodNorm g ^ 4 = prodNormSq g ^ 2 := by
    rw [show prodNorm g ^ 4 = (prodNorm g ^ 2) ^ 2 by ring, prodNorm_sq]
  have hdiv : ((1 - 2 * c₂) / (1 - c₂)) ^ 2 * (prodNorm g ^ 4 / prodNormSq (DSeq i)) ≤
      prodInner g (DSeq i) ^ 2 / prodNormSq (DSeq i) := by
    rw [mul_div_assoc', hpow4]
    exact div_le_div_of_nonneg_right hsq (prodNormSq_nonneg (DSeq i))
  have hκ_pos : 0 < κ := sq_pos_of_pos (div_pos h1c_pos h12c_pos)
  have hκ_inv : κ * ((1 - 2 * c₂) / (1 - c₂)) ^ 2 = 1 := by
    dsimp [κ]
    rw [← mul_pow, div_mul_div_cancel₀ h12c_pos.ne', div_self h1c_pos.ne', one_pow]
  have hmul := mul_le_mul_of_nonneg_left hdiv hκ_pos.le
  rwa [← mul_assoc, hκ_inv, one_mul] at hmul

private lemma gradNorm_bddAbove {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun i : ℕ ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i))) := by
  have hS_ne : (ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K).Nonempty :=
    ⟨xSeq 0, h.init_mem⟩
  have hS_compact : IsCompact (ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K) :=
    (isCompact_complexCircleManifold N).prod (isCompact_complexObliqueManifold M K)
  have hcont : Continuous (fun x ↦ prodNorm (riemannianGradL d G u rMin p lmbd x)) :=
    continuous_prodNorm.comp (continuous_riemannianGradL d G u rMin p lmbd)
  obtain ⟨x_max, _, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  exact Filter.isBoundedUnder_of
    ⟨prodNorm (riemannianGradL d G u rMin p lmbd x_max), fun i ↦ hmax (h.mem_manifold i)⟩

private lemma theorem_2_rcg_convergence_of_nonneg {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_nonneg : 0 ≤ c₂) (hc₂_lt : c₂ < 1 / 2) :
    Filter.liminf (fun i : ℕ ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)))
      Filter.atTop = 0 := by
  set g : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
    fun i ↦ riemannianGradL d G u rMin p lmbd (xSeq i)
  set v : ℕ → ℝ := fun i ↦ prodNorm (g i)
  by_cases hzero : ∃ j : ℕ, g j = 0
  · obtain ⟨j, hj⟩ := hzero
    have hev : ∀ᶠ i in Filter.atTop, v i = 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨j, fun k hk ↦ ?_⟩
      dsimp [v, g]
      rw [(h.eq_of_grad_eq_zero hj hk).2, (prodNorm_eq_zero_iff 0).mpr rfl]
    have htend : Filter.Tendsto v Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun i hi ↦ hi.symm)
    exact htend.liminf_eq
  · push Not at hzero
    have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v := gradNorm_bddAbove h
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v :=
      Filter.isBoundedUnder_of ⟨0, fun i ↦ prodNorm_nonneg (g i)⟩
    have hlim_nonneg : 0 ≤ Filter.liminf v Filter.atTop :=
      Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge
        (Filter.Eventually.of_forall fun i ↦ prodNorm_nonneg (g i))
    by_contra hne
    have hlim_pos : 0 < Filter.liminf v Filter.atTop := lt_of_le_of_ne hlim_nonneg (Ne.symm hne)
    set L : ℝ := Filter.liminf v Filter.atTop
    have hev_lt : ∀ᶠ i in Filter.atTop, L / 2 < v i :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hbdd_below
    rw [Filter.eventually_atTop] at hev_lt
    obtain ⟨N₀, hN₀⟩ := hev_lt
    have hv_pos (i : ℕ) : 0 < v i :=
      lt_of_le_of_ne (prodNorm_nonneg (g i))
        (Ne.symm (mt (prodNorm_eq_zero_iff (g i)).mp (hzero i)))
    have hex_eps : ∃ ε > 0, ∀ i : ℕ, ε ≤ v i := by
      rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀_pos
      · exact ⟨L / 2, by linarith, fun i ↦ (hN₀ i (Nat.zero_le i)).le⟩
      · have hne_range : (Finset.range N₀).Nonempty := ⟨0, Finset.mem_range.mpr hN₀_pos⟩
        let m₀ : ℝ := (Finset.range N₀).inf' hne_range v
        have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne_range).mpr fun i _ ↦ hv_pos i
        refine ⟨min (L / 2) m₀, lt_min (by linarith) hm₀_pos, fun i ↦ ?_⟩
        by_cases hi : i < N₀
        · exact (min_le_right _ _).trans (Finset.inf'_le v (Finset.mem_range.mpr hi))
        · exact (min_le_left _ _).trans (hN₀ i (le_of_not_gt hi)).le
    obtain ⟨ε, hε_pos, hε⟩ := hex_eps
    have h1c_pos : 0 < 1 - c₂ := by linarith
    have h1pc_pos : 0 < 1 + c₂ := by linarith
    have hD_pos (i : ℕ) : 0 < prodNormSq (DSeq i) := by
      have hhi := (proposition_2_mul h hc₂_nonneg hc₂_lt i).2
      have hneg : prodInner (g i) (DSeq i) < 0 := by
        have hgi_pos : 0 < prodNormSq (g i) := by
          rw [← prodNorm_sq]; exact sq_pos_of_pos (hv_pos i)
        have hcoeff : (2 * c₂ - 1) / (1 - c₂) < 0 := div_neg_of_neg_of_pos (by linarith) h1c_pos
        exact hhi.trans_lt (mul_neg_of_neg_of_pos hcoeff hgi_pos)
      have hDne : DSeq i ≠ 0 := by
        intro h0
        rw [h0, prodInner_zero_right] at hneg
        exact lt_irrefl 0 hneg
      exact lt_of_le_of_ne (prodNormSq_nonneg _)
        (Ne.symm (mt (prodNormSq_eq_zero_iff _).mp hDne))
    have hsum_inv (i : ℕ) :
        ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹ ≤ ((i : ℝ) + 1) / ε ^ 2 := by
      have hterm (j : ℕ) : (prodNormSq (g j))⁻¹ ≤ (ε ^ 2)⁻¹ := by
        rw [← prodNorm_sq]
        exact inv_anti₀ (sq_pos_of_pos hε_pos) (pow_le_pow_left₀ hε_pos.le (hε j) 2)
      calc ∑ j ∈ Finset.range (i + 1), (prodNormSq (g j))⁻¹
          ≤ ∑ _j ∈ Finset.range (i + 1), (ε ^ 2)⁻¹ := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((i : ℝ) + 1) / ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hD_bound (i : ℕ) :
        prodNormSq (DSeq i) ≤
          ((1 + c₂) / (1 - c₂)) * prodNorm (g i) ^ 4 * (((i : ℝ) + 1) / ε ^ 2) := by
      have h88 := rcg_dir_normSq_le_sum h hc₂_nonneg hc₂_lt (i := i) (fun j _ ↦ hzero j)
      have hpow4 : prodNormSq (g i) ^ 2 = prodNorm (g i) ^ 4 := by
        rw [← prodNorm_sq]; ring
      rw [hpow4] at h88
      refine h88.trans (mul_le_mul_of_nonneg_left (hsum_inv i) ?_)
      exact mul_nonneg (div_nonneg h1pc_pos.le h1c_pos.le) (pow_nonneg (prodNorm_nonneg _) 4)
    have hlow (i : ℕ) :
        ((1 - c₂) / (1 + c₂)) * ε ^ 2 * ((1 : ℝ) / ((i : ℝ) + 1)) ≤
          prodNorm (g i) ^ 4 / prodNormSq (DSeq i) := by
      have hpos_i : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle := hD_bound i
      rw [le_div_iff₀ (hD_pos i)]
      have heq : ((1 - c₂) / (1 + c₂)) * (ε ^ 2 * ((i : ℝ) + 1)⁻¹) *
            (((1 + c₂) / (1 - c₂)) * prodNorm (g i) ^ 4 * (((i : ℝ) + 1) / ε ^ 2)) =
          prodNorm (g i) ^ 4 := by
        field_simp [h1c_pos.ne', h1pc_pos.ne', hε_pos.ne', hpos_i.ne']
      calc ((1 - c₂) / (1 + c₂)) * ε ^ 2 * ((1 : ℝ) / ((i : ℝ) + 1)) * prodNormSq (DSeq i)
          ≤ ((1 - c₂) / (1 + c₂)) * (ε ^ 2 * ((i : ℝ) + 1)⁻¹) *
              (((1 + c₂) / (1 - c₂)) * prodNorm (g i) ^ 4 * (((i : ℝ) + 1) / ε ^ 2)) := by
            have hl : ((1 - c₂) / (1 + c₂)) * ε ^ 2 * ((1 : ℝ) / ((i : ℝ) + 1)) =
                ((1 - c₂) / (1 + c₂)) * (ε ^ 2 * ((i : ℝ) + 1)⁻¹) := by ring
            rw [hl]
            exact mul_le_mul_of_nonneg_left hle
              (mul_nonneg (div_nonneg h1c_pos.le h1pc_pos.le)
                (mul_nonneg (sq_nonneg ε) (inv_nonneg.mpr hpos_i.le)))
        _ = prodNorm (g i) ^ 4 := heq
    have hsumm := summable_grad_pow_four_div_dir_normSq h hc₁ hc₂_nonneg hc₂_lt
    have hsumm_c : Summable (fun i : ℕ ↦
        ((1 - c₂) / (1 + c₂)) * ε ^ 2 * ((1 : ℝ) / ((i : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun i ↦ by positivity) hlow hsumm
    have hsumm_harm : Summable (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) := by
      have hc_pos : 0 < ((1 - c₂) / (1 + c₂)) * ε ^ 2 :=
        mul_pos (div_pos h1c_pos h1pc_pos) (sq_pos_of_pos hε_pos)
      have hs := hsumm_c.mul_left (((1 - c₂) / (1 + c₂)) * ε ^ 2)⁻¹
      refine hs.congr fun i ↦ ?_
      field_simp [hc_pos.ne']
    have hsumm_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsumm_harm
    exact Real.not_summable_one_div_natCast hsumm_shift

/-- **Theorem 2 (`bare_jrnl.tex:698-704`, Eq. (46)) — Global convergence of RCG**:
for any RCG trajectory with `0 < c₁`, `0 < c₂`, `c₂ < 1 / 2`,
`liminf_{i → ∞} ‖grad_M L(x_i)‖ = 0`. -/
theorem theorem_2_rcg_convergence {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2) :
    Filter.liminf (fun i : ℕ ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)))
      Filter.atTop = 0 :=
  theorem_2_rcg_convergence_of_nonneg h hc₁ hc₂_pos.le hc₂_lt

end Theorem2Convergence

/-! ### 4. Repaired Remark 1 — Stationary Accumulation Point (`bare_jrnl.tex:709-711`) -/

section StationaryAccumulation

/-- **Repaired Remark 1 (`bare_jrnl.tex:709-711`) — Stationary accumulation point**:
under the hypotheses of Theorem 2 (`0 < c₁`, `0 < c₂ < 1 / 2`), compactness of
`ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K` together with `liminf ‖grad_M L(x_i)‖ = 0`
yields a subsequence `(xSeq ∘ φ)` converging to a point `x_star ∈ M_θ × M_W` with
`riemannianGradL d G u rMin p lmbd x_star = 0`. -/
theorem theorem_2_stationary_accumulation {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2) :
    ∃ x_star ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 x_star) ∧
        riemannianGradL d G u rMin p lmbd x_star = 0 := by
  set v : ℕ → ℝ := fun i ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i))
  have hlim : Filter.liminf v Filter.atTop = 0 :=
    theorem_2_rcg_convergence h hc₁ hc₂_pos hc₂_lt
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v := gradNorm_bddAbove h
  have hfreq (k : ℕ) : ∀ N₀ : ℕ, ∃ i ≥ N₀, v i < 1 / ((k : ℝ) + 1) := by
    have hf : ∃ᶠ i in Filter.atTop, v i < 1 / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt hbdd_above.isCoboundedUnder_ge
        (by rw [hlim]; positivity)
    rwa [Filter.frequently_atTop] at hf
  choose! step hstep_ge hstep_lt using hfreq
  let φ₀ : ℕ → ℕ := Nat.rec (step 0 0) fun k prev ↦ step (k + 1) (prev + 1)
  have hφ₀_mono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep_ge (k + 1) (φ₀ k + 1))
  have hφ₀_lt (k : ℕ) : v (φ₀ k) < 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => simpa [φ₀] using hstep_lt 0 0
    | succ k => simpa [φ₀] using hstep_lt (k + 1) (φ₀ k + 1)
  have hv_tend : Filter.Tendsto (v ∘ φ₀) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ prodNorm_nonneg _) (fun k ↦ (hφ₀_lt k).le)
  have hS_compact : IsCompact (ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K) :=
    (isCompact_complexCircleManifold N).prod (isCompact_complexObliqueManifold M K)
  let _ : FirstCountableTopology (Matrix (Fin M) (Fin K) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin M → Fin K → ℂ))
  obtain ⟨x_star, hx_star, ψ, hψ_mono, hψ_tend⟩ :=
    hS_compact.tendsto_subseq (fun k ↦ h.mem_manifold (φ₀ k))
  refine ⟨x_star, hx_star, φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, hψ_tend, ?_⟩
  have hnorm_tend1 : Filter.Tendsto (v ∘ (φ₀ ∘ ψ)) Filter.atTop (𝓝 0) :=
    hv_tend.comp hψ_mono.tendsto_atTop
  have hcont : Continuous (fun x ↦ prodNorm (riemannianGradL d G u rMin p lmbd x)) :=
    continuous_prodNorm.comp (continuous_riemannianGradL d G u rMin p lmbd)
  have hnorm_tend2 : Filter.Tendsto (v ∘ (φ₀ ∘ ψ)) Filter.atTop
      (𝓝 (prodNorm (riemannianGradL d G u rMin p lmbd x_star))) :=
    hcont.continuousAt.tendsto.comp hψ_tend
  have hnorm0 : prodNorm (riemannianGradL d G u rMin p lmbd x_star) = 0 :=
    tendsto_nhds_unique hnorm_tend2 hnorm_tend1
  exact (prodNorm_eq_zero_iff _).mp hnorm0

end StationaryAccumulation

end

end Papers.arxiv_2203_09090
