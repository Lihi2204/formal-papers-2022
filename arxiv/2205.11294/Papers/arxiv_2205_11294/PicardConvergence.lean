module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.PicardContraction
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weighted Picard Contraction, $\mathcal{Q}_1$ Convergence, and Counterexamples

This module formalizes the weighted $(\alpha [L^2]^N + \gamma [H^1_0]^N)$ Sobolev Hilbert metric,
Banach `ContractingWith` for `subspacePicardMap`, unconditional end-to-end nonlinear backward-Euler
existence, uniqueness, and geometric Picard convergence on the conforming $\mathcal{Q}_1$ finite
element space $\mathbf{V}_h = V_h^N$, and genuine-carrier counterexamples on $(0, 1)^2$
(`arXiv:2205.11294v1`, Appendix A) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.WeightedSubspace`,
  `Papers.arxiv_2205_11294.weightedPicardMap`,
  `Papers.arxiv_2205_11294.contractingWith_subspacePicardMap`: weighted Sobolev Hilbert metric
  and Banach `ContractingWith` formulation of `subspacePicardMap`.
- `Papers.arxiv_2205_11294.existsUnique_q1_backwardEuler_picard_of_symmetric`,
  `Papers.arxiv_2205_11294.existsUnique_q1_backwardEuler_picard_of_asymmetric`,
  `Papers.arxiv_2205_11294.existsUnique_q1_backwardEuler_picard_fin_two`: unconditional
  end-to-end existence, uniqueness, and geometric $[L^2]^N$ and $[H^1_0]^N$ Picard convergence on
  `multiContinuumQ1Submodule N G`.
- `Papers.arxiv_2205_11294.counterexample_no_picard_error_lower_bound`,
  `Papers.arxiv_2205_11294.counterexample_unsquared_error_implication`,
  `Papers.arxiv_2205_11294.counterexample_signed_continuum_diff_norm`: genuine-carrier
  counterexamples on $(0, 1)^2$ accompanying the Appendix A repairs.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Appendix A: global convergence on $\mathbf{V}_h$ and repaired Appendix A
  estimates replacing `\eqref{nvvf}` and `\eqref{in1xi2}`--`\eqref{re6}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): Appendix A assumes a uniform
  positive lower bound $0 < M_l \le \|p_l^{n+1} - p_{l,s+1}\|$ (`line 2617`), applies the unsigned
  bound $\|p_i - p_l\| \le \|\mathbf{p}\|$ (`\eqref{nvvf}`) to signed iterate errors
  (`\eqref{in1xi}`), and passes from the squared energy inequality `\eqref{in1xi}` to the
  un-squared linear inequality `\eqref{in1xi2}`--`\eqref{re6}` with an $O(\tau)$ contraction
  factor. Along any convergent Picard trajectory (and at $\mathbf{p}^0 = \mathbf{p}_{s+1}$) no
  positive lower bound on $\|\mathbf{p}^{n+1} - \mathbf{p}_{s+1}\|$ exists; signed differences
  satisfy the sharp bound $\|e_i - e_l\| \le \sqrt{2}\|\mathbf{e}\|$; and taking square roots of
  the repaired squared estimate yields unconditional $O(\sqrt{\tau})$ convergence on
  $\mathbf{V}_h$.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [abs_le.mp (sq_le_sq.mp h)]

/-! ### 1. Weighted $(\alpha [L^2]^N + \gamma [H^1_0]^N)$ Metric, `ContractingWith`, and
$\mathbf{V}_h$ -/

section WeightedAndFineGrid

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Submodule $W \le \mathbf{V}$ equipped with the weighted $(\alpha [L^2]^N + \gamma [H^1_0]^N)$
Hilbert metric $\sqrt{\alpha \|u - v\|_{[L^2]^N}^2 + \gamma \|\nabla(u - v)\|_{\mathbb{L}^2}^2}$.
-/
@[ext]
structure WeightedSubspace (W : Submodule ℝ (MultiContinuumSpace N Ω)) (α γ : ℝ) : Type where
  /-- Wrap an element of `W` into `WeightedSubspace W α γ`. -/
  ofSubspace ::
  /-- Underlying element of `W`. -/
  toSubspace : W

/-- Canonical bijection between `WeightedSubspace W α γ` and `W`. -/
def WeightedSubspace.toSubspaceEquiv (W : Submodule ℝ (MultiContinuumSpace N Ω)) (α γ : ℝ) :
    WeightedSubspace W α γ ≃ W :=
  ⟨WeightedSubspace.toSubspace, WeightedSubspace.ofSubspace, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `WeightedSubspace.toSubspaceEquiv`. -/
@[simp, grind =]
theorem WeightedSubspace.toSubspaceEquiv_apply (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) (x : WeightedSubspace W α γ) :
    WeightedSubspace.toSubspaceEquiv W α γ x = x.toSubspace := by rfl

/-- Evaluation of `(WeightedSubspace.toSubspaceEquiv W α γ).symm`. -/
@[simp, grind =]
theorem WeightedSubspace.toSubspaceEquiv_symm_apply (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) (w : W) :
    (WeightedSubspace.toSubspaceEquiv W α γ).symm w = WeightedSubspace.ofSubspace w := by rfl

/-- Weighted value-and-gradient isometric embedding defining the Hilbert metric on
`WeightedSubspace W α γ`. -/
def WeightedSubspace.embed (W : Submodule ℝ (MultiContinuumSpace N Ω)) (α γ : ℝ)
    (x : WeightedSubspace W α γ) :
    WithLp 2 (MultiContinuumL2 N Ω × PiLp 2 (fun _ : Fin N ↦
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))) :=
  WithLp.toLp 2 (Real.sqrt α • multiContinuumValueL N Ω x.toSubspace.1,
    Real.sqrt γ • WithLp.toLp 2 (fun i ↦ TauCeti.W1p.gradient (x.toSubspace.1 i).1))

/-- Definitional unfolding of `WeightedSubspace.embed`. -/
theorem WeightedSubspace.embed_def (W : Submodule ℝ (MultiContinuumSpace N Ω)) (α γ : ℝ)
    (x : WeightedSubspace W α γ) :
    WeightedSubspace.embed W α γ x =
      WithLp.toLp 2 (Real.sqrt α • multiContinuumValueL N Ω x.toSubspace.1,
        Real.sqrt γ • WithLp.toLp 2 (fun i ↦ TauCeti.W1p.gradient (x.toSubspace.1 i).1)) := by
  rfl

/-- Injectivity of `WeightedSubspace.embed` for $\alpha > 0$. -/
theorem WeightedSubspace.embed_injective (W : Submodule ℝ (MultiContinuumSpace N Ω)) {α : ℝ}
    (γ : ℝ) (hα : 0 < α) : Function.Injective (WeightedSubspace.embed W α γ) := by
  intro x y hxy
  have h1 : Real.sqrt α • multiContinuumValueL N Ω x.toSubspace.1 =
      Real.sqrt α • multiContinuumValueL N Ω y.toSubspace.1 :=
    congrArg (fun z ↦ (WithLp.ofLp z).1) hxy
  have h2 := smul_right_injective _ (Real.sqrt_pos.mpr hα).ne' h1
  exact WeightedSubspace.ext (Subtype.ext (multiContinuumValueL_injective N Ω h2))

/-- Induced Hilbert metric space structure on `WeightedSubspace W α γ` for $\alpha > 0$. -/
instance instMetricSpaceWeightedSubspace (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) [Fact (0 < α)] : MetricSpace (WeightedSubspace W α γ) :=
  MetricSpace.induced (WeightedSubspace.embed W α γ)
    (WeightedSubspace.embed_injective W γ Fact.out) inferInstance

/-- Exact squared distance formula on `WeightedSubspace W α γ` when $\alpha > 0$ and
$\gamma \ge 0$. -/
theorem WeightedSubspace.dist_sq_eq (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) [Fact (0 < α)] (hγ : 0 ≤ γ) (x y : WeightedSubspace W α γ) :
    dist x y ^ 2 =
      α * ‖multiContinuumValueL N Ω ((x.toSubspace - y.toSubspace : W) :
          MultiContinuumSpace N Ω)‖ ^ 2 +
        γ * multiContinuumGradNormSq ((x.toSubspace - y.toSubspace : W) :
          MultiContinuumSpace N Ω) := by
  have hα : 0 ≤ α := (Fact.out : 0 < α).le
  change dist (WeightedSubspace.embed W α γ x) (WeightedSubspace.embed W α γ y) ^ 2 = _
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, WeightedSubspace.embed_def, WithLp.ofLp_sub, Prod.fst_sub,
    Prod.snd_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hα, Real.sq_sqrt hγ,
    Submodule.coe_sub, ← map_sub]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2, multiContinuumGradNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let G : RichardsSpace Ω →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap.comp
      (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2).subtype
  have hG (v : RichardsSpace Ω) : G v = TauCeti.W1p.gradient v.1 :=
    TauCeti.W1p.gradientL_apply v.1
  have hg : TauCeti.W1p.gradient ((x.toSubspace.1 - y.toSubspace.1) i).1 =
      TauCeti.W1p.gradient (x.toSubspace.1 i).1 - TauCeti.W1p.gradient (y.toSubspace.1 i).1 :=
    (hG _).symm.trans ((G.map_sub (x.toSubspace.1 i) (y.toSubspace.1 i)).trans
      (congrArg₂ (· - ·) (hG _) (hG _)))
  rw [hg]; rfl

private lemma sandwich_scalar {α γ V G : ℝ} (hV : 0 ≤ V) (hG : 0 ≤ G) :
    min α γ * (V + G) ≤ α * V + γ * G ∧ α * V + γ * G ≤ max α γ * (V + G) := by
  have hm1 := mul_le_mul_of_nonneg_right (min_le_left α γ) hV
  have hm2 := mul_le_mul_of_nonneg_right (min_le_right α γ) hG
  have hx1 := mul_le_mul_of_nonneg_right (le_max_left α γ) hV
  have hx2 := mul_le_mul_of_nonneg_right (le_max_right α γ) hG
  exact ⟨by rw [mul_add]; linarith only [hm1, hm2], by rw [mul_add]; linarith only [hx1, hx2]⟩

/-- Bi-Lipschitz equivalence bounds between `WeightedSubspace W α γ` and `W` for
$\alpha, \gamma > 0$. -/
theorem WeightedSubspace.norm_sq_sandwich (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) [Fact (0 < α)] (hγ : 0 < γ) (x y : WeightedSubspace W α γ) :
    min α γ * ‖x.toSubspace - y.toSubspace‖ ^ 2 ≤ dist x y ^ 2 ∧
      dist x y ^ 2 ≤ max α γ * ‖x.toSubspace - y.toSubspace‖ ^ 2 := by
  let v : MultiContinuumSpace N Ω := ((x.toSubspace - y.toSubspace : W) : MultiContinuumSpace N Ω)
  have hd := WeightedSubspace.dist_sq_eq W α γ hγ.le x y
  have hn : ‖x.toSubspace - y.toSubspace‖ ^ 2 =
      ‖multiContinuumValueL N Ω v‖ ^ 2 + multiContinuumGradNormSq v :=
    (congrArg (· ^ 2) (Submodule.norm_coe (x.toSubspace - y.toSubspace)).symm).trans
      (norm_multiContinuumSpace_sq v)
  have hs := sandwich_scalar (α := α) (γ := γ)
    (sq_nonneg ‖multiContinuumValueL N Ω v‖) (multiContinuumGradNormSq_nonneg v)
  rw [hd, hn]
  exact hs

theorem WeightedSubspace.toSubspace_ofSubspace (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) (w : W) :
    (WeightedSubspace.ofSubspace (W := W) (α := α) (γ := γ) w).toSubspace = w := rfl

private lemma antilipschitz_scalar {a x y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (h : a * x ^ 2 ≤ y ^ 2) : x ≤ Real.sqrt a⁻¹ * y := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) hy) ?_
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ha.le), inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact h

private lemma lipschitz_scalar {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (h : y ^ 2 ≤ a * x ^ 2) : y ≤ Real.sqrt a * x := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx) ?_
  rw [mul_pow, Real.sq_sqrt ha.le]
  exact h

private lemma weightedSubspace_antilipschitz (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) [Fact (0 < α)] (hγ : 0 < γ) :
    AntilipschitzWith (Real.sqrt (min α γ)⁻¹).toNNReal
      (WeightedSubspace.ofSubspace (W := W) (α := α) (γ := γ)) := by
  have hmin : 0 < min α γ := lt_min (Fact.out : 0 < α) hγ
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
  exact antilipschitz_scalar hmin dist_nonneg
    ((WeightedSubspace.norm_sq_sandwich W α γ hγ
      (WeightedSubspace.ofSubspace x) (WeightedSubspace.ofSubspace y)).1)

private lemma weightedSubspace_lipschitz (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (α γ : ℝ) [Fact (0 < α)] (hγ : 0 < γ) :
    LipschitzWith (Real.sqrt (max α γ)).toNNReal
      (WeightedSubspace.ofSubspace (W := W) (α := α) (γ := γ)) := by
  have hmax : 0 < max α γ := lt_max_of_lt_left (Fact.out : 0 < α)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
  exact lipschitz_scalar hmax (norm_nonneg _)
    ((WeightedSubspace.norm_sq_sandwich W α γ hγ
      (WeightedSubspace.ofSubspace x) (WeightedSubspace.ofSubspace y)).2)

private lemma completeSpace_of_anti_lip {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] (f : X → Y) (hf : Function.Surjective f) {k₁ k₂ : ℝ≥0}
    (hanti : AntilipschitzWith k₁ f) (hlip : LipschitzWith k₂ f) : CompleteSpace Y :=
  ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr hf).mp ‹CompleteSpace X›

/-- Completeness of `WeightedSubspace W α γ` inherited from `[CompleteSpace W]` for
$\alpha, \gamma > 0$. -/
instance instCompleteSpaceWeightedSubspace (W : Submodule ℝ (MultiContinuumSpace N Ω))
    [CompleteSpace W] (α γ : ℝ) [Fact (0 < α)] [Fact (0 < γ)] :
    CompleteSpace (WeightedSubspace W α γ) :=
  completeSpace_of_anti_lip (WeightedSubspace.ofSubspace (W := W) (α := α) (γ := γ))
    (fun z ↦ ⟨z.toSubspace, rfl⟩)
    (weightedSubspace_antilipschitz W α γ Fact.out)
    (weightedSubspace_lipschitz W α γ Fact.out)

/-- `subspacePicardMap` transported to `WeightedSubspace W (τ⁻¹ - C_β) (κ_min / 2)`. -/
def weightedPicardMap (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (τ C_β : ℝ) (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (x : WeightedSubspace W (τ⁻¹ - C_β) (κ_min / 2)) :
    WeightedSubspace W (τ⁻¹ - C_β) (κ_min / 2) :=
  WeightedSubspace.ofSubspace (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr x.toSubspace)

/-- Projection of `weightedPicardMap` back to `W`. -/
@[simp, grind =]
theorem weightedPicardMap_toSubspace (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (τ C_β : ℝ) (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (x : WeightedSubspace W (τ⁻¹ - C_β) (κ_min / 2)) :
    (weightedPicardMap W hκ hQ τ C_β hcoerc p_prev f_curr x).toSubspace =
      subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr x.toSubspace := by rfl

private lemma scalar_contracting_bound {c d v k g : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hk : 0 ≤ k)
    (hg : 0 ≤ g) : c * v ≤ (c / d) * (d * v + k * g) := by
  have h1 : (c / d) * (d * v) = c * v := by field_simp [hd.ne']
  have h2 : 0 ≤ (c / d) * (k * g) := mul_nonneg (div_nonneg hc hd.le) (mul_nonneg hk hg)
  rw [mul_add]; linarith only [h1, h2]

private lemma lipschitzWith_weightedPicardMap
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ C_lip C_β : ℝ} [Fact (0 < τ⁻¹ - C_β)] (hC_lip : 0 ≤ C_lip)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (hdiff_sq : ∀ u v : W,
      let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
      let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
      (τ⁻¹ - C_β) * ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
          (κ_min / 2) * multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω) ≤
        C_lip * ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2) :
    LipschitzWith ⟨picardContractionRate C_lip C_β τ, picardContractionRate_nonneg C_lip C_β τ⟩
      (weightedPicardMap W hκ hQ τ C_β hcoerc p_prev f_curr) := by
  have hden : 0 < τ⁻¹ - C_β := Fact.out
  have hγ : 0 ≤ κ_min / 2 := (half_pos hκ.pos).le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := hdiff_sq x.toSubspace y.toSubspace
  dsimp only at h1
  have h2 := h1.trans (scalar_contracting_bound hC_lip hden hγ
    (multiContinuumGradNormSq_nonneg
      ((x.toSubspace - y.toSubspace : W) : MultiContinuumSpace N Ω)))
  have hL := WeightedSubspace.dist_sq_eq W (τ⁻¹ - C_β) (κ_min / 2) hγ
    (weightedPicardMap W hκ hQ τ C_β hcoerc p_prev f_curr x)
    (weightedPicardMap W hκ hQ τ C_β hcoerc p_prev f_curr y)
  rw [weightedPicardMap_toSubspace, weightedPicardMap_toSubspace] at hL
  have hrate : picardContractionRate C_lip C_β τ ^ 2 = C_lip / (τ⁻¹ - C_β) := by
    rw [picardContractionRate_def, Real.sq_sqrt (div_nonneg hC_lip hden.le)]
  have hR := WeightedSubspace.dist_sq_eq W (τ⁻¹ - C_β) (κ_min / 2) hγ x y
  have hpow : (picardContractionRate C_lip C_β τ * dist x y) ^ 2 =
      (C_lip / (τ⁻¹ - C_β)) *
        ((τ⁻¹ - C_β) * ‖multiContinuumValueL N Ω
            ((x.toSubspace - y.toSubspace : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
          (κ_min / 2) * multiContinuumGradNormSq
            ((x.toSubspace - y.toSubspace : W) : MultiContinuumSpace N Ω)) :=
    (mul_pow _ _ 2).trans (congrArg₂ (· * ·) hrate hR)
  exact le_of_sq_le_sq_nonneg (mul_nonneg (picardContractionRate_nonneg _ _ _) dist_nonneg)
    (hL.trans_le (h2.trans_eq hpow.symm))

/-- Banach `ContractingWith` theorem for `weightedPicardMap` on the weighted
$((\tau^{-1} - C_\beta)[L^2]^N + (\underline{\varkappa}/2)[H^1_0]^N)$ metric space. -/
theorem contractingWith_subspacePicardMap
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ C_lip C_β : ℝ} [Fact (0 < τ⁻¹ - C_β)] (hC_lip : 0 ≤ C_lip) (hτ_small : C_lip + C_β < τ⁻¹)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (hdiff_sq : ∀ u v : W,
      let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
      let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
      (τ⁻¹ - C_β) * ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
          (κ_min / 2) * multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω) ≤
        C_lip * ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2) :
    ContractingWith ⟨picardContractionRate C_lip C_β τ, picardContractionRate_nonneg C_lip C_β τ⟩
      (weightedPicardMap W hκ hQ τ C_β hcoerc p_prev f_curr) :=
  ⟨Subtype.mk_lt_mk.mpr (picardContractionRate_lt_one hC_lip hτ_small),
    lipschitzWith_weightedPicardMap W hκ hQ hC_lip hcoerc p_prev f_curr hdiff_sq⟩

section FineGridConvergence

private theorem norm_valueL_subspacePicardMap_le
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ C_gard : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hgard_τ : 4 * C_gard ≤ τ⁻¹)
    (hgard : ∀ u p : MultiContinuumSpace N Ω,
      -C_gard * ‖multiContinuumValueL N Ω p‖ ^ 2 ≤ coupledRichardsForm hκ hQ Ω u p p)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (u : W) :
    ‖multiContinuumValueL N Ω
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u : W) : MultiContinuumSpace N Ω)‖ ≤
      2 * ‖multiContinuumValueL N Ω p_prev‖ + 4 * ‖f_curr‖ := by
  let p := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
  let pE : MultiContinuumSpace N Ω := (p : MultiContinuumSpace N Ω)
  let uE : MultiContinuumSpace N Ω := (u : MultiContinuumSpace N Ω)
  have hvar := (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr uE pE pE).mp
    (picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u p)
  let x := ‖multiContinuumValueL N Ω pE‖
  let a := ‖multiContinuumValueL N Ω p_prev‖
  let b := ‖f_curr‖
  have hinn : x ^ 2 - a * x ≤
      ⟪multiContinuumValueL N Ω (pE - p_prev), multiContinuumValueL N Ω pE⟫_ℝ := by
    rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith only [real_inner_le_norm (multiContinuumValueL N Ω p_prev)
      (multiContinuumValueL N Ω pE)]
  have h1 : (τ⁻¹ / 2) * x ^ 2 - (τ⁻¹ / 2) * a ^ 2 ≤
      τ⁻¹ * ⟪multiContinuumValueL N Ω (pE - p_prev), multiContinuumValueL N Ω pE⟫_ℝ := by
    have hsq : 0 ≤ τ⁻¹ * (x - a) ^ 2 / 2 := div_nonneg (mul_nonneg (inv_pos.mpr hτ₀).le
      (sq_nonneg _)) zero_le_two
    have hm := mul_le_mul_of_nonneg_left hinn (inv_pos.mpr hτ₀).le
    linarith only [hsq, hm]
  have h2 : -(τ⁻¹ / 4) * x ^ 2 ≤ coupledRichardsForm hκ hQ Ω uE pE pE :=
    (mul_le_mul_of_nonneg_right (by linarith only [hgard_τ]) (sq_nonneg x)).trans (hgard uE pE)
  have h3 : ⟪f_curr, multiContinuumValueL N Ω pE⟫_ℝ ≤ (τ⁻¹ / 8) * x ^ 2 + 2 * τ * b ^ 2 := by
    have hcs : ⟪f_curr, multiContinuumValueL N Ω pE⟫_ℝ ≤ b * x := real_inner_le_norm _ _
    have hsq : 0 ≤ (x - 4 * τ * b) ^ 2 / (8 * τ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (τ⁻¹ / 8) * x ^ 2 + 2 * τ * b ^ 2 - b * x = (x - 4 * τ * b) ^ 2 / (8 * τ) := by
      field_simp [hτ₀.ne']; ring
    linarith only [hcs, hsq, hid]
  have hcomb : (τ⁻¹ / 8) * x ^ 2 ≤ (τ⁻¹ / 2) * a ^ 2 + 2 * τ * b ^ 2 := by
    linarith only [hvar, h1, h2, h3]
  refine le_of_sq_le_sq_nonneg (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
    (mul_nonneg (by norm_num) (norm_nonneg _))) ?_
  have hmul8 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 8 * τ)
  have hlhs : 8 * τ * ((τ⁻¹ / 8) * x ^ 2) = x ^ 2 := by field_simp [hτ₀.ne']
  have hrhs : 8 * τ * ((τ⁻¹ / 2) * a ^ 2 + 2 * τ * b ^ 2) = 4 * a ^ 2 + 16 * τ ^ 2 * b ^ 2 := by
    field_simp [hτ₀.ne']; ring
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith only [hτ₀, hτ₁]
  have hb2 : 16 * τ ^ 2 * b ^ 2 ≤ 16 * b ^ 2 := by
    nlinarith only [hτ2, sq_nonneg b]
  have hab_nn : 0 ≤ a * b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [hmul8, hlhs, hrhs, hb2, hab_nn]

private lemma ae_finset_sum_w1p_le {ι : Type*} {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (S : Finset ι) (c : ι → ℝ) (u : ι → RichardsSpace Ω₀) (mv mg : ι → ℝ)
    (hae : ∀ m ∈ S, ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (u m).1 x| ≤ mv m ∧ ‖TauCeti.W1p.gradient (u m).1 x‖ ≤ mg m) :
    ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (∑ m ∈ S, c m • u m).1 x| ≤ ∑ m ∈ S, |c m| * mv m ∧
        ‖TauCeti.W1p.gradient (∑ m ∈ S, c m • u m).1 x‖ ≤ ∑ m ∈ S, |c m| * mg m := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
  induction S using Finset.induction_on with
  | empty =>
    have hv0 : TauCeti.W1p.value (0 : RichardsSpace Ω₀).1 = 0 := by
      rw [← TauCeti.W1p0.valueL_apply, map_zero]
    have hg0 : TauCeti.W1p.gradient (0 : RichardsSpace Ω₀).1 = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_zero, map_zero]
    have hzv : ∀ᵐ x ∂μ, (0 : Lp ℝ 2 μ) x = 0 := Lp.coeFn_zero ℝ 2 μ
    have hzg : ∀ᵐ x ∂μ, (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) x = 0 :=
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 μ
    filter_upwards [hzv, hzg] with x hxv hxg
    rw [Finset.sum_empty, hv0, hg0, hxv, hxg]
    simp
  | insert m S hm ih =>
    have hv_add : TauCeti.W1p.value (c m • u m + ∑ k ∈ S, c k • u k).1 =
        c m • TauCeti.W1p.value (u m).1 + TauCeti.W1p.value (∑ k ∈ S, c k • u k).1 := by
      rw [← TauCeti.W1p0.valueL_apply, map_add, map_smul, TauCeti.W1p0.valueL_apply,
        TauCeti.W1p0.valueL_apply]
    have hg_add : TauCeti.W1p.gradient (c m • u m + ∑ k ∈ S, c k • u k).1 =
        c m • TauCeti.W1p.gradient (u m).1 + TauCeti.W1p.gradient (∑ k ∈ S, c k • u k).1 := by
      let G : RichardsSpace Ω₀ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).toLinearMap.comp
          (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2).subtype
      have hG (v : RichardsSpace Ω₀) : G v = TauCeti.W1p.gradient v.1 :=
        TauCeti.W1p.gradientL_apply v.1
      exact (hG _).symm.trans ((G.map_add _ _).trans (congrArg₂ (· + ·)
        ((G.map_smul _ _).trans (congrArg (c m • ·) (hG _))) (hG _)))
    have hva0 : ∀ᵐ x ∂μ, (c m • TauCeti.W1p.value (u m).1 +
          TauCeti.W1p.value (∑ k ∈ S, c k • u k).1) x =
        (c m • TauCeti.W1p.value (u m).1) x +
          TauCeti.W1p.value (∑ k ∈ S, c k • u k).1 x :=
      Lp.coeFn_add (c m • TauCeti.W1p.value (u m).1)
        (TauCeti.W1p.value (∑ k ∈ S, c k • u k).1)
    have hga0 : ∀ᵐ x ∂μ, (c m • TauCeti.W1p.gradient (u m).1 +
          TauCeti.W1p.gradient (∑ k ∈ S, c k • u k).1) x =
        (c m • TauCeti.W1p.gradient (u m).1) x +
          TauCeti.W1p.gradient (∑ k ∈ S, c k • u k).1 x :=
      Lp.coeFn_add (c m • TauCeti.W1p.gradient (u m).1)
        (TauCeti.W1p.gradient (∑ k ∈ S, c k • u k).1)
    filter_upwards [hae m (Finset.mem_insert_self m S),
      ih (fun k hk ↦ hae k (Finset.mem_insert_of_mem hk)), hva0,
      Lp.coeFn_smul (c m) (TauCeti.W1p.value (u m).1), hga0,
      Lp.coeFn_smul (c m) (TauCeti.W1p.gradient (u m).1)] with x hxm hxS hva hvs hga hgs
    rw [Finset.sum_insert hm, Finset.sum_insert hm, Finset.sum_insert hm]
    refine ⟨?_, ?_⟩
    · rw [hv_add, hva, hvs, Pi.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxm.1 (abs_nonneg _)) hxS.1)
    · rw [hg_add, hga, hgs, Pi.smul_apply]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hxm.2 (abs_nonneg _)) hxS.2)

private def subspaceCoordLM (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (W : Submodule ℝ (MultiContinuumSpace N Ω₀)) (i : Fin N) : W →ₗ[ℝ] RichardsSpace Ω₀ where
  toFun z := z.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma basis_coord_sum {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    (B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W) (w : W) (i : Fin N) :
    w.1 i = ∑ m, B.repr w m • (B m).1 i :=
  (congrArg (subspaceCoordLM Ω₀ W i) (B.sum_repr w).symm).trans
    ((map_sum (subspaceCoordLM Ω₀ W i) _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ map_smul (subspaceCoordLM Ω₀ W i) _ _))

private lemma basis_sum_le_mul_l2 {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    (B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (cL : Fin (Module.finrank ℝ W) → W →L[ℝ] ℝ) (hcL : ∀ m w, cL m w = B.repr w m)
    {K_inv : ℝ} (w : W) (hw_norm : ‖w‖ ≤ K_inv * ‖multiContinuumValueL N Ω₀ w.1‖)
    (f : Fin (Module.finrank ℝ W) → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ m, |B.repr w m| * f m ≤
      ((∑ m, ‖cL m‖ * f m) * K_inv) * ‖multiContinuumValueL N Ω₀ w.1‖ := by
  have hcoef (m : Fin (Module.finrank ℝ W)) : |B.repr w m| ≤ ‖cL m‖ * ‖w‖ := by
    rw [← hcL m w, ← Real.norm_eq_abs]; exact (cL m).le_opNorm w
  calc ∑ m, |B.repr w m| * f m
      ≤ ∑ m, (‖cL m‖ * ‖w‖) * f m :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hcoef m) (hf m)
    _ = (∑ m, ‖cL m‖ * f m) * ‖w‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (∑ m, ‖cL m‖ * f m) * (K_inv * ‖multiContinuumValueL N Ω₀ w.1‖) :=
        mul_le_mul_of_nonneg_left hw_norm
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (hf m))
    _ = ((∑ m, ‖cL m‖ * f m) * K_inv) * ‖multiContinuumValueL N Ω₀ w.1‖ := by ring

private lemma finDim_ae_le_of_basis_coord {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    (B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (cL : Fin (Module.finrank ℝ W) → W →L[ℝ] ℝ) (hcL : ∀ m z, cL m z = B.repr z m)
    (mv mg : Fin (Module.finrank ℝ W) → ℝ) (hmv : ∀ m, 0 ≤ mv m) (hmg : ∀ m, 0 ≤ mg m)
    (hae : ∀ m, ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), ∀ i : Fin N,
      |TauCeti.W1p.value ((B m).1 i).1 x| ≤ mv m ∧
        ‖TauCeti.W1p.gradient ((B m).1 i).1 x‖ ≤ mg m)
    {K_inv : ℝ} (w : W) (hw_norm : ‖w‖ ≤ K_inv * ‖multiContinuumValueL N Ω₀ w.1‖) (i : Fin N) :
    ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (w.1 i).1 x| ≤
          ((∑ m, ‖cL m‖ * mv m) * K_inv) * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
        ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤
          ((∑ m, ‖cL m‖ * mg m) * K_inv) * ‖multiContinuumValueL N Ω₀ w.1‖ := by
  have hsum := basis_coord_sum W B w i
  filter_upwards [ae_finset_sum_w1p_le Finset.univ (fun m ↦ B.repr w m) (fun m ↦ (B m).1 i) mv mg
    fun m _ ↦ (ae_all_iff.mp (hae m)) i] with x hx
  have hv_eq : |TauCeti.W1p.value (w.1 i).1 x| =
      |TauCeti.W1p.value (∑ m, B.repr w m • (B m).1 i).1 x| :=
    congrArg (fun z : RichardsSpace Ω₀ ↦ |TauCeti.W1p.value z.1 x|) hsum
  have hg_eq : ‖TauCeti.W1p.gradient (w.1 i).1 x‖ =
      ‖TauCeti.W1p.gradient (∑ m, B.repr w m • (B m).1 i).1 x‖ :=
    congrArg (fun z : RichardsSpace Ω₀ ↦ ‖TauCeti.W1p.gradient z.1 x‖) hsum
  exact ⟨hv_eq.trans_le (hx.1.trans (basis_sum_le_mul_l2 W B cL hcL w hw_norm mv hmv)),
    hg_eq.trans_le (hx.2.trans (basis_sum_le_mul_l2 W B cL hcL w hw_norm mg hmg))⟩

/-- Uniform $L^\infty$-to-$L^2$ a.e. value and gradient bounds on any finite-dimensional closed
subspace $W \le \mathbf{V}$ admitting a bounded $L^2(\Omega)^N \to W$ left-inverse and essential
$W^{1,\infty}$ bounds on $W$. -/
theorem exists_finDim_ae_le_mul_l2_norm
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [FiniteDimensional ℝ W] (inv : MultiContinuumL2 N Ω₀ →L[ℝ] W)
    (hinv : ∀ w : W, inv (multiContinuumValueL N Ω₀ w.1) = w)
    (hbdd : ∀ w : W, ∃ mv ≥ (0 : ℝ), ∃ mg ≥ (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), ∀ i : Fin N,
        |TauCeti.W1p.value (w.1 i).1 x| ≤ mv ∧ ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ mg) :
    ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : W, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤ K_val * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ K_grad * ‖multiContinuumValueL N Ω₀ w.1‖ := by
  let B := Module.finBasis ℝ W
  let cL (m : Fin (Module.finrank ℝ W)) : W →L[ℝ] ℝ := (B.coord m).toContinuousLinearMap
  choose mv hmv hrest using fun m : Fin (Module.finrank ℝ W) ↦ hbdd (B m)
  choose mg hmg hae_m using hrest
  refine ⟨(∑ m, ‖cL m‖ * mv m) * ‖inv‖,
      mul_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (hmv m)) (norm_nonneg _),
    (∑ m, ‖cL m‖ * mg m) * ‖inv‖,
      mul_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (hmg m)) (norm_nonneg _),
    fun w i ↦ finDim_ae_le_of_basis_coord W B cL (fun m z ↦ B.coord_apply m z) mv mg hmv hmg hae_m
      w ((congrArg norm (hinv w).symm).trans_le (inv.le_opNorm _)) i⟩

/-- Uniform $W^{1,\infty}$-to-$L^2$ inverse inequality on `multiContinuumQ1Submodule N G`. -/
theorem exists_q1_ae_le_mul_l2_norm {a b : Fin d → ℝ} (G : CartesianBoxGrid d a b) :
    ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : multiContinuumQ1Submodule N G, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤
            K_val * ‖multiContinuumValueL N (FiniteElement.openBox a b) w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤
            K_grad * ‖multiContinuumValueL N (FiniteElement.openBox a b) w.1‖ :=
  exists_finDim_ae_le_mul_l2_norm (FiniteElement.openBox a b) (multiContinuumQ1Submodule N G)
    (fineGridL2ProjOnto N G)
    (fun w ↦ Subtype.ext ((fineGridL2Proj_def N G _).symm.trans (fineGridL2Proj_of_mem N G w.2)))
    fun w ↦ exists_value_gradient_ae_le_of_mem_multiContinuumQ1Submodule G w.2

private lemma picard_error_sq_le_of_symmetric_sub_zero
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω₀, IsCoercive (picardStepForm hκ hQ Ω₀ τ u))
    {p_prev : MultiContinuumSpace N Ω₀} {f_curr : MultiContinuumL2 N Ω₀}
    (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact)
    {M_val M_grad : ℝ} (hMv : 0 ≤ M_val)
    (hbdd : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (p_exact.1 i).1 x| ≤ M_val ∧
        ‖TauCeti.W1p.gradient (p_exact.1 i).1 x‖ ≤ M_grad) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    (τ⁻¹ - 0) *
          ‖multiContinuumValueL N Ω₀ ((p_next - p_exact : W) : MultiContinuumSpace N Ω₀)‖ ^ 2 +
        (κ_min / 2) *
          multiContinuumGradNormSq ((p_next - p_exact : W) : MultiContinuumSpace N Ω₀) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω₀ ((p_curr - p_exact : W) : MultiContinuumSpace N Ω₀)‖ ^ 2 := by
  have h := picard_error_sq_le_of_symmetric W hκ hκ_lip hQ hQ_symm hQ_lip hcoerc p_curr hp_exact
    hMv hbdd
  dsimp only at h ⊢
  have hsub : (τ⁻¹ - 0) * ‖multiContinuumValueL N Ω₀
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - p_exact : W) :
          MultiContinuumSpace N Ω₀)‖ ^ 2 =
      τ⁻¹ * ‖multiContinuumValueL N Ω₀
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - p_exact : W) :
          MultiContinuumSpace N Ω₀)‖ ^ 2 :=
    congrArg (· * _) (sub_zero τ⁻¹)
  exact (congrArg (· + (κ_min / 2) * multiContinuumGradNormSq
    ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - p_exact : W) :
      MultiContinuumSpace N Ω₀)) hsub).trans_le h

private lemma subspace_picard_sol_ae_bound
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ C_gard Kv Kg : ℝ} (hKv : 0 ≤ Kv) (hKg : 0 ≤ Kg)
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hgard_τ : 4 * C_gard ≤ τ⁻¹)
    (hgard : ∀ u p : MultiContinuumSpace N Ω₀,
      -C_gard * ‖multiContinuumValueL N Ω₀ p‖ ^ 2 ≤ coupledRichardsForm hκ hQ Ω₀ u p p)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω₀, IsCoercive (picardStepForm hκ hQ Ω₀ τ u))
    (p_prev : MultiContinuumSpace N Ω₀) (f_curr : MultiContinuumL2 N Ω₀)
    (hq1 : ∀ w : W, ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (w.1 i).1 x| ≤ Kv * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
        ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ Kg * ‖multiContinuumValueL N Ω₀ w.1‖)
    {p_sol : W} (hp_sol : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) :
    let R₀ := 2 * ‖multiContinuumValueL N Ω₀ p_prev‖ + 4 * ‖f_curr‖
    ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (p_sol.1 i).1 x| ≤ Kv * R₀ ∧
        ‖TauCeti.W1p.gradient (p_sol.1 i).1 x‖ ≤ Kg * R₀ := by
  intro R₀ i
  have hfp_sol : subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_sol = p_sol :=
    (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W hκ hQ hτ₀ hcoerc p_prev f_curr
      p_sol).mpr hp_sol
  have hnorm : ‖multiContinuumValueL N Ω₀ (p_sol : MultiContinuumSpace N Ω₀)‖ ≤ R₀ := by
    have h := norm_valueL_subspacePicardMap_le W hκ hQ hτ₀ hτ₁ hgard_τ hgard hcoerc p_prev f_curr
      p_sol
    exact (congrArg (fun z : W ↦ ‖multiContinuumValueL N Ω₀ (z : MultiContinuumSpace N Ω₀)‖)
      hfp_sol).symm.trans_le h
  exact (hq1 p_sol i).mono fun _ hx ↦ ⟨hx.1.trans (mul_le_mul_of_nonneg_left hnorm hKv),
    hx.2.trans (mul_le_mul_of_nonneg_left hnorm hKg)⟩

/-- General subspace backward-Euler existence, uniqueness, and geometric $[L^2]^N$/$[H^1_0]^N$
Picard convergence under `IsSymmetricExchange Q` for any complete subspace `W` admitting a
$W^{1,\infty}$-to-$L^2$ inverse bound and step existence. -/
theorem existsUnique_subspace_backwardEuler_picard_of_symmetric
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [CompleteSpace W]
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N Ω₀) (f_curr : MultiContinuumL2 N Ω₀)
    (hq1 : ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : W, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤ K_val * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ K_grad * ‖multiContinuumValueL N Ω₀ w.1‖)
    (hex : ∀ {τ : ℝ}, 0 < τ →
      ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) :
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ < τ_max →
      let hcoerc := isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ
      let lam := picardContractionRate C_lip 0 τ
      lam < 1 ∧ (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
        ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
          ∀ p₀ : W,
            (∀ n : ℕ, ‖multiContinuumValueL N Ω₀
                ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                  MultiContinuumSpace N Ω₀)‖ ≤
              lam ^ n * ‖multiContinuumValueL N Ω₀
                ((p₀ - p_sol : W) : MultiContinuumSpace N Ω₀)‖) ∧
            Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
              Filter.atTop (nhds p_sol) := by
  obtain ⟨Kv, hKv, Kg, hKg, hq1⟩ := hq1
  let R₀ := 2 * ‖multiContinuumValueL N Ω₀ p_prev‖ + 4 * ‖f_curr‖
  have hR₀ : 0 ≤ R₀ := by positivity
  let C_lip := picardLipschitzConst N κ_min β_min L_κ L_Q (Kv * R₀) (Kg * R₀)
  have hC_lip : 0 ≤ C_lip := picardLipschitzConst_nonneg N hκ.pos hQ.pos _ _ _ _
  refine ⟨C_lip, hC_lip, (C_lip + 1)⁻¹, inv_pos.mpr (by linarith only [hC_lip]),
    fun {τ} hτ hτ_lt ↦ ?_⟩
  have hτ_inv : C_lip + 1 < τ⁻¹ := (lt_inv_comm₀ hτ (by linarith only [hC_lip])).mp hτ_lt
  have hτ₁ : τ ≤ 1 := ((lt_inv_comm₀ hτ zero_lt_one).mpr
    (by linarith only [hC_lip, hτ_inv])).le.trans_eq inv_one
  let hcoerc := isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ
  obtain ⟨p_sol, hp_sol⟩ := hex hτ
  have hbdd_sol := subspace_picard_sol_ae_bound Ω₀ W hκ hQ (C_gard := 0) hKv hKg hτ hτ₁
    (by rw [mul_zero]; exact (inv_pos.mpr hτ).le)
    (fun u p ↦ ((congrArg (· * _) neg_zero).trans (zero_mul _)).trans_le
      ((mul_nonneg hκ.pos.le (multiContinuumGradNormSq_nonneg p)).trans
        (coupledRichardsForm_self_ge_gradNormSq hκ hQ hQ_symm Ω₀ u p)))
    hcoerc p_prev f_curr hq1 hp_sol
  have hcontr := picard_l2_contraction W hκ hQ hcoerc hC_lip (by linarith only [hτ_inv]) fun u ↦
    picard_error_sq_le_of_symmetric_sub_zero Ω₀ W hκ hκ_lip hQ hQ_symm hQ_lip hcoerc u
      hp_sol (mul_nonneg hKv hR₀) hbdd_sol
  refine ⟨hcontr.1, ⟨p_sol, hp_sol, fun q hq ↦ hcontr.2.2.2.2.2 q hq⟩, fun q hq p₀ ↦ ?_⟩
  obtain rfl : q = p_sol := hcontr.2.2.2.2.2 q hq
  exact ⟨hcontr.2.2.1 p₀, hcontr.2.2.2.2.1 p₀⟩

/-- Unconditional end-to-end nonlinear backward-Euler existence, uniqueness, and geometric
$[L^2]^N$ and $[H^1_0]^N$ Picard convergence on `multiContinuumQ1Submodule N G` under
`IsSymmetricExchange Q`. -/
theorem existsUnique_q1_backwardEuler_picard_of_symmetric {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ < τ_max →
      let W := multiContinuumQ1Submodule N G
      let hcoerc := isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm
        (FiniteElement.openBox a b) hτ
      let lam := picardContractionRate C_lip 0 τ
      lam < 1 ∧ (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
        ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
          ∀ p₀ : W,
            (∀ n : ℕ, ‖multiContinuumValueL N (FiniteElement.openBox a b)
                ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                  MultiContinuumSpace N (FiniteElement.openBox a b))‖ ≤
              lam ^ n * ‖multiContinuumValueL N (FiniteElement.openBox a b)
                ((p₀ - p_sol : W) : MultiContinuumSpace N (FiniteElement.openBox a b))‖) ∧
            Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
              Filter.atTop (nhds p_sol) :=
  existsUnique_subspace_backwardEuler_picard_of_symmetric (FiniteElement.openBox a b)
    (multiContinuumQ1Submodule N G) hκ hκ_lip hQ hQ_symm hQ_lip p_prev f_curr
    (exists_q1_ae_le_mul_l2_norm G) fun hτ ↦
      exists_isSubspaceBackwardEulerStep_of_symmetric (multiContinuumQ1Submodule N G)
        hκ hQ hQ_symm hκ_lip.continuous_in_state hQ_lip.continuous_in_state hτ p_prev f_curr

/-- General subspace backward-Euler existence, uniqueness, and geometric $[L^2]^N$/$[H^1_0]^N$
Picard convergence under asymmetric `IsExchangeFamily Q` ($1 \le N$) for any complete subspace
`W` admitting a $W^{1,\infty}$-to-$L^2$ inverse bound and step existence. -/
theorem existsUnique_subspace_backwardEuler_picard_of_asymmetric
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [CompleteSpace W] (hN : 1 ≤ N)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N Ω₀) (f_curr : MultiContinuumL2 N Ω₀)
    (hq1 : ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : W, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤ K_val * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ K_grad * ‖multiContinuumValueL N Ω₀ w.1‖)
    (hex : ∀ {τ : ℝ}, ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹ →
      ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) :
    let C_β := 2 * ((N : ℝ) - 1) * β_max
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ hτ_asym : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹,
        let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ hN Ω₀ hτ_asym
        let lam := picardContractionRate C_lip C_β τ
        lam < 1 ∧ (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
          ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
            ∀ p₀ : W,
              (∀ n : ℕ, ‖multiContinuumValueL N Ω₀
                  ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                    MultiContinuumSpace N Ω₀)‖ ≤
                lam ^ n * ‖multiContinuumValueL N Ω₀
                  ((p₀ - p_sol : W) : MultiContinuumSpace N Ω₀)‖) ∧
              Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
                Filter.atTop (nhds p_sol) := by
  intro C_β
  let i0 : Fin N := ⟨0, hN⟩
  have hβ_le : β_min ≤ β_max := (hQ.bounds i0 i0 0 0 0).1.trans (hQ.bounds i0 i0 0 0 0).2
  have hβ_max : 0 < β_max := hQ.pos.trans_le hβ_le
  have hN0 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  have hC_β : 0 ≤ C_β := mul_nonneg (mul_nonneg zero_le_two hN0) hβ_max.le
  let C_gard := ((N : ℝ) - 1) * (β_max - β_min) / 2
  have hC_gard : 0 ≤ C_gard := div_nonneg (mul_nonneg hN0 (sub_nonneg.mpr hβ_le)) zero_le_two
  obtain ⟨Kv, hKv, Kg, hKg, hq1⟩ := hq1
  let R₀ := 2 * ‖multiContinuumValueL N Ω₀ p_prev‖ + 4 * ‖f_curr‖
  have hR₀ : 0 ≤ R₀ := by positivity
  let C_lip := picardLipschitzConst N κ_min β_min L_κ L_Q (Kv * R₀) (Kg * R₀)
  have hC_lip : 0 ≤ C_lip := picardLipschitzConst_nonneg N hκ.pos hQ.pos _ _ _ _
  let M_tot := C_lip + C_β + 4 * C_gard + 1
  refine ⟨C_lip, hC_lip, M_tot⁻¹, inv_pos.mpr (by linarith only [hC_lip, hC_β, hC_gard]),
    fun {τ} hτ hτ_lt ↦ ?_⟩
  have hτ_inv : M_tot < τ⁻¹ := (lt_inv_comm₀ hτ (by linarith only [hC_lip, hC_β, hC_gard])).mp
    hτ_lt
  have hτ_asym : C_gard < τ⁻¹ := by linarith only [hC_lip, hC_β, hC_gard, hτ_inv]
  have hτ₁ : τ ≤ 1 := ((lt_inv_comm₀ hτ zero_lt_one).mpr
    (by linarith only [hC_lip, hC_β, hC_gard, hτ_inv])).le.trans_eq inv_one
  refine ⟨hτ_asym, ?_⟩
  let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ hN Ω₀ hτ_asym
  obtain ⟨p_sol, hp_sol⟩ := hex hτ_asym
  have hbdd_sol := subspace_picard_sol_ae_bound Ω₀ W hκ hQ (C_gard := C_gard) hKv hKg hτ hτ₁
    (by linarith only [hC_lip, hC_β, hτ_inv])
    (fun u p ↦ by
      have hg := coupledRichardsForm_garding hκ hQ hN Ω₀ u p
      have hgn := mul_nonneg hκ.pos.le (multiContinuumGradNormSq_nonneg p)
      dsimp only [C_gard]
      linarith only [hg, hgn])
    hcoerc p_prev f_curr hq1 hp_sol
  have hcontr := picard_l2_contraction W hκ hQ hcoerc hC_lip
    (by linarith only [hC_gard, hτ_inv]) fun u ↦
      picard_error_sq_le_of_asymmetric W hκ hκ_lip hQ hQ_lip hN hcoerc u hp_sol
        (mul_nonneg hKv hR₀) hbdd_sol
  refine ⟨hcontr.1, ⟨p_sol, hp_sol, fun q hq ↦ hcontr.2.2.2.2.2 q hq⟩, fun q hq p₀ ↦ ?_⟩
  obtain rfl : q = p_sol := hcontr.2.2.2.2.2 q hq
  exact ⟨hcontr.2.2.1 p₀, hcontr.2.2.2.2.1 p₀⟩

/-- Unconditional end-to-end nonlinear backward-Euler existence, uniqueness, and geometric
$[L^2]^N$ and $[H^1_0]^N$ Picard convergence on `multiContinuumQ1Submodule N G` under general
asymmetric `IsExchangeFamily Q` ($1 \le N$). -/
theorem existsUnique_q1_backwardEuler_picard_of_asymmetric {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) (hN : 1 ≤ N)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    let C_β := 2 * ((N : ℝ) - 1) * β_max
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ hτ_asym : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹,
        let W := multiContinuumQ1Submodule N G
        let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ hN
          (FiniteElement.openBox a b) hτ_asym
        let lam := picardContractionRate C_lip C_β τ
        lam < 1 ∧ (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
          ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
            ∀ p₀ : W,
              (∀ n : ℕ, ‖multiContinuumValueL N (FiniteElement.openBox a b)
                  ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                    MultiContinuumSpace N (FiniteElement.openBox a b))‖ ≤
                lam ^ n * ‖multiContinuumValueL N (FiniteElement.openBox a b)
                  ((p₀ - p_sol : W) : MultiContinuumSpace N (FiniteElement.openBox a b))‖) ∧
              Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
                Filter.atTop (nhds p_sol) :=
  existsUnique_subspace_backwardEuler_picard_of_asymmetric (FiniteElement.openBox a b)
    (multiContinuumQ1Submodule N G) hN hκ hκ_lip hQ hQ_lip p_prev f_curr
    (exists_q1_ae_le_mul_l2_norm G) fun hτ_asym ↦
      exists_isSubspaceBackwardEulerStep_of_asymmetric (multiContinuumQ1Submodule N G)
        hκ hQ hN hκ_lip.continuous_in_state hQ_lip.continuous_in_state hτ_asym p_prev f_curr

/-- Explicit dual-continuum ($N = 2$) end-to-end existence, uniqueness, and geometric Picard
convergence on `multiContinuumQ1Submodule 2 G` ($C_\beta = 2\overline{\beta}$). -/
theorem existsUnique_q1_backwardEuler_picard_fin_two {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace 2 (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 2 (FiniteElement.openBox a b)) :
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ hτ_asym : (β_max - β_min) / 2 < τ⁻¹,
        let W := multiContinuumQ1Submodule 2 G
        let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ (by decide : 1 ≤ 2)
          (FiniteElement.openBox a b)
          (by simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul] using hτ_asym)
        let lam := picardContractionRate C_lip (2 * β_max) τ
        lam < 1 ∧ (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
          ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
            ∀ p₀ : W,
              (∀ n : ℕ, ‖multiContinuumValueL 2 (FiniteElement.openBox a b)
                  ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                    MultiContinuumSpace 2 (FiniteElement.openBox a b))‖ ≤
                lam ^ n * ‖multiContinuumValueL 2 (FiniteElement.openBox a b)
                  ((p₀ - p_sol : W) : MultiContinuumSpace 2 (FiniteElement.openBox a b))‖) ∧
              Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
                Filter.atTop (nhds p_sol) := by
  simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul, mul_one] using
    existsUnique_q1_backwardEuler_picard_of_asymmetric G (by decide : 1 ≤ 2) hκ hκ_lip hQ hQ_lip
      p_prev f_curr

end FineGridConvergence

end WeightedAndFineGrid

/-! ### 2. Genuine-Carrier Counterexamples on $(0, 1)^2$ -/

section Counterexamples

private def dualBackwardEulerRHS {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (proj : MultiContinuumL2 2 Ω₀ →L[ℝ] MultiContinuumSpace 2 Ω₀)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (p_exact : MultiContinuumSpace 2 Ω₀) : MultiContinuumL2 2 Ω₀ :=
  (InnerProductSpace.toDual ℝ (MultiContinuumL2 2 Ω₀)).symm
    ((coupledRichardsForm hκ hQ Ω₀ p_exact p_exact).comp proj)

private lemma dualBackwardEulerRHS_inner {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (proj : MultiContinuumL2 2 Ω₀ →L[ℝ] MultiContinuumSpace 2 Ω₀)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (p_exact v : MultiContinuumSpace 2 Ω₀) :
    ⟪dualBackwardEulerRHS Ω₀ proj hκ hQ p_exact, multiContinuumValueL 2 Ω₀ v⟫_ℝ =
      coupledRichardsForm hκ hQ Ω₀ p_exact p_exact (proj (multiContinuumValueL 2 Ω₀ v)) :=
  InnerProductSpace.toDual_symm_apply

private lemma sub_self_inner_mul_add {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : ℝ) (f : E →L[ℝ] H) (x : E) (y : H)
    (c : ℝ) : a * ⟪f (x - x), y⟫_ℝ + c = c := by
  rw [sub_self, map_zero, inner_zero_left, mul_zero, zero_add]

private lemma isBackwardEulerStep_dualRHS {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (W₀ : Submodule ℝ (MultiContinuumSpace 2 Ω₀))
    (proj : MultiContinuumL2 2 Ω₀ →L[ℝ] MultiContinuumSpace 2 Ω₀)
    (hproj : ∀ v ∈ W₀, proj (multiContinuumValueL 2 Ω₀ v) = v)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (p_exact : W₀) {τ : ℝ} (hτ : 0 < τ) :
    IsSubspaceBackwardEulerStep W₀ κ Q τ (p_exact : MultiContinuumSpace 2 Ω₀)
      (dualBackwardEulerRHS Ω₀ proj hκ hQ p_exact) p_exact := by
  rw [isSubspaceBackwardEulerStep_iff_coupledRichardsForm W₀ hκ hQ]
  refine ⟨hτ, fun v hv ↦ ?_⟩
  have hf := (dualBackwardEulerRHS_inner Ω₀ proj hκ hQ (p_exact : MultiContinuumSpace 2 Ω₀) v).trans
    (congrArg (coupledRichardsForm hκ hQ Ω₀ (p_exact : MultiContinuumSpace 2 Ω₀)
      (p_exact : MultiContinuumSpace 2 Ω₀)) (hproj v hv))
  exact (sub_self_inner_mul_add τ⁻¹ (multiContinuumValueL 2 Ω₀) (p_exact : MultiContinuumSpace 2 Ω₀)
    (multiContinuumValueL 2 Ω₀ v) _).trans hf.symm

private lemma tendsto_pow_add_one_mul_zero {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 1) * c) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [zero_mul] using h.mul_const c

private lemma not_forall_ge_of_tendsto_lt {f g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) (hle : ∀ n, f n ≤ g n) :
    ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, M ≤ f n := by
  rintro ⟨M, hM, hge⟩
  obtain ⟨n, hn⟩ := (hg.eventually (gt_mem_nhds hM)).exists
  linarith only [hn, hle n, hge n]

private lemma exists_not_lower_bound_of_conv {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (W₀ : Submodule ℝ (MultiContinuumSpace 2 Ω₀)) [CompleteSpace W₀]
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (p_exact : W₀) (hp0_ne : p_exact.1 0 ≠ 0)
    (f_curr : MultiContinuumL2 2 Ω₀)
    (hsol : ∀ {τ : ℝ}, 0 < τ →
      IsSubspaceBackwardEulerStep W₀ κ Q τ (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact)
    (hconv : ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ < τ_max →
      let hcoerc := isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ
      let lam := picardContractionRate C_lip 0 τ
      lam < 1 ∧ (∃! p_sol : W₀, IsSubspaceBackwardEulerStep W₀ κ Q τ
          (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_sol) ∧
        ∀ p_sol : W₀, IsSubspaceBackwardEulerStep W₀ κ Q τ
            (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_sol →
          ∀ p₀ : W₀,
            (∀ n : ℕ, ‖multiContinuumValueL 2 Ω₀
                ((picardIterates W₀ hκ hQ τ hcoerc (p_exact : MultiContinuumSpace 2 Ω₀)
                  f_curr p₀ n - p_sol : W₀) : MultiContinuumSpace 2 Ω₀)‖ ≤
              lam ^ n * ‖multiContinuumValueL 2 Ω₀
                ((p₀ - p_sol : W₀) : MultiContinuumSpace 2 Ω₀)‖) ∧
            Filter.Tendsto (picardIterates W₀ hκ hQ τ hcoerc
                (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p₀) Filter.atTop (nhds p_sol)) :
    ∃ (τ : ℝ) (hτ : 0 < τ) (p₀ : W₀),
      0 < ‖TauCeti.W1p0.valueL (p₀.1 0 - p_exact.1 0)‖ ∧
      ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, M ≤ ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ
          (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
          (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p₀ (n + 1)).1 0 - p_exact.1 0)‖ := by
  obtain ⟨C_lip, _, τ_max, hτ_max, hconv⟩ := hconv
  let τ := τ_max / 2
  have hτ : 0 < τ := half_pos hτ_max
  let p₀ : W₀ := (2 : ℝ) • p_exact
  have hp₀_diff : p₀.1 0 - p_exact.1 0 = p_exact.1 0 := by
    rw [Submodule.coe_smul, PiLp.smul_apply, two_smul, add_sub_cancel_right]
  have hp₀_pos : 0 < ‖TauCeti.W1p0.valueL (p₀.1 0 - p_exact.1 0)‖ := by
    rw [hp₀_diff, norm_pos_iff]
    exact fun h0 ↦ hp0_ne (w1p0_valueL_injective Ω₀ (h0.trans (map_zero _).symm))
  have hpack := hconv hτ (half_lt_self hτ_max)
  have hgeom := (hpack.2.2 p_exact (hsol hτ) p₀).1
  refine ⟨τ, hτ, p₀, hp₀_pos, not_forall_ge_of_tendsto_lt
    (tendsto_pow_add_one_mul_zero
      (c := ‖multiContinuumValueL 2 Ω₀ ((p₀ - p_exact : W₀) : MultiContinuumSpace 2 Ω₀)‖)
      (picardContractionRate_nonneg C_lip 0 τ) hpack.1) fun n ↦ ?_⟩
  exact (norm_valueL_le_multiContinuumValueL
    ((picardIterates W₀ hκ hQ τ _ (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p₀ (n + 1) -
      p_exact : W₀) : MultiContinuumSpace 2 Ω₀) 0).trans (hgeom (n + 1))

private lemma picardIterates_one_sub_fixedPt {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (W₀ : Submodule ℝ (MultiContinuumSpace 2 Ω₀)) [CompleteSpace W₀]
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {τ : ℝ} (hτ : 0 < τ)
    (hcoerc : ∀ u : MultiContinuumSpace 2 Ω₀, IsCoercive (picardStepForm hκ hQ Ω₀ τ u))
    (p_prev : MultiContinuumSpace 2 Ω₀) (f_curr : MultiContinuumL2 2 Ω₀) (p_exact : W₀)
    (hp : IsSubspaceBackwardEulerStep W₀ κ Q τ p_prev f_curr p_exact) :
    ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ hcoerc p_prev f_curr p_exact 1).1 0 -
      p_exact.1 0)‖ = 0 := by
  have hfp : subspacePicardMap W₀ hκ hQ τ hcoerc p_prev f_curr p_exact = p_exact :=
    (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W₀ hκ hQ hτ hcoerc
      p_prev f_curr p_exact).mpr hp
  have h1 : picardIterates W₀ hκ hQ τ hcoerc p_prev f_curr p_exact 1 = p_exact :=
    (picardIterates_succ W₀ hκ hQ τ hcoerc p_prev f_curr p_exact 0).trans
      ((congrArg (subspacePicardMap W₀ hκ hQ τ hcoerc p_prev f_curr)
        (picardIterates_zero W₀ hκ hQ τ hcoerc p_prev f_curr p_exact)).trans hfp)
  rw [h1, sub_self, map_zero, norm_zero]

private theorem counterexample_no_picard_error_lower_bound_of_grid {d : ℕ} {a b : Fin d → ℝ}
    (G₀ : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G₀.cells r)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) :
    let Ω₀ := FiniteElement.openBox a b
    let W₀ := multiContinuumQ1Submodule 2 G₀
    ∃ (p_exact : W₀) (f_curr : MultiContinuumL2 2 Ω₀), p_exact ≠ 0 ∧
      (∀ {τ : ℝ} (hτ : 0 < τ),
        IsSubspaceBackwardEulerStep W₀ κ Q τ (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact ∧
        ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ
          (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
          (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact 1).1 0 - p_exact.1 0)‖ = 0) ∧
      ∃ (τ : ℝ) (hτ : 0 < τ) (p₀ : W₀),
        0 < ‖TauCeti.W1p0.valueL (p₀.1 0 - p_exact.1 0)‖ ∧
        ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, M ≤ ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ
            (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
            (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p₀ (n + 1)).1 0 - p_exact.1 0)‖ := by
  intro Ω₀ W₀
  obtain ⟨p_vec, hp_mem, hp0, -⟩ := exists_single_mem_multiContinuumQ1Submodule 2 G₀ 0
    (interiorTentElement_mem_bilinearQ1Submodule G₀ hcells)
  let p_exact : W₀ := ⟨p_vec, hp_mem⟩
  have hp0_ne : p_exact.1 0 ≠ 0 :=
    fun h ↦ interiorTentElement_ne_zero G₀ hcells (hp0.symm.trans h)
  have hp_ne : p_exact ≠ 0 := fun h ↦ hp0_ne (congrArg (fun z : W₀ ↦ z.1 0) h)
  let f_curr : MultiContinuumL2 2 Ω₀ :=
    dualBackwardEulerRHS Ω₀ (fineGridL2Proj 2 G₀) hκ hQ p_exact
  have hsol : ∀ {τ : ℝ}, 0 < τ →
      IsSubspaceBackwardEulerStep W₀ κ Q τ (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact :=
    fun hτ ↦ isBackwardEulerStep_dualRHS Ω₀ W₀ (fineGridL2Proj 2 G₀)
      (fun _ hv ↦ fineGridL2Proj_of_mem 2 G₀ hv) hκ hQ p_exact hτ
  refine ⟨p_exact, f_curr, hp_ne, fun {τ} hτ ↦ ⟨hsol hτ,
    picardIterates_one_sub_fixedPt Ω₀ W₀ hκ hQ hτ
      (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
      (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact (hsol hτ)⟩, ?_⟩
  exact exists_not_lower_bound_of_conv Ω₀ W₀ hκ hQ hQ_symm p_exact hp0_ne f_curr hsol
    (existsUnique_q1_backwardEuler_picard_of_symmetric G₀
      hκ hκ_lip hQ hQ_symm hQ_lip (p_exact : MultiContinuumSpace 2 Ω₀) f_curr)

/-- Along convergent Picard trajectories on `multiContinuumQ1Submodule 2 (unitSquareUniformGrid 2
Nat.two_pos)` with `benchmarkConductivity` and `benchmarkExchange`, no positive lower bound
$0 < M \le \|e_0^{n+1}\|_{L^2}$ exists: at $\mathbf{p}^0 = \mathbf{p}_{\mathrm{exact}} \ne 0$ the
first error vanishes identically, and for small $\tau > 0$ even from $\mathbf{p}^0 = 2
\mathbf{p}_{\mathrm{exact}}$ ($\|e_0^0\|_{L^2} > 0$) the iterate errors converge to $0$. -/
theorem counterexample_no_picard_error_lower_bound :
    let Ω₀ := FiniteElement.openBox (0 : Fin 2 → ℝ) 1
    let G₀ := unitSquareUniformGrid 2 Nat.two_pos
    let W₀ := multiContinuumQ1Submodule 2 G₀
    let hκ := isConductivityFamily_benchmarkConductivity
    let hQ := isExchangeFamily_benchmarkExchange
    let hQ_symm := isSymmetricExchange_benchmarkExchange
    ∃ (p_exact : W₀) (f_curr : MultiContinuumL2 2 Ω₀), p_exact ≠ 0 ∧
      (∀ {τ : ℝ} (hτ : 0 < τ),
        IsSubspaceBackwardEulerStep W₀ benchmarkConductivity benchmarkExchange τ
          (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact ∧
        ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ
          (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
          (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p_exact 1).1 0 - p_exact.1 0)‖ = 0) ∧
      ∃ (τ : ℝ) (hτ : 0 < τ) (p₀ : W₀),
        0 < ‖TauCeti.W1p0.valueL (p₀.1 0 - p_exact.1 0)‖ ∧
        ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, M ≤ ‖TauCeti.W1p0.valueL ((picardIterates W₀ hκ hQ τ
            (isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm Ω₀ hτ)
            (p_exact : MultiContinuumSpace 2 Ω₀) f_curr p₀ (n + 1)).1 0 - p_exact.1 0)‖ :=
  counterexample_no_picard_error_lower_bound_of_grid (unitSquareUniformGrid 2 Nat.two_pos)
    (fun _ ↦ le_rfl) isConductivityFamily_benchmarkConductivity
    isStateLipschitzConductivity_benchmarkConductivity isExchangeFamily_benchmarkExchange
    isSymmetricExchange_benchmarkExchange isStateLipschitzExchange_benchmarkExchange

private lemma unsquared_counterexample_of_nonzero {d : ℕ} {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (S : Submodule ℝ (RichardsSpace Ω₀)) {tent : RichardsSpace Ω₀}
    (htent_mem : tent ∈ S) (htent_ne : tent ≠ 0) :
    ∃ (e_curr e_next : RichardsSpace Ω₀),
      e_curr ∈ S ∧ e_next ∈ S ∧ e_curr ≠ 0 ∧ e_next ≠ 0 ∧
      (1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ^ 2 ≤
        (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖ ^ 2 ∧
      ¬ ((1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ≤
        (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖) := by
  have hnorm_pos : 0 < ‖TauCeti.W1p0.valueL tent‖ := norm_pos_iff.mpr fun h0 ↦
    htent_ne (w1p0_valueL_injective Ω₀ (h0.trans (map_zero _).symm))
  let u₀ := ‖TauCeti.W1p0.valueL tent‖⁻¹ • tent
  have hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  let e_curr := (2 : ℝ) • u₀
  let e_next := (8 / 5 : ℝ) • u₀
  have hc_norm : ‖TauCeti.W1p0.valueL e_curr‖ = 2 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, hu₀_norm]; norm_num
  have hn_norm : ‖TauCeti.W1p0.valueL e_next‖ = 8 / 5 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, hu₀_norm]; norm_num
  have hc_ne : e_curr ≠ 0 := fun h ↦ by
    rw [h, map_zero, norm_zero] at hc_norm; norm_num at hc_norm
  have hn_ne : e_next ≠ 0 := fun h ↦ by
    rw [h, map_zero, norm_zero] at hn_norm; norm_num at hn_norm
  have hsq : (1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ^ 2 ≤
      (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖ ^ 2 := by
    rw [hc_norm, hn_norm]; norm_num
  have hnot : ¬ ((1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ≤
      (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖) := by
    rw [hc_norm, hn_norm]; norm_num
  exact ⟨e_curr, e_next, S.smul_mem _ (S.smul_mem _ htent_mem),
    S.smul_mem _ (S.smul_mem _ htent_mem), hc_ne, hn_ne, hsq, hnot⟩

/-- Explicit nonzero elements `e_curr, e_next ∈ bilinearQ1Submodule` on $(0, 1)^2$ refuting the
algebraic step $a \|e^{n+1}\|_{L^2}^2 \le b \|e^n\|_{L^2}^2 \implies a \|e^{n+1}\|_{L^2} \le b
\|e^n\|_{L^2}$ ($a = 1, b = 3 / 4$). -/
theorem counterexample_unsquared_error_implication :
    let Ω₀ := FiniteElement.openBox (0 : Fin 2 → ℝ) 1
    let G₀ := unitSquareUniformGrid 2 Nat.two_pos
    ∃ (e_curr e_next : RichardsSpace Ω₀),
      e_curr ∈ bilinearQ1Submodule G₀ ∧ e_next ∈ bilinearQ1Submodule G₀ ∧
      e_curr ≠ 0 ∧ e_next ≠ 0 ∧
      (1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ^ 2 ≤
        (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖ ^ 2 ∧
      ¬ ((1 : ℝ) * ‖TauCeti.W1p0.valueL e_next‖ ≤
        (3 / 4 : ℝ) * ‖TauCeti.W1p0.valueL e_curr‖) :=
  unsquared_counterexample_of_nonzero (bilinearQ1Submodule (unitSquareUniformGrid 2 Nat.two_pos))
    (interiorTentElement_mem_bilinearQ1Submodule _ (fun _ ↦ le_rfl))
    (interiorTentElement_ne_zero _ (fun _ ↦ le_rfl))

private lemma sub_neg_eq_two_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (x : M) :
    x - -x = (2 : ℝ) • x := by
  rw [sub_neg_eq_add, ← two_smul ℝ x]

private lemma piLp_fin_two_norm_eq_sqrt_two {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Fin 2 ↦ E)) {a : ℝ} (ha : 0 ≤ a)
    (h0 : ‖v 0‖ = a) (h1 : ‖v 1‖ = a) : ‖v‖ = Real.sqrt 2 * a := by
  have hsq : ‖v‖ ^ 2 = (Real.sqrt 2 * a) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h0, h1, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  exact le_antisymm (le_of_sq_le_sq_nonneg (by positivity) hsq.le)
    (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq.ge)

private lemma signed_pair_mem_q1 {d : ℕ} {a b : Fin d → ℝ} (G₀ : CartesianBoxGrid d a b)
    {tent : RichardsSpace (FiniteElement.openBox a b)} (htent_mem : tent ∈ bilinearQ1Submodule G₀) :
    ∃ e : MultiContinuumSpace 2 (FiniteElement.openBox a b),
      e ∈ multiContinuumQ1Submodule 2 G₀ ∧ e 0 = tent ∧ e 1 = -tent := by
  refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then tent else -tent),
    (mem_multiContinuumQ1Submodule_iff G₀).mpr fun i ↦ ?_, rfl, rfl⟩
  rw [WithLp.ofLp_toLp]
  split_ifs
  · exact htent_mem
  · exact Submodule.neg_mem _ htent_mem

private lemma valueL_sub_neg_norm {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    {tent : RichardsSpace Ω₀} (e : MultiContinuumSpace 2 Ω₀)
    (he0 : e 0 = tent) (he1 : e 1 = -tent) :
    ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ = 2 * ‖TauCeti.W1p0.valueL tent‖ := by
  have hv0 : TauCeti.W1p0.valueL (e 0) = TauCeti.W1p0.valueL tent :=
    congrArg TauCeti.W1p0.valueL he0
  have hv1 : TauCeti.W1p0.valueL (e 1) = -TauCeti.W1p0.valueL tent :=
    (congrArg TauCeti.W1p0.valueL he1).trans (map_neg TauCeti.W1p0.valueL tent)
  have hdiff_val : TauCeti.W1p0.valueL (e 0 - e 1) = (2 : ℝ) • TauCeti.W1p0.valueL tent :=
    (TauCeti.W1p0.valueL.map_sub (e 0) (e 1)).trans
      ((congrArg₂ (· - ·) hv0 hv1).trans (sub_neg_eq_two_smul _))
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [hdiff_val, norm_smul, h2]

private lemma signed_pair_norm_eq {d : ℕ} (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    {tent : RichardsSpace Ω₀} (htent_ne : tent ≠ 0) (e : MultiContinuumSpace 2 Ω₀)
    (he0 : e 0 = tent) (he1 : e 1 = -tent) :
    e ≠ 0 ∧
      ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ = Real.sqrt 2 * ‖multiContinuumValueL 2 Ω₀ e‖ ∧
      ‖multiContinuumValueL 2 Ω₀ e‖ < ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ := by
  have hv0_norm : ‖multiContinuumValueL 2 Ω₀ e 0‖ = ‖TauCeti.W1p0.valueL tent‖ :=
    congrArg norm ((multiContinuumValueL_apply_eq_valueL e 0).trans
      (congrArg TauCeti.W1p0.valueL he0))
  have hv1_norm : ‖multiContinuumValueL 2 Ω₀ e 1‖ = ‖TauCeti.W1p0.valueL tent‖ :=
    (congrArg norm ((multiContinuumValueL_apply_eq_valueL e 1).trans
      ((congrArg TauCeti.W1p0.valueL he1).trans (map_neg _ _)))).trans (norm_neg _)
  have he_l2 : ‖multiContinuumValueL 2 Ω₀ e‖ = Real.sqrt 2 * ‖TauCeti.W1p0.valueL tent‖ :=
    piLp_fin_two_norm_eq_sqrt_two (multiContinuumValueL 2 Ω₀ e) (norm_nonneg _) hv0_norm hv1_norm
  have heq : ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ = Real.sqrt 2 * ‖multiContinuumValueL 2 Ω₀ e‖ := by
    rw [valueL_sub_neg_norm Ω₀ e he0 he1, he_l2, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  have hnorm_pos : 0 < ‖TauCeti.W1p0.valueL tent‖ := norm_pos_iff.mpr fun h0 ↦
    htent_ne (w1p0_valueL_injective Ω₀ (h0.trans (map_zero _).symm))
  have he_pos : 0 < ‖multiContinuumValueL 2 Ω₀ e‖ :=
    he_l2 ▸ mul_pos (Real.sqrt_pos.mpr zero_lt_two) hnorm_pos
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨fun h ↦ htent_ne (he0 ▸ congrArg (fun z : MultiContinuumSpace 2 Ω₀ ↦ z 0) h),
    heq, ?_⟩
  rw [heq]; exact lt_mul_of_one_lt_left he_pos hgt1

private lemma signed_continuum_diff_of_nonzero {d : ℕ} {a b : Fin d → ℝ}
    (G₀ : CartesianBoxGrid d a b) {tent : RichardsSpace (FiniteElement.openBox a b)}
    (htent_mem : tent ∈ bilinearQ1Submodule G₀) (htent_ne : tent ≠ 0) :
    ∃ e : MultiContinuumSpace 2 (FiniteElement.openBox a b),
      e ∈ multiContinuumQ1Submodule 2 G₀ ∧ e ≠ 0 ∧
      ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ =
        Real.sqrt 2 * ‖multiContinuumValueL 2 (FiniteElement.openBox a b) e‖ ∧
      ‖multiContinuumValueL 2 (FiniteElement.openBox a b) e‖ <
        ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ :=
  Exists.elim (signed_pair_mem_q1 G₀ htent_mem) fun e he ↦
    have hnorm := signed_pair_norm_eq (FiniteElement.openBox a b) htent_ne e he.2.1 he.2.2
    ⟨e, he.1, hnorm.1, hnorm.2.1, hnorm.2.2⟩

/-- Explicit signed dual-continuum element $\mathbf{e} = (\psi, -\psi) \in
\mathrm{multiContinuumQ1Submodule}\, 2$ on $(0, 1)^2$ with $\|e_0 - e_1\|_{L^2} =
\sqrt{2}\|\mathbf{e}\|_{[L^2]^2} > \|\mathbf{e}\|_{[L^2]^2}$, refuting unsigned continuum-difference
bounds on signed Picard iterate errors. -/
theorem counterexample_signed_continuum_diff_norm :
    let Ω₀ := FiniteElement.openBox (0 : Fin 2 → ℝ) 1
    let G₀ := unitSquareUniformGrid 2 Nat.two_pos
    ∃ e : MultiContinuumSpace 2 Ω₀, e ∈ multiContinuumQ1Submodule 2 G₀ ∧ e ≠ 0 ∧
      ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ = Real.sqrt 2 * ‖multiContinuumValueL 2 Ω₀ e‖ ∧
      ‖multiContinuumValueL 2 Ω₀ e‖ < ‖TauCeti.W1p0.valueL (e 0 - e 1)‖ :=
  signed_continuum_diff_of_nonzero (unitSquareUniformGrid 2 Nat.two_pos)
    (interiorTentElement_mem_bilinearQ1Submodule _ (fun _ ↦ le_rfl))
    (interiorTentElement_ne_zero _ (fun _ ↦ le_rfl))

end Counterexamples

end Papers.arxiv_2205_11294
