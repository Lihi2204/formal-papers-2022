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

public import Papers.arxiv_2205_11294.SobolevSpaces
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Multi-Continuum Nonlinear Diffusion and Mass-Exchange Bilinear Forms

This module formalizes the nonlinear-parameterized single-continuum diffusion bilinear forms
$a_i(p_i, v_i; u_i)$, inter-continuum mass-exchange bilinear forms
$q_i(\mathbf{p}, v_i; \mathbf{u})$, and summed global coupled bilinear form
$a_Q(\mathbf{p}, \mathbf{v}; \mathbf{u})$, together with
symmetry and coercivity under reciprocal exchange, general asymmetric Gårding lower bounds, and the
dual-continuum skew-symmetry defect formula (`arXiv:2205.11294v1`, Section 2) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_11294.richardsDiffusionIntegral`,
  `Papers.arxiv_2205_11294.richardsDiffusionForm`: single-continuum nonlinear diffusion integral
  and bundled continuous bilinear form $a_i(p_i, v_i; u_i)$.
- `Papers.arxiv_2205_11294.richardsExchangeIntegral`,
  `Papers.arxiv_2205_11294.richardsExchangeForm`,
  `Papers.arxiv_2205_11294.richardsExchangeIntegral_of_subsingleton`: inter-continuum mass
  transfer integral, bundled continuous bilinear form $q_i(\mathbf{p}, v_i; \mathbf{u})$, and
  single-continuum vanishing ($N = 1$).
- `Papers.arxiv_2205_11294.coupledRichardsForm`,
  `Papers.arxiv_2205_11294.sum_richardsExchangeForm_eq_half_sum`,
  `Papers.arxiv_2205_11294.coupledRichardsForm_symm`,
  `Papers.arxiv_2205_11294.isCoercive_coupledRichardsForm`: global coupled bilinear form
  $a_Q(\mathbf{p}, \mathbf{v}; \mathbf{u})$, pairwise difference identity, symmetry, and
  coercivity under `IsSymmetricExchange`.
- `Papers.arxiv_2205_11294.sum_richardsExchangeForm_self_ge`,
  `Papers.arxiv_2205_11294.coupledRichardsForm_garding`,
  `Papers.arxiv_2205_11294.coupledRichardsForm_sub_flip_fin_two`: asymmetric Gårding lower bound
  and exact $N = 2$ skew-symmetry defect formula.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 2: `\eqref{ai}`, `\eqref{qi}`, single-continuum reduction
  (lines 387, 505--512).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Weighted $L^2$ bilinear helper forms -/

section WeightedL2

private theorem integral_norm_mul_le_norm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f g : Lp E 2 μ) : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let nf : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hnf : ‖nf‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm f (Lp.aestronglyMeasurable f)]
  have hng : ‖ng‖ = ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm g (Lp.aestronglyMeasurable g)]
  have hcongr : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ⟪nf, ng⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hfx hgx
    simp [nf, ng, hfx, hgx, RCLike.inner_apply, mul_comm]
  rw [hcongr, ← hnf, ← hng]; exact real_inner_le_norm nf ng

private theorem integrable_weighted_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ) {C : ℝ} (hbdd : ∀ x, ‖w x‖ ≤ C)
    (f g : Lp E 2 μ) : Integrable (fun x ↦ w x * ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) f g).bdd_mul hw (Filter.Eventually.of_forall hbdd)

private theorem norm_integral_weighted_inner_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, ‖w x‖ ≤ C)
    (f g : Lp E 2 μ) : ‖∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ‖ ≤ C * ‖f‖ * ‖g‖ := by
  have hint_norm : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  calc ‖∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ‖
      ≤ ∫ x, ‖w x * ⟪f x, g x⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (‖f x‖ * ‖g x‖) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_norm.const_mul C) (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [norm_mul]
            exact mul_le_mul (hbdd x) (norm_inner_le_norm (f x) (g x)) (norm_nonneg _) hC)
    _ = C * ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_const_mul C _
    _ ≤ C * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left (integral_norm_mul_le_norm f g) hC
    _ = C * ‖f‖ * ‖g‖ := by ring

private def weightedInnerL2Form {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (C : ℝ) (hC : 0 ≤ C) (hbdd : ∀ x, ‖w x‖ ≤ C) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g ↦ ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ)
      (fun f₁ f₂ g ↦ by
        rw [← integral_add (integrable_weighted_inner hw hbdd f₁ g)
          (integrable_weighted_inner hw hbdd f₂ g)]
        exact integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, inner_add_left, mul_add]))
      (fun c f g ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left]; ring))
      (fun f g₁ g₂ ↦ by
        rw [← integral_add (integrable_weighted_inner hw hbdd f g₁)
          (integrable_weighted_inner hw hbdd f g₂)]
        exact integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, inner_add_right, mul_add]))
      (fun c f g ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_right]; ring)))
    C (fun f g ↦ norm_integral_weighted_inner_le hC hbdd f g)

@[simp]
private theorem weightedInnerL2Form_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖w x‖ ≤ C) (f g : Lp E 2 μ) :
    weightedInnerL2Form w hw C hC hbdd f g = ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ := rfl

end WeightedL2

/-! ### Nonlinear-parameterized bilinear forms $a_i$, $q_i$, and global coupled form -/

section BilinearForms

variable {d N : ℕ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Unbundled nonlinear-parameterized diffusion integral
$a_i(p, v; u) = \int_\Omega \varkappa_i(x, u(x))
\langle \nabla p(x), \nabla v(x) \rangle\,\mathrm{d}x$ for the $i$-th continuum. -/
def richardsDiffusionIntegral (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) : ℝ :=
  ∫ x in Ω, κ i x (TauCeti.W1p.value u.1 x) *
    ⟪TauCeti.W1p.gradient p.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ

/-- Definitional unfolding of `richardsDiffusionIntegral`. -/
theorem richardsDiffusionIntegral_def (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u p v = ∫ x in Ω,
      κ i x (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) *
        ⟪TauCeti.W1p.gradient (p : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := by rfl

/-- Integrability of the pointwise integrand of `richardsDiffusionIntegral` under
`IsConductivityFamily`. -/
theorem integrable_richardsDiffusionIntegrand (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    Integrable (fun x ↦ κ i x (TauCeti.W1p.value u.1 x) *
      ⟪TauCeti.W1p.gradient p.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  integrable_weighted_inner
    (hκ.aestronglyMeasurable_comp i (Lp.aestronglyMeasurable (TauCeti.W1p.value u.1)))
    (fun x ↦ hκ.norm_apply_le i x (TauCeti.W1p.value u.1 x))
    (TauCeti.W1p.gradient p.1) (TauCeti.W1p.gradient v.1)

/-- Symmetry $a_i(p, v; u) = a_i(v, p; u)$ of `richardsDiffusionIntegral`. -/
theorem richardsDiffusionIntegral_symm (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u p v = richardsDiffusionIntegral κ Ω i u v p := by
  simp only [richardsDiffusionIntegral_def, real_inner_comm]

/-- Right zero evaluation of `richardsDiffusionIntegral`. -/
@[simp, grind =]
theorem richardsDiffusionIntegral_zero_right (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u p 0 = 0 := by
  have h0 : TauCeti.W1p.gradient
      (0 : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  rw [richardsDiffusionIntegral_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)] with x hx
  change κ i x (TauCeti.W1p.value u.1 x) *
    ⟪TauCeti.W1p.gradient p.1 x, TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) x⟫_ℝ = 0
  rw [h0, hx, Pi.zero_apply, inner_zero_right, mul_zero]

/-- Left zero evaluation of `richardsDiffusionIntegral`. -/
@[simp, grind =]
theorem richardsDiffusionIntegral_zero_left (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u v : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u 0 v = 0 := by
  rw [richardsDiffusionIntegral_symm, richardsDiffusionIntegral_zero_right]

private def richardsGradientL {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    RichardsSpace Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  TauCeti.W1p.gradientL.comp
    (TauCeti.w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2).toSubmodule.subtypeL

/-- Bundled continuous bilinear diffusion form $a_i(\cdot, \cdot; u)$ on `RichardsSpace Ω` for
continuum $i$ at frozen state $u \in V$. -/
def richardsDiffusionForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u : RichardsSpace Ω) :
    RichardsSpace Ω →L[ℝ] RichardsSpace Ω →L[ℝ] ℝ :=
  (weightedInnerL2Form (fun x ↦ κ i x (TauCeti.W1p.value u.1 x))
    (hκ.aestronglyMeasurable_comp i (Lp.aestronglyMeasurable (TauCeti.W1p.value u.1)))
    κ_max (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2))
    (fun x ↦ hκ.norm_apply_le i x (TauCeti.W1p.value u.1 x))).bilinearComp
      richardsGradientL richardsGradientL

/-- Evaluation of `richardsDiffusionForm` as `richardsDiffusionIntegral`. -/
@[simp, grind =]
theorem richardsDiffusionForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    richardsDiffusionForm hκ Ω i u p v = richardsDiffusionIntegral κ Ω i u p v := by
  delta richardsDiffusionForm richardsGradientL; simp [richardsDiffusionIntegral_def]

/-- Symmetry $a_i(p, v; u) = a_i(v, p; u)$ of `richardsDiffusionForm`. -/
theorem richardsDiffusionForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    richardsDiffusionForm hκ Ω i u p v = richardsDiffusionForm hκ Ω i u v p := by
  simp [richardsDiffusionIntegral_symm]

/-- Gradient Cauchy--Schwarz upper bound for `richardsDiffusionForm`. -/
theorem abs_richardsDiffusionForm_le (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    |richardsDiffusionForm hκ Ω i u p v| ≤
      κ_max * ‖TauCeti.W1p.gradient (p : TauCeti.W1p volume Ω 2)‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
  rw [richardsDiffusionForm_apply, richardsDiffusionIntegral_def, ← Real.norm_eq_abs]
  exact norm_integral_weighted_inner_le
    (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2))
    (fun x ↦ hκ.norm_apply_le i x (TauCeti.W1p.value u.1 x))
    (TauCeti.W1p.gradient p.1) (TauCeti.W1p.gradient v.1)

/-- Signed upper bound
$a_i(p, v; u) \le \overline{\varkappa} \|\nabla p\|_{L^2(\Omega)} \|\nabla v\|_{L^2(\Omega)}$
for `richardsDiffusionForm`. -/
theorem richardsDiffusionForm_le (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p v : RichardsSpace Ω) :
    richardsDiffusionForm hκ Ω i u p v ≤
      κ_max * ‖TauCeti.W1p.gradient (p : TauCeti.W1p volume Ω 2)‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ :=
  (le_abs_self _).trans (abs_richardsDiffusionForm_le hκ Ω i u p v)

/-- Gradient coercivity $\underline{\varkappa} \|\nabla p\|_{L^2(\Omega)}^2 \le a_i(p, p; u)$
for `richardsDiffusionForm`. -/
theorem richardsDiffusionForm_self_ge (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p : RichardsSpace Ω) :
    κ_min * ‖TauCeti.W1p.gradient (p : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      richardsDiffusionForm hκ Ω i u p p := by
  rw [richardsDiffusionForm_apply, richardsDiffusionIntegral_def,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq p.1, ← integral_const_mul]
  refine integral_mono ((Lp.memLp (TauCeti.W1p.gradient p.1)).norm.integrable_sq.const_mul κ_min)
    (integrable_richardsDiffusionIntegrand hκ Ω i u p p) fun x ↦ ?_
  dsimp only; rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hκ.bounds i x (TauCeti.W1p.value u.1 x)).1 (sq_nonneg _)

/-- Unbundled nonlinear-parameterized mass-exchange integral for the $i$-th continuum. -/
def richardsExchangeIntegral
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u p : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) : ℝ :=
  ∑ l : Fin N, ∫ x in Ω,
    Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
      (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
      TauCeti.W1p.value v.1 x

/-- Definitional unfolding of `richardsExchangeIntegral`. -/
theorem richardsExchangeIntegral_def (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u p : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral Q Ω i u p v = ∑ l : Fin N, ∫ x in Ω,
      Q i l x (TauCeti.W1p.value ((u i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.value ((u l : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) *
        (TauCeti.W1p.value ((p i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x -
          TauCeti.W1p.value ((p l : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) *
        TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by rfl

/-- Right zero evaluation of `richardsExchangeIntegral`. -/
@[simp, grind =]
theorem richardsExchangeIntegral_zero_right
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p : MultiContinuumSpace N Ω) :
    richardsExchangeIntegral Q Ω i u p 0 = 0 := by
  have h0 : TauCeti.W1p.value
      (0 : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  rw [richardsExchangeIntegral_def]; refine Finset.sum_eq_zero fun l _ ↦ integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)] with x hx
  change Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
    (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
    TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x = 0
  rw [h0, hx, Pi.zero_apply, mul_zero]

/-- Left zero evaluation of `richardsExchangeIntegral`. -/
@[simp, grind =]
theorem richardsExchangeIntegral_zero_left
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral Q Ω i u 0 v = 0 := by simp [richardsExchangeIntegral_def]

/-- Integrability of each pairwise summand of `richardsExchangeIntegral` under
`IsExchangeFamily`. -/
theorem integrable_richardsExchangeIntegrand (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i l : Fin N) (u : MultiContinuumSpace N Ω)
    (f g : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) :
    Integrable
      (fun x ↦ Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) * f x * g x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  refine (integrable_weighted_inner
    (hQ.aestronglyMeasurable_comp i l (Lp.aestronglyMeasurable (TauCeti.W1p.value (u i).1))
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (u l).1)))
    (fun x ↦ hQ.norm_apply_le i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x))
    f g).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring

/-- Single-continuum decoupling: whenever `Fin N` is a subsingleton (in particular for $N = 1$),
the inter-continuum exchange integral vanishes identically. -/
theorem richardsExchangeIntegral_of_subsingleton [Subsingleton (Fin N)]
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u p : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral Q Ω i u p v = 0 := by
  rw [richardsExchangeIntegral_def]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  obtain rfl : l = i := Subsingleton.elim l i; simp

private def exchangeL2Form (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u : MultiContinuumSpace N Ω) :
    MultiContinuumL2 N Ω →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) →L[ℝ] ℝ :=
  let E := Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
  let projL (k : Fin N) : MultiContinuumL2 N Ω →L[ℝ] E :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ E) k
  ∑ l : Fin N, (weightedInnerL2Form
    (fun x ↦ Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x))
    (hQ.aestronglyMeasurable_comp i l (Lp.aestronglyMeasurable (TauCeti.W1p.value (u i).1))
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (u l).1)))
    β_max (hQ.pos.le.trans ((hQ.bounds i i 0 0 0).1.trans (hQ.bounds i i 0 0 0).2))
    (fun x ↦ hQ.norm_apply_le i l x (TauCeti.W1p.value (u i).1 x)
      (TauCeti.W1p.value (u l).1 x))).bilinearComp (projL i - projL l) (ContinuousLinearMap.id ℝ E)

/-- Bundled continuous bilinear mass-exchange form $q_i(\cdot, \cdot; \mathbf{u})$ from
`MultiContinuumSpace N Ω` and `RichardsSpace Ω` to `ℝ` at frozen state $\mathbf{u}$. -/
def richardsExchangeForm (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u : MultiContinuumSpace N Ω) :
    MultiContinuumSpace N Ω →L[ℝ] RichardsSpace Ω →L[ℝ] ℝ :=
  (exchangeL2Form hQ Ω i u).bilinearComp (multiContinuumValueL N Ω) TauCeti.W1p0.valueL

/-- Evaluation of `richardsExchangeForm` as `richardsExchangeIntegral`. -/
@[simp, grind =]
theorem richardsExchangeForm_apply (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u p : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) :
    richardsExchangeForm hQ Ω i u p v = richardsExchangeIntegral Q Ω i u p v := by
  delta richardsExchangeForm exchangeL2Form
  rw [ContinuousLinearMap.bilinearComp_apply, richardsExchangeIntegral_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    weightedInnerL2Form_apply, sub_apply, PiLp.proj_apply, ContinuousLinearMap.id_apply,
    multiContinuumValueL_apply, TauCeti.W1p0.valueL_apply]
  refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (p i).1) (TauCeti.W1p.value (p l).1)] with x hx
  rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Single-continuum decoupling for the bundled mass-exchange form `richardsExchangeForm`. -/
theorem richardsExchangeForm_of_subsingleton [Subsingleton (Fin N)]
    (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u : MultiContinuumSpace N Ω) :
    richardsExchangeForm hQ Ω i u = 0 := by
  ext p v; simp [richardsExchangeIntegral_of_subsingleton]

/-- Summed global coupled multi-continuum bilinear form
$a_Q(\mathbf{p}, \mathbf{v}; \mathbf{u}) = \sum_{i=1}^N (a_i + q_i)$
on `MultiContinuumSpace N Ω` at frozen state $\mathbf{u} \in \mathbf{V}$. -/
def coupledRichardsForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : MultiContinuumSpace N Ω) :
    MultiContinuumSpace N Ω →L[ℝ] MultiContinuumSpace N Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun p ↦
        { toFun := fun v ↦ ∑ i : Fin N,
            (richardsDiffusionForm hκ Ω i (u i) (p i) (v i) + richardsExchangeForm hQ Ω i u p (v i))
          map_add' := fun v₁ v₂ ↦ (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
            (congrArg₂ (· + ·) (map_add (richardsDiffusionForm hκ Ω i (u i) (p i)) (v₁ i) (v₂ i))
              (map_add (richardsExchangeForm hQ Ω i u p) (v₁ i) (v₂ i))).trans
              (add_add_add_comm _ _ _ _)).trans Finset.sum_add_distrib
          map_smul' := fun c v ↦ (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
            (congrArg₂ (· + ·) (map_smul (richardsDiffusionForm hκ Ω i (u i) (p i)) c (v i))
              (map_smul (richardsExchangeForm hQ Ω i u p) c (v i))).trans
              (mul_add c _ _).symm).trans (Finset.mul_sum Finset.univ _ c).symm }
       map_add' := fun p₁ p₂ ↦ LinearMap.ext fun v ↦
         (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
           (congrArg₂ (· + ·) ((richardsDiffusionForm hκ Ω i (u i)).map_add₂ (p₁ i) (p₂ i) (v i))
             ((richardsExchangeForm hQ Ω i u).map_add₂ p₁ p₂ (v i))).trans
             (add_add_add_comm _ _ _ _)).trans Finset.sum_add_distrib
       map_smul' := fun c p ↦ LinearMap.ext fun v ↦
         (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
           (congrArg₂ (· + ·) ((richardsDiffusionForm hκ Ω i (u i)).map_smul₂ c (p i) (v i))
             ((richardsExchangeForm hQ Ω i u).map_smul₂ c p (v i))).trans
             (mul_add c _ _).symm).trans (Finset.mul_sum Finset.univ _ c).symm } :
      MultiContinuumSpace N Ω →ₗ[ℝ] MultiContinuumSpace N Ω →ₗ[ℝ] ℝ)
    (∑ i : Fin N, (‖richardsDiffusionForm hκ Ω i (u i)‖ + ‖richardsExchangeForm hQ Ω i u‖))
    fun p v ↦ (norm_sum_le Finset.univ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (norm_add_le _ _).trans <| ((add_le_add
        (((richardsDiffusionForm hκ Ω i (u i)).le_opNorm₂ (p i) (v i)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le p i) (norm_nonneg _))
            (PiLp.norm_apply_le v i) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg p))))
        (((richardsExchangeForm hQ Ω i u).le_opNorm₂ p (v i)).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i)
            (mul_nonneg (norm_nonneg _) (norm_nonneg p))))).trans_eq
        ((add_mul _ _ ‖v‖).symm.trans (congrArg (· * ‖v‖) (add_mul _ _ ‖p‖).symm)))).trans_eq
      ((Finset.sum_mul Finset.univ _ ‖v‖).symm.trans
        (congrArg (· * ‖v‖) (Finset.sum_mul Finset.univ _ ‖p‖).symm))

/-- Evaluation of `coupledRichardsForm` as the continuum sum of `richardsDiffusionForm` and
`richardsExchangeForm`. -/
theorem coupledRichardsForm_apply_eq_sum_forms
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p v : MultiContinuumSpace N Ω) :
    coupledRichardsForm hκ hQ Ω u p v = ∑ i : Fin N,
      (richardsDiffusionForm hκ Ω i (u i) (p i) (v i) + richardsExchangeForm hQ Ω i u p (v i)) := by
  rfl

/-- Evaluation of `coupledRichardsForm` as the continuum sum of diffusion and exchange integrals. -/
@[simp, grind =]
theorem coupledRichardsForm_apply
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p v : MultiContinuumSpace N Ω) :
    coupledRichardsForm hκ hQ Ω u p v = ∑ i : Fin N,
      (richardsDiffusionIntegral κ Ω i (u i) (p i) (v i) +
        richardsExchangeIntegral Q Ω i u p (v i)) := by
  rw [coupledRichardsForm_apply_eq_sum_forms]; simp

/-- Symmetric pairwise difference identity for `richardsExchangeForm` under
`IsSymmetricExchange Q`. -/
theorem sum_richardsExchangeForm_eq_half_sum
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p v : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, richardsExchangeForm hQ Ω i u p (v i) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        Q i l x (TauCeti.W1p.value ((u i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x)
            (TauCeti.W1p.value ((u l : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) *
          (TauCeti.W1p.value ((p i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x -
            TauCeti.W1p.value ((p l : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) *
          (TauCeti.W1p.value ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x -
            TauCeti.W1p.value ((v l : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) := by
  have hQ_s := isSymmetricExchange_iff.mp hQ_symm
  let val (w : MultiContinuumSpace N Ω) (i : Fin N) :
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    TauCeti.W1p.value (w i).1
  let term (i l : Fin N) : ℝ :=
    ∫ x in Ω, Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v i x
  have hterm_int (i l z : Fin N) :
      Integrable (fun x ↦ Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v z x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u (val p i) (val v z)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u (val p l) (val v z))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, val]; ring)
  have hlhs : ∑ i : Fin N, richardsExchangeForm hQ Ω i u p (v i) =
      ∑ i : Fin N, ∑ l : Fin N, term i l :=
    Finset.sum_congr rfl fun i _ ↦ by rw [richardsExchangeForm_apply, richardsExchangeIntegral_def]
  have hswap : ∑ i : Fin N, ∑ l : Fin N, term i l = ∑ i : Fin N, ∑ l : Fin N,
      ∫ x in Ω, Q i l x (val u i x) (val u l x) * (val p l x - val p i x) * val v l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hQ_s l i x (val u l x) (val u i x)]
  have hdouble : 2 * (∑ i : Fin N, ∑ l : Fin N, term i l) = ∑ i : Fin N, ∑ l : Fin N,
      ∫ x in Ω, Q i l x (val u i x) (val u l x) * (val p i x - val p l x) *
        (val v i x - val v l x) := by
    rw [two_mul]; nth_rewrite 2 [hswap]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hneg : (∫ x in Ω, Q i l x (val u i x) (val u l x) * (val p l x - val p i x) * val v l x) =
        -∫ x in Ω, Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v l x := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [hneg, ← sub_eq_add_neg, ← integral_sub (hterm_int i l i) (hterm_int i l l)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hlhs]; linarith [hdouble]

/-- Under `IsSymmetricExchange Q`, the global coupled form `coupledRichardsForm` is symmetric. -/
theorem coupledRichardsForm_symm
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p v : MultiContinuumSpace N Ω) :
    coupledRichardsForm hκ hQ Ω u p v = coupledRichardsForm hκ hQ Ω u v p := by
  have h1 := sum_richardsExchangeForm_eq_half_sum hQ hQ_symm Ω u p v
  have h2 := sum_richardsExchangeForm_eq_half_sum hQ hQ_symm Ω u v p
  simp only [richardsExchangeForm_apply] at h1 h2
  rw [coupledRichardsForm_apply, coupledRichardsForm_apply,
    Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ richardsDiffusionIntegral_symm κ Ω i (u i) (p i) (v i)
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Under `IsSymmetricExchange Q`, the total mass-exchange self-pairing is nonnegative. -/
theorem sum_richardsExchangeForm_self_nonneg
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p : MultiContinuumSpace N Ω) :
    0 ≤ ∑ i : Fin N, richardsExchangeForm hQ Ω i u p (p i) := by
  rw [sum_richardsExchangeForm_eq_half_sum hQ hQ_symm Ω u p p]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
    integral_nonneg fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [mul_assoc]
  exact mul_nonneg (hQ.pos.le.trans (hQ.bounds i l x _ _).1) (mul_self_nonneg _)

/-- Under `IsSymmetricExchange Q`, `coupledRichardsForm` dominates
$\underline{\varkappa} \|\nabla \mathbf{p}\|_{\mathbb{L}^2(\Omega)}^2$. -/
theorem coupledRichardsForm_self_ge_gradNormSq
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p : MultiContinuumSpace N Ω) :
    κ_min * multiContinuumGradNormSq p ≤ coupledRichardsForm hκ hQ Ω u p p := by
  rw [coupledRichardsForm_apply, Finset.sum_add_distrib, multiContinuumGradNormSq_def,
    Finset.mul_sum]
  have hdiff : ∑ i : Fin N, κ_min * ‖TauCeti.W1p.gradient (p i).1‖ ^ 2 ≤
      ∑ i : Fin N, richardsDiffusionIntegral κ Ω i (u i) (p i) (p i) :=
    Finset.sum_le_sum fun i _ ↦ by simpa using richardsDiffusionForm_self_ge hκ Ω i (u i) (p i)
  have hexch : 0 ≤ ∑ i : Fin N, richardsExchangeIntegral Q Ω i u p (p i) := by
    simpa using sum_richardsExchangeForm_self_nonneg hQ hQ_symm Ω u p
  linarith

/-- Coercivity of `coupledRichardsForm` on slab-contained domains under `IsSymmetricExchange Q`. -/
theorem isCoercive_coupledRichardsForm_of_subset_slab
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : Fin d} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r ∈ Icc a b)
    (u : MultiContinuumSpace N Ω) : IsCoercive (coupledRichardsForm hκ hQ Ω u) := by
  have hden : 0 < (b - a) ^ 2 + 1 := by positivity
  refine ⟨κ_min / ((b - a) ^ 2 + 1), div_pos hκ.pos hden, fun p ↦ ?_⟩
  have hpoinc := norm_multiContinuumValueL_sq_le_of_subset_slab hab hΩ p
  have hnorm := norm_multiContinuumSpace_sq p
  have hgrad := coupledRichardsForm_self_ge_gradNormSq hκ hQ hQ_symm Ω u p
  have hle : κ_min / ((b - a) ^ 2 + 1) * ‖p‖ * ‖p‖ ≤ κ_min * multiContinuumGradNormSq p := by
    rw [show κ_min / ((b - a) ^ 2 + 1) * ‖p‖ * ‖p‖ = (κ_min * ‖p‖ ^ 2) / ((b - a) ^ 2 + 1) by ring,
      div_le_iff₀ hden, hnorm]
    nlinarith [hκ.pos, hpoinc]
  exact hle.trans hgrad

/-- Coercivity of `coupledRichardsForm` on bounded open domains ($d > 0$) under
`IsSymmetricExchange Q`. -/
theorem isCoercive_coupledRichardsForm
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : MultiContinuumSpace N Ω) : IsCoercive (coupledRichardsForm hκ hQ Ω u) := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 0
  let r0 : Fin d := ⟨0, hd⟩
  have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r0 ∈ Icc (-R) R := fun x hx ↦ by
    have hxR : ‖x r0‖ ≤ R := (PiLp.norm_apply_le x r0).trans
      (by simpa [dist_zero_right] using (Metric.mem_ball.mp (hball hx)).le)
    rw [Real.norm_eq_abs] at hxR; exact abs_le.mp hxR
  exact isCoercive_coupledRichardsForm_of_subset_slab hκ hQ hQ_symm (by linarith) hslab u

private theorem pointwise_exchange_self_ge {q : Fin N → Fin N → ℝ}
    (hβ_min : 0 < β_min) (hq : ∀ i l, β_min ≤ q i l ∧ q i l ≤ β_max)
    (hN : 1 ≤ N) (a : Fin N → ℝ) :
    -((N : ℝ) - 1) * (β_max - β_min) / 2 * ∑ i : Fin N, a i ^ 2 ≤
      ∑ i : Fin N, ∑ l : Fin N, q i l * (a i - a l) * a i := by
  have hpair (i l : Fin N) :
      (if i = l then 0 else -((β_max - β_min) / 2) * (a i ^ 2 + a l ^ 2)) ≤
        q i l * (a i - a l) * a i + q l i * (a l - a i) * a l := by
    split_ifs with hil
    · subst hil; ring_nf; exact le_rfl
    · have h_id : q i l * (a i - a l) * a i + q l i * (a l - a i) * a l =
          ((q i l + q l i) / 2) * (a i - a l) ^ 2 +
            ((q i l - q l i) / 2) * (a i ^ 2 - a l ^ 2) := by ring
      have hpos : 0 ≤ ((q i l + q l i) / 2) * (a i - a l) ^ 2 :=
        mul_nonneg (by linarith [(hq i l).1, (hq l i).1, hβ_min]) (sq_nonneg _)
      have hhalf : |(q i l - q l i) / 2| ≤ (β_max - β_min) / 2 := by
        have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg zero_le_two
        have hd : |q i l - q l i| ≤ β_max - β_min :=
          abs_le.mpr ⟨by linarith [(hq i l).1, (hq l i).2], by linarith [(hq i l).2, (hq l i).1]⟩
        rw [abs_div, h2]; linarith
      have habs_a : |a i ^ 2 - a l ^ 2| ≤ a i ^ 2 + a l ^ 2 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
      have hprod : |((q i l - q l i) / 2) * (a i ^ 2 - a l ^ 2)| ≤
          ((β_max - β_min) / 2) * (a i ^ 2 + a l ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hhalf habs_a (abs_nonneg _) (by linarith [(hq i l).1, (hq i l).2])
      rw [h_id]; linarith [(abs_le.mp hprod).1]
  have hsum2 : 2 * (∑ i : Fin N, ∑ l : Fin N, q i l * (a i - a l) * a i) =
      ∑ i : Fin N, ∑ l : Fin N, (q i l * (a i - a l) * a i + q l i * (a l - a i) * a l) := by
    rw [two_mul, congrArg (_ + ·) Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
  have hcard (i : Fin N) : ∑ l : Fin N, (if i = l then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
    have hfilter : (Finset.univ.filter fun l : Fin N ↦ i ≠ l) = Finset.univ.erase i := by
      ext l; simp [ne_comm]
    rw [show (∑ l : Fin N, (if i = l then (0 : ℝ) else 1)) =
      ∑ _l ∈ Finset.univ.filter (fun l : Fin N ↦ i ≠ l), (1 : ℝ) by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun l _ ↦ by by_cases h : i = l <;> simp [h]]
    simp [hfilter, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hN]
  have hsplit (i l : Fin N) :
      (if i = l then (0 : ℝ) else -((β_max - β_min) / 2) * (a i ^ 2 + a l ^ 2)) =
        -((β_max - β_min) / 2) * ((if i = l then 0 else 1) * a i ^ 2 +
          (if l = i then 0 else 1) * a l ^ 2) := by
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil, Ne.symm hil]
  have hleft : ∑ i : Fin N, ∑ l : Fin N,
      (-((β_max - β_min) / 2) * ((if i = l then (0 : ℝ) else 1) * a i ^ 2)) =
        -((β_max - β_min) / 2) * (((N : ℝ) - 1) * ∑ i : Fin N, a i ^ 2) := by
    simp_rw [← Finset.mul_sum]; congr 1
    calc ∑ i : Fin N, ∑ l : Fin N, (if i = l then (0 : ℝ) else 1) * a i ^ 2
        = ∑ i : Fin N, (∑ l : Fin N, (if i = l then (0 : ℝ) else 1)) * a i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ((N : ℝ) - 1) * ∑ i : Fin N, a i ^ 2 := by simp_rw [hcard, ← Finset.mul_sum]
  have hcount : ∑ i : Fin N, ∑ l : Fin N,
      (if i = l then (0 : ℝ) else -((β_max - β_min) / 2) * (a i ^ 2 + a l ^ 2)) =
        -((N : ℝ) - 1) * (β_max - β_min) * ∑ i : Fin N, a i ^ 2 := by
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    rw [hleft, Finset.sum_comm (f := fun i l ↦ -((β_max - β_min) / 2) * _), hleft]; ring
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hpair i l
  linarith [hsum2, hcount, hle]

/-- General asymmetric mass-exchange lower bound (without assuming `IsSymmetricExchange Q`):
for $1 \le N$,
$$
-\frac{(N - 1)(\overline{\beta} - \underline{\beta})}{2} \|\mathbf{p}\|_{[L^2(\Omega)]^N}^2
  \le \sum_{i=1}^N q_i(\mathbf{p}, p_i; \mathbf{u}).
$$ -/
theorem sum_richardsExchangeForm_self_ge
    (hQ : IsExchangeFamily Q β_min β_max) (hN : 1 ≤ N)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p : MultiContinuumSpace N Ω) :
    -(((N : ℝ) - 1) * (β_max - β_min) / 2) * ‖multiContinuumValueL N Ω p‖ ^ 2 ≤
      ∑ i : Fin N, richardsExchangeForm hQ Ω i u p (p i) := by
  let val (w : MultiContinuumSpace N Ω) (i : Fin N) :
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    TauCeti.W1p.value (w i).1
  have hint_pair (i l : Fin N) :
      Integrable (fun x ↦ Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val p i x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u (val p i) (val p i)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u (val p l) (val p i))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, val]; ring)
  have hsum_int :
      ∑ i : Fin N, richardsExchangeForm hQ Ω i u p (p i) =
        ∫ x in Ω, ∑ i : Fin N, ∑ l : Fin N,
          Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val p i x := by
    simp only [richardsExchangeForm_apply, richardsExchangeIntegral_def]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hint_pair i l]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun l _ ↦ hint_pair i l).symm
  have hnorm_int :
      ‖multiContinuumValueL N Ω p‖ ^ 2 = ∫ x in Ω, ∑ i : Fin N, (val p i x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      integral_finsetSum _ fun i _ ↦ (Lp.memLp (val p i)).integrable_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [multiContinuumValueL_apply]
    exact (TauCeti.W1p.integral_value_sq_eq_norm_value_sq (p i).1).symm
  rw [hsum_int, hnorm_int, ← integral_const_mul]
  refine integral_mono
    ((integrable_finsetSum _ fun i _ ↦ (Lp.memLp (val p i)).integrable_sq).const_mul _)
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hint_pair i l)
    fun x ↦ ?_
  dsimp only
  linarith [pointwise_exchange_self_ge hQ.pos
    (fun i l ↦ hQ.bounds i l x (val u i x) (val u l x)) hN (fun i ↦ val p i x)]

/-- General asymmetric Gårding lower bound for `coupledRichardsForm` (without assuming
`IsSymmetricExchange Q`): for $1 \le N$,
$$
\underline{\varkappa} \|\nabla \mathbf{p}\|_{\mathbb{L}^2(\Omega)}^2
  - \frac{(N - 1)(\overline{\beta} - \underline{\beta})}{2} \|\mathbf{p}\|_{[L^2(\Omega)]^N}^2
  \le a_Q(\mathbf{p}, \mathbf{p}; \mathbf{u}).
$$ -/
theorem coupledRichardsForm_garding
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hN : 1 ≤ N) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p : MultiContinuumSpace N Ω) :
    κ_min * multiContinuumGradNormSq p -
        (((N : ℝ) - 1) * (β_max - β_min) / 2) * ‖multiContinuumValueL N Ω p‖ ^ 2 ≤
      coupledRichardsForm hκ hQ Ω u p p := by
  rw [coupledRichardsForm_apply, Finset.sum_add_distrib, multiContinuumGradNormSq_def,
    Finset.mul_sum]
  have hdiff : ∑ i : Fin N, κ_min * ‖TauCeti.W1p.gradient (p i).1‖ ^ 2 ≤
      ∑ i : Fin N, richardsDiffusionIntegral κ Ω i (u i) (p i) (p i) :=
    Finset.sum_le_sum fun i _ ↦ by simpa using richardsDiffusionForm_self_ge hκ Ω i (u i) (p i)
  have hexch : -(((N : ℝ) - 1) * (β_max - β_min) / 2) * ‖multiContinuumValueL N Ω p‖ ^ 2 ≤
      ∑ i : Fin N, richardsExchangeIntegral Q Ω i u p (p i) := by
    simpa using sum_richardsExchangeForm_self_ge hQ hN Ω u p
  linarith

end BilinearForms

section DualContinuumAsymmetry

variable {d : ℕ}

/-- Exact skew-symmetry defect formula for `coupledRichardsForm` in the dual-continuum case
$N = 2$. -/
theorem coupledRichardsForm_sub_flip_fin_two
    {κ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u p v : MultiContinuumSpace 2 Ω) :
    coupledRichardsForm hκ hQ Ω u p v - coupledRichardsForm hκ hQ Ω u v p = ∫ x in Ω,
      (Q 0 1 x (TauCeti.W1p.value ((u 0 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.value ((u 1 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) -
        Q 1 0 x (TauCeti.W1p.value ((u 1 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.value ((u 0 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x)) *
      (TauCeti.W1p.value ((p 0 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value ((v 1 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x -
        TauCeti.W1p.value ((p 1 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value ((v 0 : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x) := by
  let val (w : MultiContinuumSpace 2 Ω) (i : Fin 2) :
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    TauCeti.W1p.value (w i).1
  have hexch_sub : coupledRichardsForm hκ hQ Ω u p v - coupledRichardsForm hκ hQ Ω u v p =
      (richardsExchangeIntegral Q Ω 0 u p (v 0) + richardsExchangeIntegral Q Ω 1 u p (v 1)) -
        (richardsExchangeIntegral Q Ω 0 u v (p 0) + richardsExchangeIntegral Q Ω 1 u v (p 1)) := by
    rw [coupledRichardsForm_apply, coupledRichardsForm_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      richardsDiffusionIntegral_symm κ Ω 0 (u 0) (p 0) (v 0),
      richardsDiffusionIntegral_symm κ Ω 1 (u 1) (p 1) (v 1)]; ring
  rw [hexch_sub]
  simp only [richardsExchangeIntegral_def, Fin.sum_univ_two, sub_self, mul_zero, zero_mul,
    integral_zero, zero_add, add_zero]
  have hint (i l : Fin 2) (a b : MultiContinuumSpace 2 Ω) :
      Integrable (fun x ↦ Q i l x (val u i x) (val u l x) * (val a i x - val a l x) * val b i x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u (val a i) (val b i)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u (val a l) (val b i))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, val]; ring)
  have hadd_pv : Integrable (fun x ↦
      Q 0 1 x (val u 0 x) (val u 1 x) * (val p 0 x - val p 1 x) * val v 0 x +
        Q 1 0 x (val u 1 x) (val u 0 x) * (val p 1 x - val p 0 x) * val v 1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    (hint 0 1 p v).add (hint 1 0 p v)
  have hadd_vp : Integrable (fun x ↦
      Q 0 1 x (val u 0 x) (val u 1 x) * (val v 0 x - val v 1 x) * val p 0 x +
        Q 1 0 x (val u 1 x) (val u 0 x) * (val v 1 x - val v 0 x) * val p 1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    (hint 0 1 v p).add (hint 1 0 v p)
  rw [← integral_add (hint 0 1 p v) (hint 1 0 p v),
    ← integral_add (hint 0 1 v p) (hint 1 0 v p), ← integral_sub hadd_pv hadd_vp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [val]; ring)

end DualContinuumAsymmetry

end Papers.arxiv_2205_11294
