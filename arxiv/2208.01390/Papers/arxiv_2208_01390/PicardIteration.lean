module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.Preconditioner
public import Papers.arxiv_2208_01390.ManufacturedSolutions

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Picard Linearization and Joint 2D Domain Non-Vacuity Witness

This module formalizes Section 6's discrete Picard fixed-point linearization
(`\eqref{eq:weakhpiacrd}`--`\eqref{eq:updatehp}`, `ROF20211230.tex`, lines 711--742) together with
its uniform Babuška--Brezzi well-posedness and exact/inexact preconditioner bounds, as well as a
joint 2D non-vacuity witness on `unitSquareMesh`.

## Main declarations

* `Papers.arxiv_2208_01390.PicardWeightedSpace`,
  `Papers.arxiv_2208_01390.SolvesDiscretePicardStep`,
  `Papers.arxiv_2208_01390.SolvesDiscretePicardResidual`,
  `Papers.arxiv_2208_01390.solvesDiscretePicardStep_update_iff`,
  `Papers.arxiv_2208_01390.existsUnique_solvesDiscretePicardResidual`,
  `Papers.arxiv_2208_01390.existsUnique_solvesDiscretePicardStep`, and the Picard transfers
  `condNumber_picardExactPrecond_bounds`, `picardExactPrecond_minres_exists_delta`,
  `picardExactPrecond_minres_chebyshev`, `condNumber_picardInexactPrecond_bounds`,
  `picardInexactPrecond_minres_exists_delta`, and `picardInexactPrecond_minres_chebyshev`.
* `Papers.arxiv_2208_01390.unitSquare_joint_domain_witness`: joint verification of mesh,
  discrete ROF, Newton, Picard, exact (`κ ≤ 44`), and concrete inexact (`S_tilde = 2 S⁻¹`)
  preconditioner hypotheses and bounds on `(0, 1)^2`.

## Source correspondence

* Section 6 (`\label{sec:num}`, `ROF20211230.tex`, lines 711--742):
  * `\eqref{eq:weakhpiacrd}`--`\eqref{eq:updatehp}`: `SolvesDiscretePicardStep`,
    `SolvesDiscretePicardResidual`, `discretePicardSaddleForm`,
    `solvesDiscretePicardStep_update_iff`, `solvesDiscretePicardResidual_iff`,
    `existsUnique_solvesDiscretePicardResidual`, `existsUnique_solvesDiscretePicardStep`.
  * Well-posedness and preconditioner transfer (`picardEllipticWeight`):
    `PicardWeightedSpace`, `picardSaddleEquiv`, `picardExactPrecond`, `picardExactPrecondOp`,
    `condNumber_picardExactPrecond_bounds`, `picardExactPrecond_minres_exists_delta`,
    `picardExactPrecond_minres_chebyshev`, `condNumber_picardInexactPrecond_bounds`,
    `picardInexactPrecond_minres_exists_delta`, `picardInexactPrecond_minres_chebyshev`.

## Formalization Notes

None for the Picard transfer statements themselves; see `MinresCounterexample.lean` and
`README.md#formalization-notes` regarding the exponent `m` vs. `⌊m / 2⌋` for `δ = (κ - 1) / (κ + 1)`
in Theorems 5.2
and 5.3.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section DiscretePicard

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}

local notation "ΩSet" => (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "μΩ" => volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "VecSub" => piecewiseConstVecSubspace Ω mesh
local notation "P1Sub" => lagrangeP1Subspace Ω mesh
local notation "MultSub" => multiplierFESubspace Ω mesh
local notation "picW" => picardEllipticWeight
local notation "WDisc" => WeightedDiscreteSpace
local notation "WPot" => WeightedPotentialSpace

private lemma w1p_val_add (u v : P1Sub) :
    TauCeti.W1p.value (u + v).1 = TauCeti.W1p.value u.1 + TauCeti.W1p.value v.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_add _ u.1 v.1

private lemma w1p_val_smul (c : ℝ) (u : P1Sub) :
    TauCeti.W1p.value (c • u).1 = c • TauCeti.W1p.value u.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_smul _ c u.1

private lemma w1p_grad_add (u v : P1Sub) :
    TauCeti.W1p.gradient (u + v).1 = TauCeti.W1p.gradient u.1 + TauCeti.W1p.gradient v.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_add _ u.1 v.1

private lemma w1p_grad_smul (c : ℝ) (u : P1Sub) :
    TauCeti.W1p.gradient (c • u).1 = c • TauCeti.W1p.gradient u.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_smul _ c u.1

/-- Picard-weighted discrete saddle-point space $X_r$ associated with $\widehat{H}(\mathbf{r})$. -/
abbrev PicardWeightedSpace [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (r : VecSub) : Type := WDisc (picW hmesh hβ r) hα

/-- Direct discrete Picard fixed-point system `\eqref{eq:weakhpiacrd}`
(`ROF20211230.tex`, lines 716--721) solving for $x_h^{n+1} = (\mathbf{p}_h^{n+1}, u_h^{n+1},
\boldsymbol{\lambda}_h^{n+1})$ from iterate $x_h^n$. -/
def SolvesDiscretePicardStep {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n x_next : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : Prop :=
  (∀ q_h : piecewiseConstVecSubspace Ω mesh,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (x_n.1.1 x)) • x_next.1.1 x, q_h.1 x⟫_ℝ) -
        ⟪x_next.2.2.1, q_h.1⟫_ℝ = 0) ∧
    (∀ v_h : lagrangeP1Subspace Ω mesh,
      ⟪TauCeti.W1p.value x_next.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪x_next.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ -
        ⟪f, TauCeti.W1p.value v_h.1⟫_ℝ = 0) ∧
    (∀ mu_h : multiplierFESubspace Ω mesh,
      -⟪x_next.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient x_next.2.1.1, mu_h.1⟫_ℝ = 0)

/-- Residual discrete Picard linear system `\eqref{eq:weakhpicardres}`
(`ROF20211230.tex`, lines 726--732) solving for the increment $\delta x_h^n$. -/
def SolvesDiscretePicardResidual {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : Prop :=
  (∀ q_h : piecewiseConstVecSubspace Ω mesh,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (x_n.1.1 x)) • dx_n.1.1 x, q_h.1 x⟫_ℝ) -
        ⟪dx_n.2.2.1, q_h.1⟫_ℝ =
      discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 q_h) ∧
    (∀ v_h : lagrangeP1Subspace Ω mesh,
      ⟪TauCeti.W1p.value dx_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪dx_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
      discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 v_h) ∧
    (∀ mu_h : multiplierFESubspace Ω mesh,
      -⟪dx_n.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient dx_n.2.1.1, mu_h.1⟫_ℝ =
      discreteResidualLam Ω mesh x_n.1 x_n.2.1 mu_h)

/-- Picard saddle-point bilinear form on $X_h = \mathbf{V}_h \times U_h \times \mathbf{W}_h$. -/
noncomputable def discretePicardSaddleForm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪(α * picardScalar β (r.1 x)) • x_h.1.1 x, y_h.1.1 x⟫_ℝ) -
    ⟪x_h.2.2.1, y_h.1.1⟫_ℝ +
    ⟪TauCeti.W1p.value x_h.2.1.1, TauCeti.W1p.value y_h.2.1.1⟫_ℝ +
    ⟪x_h.2.2.1, TauCeti.W1p.gradient y_h.2.1.1⟫_ℝ -
    ⟪x_h.1.1, y_h.2.2.1⟫_ℝ +
    ⟪TauCeti.W1p.gradient x_h.2.1.1, y_h.2.2.1⟫_ℝ

/-- Definitional formula for `discretePicardSaddleForm`. -/
theorem discretePicardSaddleForm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discretePicardSaddleForm Ω mesh α β r x_h y_h =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (r.1 x)) • x_h.1.1 x, y_h.1.1 x⟫_ℝ) -
        ⟪x_h.2.2.1, y_h.1.1⟫_ℝ +
        ⟪TauCeti.W1p.value x_h.2.1.1, TauCeti.W1p.value y_h.2.1.1⟫_ℝ +
        ⟪x_h.2.2.1, TauCeti.W1p.gradient y_h.2.1.1⟫_ℝ -
        ⟪x_h.1.1, y_h.2.2.1⟫_ℝ +
        ⟪TauCeti.W1p.gradient x_h.2.1.1, y_h.2.2.1⟫_ℝ := by rfl

/-- Symmetry of `discretePicardSaddleForm`. -/
theorem discretePicardSaddleForm_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discretePicardSaddleForm Ω mesh α β r x_h y_h =
      discretePicardSaddleForm Ω mesh α β r y_h x_h := by
  dsimp only [discretePicardSaddleForm]
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (r.1 x)) • x_h.1.1 x, y_h.1.1 x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (r.1 x)) • y_h.1.1 x, x_h.1.1 x⟫_ℝ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (x_h.1.1 x)]
  linarith only [hint, real_inner_comm y_h.1.1 x_h.2.2.1,
    real_inner_comm (TauCeti.W1p.value y_h.2.1.1) (TauCeti.W1p.value x_h.2.1.1),
    real_inner_comm (TauCeti.W1p.gradient y_h.2.1.1) x_h.2.2.1,
    real_inner_comm y_h.2.2.1 x_h.1.1,
    real_inner_comm y_h.2.2.1 (TauCeti.W1p.gradient x_h.2.1.1)]

private lemma memLp_picard_flux (α : ℝ) {β : ℝ} (hβ : 0 < β) (r g : VecSub) :
    MemLp (fun x ↦ (α * picardScalar β (r.1 x)) • g.1 x) 2 μΩ := by
  have hsc : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ α * picardScalar β v :=
    continuous_const.mul
      (((lipschitzWith_regNorm hβ.le).continuous.inv₀ (regNorm_ne_zero hβ)).congr fun v ↦
        (picardScalar_def β v).symm)
  have hae : AEStronglyMeasurable (fun x ↦ (α * picardScalar β (r.1 x)) • g.1 x) μΩ :=
    (hsc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable r.1)).smul (Lp.aestronglyMeasurable g.1)
  refine MemLp.mono' (((Lp.memLp g.1).norm).const_mul (|α| * (1 / Real.sqrt β))) hae ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (picardScalar_pos hβ _).le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (picardScalar_le_inv_sqrt hβ (r.1 x)) (abs_nonneg α))
    (norm_nonneg _)

private lemma integrable_picard_inner (α : ℝ) {β : ℝ} (hβ : 0 < β) (r g q : VecSub) :
    Integrable (fun x ↦ ⟪(α * picardScalar β (r.1 x)) • g.1 x, q.1 x⟫_ℝ) μΩ :=
  (L2.integrable_inner (𝕜 := ℝ) ((memLp_picard_flux α hβ r g).toLp _) q.1).congr
    ((MemLp.coeFn_toLp (memLp_picard_flux α hβ r g)).mono fun x hx ↦ congrArg (⟪·, q.1 x⟫_ℝ) hx)

private lemma picard_flux_integral_self [IsFiniteMeasure μΩ]
    (α : ℝ) {β : ℝ} (hβ : 0 < β) (p q : VecSub) :
    (∫ x in ΩSet, ⟪(α * picardScalar β (p.1 x)) • p.1 x, q.1 x⟫_ℝ) =
      ⟪regFluxLp Ω α β hβ p.1, q.1⟫_ℝ := by
  refine integral_congr_ae ?_
  filter_upwards [regFluxLp_ae Ω α β hβ p.1] with x hx
  rw [hx, regFlux_def, regUnitFlux_def, picardScalar_def, smul_smul]

private lemma picard_flux_integral_add (α : ℝ) {β : ℝ} (hβ : 0 < β) (r p dp q : VecSub) :
    (∫ x in ΩSet, ⟪(α * picardScalar β (r.1 x)) • (p + dp).1 x, q.1 x⟫_ℝ) =
      (∫ x in ΩSet, ⟪(α * picardScalar β (r.1 x)) • p.1 x, q.1 x⟫_ℝ) +
        ∫ x in ΩSet, ⟪(α * picardScalar β (r.1 x)) • dp.1 x, q.1 x⟫_ℝ := by
  have hadd_p1 : (p + dp).1 = p.1 + dp.1 := Submodule.coe_add _ _
  have heq : (fun x ↦ ⟪(α * picardScalar β (r.1 x)) • (p + dp).1 x, q.1 x⟫_ℝ) =ᵐ[μΩ]
      fun x ↦ ⟪(α * picardScalar β (r.1 x)) • p.1 x, q.1 x⟫_ℝ +
        ⟪(α * picardScalar β (r.1 x)) • dp.1 x, q.1 x⟫_ℝ := by
    rw [hadd_p1]
    filter_upwards [Lp.coeFn_add p.1 dp.1] with x hx
    rw [hx]
    change ⟪(α * picardScalar β (r.1 x)) • (p.1 x + dp.1 x), q.1 x⟫_ℝ = _
    exact (congrArg (⟪·, q.1 x⟫_ℝ) (smul_add _ _ _)).trans (inner_add_left _ _ _)
  exact (integral_congr_ae heq).trans (integral_add
    (integrable_picard_inner α hβ r p q) (integrable_picard_inner α hβ r dp q))

private lemma picard_update_eq1_iff [IsFiniteMeasure μΩ]
    (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (x_n dx_n : VecSub × P1Sub × MultSub) (q_h : VecSub) :
    ((∫ x in ΩSet,
          ⟪(α * picardScalar β (x_n.1.1 x)) • (x_n.1 + dx_n.1).1 x, q_h.1 x⟫_ℝ) -
        ⟪(x_n.2.2 + dx_n.2.2).1, q_h.1⟫_ℝ = 0) ↔
      ((∫ x in ΩSet,
          ⟪(α * picardScalar β (x_n.1.1 x)) • dx_n.1.1 x, q_h.1 x⟫_ℝ) -
        ⟪dx_n.2.2.1, q_h.1⟫_ℝ =
        discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 q_h) := by
  have hi := picard_flux_integral_add α hβ x_n.1 x_n.1 dx_n.1 q_h
  have hs := picard_flux_integral_self α hβ x_n.1 q_h
  have hm : ⟪(x_n.2.2 + dx_n.2.2).1, q_h.1⟫_ℝ =
      ⟪x_n.2.2.1, q_h.1⟫_ℝ + ⟪dx_n.2.2.1, q_h.1⟫_ℝ :=
    (congrArg (⟪·, q_h.1⟫_ℝ) (Submodule.coe_add x_n.2.2 dx_n.2.2)).trans (inner_add_left _ _ _)
  have hr : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 q_h =
      -⟪regFluxLp Ω α β hβ x_n.1.1, q_h.1⟫_ℝ + ⟪x_n.2.2.1, q_h.1⟫_ℝ :=
    (discreteResidualP_def Ω mesh α β hβ x_n.1 x_n.2.2 q_h).trans
      ((inner_add_left _ _ _).trans (congrArg (· + _) (inner_neg_left _ _)))
  constructor <;> intro h <;> linarith only [h, hi, hs, hm, hr]

private lemma picard_update_eq2_iff
    (f : Lp ℝ 2 μΩ) (x_n dx_n : VecSub × P1Sub × MultSub) (v_h : P1Sub) :
    (⟪TauCeti.W1p.value (x_n.2.1 + dx_n.2.1).1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪(x_n.2.2 + dx_n.2.2).1, TauCeti.W1p.gradient v_h.1⟫_ℝ -
        ⟪f, TauCeti.W1p.value v_h.1⟫_ℝ = 0) ↔
      (⟪TauCeti.W1p.value dx_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪dx_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
        discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 v_h) := by
  have hv : ⟪TauCeti.W1p.value (x_n.2.1 + dx_n.2.1).1, TauCeti.W1p.value v_h.1⟫_ℝ =
      ⟪TauCeti.W1p.value x_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪TauCeti.W1p.value dx_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ :=
    (congrArg (⟪·, TauCeti.W1p.value v_h.1⟫_ℝ) (w1p_val_add x_n.2.1 dx_n.2.1)).trans
      (inner_add_left _ _ _)
  have hm : ⟪(x_n.2.2 + dx_n.2.2).1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
      ⟪x_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ + ⟪dx_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ :=
    (congrArg (⟪·, TauCeti.W1p.gradient v_h.1⟫_ℝ) (Submodule.coe_add x_n.2.2 dx_n.2.2)).trans
      (inner_add_left _ _ _)
  have hr : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 v_h =
      (⟪f, TauCeti.W1p.value v_h.1⟫_ℝ - ⟪TauCeti.W1p.value x_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ) -
        ⟪x_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ :=
    (discreteResidualU_def Ω mesh f x_n.2.1 x_n.2.2 v_h).trans
      (congrArg (· - _) (inner_sub_left _ _ _))
  constructor <;> intro h <;> linarith only [h, hv, hm, hr]

private lemma picard_update_eq3_iff
    (x_n dx_n : VecSub × P1Sub × MultSub) (mu_h : MultSub) :
    (-⟪(x_n.1 + dx_n.1).1, mu_h.1⟫_ℝ +
        ⟪TauCeti.W1p.gradient (x_n.2.1 + dx_n.2.1).1, mu_h.1⟫_ℝ = 0) ↔
      (-⟪dx_n.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient dx_n.2.1.1, mu_h.1⟫_ℝ =
        discreteResidualLam Ω mesh x_n.1 x_n.2.1 mu_h) := by
  have hp : ⟪(x_n.1 + dx_n.1).1, mu_h.1⟫_ℝ =
      ⟪x_n.1.1, mu_h.1⟫_ℝ + ⟪dx_n.1.1, mu_h.1⟫_ℝ :=
    (congrArg (⟪·, mu_h.1⟫_ℝ) (Submodule.coe_add x_n.1 dx_n.1)).trans (inner_add_left _ _ _)
  have hg : ⟪TauCeti.W1p.gradient (x_n.2.1 + dx_n.2.1).1, mu_h.1⟫_ℝ =
      ⟪TauCeti.W1p.gradient x_n.2.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient dx_n.2.1.1, mu_h.1⟫_ℝ :=
    (congrArg (⟪·, mu_h.1⟫_ℝ) (w1p_grad_add x_n.2.1 dx_n.2.1)).trans (inner_add_left _ _ _)
  have hr : discreteResidualLam Ω mesh x_n.1 x_n.2.1 mu_h =
      ⟪x_n.1.1, mu_h.1⟫_ℝ - ⟪TauCeti.W1p.gradient x_n.2.1.1, mu_h.1⟫_ℝ :=
    (discreteResidualLam_def Ω mesh x_n.1 x_n.2.1 mu_h).trans (inner_sub_left _ _ _)
  constructor <;> intro h <;> linarith only [h, hp, hg, hr]

/-- Equivalence between `\eqref{eq:weakhpiacrd}` at `\eqref{eq:updatehp}`
($x_h^{n+1} = x_h^n + \delta x_h^n$) and `\eqref{eq:weakhpicardres}` (`ROF20211230.tex`,
lines 716--738). -/
theorem solvesDiscretePicardStep_update_iff [IsFiniteMeasure μΩ]
    (α : ℝ) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μΩ) (x_n dx_n : VecSub × P1Sub × MultSub) :
    SolvesDiscretePicardStep Ω mesh α β f x_n (discreteNewtonStepUpdate Ω mesh x_n dx_n) ↔
      SolvesDiscretePicardResidual Ω mesh α β hβ f x_n dx_n := by
  dsimp only [SolvesDiscretePicardStep, SolvesDiscretePicardResidual]
  rw [discreteNewtonStepUpdate_apply Ω mesh x_n dx_n]
  exact and_congr (forall_congr' fun q_h ↦ picard_update_eq1_iff α hβ x_n dx_n q_h)
    (and_congr (forall_congr' fun v_h ↦ picard_update_eq2_iff f x_n dx_n v_h)
      (forall_congr' fun mu_h ↦ picard_update_eq3_iff x_n dx_n mu_h))

private lemma picard_flux_integral_zero_right {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) (r g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪(α * picardScalar β (r x)) • g x,
          ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)⟫_ℝ) = 0 := by
  have hae : (fun x ↦ ⟪(α * picardScalar β (r x)) • g x,
      ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    exact (congrArg (⟪(α * picardScalar β (r x)) • g x, ·⟫_ℝ) hx).trans (inner_zero_right _)
  simpa using integral_congr_ae hae

private lemma w1p_val_zero_p1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} :
    TauCeti.W1p.value (0 : lagrangeP1Subspace Ω mesh).1 = 0 := by
  change TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0
  rw [← TauCeti.W1p.valueL_apply, map_zero]

private lemma w1p_grad_zero_p1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} :
    TauCeti.W1p.gradient (0 : lagrangeP1Subspace Ω mesh).1 = 0 := by
  change TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0
  rw [← TauCeti.W1p.gradientL_apply, map_zero]

private lemma picard_flux_integral_zero_p0 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) (α β : ℝ)
    (r p : piecewiseConstVecSubspace Ω mesh) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪(α * picardScalar β (r.1 x)) • p.1 x,
          (0 : piecewiseConstVecSubspace Ω mesh).1 x⟫_ℝ) = 0 :=
  picard_flux_integral_zero_right Ω α β r.1 p.1

private lemma discretePicardSaddleForm_test_q {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) (q_h : piecewiseConstVecSubspace Ω mesh) :
    discretePicardSaddleForm Ω mesh α β r dx_n (q_h, 0, 0) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(α * picardScalar β (r.1 x)) • dx_n.1.1 x, q_h.1 x⟫_ℝ) - ⟪dx_n.2.2.1, q_h.1⟫_ℝ := by
  have h0m : (0 : multiplierFESubspace Ω mesh).1 = 0 := rfl
  have h1 : ⟪TauCeti.W1p.value dx_n.2.1.1,
      TauCeti.W1p.value (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪TauCeti.W1p.value dx_n.2.1.1, ·⟫_ℝ) w1p_val_zero_p1).trans (inner_zero_right _)
  have h2 : ⟪dx_n.2.2.1, TauCeti.W1p.gradient (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.2.2.1, ·⟫_ℝ) w1p_grad_zero_p1).trans (inner_zero_right _)
  have h3 : ⟪dx_n.1.1, (0 : multiplierFESubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.1.1, ·⟫_ℝ) h0m).trans (inner_zero_right _)
  have h4 : ⟪TauCeti.W1p.gradient dx_n.2.1.1, (0 : multiplierFESubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪TauCeti.W1p.gradient dx_n.2.1.1, ·⟫_ℝ) h0m).trans (inner_zero_right _)
  dsimp only [discretePicardSaddleForm]
  linarith only [h1, h2, h3, h4]

private lemma discretePicardSaddleForm_test_v {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) (v_h : lagrangeP1Subspace Ω mesh) :
    discretePicardSaddleForm Ω mesh α β r dx_n (0, v_h, 0) =
      ⟪TauCeti.W1p.value dx_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪dx_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ := by
  have h0q : (0 : piecewiseConstVecSubspace Ω mesh).1 = 0 := rfl
  have h0m : (0 : multiplierFESubspace Ω mesh).1 = 0 := rfl
  have hint := picard_flux_integral_zero_p0 Ω mesh α β r dx_n.1
  have h1 : ⟪dx_n.2.2.1, (0 : piecewiseConstVecSubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.2.2.1, ·⟫_ℝ) h0q).trans (inner_zero_right _)
  have h2 : ⟪dx_n.1.1, (0 : multiplierFESubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.1.1, ·⟫_ℝ) h0m).trans (inner_zero_right _)
  have h3 : ⟪TauCeti.W1p.gradient dx_n.2.1.1, (0 : multiplierFESubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪TauCeti.W1p.gradient dx_n.2.1.1, ·⟫_ℝ) h0m).trans (inner_zero_right _)
  dsimp only [discretePicardSaddleForm]
  linarith only [hint, h1, h2, h3]

private lemma discretePicardSaddleForm_test_mu {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) (mu_h : multiplierFESubspace Ω mesh) :
    discretePicardSaddleForm Ω mesh α β r dx_n (0, 0, mu_h) =
      -⟪dx_n.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient dx_n.2.1.1, mu_h.1⟫_ℝ := by
  have h0q : (0 : piecewiseConstVecSubspace Ω mesh).1 = 0 := rfl
  have hint := picard_flux_integral_zero_p0 Ω mesh α β r dx_n.1
  have h1 : ⟪dx_n.2.2.1, (0 : piecewiseConstVecSubspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.2.2.1, ·⟫_ℝ) h0q).trans (inner_zero_right _)
  have h2 : ⟪TauCeti.W1p.value dx_n.2.1.1,
      TauCeti.W1p.value (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪TauCeti.W1p.value dx_n.2.1.1, ·⟫_ℝ) w1p_val_zero_p1).trans (inner_zero_right _)
  have h3 : ⟪dx_n.2.2.1, TauCeti.W1p.gradient (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
    (congrArg (⟪dx_n.2.2.1, ·⟫_ℝ) w1p_grad_zero_p1).trans (inner_zero_right _)
  dsimp only [discretePicardSaddleForm]
  linarith only [hint, h1, h2, h3]

/-- Equivalence between `SolvesDiscretePicardResidual` and testing with
`discretePicardSaddleForm`. -/
theorem solvesDiscretePicardResidual_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    SolvesDiscretePicardResidual Ω mesh α β hβ f x_n dx_n ↔
      ∀ y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
          multiplierFESubspace Ω mesh,
        discretePicardSaddleForm Ω mesh α β x_n.1 dx_n y_h =
          discreteNewtonRhs Ω mesh α β hβ f x_n y_h := by
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨q_h, v_h, mu_h⟩
    have e1 := h1 q_h; have e2 := h2 v_h; have e3 := h3 mu_h
    dsimp only [discretePicardSaddleForm]
    have hR := discreteNewtonRhs_def Ω mesh α β hβ f x_n (q_h, v_h, mu_h)
    linarith only [e1, e2, e3, hR]
  · intro h
    have h0q : (0 : piecewiseConstVecSubspace Ω mesh).1 = 0 := rfl
    have h0m : (0 : multiplierFESubspace Ω mesh).1 = 0 := rfl
    have hru0 : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 0 = 0 := by
      have hu1 : ⟪f - TauCeti.W1p.value x_n.2.1.1,
          TauCeti.W1p.value (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
        (congrArg (⟪f - TauCeti.W1p.value x_n.2.1.1, ·⟫_ℝ) w1p_val_zero_p1).trans
          (inner_zero_right _)
      have hu2 : ⟪x_n.2.2.1, TauCeti.W1p.gradient (0 : lagrangeP1Subspace Ω mesh).1⟫_ℝ = 0 :=
        (congrArg (⟪x_n.2.2.1, ·⟫_ℝ) w1p_grad_zero_p1).trans (inner_zero_right _)
      have hu := discreteResidualU_def Ω mesh f x_n.2.1 x_n.2.2 0
      linarith only [hu, hu1, hu2]
    have hrl0 : discreteResidualLam Ω mesh x_n.1 x_n.2.1 0 = 0 := by
      rw [discreteResidualLam_def]
      exact (congrArg (⟪x_n.1.1 - TauCeti.W1p.gradient x_n.2.1.1, ·⟫_ℝ) h0m).trans
        (inner_zero_right _)
    have hrp0 : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 0 = 0 := by
      rw [discreteResidualP_def]
      exact (congrArg (⟪-regFluxLp Ω α β hβ x_n.1.1 + x_n.2.2.1, ·⟫_ℝ) h0q).trans
        (inner_zero_right _)
    refine ⟨fun q_h ↦ ?_, fun v_h ↦ ?_, fun mu_h ↦ ?_⟩
    · have hq := h (q_h, 0, 0)
      have hL := discretePicardSaddleForm_test_q Ω mesh α β x_n.1 dx_n q_h
      have hR := discreteNewtonRhs_def Ω mesh α β hβ f x_n (q_h, 0, 0)
      linarith only [hq, hL, hR, hru0, hrl0]
    · have hv := h (0, v_h, 0)
      have hL := discretePicardSaddleForm_test_v Ω mesh α β x_n.1 dx_n v_h
      have hR := discreteNewtonRhs_def Ω mesh α β hβ f x_n (0, v_h, 0)
      linarith only [hv, hL, hR, hrp0, hrl0]
    · have hm := h (0, 0, mu_h)
      have hL := discretePicardSaddleForm_test_mu Ω mesh α β x_n.1 dx_n mu_h
      have hR := discreteNewtonRhs_def Ω mesh α β hβ f x_n (0, 0, mu_h)
      linarith only [hm, hL, hR, hrp0, hru0]

/-- Agreement of `weightedSaddleOp` at `picardEllipticWeight` with `discretePicardSaddleForm`. -/
theorem weightedSaddleOp_eq_discretePicardSaddleForm [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r : VecSub) (x y : PicardWeightedSpace hmesh hα hβ r) :
    weightedSaddleOp (picW hmesh hβ r) hα x y = discretePicardSaddleForm Ω mesh α β r
      (weightedDiscreteLinearEquiv (picW hmesh hβ r) hα x)
      (weightedDiscreteLinearEquiv (picW hmesh hβ r) hα y) := by
  let M := picW hmesh hβ r
  have hint : (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) =
      ∫ z in ΩSet, ⟪(α * picardScalar β (r.1 z)) • x.fst.fst.val.1 z, y.fst.fst.val.1 z⟫_ℝ :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ by
      simp [M, picardEllipticWeight_op, real_inner_smul_left, mul_assoc]
  have hcw1 := weightedConstraintForm_apply M hα y.fst x.snd
  have hcw2 := weightedConstraintForm_apply M hα x.fst y.snd
  have hR : discretePicardSaddleForm Ω mesh α β r
      (weightedDiscreteLinearEquiv M hα x) (weightedDiscreteLinearEquiv M hα y) =
      (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) -
      ⟪x.snd.val.1, y.fst.fst.val.1⟫_ℝ +
      ⟪TauCeti.W1p.value x.fst.snd.val.1, TauCeti.W1p.value y.fst.snd.val.1⟫_ℝ +
      ⟪x.snd.val.1, TauCeti.W1p.gradient y.fst.snd.val.1⟫_ℝ - ⟪x.fst.fst.val.1, y.snd.val.1⟫_ℝ +
      ⟪TauCeti.W1p.gradient x.fst.snd.val.1, y.snd.val.1⟫_ℝ := by
    dsimp only [discretePicardSaddleForm]
    exact congrArg (fun I : ℝ ↦ I - ⟪x.snd.val.1, y.fst.fst.val.1⟫_ℝ +
      ⟪TauCeti.W1p.value x.fst.snd.val.1, TauCeti.W1p.value y.fst.snd.val.1⟫_ℝ +
      ⟪x.snd.val.1, TauCeti.W1p.gradient y.fst.snd.val.1⟫_ℝ - ⟪x.fst.fst.val.1, y.snd.val.1⟫_ℝ +
      ⟪TauCeti.W1p.gradient x.fst.snd.val.1, y.snd.val.1⟫_ℝ) hint.symm
  linarith only [weightedSaddleOp_apply M hα x y, weightedPrimalForm_apply M hα x.fst y.fst,
    WeightedFluxSpace.inner_eq M hα x.fst.fst y.fst.fst, hcw1, hcw2, hR,
    congrArg (-·) (real_inner_comm y.fst.fst.val.1 x.snd.val.1),
    real_inner_comm (TauCeti.W1p.gradient y.fst.snd.val.1) x.snd.val.1]

private noncomputable def picardRhsLM [IsFiniteMeasure μΩ] (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 μΩ) (x_n : VecSub × P1Sub × MultSub) : (VecSub × P1Sub × MultSub) →ₗ[ℝ] ℝ where
  toFun := discreteNewtonRhs Ω mesh α β hβ f x_n
  map_add' y₁ y₂ :=
    have h1 : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 (y₁ + y₂).1 =
        discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y₁.1 +
          discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y₂.1 := by
      simp only [discreteResidualP_def]
      exact (congrArg (⟪-regFluxLp Ω α β hβ x_n.1.1 + x_n.2.2.1, ·⟫_ℝ)
        (Submodule.coe_add y₁.1 y₂.1)).trans (inner_add_right _ _ _)
    have h2 : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 (y₁ + y₂).2.1 =
        discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y₁.2.1 +
          discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y₂.2.1 := by
      simp only [discreteResidualU_def]
      exact (congrArg₂ (· - ·)
        ((congrArg (⟪f - TauCeti.W1p.value x_n.2.1.1, ·⟫_ℝ) (w1p_val_add y₁.2.1 y₂.2.1)).trans
          (inner_add_right _ _ _))
        ((congrArg (⟪x_n.2.2.1, ·⟫_ℝ) (w1p_grad_add y₁.2.1 y₂.2.1)).trans
          (inner_add_right _ _ _))).trans (sub_add_sub_comm _ _ _ _).symm
    have h3 : discreteResidualLam Ω mesh x_n.1 x_n.2.1 (y₁ + y₂).2.2 =
        discreteResidualLam Ω mesh x_n.1 x_n.2.1 y₁.2.2 +
          discreteResidualLam Ω mesh x_n.1 x_n.2.1 y₂.2.2 := by
      simp only [discreteResidualLam_def]
      exact (congrArg (⟪x_n.1.1 - TauCeti.W1p.gradient x_n.2.1.1, ·⟫_ℝ)
        (Submodule.coe_add y₁.2.2 y₂.2.2)).trans (inner_add_right _ _ _)
    (discreteNewtonRhs_def Ω mesh α β hβ f x_n (y₁ + y₂)).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans
        ((add_add_add_comm _ _ _ _ |>.trans (by ring)).trans
          (congrArg₂ (· + ·) (discreteNewtonRhs_def Ω mesh α β hβ f x_n y₁).symm
            (discreteNewtonRhs_def Ω mesh α β hβ f x_n y₂).symm)))
  map_smul' c y :=
    have h1 : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 (c • y).1 =
        c * discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y.1 := by
      simp only [discreteResidualP_def]
      exact (congrArg (⟪-regFluxLp Ω α β hβ x_n.1.1 + x_n.2.2.1, ·⟫_ℝ)
        (Submodule.coe_smul c y.1)).trans (real_inner_smul_right _ _ c)
    have h2 : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 (c • y).2.1 =
        c * discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y.2.1 := by
      simp only [discreteResidualU_def]
      exact (congrArg₂ (· - ·)
        ((congrArg (⟪f - TauCeti.W1p.value x_n.2.1.1, ·⟫_ℝ) (w1p_val_smul c y.2.1)).trans
          (real_inner_smul_right _ _ c))
        ((congrArg (⟪x_n.2.2.1, ·⟫_ℝ) (w1p_grad_smul c y.2.1)).trans
          (real_inner_smul_right _ _ c))).trans (mul_sub _ _ _).symm
    have h3 : discreteResidualLam Ω mesh x_n.1 x_n.2.1 (c • y).2.2 =
        c * discreteResidualLam Ω mesh x_n.1 x_n.2.1 y.2.2 := by
      simp only [discreteResidualLam_def]
      exact (congrArg (⟪x_n.1.1 - TauCeti.W1p.gradient x_n.2.1.1, ·⟫_ℝ)
        (Submodule.coe_smul c y.2.2)).trans (real_inner_smul_right _ _ c)
    (discreteNewtonRhs_def Ω mesh α β hβ f x_n (c • y)).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans
        ((by ring : _ = c * _).trans
          (congrArg (c * ·) (discreteNewtonRhs_def Ω mesh α β hβ f x_n y).symm)))

/-- **Section 6 well-posedness (`ROF20211230.tex`, lines 739--741)**: unique solvability of each
discrete Picard residual step `\eqref{eq:weakhpicardres}`. -/
theorem existsUnique_solvesDiscretePicardResidual [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) [IsFiniteMeasure μΩ]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : Lp ℝ 2 μΩ) (x_n : VecSub × P1Sub × MultSub) :
    ∃! dx_n : VecSub × P1Sub × MultSub,
      SolvesDiscretePicardResidual Ω mesh α β hβ f x_n dx_n := by
  let M := picW hmesh hβ x_n.1; let e := weightedDiscreteLinearEquiv M hα
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  let ℓ : StrongDual ℝ (WDisc M hα) :=
    ((picardRhsLM α β hβ f x_n).comp e.toLinearMap).toContinuousLinearMap
  have hℓ (z : WDisc M hα) : ℓ z = discreteNewtonRhs Ω mesh α β hβ f x_n (e z) := rfl
  let eqv := weightedSaddleEquiv M hmesh hα
  refine ⟨e (eqv.symm ℓ), ?_, ?_⟩
  · dsimp only; rw [solvesDiscretePicardResidual_iff]; intro y_h
    have h1 := (congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ (e.symm y_h))
      (weightedSaddleEquiv_apply M hmesh hα (eqv.symm ℓ))).trans
      (weightedSaddleOp_eq_discretePicardSaddleForm hmesh hα hβ x_n.1 (eqv.symm ℓ) (e.symm y_h))
    have hev := (congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ (e.symm y_h))
      (eqv.apply_symm_apply ℓ)).trans (hℓ (e.symm y_h))
    exact (congrArg (discretePicardSaddleForm Ω mesh α β x_n.1 (e (eqv.symm ℓ)))
      (e.apply_symm_apply y_h).symm).trans ((h1.symm.trans hev).trans
      (congrArg (discreteNewtonRhs Ω mesh α β hβ f x_n) (e.apply_symm_apply y_h)))
  · intro dx' hdx'; rw [solvesDiscretePicardResidual_iff] at hdx'
    refine e.symm_apply_eq.mp (eqv.injective ((ContinuousLinearMap.ext fun y ↦ ?_).trans
      (eqv.apply_symm_apply ℓ).symm))
    exact ((congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ y)
      (weightedSaddleEquiv_apply M hmesh hα (e.symm dx'))).trans
      (weightedSaddleOp_eq_discretePicardSaddleForm hmesh hα hβ x_n.1 (e.symm dx') y)).trans
      (((congrArg (fun z ↦ discretePicardSaddleForm Ω mesh α β x_n.1 z (e y))
        (e.apply_symm_apply dx')).trans (hdx' (e y))).trans (hℓ y).symm)

/-- **Section 6 well-posedness (`ROF20211230.tex`, lines 716--721, 739--741)**: unique solvability
of each direct Picard step `\eqref{eq:weakhpiacrd}`. -/
theorem existsUnique_solvesDiscretePicardStep [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) [IsFiniteMeasure μΩ]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : Lp ℝ 2 μΩ) (x_n : VecSub × P1Sub × MultSub) :
    ∃! x_next : VecSub × P1Sub × MultSub,
      SolvesDiscretePicardStep Ω mesh α β f x_n x_next := by
  obtain ⟨dx, hdx, huniq⟩ := existsUnique_solvesDiscretePicardResidual hmesh hα hβ f x_n
  refine ⟨discreteNewtonStepUpdate Ω mesh x_n dx,
    (solvesDiscretePicardStep_update_iff α hβ f x_n dx).mpr hdx, fun y hy ↦ ?_⟩
  have hsub : y = discreteNewtonStepUpdate Ω mesh x_n (y - x_n) := by
    rw [discreteNewtonStepUpdate_apply]
    exact Prod.ext (eq_add_of_sub_eq' rfl)
      (Prod.ext (eq_add_of_sub_eq' rfl) (eq_add_of_sub_eq' rfl))
  rw [hsub]
  exact congrArg (discreteNewtonStepUpdate Ω mesh x_n)
    (huniq (y - x_n) ((solvesDiscretePicardStep_update_iff α hβ f x_n (y - x_n)).mp
      (hsub ▸ hy)))

/-- Picard saddle-point equivalence $\mathcal{A}_h^{\mathrm{Pic}}(\mathbf{r}) : X_r \simeq X_r^*$.
-/
@[expose] noncomputable def picardSaddleEquiv [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    PicardWeightedSpace hmesh hα hβ r ≃L[ℝ] StrongDual ℝ (PicardWeightedSpace hmesh hα hβ r) :=
  weightedSaddleEquiv (picW hmesh hβ r) hmesh hα

/-- Picard exact block-diagonal preconditioner $\mathcal{B}_h^{\mathrm{Pic}}(\mathbf{r})$. -/
@[expose] noncomputable def picardExactPrecond [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    StrongDual ℝ (PicardWeightedSpace hmesh hα hβ r) →L[ℝ] PicardWeightedSpace hmesh hα hβ r :=
  weightedExactPrecond (picW hmesh hβ r) hmesh hα

/-- Picard preconditioned operator $\mathcal{B}_h^{\mathrm{Pic}} \mathcal{A}_h^{\mathrm{Pic}}$. -/
@[expose] noncomputable def picardExactPrecondOp [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    PicardWeightedSpace hmesh hα hβ r ≃L[ℝ] PicardWeightedSpace hmesh hα hβ r :=
  weightedExactPrecondOp (picW hmesh hβ r) hmesh hα

/-- **Section 6 / Theorem 5.1 transfer** (`ROF20211230.tex`, lines 739--741): uniform condition
number bound $1 \le \kappa(\mathcal{B}_h \mathcal{A}_h) \le 44$ for the Picard linearization. -/
theorem condNumber_picardExactPrecond_bounds [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    1 ≤ (picardExactPrecondOp hmesh hα hβ r).condNumber ∧
      (picardExactPrecondOp hmesh hα hβ r).condNumber ≤ 44 :=
  let h := condNumber_weightedExactPrecond_bounds (picW hmesh hβ r) hmesh hα
  ⟨h.1, h.2.trans_eq (by rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num)⟩

/-- **Section 6 / Theorem 5.2 (Part 1) transfer** for Picard linearization. -/
theorem picardExactPrecond_minres_exists_delta [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : PicardWeightedSpace hmesh hα hβ r) (m : ℕ),
      let hB := isRieszPreconditioner_weightedExactPrecond (picW hmesh hβ r) hmesh hα
      let A := picardSaddleEquiv hmesh hα hβ r
      let x_m := weightedPrecondMinresIterate (picW hmesh hβ r) hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m) (picardExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
        2 * δ ^ m *
          Real.sqrt (A (x - x₀) (picardExactPrecond hmesh hα hβ r (A (x - x₀)))) := by
  exact weightedExactPrecond_minres_exists_delta (picW hmesh hβ r) hmesh hα

/-- **Section 6 / Theorem 5.2 (Part 2) transfer** for Picard linearization. -/
theorem picardExactPrecond_minres_chebyshev [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    (x x₀ : PicardWeightedSpace hmesh hα hβ r) (m : ℕ) :
    let hB := isRieszPreconditioner_weightedExactPrecond (picW hmesh hβ r) hmesh hα
    let A := picardSaddleEquiv hmesh hα hβ r
    let x_m := weightedPrecondMinresIterate (picW hmesh hβ r) hmesh hα hB A (A x) x₀ m
    let κ := (picardExactPrecondOp hmesh hα hβ r).condNumber
    Real.sqrt (A (x - x_m) (picardExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (picardExactPrecond hmesh hα hβ r (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m) (picardExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
      2 * (43 / 45 : ℝ) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (picardExactPrecond hmesh hα hβ r (A (x - x₀)))) := by
  have h := weightedExactPrecond_minres_chebyshev (picW hmesh hβ r) hmesh hα x x₀ m
  have hc : (saddleUpperBound 2 - saddleLowerBound 2 (1 / 2) 1) /
      (saddleUpperBound 2 + saddleLowerBound 2 (1 / 2) 1) = (43 / 45 : ℝ) := by
    rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num
  have h2 := h.2; rw [hc] at h2
  exact ⟨h.1, h2⟩

/-- **Section 6 / Theorem 5.3 transfer** for inexact Picard preconditioners. -/
theorem condNumber_picardInexactPrecond_bounds [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (picW hmesh hβ r) hα) →L[ℝ] WPot (picW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (picW hmesh hβ r) hmesh hα S_tilde c₁s c₂s) :
    1 ≤ (weightedInexactPrecondOp (picW hmesh hβ r) hmesh hα hS).condNumber ∧
      (weightedInexactPrecondOp (picW hmesh hβ r) hmesh hα hS).condNumber ≤
        (saddleUpperBound 2 * max c₂s 1) / (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1) :=
  condNumber_weightedInexactPrecond_bounds (picW hmesh hβ r) hmesh hα hS

/-- **Section 6 / Theorem 5.3 ($\exists \delta \in (0, 1)$)** for inexact Picard MINRES. -/
theorem picardInexactPrecond_minres_exists_delta [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (picW hmesh hβ r) hα) →L[ℝ] WPot (picW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (picW hmesh hβ r) hmesh hα S_tilde c₁s c₂s) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : PicardWeightedSpace hmesh hα hβ r) (m : ℕ),
      let hB := isRieszPreconditioner_weightedInexactPrecond (picW hmesh hβ r) hmesh hα hS
      let A := picardSaddleEquiv hmesh hα hβ r
      let x_m := weightedPrecondMinresIterate (picW hmesh hβ r) hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m)
          (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x_m)))) ≤
        2 * δ ^ m * Real.sqrt (A (x - x₀)
          (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x₀)))) := by
  exact weightedInexactPrecond_minres_exists_delta (picW hmesh hβ r) hmesh hα hS

/-- **Section 6 / Theorem 5.3 (Chebyshev rate)** for inexact Picard MINRES. -/
theorem picardInexactPrecond_minres_chebyshev [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (picW hmesh hβ r) hα) →L[ℝ] WPot (picW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (picW hmesh hβ r) hmesh hα S_tilde c₁s c₂s)
    (x x₀ : PicardWeightedSpace hmesh hα hβ r) (m : ℕ) :
    let hB := isRieszPreconditioner_weightedInexactPrecond (picW hmesh hβ r) hmesh hα hS
    let A := picardSaddleEquiv hmesh hα hβ r
    let x_m := weightedPrecondMinresIterate (picW hmesh hβ r) hmesh hα hB A (A x) x₀ m
    let κ := (weightedInexactPrecondOp (picW hmesh hβ r) hmesh hα hS).condNumber
    let c₁h := min c₁s 1
    let c₂h := max c₂s 1
    Real.sqrt (A (x - x_m)
        (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) * Real.sqrt (A (x - x₀)
        (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m)
        (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x_m)))) ≤
      2 * ((c₂h * saddleUpperBound 2 - c₁h * saddleLowerBound 2 (1 / 2) 1) /
          (c₂h * saddleUpperBound 2 + c₁h * saddleLowerBound 2 (1 / 2) 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀)
          (weightedInexactPrecond (picW hmesh hβ r) hmesh hα S_tilde (A (x - x₀)))) := by
  exact weightedInexactPrecond_minres_chebyshev (picW hmesh hβ r) hmesh hα hS x x₀ m

end DiscretePicard

/-! ### Joint Intended-Domain Non-Vacuity Witness on `(0, 1)^2` -/

section JointDomainWitness

/-- **Joint intended-domain non-vacuity witness** on the 2D two-triangle Freudenthal--Kuhn
mesh `unitSquareMesh` of $\Omega = (0, 1)^2$ with $\alpha = 1$, $\beta = 1$, forcing $f \equiv 1$,
and inexact solver $\widetilde{S} = 2 S_{0, h}^{-1}$ ($c_{1, s} = c_{2, s} = 2$). -/
theorem unitSquare_joint_domain_witness :
    let hmesh := isConformingSimplexMesh_unitSquareMesh
    let f : Lp ℝ 2 (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
      Lp.const 2 _ (1 : ℝ)
    IsConformingSimplexMesh unitSquareOpens unitSquareMesh ∧
      IsShapeRegularSimplexMesh (1 / 12) unitSquareMesh ∧
      IsQuasiUniformSimplexMesh 1 unitSquareMesh ∧
      (∃! sol : piecewiseConstVecSubspace unitSquareOpens unitSquareMesh ×
          lagrangeP1Subspace unitSquareOpens unitSquareMesh ×
          multiplierFESubspace unitSquareOpens unitSquareMesh,
        SolvesDiscreteROF unitSquareOpens unitSquareMesh 1 1 zero_lt_one f
          sol.1 sol.2.1 sol.2.2) ∧
      (∃! dx, SolvesDiscreteNewtonStep unitSquareOpens unitSquareMesh 1 1 zero_lt_one f 0 dx) ∧
      (∃! x_next, SolvesDiscretePicardStep unitSquareOpens unitSquareMesh 1 1 f 0 x_next) ∧
      Nontrivial (NewtonWeightedSpace hmesh zero_lt_one zero_lt_one 0) ∧
      (1 ≤ (discreteExactPrecondOp hmesh zero_lt_one zero_lt_one 0).condNumber ∧
        (discreteExactPrecondOp hmesh zero_lt_one zero_lt_one 0).condNumber ≤ 44) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (x x₀ : NewtonWeightedSpace hmesh zero_lt_one zero_lt_one 0) (m : ℕ),
          let hB := isRieszPreconditioner_discreteExactPrecond hmesh zero_lt_one zero_lt_one 0
          let A := discreteSaddleEquiv hmesh zero_lt_one zero_lt_one 0
          let x_m := weightedPrecondMinresIterate (newtonEllipticWeight hmesh zero_lt_one 0)
            hmesh zero_lt_one hB A (A x) x₀ m
          Real.sqrt (A (x - x_m)
              (discreteExactPrecond hmesh zero_lt_one zero_lt_one 0 (A (x - x_m)))) ≤
            2 * δ ^ m * Real.sqrt (A (x - x₀)
              (discreteExactPrecond hmesh zero_lt_one zero_lt_one 0 (A (x - x₀))))) ∧
      (∃ S_tilde hS,
        1 ≤ (weightedInexactPrecondOp (newtonEllipticWeight hmesh zero_lt_one 0) hmesh zero_lt_one
          (S_tilde := S_tilde) (c₁s := 2) (c₂s := 2) hS).condNumber ∧
        (weightedInexactPrecondOp (newtonEllipticWeight hmesh zero_lt_one 0) hmesh zero_lt_one
          (S_tilde := S_tilde) (c₁s := 2) (c₂s := 2) hS).condNumber ≤ 88) := by
  let hmesh := isConformingSimplexMesh_unitSquareMesh
  let f : Lp ℝ 2 (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Lp.const 2 _ (1 : ℝ)
  let M := newtonEllipticWeight hmesh zero_lt_one (0 : piecewiseConstVecSubspace unitSquareOpens
    unitSquareMesh)
  let S_inv : StrongDual ℝ (WeightedPotentialSpace M zero_lt_one) →L[ℝ]
      WeightedPotentialSpace M zero_lt_one :=
    ((ellipticBlockEquiv M hmesh zero_lt_one).symm :
      StrongDual ℝ (WeightedPotentialSpace M zero_lt_one) →L[ℝ]
        WeightedPotentialSpace M zero_lt_one)
  let S_tilde := (2 : ℝ) • S_inv
  have hsym_inv : ∀ φ ψ : StrongDual ℝ (WeightedPotentialSpace M zero_lt_one),
      φ (S_inv ψ) = ψ (S_inv φ) := fun φ ψ ↦ by
    let u := (ellipticBlockEquiv M hmesh zero_lt_one).symm ψ
    let v := (ellipticBlockEquiv M hmesh zero_lt_one).symm φ
    have hφ : φ = ellipticBlockEquiv M hmesh zero_lt_one v :=
      ((ellipticBlockEquiv M hmesh zero_lt_one).apply_symm_apply φ).symm
    have hψ : ψ = ellipticBlockEquiv M hmesh zero_lt_one u :=
      ((ellipticBlockEquiv M hmesh zero_lt_one).apply_symm_apply ψ).symm
    calc φ (S_inv ψ)
        = (ellipticBlockEquiv M hmesh zero_lt_one v) u := by rw [← hφ]; rfl
      _ = ellipticBlockOp M zero_lt_one v u := ellipticBlockEquiv_apply M hmesh zero_lt_one v u
      _ = ellipticBlockOp M zero_lt_one u v := ellipticBlockOp_symm M zero_lt_one v u
      _ = (ellipticBlockEquiv M hmesh zero_lt_one u) v :=
          (ellipticBlockEquiv_apply M hmesh zero_lt_one u v).symm
      _ = ψ (S_inv φ) := by rw [← hψ]; rfl
  have hS : IsSpectrallyEquivalentInvElliptic M hmesh zero_lt_one S_tilde 2 2 := by
    rw [isSpectrallyEquivalentInvElliptic_iff]
    refine ⟨by norm_num, by norm_num, fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
    · simp only [S_tilde, smul_apply, map_smul, smul_eq_mul, hsym_inv]
    · simp only [S_tilde, S_inv, smul_apply, map_smul, smul_eq_mul]
      exact ⟨le_rfl, le_rfl⟩
  have hκ_in := condNumber_weightedInexactPrecond_bounds M hmesh zero_lt_one hS
  have h88 : (saddleUpperBound 2 * max (2 : ℝ) 1) /
      (saddleLowerBound 2 (1 / 2) 1 * min (2 : ℝ) 1) = 88 := by
    rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num
  refine ⟨isConformingSimplexMesh_unitSquareMesh, isShapeRegularSimplexMesh_unitSquareMesh,
    isQuasiUniformSimplexMesh_unitSquareMesh,
    existsUnique_solvesDiscreteROF hmesh zero_lt_one zero_lt_one f,
    existsUnique_solvesDiscreteNewtonStep hmesh zero_lt_one zero_lt_one f 0,
    existsUnique_solvesDiscretePicardStep hmesh zero_lt_one zero_lt_one f 0,
    nontrivial_weightedDiscreteSpace M hmesh zero_lt_one,
    ⟨(condNumber_discreteExactPrecond_bounds hmesh zero_lt_one zero_lt_one 0).1,
      condNumber_discreteExactPrecond_le_44 hmesh zero_lt_one zero_lt_one 0⟩,
    discreteExactPrecond_minres_exists_delta hmesh zero_lt_one zero_lt_one 0,
    ⟨S_tilde, hS, hκ_in.1, hκ_in.2.trans_eq h88⟩⟩

end JointDomainWitness

end Papers.arxiv_2208_01390
