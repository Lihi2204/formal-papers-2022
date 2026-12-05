module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2204_00406.ProximalAndConjugate

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Hessian

/-!
# Natural Residuals, Semidefinite Proximity Jacobians, and Smooth Conjugate Inversion

This module proves the remaining Section 2, Section 4, and Appendix A foundations for
`arXiv:2204.00406` (`v1`):

* `prop:strongly_convex_lipschitz` (`spp_article.tex:155-159`): for proper closed `μ`-strongly
  convex `g`, its Fenchel conjugate `g*` is closed, proper, convex, Fréchet differentiable
  everywhere with `∇ g*(x) = argmax_z (⟪z, x⟫ - g z)` and `μ⁻¹`-Lipschitz gradient.
* The proximal gradient (natural residual) mapping `F_nat^α` (`spp_article.tex:182-186`) and
  its `(2 + L)`-Lipschitzness (`F_nat`), together with step-size monotonicity
  (`norm_naturalResidual_mono`, `div_norm_naturalResidual_anti`) and the proximal-to-natural
  comparison bound `eqn:prox_to_fnat` (`spp_article.tex:1262-1267`).
* `prop:prox_phi_semidef` (`spp_article.tex:397-400`): every element `U ∈ ∂ prox_{α φ}(x)` of
  the Clarke Jacobian of a convex proximity operator is symmetric and positive semidefinite.
* `lem:conjugate_deriv` (`spp_article.tex:915-920`): for a `C²`, `μ`-strongly convex `h`, `h*`
  is `C²` with `h*(x) = ⟪x, z*(x)⟫ - h(z*(x))`, `∇ h*(x) = z*(x)`, and
  `∇² h*(x) = [∇² h(z*(x))]⁻¹`.

## Main declarations

* `Papers.arxiv_2204_00406.fenchelConjugate_prop_strongly_convex`
* `Papers.arxiv_2204_00406.naturalResidual`, `Papers.arxiv_2204_00406.fNat`
* `Papers.arxiv_2204_00406.lipschitzWith_fNat`
* `Papers.arxiv_2204_00406.norm_naturalResidual_mono`,
  `Papers.arxiv_2204_00406.div_norm_naturalResidual_anti`
* `Papers.arxiv_2204_00406.norm_proxMetric_composite_ge_naturalResidual`,
  `Papers.arxiv_2204_00406.norm_proxMetric_composite_ge_fNat`
* `Papers.arxiv_2204_00406.clarkeJacobian_proximalMap_isSymm_and_posSemidef`
* `Papers.arxiv_2204_00406.conjugateDeriv_c2`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 155--163):
  `fenchelConjugate_prop_strongly_convex`.
* Lines 182--186: `naturalResidual`, `fNat`, `lipschitzWith_naturalResidual`,
  `lipschitzWith_fNat`.
*  (lines 1262--1267): `norm_naturalResidual_mono`,
  `div_norm_naturalResidual_anti`, `norm_proxMetric_composite_ge_naturalResidual`,
  `norm_proxMetric_composite_ge_fNat`.
*  (lines 397--400):
  `clarkeJacobian_proximalMap_isSymm_and_posSemidef`.
*  (lines 915--938): `conjugateDeriv_c2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Proposition 2.1: Conjugate Differentiability and Gradient Lipschitzness -/

/-- Proposition (`prop:strongly_convex_lipschitz`, `spp_article.tex:155-159`):
If `g : ℝ^n → (-∞, ∞]` is proper, lower semicontinuous, and `μ`-strongly convex (`0 < μ`),
then its Fenchel conjugate `g*` is proper, convex, lower semicontinuous, finite everywhere,
Fréchet differentiable everywhere with unique maximizer gradient
`z = ∇ g*(x) ↔ ∀ w, ⟪w, x⟫ - g w ≤ ⟪z, x⟫ - g z`, and `μ⁻¹`-Lipschitz gradient. -/
theorem fenchelConjugate_prop_strongly_convex {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {μ : ℝ} (hμ : 0 < μ)
    (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hstr : TauCeti.IsStrongConvexEReal μ g) :
    let gStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g
    TauCeti.IsProper gStar ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | gStar p.1 ≤ p.2} ∧
      LowerSemicontinuous gStar ∧
      (∀ x, gStar x ≠ ⊤) ∧
      ∃ gradStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        TauCeti.HasLipschitzGrad μ⁻¹ (fun x ↦ (gStar x).toReal) gradStar ∧
        ∀ x z : EuclideanSpace ℝ (Fin n),
          z = gradStar x ↔
            IsMaxOn (fun w ↦ (⟪w, x⟫_ℝ : EReal) - g w) Set.univ z := by
  intro gStar
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    (VariationalAnalysis.isProperPotential_iff (E := EuclideanSpace ℝ (Fin n))).2
      ⟨hg.ne_bot, hg.exists_ne_top⟩
  have hg_sc : VariationalAnalysis.IsStronglyConvexWith μ g :=
    (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hg.ne_bot).2 hstr.2
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2} :=
    hg_sc.convex_epigraph hμ.le
  have hgStar_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | gStar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g
  have hgStar_lsc : LowerSemicontinuous gStar :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hgStar_prop : TauCeti.IsProper gStar :=
    TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hlsc
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hg_prop hg_conv hlsc hμ hg_sc
  set gStarR : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (gStar y).toReal
  have hfin : ∀ y, gStar y ≠ ⊤ := hspec.1
  have hlip : TauCeti.HasLipschitzGrad μ⁻¹ gStarR (∇ gStarR) := hspec.2.2.1
  have hsub_sing : ∀ y, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) gStar y =
      {∇ gStarR y} := hspec.2.2.2.1
  refine ⟨hgStar_prop, hgStar_conv, hgStar_lsc, hfin, ∇ gStarR, hlip, fun x z ↦ ?_⟩
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hlsc hg.ne_bot
  have hsub_rec : z = ∇ gStarR x ↔
      x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g z := by
    have hz_mem : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) gStar x ↔
        z = ∇ gStarR x := by
      rw [hsub_sing x, Set.mem_singleton_iff]
    have hrec : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) gStar x ↔
        x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g z := by
      have hbi_z : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))).flip
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g) z = g z := by
        simpa only [flip_innerₗ] using congrFun hbi z
      have h1 := TauCeti.mem_subdifferential_fenchelConjugate_iff
        (innerₗ (EuclideanSpace ℝ (Fin n))) (y := x) hbi_z
      simpa only [flip_innerₗ] using h1
    exact hz_mem.symm.trans hrec
  rw [hsub_rec, isMaxOn_univ_iff]
  constructor
  · intro hx w
    have hfy := TauCeti.fenchelConjugate_eq_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) hx
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g w x
    rw [innerₗ_apply_apply] at hle hfy
    exact hle.trans_eq hfy
  · intro hmax
    have hgz_ne_bot : g z ≠ ⊥ := hg.ne_bot z
    have hgz_ne_top : g z ≠ ⊤ := by
      intro htop
      obtain ⟨w₀, hw₀⟩ := hg.exists_ne_top
      have hw := hmax w₀
      rw [htop, EReal.sub_top, le_bot_iff] at hw
      rcases eq_or_ne (g w₀) ⊥ with hbot | hbot
      · exact hg.ne_bot w₀ hbot
      · rw [← EReal.coe_toReal hw₀ hbot, ← EReal.coe_sub] at hw
        exact EReal.coe_ne_bot _ hw
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g z = (r : EReal) :=
      ⟨(g z).toReal, (EReal.coe_toReal hgz_ne_top hgz_ne_bot).symm⟩
    rw [TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ (EuclideanSpace ℝ (Fin n))) hr]
    intro w
    have hw := hmax w
    simpa only [innerₗ_apply_apply, hr, ← EReal.coe_sub] using hw

/-! ### Proximal Gradient Mapping (`F_nat^α`), Step-Size Monotonicity, and `eqn:prox_to_fnat` -/

/-- The proximal gradient (natural residual) mapping `F_nat^α(x) = x - prox_{α φ}(x - α ∇ f(x))`
from `spp_article.tex:184`. -/
def naturalResidual {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal) (α : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x)

/-- Unfolded definition of `naturalResidual`. -/
theorem naturalResidual_def {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal) (α : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    naturalResidual gradF φ α x = x - TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x) := by rfl

@[simp, grind =]
theorem naturalResidual_apply {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal) (α : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    naturalResidual gradF φ α x = x - TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x) := by rfl

/-- Unit-step natural residual `F_nat(x) := F_nat^1(x)` (`spp_article.tex:186`). -/
def fNat {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  naturalResidual gradF φ 1 x

/-- Unfolded definition of `fNat`. -/
theorem fNat_def {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    fNat gradF φ x = naturalResidual gradF φ 1 x := by rfl

@[simp, grind =]
theorem fNat_apply {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    fNat gradF φ x = x - TauCeti.proximalMap φ 1 (x - gradF x) := by
  rw [fNat_def, naturalResidual_apply, NNReal.coe_one, one_smul]

/-- If `gradF` is `L`-Lipschitz (`L : ℝ≥0`) and `φ` is proper, convex, and lower semicontinuous,
then `naturalResidual gradF φ α` is `(2 + α * L)`-Lipschitz (`0 < α`). -/
theorem lipschitzWith_naturalResidual {n : ℕ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {L α : ℝ≥0}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hα : 0 < α) (hLip : LipschitzWith L gradF) :
    LipschitzWith (2 + α * L) (naturalResidual gradF φ α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, naturalResidual_apply, naturalResidual_apply]
  have hprox := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hα).dist_le_mul
    (x - (α : ℝ) • gradF x) (y - (α : ℝ) • gradF y)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hprox
  have hgrad := hLip.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hgrad
  have hinner : ‖(x - (α : ℝ) • gradF x) - (y - (α : ℝ) • gradF y)‖ ≤
      (1 + (α : ℝ) * L) * ‖x - y‖ := by
    calc ‖(x - (α : ℝ) • gradF x) - (y - (α : ℝ) • gradF y)‖
        = ‖(x - y) - (α : ℝ) • (gradF x - gradF y)‖ := by congr 1; module
      _ ≤ ‖x - y‖ + ‖(α : ℝ) • (gradF x - gradF y)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + (α : ℝ) * ‖gradF x - gradF y‖ := by
          rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
      _ ≤ ‖x - y‖ + (α : ℝ) * (L * ‖x - y‖) := by gcongr
      _ = (1 + (α : ℝ) * L) * ‖x - y‖ := by ring
  calc ‖(x - TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x)) -
          (y - TauCeti.proximalMap φ α (y - (α : ℝ) • gradF y))‖
      = ‖(x - y) - (TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x) -
          TauCeti.proximalMap φ α (y - (α : ℝ) • gradF y))‖ := by congr 1; module
    _ ≤ ‖x - y‖ + ‖TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x) -
          TauCeti.proximalMap φ α (y - (α : ℝ) • gradF y)‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + (1 + (α : ℝ) * L) * ‖x - y‖ := add_le_add_right (hprox.trans hinner) _
    _ = ((2 + α * L : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast; ring

/-- Lipschitz continuity (`2 + L`) of the unit-step natural residual `fNat` (`spp_article.tex:186`).
-/
theorem lipschitzWith_fNat {n : ℕ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {L : ℝ≥0}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hLip : LipschitzWith L gradF) :
    LipschitzWith (2 + L) (fNat gradF φ) := by
  have heq : fNat gradF φ = naturalResidual gradF φ 1 := funext (fNat_def gradF φ)
  rw [heq]
  simpa only [one_mul] using lipschitzWith_naturalResidual hφ hconv hlsc zero_lt_one hLip

/-- Helper: proximal subdifferential monotonicity inequality comparing two step sizes `0 < α₁ ≤ α₂`
for `p₁ = prox_{α₁ φ}(x - α₁ g)` and `p₂ = prox_{α₂ φ}(x - α₂ g)`.
Following Nesterov (2013, Lemma 2), with `d₁ = x - p₁` and `d₂ = x - p₂`, we obtain
`⟪d₂ - d₁, α₂⁻¹ • d₂ - α₁⁻¹ • d₁⟫ ≤ 0`. -/
private lemma proximal_step_comparison {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α₁ α₂ : ℝ≥0} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (x g : EuclideanSpace ℝ (Fin n)) :
    let d₁ := x - TauCeti.proximalMap φ α₁ (x - (α₁ : ℝ) • g)
    let d₂ := x - TauCeti.proximalMap φ α₂ (x - (α₂ : ℝ) • g)
    ⟪d₂ - d₁, (α₂ : ℝ)⁻¹ • d₂ - (α₁ : ℝ)⁻¹ • d₁⟫_ℝ ≤ 0 := by
  intro d₁ d₂
  set p₁ := TauCeti.proximalMap φ α₁ (x - (α₁ : ℝ) • g)
  set p₂ := TauCeti.proximalMap φ α₂ (x - (α₂ : ℝ) • g)
  have hp₁ := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hα₁ (x - (α₁ : ℝ) • g)
  have hp₂ := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hα₂ (x - (α₂ : ℝ) • g)
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) hp₁ hp₂
  have h1 : (α₁ : ℝ)⁻¹ • (x - (α₁ : ℝ) • g - p₁) = (α₁ : ℝ)⁻¹ • d₁ - g := by
    have hα₁' : ((α₁ : ℝ)) ≠ 0 := (NNReal.coe_pos.mpr hα₁).ne'
    ext i; simp only [d₁, p₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hα₁']; ring
  have h2 : (α₂ : ℝ)⁻¹ • (x - (α₂ : ℝ) • g - p₂) = (α₂ : ℝ)⁻¹ • d₂ - g := by
    have hα₂' : ((α₂ : ℝ)) ≠ 0 := (NNReal.coe_pos.mpr hα₂).ne'
    ext i; simp only [d₂, p₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hα₂']; ring
  change innerₗ (EuclideanSpace ℝ (Fin n)) (p₂ - p₁) _ ≤
    innerₗ (EuclideanSpace ℝ (Fin n)) (p₂ - p₁) _ at hmono
  rw [h1, h2, innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hdiff : p₂ - p₁ = -(d₂ - d₁) := by
    simp only [d₁, d₂, p₁, p₂]; abel
  rw [hdiff, inner_neg_left, inner_neg_left] at hmono
  have hsub : ⟪d₂ - d₁, (α₂ : ℝ)⁻¹ • d₂ - (α₁ : ℝ)⁻¹ • d₁⟫_ℝ =
      ⟪d₂ - d₁, (α₂ : ℝ)⁻¹ • d₂ - g⟫_ℝ - ⟪d₂ - d₁, (α₁ : ℝ)⁻¹ • d₁ - g⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  linarith

/-- Step-size monotonicity (Ghadimi-Lan / Nesterov Lemma 2): for `0 < α₁ ≤ α₂`,
`‖F_nat^{α₁}(x)‖ ≤ ‖F_nat^{α₂}(x)‖`. -/
theorem norm_naturalResidual_mono {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α₁ α₂ : ℝ≥0} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖naturalResidual gradF φ α₁ x‖ ≤ ‖naturalResidual gradF φ α₂ x‖ := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hle
  have hα₁' : (0 : ℝ) < α₁ := NNReal.coe_pos.mpr hα₁
  have hα₂' : (0 : ℝ) < α₂ := NNReal.coe_pos.mpr hα₂
  have hle' : (α₁ : ℝ) ≤ (α₂ : ℝ) := hle
  set d₁ := naturalResidual gradF φ α₁ x
  set d₂ := naturalResidual gradF φ α₂ x
  have hcmp := proximal_step_comparison hφ hconv hlsc hα₁ hα₂ x (gradF x)
  change ⟪d₂ - d₁, (α₂ : ℝ)⁻¹ • d₂ - (α₁ : ℝ)⁻¹ • d₁⟫_ℝ ≤ 0 at hcmp
  have hmul := mul_nonpos_of_nonneg_of_nonpos hα₂'.le hcmp
  have hdecomp : (α₂ : ℝ) * ⟪d₂ - d₁, (α₂ : ℝ)⁻¹ • d₂ - (α₁ : ℝ)⁻¹ • d₁⟫_ℝ =
      (‖d₂‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) + ((α₂ : ℝ) / (α₁ : ℝ)) * (‖d₁‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d₂ d₁]
    field_simp [hα₁'.ne', hα₂'.ne']
    ring
  rw [hdecomp] at hmul
  have hcauchy : ⟪d₁, d₂⟫_ℝ ≤ ‖d₁‖ * ‖d₂‖ := real_inner_le_norm d₁ d₂
  have hratio : (1 : ℝ) ≤ (α₂ : ℝ) / (α₁ : ℝ) := (one_le_div hα₁').mpr hle'
  refine le_of_not_gt fun hgt ↦ ?_
  have hd1_pos : 0 < ‖d₁‖ := lt_of_le_of_lt (norm_nonneg _) hgt
  have hsq_pos : 0 < ‖d₁‖ ^ 2 - ⟪d₁, d₂⟫_ℝ := by
    have hmul_lt : ‖d₁‖ * ‖d₂‖ < ‖d₁‖ ^ 2 := by nlinarith
    linarith
  have hcomb : (‖d₂‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) + 1 * (‖d₁‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) ≤
      (‖d₂‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) + ((α₂ : ℝ) / (α₁ : ℝ)) * (‖d₁‖ ^ 2 - ⟪d₁, d₂⟫_ℝ) := by
    gcongr
  have hnorm_sq : ‖d₂‖ ^ 2 + ‖d₁‖ ^ 2 - 2 * ⟪d₁, d₂⟫_ℝ ≤ 0 := by linarith
  have hnonneg : ‖d₂ - d₁‖ ^ 2 = ‖d₂‖ ^ 2 - 2 * ⟪d₂, d₁⟫_ℝ + ‖d₁‖ ^ 2 := norm_sub_sq_real d₂ d₁
  have hsq_le : ‖d₂ - d₁‖ ^ 2 ≤ 0 := by
    have hcomm : ⟪d₂, d₁⟫_ℝ = ⟪d₁, d₂⟫_ℝ := real_inner_comm d₁ d₂
    linarith
  have heq : ‖d₂ - d₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hdeq : d₂ = d₁ := sub_eq_zero.mp (norm_eq_zero.mp heq)
  rw [hdeq] at hgt
  exact lt_irrefl _ hgt

/-- Scaled step-size antitonicity (Nesterov Lemma 2 / Drusvyatskiy-Lewis Theorem 3.5):
for `0 < α₁ ≤ α₂`, `α₂⁻¹ * ‖F_nat^{α₂}(x)‖ ≤ α₁⁻¹ * ‖F_nat^{α₁}(x)‖`. -/
theorem div_norm_naturalResidual_anti {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α₁ α₂ : ℝ≥0} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    (α₂ : ℝ)⁻¹ * ‖naturalResidual gradF φ α₂ x‖ ≤
      (α₁ : ℝ)⁻¹ * ‖naturalResidual gradF φ α₁ x‖ := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hle
  have hα₁' : (0 : ℝ) < α₁ := NNReal.coe_pos.mpr hα₁
  have hα₂' : (0 : ℝ) < α₂ := NNReal.coe_pos.mpr hα₂
  have hle' : (α₁ : ℝ) ≤ (α₂ : ℝ) := hle
  set d₁ := naturalResidual gradF φ α₁ x
  set d₂ := naturalResidual gradF φ α₂ x
  set g₁ := (α₁ : ℝ)⁻¹ • d₁
  set g₂ := (α₂ : ℝ)⁻¹ • d₂
  have hcmp := proximal_step_comparison hφ hconv hlsc hα₁ hα₂ x (gradF x)
  change ⟪d₂ - d₁, g₂ - g₁⟫_ℝ ≤ 0 at hcmp
  have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα₂'.le) hcmp
  have hrewrite : (α₂ : ℝ)⁻¹ * ⟪d₂ - d₁, g₂ - g₁⟫_ℝ =
      ⟪g₂, g₂ - g₁⟫_ℝ - ((α₁ : ℝ) / (α₂ : ℝ)) * ⟪g₁, g₂ - g₁⟫_ℝ := by
    have hd1 : (α₂ : ℝ)⁻¹ • d₁ = ((α₁ : ℝ) / (α₂ : ℝ)) • g₁ := by
      simp only [g₁, smul_smul]; congr 1; field_simp [hα₁'.ne', hα₂'.ne']
    rw [← real_inner_smul_left, smul_sub]
    change ⟪g₂ - (α₂ : ℝ)⁻¹ • d₁, g₂ - g₁⟫_ℝ = _
    rw [hd1, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [hrewrite] at hmul
  have hexpand : ⟪g₂, g₂ - g₁⟫_ℝ - ((α₁ : ℝ) / (α₂ : ℝ)) * ⟪g₁, g₂ - g₁⟫_ℝ =
      (‖g₂‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) + ((α₁ : ℝ) / (α₂ : ℝ)) * (‖g₁‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) := by
    rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm g₁ g₂]
    ring
  rw [hexpand] at hmul
  have hnorm_g1 : ‖g₁‖ = (α₁ : ℝ)⁻¹ * ‖d₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα₁'.le)]
  have hnorm_g2 : ‖g₂‖ = (α₂ : ℝ)⁻¹ * ‖d₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα₂'.le)]
  rw [← hnorm_g1, ← hnorm_g2]
  have hcauchy : ⟪g₂, g₁⟫_ℝ ≤ ‖g₂‖ * ‖g₁‖ := real_inner_le_norm g₂ g₁
  refine le_of_not_gt fun hgt ↦ ?_
  have hg2_pos : 0 < ‖g₂‖ := lt_of_le_of_lt (norm_nonneg _) hgt
  have hpos1 : 0 < ‖g₂‖ ^ 2 - ⟪g₂, g₁⟫_ℝ := by
    have : ‖g₂‖ * ‖g₁‖ < ‖g₂‖ ^ 2 := by nlinarith
    linarith
  have hratio_le : (α₁ : ℝ) / (α₂ : ℝ) ≤ 1 := (div_le_one hα₂').mpr hle'
  rcases le_or_gt (0 : ℝ) (‖g₁‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) with hnn | hneg
  · have hpos_r : 0 < (α₁ : ℝ) / (α₂ : ℝ) := div_pos hα₁' hα₂'
    nlinarith
  · have hstep : 1 * (‖g₁‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) ≤
        (α₁ : ℝ) / (α₂ : ℝ) * (‖g₁‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) :=
      mul_le_mul_of_nonpos_right hratio_le hneg.le
    have hdiff_sq : ‖g₂ - g₁‖ ^ 2 = ‖g₂‖ ^ 2 - 2 * ⟪g₂, g₁⟫_ℝ + ‖g₁‖ ^ 2 := norm_sub_sq_real g₂ g₁
    have hge_zero : 0 ≤ ‖g₂ - g₁‖ ^ 2 := sq_nonneg _
    have hle_zero : (‖g₂‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) + (‖g₁‖ ^ 2 - ⟪g₂, g₁⟫_ℝ) ≤ 0 := by linarith
    have hle_diff : ‖g₂ - g₁‖ ^ 2 ≤ 0 := by linarith
    have heq_norm : ‖g₂ - g₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hle_diff hge_zero)
    have hge_eq : g₂ = g₁ := sub_eq_zero.mp (norm_eq_zero.mp heq_norm)
    rw [hge_eq] at hgt
    exact lt_irrefl _ hgt

/-- Relation between the variable-metric deterministic proximal step `x̄ = prox_{α ψ}^{I + α M}(x)`
and the natural residuals (`eqn:prox_to_fnat`, `spp_article.tex:1262-1267`):
if `‖gradF y - gradF z‖ ≤ L * ‖y - z‖`, `‖M‖ ≤ Mbar`, and `(L + Mbar) * α ≤ 1`, then
`(1 - (L + Mbar) * α) * ‖F_nat^α(x)‖ ≤ ‖x̄ - x‖`. -/
theorem norm_proxMetric_composite_ge_naturalResidual {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {M : Matrix (Fin n) (Fin n) ℝ}
    {L Mbar α : ℝ≥0} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradF z)) z)
    (hLip : ∀ y z, ‖gradF y - gradF z‖ ≤ L * ‖y - z‖)
    (hM : M.PosSemidef) (hM_norm : ∀ v, ‖M.toEuclideanLin v‖ ≤ Mbar * ‖v‖)
    (hwc : ConvexOn ℝ Set.univ (fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2))
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    let xBar := proxMetric (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z))
      (1 + (α : ℝ) • M) x
    (1 - ((L : ℝ) + Mbar) * α) * ‖naturalResidual gradF φ α x‖ ≤ ‖xBar - x‖ := by
  intro xBar
  have hchar := (eq_proxMetric_composite_iff_eq_proximalMap hf hM hwc hφ hconv hlsc hα
    (x := x) (p := xBar)).mp rfl
  have hnonexp := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hα).dist_le_mul
    (x - (α : ℝ) • gradF x) (x - (α : ℝ) • gradF xBar - (α : ℝ) • M.toEuclideanLin (xBar - x))
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hchar] at hnonexp
  set p := TauCeti.proximalMap φ α (x - (α : ℝ) • gradF x)
  have hinner : ‖(x - (α : ℝ) • gradF x) -
      (x - (α : ℝ) • gradF xBar - (α : ℝ) • M.toEuclideanLin (xBar - x))‖ ≤
      ((L : ℝ) + Mbar) * α * ‖xBar - x‖ := by
    have hvec : (x - (α : ℝ) • gradF x) -
        (x - (α : ℝ) • gradF xBar - (α : ℝ) • M.toEuclideanLin (xBar - x)) =
        (α : ℝ) • (gradF xBar - gradF x + M.toEuclideanLin (xBar - x)) := by
      rw [smul_add, smul_sub]; abel
    rw [hvec, norm_smul, Real.norm_of_nonneg α.coe_nonneg]
    calc (α : ℝ) * ‖gradF xBar - gradF x + M.toEuclideanLin (xBar - x)‖
        ≤ (α : ℝ) * (‖gradF xBar - gradF x‖ + ‖M.toEuclideanLin (xBar - x)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (α : ℝ) * (L * ‖xBar - x‖ + Mbar * ‖xBar - x‖) := by
          gcongr
          · exact hLip xBar x
          · exact hM_norm (xBar - x)
      _ = ((L : ℝ) + Mbar) * α * ‖xBar - x‖ := by ring
  have hfnat : ‖naturalResidual gradF φ α x‖ ≤ ‖xBar - x‖ + ‖p - xBar‖ := by
    rw [naturalResidual_apply]
    calc ‖x - p‖ = ‖(x - xBar) + (xBar - p)‖ := by congr 1; abel
      _ ≤ ‖x - xBar‖ + ‖xBar - p‖ := norm_add_le _ _
      _ = ‖xBar - x‖ + ‖p - xBar‖ := by rw [norm_sub_rev x xBar, norm_sub_rev xBar p]
  have hp_sub : ‖p - xBar‖ ≤ ((L : ℝ) + Mbar) * α * ‖xBar - x‖ := hnonexp.trans hinner
  set c : ℝ := ((L : ℝ) + Mbar) * α
  have hc_nonneg : 0 ≤ c := by positivity
  have h1 : ‖naturalResidual gradF φ α x‖ - c * ‖naturalResidual gradF φ α x‖ ≤
      ‖xBar - x‖ + ‖p - xBar‖ - c * ‖naturalResidual gradF φ α x‖ :=
    sub_le_sub_right hfnat _
  have h2 : ‖naturalResidual gradF φ α x‖ ≤ ‖xBar - x‖ + c * ‖xBar - x‖ := by linarith
  have hsplit : (1 - c) * ‖naturalResidual gradF φ α x‖ =
      ‖naturalResidual gradF φ α x‖ - c * ‖naturalResidual gradF φ α x‖ := by ring
  -- Wait: if c * ‖xBar - x‖ ≥ ‖p - xBar‖, we just use:
  -- ‖naturalResidual‖ ≤ ‖xBar - x‖ + ‖p - xBar‖ ≤ (1 + c) ‖xBar - x‖?
  -- Wait: (1 - c)(1 + c) = 1 - c² ≤ 1! That proves (1 - c) * ‖naturalResidual‖ ≤ ‖xBar - x‖!
  rw [hsplit]
  by_cases hc1 : 1 ≤ c
  · have hnonpos : (1 - c) * ‖naturalResidual gradF φ α x‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc1) (norm_nonneg _)
    linarith [norm_nonneg (xBar - x)]
  · have hc_lt : c < 1 := lt_of_not_ge hc1
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    have hmul := mul_le_mul_of_nonneg_left h2 h1c_pos.le
    have hquad : (1 - c) * (‖xBar - x‖ + c * ‖xBar - x‖) = (1 - c ^ 2) * ‖xBar - x‖ := by ring
    have hle1 : (1 - c ^ 2) * ‖xBar - x‖ ≤ 1 * ‖xBar - x‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) (norm_nonneg _)
    linarith

/-- Scaled step-size corollary of `norm_proxMetric_composite_ge_naturalResidual`
(`eqn:prox_to_fnat`, `spp_article.tex:1266`): when `α ≤ 1`,
`(1 - (L + Mbar) * α) * α * ‖fNat gradF φ x‖ ≤ ‖x̄ - x‖`. -/
theorem norm_proxMetric_composite_ge_fNat {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {M : Matrix (Fin n) (Fin n) ℝ}
    {L Mbar α : ℝ≥0} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradF z)) z)
    (hLip : ∀ y z, ‖gradF y - gradF z‖ ≤ L * ‖y - z‖)
    (hM : M.PosSemidef) (hM_norm : ∀ v, ‖M.toEuclideanLin v‖ ≤ Mbar * ‖v‖)
    (hwc : ConvexOn ℝ Set.univ (fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2))
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hstep : ((L : ℝ) + Mbar) * α < 1) (x : EuclideanSpace ℝ (Fin n)) :
    let xBar := proxMetric (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z))
      (1 + (α : ℝ) • M) x
    (1 - ((L : ℝ) + Mbar) * α) * α * ‖fNat gradF φ x‖ ≤ ‖xBar - x‖ := by
  intro xBar
  have h1 := norm_proxMetric_composite_ge_naturalResidual hf hLip hM hM_norm hwc hφ hconv hlsc hα x
  have hanti := div_norm_naturalResidual_anti gradF hφ hconv hlsc hα hα1 x
  rw [NNReal.coe_one, inv_one, one_mul] at hanti
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hfnat_ge : (α : ℝ) * ‖fNat gradF φ x‖ ≤ ‖naturalResidual gradF φ α x‖ := by
    rw [fNat_def]
    calc (α : ℝ) * ‖naturalResidual gradF φ 1 x‖
        ≤ (α : ℝ) * ((α : ℝ)⁻¹ * ‖naturalResidual gradF φ α x‖) := by gcongr
      _ = ‖naturalResidual gradF φ α x‖ := by field_simp [hα'.ne']
  have hpos_eta : 0 ≤ 1 - ((L : ℝ) + Mbar) * α := sub_nonneg.mpr hstep.le
  calc (1 - ((L : ℝ) + Mbar) * α) * α * ‖fNat gradF φ x‖
      = (1 - ((L : ℝ) + Mbar) * α) * ((α : ℝ) * ‖fNat gradF φ x‖) := by ring
    _ ≤ (1 - ((L : ℝ) + Mbar) * α) * ‖naturalResidual gradF φ α x‖ := by gcongr
    _ ≤ ‖xBar - x‖ := h1

/-! ### Proposition 4.1: Symmetry and Positive Semidefiniteness of `∂ prox_{α φ}(x)` -/

private lemma fderiv_proximalMap_isSymm_and_posSemidef {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ (TauCeti.proximalMap φ α) y) :
    (∀ v w, ⟪fderiv ℝ (TauCeti.proximalMap φ α) y v, w⟫_ℝ =
        ⟪v, fderiv ℝ (TauCeti.proximalMap φ α) y w⟫_ℝ) ∧
      (∀ v, 0 ≤ ⟪v, fderiv ℝ (TauCeti.proximalMap φ α) y v⟫_ℝ) := by
  set P := TauCeti.proximalMap φ α
  set E := moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1
  have hE_grad : ∀ z, HasGradientAt E (z - P z) z :=
    hasGradientAt_moreauEnvMetric_scaleEReal hφ hconv hlsc hα
  have hE_grad_eq : ∇ E = fun z ↦ z - P z := funext fun z ↦ (hE_grad z).gradient
  have hpos : ∀ v, 0 ≤ ⟪v, fderiv ℝ P y v⟫_ℝ := by
    intro v
    have hline : HasDerivAt (fun t : ℝ ↦ P (y + t • v)) (fderiv ℝ P y v) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hy0 : HasFDerivAt P (fderiv ℝ P y) (y + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hy.hasFDerivAt
      exact hy0.comp_hasDerivAt 0 hid
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (P (y + t • v) - P y)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ P y v)) := by
      have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
      have heq_slope : slope (fun t : ℝ ↦ P (y + t • v)) 0 =
          fun t : ℝ ↦ t⁻¹ • (P (y + t • v) - P y) := by
        funext t; simp [slope, vsub_eq_sub, zero_smul, add_zero, sub_zero]
      rwa [heq_slope] at hslope
    have hinner : Tendsto (fun t : ℝ ↦ ⟪v, t⁻¹ • (P (y + t • v) - P y)⟫_ℝ) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪v, fderiv ℝ P y v⟫_ℝ) :=
      ((innerSL ℝ v).continuous.tendsto _).comp htend
    have hnn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪v, t⁻¹ • (P (y + t • v) - P y)⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hfn := TauCeti.norm_proximalMap_sub_sq_le_inner hφ hconv hlsc hα (y + t • v) y
      have hsub : y + t • v - y = t • v := add_sub_cancel_left y (t • v)
      rw [hsub, real_inner_smul_right] at hfn
      have h1 : 0 ≤ t * ⟪P (y + t • v) - P y, v⟫_ℝ := (sq_nonneg _).trans hfn
      have h2 : 0 ≤ ⟪P (y + t • v) - P y, v⟫_ℝ := nonneg_of_mul_nonneg_right h1 ht
      rw [real_inner_comm] at h2
      rw [real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr ht.le) h2
    exact ge_of_tendsto hinner hnn
  have hsymm : ∀ v w, ⟪fderiv ℝ P y v, w⟫_ℝ = ⟪v, fderiv ℝ P y w⟫_ℝ := by
    have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun z ↦ (hE_grad z).differentiableAt)
      (by
        rw [hE_grad_eq]
        exact (hasFDerivAt_id y).sub hy.hasFDerivAt)
    intro v w
    have hvw := hsym v w
    change ⟪(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - fderiv ℝ P y) v, w⟫_ℝ =
      ⟪v, (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - fderiv ℝ P y) w⟫_ℝ at hvw
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right] at hvw
    linarith
  exact ⟨hsymm, hpos⟩

/-- Proposition (`prop:prox_phi_semidef`, `spp_article.tex:397-400`):
For proper closed convex `φ`, `α > 0`, and `x ∈ ℝ^n`, every operator `U ∈ ∂ prox_{α φ}(x)`
(represented in `VariationalAnalysis.clarkeJacobian`) is symmetric (`⟪U v, w⟫ = ⟪v, U w⟫`) and
positive semidefinite (`0 ≤ ⟪v, U v⟫`), and hence its Euclidean matrix representation is
`Matrix.PosSemidef`. -/
theorem clarkeJacobian_proximalMap_isSymm_and_posSemidef {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) {U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap φ α) x) :
    (∀ v w, ⟪U v, w⟫_ℝ = ⟪v, U w⟫_ℝ) ∧
      (∀ v, 0 ≤ ⟪v, U v⟫_ℝ) ∧
      (VariationalAnalysis.euclideanCLMToMatrix n n U).PosSemidef := by
  let S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    {T | (∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ) ∧ ∀ v, 0 ≤ ⟪v, T v⟫_ℝ}
  have hS_conv : Convex ℝ S := by
    intro T₁ hT₁ T₂ hT₂ a b ha hb _
    refine ⟨fun v w ↦ ?_, fun v ↦ ?_⟩
    · simp only [add_apply, smul_apply,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hT₁.1 v w, hT₂.1 v w]
    · simp only [add_apply, smul_apply,
        inner_add_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg ha (hT₁.2 v)) (mul_nonneg hb (hT₂.2 v))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        ∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_eq ?_ ?_
      · exact ((innerSL ℝ w).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous)).congr
          fun T ↦ by simp [real_inner_comm]
      · exact (innerSL ℝ v).continuous.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) w).continuous
    have h2 : IsClosed {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        ∀ v, 0 ≤ ⟪v, T v⟫_ℝ} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_le continuous_const
        ((innerSL ℝ v).continuous.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous)
    exact h1.inter h2
  have hB_sub : VariationalAnalysis.bouligandJacobian (TauCeti.proximalMap φ α) x ⊆ S := by
    rintro M ⟨u, _, hud, huf⟩
    have hmem : ∀ k, fderiv ℝ (TauCeti.proximalMap φ α) (u k) ∈ S := fun k ↦
      fderiv_proximalMap_isSymm_and_posSemidef hφ hconv hlsc hα (hud k)
    exact hS_closed.mem_of_tendsto huf (Eventually.of_forall hmem)
  have hU_mem : U ∈ S := convexHull_min hB_sub hS_conv hU
  refine ⟨hU_mem.1, hU_mem.2, ?_⟩
  set A := VariationalAnalysis.euclideanCLMToMatrix n n U
  have hA_apply (v : EuclideanSpace ℝ (Fin n)) :
      (A *ᵥ v.ofLp) = (U v).ofLp := by
    have h := VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply A v
    simpa [A] using h.symm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have hij : Aᴴ i j = A j i := by simp [Matrix.conjTranspose_apply]
    have hij2 := hU_mem.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    change Aᴴ i j = A i j
    rw [hij]
    have hA_ji : A j i = (VariationalAnalysis.euclideanCLMToMatrix n n U) j i := rfl
    have hA_ij : A i j = (VariationalAnalysis.euclideanCLMToMatrix n n U) i j := rfl
    rw [hA_ji, hA_ij, VariationalAnalysis.euclideanCLMToMatrix_apply,
      VariationalAnalysis.euclideanCLMToMatrix_apply]
    have hl : ⟪U (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        (U (EuclideanSpace.single i 1)).ofLp j := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [EuclideanSpace.single, hk]
      · simp
    have hr : ⟪EuclideanSpace.single i (1 : ℝ), U (EuclideanSpace.single j 1)⟫_ℝ =
        (U (EuclideanSpace.single j 1)).ofLp i := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [EuclideanSpace.single, Ne.symm hk]
      · simp
    rw [hl, hr] at hij2
    exact hij2
  · set xLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hv_eq : star v ⬝ᵥ (A *ᵥ v) = ⟪xLp, U xLp⟫_ℝ := by
      simp only [star_trivial]
      rw [hA_apply xLp, PiLp.inner_apply]
      simp [dotProduct, xLp, mul_comm]
    rw [hv_eq]
    exact hU_mem.2 xLp

/-! ### Lemma A.1 (`lem:conjugate_deriv`): Second-Order Smoothness of `h*` -/

/-- Appendix Lemma (`lem:conjugate_deriv`, `spp_article.tex:915-920`):
If `h : ℝ^n → ℝ` is `μ`-strongly convex (`0 < μ`) and `C²`, and `zStar(x)` denotes the unique
maximizer of `z ↦ ⟪x, z⟫ - h z`, then the real Fenchel conjugate `h*` is `C²` on `ℝ^n` and for
every `x : ℝ^n`,
1. `(h* x).toReal = ⟪x, zStar x⟫ - h (zStar x)`,
2. `gradient (fun y ↦ (h* y).toReal) x = zStar x`,
3. `hessianMatrix b (fun y ↦ (h* y).toReal) x = (hessianMatrix b h (zStar x))⁻¹`,
where `b = EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem conjugateDeriv_c2 {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hstr : StrongConvexOn Set.univ μ h) (hc2 : ContDiff ℝ 2 h) :
    let hStar : EuclideanSpace ℝ (Fin n) → EReal :=
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (h z : EReal))
    let hStarR : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (hStar x).toReal
    ∃ zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ x, hStar x ≠ ⊥ ∧ hStar x ≠ ⊤) ∧
      ContDiff ℝ 2 hStarR ∧
      (∀ x z, z = zStar x ↔ IsMaxOn (fun w ↦ ⟪x, w⟫_ℝ - h w) Set.univ z) ∧
      (∀ x, hStarR x = ⟪x, zStar x⟫_ℝ - h (zStar x)) ∧
      (∀ x, ∇ hStarR x = zStar x) ∧
      (∀ x, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) hStarR x =
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) h (zStar x))⁻¹) := by
  intro hStar hStarR
  have hprop : TauCeti.IsProper (fun z ↦ (h z : EReal)) := TauCeti.isProper_coe h
  have hcont : Continuous h := hc2.continuous
  have hlsc : LowerSemicontinuous (fun z ↦ (h z : EReal)) :=
    (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hstr_e : TauCeti.IsStrongConvexEReal μ (fun z ↦ (h z : EReal)) :=
    TauCeti.isStrongConvexEReal_coe hstr
  obtain ⟨_, _, _, hfin, gradStar, _, hmax_char⟩ :=
    fenchelConjugate_prop_strongly_convex hμ hprop hlsc hstr_e
  have hsc_e : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ (h z : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.2 hstr
  have hprop_pot : VariationalAnalysis.IsProperPotential (fun z ↦ (h z : EReal)) :=
    (VariationalAnalysis.isProperPotential_iff (E := EuclideanSpace ℝ (Fin n))).2
      ⟨hprop.ne_bot, hprop.exists_ne_top⟩
  have hconv_ep : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (h p.1 : EReal) ≤ p.2} :=
    hsc_e.convex_epigraph hμ.le
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hprop_pot hconv_ep hlsc hμ hsc_e
  have hgradStar_eq : gradStar = ∇ hStarR := funext fun x ↦ by
    have hmax_all : ∀ w z, z = gradStar w ↔
        IsMaxOn (fun u ↦ (⟪u, w⟫_ℝ : EReal) - (h u : EReal)) Set.univ z := hmax_char
    have hgrad_m : ∀ u, (⟪u, x⟫_ℝ : EReal) - (h u : EReal) ≤
        (⟪∇ hStarR x, x⟫_ℝ : EReal) - (h (∇ hStarR x) : EReal) := by
      have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        hconv_ep hlsc hprop.ne_bot
      have hx_sub : ∇ hStarR x ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hStar x := by
        rw [hspec.2.2.2.1 x]; exact Set.mem_singleton _
      have hx_sub_flip : ∇ hStarR x ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))).flip hStar x := by
        rwa [flip_innerₗ]
      have hbi_z : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))).flip
          hStar (∇ hStarR x) = (h (∇ hStarR x) : EReal) := by
        simpa only [flip_innerₗ] using congrFun hbi (∇ hStarR x)
      have hz_sub : x ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (h z : EReal)) (∇ hStarR x) :=
        (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
          hbi_z).1 hx_sub_flip
      have hfy := TauCeti.fenchelConjugate_eq_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin n))) hz_sub
      intro u
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (h z : EReal)) u x
      rw [innerₗ_apply_apply] at hle hfy
      exact hle.trans_eq hfy
    exact ((hmax_all x (∇ hStarR x)).2 (isMaxOn_univ_iff.2 hgrad_m)).symm
  have hstrict : StrictConvexOn ℝ Set.univ h := hstr.strictConvexOn hμ
  have hdiff : Differentiable ℝ h := hc2.differentiable (by norm_num)
  have hmax_real (x z : EuclideanSpace ℝ (Fin n)) :
      z = ∇ hStarR x ↔ IsMaxOn (fun w ↦ ⟪x, w⟫_ℝ - h w) Set.univ z := by
    have h1 := hmax_char x z
    rw [hgradStar_eq] at h1
    refine h1.trans ?_
    simp only [isMaxOn_univ_iff, real_inner_comm]
    refine forall_congr' fun w ↦ ?_
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hval (x : EuclideanSpace ℝ (Fin n)) : hStarR x = ⟪x, ∇ hStarR x⟫_ℝ - h (∇ hStarR x) := by
    have hx_max := (hmax_real x (∇ hStarR x)).1 rfl
    have hle : hStar x ≤ ((⟪x, ∇ hStarR x⟫_ℝ - h (∇ hStarR x) : ℝ) : EReal) :=
      TauCeti.fenchelConjugate_le (innerₗ _) fun w ↦ by
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        rw [real_inner_comm x w]
        exact isMaxOn_univ_iff.1 hx_max w
    have hge : ((⟪x, ∇ hStarR x⟫_ℝ - h (∇ hStarR x) : ℝ) : EReal) ≤ hStar x := by
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (h z : EReal)) (∇ hStarR x) x
      rwa [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub] at hsub
    have heq := le_antisymm hle hge
    dsimp only [hStarR]
    rw [heq, EReal.toReal_coe]
  have hinv_grad (x : EuclideanSpace ℝ (Fin n)) : ∇ h (∇ hStarR x) = x := by
    have hx_max := (hmax_real x (∇ hStarR x)).1 rfl
    have hmin : IsMinOn (fun w ↦ h w - ⟪x, w⟫_ℝ) Set.univ (∇ hStarR x) := by
      rw [isMinOn_univ_iff]; intro w
      have := isMaxOn_univ_iff.1 hx_max w; linarith
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) (∇ hStarR x) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫_ℝ) =
          ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) := by
        funext w; rw [InnerProductSpace.toDual_apply_apply]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x).hasFDerivAt
    have hderiv := ((hdiff (∇ hStarR x)).hasGradientAt.hasFDerivAt).sub hlin
    have hloc : IsLocalMin (fun w ↦ h w - ⟪x, w⟫_ℝ) (∇ hStarR x) :=
      Filter.Eventually.of_forall fun w ↦ hmin (Set.mem_univ w)
    have h0 := hloc.hasFDerivAt_eq_zero hderiv
    exact (InnerProductSpace.toDual ℝ _).injective (by
      have hdiff_dual :
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ h (∇ hStarR x)) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x = 0 := by
        simpa [toDual_gradient] using h0
      exact sub_eq_zero.mp hdiff_dual)
  have hsurj : Set.range (∇ h) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    exact fun x ↦ ⟨∇ hStarR x, hinv_grad x⟩
  have hgrad_h_c1 : ContDiff ℝ 1 (∇ h) := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ h) := hc2.fderiv_right (m := 1) (by norm_num)
    have heq : ∇ h =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv ∘
          fderiv ℝ h := by
      funext w
      exact (InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp hfd
  have hcoerc (z : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
      μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator h z v, v⟫_ℝ := by
    set q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ h w - (μ / 2) * ‖w‖ ^ 2
    have hq_conv : ConvexOn ℝ Set.univ q := strongConvexOn_iff_convex.1 hstr
    have hq_diff : ∀ w, DifferentiableAt ℝ q w := fun w ↦
      (hdiff w).sub ((differentiableAt_id.norm_sq (𝕜 := ℝ)).const_mul (μ / 2))
    have hq_grad (w : EuclideanSpace ℝ (Fin n)) : ∇ q w = ∇ h w - μ • w := by
      have hfd1 := ((hdiff w).hasGradientAt.hasFDerivAt).sub
        ((TauCeti.hasGradientAt_mul_norm_sq_add μ 0 w).hasFDerivAt)
      rw [← map_sub] at hfd1
      have hfd2 : HasFDerivAt q (InnerProductSpace.toDual ℝ _ (∇ h w - μ • w)) w := by
        convert hfd1 using 2
        funext u; simp [q]
      exact hfd2.hasGradientAt.gradient.trans (LinearIsometryEquiv.symm_apply_apply _ _)
    have hq_grad_deriv : HasFDerivAt (∇ q)
        (TauCeti.hessianOperator h z -
          μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z := by
      have heq : ∇ q = fun w ↦ ∇ h w - μ • w := funext hq_grad
      rw [heq]
      have hh : HasFDerivAt (∇ h) (TauCeti.hessianOperator h z) z := by
        rw [← TauCeti.fderiv_gradient]
        exact (hgrad_h_c1.differentiable (by norm_num) z).hasFDerivAt
      have hid : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ μ • w)
          (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
        (hasFDerivAt_id z).const_smul μ
      exact hh.sub hid
    have hpos := hq_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
      (Eventually.of_forall hq_diff) hq_grad_deriv
    have hge := hpos.2 v
    change 0 ≤ ⟪(TauCeti.hessianOperator h z -
      μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v, v⟫_ℝ at hge
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hge
    linarith
  have hc2_dual : ContDiff ℝ 2 hStarR := by
    have hc1_grad : ContDiff ℝ 1 (∇ hStarR) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      set z := ∇ hStarR x
      let e := TauCeti.continuousLinearEquivOfCoercive hμ (hcoerc z)
      have hc2_z : ContDiffAt ℝ 2 h z := hc2.contDiffAt
      have hgrad_c1 : ContDiffAt ℝ 1 (∇ h) z := hgrad_h_c1.contDiffAt
      have hfd_h : HasFDerivAt (∇ h) (e : _ →L[ℝ] _) z := by
        rw [TauCeti.coe_continuousLinearEquivOfCoercive]
        exact hc2_z.hasStrictFDerivAt_gradient.hasFDerivAt
      have hloc_inv : ContDiffAt ℝ 1 (hgrad_c1.localInverse hfd_h (by norm_num)) (∇ h z) :=
        hgrad_c1.to_localInverse hfd_h (by norm_num)
      rw [hinv_grad x] at hloc_inv
      have hstr_z : HasStrictFDerivAt (∇ h) (e : _ →L[ℝ] _) z := by
        rw [TauCeti.coe_continuousLinearEquivOfCoercive]
        exact hc2_z.hasStrictFDerivAt_gradient
      have hev_left : ∀ᶠ w in 𝓝 x,
          ∇ hStarR w = hgrad_c1.localInverse hfd_h (by norm_num) w := by
        have hcont_star : ContinuousAt (∇ hStarR) x :=
          hspec.2.2.2.2.2.continuous.continuousAt
        have hev_li : ∀ᶠ u in 𝓝 z, hgrad_c1.localInverse hfd_h (by norm_num) (∇ h u) = u :=
          hstr_z.eventually_left_inverse
        have hpulled : ∀ᶠ w in 𝓝 x,
            hgrad_c1.localInverse hfd_h (by norm_num) (∇ h (∇ hStarR w)) = ∇ hStarR w :=
          hcont_star.eventually hev_li
        filter_upwards [hpulled] with w hw
        rw [hinv_grad w] at hw
        exact hw.symm
      exact hloc_inv.congr_of_eventuallyEq hev_left
    have hdiff_star : Differentiable ℝ hStarR := fun y ↦ (hspec.2.1 y).differentiableAt
    have hfderiv_star :
        fderiv ℝ hStarR =
          ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv ∘
            ∇ hStarR := by
      funext y
      exact toDual_gradient.symm
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ hStarR) := by
      rw [hfderiv_star]
      exact (InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.contDiff.comp hc1_grad
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hdiff_star, ?_, hfd_c1⟩
    intro htop
    simp at htop
  obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  refine ⟨∇ hStarR, fun x ↦ ⟨TauCeti.fenchelConjugate_ne_bot
    (innerₗ (EuclideanSpace ℝ (Fin n))) hz₀ x, hfin x⟩,
    hc2_dual, hmax_real, hval, fun _ ↦ rfl, fun x ↦ ?_⟩
  have hx_mem : x ∈ Set.range (∇ h) := hsurj ▸ Set.mem_univ x
  let e := TauCeti.continuousLinearEquivOfCoercive hμ (hcoerc (∇ hStarR x))
  have hc2_at : ContDiffAt ℝ 2 h (∇ hStarR x) := hc2.contDiffAt
  have hgrad_strict :
      HasStrictFDerivAt (∇ h) (e : _ →L[ℝ] _) (∇ hStarR x) := by
    rw [TauCeti.coe_continuousLinearEquivOfCoercive]
    exact hc2_at.hasStrictFDerivAt_gradient
  exact hstrict.hessianMatrix_fenchelConjugate_at_eq_inv
    (EuclideanSpace.basisFun (Fin n) ℝ) hdiff hx_mem (e := e) hgrad_strict

end Papers.arxiv_2204_00406
