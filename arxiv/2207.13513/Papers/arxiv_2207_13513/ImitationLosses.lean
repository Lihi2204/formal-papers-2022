module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v1), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2207_13513.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Imitation Losses for Combinatorial Optimization Layers

Generic decomposition of imitation learning losses for combinatorial optimization layers, convexity
and Danskin subgradients, S-SVM (via `VariationalAnalysis.charIndicator`), SPO+, Fenchel-Young
losses (via `VariationalAnalysis.fenchelYoungGap`) and perturbed Fenchel-Young losses, base-loss
upper bounds, and a diamond shortest-path polytope witness for `arXiv:2207.13513v1`.

## Main declarations

- `Papers.arxiv_2207_13513.genericImitationLoss`,
  `Papers.arxiv_2207_13513.convex_epigraph_genericImitationLoss`,
  `Papers.arxiv_2207_13513.convexOn_genericImitationLossReal`,
  `Papers.arxiv_2207_13513.mem_subdifferential_genericImitationLoss`: generic imitation loss.
- `Papers.arxiv_2207_13513.ssvmLoss`, `Papers.arxiv_2207_13513.spoPlusLoss`,
  `Papers.arxiv_2207_13513.fenchelYoungLoss`, `Papers.arxiv_2207_13513.perturbedAdditiveFYLoss`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeFYLoss`: specialized losses and subgradients.
- `Papers.arxiv_2207_13513.baseLoss_le_genericImitationLossReal`,
  `Papers.arxiv_2207_13513.diamondShortestPath_joint_witness`: base-loss bound and witness.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v1`):
, , ,
, ,
, , ,
, , , ,
.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13513

open Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal

section LossDefinitions

variable {d : ℕ}

/-- Auxiliary imitation loss $\ell(y, \bar{t}) + \langle \theta, y - \bar{y} \rangle -
(\Omega(y) - \Omega(\bar{y}))$. -/
noncomputable def auxImitationLoss {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ℓ y tBar + ⟪θ, y - yBar⟫_ℝ - ((Ω y).toReal - (Ω yBar).toReal)
theorem auxImitationLoss_def {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ y : EuclideanSpace ℝ (Fin d)) :
    auxImitationLoss ℓ Ω tBar yBar θ y =
      ℓ y tBar + ⟪θ, y - yBar⟫_ℝ - ((Ω y).toReal - (Ω yBar).toReal) := by rfl

/-- Decomposition of `auxImitationLoss` into base loss plus regularized objective gap. -/
theorem auxImitationLoss_eq_add_regularizedObj_sub {T : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ) (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T)
    (yBar θ y : EuclideanSpace ℝ (Fin d)) : auxImitationLoss ℓ Ω tBar yBar θ y =
      ℓ y tBar + (regularizedObj Ω θ y - regularizedObj Ω θ yBar) := by
  rw [auxImitationLoss_def, regularizedObj_def, regularizedObj_def, inner_sub_right]; ring

/-- Extended-real generic imitation loss over $\mathrm{dom}(\Omega)$, returning $+\infty$ when
$\bar{y} \notin \mathrm{dom}(\Omega)$ (matching Fenchel-Young losses off
$\mathrm{dom}(\Omega)$). -/
noncomputable def genericImitationLoss {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    EReal := by
  classical
  exact if yBar ∈ Convex.effectiveDomain Ω then
    ⨆ y ∈ Convex.effectiveDomain Ω, (auxImitationLoss ℓ Ω tBar yBar θ y : EReal)
  else ⊤
theorem genericImitationLoss_def {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    genericImitationLoss ℓ Ω tBar yBar θ = by
      classical
      exact if yBar ∈ Convex.effectiveDomain Ω then
        ⨆ y ∈ Convex.effectiveDomain Ω, (auxImitationLoss ℓ Ω tBar yBar θ y : EReal)
      else ⊤ := by rfl

@[simp]
theorem genericImitationLoss_of_mem {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} (tBar : T) {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    genericImitationLoss ℓ Ω tBar yBar θ =
      ⨆ y ∈ Convex.effectiveDomain Ω, (auxImitationLoss ℓ Ω tBar yBar θ y : EReal) := by
  classical
  simp [genericImitationLoss, hyBar]

@[simp]
theorem genericImitationLoss_of_notMem {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} (tBar : T) {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∉ Convex.effectiveDomain Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    genericImitationLoss ℓ Ω tBar yBar θ = ⊤ := by
  classical
  simp [genericImitationLoss, hyBar]

/-- Real-valued generic imitation loss via `sSup` over $\mathrm{dom}(\Omega)$. -/
noncomputable def genericImitationLossReal {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω)
theorem genericImitationLossReal_def {T : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    (Ω : EuclideanSpace ℝ (Fin d) → EReal) (tBar : T) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    genericImitationLossReal ℓ Ω tBar yBar θ =
      sSup (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω) := by rfl

/-- Structured support vector machine (S-SVM) loss over $\mathcal{V}$. -/
noncomputable def ssvmLoss (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (yBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V.sup' hV (fun y ↦ ℓ y yBar + ⟪θ, y - yBar⟫_ℝ)
theorem ssvmLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    ssvmLoss ℓ V hV yBar θ = V.sup' hV (fun y ↦ ℓ y yBar + ⟪θ, y - yBar⟫_ℝ) := by rfl

/-- Smart "predict, then optimize" surrogate loss $\mathcal{L}^{\mathrm{SPO+}}(\theta,
\bar{\theta})$. -/
noncomputable def spoPlusLoss (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θBar yBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪(2 : ℝ) • θ - θBar, f ((2 : ℝ) • θ - θBar)⟫_ℝ + ⟪θBar - (2 : ℝ) • θ, yBar⟫_ℝ
theorem spoPlusLoss_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θBar yBar θ : EuclideanSpace ℝ (Fin d)) : spoPlusLoss f θBar yBar θ =
      ⟪(2 : ℝ) • θ - θBar, f ((2 : ℝ) • θ - θBar)⟫_ℝ + ⟪θBar - (2 : ℝ) • θ, yBar⟫_ℝ := by rfl

/-- Fenchel-Young imitation loss $\Omega^*(\theta) + \Omega(\bar{y}) - \langle \theta, \bar{y}
\rangle$, defined via `VariationalAnalysis.fenchelYoungGap`. -/
noncomputable abbrev fenchelYoungLoss (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (yBar θ : EuclideanSpace ℝ (Fin d)) : EReal :=
  VariationalAnalysis.fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin d))) Ω yBar θ
theorem fenchelYoungLoss_def (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (yBar θ : EuclideanSpace ℝ (Fin d)) : fenchelYoungLoss Ω yBar θ =
      VariationalAnalysis.fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin d))) Ω yBar θ := rfl
theorem fenchelYoungLoss_eq_add_sub (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (yBar θ : EuclideanSpace ℝ (Fin d)) : fenchelYoungLoss Ω yBar θ =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Ω θ + Ω yBar -
        (⟪θ, yBar⟫_ℝ : EReal) := by
  rw [fenchelYoungLoss_def, VariationalAnalysis.fenchelYoungGap_def, add_comm (Ω yBar),
    innerₗ_apply_apply, real_inner_comm]

/-- Training-shifted Fenchel-Young loss estimator under additive Gaussian perturbation. -/
noncomputable def perturbedAdditiveFYLoss (ε : ℝ) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  perturbedAdditiveMaxObj ε V hV θ - ⟪θ, yBar⟫_ℝ
theorem perturbedAdditiveFYLoss_def (ε : ℝ) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    perturbedAdditiveFYLoss ε V hV yBar θ = perturbedAdditiveMaxObj ε V hV θ - ⟪θ, yBar⟫_ℝ := by rfl

/-- Training-shifted Fenchel-Young loss estimator under multiplicative log-normal perturbation. -/
noncomputable def perturbedMultiplicativeFYLoss (ε : ℝ) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  perturbedMultiplicativeMaxObj ε V hV θ - ⟪θ, yBar⟫_ℝ
theorem perturbedMultiplicativeFYLoss_def (ε : ℝ) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    perturbedMultiplicativeFYLoss ε V hV yBar θ =
      perturbedMultiplicativeMaxObj ε V hV θ - ⟪θ, yBar⟫_ℝ := by rfl

end LossDefinitions

/-! ### Convexity and Danskin subgradients of the generic imitation loss -/

section GenericProperties

variable {d : ℕ} {T : Type*}

/-- Agreement of `genericImitationLoss` and coerced `genericImitationLossReal` when
$\bar{y} \in \mathrm{dom}(\Omega)$ and `auxImitationLoss` is bounded above. -/
theorem genericImitationLoss_eq_coe_real {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (hbdd : BddAbove (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω)) :
    genericImitationLoss ℓ Ω tBar yBar θ = (genericImitationLossReal ℓ Ω tBar yBar θ : EReal) := by
  have hle : genericImitationLoss ℓ Ω tBar yBar θ ≤
      (genericImitationLossReal ℓ Ω tBar yBar θ : EReal) := by
    rw [genericImitationLoss_of_mem _ _ hyBar]
    exact iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨y, hy, rfl⟩)
  have hge₀ : (auxImitationLoss ℓ Ω tBar yBar θ yBar : EReal) ≤
      genericImitationLoss ℓ Ω tBar yBar θ := by
    rw [genericImitationLoss_of_mem _ _ hyBar]; exact le_iSup₂_of_le yBar hyBar le_rfl
  have hbot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge₀
  have htop := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  refine le_antisymm hle ?_
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff, genericImitationLossReal_def]
  refine csSup_le ⟨auxImitationLoss ℓ Ω tBar yBar θ yBar, yBar, hyBar, rfl⟩
    fun _ ⟨y, hy, hyeq⟩ ↦ ?_
  rw [← hyeq, ← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot,
    genericImitationLoss_of_mem _ _ hyBar]
  exact le_iSup₂_of_le y hy le_rfl

/-- Epigraph convexity of `genericImitationLoss` in $\theta$ as a supremum of affine functions
for $\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem convex_epigraph_genericImitationLoss (ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ)
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} (tBar : T) {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      genericImitationLoss ℓ Ω tBar yBar p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨θ₁, r₁⟩ h₁ ⟨θ₂, r₂⟩ h₂ a b ha hb hab
  rw [mem_ofPred_eq] at h₁ h₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, genericImitationLoss_of_mem _ _ hyBar]
    at h₁ h₂ ⊢
  refine iSup₂_le fun y hy ↦ ?_
  have hy₁ : auxImitationLoss ℓ Ω tBar yBar θ₁ y ≤ r₁ := EReal.coe_le_coe_iff.mp
    ((le_iSup₂_of_le (f := fun z _ ↦ (auxImitationLoss ℓ Ω tBar yBar θ₁ z : EReal))
      y hy le_rfl).trans h₁)
  have hy₂ : auxImitationLoss ℓ Ω tBar yBar θ₂ y ≤ r₂ := EReal.coe_le_coe_iff.mp
    ((le_iSup₂_of_le (f := fun z _ ↦ (auxImitationLoss ℓ Ω tBar yBar θ₂ z : EReal))
      y hy le_rfl).trans h₂)
  rw [EReal.coe_le_coe_iff]
  have hc : (a + b) * (ℓ y tBar - ((Ω y).toReal - (Ω yBar).toReal)) =
      ℓ y tBar - ((Ω y).toReal - (Ω yBar).toReal) := by rw [hab, one_mul]
  simp only [auxImitationLoss_def, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    at hy₁ hy₂ ⊢
  nlinarith

/-- Convexity of `genericImitationLossReal` in $\theta$ for $\bar{y} \in \mathrm{dom}(\Omega)$
under boundedness above. -/
theorem convexOn_genericImitationLossReal {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (hbdd : ∀ θ, BddAbove (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω)) :
    ConvexOn ℝ Set.univ (genericImitationLossReal ℓ Ω tBar yBar) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hepi := convex_epigraph_genericImitationLoss ℓ tBar hyBar
    (x := (θ₁, genericImitationLossReal ℓ Ω tBar yBar θ₁))
    (show genericImitationLoss ℓ Ω tBar yBar θ₁ ≤ _ by
      rw [genericImitationLoss_eq_coe_real hyBar (hbdd θ₁)])
    (y := (θ₂, genericImitationLossReal ℓ Ω tBar yBar θ₂))
    (show genericImitationLoss ℓ Ω tBar yBar θ₂ ≤ _ by
      rw [genericImitationLoss_eq_coe_real hyBar (hbdd θ₂)]) ha hb hab
  rw [mem_ofPred_eq] at hepi; simp only [Prod.smul_mk, Prod.mk_add_mk] at hepi
  rwa [genericImitationLoss_eq_coe_real hyBar (hbdd (a • θ₁ + b • θ₂)), EReal.coe_le_coe_iff]
    at hepi

private lemma upperSemicontinuousOn_auxImitationLoss {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T}
    (husc : UpperSemicontinuousOn (fun y ↦ ℓ y tBar - (Ω y).toReal) (Convex.effectiveDomain Ω))
    (yBar θ : EuclideanSpace ℝ (Fin d)) :
    UpperSemicontinuousOn (auxImitationLoss ℓ Ω tBar yBar θ) (Convex.effectiveDomain Ω) := by
  have heq : auxImitationLoss ℓ Ω tBar yBar θ =
      fun z ↦ (ℓ z tBar - (Ω z).toReal) + (⟪θ, z - yBar⟫_ℝ + (Ω yBar).toReal) :=
    funext fun z ↦ by simp only [auxImitationLoss_def]; ring
  rw [heq]
  exact husc.add ((continuous_const.inner (continuous_id.sub continuous_const)).add
    continuous_const).continuousOn.upperSemicontinuousOn

/-- Existence of a maximizer of `auxImitationLoss` on a compact $\mathrm{dom}(\Omega)$ when
$\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem exists_maximizer_auxImitationLoss {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T}
    (hcomp : IsCompact (Convex.effectiveDomain Ω))
    (hcont : ContinuousOn (fun y ↦ ℓ y tBar - (Ω y).toReal) (Convex.effectiveDomain Ω))
    {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ yStar ∈ Convex.effectiveDomain Ω, ∀ y ∈ Convex.effectiveDomain Ω,
      auxImitationLoss ℓ Ω tBar yBar θ y ≤ auxImitationLoss ℓ Ω tBar yBar θ yStar := by
  rcases (upperSemicontinuousOn_auxImitationLoss hcont.upperSemicontinuousOn yBar θ).exists_isMaxOn
    ⟨yBar, hyBar⟩ hcomp with ⟨yStar, hyStar, hmax⟩
  exact ⟨yStar, hyStar, fun y hy ↦ isMaxOn_iff.mp hmax y hy⟩

/-- Boundedness above of `auxImitationLoss` on compact $\mathrm{dom}(\Omega)$ when
$\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem bddAbove_auxImitationLoss_of_isCompact {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T}
    (hcomp : IsCompact (Convex.effectiveDomain Ω))
    (husc : UpperSemicontinuousOn (fun y ↦ ℓ y tBar - (Ω y).toReal) (Convex.effectiveDomain Ω))
    {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω) := by
  rcases (upperSemicontinuousOn_auxImitationLoss husc yBar θ).exists_isMaxOn
    ⟨yBar, hyBar⟩ hcomp with ⟨yStar, _, hmax⟩
  exact ⟨auxImitationLoss ℓ Ω tBar yBar θ yStar,
    by rintro _ ⟨y, hy, rfl⟩; exact isMaxOn_iff.mp hmax y hy⟩

/-- Automatic convexity of `genericImitationLossReal` on a compact $\mathrm{dom}(\Omega)$ when
$\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem convexOn_genericImitationLossReal_of_isCompact {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hcomp : IsCompact (Convex.effectiveDomain Ω))
    (husc : UpperSemicontinuousOn (fun y ↦ ℓ y tBar - (Ω y).toReal) (Convex.effectiveDomain Ω)) :
    ConvexOn ℝ Set.univ (genericImitationLossReal ℓ Ω tBar yBar) :=
  convexOn_genericImitationLossReal hyBar fun θ ↦
    bddAbove_auxImitationLoss_of_isCompact hcomp husc hyBar θ

private lemma genericImitationLoss_eq_of_maximizer {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ yStar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hyStar : yStar ∈ Convex.effectiveDomain Ω)
    (hmax : ∀ y ∈ Convex.effectiveDomain Ω,
      auxImitationLoss ℓ Ω tBar yBar θ y ≤ auxImitationLoss ℓ Ω tBar yBar θ yStar) :
    genericImitationLoss ℓ Ω tBar yBar θ = (auxImitationLoss ℓ Ω tBar yBar θ yStar : EReal) := by
  rw [genericImitationLoss_of_mem _ _ hyBar]
  exact le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax y hy))
    (le_iSup₂_of_le yStar hyStar le_rfl)

/-- Danskin subgradient formula for `genericImitationLoss` at a maximizer $y^\star$ when
$\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem mem_subdifferential_genericImitationLoss {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ yStar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hyStar : yStar ∈ Convex.effectiveDomain Ω)
    (hmax : ∀ y ∈ Convex.effectiveDomain Ω,
      auxImitationLoss ℓ Ω tBar yBar θ y ≤ auxImitationLoss ℓ Ω tBar yBar θ yStar) :
    yStar - yBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (genericImitationLoss ℓ Ω tBar yBar) θ := by
  rw [TauCeti.mem_subdifferential_iff, genericImitationLoss_eq_of_maximizer hyBar hyStar hmax]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun θ' ↦ ?_⟩
  rw [innerₗ_apply_apply, ← EReal.coe_add, genericImitationLoss_of_mem _ _ hyBar]
  have hlin : auxImitationLoss ℓ Ω tBar yBar θ yStar + ⟪θ' - θ, yStar - yBar⟫_ℝ =
      auxImitationLoss ℓ Ω tBar yBar θ' yStar := by
    simp only [auxImitationLoss_def, inner_sub_left]; ring
  rw [hlin]; exact le_iSup₂_of_le yStar hyStar le_rfl

/-- Real-valued Danskin subgradient formula for `genericImitationLossReal` when
$\bar{y} \in \mathrm{dom}(\Omega)$. -/
theorem mem_subdifferential_genericImitationLossReal {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ yStar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hyStar : yStar ∈ Convex.effectiveDomain Ω)
    (hmax : ∀ y ∈ Convex.effectiveDomain Ω,
      auxImitationLoss ℓ Ω tBar yBar θ y ≤ auxImitationLoss ℓ Ω tBar yBar θ yStar)
    (hbdd : ∀ θ', BddAbove (auxImitationLoss ℓ Ω tBar yBar θ' '' Convex.effectiveDomain Ω)) :
    yStar - yBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ' ↦ (genericImitationLossReal ℓ Ω tBar yBar θ' : EReal)) θ := by
  have hfun : (fun θ' ↦ (genericImitationLossReal ℓ Ω tBar yBar θ' : EReal)) =
      genericImitationLoss ℓ Ω tBar yBar :=
    funext fun θ' ↦ (genericImitationLoss_eq_coe_real hyBar (hbdd θ')).symm
  rw [hfun]; exact mem_subdifferential_genericImitationLoss hyBar hyStar hmax

end GenericProperties

section Specializations

variable {d : ℕ}

/-- For $\bar{y} \in \mathcal{V}$, `ssvmLoss` equals `genericImitationLoss` with characteristic
indicator regularizer `VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin d)))`. -/
theorem coe_ssvmLoss_eq_genericImitationLoss
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V.Nonempty)
    {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ V) (θ : EuclideanSpace ℝ (Fin d)) :
    (ssvmLoss ℓ V hV yBar θ : EReal) = genericImitationLoss ℓ
      (VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin d)))) yBar yBar θ := by
  have hdom : Convex.effectiveDomain
      (VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin d)))) =
      (V : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp [Convex.mem_effectiveDomain_iff, VariationalAnalysis.charIndicator_eq_top_iff]
  rcases Finset.exists_mem_eq_sup' hV (fun y ↦ ℓ y yBar + ⟪θ, y - yBar⟫_ℝ) with ⟨yStar, hyStar, hS⟩
  have haux : ∀ y ∈ V, auxImitationLoss ℓ
      (VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin d)))) yBar yBar θ y =
      ℓ y yBar + ⟪θ, y - yBar⟫_ℝ := fun y hy ↦ by
    simp [auxImitationLoss_def, VariationalAnalysis.charIndicator_of_mem (Finset.mem_coe.mpr hy),
      VariationalAnalysis.charIndicator_of_mem (Finset.mem_coe.mpr hyBar)]
  rw [ssvmLoss_def, hS, ← haux yStar hyStar]
  refine (genericImitationLoss_eq_of_maximizer (hdom.symm ▸ Finset.mem_coe.mpr hyBar)
    (hdom.symm ▸ Finset.mem_coe.mpr hyStar) fun y hy ↦ ?_).symm
  have hyV : y ∈ V := Finset.mem_coe.mp (hdom ▸ hy)
  rw [haux y hyV, haux yStar hyStar, ← hS]
  exact Finset.le_sup' (fun z ↦ ℓ z yBar + ⟪θ, z - yBar⟫_ℝ) hyV

/-- Existence of a maximizing vertex $y^\star \in \mathcal{V}$ attaining `ssvmLoss`. -/
theorem exists_maximizer_ssvmLoss (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    ∃ yStar ∈ V, ssvmLoss ℓ V hV yBar θ = ℓ yStar yBar + ⟪θ, yStar - yBar⟫_ℝ ∧
      ∀ y ∈ V, ℓ y yBar + ⟪θ, y - yBar⟫_ℝ ≤ ℓ yStar yBar + ⟪θ, yStar - yBar⟫_ℝ := by
  rcases Finset.exists_mem_eq_sup' hV (fun y ↦ ℓ y yBar + ⟪θ, y - yBar⟫_ℝ) with ⟨yStar, hyStar, hS⟩
  exact ⟨yStar, hyStar, by rw [ssvmLoss_def, hS], fun y hy ↦ by
    rw [← hS]; exact Finset.le_sup' (fun z ↦ ℓ z yBar + ⟪θ, z - yBar⟫_ℝ) hy⟩

/-- Convexity of `ssvmLoss` in $\theta$. -/
theorem convexOn_ssvmLoss (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) (yBar : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (ssvmLoss ℓ V hV yBar) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ Finset.sup'_le hV _ fun y hy ↦ ?_⟩
  have h₁ : ℓ y yBar + ⟪θ₁, y - yBar⟫_ℝ ≤ ssvmLoss ℓ V hV yBar θ₁ :=
    Finset.le_sup' (fun z ↦ ℓ z yBar + ⟪θ₁, z - yBar⟫_ℝ) hy
  have h₂ : ℓ y yBar + ⟪θ₂, y - yBar⟫_ℝ ≤ ssvmLoss ℓ V hV yBar θ₂ :=
    Finset.le_sup' (fun z ↦ ℓ z yBar + ⟪θ₂, z - yBar⟫_ℝ) hy
  have hc : (a + b) * ℓ y yBar = ℓ y yBar := by rw [hab, one_mul]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; nlinarith

/-- Subgradient formula for `ssvmLoss` at any maximizing vertex $y^\star \in \mathcal{V}$. -/
theorem mem_subdifferential_ssvmLoss {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V.Nonempty)
    {yBar θ yStar : EuclideanSpace ℝ (Fin d)} (hyStar : yStar ∈ V)
    (hmax : ∀ y ∈ V, ℓ y yBar + ⟪θ, y - yBar⟫_ℝ ≤ ℓ yStar yBar + ⟪θ, yStar - yBar⟫_ℝ) :
    yStar - yBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ' ↦ (ssvmLoss ℓ V hV yBar θ' : EReal)) θ := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro θ'; rw [innerₗ_apply_apply]
  calc ssvmLoss ℓ V hV yBar θ + ⟪θ' - θ, yStar - yBar⟫_ℝ
      ≤ (ℓ yStar yBar + ⟪θ, yStar - yBar⟫_ℝ) + ⟪θ' - θ, yStar - yBar⟫_ℝ :=
        add_le_add (Finset.sup'_le hV _ hmax) le_rfl
    _ = ℓ yStar yBar + ⟪θ', yStar - yBar⟫_ℝ := by rw [add_assoc, ← inner_add_left, add_sub_cancel]
    _ ≤ ssvmLoss ℓ V hV yBar θ' := Finset.le_sup' (fun z ↦ ℓ z yBar + ⟪θ', z - yBar⟫_ℝ) hyStar

/-- Variational finite-maximum representation of `spoPlusLoss` for an exact oracle $f$. -/
theorem spoPlusLoss_eq_max_finset {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar yBar θ : EuclideanSpace ℝ (Fin d)) :
    spoPlusLoss f θBar yBar θ =
      V.sup' hV (fun y ↦ ⟪θBar, yBar - y⟫_ℝ + (2 : ℝ) * ⟪θ, y - yBar⟫_ℝ) := by
  rw [spoPlusLoss_def, hf.inner_eq_linMaxObj hV ((2 : ℝ) • θ - θBar), linMaxObj_def]
  have hid : ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪(2 : ℝ) • θ - θBar, y⟫_ℝ + ⟪θBar - (2 : ℝ) • θ, yBar⟫_ℝ =
        ⟪θBar, yBar - y⟫_ℝ + (2 : ℝ) * ⟪θ, y - yBar⟫_ℝ := fun y ↦ by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_to_real]; ring
  refine le_antisymm ?_ (Finset.sup'_le hV _ fun y hy ↦ ?_)
  · rw [← le_sub_iff_add_le]; refine Finset.sup'_le hV _ fun y hy ↦ ?_
    rw [le_sub_iff_add_le, hid y]
    exact Finset.le_sup' (fun z ↦ ⟪θBar, yBar - z⟫_ℝ + (2 : ℝ) * ⟪θ, z - yBar⟫_ℝ) hy
  · rw [← hid y]; exact add_le_add (Finset.le_sup' (fun z ↦ ⟪(2 : ℝ) • θ - θBar, z⟫_ℝ) hy) le_rfl

/-- SPO+ loss as a special case of `ssvmLoss` evaluated at $2\theta$ with cost
$\ell(y, \bar{y}) = \langle \bar{\theta}, \bar{y} - y \rangle$. -/
theorem spoPlusLoss_eq_ssvmLoss {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar yBar θ : EuclideanSpace ℝ (Fin d)) :
    spoPlusLoss f θBar yBar θ =
      ssvmLoss (fun y y' ↦ ⟪θBar, y' - y⟫_ℝ) V hV yBar ((2 : ℝ) • θ) := by
  rw [spoPlusLoss_eq_max_finset hV hf, ssvmLoss_def]
  exact Finset.sup'_congr hV rfl fun y _ ↦ by simp [inner_smul_left]

/-- Nonnegativity of `spoPlusLoss` whenever $\bar{y} \in \mathcal{V}$. -/
theorem spoPlusLoss_nonneg {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar : EuclideanSpace ℝ (Fin d)) {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ V)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ spoPlusLoss f θBar yBar θ := by
  rw [spoPlusLoss_eq_max_finset ⟨yBar, hyBar⟩ hf]
  exact (le_of_eq (by simp)).trans
    (Finset.le_sup' (fun y ↦ ⟪θBar, yBar - y⟫_ℝ + (2 : ℝ) * ⟪θ, y - yBar⟫_ℝ) hyBar)

/-- Nonnegativity of `spoPlusLoss` when $\bar{y} = f(\bar{\theta})$. -/
theorem spoPlusLoss_nonneg_of_eq_oracle {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar : EuclideanSpace ℝ (Fin d)) {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar = f θBar)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ spoPlusLoss f θBar yBar θ :=
  spoPlusLoss_nonneg hf θBar (hyBar ▸ ((isMaxOracle_iff V f).mp hf θBar).1) θ

/-- Zero value of `spoPlusLoss` at $\theta = \bar{\theta}$ when $\bar{y} \in \mathcal{V}$ is
optimal for $\bar{\theta}$. -/
theorem spoPlusLoss_self_eq_zero {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    {θBar yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ V)
    (hopt : ∀ y ∈ V, ⟪θBar, y⟫_ℝ ≤ ⟪θBar, yBar⟫_ℝ) : spoPlusLoss f θBar yBar θBar = 0 := by
  have hfor := (isMaxOracle_iff V f).mp hf θBar
  have htwo : (2 : ℝ) • θBar - θBar = θBar := by ext i; simp; ring
  have hneg : θBar - (2 : ℝ) • θBar = -θBar := by ext i; simp; ring
  rw [spoPlusLoss_def, htwo, hneg, inner_neg_left]
  linarith [le_antisymm (hopt (f θBar) hfor.1) (hfor.2 yBar hyBar)]

/-- Convexity of `spoPlusLoss` in $\theta$ for any maximization oracle $f$ on $\mathcal{V}$. -/
theorem convexOn_spoPlusLoss {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar yBar : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (spoPlusLoss f θBar yBar) := by
  have hV : V.Nonempty := ⟨f 0, ((isMaxOracle_iff V f).mp hf 0).1⟩
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [spoPlusLoss_eq_ssvmLoss hV hf, smul_add]
  rw [smul_comm (2 : ℝ) a, smul_comm (2 : ℝ) b]
  exact (convexOn_ssvmLoss _ V hV yBar).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Subgradient formula $2 f(2\theta - \bar{\theta}) - 2\bar{y} \in \partial_\theta
\mathcal{L}^{\mathrm{SPO+}}(\theta, \bar{\theta})$ for `spoPlusLoss`. -/
theorem mem_subdifferential_spoPlusLoss {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (θBar yBar θ : EuclideanSpace ℝ (Fin d)) :
    (2 : ℝ) • f ((2 : ℝ) • θ - θBar) - (2 : ℝ) • yBar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ' ↦ (spoPlusLoss f θBar yBar θ' : EReal)) θ := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro θ'; rw [innerₗ_apply_apply]
  let v := f ((2 : ℝ) • θ - θBar)
  have hle := ((isMaxOracle_iff V f).mp hf ((2 : ℝ) • θ' - θBar)).2 v
    (((isMaxOracle_iff V f).mp hf ((2 : ℝ) • θ - θBar)).1)
  have hid : spoPlusLoss f θBar yBar θ + ⟪θ' - θ, (2 : ℝ) • v - (2 : ℝ) • yBar⟫_ℝ =
      ⟪(2 : ℝ) • θ' - θBar, v⟫_ℝ + ⟪θBar - (2 : ℝ) • θ', yBar⟫_ℝ := by
    simp only [spoPlusLoss_def, v, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]; ring
  rw [hid, spoPlusLoss_def]; exact add_le_add hle le_rfl

private lemma ereal_iSup_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨆ i, g i) + (c : EReal) = ⨆ i, (g i + (c : EReal)) := by
  have h₁ : ∀ u : EReal, u + (c : EReal) - (c : EReal) = u := fun u ↦ by
    induction u using EReal.rec <;>
      [rfl; (rw [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring); rfl]
  have h₂ : ∀ u : EReal, u - (c : EReal) + (c : EReal) = u := fun u ↦ by
    induction u using EReal.rec <;>
      [rfl; (rw [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring); rfl]
  refine le_antisymm ((add_le_add (iSup_le fun i ↦ ?_) le_rfl).trans_eq (h₂ _))
    (iSup_le fun i ↦ add_le_add (le_iSup g i) le_rfl)
  rw [← h₁ (g i)]; exact add_le_add (le_iSup (fun j ↦ g j + (c : EReal)) i) (le_refl (-(c : EReal)))

/-- Nonnegativity of `fenchelYoungLoss` for proper $\Omega$ bounded away from $-\infty$. -/
theorem fenchelYoungLoss_nonneg {Ω : EuclideanSpace ℝ (Fin d) → EReal}
    (hbot : ∀ y, Ω y ≠ ⊥) (hproper : ∃ y, Ω y ≠ ⊤) (yBar θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fenchelYoungLoss Ω yBar θ :=
  VariationalAnalysis.fenchelYoungGap_nonneg (innerₗ (EuclideanSpace ℝ (Fin d)))
    ⟨hbot, hproper⟩ yBar θ

/-- Vanishing of `fenchelYoungLoss` characterizes subgradient membership
$\theta \in \partial \Omega(\bar{y})$. -/
theorem fenchelYoungLoss_eq_zero_iff_mem_subdifferential {Ω : EuclideanSpace ℝ (Fin d) → EReal}
    (yBar θ : EuclideanSpace ℝ (Fin d)) :
    fenchelYoungLoss Ω yBar θ = 0 ↔
      θ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) Ω yBar :=
  VariationalAnalysis.fenchelYoungGap_eq_zero_iff_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin d))) Ω yBar θ

/-- Variational representation of `fenchelYoungLoss` as zero-base-loss `genericImitationLoss`. -/
theorem fenchelYoungLoss_eq_genericImitationLoss {Ω : EuclideanSpace ℝ (Fin d) → EReal}
    {yBar : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (hbot : ∀ y, Ω y ≠ ⊥) (θ : EuclideanSpace ℝ (Fin d)) :
    fenchelYoungLoss Ω yBar θ =
      genericImitationLoss (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ 0) Ω yBar yBar θ := by
  have hyBar' := Convex.mem_effectiveDomain_iff.mp hyBar
  let cBar : ℝ := (Ω yBar).toReal
  have hyBar_coe : Ω yBar = (cBar : EReal) := (EReal.coe_toReal hyBar'.2 hyBar'.1).symm
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Ω θ =
      ⨆ y ∈ Convex.effectiveDomain Ω, ((regularizedObj Ω θ y : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · by_cases hy : Ω y = ⊤
      · rw [hy]; simp
      · refine le_iSup₂_of_le y (Convex.mem_effectiveDomain_iff.mpr ⟨hbot y, hy⟩) ?_
        rw [innerₗ_apply_apply, real_inner_comm, (EReal.coe_toReal hy (hbot y)).symm,
          ← EReal.coe_sub, regularizedObj_def]
    · rcases Convex.mem_effectiveDomain_iff.mp hy with ⟨hy₁, hy₂⟩
      exact le_iSup_of_le y (by rw [innerₗ_apply_apply, real_inner_comm,
        (EReal.coe_toReal hy₂ hy₁).symm, ← EReal.coe_sub, regularizedObj_def])
  have hshift : ∀ z : EReal, z + (cBar : EReal) - (⟪θ, yBar⟫_ℝ : EReal) =
      z + ((-regularizedObj Ω θ yBar : ℝ) : EReal) := fun z ↦ by
    induction z using EReal.rec <;> [rfl; skip; rfl]
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, regularizedObj_def]
    congr 1; dsimp [cBar]; ring
  rw [fenchelYoungLoss_eq_add_sub, hyBar_coe, hshift, hconj, ereal_iSup_add_coe,
    genericImitationLoss_of_mem _ _ hyBar]
  refine iSup_congr fun y ↦ ?_
  by_cases hy : y ∈ Convex.effectiveDomain Ω
  · simp only [iSup_pos hy, ← EReal.coe_add, auxImitationLoss_eq_add_regularizedObj_sub]
    congr 1; ring
  · simp [hy]

/-- Polytope-constrained variational representation of `fenchelYoungLoss`. -/
theorem fenchelYoungLoss_eq_iSup_convexHull {V : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hbot : ∀ y, Ω y ≠ ⊥)
    (hsub : Convex.effectiveDomain Ω ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))))
    (θ : EuclideanSpace ℝ (Fin d)) : fenchelYoungLoss Ω yBar θ =
      ⨆ y ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) ∩ Convex.effectiveDomain Ω,
        ((regularizedObj Ω θ y - regularizedObj Ω θ yBar : ℝ) : EReal) := by
  rw [inter_eq_self_of_subset_right hsub, fenchelYoungLoss_eq_genericImitationLoss hyBar hbot θ,
    genericImitationLoss_of_mem _ _ hyBar]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [auxImitationLoss_eq_add_regularizedObj_sub, zero_add]

/-- Zero-loss property of `fenchelYoungLoss` at a regularized maximizer $\widehat{\mu}$. -/
theorem fenchelYoungLoss_eq_zero_of_isRegularizedMaximizer {Ω : EuclideanSpace ℝ (Fin d) → EReal}
    {θ μHat : EuclideanSpace ℝ (Fin d)} (hbot : ∀ y, Ω y ≠ ⊥)
    (hμ : IsRegularizedMaximizer Ω θ μHat) : fenchelYoungLoss Ω μHat θ = 0 := by
  rcases (isRegularizedMaximizer_iff Ω θ μHat).mp hμ with ⟨hμ_dom, hμ_opt⟩
  rcases Convex.mem_effectiveDomain_iff.mp hμ_dom with ⟨hμ_bot, hμ_top⟩
  rw [fenchelYoungLoss_eq_zero_iff_mem_subdifferential, TauCeti.mem_subdifferential_iff]
  refine ⟨hμ_bot, hμ_top, fun y ↦ ?_⟩
  by_cases hy : Ω y = ⊤
  · rw [hy]; exact le_top
  · have hy_dom : y ∈ Convex.effectiveDomain Ω := Convex.mem_effectiveDomain_iff.mpr ⟨hbot y, hy⟩
    have hle := hμ_opt y hy_dom
    rw [regularizedObj_def, regularizedObj_def] at hle
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hμ_top hμ_bot, ← EReal.coe_toReal hy (hbot y),
      ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left]
    linarith [real_inner_comm y θ, real_inner_comm μHat θ]

/-- Subgradient $\widehat{\mu} - \bar{y}$ of `fenchelYoungLoss` at a regularized maximizer. -/
theorem mem_subdifferential_fenchelYoungLoss {Ω : EuclideanSpace ℝ (Fin d) → EReal}
    {yBar θ μHat : EuclideanSpace ℝ (Fin d)} (hyBar : yBar ∈ Convex.effectiveDomain Ω)
    (hbot : ∀ y, Ω y ≠ ⊥) (hμ : IsRegularizedMaximizer Ω θ μHat) :
    μHat - yBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fenchelYoungLoss Ω yBar) θ := by
  rcases (isRegularizedMaximizer_iff Ω θ μHat).mp hμ with ⟨hμ_dom, hμ_opt⟩
  rw [show fenchelYoungLoss Ω yBar =
      genericImitationLoss (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ 0) Ω yBar yBar from
    funext fun θ' ↦ fenchelYoungLoss_eq_genericImitationLoss hyBar hbot θ']
  refine mem_subdifferential_genericImitationLoss hyBar hμ_dom fun y hy ↦ ?_
  simp only [auxImitationLoss_eq_add_regularizedObj_sub, zero_add]
  exact sub_le_sub_right (hμ_opt y hy) _

/-- Convexity of a training-shifted potential $\theta' \mapsto F(\theta') -
\langle \theta', \bar{y} \rangle$. -/
theorem convexOn_sub_inner {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (yBar : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (fun θ' ↦ F θ' - ⟪θ', yBar⟫_ℝ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have h := hF.2 (mem_univ θ₁) (mem_univ θ₂) ha hb hab
  simp only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h ⊢; linarith

/-- Gradient $g - \bar{y}$ of $\theta' \mapsto F(\theta') - \langle \theta', \bar{y} \rangle$. -/
theorem hasGradientAt_sub_inner {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {g θ : EuclideanSpace ℝ (Fin d)} (hgrad : HasGradientAt F g θ)
    (yBar : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun θ' ↦ F θ' - ⟪θ', yBar⟫_ℝ) (g - yBar) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad ⊢
  exact (hgrad.sub ((innerSL ℝ yBar).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ' ↦ real_inner_comm yBar θ'))).congr_fderiv (by ext v; simp)

/-- Convex subgradient bridge for training-shifted potentials. -/
theorem mem_subdifferential_sub_inner {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {g θ : EuclideanSpace ℝ (Fin d)} (hconv : ConvexOn ℝ Set.univ F)
    (hgrad : HasGradientAt F g θ) (yBar : EuclideanSpace ℝ (Fin d)) :
    g - yBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ' ↦ ((F θ' - ⟪θ', yBar⟫_ℝ : ℝ) : EReal)) θ := by
  have hu_grad := hasGradientAt_sub_inner hgrad yBar
  rw [TauCeti.mem_subdifferential_coe_iff]; intro θ'
  have hle := (convexOn_sub_inner hconv yBar).inner_gradient_sub_le hu_grad.differentiableAt θ'
  rw [hu_grad.gradient] at hle
  rw [innerₗ_apply_apply, real_inner_comm (g - yBar) (θ' - θ)]; linarith

/-- Omitting $F^*(\bar{y})$ from `fenchelYoungLoss` of $F^*$ preserves the subdifferential. -/
theorem subdifferential_fenchelYoungLoss_conjugate_eq {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hcont : Continuous F) {yBar : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun θ' ↦ (F θ' : EReal))))
    (θ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fenchelYoungLoss (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ' ↦ (F θ' : EReal))) yBar) θ =
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ' ↦ ((F θ' - ⟪θ', yBar⟫_ℝ : ℝ) : EReal)) θ := by
  let B := innerₗ (EuclideanSpace ℝ (Fin d))
  let fE : EuclideanSpace ℝ (Fin d) → EReal := fun θ' ↦ (F θ' : EReal)
  let Ω := TauCeti.fenchelConjugate B fE
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | fE p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab; rw [mem_ofPred_eq] at h₁ h₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, fE, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hc := hconv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab; simp only [smul_eq_mul] at hc
    exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  have hlsc : LowerSemicontinuous fE := fun _ b hb ↦ by
    induction b using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun x ↦ EReal.bot_lt_coe (F x)
    | coe r => exact (hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (EReal.coe_lt_coe_iff.mp hb))).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx
    | top => exact False.elim (not_lt_of_ge le_top hb)
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi hlsc
    fun _ ↦ EReal.coe_ne_bot _
  rcases Convex.mem_effectiveDomain_iff.mp hyBar with ⟨hy₁, hy₂⟩
  let cBar : ℝ := (Ω yBar).toReal
  have hyBar_coe : Ω yBar = (cBar : EReal) := (EReal.coe_toReal hy₂ hy₁).symm
  have hfun : fenchelYoungLoss Ω yBar = fun z ↦
      ((F z - ⟪z, yBar⟫_ℝ : ℝ) : EReal) + ((B z 0 + cBar : ℝ) : EReal) := funext fun z ↦ by
    rw [fenchelYoungLoss_eq_add_sub, hbiconj, hyBar_coe]
    change (F z : EReal) + (cBar : EReal) - (⟪z, yBar⟫_ℝ : EReal) = _
    simp only [map_zero, zero_add, ← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
  ext g; rw [hfun, TauCeti.mem_subdifferential_add_affine_iff, sub_zero]

/-- Extended-real upper bound on the base loss at a regularized maximizer. -/
theorem coe_baseLoss_le_genericImitationLoss {T : Type*} {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ μHat : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hμ : IsRegularizedMaximizer Ω θ μHat) :
    (ℓ μHat tBar : EReal) ≤ genericImitationLoss ℓ Ω tBar yBar θ := by
  rcases (isRegularizedMaximizer_iff Ω θ μHat).mp hμ with ⟨hμ_dom, hμ_opt⟩
  rw [genericImitationLoss_of_mem _ _ hyBar]
  refine (EReal.coe_le_coe_iff.mpr ?_).trans (le_iSup₂_of_le μHat hμ_dom le_rfl)
  rw [auxImitationLoss_eq_add_regularizedObj_sub]; linarith [hμ_opt yBar hyBar]

/-- Real-valued upper bound on the base loss at a regularized maximizer. -/
theorem baseLoss_le_genericImitationLossReal {T : Type*} {ℓ : EuclideanSpace ℝ (Fin d) → T → ℝ}
    {Ω : EuclideanSpace ℝ (Fin d) → EReal} {tBar : T} {yBar θ μHat : EuclideanSpace ℝ (Fin d)}
    (hyBar : yBar ∈ Convex.effectiveDomain Ω) (hμ : IsRegularizedMaximizer Ω θ μHat)
    (hbdd : BddAbove (auxImitationLoss ℓ Ω tBar yBar θ '' Convex.effectiveDomain Ω)) :
    ℓ μHat tBar ≤ genericImitationLossReal ℓ Ω tBar yBar θ := by
  rw [← EReal.coe_le_coe_iff, ← genericImitationLoss_eq_coe_real hyBar hbdd]
  exact coe_baseLoss_le_genericImitationLoss hyBar hμ

end Specializations

/-- Incidence vector $p_1 = (1, 1, 0, 0) \in \mathbb{R}^4$ of the upper two-edge $s$-$t$ path. -/
def diamondPathTop : EuclideanSpace ℝ (Fin 4) := toLp 2 ![1, 1, 0, 0]
/-- Incidence vector $p_2 = (0, 0, 1, 1) \in \mathbb{R}^4$ of the lower two-edge $s$-$t$ path. -/
def diamondPathBot : EuclideanSpace ℝ (Fin 4) := toLp 2 ![0, 0, 1, 1]

private lemma diamondPathTop_ne_diamondPathBot : diamondPathTop ≠ diamondPathBot := fun h ↦ by
  have h0 := congrArg (fun v ↦ v 0) h; norm_num [diamondPathTop, diamondPathBot] at h0

/-- Finite vertex set $\mathcal{V} = \{p_1, p_2\} \subset \mathbb{R}^4$ of valid $s$-$t$ paths. -/
def diamondPathVertices : Finset (EuclideanSpace ℝ (Fin 4)) :=
  Finset.cons diamondPathTop {diamondPathBot}
    (Finset.notMem_singleton.mpr diamondPathTop_ne_diamondPathBot)

@[simp] theorem mem_diamondPathVertices_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ diamondPathVertices ↔ v = diamondPathTop ∨ v = diamondPathBot := by
  simp [diamondPathVertices]

/-- Nonemptiness of `diamondPathVertices`. -/
theorem diamondPathVertices_nonempty : diamondPathVertices.Nonempty :=
  ⟨diamondPathTop, Finset.mem_cons_self _ _⟩
/-- Cardinality of `diamondPathVertices` equals $2$. -/
theorem card_diamondPathVertices : diamondPathVertices.card = 2 := by
  rw [diamondPathVertices, Finset.card_cons, Finset.card_singleton]

/-- Exact shortest-path maximization oracle on `diamondPathVertices`. -/
noncomputable def diamondMaxOracle (θ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if ⟪θ, diamondPathBot⟫_ℝ ≤ ⟪θ, diamondPathTop⟫_ℝ then diamondPathTop else diamondPathBot

/-- `diamondMaxOracle` is an exact linear maximization oracle on `diamondPathVertices`. -/
theorem isMaxOracle_diamondMaxOracle : IsMaxOracle diamondPathVertices diamondMaxOracle := by
  rw [isMaxOracle_iff]; intro θ; dsimp [diamondMaxOracle]; split_ifs with hle
  · exact ⟨by simp, fun v hv ↦ by
      rcases (mem_diamondPathVertices_iff v).mp hv with rfl | rfl <;> [exact le_rfl; exact hle]⟩
  · push Not at hle; exact ⟨by simp, fun v hv ↦ by
      rcases (mem_diamondPathVertices_iff v).mp hv with rfl | rfl <;> [exact hle.le; exact le_rfl]⟩

/-- Coordinatewise $\ell_1$ (Hamming on $\{0, 1\}^d$) distance base loss. -/
def hammingBaseLoss {d : ℕ} (y y' : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |y i - y' i|
/-- True negative edge-cost vector $\bar{\theta} = (-1, -1, -3, -3) \in (-\infty, 0)^4$. -/
def diamondTrueCost : EuclideanSpace ℝ (Fin 4) := toLp 2 ![-1, -1, -3, -3]
/-- Mispredicted negative edge-cost vector $\theta = (-4, -4, -1, -1) \in (-\infty, 0)^4$. -/
def diamondWrongCost : EuclideanSpace ℝ (Fin 4) := toLp 2 ![-4, -4, -1, -1]

private lemma inner_diamondPathTop (θ : EuclideanSpace ℝ (Fin 4)) :
    ⟪θ, diamondPathTop⟫_ℝ = θ 0 + θ 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, diamondPathTop]
private lemma inner_diamondPathBot (θ : EuclideanSpace ℝ (Fin 4)) :
    ⟪θ, diamondPathBot⟫_ℝ = θ 2 + θ 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, diamondPathBot]

/-- Joint intended-domain non-vacuity witness on the four-edge directed diamond shortest-path
polytope verifying strict coordinatewise negativity, exact oracle optimality, positive `spoPlusLoss`
and `ssvmLoss` gaps under path misprediction, zero `spoPlusLoss` at $\bar{\theta}$, and nonzero
subgradients. -/
theorem diamondShortestPath_joint_witness :
    diamondPathVertices.Nonempty ∧ diamondPathVertices.card = 2 ∧
    IsMaxOracle diamondPathVertices diamondMaxOracle ∧
    (∀ i : Fin 4, diamondTrueCost i < 0) ∧ (∀ i : Fin 4, diamondWrongCost i < 0) ∧
    diamondMaxOracle diamondTrueCost = diamondPathTop ∧
    diamondMaxOracle diamondWrongCost = diamondPathBot ∧
    spoPlusLoss diamondMaxOracle diamondTrueCost diamondPathTop diamondTrueCost = 0 ∧
    spoPlusLoss diamondMaxOracle diamondTrueCost diamondPathTop diamondWrongCost = 16 ∧
    (2 : ℝ) • diamondPathBot - (2 : ℝ) • diamondPathTop ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 4)))
        (fun θ' ↦ (spoPlusLoss diamondMaxOracle diamondTrueCost diamondPathTop θ' : EReal))
        diamondWrongCost ∧
    ssvmLoss hammingBaseLoss diamondPathVertices diamondPathVertices_nonempty
      diamondPathTop diamondWrongCost = 10 ∧
    diamondPathBot - diamondPathTop ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 4)))
        (fun θ' ↦ (ssvmLoss hammingBaseLoss diamondPathVertices diamondPathVertices_nonempty
          diamondPathTop θ' : EReal)) diamondWrongCost := by
  have hf_true : diamondMaxOracle diamondTrueCost = diamondPathTop := by
    simp only [diamondMaxOracle, inner_diamondPathTop, inner_diamondPathBot, diamondTrueCost]
    norm_num
  have hf_wrong : diamondMaxOracle diamondWrongCost = diamondPathBot := by
    simp only [diamondMaxOracle, inner_diamondPathTop, inner_diamondPathBot, diamondWrongCost]
    norm_num
  have hf_pert : diamondMaxOracle ((2 : ℝ) • diamondWrongCost - diamondTrueCost) =
      diamondPathBot := by
    simp only [diamondMaxOracle, inner_diamondPathTop, inner_diamondPathBot, diamondWrongCost,
      diamondTrueCost]; norm_num
  have hspo_sub := mem_subdifferential_spoPlusLoss isMaxOracle_diamondMaxOracle
    diamondTrueCost diamondPathTop diamondWrongCost
  rw [hf_pert] at hspo_sub
  have hham_bot : hammingBaseLoss diamondPathBot diamondPathTop +
      ⟪diamondWrongCost, diamondPathBot - diamondPathTop⟫_ℝ = 10 := by
    rw [inner_sub_right, inner_diamondPathBot, inner_diamondPathTop]
    norm_num [hammingBaseLoss, Fin.sum_univ_four, diamondPathBot, diamondPathTop, diamondWrongCost]
  have hssvm_max : ∀ y ∈ diamondPathVertices,
      hammingBaseLoss y diamondPathTop + ⟪diamondWrongCost, y - diamondPathTop⟫_ℝ ≤
        hammingBaseLoss diamondPathBot diamondPathTop +
          ⟪diamondWrongCost, diamondPathBot - diamondPathTop⟫_ℝ := fun y hy ↦ by
    rcases (mem_diamondPathVertices_iff y).mp hy with rfl | rfl
    · rw [hham_bot]; simp [hammingBaseLoss, diamondPathTop]
    · exact le_rfl
  refine ⟨diamondPathVertices_nonempty, card_diamondPathVertices, isMaxOracle_diamondMaxOracle,
    fun i ↦ by fin_cases i <;> norm_num [diamondTrueCost],
    fun i ↦ by fin_cases i <;> norm_num [diamondWrongCost], hf_true, hf_wrong,
    spoPlusLoss_self_eq_zero isMaxOracle_diamondMaxOracle (by simp)
      (hf_true ▸ ((isMaxOracle_iff _ _).mp isMaxOracle_diamondMaxOracle diamondTrueCost).2),
    by rw [spoPlusLoss_def, hf_pert, inner_diamondPathBot, inner_diamondPathTop];
       norm_num [diamondWrongCost, diamondTrueCost],
    hspo_sub, ?_, mem_subdifferential_ssvmLoss diamondPathVertices_nonempty (by simp) hssvm_max⟩
  rw [ssvmLoss_def, ← hham_bot]
  exact le_antisymm (Finset.sup'_le _ _ hssvm_max) (Finset.le_sup'
    (fun y ↦ hammingBaseLoss y diamondPathTop + ⟪diamondWrongCost, y - diamondPathTop⟫_ℝ) (by simp))

end Papers.arxiv_2207_13513
