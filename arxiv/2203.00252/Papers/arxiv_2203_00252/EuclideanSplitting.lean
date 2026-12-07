module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.BregmanProx

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean Three-Operator Splitting Algorithms and Reductions (Section 3)

Formalizes Section 3 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), under standard Lean axioms:

* Euclidean proximal operator `(e-prox)` characterization
  (`proximalOp_eq_iff_isBregmanProx_halfNormSq`, `existsUnique_proximalOp_minimizer`) and
  closed-form evaluations at `0` and `charIndicator {0}`.
* Stepsize conditions `EuclideanCVStepCond` and `EuclideanPD3OStepCond`
  (`euclideanPD3OStepCond_of_cv`).
* Four three-operator methods — primal Condat–Vũ `(e-cv)`, dual Condat–Vũ `(e-cv-dual)`, PD3O
  `(e-pd3o)`, and PDDY `(e-pddy)` — plus derived special cases (PDHG, proximal gradient,
  Loris–Verhoeven `(e-lv)` / shifted variants `(e-slv)`/`(e-spg)`, DRS, DYS).
* All non-completion reduction arrows in Figures 1–4, Moreau shadow equivalences, `f ↔ g` duality,
  and the exact shifted-index correspondence between PDDY (`f = 0`) and Loris–Verhoeven `(e-lv)`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 proximalOp halfNormSq charIndicator)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

open ContinuousLinearMap (adjoint)

section EuclideanProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_const_zero (x : E) : gradient (fun _ : E ↦ (0 : ℝ)) x = 0 :=
  ((hasGradientAt_iff_hasFDerivAt.2 (by simpa using hasFDerivAt_const (0 : ℝ) x)) :
    HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x).gradient

/-- Variational Bregman characterization of the scaled Euclidean proximal operator. -/
theorem proximalOp_eq_iff_isBregmanProx_halfNormSq {f : E → EReal} (hf : InGamma0 f)
    {τ : ℝ≥0} (hτ : 0 < τ) (y p : E) :
    p = proximalOp f τ y ↔
      IsBregmanProx halfNormSq (fun z ↦ ((τ : ℝ) : EReal) * f z) y 0 p := by
  simpa using (isBregmanProx_halfNormSq_smul_iff hf hτ y 0 p).symm

/-- Existence and uniqueness of the minimizer defining the Euclidean proximal operator for
closed convex proper functions. -/
theorem existsUnique_proximalOp_minimizer {f : E → EReal} (hf : InGamma0 f) {τ : ℝ≥0}
    (hτ : 0 < τ) (y : E) :
    ∃! p : E, p ∈ effDom f ∧ ∀ x ∈ effDom f,
      (f p).toReal + (1 / (2 * (τ : ℝ))) * ‖p - y‖ ^ 2 ≤
        (f x).toReal + (1 / (2 * (τ : ℝ))) * ‖x - y‖ ^ 2 := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  set p := proximalOp f τ y
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous hτ y
  have hp_dom : p ∈ effDom f := mem_effDom_iff.2 (TauCeti.ne_top_of_mem_subdifferential _ hsub)
  have hbound : ∀ x ∈ effDom f, (f p).toReal + (1 / (2 * (τ : ℝ))) * ‖p - y‖ ^ 2 +
      (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 ≤
      (f x).toReal + (1 / (2 * (τ : ℝ))) * ‖x - y‖ ^ 2 := fun x hx ↦ by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
      (mem_effDom_iff.1 hx)
    dsimp only [p] at *; rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at h1
    change (f p).toReal + (τ : ℝ)⁻¹ * ⟪y - p, x - p⟫_ℝ ≤ (f x).toReal at h1
    have hnorm : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪y - p, x - p⟫_ℝ + ‖p - y‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real, real_inner_comm (x - p),
        norm_sub_rev p y]
    have hid : (1 / (2 * (τ : ℝ))) * (‖x - p‖ ^ 2 - 2 * ⟪y - p, x - p⟫_ℝ + ‖p - y‖ ^ 2) =
        (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 - (τ : ℝ)⁻¹ * ⟪y - p, x - p⟫_ℝ +
          (1 / (2 * (τ : ℝ))) * ‖p - y‖ ^ 2 := by field_simp [hτ_pos.ne']
    rw [hnorm, hid]; linarith
  refine ⟨p, ⟨hp_dom, fun x hx ↦ by
    have : 0 ≤ (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 := by positivity
    linarith [hbound x hx]⟩, fun q ⟨hq_dom, hq_min⟩ ↦ ?_⟩
  have hle0 : (1 / (2 * (τ : ℝ))) * ‖q - p‖ ^ 2 ≤ 0 := by
    linarith [hbound q hq_dom, hq_min p hp_dom]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 (by positivity)) (sq_nonneg _))))

/-- The Euclidean proximal operator of the zero function is the identity map. -/
@[simp] theorem proximalOp_const_zero {τ : ℝ≥0} (hτ : 0 < τ) (y : E) :
    proximalOp (fun _ : E ↦ (0 : EReal)) τ y = y := by
  have hz := VariationalAnalysis.inGamma0_const_zero (E := E)
  refine ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hz.isProperPotential hz.convex_epigraph hz.lowerSemicontinuous hτ).2 ?_).symm
  rw [sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
  exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩

/-- The Euclidean proximal operator of the indicator of `{0}` is identically `0`. -/
@[simp] theorem proximalOp_charIndicator_singleton_zero {τ : ℝ≥0} (hτ : 0 < τ) (y : E) :
    proximalOp (charIndicator ({0} : Set E)) τ y = 0 := by
  have hi : InGamma0 (charIndicator ({0} : Set E)) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩
  refine ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hi.isProperPotential hi.convex_epigraph hi.lowerSemicontinuous hτ).2 ?_).symm
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨mem_singleton 0, fun z hz ↦ by simp [mem_singleton_iff.1 hz]⟩

/-- The Euclidean proximal operator of the conjugate of the zero function is identically `0`. -/
theorem proximalOp_fenchelConjugate_const_zero {τ : ℝ≥0} (hτ : 0 < τ) (y : E) :
    proximalOp (fenchelConjugate (innerₗ E) (fun _ : E ↦ (0 : EReal))) τ y = 0 := by
  rw [VariationalAnalysis.fenchelConjugate_const_zero,
    proximalOp_charIndicator_singleton_zero hτ y]

end EuclideanProx

section StepSizeConds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Euclidean Condat–Vũ stepsize condition `0 < τ`, `0 < σ`, and
`σ * τ * ‖A‖ ^ 2 + τ * L ≤ 1`. -/
def EuclideanCVStepCond (A : E →L[ℝ] F) (L : ℝ) (τ σ : ℝ≥0) : Prop :=
  0 < τ ∧ 0 < σ ∧ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 + (τ : ℝ) * L ≤ 1
@[simp, grind =] theorem euclideanCVStepCond_iff {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0} :
    EuclideanCVStepCond A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 + (τ : ℝ) * L ≤ 1 := (Iff.rfl)

/-- Euclidean PD3O and PDDY stepsize condition `0 < τ`, `0 < σ`,
`σ * τ * ‖A‖ ^ 2 ≤ 1`, and `τ * L ≤ 1`. -/
def EuclideanPD3OStepCond (A : E →L[ℝ] F) (L : ℝ) (τ σ : ℝ≥0) : Prop :=
  0 < τ ∧ 0 < σ ∧ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 ≤ 1 ∧ (τ : ℝ) * L ≤ 1
@[simp, grind =] theorem euclideanPD3OStepCond_iff {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0} :
    EuclideanPD3OStepCond A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 ≤ 1 ∧ (τ : ℝ) * L ≤ 1 := (Iff.rfl)

/-- When `0 < L`, the PD3O stepsize condition expresses `τ ≤ 1 / L` equivalently. -/
theorem euclideanPD3OStepCond_iff_le_inv_of_pos {A : E →L[ℝ] F} {L : ℝ} (hL : 0 < L) {τ σ : ℝ≥0} :
    EuclideanPD3OStepCond A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 ≤ 1 ∧ (τ : ℝ) ≤ 1 / L := by
  rw [euclideanPD3OStepCond_iff, le_div_iff₀ hL]

/-- For `0 ≤ L`, the Condat–Vũ stepsize condition implies the looser PD3O/PDDY stepsize
condition. -/
theorem euclideanPD3OStepCond_of_cv {A : E →L[ℝ] F} {L : ℝ} (hL : 0 ≤ L) {τ σ : ℝ≥0}
    (hcv : EuclideanCVStepCond A L τ σ) : EuclideanPD3OStepCond A L τ σ := by
  obtain ⟨hτ, hσ, hbound⟩ := euclideanCVStepCond_iff.1 hcv
  have hτL : 0 ≤ (τ : ℝ) * L := mul_nonneg (NNReal.coe_nonneg τ) hL
  have hstA : 0 ≤ (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 := by positivity
  exact ⟨hτ, hσ, by linarith, by linarith⟩

end StepSizeConds

section CoreAlgorithms

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One step of the Euclidean primal Condat–Vũ algorithm. -/
def primalCVStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
  (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀)))
theorem primalCVStep_apply (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ≥0) (x₀ : E) (z₀ : F) : primalCVStep f g h A τ σ x₀ z₀ =
    let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
    (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ
      (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀))) := (rfl)
/-- Relational predicate for a step of the Euclidean primal Condat–Vũ algorithm. -/
def IsPrimalCVStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop := (x₁, z₁) = primalCVStep f g h A τ σ x₀ z₀
@[simp, grind =] theorem isPrimalCVStep_iff {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ≥0} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsPrimalCVStep f g h A τ σ x₀ z₀ x₁ z₁ ↔
      (x₁, z₁) = primalCVStep f g h A τ σ x₀ z₀ := (Iff.rfl)

/-- One step of the Euclidean dual Condat–Vũ algorithm. -/
def dualCVStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  (proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A ((2 : ℝ) • z₁ - z₀) + gradient h x₀)), z₁)
theorem dualCVStep_apply (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ≥0) (x₀ : E) (z₀ : F) : dualCVStep f g h A τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A ((2 : ℝ) • z₁ - z₀) + gradient h x₀)), z₁) :=
  (rfl)
/-- Relational predicate for a step of the Euclidean dual Condat–Vũ algorithm. -/
def IsDualCVStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop := (x₁, z₁) = dualCVStep f g h A τ σ x₀ z₀
@[simp, grind =] theorem isDualCVStep_iff {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ≥0} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsDualCVStep f g h A τ σ x₀ z₀ x₁ z₁ ↔ (x₁, z₁) = dualCVStep f g h A τ σ x₀ z₀ := (Iff.rfl)

/-- One step of the Euclidean primal–dual three-operator (PD3O) algorithm. -/
def pd3oStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
  (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ
    (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁)))
theorem pd3oStep_apply (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ≥0) (x₀ : E) (z₀ : F) : pd3oStep f g h A τ σ x₀ z₀ =
    let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
    (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀ +
      (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁))) := (rfl)
/-- Relational predicate for a step of the Euclidean PD3O algorithm. -/
def IsPD3OStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop := (x₁, z₁) = pd3oStep f g h A τ σ x₀ z₀
@[simp, grind =] theorem isPD3OStep_iff {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ≥0} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsPD3OStep f g h A τ σ x₀ z₀ x₁ z₁ ↔ (x₁, z₁) = pd3oStep f g h A τ σ x₀ z₀ := (Iff.rfl)

/-- One step of the Euclidean primal–dual Davis–Yin (PDDY) algorithm. -/
def pddyStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  (proximalOp f τ (x₀ - (τ : ℝ) • adjoint A ((2 : ℝ) • z₁ - z₀) -
    (τ : ℝ) • gradient h (x₀ + (τ : ℝ) • adjoint A (z₀ - z₁))), z₁)
theorem pddyStep_apply (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ≥0) (x₀ : E) (z₀ : F) : pddyStep f g h A τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • adjoint A ((2 : ℝ) • z₁ - z₀) -
      (τ : ℝ) • gradient h (x₀ + (τ : ℝ) • adjoint A (z₀ - z₁))), z₁) := (rfl)
/-- Relational predicate for a step of the Euclidean PDDY algorithm. -/
def IsPDDYStep (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop := (x₁, z₁) = pddyStep f g h A τ σ x₀ z₀
@[simp, grind =] theorem isPDDYStep_iff {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ≥0} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsPDDYStep f g h A τ σ x₀ z₀ x₁ z₁ ↔ (x₁, z₁) = pddyStep f g h A τ σ x₀ z₀ := (Iff.rfl)

/-- One step of the primal PDHG (Chambolle–Pock) algorithm. -/
def primalPDHGStep (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • adjoint A z₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀)))
theorem primalPDHGStep_apply (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : primalPDHGStep f g A τ σ x₀ z₀ =
    let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • adjoint A z₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ
      (z₀ + (σ : ℝ) • A ((2 : ℝ) • x₁ - x₀))) := (rfl)
/-- One step of the dual PDHG algorithm. -/
def dualPDHGStep (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  (proximalOp f τ (x₀ - (τ : ℝ) • adjoint A ((2 : ℝ) • z₁ - z₀)), z₁)
theorem dualPDHGStep_apply (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : dualPDHGStep f g A τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • adjoint A ((2 : ℝ) • z₁ - z₀)), z₁) := (rfl)
/-- One step of the classical proximal gradient algorithm. -/
def proximalGradStep (f : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ : E) : E :=
  proximalOp f τ (x₀ - (τ : ℝ) • gradient h x₀)
theorem proximalGradStep_apply (f : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ : E) :
    proximalGradStep f h τ x₀ = proximalOp f τ (x₀ - (τ : ℝ) • gradient h x₀) := (rfl)
/-- One step of the Loris–Verhoeven algorithm with shift. -/
def shiftedLVStep (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ ((z₀ - ((σ : ℝ) * (τ : ℝ)) •
    A (adjoint A z₀)) + (σ : ℝ) • A (x₁ - (τ : ℝ) • gradient h x₀)))
theorem shiftedLVStep_apply (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : shiftedLVStep g h A τ σ x₀ z₀ =
    let x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ ((z₀ - ((σ : ℝ) * (τ : ℝ)) •
      A (adjoint A z₀)) + (σ : ℝ) • A (x₁ - (τ : ℝ) • gradient h x₀))) := (rfl)
/-- One step of the reduced Loris–Verhoeven algorithm with shift. -/
def reducedShiftedLVStep (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let x₁ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
    ((1 - (σ : ℝ) * (τ : ℝ)) • z₀ + (σ : ℝ) • (x₁ - (τ : ℝ) • gradient h x₀)))
theorem reducedShiftedLVStep_apply (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedShiftedLVStep g h τ σ x₀ z₀ = let x₁ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
      ((1 - (σ : ℝ) * (τ : ℝ)) • z₀ + (σ : ℝ) • (x₁ - (τ : ℝ) • gradient h x₀))) := (rfl)
/-- One step of the dual Loris–Verhoeven algorithm with shift. -/
def dualShiftedLVStep (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  (x₀ - (τ : ℝ) • (adjoint A ((2 : ℝ) • z₁ - z₀) + gradient h x₀), z₁)
theorem dualShiftedLVStep_apply (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : dualShiftedLVStep g h A τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
    (x₀ - (τ : ℝ) • (adjoint A ((2 : ℝ) • z₁ - z₀) + gradient h x₀), z₁) := (rfl)
/-- One step of the reduced dual Loris–Verhoeven algorithm with shift. -/
def reducedDualShiftedLVStep (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
  (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀ + gradient h x₀), z₁)
theorem reducedDualShiftedLVStep_apply (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedDualShiftedLVStep g h τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
    (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀ + gradient h x₀), z₁) := (rfl)
/-- One step of the Loris–Verhoeven (PDFP2O / PAPC) algorithm. -/
def lorisVerhoevenStep (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : E × F :=
  let x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ ((z₀ - ((σ : ℝ) * (τ : ℝ)) •
    A (adjoint A z₀)) + (σ : ℝ) • A (x₁ - (τ : ℝ) • gradient h x₁)))
theorem lorisVerhoevenStep_apply (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) : lorisVerhoevenStep g h A τ σ x₀ z₀ =
    let x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ F) g) σ ((z₀ - ((σ : ℝ) * (τ : ℝ)) •
      A (adjoint A z₀)) + (σ : ℝ) • A (x₁ - (τ : ℝ) • gradient h x₁))) := (rfl)
/-- One step of the reduced Loris–Verhoeven (shifted-update proximal gradient) algorithm. -/
def reducedLVStep (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let x₁ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
    ((1 - (σ : ℝ) * (τ : ℝ)) • z₀ + (σ : ℝ) • (x₁ - (τ : ℝ) • gradient h x₁)))
theorem reducedLVStep_apply (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedLVStep g h τ σ x₀ z₀ = let x₁ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
      ((1 - (σ : ℝ) * (τ : ℝ)) • z₀ + (σ : ℝ) • (x₁ - (τ : ℝ) • gradient h x₁))) := (rfl)
/-- One step of the reduced primal Condat–Vũ algorithm. -/
def reducedPrimalCVStep (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (z₀ + gradient h x₀))
  (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • ((2 : ℝ) • x₁ - x₀)))
theorem reducedPrimalCVStep_apply (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedPrimalCVStep f g h τ σ x₀ z₀ =
    let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (z₀ + gradient h x₀))
    (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
      (z₀ + (σ : ℝ) • ((2 : ℝ) • x₁ - x₀))) := (rfl)
/-- One step of the reduced dual Condat–Vũ algorithm. -/
def reducedDualCVStep (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
  (proximalOp f τ (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀ + gradient h x₀)), z₁)
theorem reducedDualCVStep_apply (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedDualCVStep f g h τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀ + gradient h x₀)), z₁) := (rfl)
/-- One step of the primal–dual formulation of primal Douglas–Rachford splitting. -/
def primalDRSStep (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • z₀)
  (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • ((2 : ℝ) • x₁ - x₀)))
omit [CompleteSpace E] in theorem primalDRSStep_apply (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    primalDRSStep f g τ σ x₀ z₀ = let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • z₀)
    (x₁, proximalOp (fenchelConjugate (innerₗ E) g) σ
      (z₀ + (σ : ℝ) • ((2 : ℝ) • x₁ - x₀))) := (rfl)
/-- One step of the primal–dual formulation of dual Douglas–Rachford splitting. -/
def dualDRSStep (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
  (proximalOp f τ (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀)), z₁)
omit [CompleteSpace E] in theorem dualDRSStep_apply (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    dualDRSStep f g τ σ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) σ (z₀ + (σ : ℝ) • x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀)), z₁) := (rfl)
/-- Standard one-variable Douglas–Rachford shadow update on `E`. -/
def drsShadowStep (f g : E → EReal) (τ : ℝ≥0) (u : E) : E :=
  let p := proximalOp f τ u
  u + proximalOp g τ ((2 : ℝ) • p - u) - p
omit [CompleteSpace E] in theorem drsShadowStep_apply (f g : E → EReal) (τ : ℝ≥0) (u : E) :
    drsShadowStep f g τ u =
    let p := proximalOp f τ u; u + proximalOp g τ ((2 : ℝ) • p - u) - p := (rfl)
/-- One step of the primal–dual formulation of primal Davis–Yin splitting. -/
def primalDYSStep (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (z₀ + gradient h x₀))
  (x₁, proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ (z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) •
    ((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁)))
theorem primalDYSStep_apply (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) :
    primalDYSStep f g h τ x₀ z₀ = let x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (z₀ + gradient h x₀))
    (x₁, proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ (z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) •
      ((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁))) := (rfl)
/-- One step of the primal–dual formulation of dual Davis–Yin splitting. -/
def dualDYSStep (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) : E × E :=
  let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ (z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) • x₀)
  (proximalOp f τ
    (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀) - (τ : ℝ) • gradient h (x₀ + (τ : ℝ) • (z₀ - z₁))), z₁)
theorem dualDYSStep_apply (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) :
    dualDYSStep f g h τ x₀ z₀ =
    let z₁ := proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ (z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) • x₀)
    (proximalOp f τ (x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀) -
      (τ : ℝ) • gradient h (x₀ + (τ : ℝ) • (z₀ - z₁))), z₁) := (rfl)
/-- Standard one-variable Davis–Yin shadow update on `E`. -/
def dysShadowStep (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (u : E) : E :=
  let p := proximalOp f τ u
  u + proximalOp g τ ((2 : ℝ) • p - u - (τ : ℝ) • gradient h p) - p
theorem dysShadowStep_apply (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (u : E) :
    dysShadowStep f g h τ u = let p := proximalOp f τ u
    u + proximalOp g τ ((2 : ℝ) • p - u - (τ : ℝ) • gradient h p) - p := (rfl)

end CoreAlgorithms

section Figure1PrimalCVReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Setting `h = 0` reduces primal Condat–Vũ to primal PDHG. -/
theorem primalCVStep_zero_h (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) :
    primalCVStep f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ = primalPDHGStep f g A τ σ x₀ z₀ := by
  simp only [primalCVStep_apply, primalPDHGStep_apply, gradient_const_zero, add_zero]
/-- Setting `g = 0` in primal Condat–Vũ forces the dual update `z₁` to be `0`. -/
theorem primalCVStep_zero_g_snd (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) (z₀ : F) :
    (primalCVStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀).2 = 0 := by
  rw [primalCVStep_apply]; exact proximalOp_fenchelConjugate_const_zero hσ _
/-- Setting `g = 0` and initializing `z₀ = 0` reduces primal Condat–Vũ to proximal gradient. -/
theorem primalCVStep_zero_g (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) :
    primalCVStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 = (proximalGradStep f h τ x₀, 0) := by
  rw [primalCVStep_apply]; dsimp only
  rw [map_zero, zero_add, proximalGradStep_apply, proximalOp_fenchelConjugate_const_zero hσ _]
/-- Setting `f = 0` reduces primal Condat–Vũ to Loris–Verhoeven with shift. -/
theorem primalCVStep_zero_f (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hτ : 0 < τ) (x₀ : E) (z₀ : F) :
    primalCVStep (fun _ ↦ (0 : EReal)) g h A τ σ x₀ z₀ = shiftedLVStep g h A τ σ x₀ z₀ := by
  rw [primalCVStep_apply, shiftedLVStep_apply]; dsimp only; rw [proximalOp_const_zero hτ]
  set x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
  congr 2; rw [show (2 : ℝ) • x₁ - x₀ = x₁ - (τ : ℝ) • adjoint A z₀ - (τ : ℝ) • gradient h x₀
    by dsimp only [x₁]; module]
  simp only [map_sub, map_smul, smul_sub, smul_smul]; abel
/-- Setting `A = id` reduces primal Condat–Vũ to reduced primal Condat–Vũ. -/
theorem primalCVStep_id (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    primalCVStep f g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ =
      reducedPrimalCVStep f g h τ σ x₀ z₀ := by
  simp only [primalCVStep_apply, reducedPrimalCVStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `h = 0` reduces reduced primal Condat–Vũ to primal Douglas–Rachford. -/
theorem reducedPrimalCVStep_zero_h (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedPrimalCVStep f g (fun _ ↦ (0 : ℝ)) τ σ x₀ z₀ = primalDRSStep f g τ σ x₀ z₀ := by
  simp only [reducedPrimalCVStep_apply, primalDRSStep_apply, gradient_const_zero, add_zero]
/-- Setting `f = 0` reduces reduced primal Condat–Vũ to reduced Loris–Verhoeven with shift. -/
theorem reducedPrimalCVStep_zero_f (g : E → EReal) (h : E → ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ)
    (x₀ z₀ : E) : reducedPrimalCVStep (fun _ ↦ (0 : EReal)) g h τ σ x₀ z₀ =
      reducedShiftedLVStep g h τ σ x₀ z₀ := by
  rw [← primalCVStep_id, primalCVStep_zero_f g h (ContinuousLinearMap.id ℝ E) hτ x₀ z₀,
    shiftedLVStep_apply, reducedShiftedLVStep_apply]; dsimp only
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_smul, one_smul]
/-- Setting `A = id` reduces primal PDHG to primal Douglas–Rachford. -/
theorem primalPDHGStep_id (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) : primalPDHGStep f g
    (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ = primalDRSStep f g τ σ x₀ z₀ := by
  simp only [primalPDHGStep_apply, primalDRSStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `A = id` reduces Loris–Verhoeven with shift to reduced Loris–Verhoeven with shift. -/
theorem shiftedLVStep_id (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : shiftedLVStep g h
    (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ = reducedShiftedLVStep g h τ σ x₀ z₀ := by
  simp only [shiftedLVStep_apply, reducedShiftedLVStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, sub_smul, one_smul]

end Figure1PrimalCVReductions

section Figure2DualCVReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Setting `h = 0` reduces dual Condat–Vũ to dual PDHG. -/
theorem dualCVStep_zero_h (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) :
    dualCVStep f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ = dualPDHGStep f g A τ σ x₀ z₀ := by
  simp only [dualCVStep_apply, dualPDHGStep_apply, gradient_const_zero, add_zero]
/-- Setting `g = 0` in dual Condat–Vũ forces the dual update `z₁` to be `0` for any `z₀`. -/
theorem dualCVStep_zero_g_snd (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) (z₀ : F) :
    (dualCVStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀).2 = 0 := by
  rw [dualCVStep_apply]; exact proximalOp_fenchelConjugate_const_zero hσ _
/-- Setting `g = 0` and initializing `z₀ = 0` reduces dual Condat–Vũ to proximal gradient. -/
theorem dualCVStep_zero_g (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) :
    dualCVStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 = (proximalGradStep f h τ x₀, 0) := by
  rw [dualCVStep_apply]; dsimp only
  rw [proximalOp_fenchelConjugate_const_zero hσ _, smul_zero, sub_zero, map_zero, zero_add,
    proximalGradStep_apply]
/-- Setting `f = 0` reduces dual Condat–Vũ to dual Loris–Verhoeven with shift. -/
theorem dualCVStep_zero_f (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0} (hτ : 0 < τ)
    (x₀ : E) (z₀ : F) :
    dualCVStep (fun _ ↦ (0 : EReal)) g h A τ σ x₀ z₀ = dualShiftedLVStep g h A τ σ x₀ z₀ := by
  simp only [dualCVStep_apply, dualShiftedLVStep_apply, proximalOp_const_zero hτ]
/-- Setting `A = id` reduces dual Condat–Vũ to reduced dual Condat–Vũ. -/
theorem dualCVStep_id (f g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) : dualCVStep f g h
    (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ = reducedDualCVStep f g h τ σ x₀ z₀ := by
  simp only [dualCVStep_apply, reducedDualCVStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `h = 0` reduces reduced dual Condat–Vũ to dual Douglas–Rachford. -/
theorem reducedDualCVStep_zero_h (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    reducedDualCVStep f g (fun _ ↦ (0 : ℝ)) τ σ x₀ z₀ = dualDRSStep f g τ σ x₀ z₀ := by
  simp only [reducedDualCVStep_apply, dualDRSStep_apply, gradient_const_zero, add_zero]
/-- Setting `f = 0` reduces reduced dual Condat–Vũ to reduced dual Loris–Verhoeven with shift. -/
theorem reducedDualCVStep_zero_f (g : E → EReal) (h : E → ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ)
    (x₀ z₀ : E) : reducedDualCVStep (fun _ ↦ (0 : EReal)) g h τ σ x₀ z₀ =
      reducedDualShiftedLVStep g h τ σ x₀ z₀ := by
  simp only [reducedDualCVStep_apply, reducedDualShiftedLVStep_apply, proximalOp_const_zero hτ]
/-- Setting `A = id` reduces dual PDHG to dual Douglas–Rachford. -/
theorem dualPDHGStep_id (f g : E → EReal) (τ σ : ℝ≥0) (x₀ z₀ : E) : dualPDHGStep f g
    (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ = dualDRSStep f g τ σ x₀ z₀ := by
  simp only [dualPDHGStep_apply, dualDRSStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `A = id` reduces dual Loris–Verhoeven with shift to reduced dual Loris–Verhoeven with
shift. -/
theorem dualShiftedLVStep_id (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    dualShiftedLVStep g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ =
      reducedDualShiftedLVStep g h τ σ x₀ z₀ := by
  simp only [dualShiftedLVStep_apply, reducedDualShiftedLVStep_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

end Figure2DualCVReductions

section Figure3PD3OReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Setting `h = 0` reduces PD3O to primal PDHG. -/
theorem pd3oStep_zero_h (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x₀ : E) (z₀ : F) :
    pd3oStep f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ = primalPDHGStep f g A τ σ x₀ z₀ := by
  simp only [pd3oStep_apply, primalPDHGStep_apply, gradient_const_zero, add_zero, smul_zero,
    sub_zero]
/-- Setting `g = 0` in PD3O forces the dual update `z₁` to be `0`. -/
theorem pd3oStep_zero_g_snd (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) (z₀ : F) :
    (pd3oStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀).2 = 0 := by
  rw [pd3oStep_apply]; exact proximalOp_fenchelConjugate_const_zero hσ _
/-- Setting `g = 0` and initializing `z₀ = 0` reduces PD3O to proximal gradient. -/
theorem pd3oStep_zero_g (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) :
    pd3oStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 = (proximalGradStep f h τ x₀, 0) := by
  rw [pd3oStep_apply]; dsimp only
  rw [map_zero, zero_add, proximalGradStep_apply, proximalOp_fenchelConjugate_const_zero hσ _]
/-- Setting `f = 0` reduces PD3O to the Loris–Verhoeven algorithm. -/
theorem pd3oStep_zero_f (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0} (hτ : 0 < τ)
    (x₀ : E) (z₀ : F) :
    pd3oStep (fun _ ↦ (0 : EReal)) g h A τ σ x₀ z₀ = lorisVerhoevenStep g h A τ σ x₀ z₀ := by
  rw [pd3oStep_apply, lorisVerhoevenStep_apply]; dsimp only; rw [proximalOp_const_zero hτ]
  set x₁ := x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀)
  congr 2; rw [show (2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁ =
    (x₁ - (τ : ℝ) • gradient h x₁) - (τ : ℝ) • adjoint A z₀ by dsimp only [x₁]; module]
  rw [map_sub, map_smul, smul_sub, smul_smul]; abel
/-- Setting `A = id` and `σ = τ⁻¹` reduces PD3O to primal Davis–Yin splitting. -/
theorem pd3oStep_id_inv (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) : pd3oStep f g h
    (ContinuousLinearMap.id ℝ E) τ τ⁻¹ x₀ z₀ = primalDYSStep f g h τ x₀ z₀ := by
  simp only [pd3oStep_apply, primalDYSStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `h = 0` reduces primal Davis–Yin to primal Douglas–Rachford with `σ = τ⁻¹`. -/
theorem primalDYSStep_zero_h (f g : E → EReal) (τ : ℝ≥0) (x₀ z₀ : E) :
    primalDYSStep f g (fun _ ↦ (0 : ℝ)) τ x₀ z₀ = primalDRSStep f g τ τ⁻¹ x₀ z₀ := by
  simp only [primalDYSStep_apply, primalDRSStep_apply, gradient_const_zero, add_zero, smul_zero,
    sub_zero]
/-- Setting `A = id` and `σ = τ⁻¹` reduces primal PDHG to primal Douglas–Rachford. -/
theorem primalPDHGStep_id_inv (f g : E → EReal) (τ : ℝ≥0) (x₀ z₀ : E) : primalPDHGStep f g
    (ContinuousLinearMap.id ℝ E) τ τ⁻¹ x₀ z₀ = primalDRSStep f g τ τ⁻¹ x₀ z₀ :=
  primalPDHGStep_id f g τ τ⁻¹ x₀ z₀
/-- Setting `A = id` reduces Loris–Verhoeven to the reduced Loris–Verhoeven algorithm. -/
theorem lorisVerhoevenStep_id (g : E → EReal) (h : E → ℝ) (τ σ : ℝ≥0) (x₀ z₀ : E) :
    lorisVerhoevenStep g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ =
      reducedLVStep g h τ σ x₀ z₀ := by
  simp only [lorisVerhoevenStep_apply, reducedLVStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, sub_smul, one_smul]
/-- Moreau decomposition turns reduced Loris–Verhoeven with `σ = τ⁻¹` into proximal gradient. -/
theorem reducedLVStep_inv_proximalGrad {g : E → EReal} (hg : InGamma0 g) (h : E → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) :
    let xz := reducedLVStep g h τ τ⁻¹ x₀ z₀
    xz.2 = proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹
        ((τ : ℝ)⁻¹ • (xz.1 - (τ : ℝ) • gradient h xz.1)) ∧
      xz.1 - (τ : ℝ) • (xz.2 + gradient h xz.1) = proximalGradStep g h τ xz.1 := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  dsimp only [reducedLVStep]; set x₁ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
  set z₁ := proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ ((1 - ((τ⁻¹ : ℝ≥0) : ℝ) * (τ : ℝ)) •
    z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) • (x₁ - (τ : ℝ) • gradient h x₁))
  have hz₁ : z₁ = proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹
      ((τ : ℝ)⁻¹ • (x₁ - (τ : ℝ) • gradient h x₁)) := by
    dsimp only [z₁]
    rw [NNReal.coe_inv, inv_mul_cancel₀ hτ_pos.ne', sub_self, zero_smul, zero_add]
  have hmoreau := VariationalAnalysis.moreau_decomposition_proximalOp hg.isProperPotential
    hg.convex_epigraph hg.lowerSemicontinuous hτ (x₁ - (τ : ℝ) • gradient h x₁)
  rw [← hz₁] at hmoreau; refine ⟨hz₁, ?_⟩
  rw [proximalGradStep_apply, show x₁ - (τ : ℝ) • (z₁ + gradient h x₁) =
    (x₁ - (τ : ℝ) • gradient h x₁) - (τ : ℝ) • z₁ by module]
  exact (eq_sub_of_add_eq hmoreau.symm).symm
/-- Moreau decomposition equivalence between primal Davis–Yin and the classic one-variable
Davis–Yin shadow update via `u₀ = x₀ - τ • (z₀ + ∇h(x₀))`. -/
theorem primalDYSStep_shadow (f : E → EReal) {g : E → EReal} (hg : InGamma0 g) (h : E → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) : let u₀ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
    let xz := primalDYSStep f g h τ x₀ z₀; xz.1 = proximalOp f τ u₀ ∧
      xz.1 - (τ : ℝ) • (xz.2 + gradient h xz.1) = dysShadowStep f g h τ u₀ := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  dsimp only [primalDYSStep]; set u₀ := x₀ - (τ : ℝ) • (z₀ + gradient h x₀)
  set x₁ := proximalOp f τ u₀
  have hmoreau := VariationalAnalysis.moreau_decomposition_proximalOp hg.isProperPotential
    hg.convex_epigraph hg.lowerSemicontinuous hτ ((2 : ℝ) • x₁ - u₀ - (τ : ℝ) • gradient h x₁)
  rw [show (τ : ℝ)⁻¹ • ((2 : ℝ) • x₁ - u₀ - (τ : ℝ) • gradient h x₁) = z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) •
      ((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁) by
    rw [show (2 : ℝ) • x₁ - u₀ - (τ : ℝ) • gradient h x₁ = (τ : ℝ) • z₀ +
      ((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁) by
        dsimp only [u₀]; module,
      NNReal.coe_inv, smul_add, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]] at hmoreau
  have hτz := eq_sub_of_add_eq' hmoreau.symm
  refine ⟨rfl, ?_⟩
  rw [dysShadowStep_apply]; dsimp only; rw [smul_add, sub_add_eq_sub_sub, hτz]; module
/-- Moreau decomposition equivalence between primal Douglas–Rachford and the classic
one-variable Douglas–Rachford shadow update via `u₀ = x₀ - τ • z₀`. -/
theorem primalDRSStep_shadow (f : E → EReal) {g : E → EReal} (hg : InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (x₀ z₀ : E) : let u₀ := x₀ - (τ : ℝ) • z₀
    let xz := primalDRSStep f g τ τ⁻¹ x₀ z₀
    xz.1 = proximalOp f τ u₀ ∧ xz.1 - (τ : ℝ) • xz.2 = drsShadowStep f g τ u₀ := by
  simpa only [primalDYSStep_zero_h, gradient_const_zero, add_zero, smul_zero, sub_zero,
    dysShadowStep_apply, drsShadowStep_apply] using
    primalDYSStep_shadow f hg (fun _ ↦ (0 : ℝ)) hτ x₀ z₀
/-- Setting `f = 0` in primal Davis–Yin yields reduced Loris–Verhoeven with `σ = τ⁻¹`. -/
theorem primalDYSStep_zero_f (g : E → EReal) (h : E → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) :
    primalDYSStep (fun _ ↦ (0 : EReal)) g h τ x₀ z₀ = reducedLVStep g h τ τ⁻¹ x₀ z₀ := by
  rw [← pd3oStep_id_inv, pd3oStep_zero_f g h (ContinuousLinearMap.id ℝ E) hτ x₀ z₀,
    lorisVerhoevenStep_id]
/-- Setting `h = 0` reduces the Davis–Yin shadow step to the Douglas–Rachford shadow step. -/
theorem dysShadowStep_zero_h (f g : E → EReal) (τ : ℝ≥0) (u : E) :
    dysShadowStep f g (fun _ ↦ (0 : ℝ)) τ u = drsShadowStep f g τ u := by
  simp only [dysShadowStep_apply, drsShadowStep_apply, gradient_const_zero, smul_zero, sub_zero]
/-- Setting `f = 0` reduces the Davis–Yin shadow step to proximal gradient. -/
theorem dysShadowStep_zero_f (g : E → EReal) (h : E → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (u : E) :
    dysShadowStep (fun _ ↦ (0 : EReal)) g h τ u = proximalGradStep g h τ u := by
  rw [dysShadowStep_apply, proximalGradStep_apply]; dsimp only
  rw [proximalOp_const_zero hτ, show (2 : ℝ) • u - u = u by module]; module
/-- Setting `g = 0` simplifies the Davis–Yin shadow step to gradient descent from
`prox_{τ f}(u)`. -/
theorem dysShadowStep_zero_g (f : E → EReal) (h : E → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (u : E) :
    dysShadowStep f (fun _ ↦ (0 : EReal)) h τ u =
      proximalOp f τ u - (τ : ℝ) • gradient h (proximalOp f τ u) := by
  rw [dysShadowStep_apply]; dsimp only; rw [proximalOp_const_zero hτ]; module
/-- Setting `f = 0` in primal Davis–Yin recovers proximal gradient on the shadow variable. -/
theorem primalDYSStep_zero_f_proximalGrad {g : E → EReal} (hg : InGamma0 g) (h : E → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) :
    let xz := primalDYSStep (fun _ ↦ (0 : EReal)) g h τ x₀ z₀
    xz.1 = x₀ - (τ : ℝ) • (z₀ + gradient h x₀) ∧
      xz.1 - (τ : ℝ) • (xz.2 + gradient h xz.1) = proximalGradStep g h τ xz.1 := by
  rw [primalDYSStep_zero_f g h hτ x₀ z₀]
  exact ⟨by rw [reducedLVStep_apply], (reducedLVStep_inv_proximalGrad hg h hτ x₀ z₀).2⟩

end Figure3PD3OReductions

section Figure4PDDYReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Setting `h = 0` reduces PDDY to dual PDHG. -/
theorem pddyStep_zero_h (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ≥0) (x₀ : E)
    (z₀ : F) : pddyStep f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ = dualPDHGStep f g A τ σ x₀ z₀ := by
  simp only [pddyStep_apply, dualPDHGStep_apply, gradient_const_zero, smul_zero, sub_zero]
/-- Setting `g = 0` in PDDY forces the dual update `z₁` to be `0` for any `z₀`. -/
theorem pddyStep_zero_g_snd (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) (z₀ : F) :
    (pddyStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀).2 = 0 := by
  rw [pddyStep_apply]; exact proximalOp_fenchelConjugate_const_zero hσ _
/-- Setting `g = 0` and initializing `z₀ = 0` reduces PDDY to proximal gradient. -/
theorem pddyStep_zero_g (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0}
    (hσ : 0 < σ) (x₀ : E) :
    pddyStep f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 = (proximalGradStep f h τ x₀, 0) := by
  rw [pddyStep_apply]; dsimp only; rw [proximalOp_fenchelConjugate_const_zero hσ _, smul_zero,
    sub_zero, map_zero, smul_zero, add_zero, sub_zero, proximalGradStep_apply]
/-- Setting `A = id` and `σ = τ⁻¹` reduces PDDY to dual Davis–Yin splitting. -/
theorem pddyStep_id_inv (f g : E → EReal) (h : E → ℝ) (τ : ℝ≥0) (x₀ z₀ : E) : pddyStep f g h
    (ContinuousLinearMap.id ℝ E) τ τ⁻¹ x₀ z₀ = dualDYSStep f g h τ x₀ z₀ := by
  simp only [pddyStep_apply, dualDYSStep_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
/-- Setting `h = 0` reduces dual Davis–Yin to dual Douglas–Rachford with `σ = τ⁻¹`. -/
theorem dualDYSStep_zero_h (f g : E → EReal) (τ : ℝ≥0) (x₀ z₀ : E) :
    dualDYSStep f g (fun _ ↦ (0 : ℝ)) τ x₀ z₀ = dualDRSStep f g τ τ⁻¹ x₀ z₀ := by
  simp only [dualDYSStep_apply, dualDRSStep_apply, gradient_const_zero, smul_zero, sub_zero]
/-- Setting `A = id` and `σ = τ⁻¹` reduces dual PDHG to dual Douglas–Rachford. -/
theorem dualPDHGStep_id_inv (f g : E → EReal) (τ : ℝ≥0) (x₀ z₀ : E) : dualPDHGStep f g
    (ContinuousLinearMap.id ℝ E) τ τ⁻¹ x₀ z₀ = dualDRSStep f g τ τ⁻¹ x₀ z₀ :=
  dualPDHGStep_id f g τ τ⁻¹ x₀ z₀
/-- Moreau decomposition symmetry between dual Davis–Yin and the primal Davis–Yin shadow step
with `f` and `g` exchanged, via `v₀ = x₀ + τ • z₀`. -/
theorem dualDYSStep_shadow (f : E → EReal) {g : E → EReal} (hg : InGamma0 g) (h : E → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) : let v₀ := x₀ + (τ : ℝ) • z₀
    let xz := dualDYSStep f g h τ x₀ z₀; x₀ + (τ : ℝ) • (z₀ - xz.2) = proximalOp g τ v₀ ∧
      xz.1 = proximalOp f τ ((2 : ℝ) • proximalOp g τ v₀ - v₀ -
        (τ : ℝ) • gradient h (proximalOp g τ v₀)) ∧
      xz.1 + (τ : ℝ) • xz.2 = dysShadowStep g f h τ v₀ := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  dsimp only [dualDYSStep]; set v₀ := x₀ + (τ : ℝ) • z₀; set y₁ := proximalOp g τ v₀
  set z₁ := proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ (z₀ + ((τ⁻¹ : ℝ≥0) : ℝ) • x₀)
  have hmoreau := VariationalAnalysis.moreau_decomposition_proximalOp hg.isProperPotential
    hg.convex_epigraph hg.lowerSemicontinuous hτ v₀
  rw [show proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹ ((τ : ℝ)⁻¹ • v₀) = z₁ by
    dsimp only [z₁]; congr 1; rw [NNReal.coe_inv, show v₀ = x₀ + (τ : ℝ) • z₀ by rfl, smul_add,
      smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul, add_comm]] at hmoreau
  have hτz₁ : (τ : ℝ) • z₁ = v₀ - y₁ := eq_sub_of_add_eq' hmoreau.symm
  have hy_eq : x₀ + (τ : ℝ) • (z₀ - z₁) = y₁ := by rw [smul_sub, hτz₁]; dsimp only [v₀]; module
  have hx_arg : x₀ - (τ : ℝ) • ((2 : ℝ) • z₁ - z₀) - (τ : ℝ) • gradient h
      (x₀ + (τ : ℝ) • (z₀ - z₁)) = (2 : ℝ) • y₁ - v₀ - (τ : ℝ) • gradient h y₁ := by
    rw [hy_eq, smul_sub, show (τ : ℝ) • ((2 : ℝ) • z₁) = (2 : ℝ) • ((τ : ℝ) • z₁) by module,
      hτz₁]; dsimp only [v₀]; module
  refine ⟨hy_eq, by rw [hx_arg], ?_⟩
  rw [hx_arg, dysShadowStep_apply]; dsimp only; rw [hτz₁]; module
/-- Moreau decomposition symmetry between dual Douglas–Rachford and the primal Douglas–Rachford
shadow step with `f` and `g` exchanged, via `v₀ = x₀ + τ • z₀`. -/
theorem dualDRSStep_shadow (f : E → EReal) {g : E → EReal} (hg : InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (x₀ z₀ : E) : let v₀ := x₀ + (τ : ℝ) • z₀
    let xz := dualDRSStep f g τ τ⁻¹ x₀ z₀; xz.1 + (τ : ℝ) • xz.2 = drsShadowStep g f τ v₀ := by
  simpa only [dualDYSStep_zero_h, dysShadowStep_zero_h] using
    (dualDYSStep_shadow f hg (fun _ ↦ (0 : ℝ)) hτ x₀ z₀).2.2
/-- Setting `f = 0` in dual Davis–Yin recovers proximal gradient on the shadow iterate
`y₁ = prox_{τ g}(x₀ + τ z₀)`. -/
theorem dualDYSStep_zero_f_proximalGrad {g : E → EReal} (hg : InGamma0 g) (h : E → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x₀ z₀ : E) : let y₁ := proximalOp g τ (x₀ + (τ : ℝ) • z₀)
    let xz₁ := dualDYSStep (fun _ ↦ (0 : EReal)) g h τ x₀ z₀
    xz₁.1 + (τ : ℝ) • xz₁.2 = y₁ - (τ : ℝ) • gradient h y₁ ∧
      proximalOp g τ (xz₁.1 + (τ : ℝ) • xz₁.2) = proximalGradStep g h τ y₁ := by
  have hs := dualDYSStep_shadow (fun _ ↦ (0 : EReal)) hg h hτ x₀ z₀; dsimp only at hs ⊢
  rw [hs.2.2, dysShadowStep_zero_g g h hτ (x₀ + (τ : ℝ) • z₀)]; exact ⟨rfl, rfl⟩
/-- Dual PDHG swaps primal and dual roles relative to primal PDHG applied to
`(g⋆, f⋆, -Aᵀ, σ, τ)`. -/
theorem dualPDHGStep_prod_swap {f : E → EReal} (hf : InGamma0 f) (g : F → EReal) (A : E →L[ℝ] F)
    (τ σ : ℝ≥0) (x₀ : E) (z₀ : F) : (dualPDHGStep f g A τ σ x₀ z₀).swap =
      primalPDHGStep (fenchelConjugate (innerₗ F) g) (fenchelConjugate (innerₗ E) f)
        (-adjoint A) σ τ z₀ x₀ := by
  rw [dualPDHGStep_apply, primalPDHGStep_apply]; dsimp only
  rw [Prod.swap_prod_mk, map_neg, ContinuousLinearMap.adjoint_adjoint, neg_apply, neg_apply,
    smul_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, hf.biconjugate_eq]
/-- Sequence predicate for PDDY iterations. -/
def IsPDDYSeq (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x : ℕ → E) (z : ℕ → F) : Prop :=
  ∀ k : ℕ, (x (k + 1), z (k + 1)) = pddyStep f g h A τ σ (x k) (z k)
@[simp, grind =] theorem isPDDYSeq_iff {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ≥0} {x : ℕ → E} {z : ℕ → F} : IsPDDYSeq f g h A τ σ x z ↔
      ∀ k : ℕ, (x (k + 1), z (k + 1)) = pddyStep f g h A τ σ (x k) (z k) := (Iff.rfl)
/-- Sequence predicate for Loris–Verhoeven iterations. -/
def IsLorisVerhoevenSeq (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ≥0)
    (x : ℕ → E) (z : ℕ → F) : Prop :=
  ∀ k : ℕ, (x (k + 1), z (k + 1)) = lorisVerhoevenStep g h A τ σ (x k) (z k)
@[simp, grind =] theorem isLorisVerhoevenSeq_iff {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F}
    {τ σ : ℝ≥0} {x : ℕ → E} {z : ℕ → F} : IsLorisVerhoevenSeq g h A τ σ x z ↔
      ∀ k : ℕ, (x (k + 1), z (k + 1)) = lorisVerhoevenStep g h A τ σ (x k) (z k) := (Iff.rfl)
/-- Exact correspondence from PDDY with `f = 0` to Loris–Verhoeven via
`xLV k := x k + τ • Aᵀ (z k - z (k + 1))` and `zLV k := z (k + 2)`. -/
theorem isPDDYSeq_zero_f_to_isLorisVerhoevenSeq {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F}
    {τ σ : ℝ≥0} (hτ : 0 < τ) {x : ℕ → E} {z : ℕ → F}
    (hpddy : IsPDDYSeq (fun _ ↦ (0 : EReal)) g h A τ σ x z) :
    let xLV : ℕ → E := fun k ↦ x k + (τ : ℝ) • adjoint A (z k - z (k + 1))
    let zLV : ℕ → F := fun k ↦ z (k + 2)
    IsLorisVerhoevenSeq g h A τ σ xLV zLV ∧
      ∀ k : ℕ, x (k + 1) = xLV k - (τ : ℝ) • (adjoint A (z (k + 1)) + gradient h (xLV k)) := by
  have hz : ∀ k : ℕ, z (k + 1) = proximalOp (fenchelConjugate (innerₗ F) g) σ
      (z k + (σ : ℝ) • A (x k)) := fun k ↦ (congrArg Prod.snd (hpddy k)).trans
        (by rw [pddyStep_apply])
  have hx : ∀ k : ℕ, x (k + 1) = (x k + (τ : ℝ) • adjoint A (z k - z (k + 1))) -
      (τ : ℝ) • (adjoint A (z (k + 1)) +
        gradient h (x k + (τ : ℝ) • adjoint A (z k - z (k + 1)))) := fun k ↦ by
    have hk := congrArg Prod.fst (hpddy k); rw [pddyStep_apply] at hk; dsimp only at hk
    rw [← hz k, proximalOp_const_zero hτ] at hk
    rw [hk]; simp only [map_sub, map_smul, smul_sub, smul_add]; module
  refine ⟨fun k ↦ ?_, hx⟩; rw [lorisVerhoevenStep_apply]; dsimp only
  have h1 : x (k + 1) + (τ : ℝ) • adjoint A (z (k + 1) - z (k + 2)) =
      (x k + (τ : ℝ) • adjoint A (z k - z (k + 1))) - (τ : ℝ) • (adjoint A (z (k + 2)) +
        gradient h (x k + (τ : ℝ) • adjoint A (z k - z (k + 1)))) := by
    rw [hx k]; simp only [map_sub, smul_sub, smul_add]; module
  refine Prod.ext h1 ?_; dsimp only; rw [hz (k + 2), hx (k + 1), ← h1]
  simp only [Nat.add_assoc, Nat.reduceAdd]; congr 1
  simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]; abel
/-- Exact converse correspondence from Loris–Verhoeven to PDDY with `f = 0` via
`x k := xLV (k + 1) - τ • (Aᵀ (zLV k) + ∇h(xLV (k + 1)))` and `z k := zLV k`. -/
theorem isLorisVerhoevenSeq_to_isPDDYSeq_zero_f {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F}
    {τ σ : ℝ≥0} (hτ : 0 < τ) {xLV : ℕ → E} {zLV : ℕ → F}
    (hlv : IsLorisVerhoevenSeq g h A τ σ xLV zLV) :
    let x : ℕ → E := fun k ↦
      xLV (k + 1) - (τ : ℝ) • (adjoint A (zLV k) + gradient h (xLV (k + 1)))
    let z : ℕ → F := zLV
    IsPDDYSeq (fun _ ↦ (0 : EReal)) g h A τ σ x z := by
  have hxLV : ∀ k : ℕ, xLV (k + 1) =
      xLV k - (τ : ℝ) • (adjoint A (zLV k) + gradient h (xLV k)) :=
    fun k ↦ (congrArg Prod.fst (hlv k)).trans (by rw [lorisVerhoevenStep_apply])
  have hzLV : ∀ k : ℕ, zLV (k + 1) = proximalOp (fenchelConjugate (innerₗ F) g) σ
      ((zLV k - ((σ : ℝ) * (τ : ℝ)) • A (adjoint A (zLV k))) +
        (σ : ℝ) • A (xLV (k + 1) - (τ : ℝ) • gradient h (xLV (k + 1)))) :=
    fun k ↦ (congrArg Prod.snd (hlv k)).trans (by rw [lorisVerhoevenStep_apply, ← hxLV k])
  intro x z k; rw [pddyStep_apply]; dsimp only; rw [proximalOp_const_zero hτ]
  have hzk : z (k + 1) = proximalOp (fenchelConjugate (innerₗ F) g) σ
      (z k + (σ : ℝ) • A (x k)) := by
    dsimp only [x, z]; rw [hzLV k]; congr 1
    simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]; abel
  have hshift : xLV (k + 1) - (τ : ℝ) • (adjoint A (zLV k) + gradient h (xLV (k + 1))) +
      (τ : ℝ) • adjoint A (zLV k - zLV (k + 1)) = xLV (k + 2) := by
    rw [hxLV (k + 1)]; simp only [map_sub, smul_sub, smul_add]; module
  refine Prod.ext ?_ hzk
  rw [← hzk]; dsimp only [x, z]; rw [hshift, hxLV (k + 1)]
  simp only [map_sub, map_smul, smul_sub, smul_add]; module

end Figure4PDDYReductions

end Papers.arxiv_2203_00252

end

end
