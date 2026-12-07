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

public import Papers.arxiv_2203_00252.EuclideanSplitting
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# O'Connor–Vandenberghe Completion Reformulations (Section 3)

Formalizes the completion reformulation of Section 3 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), under standard Lean axioms:

* Scaled orthogonal row-completion `IsScaledRowCompletion` (`A ∘ A† + B ∘ B† = α I`) and
  existence via positive operator square roots (`exists_isScaledRowCompletion`,
  `exists_isScaledRowCompletion_pd3o`, `exists_isScaledRowCompletion_cv`).
* Product Hilbert space lifts on `WithLp 2 (E × G)`: `completionRowOp`, `completionLiftPrimal`,
  `completionLiftSmooth`, `completionLiftDual`, their `InGamma0`, gradient, Lipschitz gradient,
  and proximal/conjugate-proximal formulas.
* Exact single-step, iterative-sequence, and finite-dimensional existence reductions for all six
  completion arrows: reduced primal/dual Condat–Vũ to primal/dual Condat–Vũ, primal/dual
  Douglas–Rachford to primal/dual PDHG, primal Davis–Yin to PD3O, and dual Davis–Yin to PDDY.
-/

public section

noncomputable section

open Filter Set Topology
open ContinuousLinearMap (adjoint)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 proximalOp halfNormSq charIndicator)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

section RowCompletion

section RowCompletionDef

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Scaled tight row-frame completion relation `A ∘ A† + B ∘ B† = α • id`. -/
def IsScaledRowCompletion (A : E →L[ℝ] F) (B : G →L[ℝ] F) (α : ℝ) : Prop :=
  A.comp (adjoint A) + B.comp (adjoint B) = α • ContinuousLinearMap.id ℝ F

@[simp, grind =] theorem isScaledRowCompletion_iff {A : E →L[ℝ] F} {B : G →L[ℝ] F} {α : ℝ} :
    IsScaledRowCompletion A B α ↔
      A.comp (adjoint A) + B.comp (adjoint B) = α • ContinuousLinearMap.id ℝ F := (Iff.rfl)

end RowCompletionDef

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Existence of a self-adjoint square-root completion `B : F →L[ℝ] F` satisfying
`A ∘ A† + B ∘ B† = α • id` whenever `F` is finite-dimensional and `‖A‖ ^ 2 ≤ α`. -/
theorem exists_isScaledRowCompletion (A : E →L[ℝ] F) {α : ℝ} (hα : ‖A‖ ^ 2 ≤ α) :
    ∃ B : F →L[ℝ] F, IsScaledRowCompletion A B α := by
  let T : F →L[ℝ] F := α • ContinuousLinearMap.id ℝ F - A.comp (adjoint A)
  have hTsym : T.IsSymmetric := fun x y ↦ by
    change ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
    dsimp only [T]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_right A (adjoint A x) y,
      ← ContinuousLinearMap.adjoint_inner_left A (adjoint A y) x]
  have hTnonneg : ∀ z : F, 0 ≤ ⟪T z, z⟫_ℝ := fun z ↦ by
    have hnorm : ‖adjoint A z‖ ^ 2 ≤ α * ‖z‖ ^ 2 := by
      have h1 : ‖adjoint A z‖ ≤ ‖A‖ * ‖z‖ := by
        simpa [LinearIsometryEquiv.norm_map] using (adjoint A).le_opNorm z
      have hsq : ‖adjoint A z‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z‖ ^ 2 := by
        nlinarith [norm_nonneg (adjoint A z), norm_nonneg A, norm_nonneg z]
      exact hsq.trans (mul_le_mul_of_nonneg_right hα (sq_nonneg ‖z‖))
    have hTinner : ⟪T z, z⟫_ℝ = α * ‖z‖ ^ 2 - ‖adjoint A z‖ ^ 2 := by
      dsimp only [T]
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right A (adjoint A z) z, real_inner_self_eq_norm_sq]
    linarith
  have hTpos_clm : T.IsPositive := (ContinuousLinearMap.isPositive_iff T).2 ⟨hTsym, hTnonneg⟩
  have hTpos : (T : F →ₗ[ℝ] F).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff T).2 hTpos_clm
  let B : F →L[ℝ] F := hTpos.sqrt.toContinuousLinearMap
  have hBpos : B.IsPositive :=
    (LinearMap.isPositive_toContinuousLinearMap_iff _).2 hTpos.sqrt_isPositive
  have hBadj : adjoint B = B := hBpos.isSelfAdjoint.adjoint_eq
  refine ⟨B, ?_⟩
  rw [isScaledRowCompletion_iff]
  ext z
  have hsq : B (B z) = T z := by
    change (hTpos.sqrt ∘ₗ hTpos.sqrt) z = T z
    rw [hTpos.sqrt_sq]
    rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, hBadj, hsq, T, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  abel

/-- Existence of a row completion with `α = (σ * τ)⁻¹` under the PD3O/PDDY stepsize condition. -/
theorem exists_isScaledRowCompletion_pd3o {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanPD3OStepCond A L τ σ) :
    ∃ B : F →L[ℝ] F, IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹) := by
  obtain ⟨hτ, hσ, hstA, _⟩ := euclideanPD3OStepCond_iff.1 hcond
  have hst_pos : (0 : ℝ) < (σ : ℝ) * (τ : ℝ) :=
    mul_pos (NNReal.coe_pos.2 hσ) (NNReal.coe_pos.2 hτ)
  refine exists_isScaledRowCompletion A ?_
  rw [← one_div, le_div_iff₀ hst_pos]
  simpa [mul_comm] using hstA

/-- Existence of a row completion and reduced dual stepsize `σ_red > 0` under the Condat–Vũ
stepsize condition with `τ * L < 1`. -/
theorem exists_isScaledRowCompletion_cv {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanCVStepCond A L τ σ) (hτL : (τ : ℝ) * L < 1) :
    ∃ (B : F →L[ℝ] F) (σ_red : ℝ≥0), 0 < σ_red ∧
      EuclideanCVStepCond (ContinuousLinearMap.id ℝ (WithLp 2 (E × F))) L τ σ_red ∧
      IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ)) := by
  obtain ⟨hτ, hσ, hbound⟩ := euclideanCVStepCond_iff.1 hcond
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.2 hσ
  let σ_red : ℝ≥0 := ⟨(1 - (τ : ℝ) * L) / (τ : ℝ), div_nonneg (sub_nonneg.2 hτL.le) hτ_pos.le⟩
  have hσ_red_pos : 0 < σ_red := by
    change (0 : ℝ) < (1 - (τ : ℝ) * L) / (τ : ℝ)
    exact div_pos (sub_pos.2 hτL) hτ_pos
  have hnormA : ‖A‖ ^ 2 ≤ (σ_red : ℝ) / (σ : ℝ) := by
    have hst : (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 ≤ 1 - (τ : ℝ) * L := by linarith
    have hdiv : ‖A‖ ^ 2 ≤ (1 - (τ : ℝ) * L) / ((σ : ℝ) * (τ : ℝ)) :=
      (le_div_iff₀ (mul_pos hσ_pos hτ_pos)).2 (by linarith)
    refine hdiv.trans_eq ?_
    change (1 - (τ : ℝ) * L) / ((σ : ℝ) * (τ : ℝ)) = ((1 - (τ : ℝ) * L) / (τ : ℝ)) / (σ : ℝ)
    field_simp [hσ_pos.ne', hτ_pos.ne']
  obtain ⟨B, hB⟩ := exists_isScaledRowCompletion A hnormA
  refine ⟨B, σ_red, hσ_red_pos, ?_, hB⟩
  refine euclideanCVStepCond_iff.2 ⟨hτ, hσ_red_pos, ?_⟩
  have hid : ‖ContinuousLinearMap.id ℝ (WithLp 2 (E × F))‖ ^ 2 ≤ 1 := by
    have h1 : ‖ContinuousLinearMap.id ℝ (WithLp 2 (E × F))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ (WithLp 2 (E × F)))]
  have hsrτ : (σ_red : ℝ) * (τ : ℝ) = 1 - (τ : ℝ) * L := by
    change ((1 - (τ : ℝ) * L) / (τ : ℝ)) * (τ : ℝ) = 1 - (τ : ℝ) * L
    field_simp [hτ_pos.ne']
  have hmul : (σ_red : ℝ) * (τ : ℝ) * ‖ContinuousLinearMap.id ℝ (WithLp 2 (E × F))‖ ^ 2 ≤
      (σ_red : ℝ) * (τ : ℝ) := mul_le_of_le_one_right (by positivity) hid
  linarith

end RowCompletion

section ProductSpaceLifts

private lemma lp_ext {E G : Type*} {u v : WithLp 2 (E × G)} (h1 : u.fst = v.fst)
    (h2 : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Lifted primal nonsmooth term `u ↦ f u.fst + δ_{0}(u.snd)` on `WithLp 2 (E × G)`. -/
def completionLiftPrimal {E G : Type*} [Zero G] (f : E → EReal) (u : WithLp 2 (E × G)) : EReal :=
  f u.fst + charIndicator ({0} : Set G) u.snd

@[simp, grind =] theorem completionLiftPrimal_apply {E G : Type*} [Zero G] (f : E → EReal)
    (u : WithLp 2 (E × G)) :
    completionLiftPrimal f u = f u.fst + charIndicator ({0} : Set G) u.snd := (rfl)

/-- Lifted smooth term `u ↦ h u.fst` on `WithLp 2 (E × G)`. -/
def completionLiftSmooth {E G : Type*} (h : E → ℝ) (u : WithLp 2 (E × G)) : ℝ := h u.fst

@[simp, grind =] theorem completionLiftSmooth_apply {E G : Type*} (h : E → ℝ)
    (u : WithLp 2 (E × G)) : completionLiftSmooth h u = h u.fst := (rfl)

section BasicOps

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Block row operator `(x, y) ↦ A x + B y` on the Hilbert product `WithLp 2 (E × G)`. -/
def completionRowOp (A : E →L[ℝ] F) (B : G →L[ℝ] F) : WithLp 2 (E × G) →L[ℝ] F :=
  A.comp (WithLp.fstL 2 ℝ E G) + B.comp (WithLp.sndL 2 ℝ E G)

@[simp, grind =] theorem completionRowOp_apply (A : E →L[ℝ] F) (B : G →L[ℝ] F)
    (u : WithLp 2 (E × G)) : completionRowOp A B u = A u.fst + B u.snd := (rfl)

/-- Lifted dualized nonsmooth term `u ↦ g (A u.fst + B u.snd)` on `WithLp 2 (E × G)`. -/
def completionLiftDual (g : F → EReal) (A : E →L[ℝ] F) (B : G →L[ℝ] F)
    (u : WithLp 2 (E × G)) : EReal :=
  g (completionRowOp A B u)

@[simp, grind =] theorem completionLiftDual_apply (g : F → EReal) (A : E →L[ℝ] F) (B : G →L[ℝ] F)
    (u : WithLp 2 (E × G)) :
    completionLiftDual g A B u = g (completionRowOp A B u) := (rfl)

/-- Lifting `f ∈ Γ₀(E)` to `WithLp 2 (E × G)` via `f u.fst + δ_{0}(u.snd)` preserves `Γ₀`. -/
theorem inGamma0_completionLiftPrimal {f : E → EReal} (hf : InGamma0 f) :
    InGamma0 (completionLiftPrimal (G := G) f) := by
  have hf1 : InGamma0 (fun u : WithLp 2 (E × G) ↦ f u.fst) := by
    refine ⟨⟨fun u ↦ hf.ne_bot u.fst, ?_⟩,
      hf.lowerSemicontinuous.comp (WithLp.fstL 2 ℝ E G).continuous, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
      exact ⟨WithLp.toLp 2 (x₀, (0 : G)), hx₀⟩
    · intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ a b ha hb hab
      exact hf.convex_epigraph (x := (u₁.fst, t₁)) (y := (u₂.fst, t₂)) h₁ h₂ ha hb hab
  have hind : InGamma0 (fun u : WithLp 2 (E × G) ↦ charIndicator ({0} : Set G) u.snd) := by
    have h0 : InGamma0 (charIndicator ({0} : Set G)) :=
      VariationalAnalysis.inGamma0_charIndicator_iff.2
        ⟨singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩
    refine ⟨⟨fun u ↦ h0.ne_bot u.snd, ⟨WithLp.toLp 2 ((0 : E), (0 : G)), by simp⟩⟩,
      h0.lowerSemicontinuous.comp (WithLp.sndL 2 ℝ E G).continuous, ?_⟩
    intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ a b ha hb hab
    exact h0.convex_epigraph (x := (u₁.snd, t₁)) (y := (u₂.snd, t₂)) h₁ h₂ ha hb hab
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact hf1.add_of_exists_ne_top hind ⟨WithLp.toLp 2 (x₀, (0 : G)), hx₀, by simp⟩

/-- Convexity of `h` on `univ` lifts to convexity of `completionLiftSmooth h` on `univ`. -/
theorem convexOn_completionLiftSmooth {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (completionLiftSmooth (G := G) h) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [completionLiftSmooth_apply, WithLp.add_fst, WithLp.smul_fst]
  exact hh.2 (mem_univ u.fst) (mem_univ v.fst) ha hb hab

end BasicOps

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Adjoint of the block row operator: `z ↦ (A† z, B† z)` in `WithLp 2 (E × G)`. -/
@[simp] theorem adjoint_completionRowOp (A : E →L[ℝ] F) (B : G →L[ℝ] F) (z : F) :
    adjoint (completionRowOp A B) z = WithLp.toLp 2 (adjoint A z, adjoint B z) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, completionRowOp_apply, inner_add_right,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Under scaled row completion `A ∘ A† + B ∘ B† = α • id`, `M ∘ M† = α • id`. -/
theorem completionRowOp_comp_adjoint {A : E →L[ℝ] F} {B : G →L[ℝ] F} {α : ℝ}
    (hcomp : IsScaledRowCompletion A B α) (z : F) :
    completionRowOp A B (adjoint (completionRowOp A B) z) = α • z := by
  rw [adjoint_completionRowOp, completionRowOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  have hz := congrArg (fun T : F →L[ℝ] F ↦ T z) (isScaledRowCompletion_iff.1 hcomp)
  simpa using hz

/-- Surjectivity right-inverse for `completionRowOp` when `α ≠ 0`. -/
theorem completionRowOp_right_inv {A : E →L[ℝ] F} {B : G →L[ℝ] F} {α : ℝ}
    (hcomp : IsScaledRowCompletion A B α) (hα : α ≠ 0) (y : F) :
    completionRowOp A B (α⁻¹ • adjoint (completionRowOp A B) y) = y := by
  rw [map_smul, completionRowOp_comp_adjoint hcomp, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Proximal operator of the lifted primal function projects the second coordinate to `0` and
acts via `prox_{τ f}` on the first coordinate. -/
theorem proximalOp_completionLiftPrimal {f : E → EReal} (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : E) (y : G) :
    proximalOp (completionLiftPrimal (G := G) f) τ (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (proximalOp f τ x, 0) := by
  have hlift := inGamma0_completionLiftPrimal (G := G) hf
  refine ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hlift.isProperPotential
    hlift.convex_epigraph hlift.lowerSemicontinuous hτ).2 ?_).symm
  let p := proximalOp f τ x
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous hτ x
  rw [TauCeti.mem_subdifferential_iff] at hsub ⊢
  obtain ⟨hp_bot, hp_top, hp_ineq⟩ := hsub
  refine ⟨?_, ?_, fun u' ↦ ?_⟩
  · simp only [completionLiftPrimal_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    exact EReal.add_ne_bot_iff.2 ⟨hp_bot, by simp⟩
  · simp only [completionLiftPrimal_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    exact EReal.add_ne_top hp_top (by simp)
  · by_cases hu' : u'.snd = 0
    · have hind0 : charIndicator ({0} : Set G) (0 : G) = 0 := by simp
      have hindu' : charIndicator ({0} : Set G) u'.snd = 0 := by simp [hu']
      have hinner : ⟪u' - WithLp.toLp 2 (p, 0),
          (τ : ℝ)⁻¹ • (WithLp.toLp 2 (x, y) - WithLp.toLp 2 (p, 0))⟫_ℝ =
          (τ : ℝ)⁻¹ * ⟪u'.fst - p, x - p⟫_ℝ := by
        rw [real_inner_smul_right, WithLp.prod_inner_apply]
        simp [hu']
      rw [completionLiftPrimal_apply, completionLiftPrimal_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, hind0, hindu', add_zero, add_zero, innerₗ_apply_apply]
      dsimp only [p] at hinner
      rw [hinner]
      simpa only [p, innerₗ_apply_apply, real_inner_smul_right] using hp_ineq u'.fst
    · have htop : charIndicator ({0} : Set G) u'.snd = ⊤ := by simp [hu']
      have hbot : f u'.fst ≠ ⊥ := hf.ne_bot u'.fst
      simp [htop, EReal.add_top_of_ne_bot hbot]

private lemma gradient_completionLiftSmooth_of_differentiableAt {h : E → ℝ}
    {u : WithLp 2 (E × G)} (hd : DifferentiableAt ℝ h u.fst) :
    gradient (completionLiftSmooth (G := G) h) u = WithLp.toLp 2 (gradient h u.fst, 0) := by
  have hgrad : HasGradientAt h (gradient h u.fst) u.fst := hd.hasGradientAt
  have hfderiv : HasFDerivAt h (innerSL ℝ (gradient h u.fst)) u.fst := hgrad.hasFDerivAt
  have hcomp : HasFDerivAt (completionLiftSmooth (G := G) h)
      ((innerSL ℝ (gradient h u.fst)).comp (WithLp.fstL 2 ℝ E G)) u :=
    hfderiv.comp u (WithLp.fstL 2 ℝ E G).hasFDerivAt
  have hdual : (innerSL ℝ (gradient h u.fst)).comp (WithLp.fstL 2 ℝ E G) =
      innerSL ℝ (WithLp.toLp 2 (gradient h u.fst, (0 : G))) := by
    ext v
    simp [WithLp.prod_inner_apply, WithLp.fstL_apply]
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

private lemma gradient_completionLiftSmooth_of_not_differentiableAt {h : E → ℝ}
    {u : WithLp 2 (E × G)} (hd : ¬ DifferentiableAt ℝ h u.fst) :
    gradient (completionLiftSmooth (G := G) h) u = WithLp.toLp 2 (gradient h u.fst, 0) := by
  have hnd : ¬ DifferentiableAt ℝ (completionLiftSmooth (G := G) h) u := by
    intro hdiff
    let ι : E → WithLp 2 (E × G) := fun x ↦ WithLp.toLp 2 (x, u.snd)
    have hι : DifferentiableAt ℝ ι u.fst := by
      have hlin : ι = fun x ↦
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E G).symm :
            (E × G) →L[ℝ] WithLp 2 (E × G)) (ContinuousLinearMap.inl ℝ E G x) +
            WithLp.toLp 2 (0, u.snd) := by
        funext x
        exact lp_ext (by simp [ι]) (by simp [ι])
      rw [hlin]
      exact ((((WithLp.prodContinuousLinearEquiv 2 ℝ E G).symm :
        (E × G) →L[ℝ] WithLp 2 (E × G)).comp
          (ContinuousLinearMap.inl ℝ E G)).differentiableAt).add_const _
    have hdiff' : DifferentiableAt ℝ (completionLiftSmooth (G := G) h) (ι u.fst) := by
      convert hdiff
      exact lp_ext rfl rfl
    have hcomp : DifferentiableAt ℝ (completionLiftSmooth (G := G) h ∘ ι) u.fst :=
      hdiff'.comp u.fst hι
    have heq : completionLiftSmooth (G := G) h ∘ ι = h := funext fun x ↦ by simp [ι]
    rw [heq] at hcomp
    exact hd hcomp
  simp only [gradient, fderiv_zero_of_not_differentiableAt hd,
    fderiv_zero_of_not_differentiableAt hnd, map_zero]
  exact Eq.symm (by simp)

/-- Unconditional gradient formula `∇(h ∘ fst)(u) = (∇h(u.fst), 0)` on `WithLp 2 (E × G)`. -/
theorem gradient_completionLiftSmooth (h : E → ℝ) (u : WithLp 2 (E × G)) :
    gradient (completionLiftSmooth (G := G) h) u = WithLp.toLp 2 (gradient h u.fst, 0) := by
  by_cases hd : DifferentiableAt ℝ h u.fst
  · exact gradient_completionLiftSmooth_of_differentiableAt hd
  · exact gradient_completionLiftSmooth_of_not_differentiableAt hd

/-- `L`-Lipschitz gradient of `h` lifts to `L`-Lipschitz gradient of `completionLiftSmooth h`. -/
theorem lipschitzWith_gradient_completionLiftSmooth {h : E → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (gradient h)) :
    LipschitzWith L (gradient (completionLiftSmooth (G := G) h)) := by
  intro u v
  rw [gradient_completionLiftSmooth, gradient_completionLiftSmooth, WithLp.edist_toLp_fst]
  exact (hL u.fst v.fst).trans (by gcongr; exact WithLp.edist_fst_le u v)

/-- Under scaled row completion `α ≠ 0`, `g ∘ completionRowOp A B` belongs to `Γ₀`. -/
theorem inGamma0_completionLiftDual {g : F → EReal} (hg : InGamma0 g) {A : E →L[ℝ] F}
    {B : G →L[ℝ] F} {α : ℝ} (hcomp : IsScaledRowCompletion A B α) (hα : α ≠ 0) :
    InGamma0 (completionLiftDual g A B) := by
  refine ⟨⟨fun u ↦ hg.ne_bot (completionRowOp A B u), ?_⟩,
    hg.lowerSemicontinuous.comp (completionRowOp A B).continuous, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
    refine ⟨α⁻¹ • adjoint (completionRowOp A B) y₀, ?_⟩
    rw [completionLiftDual_apply, completionRowOp_right_inv hcomp hα y₀]
    exact hy₀
  · intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ a b ha hb hab
    change completionLiftDual g A B (a • u₁ + b • u₂) ≤ ↑(a * t₁ + b * t₂)
    rw [completionLiftDual_apply, map_add, map_smul, map_smul]
    exact hg.convex_epigraph (x := (completionRowOp A B u₁, t₁))
      (y := (completionRowOp A B u₂, t₂)) h₁ h₂ ha hb hab

/-- Exact dual-proximal identity for `completionLiftDual g A B`: when `u.snd = 0` and
`A ∘ A† + B ∘ B† = (σ_red / σ) • id`, the dual proximal update on `WithLp 2 (E × G)` equals
`M† z₁` where `z₁` is the dual proximal update for `g` on `F`. -/
theorem proximalOp_fenchelConjugate_completionLiftDual {g : F → EReal} (hg : InGamma0 g)
    {A : E →L[ℝ] F} {B : G →L[ℝ] F} {σ σ_red : ℝ≥0} (hσ : 0 < σ) (hσ_red : 0 < σ_red)
    (hcomp : IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ))) (z₀ : F)
    (u : WithLp 2 (E × G)) (hu_snd : u.snd = 0) :
    proximalOp (fenchelConjugate (innerₗ (WithLp 2 (E × G))) (completionLiftDual g A B)) σ_red
        (adjoint (completionRowOp A B) z₀ + (σ_red : ℝ) • u) =
      adjoint (completionRowOp A B)
        (proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A u.fst)) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.2 hσ
  have hσ_red_pos : (0 : ℝ) < (σ_red : ℝ) := NNReal.coe_pos.2 hσ_red
  have hα_ne : (σ_red : ℝ) / (σ : ℝ) ≠ 0 := div_ne_zero hσ_red_pos.ne' hσ_pos.ne'
  have hgM : InGamma0 (completionLiftDual g A B) := inGamma0_completionLiftDual hg hcomp hα_ne
  have hgM_conj : InGamma0 (fenchelConjugate (innerₗ (WithLp 2 (E × G)))
      (completionLiftDual g A B)) := hgM.fenchelConjugate
  have hg_conj : InGamma0 (fenchelConjugate (innerₗ F) g) := hg.fenchelConjugate
  let M := completionRowOp A B
  let z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A u.fst)
  let uStar : WithLp 2 (E × G) :=
    (σ_red : ℝ)⁻¹ • ((adjoint M z₀ + (σ_red : ℝ) • u) - adjoint M z₁)
  have hz₁_sub : (σ : ℝ)⁻¹ • ((z₀ + (σ : ℝ) • A u.fst) - z₁) ∈
      subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z₁ :=
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hg_conj.isProperPotential
      hg_conj.convex_epigraph hg_conj.lowerSemicontinuous hσ (z₀ + (σ : ℝ) • A u.fst)
  have hMu : M uStar = (σ : ℝ)⁻¹ • ((z₀ + (σ : ℝ) • A u.fst) - z₁) := by
    have hMu0 : M u = A u.fst := by simp [M, hu_snd]
    have hMadj : M (adjoint M (z₀ - z₁)) = ((σ_red : ℝ) / (σ : ℝ)) • (z₀ - z₁) :=
      completionRowOp_comp_adjoint hcomp (z₀ - z₁)
    have huStar_eq : uStar = (σ_red : ℝ)⁻¹ • adjoint M (z₀ - z₁) + u := by
      simp only [uStar]
      rw [show adjoint M z₀ + (σ_red : ℝ) • u - adjoint M z₁ =
        adjoint M (z₀ - z₁) + (σ_red : ℝ) • u by rw [map_sub]; abel,
        smul_add, smul_smul, inv_mul_cancel₀ hσ_red_pos.ne', one_smul]
    rw [huStar_eq, map_add, map_smul, hMadj, hMu0, smul_smul,
      show (σ_red : ℝ)⁻¹ * ((σ_red : ℝ) / (σ : ℝ)) = (σ : ℝ)⁻¹ by
        field_simp [hσ_pos.ne', hσ_red_pos.ne'],
      show (σ : ℝ)⁻¹ • (z₀ - z₁) + A u.fst = (σ : ℝ)⁻¹ • (z₀ + (σ : ℝ) • A u.fst - z₁) by
        simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]; abel]
  have hz₁_primal : z₁ ∈ subdifferential (innerₗ F) g (M uStar) := by
    rw [← hg.mem_subdifferential_fenchelConjugate_iff, hMu]
    exact hz₁_sub
  rw [TauCeti.mem_subdifferential_iff] at hz₁_primal
  have hMadj_sub : adjoint M z₁ ∈ subdifferential (innerₗ (WithLp 2 (E × G)))
      (completionLiftDual g A B) uStar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hz₁_primal.1, hz₁_primal.2.1, fun v ↦ ?_⟩
    have hineq := hz₁_primal.2.2 (M v)
    simpa only [completionLiftDual_apply, innerₗ_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ← map_sub] using hineq
  have huStar_dual : uStar ∈ subdifferential (innerₗ (WithLp 2 (E × G)))
      (fenchelConjugate (innerₗ (WithLp 2 (E × G))) (completionLiftDual g A B)) (adjoint M z₁) :=
    hgM.mem_subdifferential_fenchelConjugate_iff.2 hMadj_sub
  exact ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hgM_conj.isProperPotential
    hgM_conj.convex_epigraph hgM_conj.lowerSemicontinuous hσ_red).2 huStar_dual).symm

end ProductSpaceLifts

section SixCompletionReductions

private lemma inv_nnreal_div_coe (τ σ : ℝ≥0) :
    ((τ⁻¹ : ℝ≥0) : ℝ) / (σ : ℝ) = ((σ : ℝ) * (τ : ℝ))⁻¹ := by
  rw [NNReal.coe_inv, div_eq_mul_inv, mul_inv, mul_comm (τ : ℝ)⁻¹ (σ : ℝ)⁻¹]

section StepEquiv

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- 1. Completion step equivalence: `reducedPrimalCVStep` on `WithLp 2 (E × G)` recovers
`primalCVStep` on `(E, F)`. -/
theorem completion_reducedPrimalCVStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ σ_red : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hσ_red : 0 < σ_red)
    (hcomp : IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ))) (x₀ : E) (z₀ : F) :
    let xz := primalCVStep f g h A τ σ x₀ z₀
    reducedPrimalCVStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B)
        (completionLiftSmooth h) τ σ_red (WithLp.toLp 2 (x₀, 0))
        (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  rw [reducedPrimalCVStep_apply, primalCVStep_apply]
  dsimp only
  have hgrad := gradient_completionLiftSmooth (G := G) h (WithLp.toLp 2 (x₀, 0))
  rw [WithLp.toLp_fst] at hgrad
  have harg : WithLp.toLp 2 (x₀, (0 : G)) - (τ : ℝ) •
      (adjoint (completionRowOp A B) z₀ + gradient (completionLiftSmooth (G := G) h)
        (WithLp.toLp 2 (x₀, 0))) =
      WithLp.toLp 2 (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀),
        -(τ : ℝ) • adjoint B z₀) := by
    rw [hgrad, adjoint_completionRowOp]
    apply lp_ext <;> simp [sub_eq_add_neg]
  rw [harg, proximalOp_completionLiftPrimal hf hτ]
  set x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
  have h2snd : ((2 : ℝ) • WithLp.toLp 2 (x₁, (0 : G)) - WithLp.toLp 2 (x₀, (0 : G))).snd = 0 := by
    simp
  have hdual := proximalOp_fenchelConjugate_completionLiftDual hg hσ hσ_red hcomp z₀
    ((2 : ℝ) • WithLp.toLp 2 (x₁, (0 : G)) - WithLp.toLp 2 (x₀, (0 : G))) h2snd
  have h2fst : ((2 : ℝ) • WithLp.toLp 2 (x₁, (0 : G)) - WithLp.toLp 2 (x₀, (0 : G))).fst =
      (2 : ℝ) • x₁ - x₀ := by simp
  rw [h2fst] at hdual
  exact Prod.ext rfl hdual

/-- 2. Completion step equivalence: `primalDRSStep` on `WithLp 2 (E × G)` recovers
`primalPDHGStep` on `(E, F)`. -/
theorem completion_primalDRSStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ σ_red : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hσ_red : 0 < σ_red)
    (hcomp : IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ))) (x₀ : E) (z₀ : F) :
    let xz := primalPDHGStep f g A τ σ x₀ z₀
    primalDRSStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B) τ σ_red
        (WithLp.toLp 2 (x₀, 0)) (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  have hcv := completion_reducedPrimalCVStep hf hg (fun _ : E ↦ (0 : ℝ)) hτ hσ hσ_red hcomp x₀ z₀
  have hzero : completionLiftSmooth (G := G) (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := rfl
  rwa [hzero, reducedPrimalCVStep_zero_h, primalCVStep_zero_h] at hcv

/-- 3. Completion step equivalence: `reducedDualCVStep` on `WithLp 2 (E × G)` recovers
`dualCVStep` on `(E, F)`. -/
theorem completion_reducedDualCVStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ σ_red : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hσ_red : 0 < σ_red)
    (hcomp : IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ))) (x₀ : E) (z₀ : F) :
    let xz := dualCVStep f g h A τ σ x₀ z₀
    reducedDualCVStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B)
        (completionLiftSmooth h) τ σ_red (WithLp.toLp 2 (x₀, 0))
        (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  rw [reducedDualCVStep_apply, dualCVStep_apply]
  dsimp only
  have hdual := proximalOp_fenchelConjugate_completionLiftDual hg hσ hσ_red hcomp z₀
    (WithLp.toLp 2 (x₀, (0 : G))) rfl
  rw [WithLp.toLp_fst] at hdual
  set z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  have hgrad := gradient_completionLiftSmooth (G := G) h (WithLp.toLp 2 (x₀, (0 : G)))
  rw [WithLp.toLp_fst] at hgrad
  have harg : WithLp.toLp 2 (x₀, (0 : G)) - (τ : ℝ) •
      ((2 : ℝ) • adjoint (completionRowOp A B) z₁ - adjoint (completionRowOp A B) z₀ +
        gradient (completionLiftSmooth (G := G) h) (WithLp.toLp 2 (x₀, 0))) =
      WithLp.toLp 2 (x₀ - (τ : ℝ) • (adjoint A ((2 : ℝ) • z₁ - z₀) + gradient h x₀),
        -(τ : ℝ) • adjoint B ((2 : ℝ) • z₁ - z₀)) := by
    rw [hgrad, adjoint_completionRowOp, adjoint_completionRowOp]
    apply lp_ext
    · simp [sub_eq_add_neg, map_smul]
    · simp [sub_eq_add_neg, map_smul]; abel
  rw [hdual, harg, proximalOp_completionLiftPrimal hf hτ]

/-- 4. Completion step equivalence: `dualDRSStep` on `WithLp 2 (E × G)` recovers
`dualPDHGStep` on `(E, F)`. -/
theorem completion_dualDRSStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ σ_red : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hσ_red : 0 < σ_red)
    (hcomp : IsScaledRowCompletion A B ((σ_red : ℝ) / (σ : ℝ))) (x₀ : E) (z₀ : F) :
    let xz := dualPDHGStep f g A τ σ x₀ z₀
    dualDRSStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B) τ σ_red
        (WithLp.toLp 2 (x₀, 0)) (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  have hcv := completion_reducedDualCVStep hf hg (fun _ : E ↦ (0 : ℝ)) hτ hσ hσ_red hcomp x₀ z₀
  have hzero : completionLiftSmooth (G := G) (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := rfl
  rwa [hzero, reducedDualCVStep_zero_h, dualCVStep_zero_h] at hcv

/-- 5. Completion step equivalence: `primalDYSStep` on `WithLp 2 (E × G)` recovers `pd3oStep` on
`(E, F)` when `A ∘ A† + B ∘ B† = (σ * τ)⁻¹ • id`. -/
theorem completion_primalDYSStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hcomp : IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹)) (x₀ : E) (z₀ : F) :
    let xz := pd3oStep f g h A τ σ x₀ z₀
    primalDYSStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B)
        (completionLiftSmooth h) τ (WithLp.toLp 2 (x₀, 0)) (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  rw [primalDYSStep_apply, pd3oStep_apply]
  dsimp only
  have hgrad0 := gradient_completionLiftSmooth (G := G) h (WithLp.toLp 2 (x₀, 0))
  rw [WithLp.toLp_fst] at hgrad0
  have harg : WithLp.toLp 2 (x₀, (0 : G)) - (τ : ℝ) •
      (adjoint (completionRowOp A B) z₀ + gradient (completionLiftSmooth (G := G) h)
        (WithLp.toLp 2 (x₀, 0))) =
      WithLp.toLp 2 (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀),
        -(τ : ℝ) • adjoint B z₀) := by
    rw [hgrad0, adjoint_completionRowOp]
    apply lp_ext <;> simp [sub_eq_add_neg]
  rw [harg, proximalOp_completionLiftPrimal hf hτ]
  set x₁ := proximalOp f τ (x₀ - (τ : ℝ) • (adjoint A z₀ + gradient h x₀))
  have hgrad1 := gradient_completionLiftSmooth (G := G) h (WithLp.toLp 2 (x₁, 0))
  rw [WithLp.toLp_fst] at hgrad1
  set u := (2 : ℝ) • WithLp.toLp 2 (x₁, (0 : G)) - WithLp.toLp 2 (x₀, (0 : G)) +
    (τ : ℝ) • gradient (completionLiftSmooth (G := G) h) (WithLp.toLp 2 (x₀, 0)) -
    (τ : ℝ) • gradient (completionLiftSmooth (G := G) h) (WithLp.toLp 2 (x₁, 0))
  have husnd : u.snd = 0 := by
    dsimp only [u]
    rw [hgrad0, hgrad1]
    simp
  have hufst : u.fst = (2 : ℝ) • x₁ - x₀ + (τ : ℝ) • gradient h x₀ - (τ : ℝ) • gradient h x₁ := by
    dsimp only [u]
    rw [hgrad0, hgrad1]
    simp
  have hcomp' : IsScaledRowCompletion A B (((τ⁻¹ : ℝ≥0) : ℝ) / (σ : ℝ)) := by
    rwa [inv_nnreal_div_coe τ σ]
  have hdual := proximalOp_fenchelConjugate_completionLiftDual hg hσ (inv_pos.2 hτ) hcomp'
    z₀ u husnd
  rw [hufst] at hdual
  exact Prod.ext rfl hdual

/-- 6. Completion step equivalence: `dualDYSStep` on `WithLp 2 (E × G)` recovers `pddyStep` on
`(E, F)` when `A ∘ A† + B ∘ B† = (σ * τ)⁻¹ • id`. -/
theorem completion_dualDYSStep {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {B : G →L[ℝ] F} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hcomp : IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹)) (x₀ : E) (z₀ : F) :
    let xz := pddyStep f g h A τ σ x₀ z₀
    dualDYSStep (completionLiftPrimal (G := G) f) (completionLiftDual g A B)
        (completionLiftSmooth h) τ (WithLp.toLp 2 (x₀, 0)) (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 (xz.1, 0), adjoint (completionRowOp A B) xz.2) := by
  dsimp only
  rw [dualDYSStep_apply, pddyStep_apply]
  dsimp only
  have hcomp' : IsScaledRowCompletion A B (((τ⁻¹ : ℝ≥0) : ℝ) / (σ : ℝ)) := by
    rwa [inv_nnreal_div_coe τ σ]
  have hdual := proximalOp_fenchelConjugate_completionLiftDual hg hσ (inv_pos.2 hτ) hcomp' z₀
    (WithLp.toLp 2 (x₀, (0 : G))) rfl
  rw [WithLp.toLp_fst] at hdual
  set z₁ := proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀)
  rw [hdual]
  have hshift_fst : (WithLp.toLp 2 (x₀, (0 : G)) + (τ : ℝ) •
      (adjoint (completionRowOp A B) z₀ - adjoint (completionRowOp A B) z₁)).fst =
      x₀ + (τ : ℝ) • adjoint A (z₀ - z₁) := by
    rw [adjoint_completionRowOp, adjoint_completionRowOp]
    simp [map_sub]
  have hgrad := gradient_completionLiftSmooth (G := G) h (WithLp.toLp 2 (x₀, (0 : G)) +
    (τ : ℝ) • (adjoint (completionRowOp A B) z₀ - adjoint (completionRowOp A B) z₁))
  rw [hshift_fst] at hgrad
  have harg : WithLp.toLp 2 (x₀, (0 : G)) -
      (τ : ℝ) • ((2 : ℝ) • adjoint (completionRowOp A B) z₁ - adjoint (completionRowOp A B) z₀) -
      (τ : ℝ) • gradient (completionLiftSmooth (G := G) h) (WithLp.toLp 2 (x₀, (0 : G)) +
        (τ : ℝ) • (adjoint (completionRowOp A B) z₀ - adjoint (completionRowOp A B) z₁)) =
      WithLp.toLp 2 (x₀ - (τ : ℝ) • adjoint A ((2 : ℝ) • z₁ - z₀) -
        (τ : ℝ) • gradient h (x₀ + (τ : ℝ) • adjoint A (z₀ - z₁)),
        -(τ : ℝ) • adjoint B ((2 : ℝ) • z₁ - z₀)) := by
    rw [hgrad, adjoint_completionRowOp, adjoint_completionRowOp]
    apply lp_ext
    · simp [sub_eq_add_neg, map_smul]
    · simp [sub_eq_add_neg, map_smul]; abel
  rw [harg, proximalOp_completionLiftPrimal hf hτ]

/-- Sequence induction for primal completion reductions: any one-step lift identity lifts by
induction to full sequences `(u k, w k) = (WithLp.toLp 2 (x k, 0), M† (z k))`. -/
private theorem completion_seq_ind (A : E →L[ℝ] F) (B : G →L[ℝ] F)
    (step : E → F → E × F) (redStep : WithLp 2 (E × G) → WithLp 2 (E × G) →
      WithLp 2 (E × G) × WithLp 2 (E × G))
    (hstep : ∀ x₀ z₀, redStep (WithLp.toLp 2 (x₀, 0)) (adjoint (completionRowOp A B) z₀) =
      (WithLp.toLp 2 ((step x₀ z₀).1, 0), adjoint (completionRowOp A B) (step x₀ z₀).2))
    (x : ℕ → E) (z : ℕ → F) (hx0 : ∀ k, (x (k + 1), z (k + 1)) = step (x k) (z k)) :
    ∀ k : ℕ,
      (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
        redStep (WithLp.toLp 2 (x k, 0)) (adjoint (completionRowOp A B) (z k)) := fun k ↦ by
  rw [hstep (x k) (z k), ← hx0 k]

end StepEquiv

section TrajectoryExistence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Finite-dimensional existence of a lifted reduced primal Condat–Vũ trajectory reproducing any
primal Condat–Vũ sequence `(x k, z k)` when `τ * L < 1`. -/
theorem exists_completion_reducedPrimalCVSeq {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanCVStepCond A L τ σ) (hτL : (τ : ℝ) * L < 1) (x : ℕ → E) (z : ℕ → F)
    (hseq : ∀ k : ℕ, IsPrimalCVStep f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))) :
    ∃ (B : F →L[ℝ] F) (σ_red : ℝ≥0), 0 < σ_red ∧
      EuclideanCVStepCond (ContinuousLinearMap.id ℝ (WithLp 2 (E × F))) L τ σ_red ∧
      ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
        reducedPrimalCVStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B)
          (completionLiftSmooth h) τ σ_red (WithLp.toLp 2 (x k, 0))
          (adjoint (completionRowOp A B) (z k)) := by
  obtain ⟨hτ, hσ, _⟩ := euclideanCVStepCond_iff.1 hcond
  obtain ⟨B, σ_red, hσ_red, hred_cond, hcomp⟩ := exists_isScaledRowCompletion_cv hcond hτL
  exact ⟨B, σ_red, hσ_red, hred_cond, completion_seq_ind A B (primalCVStep f g h A τ σ)
    (reducedPrimalCVStep _ _ _ τ σ_red)
    (completion_reducedPrimalCVStep hf hg h hτ hσ hσ_red hcomp) x z
    (fun k ↦ isPrimalCVStep_iff.1 (hseq k))⟩

/-- Finite-dimensional existence of a lifted reduced dual Condat–Vũ trajectory reproducing any
dual Condat–Vũ sequence `(x k, z k)` when `τ * L < 1`. -/
theorem exists_completion_reducedDualCVSeq {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanCVStepCond A L τ σ) (hτL : (τ : ℝ) * L < 1) (x : ℕ → E) (z : ℕ → F)
    (hseq : ∀ k : ℕ, IsDualCVStep f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))) :
    ∃ (B : F →L[ℝ] F) (σ_red : ℝ≥0), 0 < σ_red ∧
      EuclideanCVStepCond (ContinuousLinearMap.id ℝ (WithLp 2 (E × F))) L τ σ_red ∧
      ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
        reducedDualCVStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B)
          (completionLiftSmooth h) τ σ_red (WithLp.toLp 2 (x k, 0))
          (adjoint (completionRowOp A B) (z k)) := by
  obtain ⟨hτ, hσ, _⟩ := euclideanCVStepCond_iff.1 hcond
  obtain ⟨B, σ_red, hσ_red, hred_cond, hcomp⟩ := exists_isScaledRowCompletion_cv hcond hτL
  exact ⟨B, σ_red, hσ_red, hred_cond, completion_seq_ind A B (dualCVStep f g h A τ σ)
    (reducedDualCVStep _ _ _ τ σ_red)
    (completion_reducedDualCVStep hf hg h hτ hσ hσ_red hcomp) x z
    (fun k ↦ isDualCVStep_iff.1 (hseq k))⟩

/-- Finite-dimensional existence of a lifted primal Davis–Yin trajectory reproducing any PD3O
sequence `(x k, z k)` under the PD3O stepsize condition. -/
theorem exists_completion_primalDYSSeq {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanPD3OStepCond A L τ σ) (x : ℕ → E) (z : ℕ → F)
    (hseq : ∀ k : ℕ, IsPD3OStep f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))) :
    ∃ B : F →L[ℝ] F, IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹) ∧
      ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
        primalDYSStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B)
          (completionLiftSmooth h) τ (WithLp.toLp 2 (x k, 0))
          (adjoint (completionRowOp A B) (z k)) := by
  obtain ⟨hτ, hσ, _, _⟩ := euclideanPD3OStepCond_iff.1 hcond
  obtain ⟨B, hcomp⟩ := exists_isScaledRowCompletion_pd3o hcond
  exact ⟨B, hcomp, completion_seq_ind A B (pd3oStep f g h A τ σ) (primalDYSStep _ _ _ τ)
    (completion_primalDYSStep hf hg h hτ hσ hcomp) x z (fun k ↦ isPD3OStep_iff.1 (hseq k))⟩

/-- Finite-dimensional existence of a lifted dual Davis–Yin trajectory reproducing any PDDY
sequence `(x k, z k)` under the PDDY stepsize condition. -/
theorem exists_completion_dualDYSSeq {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) (h : E → ℝ) {A : E →L[ℝ] F} {L : ℝ} {τ σ : ℝ≥0}
    (hcond : EuclideanPD3OStepCond A L τ σ) (x : ℕ → E) (z : ℕ → F)
    (hseq : ∀ k : ℕ, IsPDDYStep f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))) :
    ∃ B : F →L[ℝ] F, IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹) ∧
      ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
        dualDYSStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B)
          (completionLiftSmooth h) τ (WithLp.toLp 2 (x k, 0))
          (adjoint (completionRowOp A B) (z k)) := by
  obtain ⟨hτ, hσ, _, _⟩ := euclideanPD3OStepCond_iff.1 hcond
  obtain ⟨B, hcomp⟩ := exists_isScaledRowCompletion_pd3o hcond
  exact ⟨B, hcomp, completion_seq_ind A B (pddyStep f g h A τ σ) (dualDYSStep _ _ _ τ)
    (completion_dualDYSStep hf hg h hτ hσ hcomp) x z (fun k ↦ isPDDYStep_iff.1 (hseq k))⟩

/-- Finite-dimensional existence of lifted primal and dual Douglas–Rachford trajectories
reproducing primal and dual PDHG sequences when `σ * τ * ‖A‖ ^ 2 ≤ 1`. -/
theorem exists_completion_drsSeq_of_pdhg {f : E → EReal} (hf : InGamma0 f) {g : F → EReal}
    (hg : InGamma0 g) {A : E →L[ℝ] F} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstA : (σ : ℝ) * (τ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    ∃ B : F →L[ℝ] F, IsScaledRowCompletion A B (((σ : ℝ) * (τ : ℝ))⁻¹) ∧
      (∀ (x : ℕ → E) (z : ℕ → F),
        (∀ k : ℕ, (x (k + 1), z (k + 1)) = primalPDHGStep f g A τ σ (x k) (z k)) →
        ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
          primalDRSStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B) τ τ⁻¹
            (WithLp.toLp 2 (x k, 0)) (adjoint (completionRowOp A B) (z k))) ∧
      (∀ (x : ℕ → E) (z : ℕ → F),
        (∀ k : ℕ, (x (k + 1), z (k + 1)) = dualPDHGStep f g A τ σ (x k) (z k)) →
        ∀ k : ℕ, (WithLp.toLp 2 (x (k + 1), 0), adjoint (completionRowOp A B) (z (k + 1))) =
          dualDRSStep (completionLiftPrimal (G := F) f) (completionLiftDual g A B) τ τ⁻¹
            (WithLp.toLp 2 (x k, 0)) (adjoint (completionRowOp A B) (z k))) := by
  have hcond : EuclideanPD3OStepCond A 0 τ σ :=
    euclideanPD3OStepCond_iff.2 ⟨hτ, hσ, hstA, by simp⟩
  obtain ⟨B, hcomp⟩ := exists_isScaledRowCompletion_pd3o hcond
  have hcomp' : IsScaledRowCompletion A B (((τ⁻¹ : ℝ≥0) : ℝ) / (σ : ℝ)) := by
    rwa [inv_nnreal_div_coe τ σ]
  refine ⟨B, hcomp, fun x z hx ↦ ?_, fun x z hx ↦ ?_⟩
  · exact completion_seq_ind A B (primalPDHGStep f g A τ σ) (primalDRSStep _ _ τ τ⁻¹)
      (completion_primalDRSStep hf hg hτ hσ (inv_pos.2 hτ) hcomp') x z hx
  · exact completion_seq_ind A B (dualPDHGStep f g A τ σ) (dualDRSStep _ _ τ τ⁻¹)
      (completion_dualDRSStep hf hg hτ hσ (inv_pos.2 hτ) hcomp') x z hx

end TrajectoryExistence

end SixCompletionReductions

end Papers.arxiv_2203_00252

end

end
