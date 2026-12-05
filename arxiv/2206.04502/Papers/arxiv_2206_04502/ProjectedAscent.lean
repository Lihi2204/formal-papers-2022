module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Projected Gradient Ascent for Smooth Concave Maximization

Formalizes the projected gradient ascent machinery used in the proofs of `Lemma \ref{main1}`,
`Lemma \ref{min-gap}`, and `Algorithm \ref{alg_gda}` of Ozdaglar, Pattathil, Zhang, and Zhang,
*What is a Good Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on
an arbitrary real inner product space `H` without completeness or finite-dimensionality
assumptions.

## Main declarations

* `projAscentStep`, `projAscentIter`: single projected gradient ascent step
  `P (θ + γ • g θ)` (defined via `TauCeti.projGradStep P (-g) γ θ`) and `s`-step iterate.
* `hasLipschitzGrad_neg_iff`, `hasLipschitzGrad_neg_of_hasFDerivAt`, `convexOn_neg_iff_concaveOn`:
  smooth concave-to-convex negation bridges.
* `norm_projAscentStep_sub_le`: one-step non-expansiveness for all `L ≥ 0` (including `L = 0`),
  `0 ≤ γ`, and `γ * L ≤ 2`.
* `projAscentStep_three_point_le`, `projAscentStep_mono_apply`,
  `norm_projAscentIter_sub_le_of_isMaxOn`, `isFejerMonotone_projAscentIter`: constrained
  three-point inequality, monotonic ascent, and Fejér monotonicity toward constrained maximizers.
* `norm_proj_zero_sub_le`, `norm_proj_zero_le`, `norm_projAscentIter_le`: projected-origin norm
  bounds `‖P 0 - θ^*‖ ≤ ‖θ^*‖`, `‖P 0‖ ≤ ‖θ^*‖`, and iterate bound `‖θ_s‖ ≤ 2 * ‖θ^*‖` even
  when `0 ∉ Θ`.
* `apply_sub_projAscentIter_le`, `apply_sub_projAscentIter_proj_zero_le`: sublinear `O(1 / (γ s))`
  convergence rate for `0 < γ` and `γ * L ≤ 1`.
* `norm_projAscentIter_sub_projAscentIter_le`, `norm_projAscentIter_sub_le`: parameter sensitivity
  of `s`-step iterates under uniform gradient perturbations `‖g₁ θ - g₂ θ‖ ≤ δ` on `Θ`.
* `chooseAscentSteps`: exact integer step-count and step-size selector avoiding rounding loss and
  working uniformly at `L = 0`.

## Source correspondence

* `Metric.tex:105-138` (`\label{ass:noncvx_conc}`, `\label{Lipschitz-smooth}`): concave
  maximization and `L`-Lipschitz gradient bridge (`hasLipschitzGrad_neg_iff`,
  `convexOn_neg_iff_concaveOn`).
* `Appendix.tex:148-179` (`\label{approximate1}`): projected gradient ascent iteration
  (`projAscentStep`, `projAscentIter`), non-expansiveness (`norm_projAscentStep_sub_le`),
  sublinear convergence (`apply_sub_projAscentIter_le`, `apply_sub_projAscentIter_proj_zero_le`),
  and gradient sensitivity (`norm_projAscentIter_sub_le`).
* `Appendix.tex:204-211`: integer step-count selection (`chooseAscentSteps`).
* `Appendix.tex:234-264` (`\label{approximate2}`): sensitivity of `s`-step iterates wrt empirical
  gradient perturbations (`norm_projAscentIter_sub_le`).
* `Appendix.tex:435-445` (`\label{alg_gda}`): projected gradient ascent update on convex sets.

## Formalization notes

Starting at `P 0` handles the case `0 ∉ Θ`, `chooseAscentSteps` handles `L = 0` and integer
rounding of `s`, and the exact smooth concave rate has an extra factor `1 / 2` tightening the
paper's `ℓ_{θθ} C^2 / s`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_04502

/-! ### Projected gradient ascent step and iterates -/

section AscentDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One projected gradient ascent step `P (θ + γ • g θ)` on `H`, defined as projected gradient
descent on the negated gradient `-g`. -/
def projAscentStep (P g : H → H) (γ : ℝ) (θ : H) : H :=
  TauCeti.projGradStep P (-g) γ θ

/-- Defining formula for `projAscentStep` in terms of `TauCeti.projGradStep`. -/
theorem projAscentStep_def (P g : H → H) (γ : ℝ) (θ : H) :
    projAscentStep P g γ θ = TauCeti.projGradStep P (-g) γ θ := by
  unfold projAscentStep; rfl

/-- Function-level equality between `projAscentStep P g γ` and `TauCeti.projGradStep P (-g) γ`. -/
theorem projAscentStep_eq_projGradStep (P g : H → H) (γ : ℝ) :
    projAscentStep P g γ = TauCeti.projGradStep P (-g) γ := by
  ext θ; exact projAscentStep_def P g γ θ

@[simp, grind =]
theorem projAscentStep_apply (P g : H → H) (γ : ℝ) (θ : H) :
    projAscentStep P g γ θ = P (θ + γ • g θ) := by
  rw [projAscentStep_def, TauCeti.projGradStep_apply, Pi.neg_apply, smul_neg, sub_neg_eq_add]

/-- Every output of `projAscentStep P g γ` lies in the projection range `Θ`. -/
theorem projAscentStep_mem {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    (g : H → H) (γ : ℝ) (θ : H) :
    projAscentStep P g γ θ ∈ Θ := by
  rw [projAscentStep_apply]
  exact hP.mem _

/-- `s`-step projected gradient ascent iterate `(projAscentStep P g γ)^[s] θ₀`. -/
def projAscentIter (P g : H → H) (γ : ℝ) (θ₀ : H) (s : ℕ) : H :=
  (projAscentStep P g γ)^[s] θ₀

/-- Defining formula for `projAscentIter`. -/
theorem projAscentIter_def (P g : H → H) (γ : ℝ) (θ₀ : H) (s : ℕ) :
    projAscentIter P g γ θ₀ s = (projAscentStep P g γ)^[s] θ₀ := by
  unfold projAscentIter; rfl

@[simp, grind =]
theorem projAscentIter_zero (P g : H → H) (γ : ℝ) (θ₀ : H) :
    projAscentIter P g γ θ₀ 0 = θ₀ := by
  rw [projAscentIter_def, Function.iterate_zero, id_eq]

@[simp, grind =]
theorem projAscentIter_succ (P g : H → H) (γ : ℝ) (θ₀ : H) (s : ℕ) :
    projAscentIter P g γ θ₀ (s + 1) = projAscentStep P g γ (projAscentIter P g γ θ₀ s) :=
  by rw [projAscentIter_def, projAscentIter_def, Function.iterate_succ_apply']

/-- Every iterate `projAscentIter P g γ θ₀ s` stays in `Θ` when `θ₀ ∈ Θ`. -/
theorem projAscentIter_mem {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    (g : H → H) (γ : ℝ) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) :
    projAscentIter P g γ θ₀ s ∈ Θ := by
  induction s with
  | zero => simpa using hθ₀
  | succ s _ =>
    rw [projAscentIter_succ]
    exact projAscentStep_mem hP g γ _

/-- Every positive-index iterate `projAscentIter P g γ θ₀ s` (`1 ≤ s`) lies in `Θ` regardless of
whether `θ₀ ∈ Θ`. -/
theorem projAscentIter_mem_of_one_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    (g : H → H) (γ : ℝ) (θ₀ : H) {s : ℕ} (hs : 1 ≤ s) :
    projAscentIter P g γ θ₀ s ∈ Θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [projAscentIter_succ]
  exact projAscentStep_mem hP g γ _

end AscentDefs

/-! ### Smooth concave-to-convex bridge and projection convexity -/

section SmoothConcaveBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Negation equivalence for coordinate-free `L`-smoothness `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_neg_iff {L : ℝ} {φ : H → ℝ} {g : H → H} :
    TauCeti.HasLipschitzGrad L (-φ) (-g) ↔ TauCeti.HasLipschitzGrad L φ g :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Smooth concave negation bridge: `L ≥ 0`, `∀ θ, HasFDerivAt φ (innerSL ℝ (g θ)) θ`, and
`L`-Lipschitz `g` yield `TauCeti.HasLipschitzGrad L (-φ) (-g)`. -/
theorem hasLipschitzGrad_neg_of_hasFDerivAt {L : ℝ} {φ : H → ℝ} {g : H → H}
    (hL : 0 ≤ L) (hd : ∀ θ, HasFDerivAt φ (innerSL ℝ (g θ)) θ)
    (hlip : ∀ θ₁ θ₂, ‖g θ₁ - g θ₂‖ ≤ L * ‖θ₁ - θ₂‖) :
    TauCeti.HasLipschitzGrad L (-φ) (-g) :=
  TauCeti.HasLipschitzGrad.neg ⟨hL, hd, hlip⟩

/-- Convexity of `-φ` on `s` is equivalent to concavity of `φ` on `s`. -/
theorem convexOn_neg_iff_concaveOn {s : Set H} {φ : H → ℝ} :
    ConvexOn ℝ s (-φ) ↔ ConcaveOn ℝ s φ :=
  neg_convexOn_iff

/-- First-order supporting hyperplane upper bound for differentiable globally concave functions:
`φ z ≤ φ θ + ⟪g θ, z - θ⟫`. -/
theorem concaveOn_apply_le_add_inner_of_hasFDerivAt {φ : H → ℝ} {g : H → H} {θ : H}
    (hφ : ConcaveOn ℝ univ φ) (hd : HasFDerivAt φ (innerSL ℝ (g θ)) θ) (z : H) :
    φ z ≤ φ θ + ⟪g θ, z - θ⟫ := by
  have hconv : ConvexOn ℝ univ (-φ) := convexOn_neg_iff_concaveOn.mpr hφ
  have hd' : HasFDerivAt (-φ) (innerSL ℝ ((-g) θ)) θ := by
    simpa only [Pi.neg_apply, map_neg] using hd.neg
  have hle := hconv.add_inner_le_of_hasFDerivAt hd' z
  simp only [Pi.neg_apply, inner_neg_left] at hle
  linarith

/-- Quadratic lower bound (`Ascent Lemma`) for `L`-smooth functions:
`φ θ + ⟪g θ, z - θ⟫ - L / 2 * ‖z - θ‖ ^ 2 ≤ φ z`. -/
theorem sub_half_mul_norm_sq_le_of_hasLipschitzGrad {L : ℝ} {φ : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L φ g) (θ z : H) :
    φ θ + ⟪g θ, z - θ⟫ - L / 2 * ‖z - θ‖ ^ 2 ≤ φ z := by
  have hupp := hLip.neg.apply_le_add_inner_add_div_norm_sq θ z
  simp only [Pi.neg_apply, inner_neg_left] at hupp
  linarith

/-- Any set `Θ` admitting a convex metric projection `TauCeti.IsConvexProj Θ P` is convex. -/
theorem convex_of_isConvexProj {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P) :
    Convex ℝ Θ := by
  intro x hx y hy a b ha hb hab
  set z : H := a • x + b • y
  have hzx : ⟪z - P z, x - P z⟫ ≤ 0 := hP.inner_nonpos z hx
  have hzy : ⟪z - P z, y - P z⟫ ≤ 0 := hP.inner_nonpos z hy
  have hcomb : ⟪z - P z, z - P z⟫ ≤ 0 := by
    have heq : z - P z = a • (x - P z) + b • (y - P z) := by
      calc z - P z = a • x + b • y - (a + b) • P z := by rw [hab, one_smul]
        _ = a • (x - P z) + b • (y - P z) := by rw [add_smul, smul_sub, smul_sub]; abel
    nth_rw 2 [heq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha hzx, mul_nonpos_of_nonneg_of_nonpos hb hzy]
  have hz_eq : P z = z :=
    (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hcomb real_inner_self_nonneg))).symm
  rw [← hz_eq]
  exact hP.mem z

end SmoothConcaveBridge

/-! ### Non-expansiveness, three-point inequality, and Fejér monotonicity -/

section AscentConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step non-expansiveness of projected gradient ascent**: for `TauCeti.IsConvexProj Θ P`,
globally concave `L`-smooth `(φ, g)` with `L ≥ 0` (including `L = 0`), and `0 ≤ γ`, `γ * L ≤ 2`,
`‖projAscentStep P g γ θ₁ - projAscentStep P g γ θ₂‖ ≤ ‖θ₁ - θ₂‖`. -/
theorem norm_projAscentStep_sub_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2) (θ₁ θ₂ : H) :
    ‖projAscentStep P g γ θ₁ - projAscentStep P g γ θ₂‖ ≤ ‖θ₁ - θ₂‖ := by
  set f : H → ℝ := -φ
  set G : H → H := -g
  have hf : ConvexOn ℝ univ f := convexOn_neg_iff_concaveOn.mpr hφ
  have hLip' : TauCeti.HasLipschitzGrad L f G := hLip.neg
  have hP_lip :
      ‖P (θ₁ - γ • G θ₁) - P (θ₂ - γ • G θ₂)‖ ≤ ‖(θ₁ - γ • G θ₁) - (θ₂ - γ • G θ₂)‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      hP.lipschitzWith.dist_le_mul (θ₁ - γ • G θ₁) (θ₂ - γ • G θ₂)
  have hgrad_sq : ‖(θ₁ - γ • G θ₁) - (θ₂ - γ • G θ₂)‖ ^ 2 ≤ ‖θ₁ - θ₂‖ ^ 2 := by
    have hrew : (θ₁ - γ • G θ₁) - (θ₂ - γ • G θ₂) = (θ₁ - θ₂) - γ • (G θ₁ - G θ₂) := by module
    rw [hrew, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ₀,
      mul_pow]
    have hquad : γ ^ 2 * ‖G θ₁ - G θ₂‖ ^ 2 ≤ 2 * γ * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ := by
      rcases hLip'.nonneg.eq_or_lt with hL0 | hLpos
      · have hG0 : G θ₁ - G θ₂ = 0 := by
          have h := hLip'.lipschitz θ₁ θ₂
          rwa [← hL0, zero_mul, norm_le_zero_iff] at h
        simp [hG0]
      · have hcoco : ‖G θ₁ - G θ₂‖ ^ 2 ≤ L * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ := by
          simpa only [real_inner_comm] using hLip'.norm_grad_sub_sq_le_mul_inner hf θ₂ θ₁
        have hinner_nn : 0 ≤ ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ :=
          nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hcoco) hLpos
        have hγ2L : γ ^ 2 * L ≤ 2 * γ := by nlinarith
        calc γ ^ 2 * ‖G θ₁ - G θ₂‖ ^ 2
            ≤ γ ^ 2 * (L * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫) :=
              mul_le_mul_of_nonneg_left hcoco (sq_nonneg γ)
          _ = (γ ^ 2 * L) * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ := by ring
          _ ≤ (2 * γ) * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ := mul_le_mul_of_nonneg_right hγ2L hinner_nn
          _ = 2 * γ * ⟪θ₁ - θ₂, G θ₁ - G θ₂⟫ := by ring
    linarith
  have hgrad_le : ‖(θ₁ - γ • G θ₁) - (θ₂ - γ • G θ₂)‖ ≤ ‖θ₁ - θ₂‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hgrad_sq)
  rw [projAscentStep_def, projAscentStep_def, TauCeti.projGradStep_apply,
    TauCeti.projGradStep_apply]
  exact hP_lip.trans hgrad_le

/-- **Constrained three-point inequality for projected gradient ascent**: for `0 < γ` and `z ∈ Θ`,
writing `θ⁺ = projAscentStep P g γ θ`,
`φ z - φ θ⁺ ≤ (1 / (2 * γ)) * (‖θ - z‖ ^ 2 - ‖θ⁺ - z‖ ^ 2 - (1 - γ * L) * ‖θ⁺ - θ‖ ^ 2)`. -/
theorem projAscentStep_three_point_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ : 0 < γ) (θ : H) {z : H} (hz : z ∈ Θ) :
    φ z - φ (projAscentStep P g γ θ) ≤
      (1 / (2 * γ)) * (‖θ - z‖ ^ 2 - ‖projAscentStep P g γ θ - z‖ ^ 2 -
        (1 - γ * L) * ‖projAscentStep P g γ θ - θ‖ ^ 2) := by
  set θPlus : H := projAscentStep P g γ θ
  have hvar : ⟪θ - θPlus, z - θPlus⟫ + γ * ⟪g θ, z - θPlus⟫ ≤ 0 := by
    have hnp := hP.inner_nonpos (θ + γ • g θ) hz
    rw [← projAscentStep_apply P g γ θ] at hnp
    change ⟪θ + γ • g θ - θPlus, z - θPlus⟫ ≤ 0 at hnp
    rwa [show θ + γ • g θ - θPlus = (θ - θPlus) + γ • g θ by abel, inner_add_left,
      real_inner_smul_left] at hnp
  have hconc : φ z ≤ φ θ + ⟪g θ, z - θ⟫ :=
    concaveOn_apply_le_add_inner_of_hasFDerivAt hφ (hLip.hasFDerivAt θ) z
  have hquad : φ θ + ⟪g θ, θPlus - θ⟫ - L / 2 * ‖θPlus - θ‖ ^ 2 ≤ φ θPlus :=
    sub_half_mul_norm_sq_le_of_hasLipschitzGrad hLip θ θPlus
  have hinner_diff : ⟪g θ, z - θ⟫ - ⟪g θ, θPlus - θ⟫ = ⟪g θ, z - θPlus⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hgap : φ z - φ θPlus ≤ ⟪g θ, z - θPlus⟫ + L / 2 * ‖θPlus - θ‖ ^ 2 := by linarith
  have hthree : 2 * ⟪θ - θPlus, z - θPlus⟫ =
      ‖θPlus - θ‖ ^ 2 + ‖θPlus - z‖ ^ 2 - ‖θ - z‖ ^ 2 := by
    have h1 : θ - z = (θ - θPlus) - (z - θPlus) := by abel
    have hexp := norm_sub_sq_real (θ - θPlus) (z - θPlus)
    rw [← h1, norm_sub_rev θ θPlus, norm_sub_rev z θPlus] at hexp
    linarith
  have h2γ :
      2 * γ * (φ z - φ θPlus) ≤
        ‖θ - z‖ ^ 2 - ‖θPlus - z‖ ^ 2 - (1 - γ * L) * ‖θPlus - θ‖ ^ 2 := by
    have hmul : 2 * γ * (φ z - φ θPlus) ≤
        2 * (γ * ⟪g θ, z - θPlus⟫) + γ * L * ‖θPlus - θ‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * γ)
      linarith
    linarith
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * γ)]
  linarith

/-- **Monotonic ascent of `projAscentStep`**: for `0 ≤ γ`, `γ * L ≤ 2`, and `θ ∈ Θ`,
`φ θ ≤ φ (projAscentStep P g γ θ)`. -/
theorem projAscentStep_mono_apply {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    {θ : H} (hθ : θ ∈ Θ) :
    φ θ ≤ φ (projAscentStep P g γ θ) := by
  rcases hγ₀.eq_or_lt with rfl | hγ
  · rw [projAscentStep_apply, zero_smul, add_zero, hP.eq_of_mem hθ]
  · have h3 := projAscentStep_three_point_le hP hφ hLip hγ θ hθ
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at h3
    have hneg : 0 ≤ (2 - γ * L) * ‖projAscentStep P g γ θ - θ‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hγL) (sq_nonneg _)
    have hrhs :
        (1 / (2 * γ)) * (-‖projAscentStep P g γ θ - θ‖ ^ 2 -
          (1 - γ * L) * ‖projAscentStep P g γ θ - θ‖ ^ 2) ≤ 0 := by
      have heq :
          -‖projAscentStep P g γ θ - θ‖ ^ 2 -
            (1 - γ * L) * ‖projAscentStep P g γ θ - θ‖ ^ 2 =
            -((2 - γ * L) * ‖projAscentStep P g γ θ - θ‖ ^ 2) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hneg)
    linarith

/-- Fixed-point property at a constrained maximizer `θStar ∈ Θ` for `0 ≤ γ`. -/
theorem projAscentStep_eq_self_of_isMaxOn {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ₀ : 0 ≤ γ)
    {θStar : H} (hθStar : θStar ∈ Θ) (hmax : IsMaxOn φ Θ θStar) :
    projAscentStep P g γ θStar = θStar := by
  rcases hγ₀.eq_or_lt with rfl | hγ
  · rw [projAscentStep_apply, zero_smul, add_zero, hP.eq_of_mem hθStar]
  · rw [projAscentStep_def]
    have hd : HasFDerivAt (-φ) (innerSL ℝ ((-g) θStar)) θStar := by
      simpa only [Pi.neg_apply, map_neg] using (hLip.hasFDerivAt θStar).neg
    have hmin : IsMinOn (-φ) Θ θStar := fun y hy ↦ neg_le_neg (hmax hy)
    exact (TauCeti.projGradStep_eq_self_iff_isMinOn (convex_of_isConvexProj hP) hP
      (convexOn_neg_iff_concaveOn.mpr hφ) hθStar hd hγ).mpr hmin

/-- One-step Fejér monotonicity of projected gradient ascent toward any constrained maximizer
`θStar ∈ Θ` (`0 ≤ γ`, `γ * L ≤ 2`). -/
theorem norm_projAscentStep_sub_le_of_isMaxOn {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {L γ : ℝ} {φ : H → ℝ} {g : H → H}
    (hφ : ConcaveOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2) (θ : H)
    {θStar : H} (hθStar : θStar ∈ Θ) (hmax : IsMaxOn φ Θ θStar) :
    ‖projAscentStep P g γ θ - θStar‖ ≤ ‖θ - θStar‖ := by
  have hfix := projAscentStep_eq_self_of_isMaxOn hP hφ hLip hγ₀ hθStar hmax
  conv_lhs => rw [← hfix]
  exact norm_projAscentStep_sub_le hP hφ hLip hγ₀ hγL θ θStar

/-- **Fejér monotonicity of projected gradient ascent iterates** toward any constrained maximizer
`θStar ∈ Θ`: `‖projAscentIter P g γ θ₀ s - θStar‖ ≤ ‖θ₀ - θStar‖` (`0 ≤ γ`, `γ * L ≤ 2`). -/
theorem norm_projAscentIter_sub_le_of_isMaxOn {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {L γ : ℝ} {φ : H → ℝ} {g : H → H}
    (hφ : ConcaveOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2) (θ₀ : H)
    {θStar : H} (hθStar : θStar ∈ Θ) (hmax : IsMaxOn φ Θ θStar) (s : ℕ) :
    ‖projAscentIter P g γ θ₀ s - θStar‖ ≤ ‖θ₀ - θStar‖ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [projAscentIter_succ]
    exact (norm_projAscentStep_sub_le_of_isMaxOn hP hφ hLip hγ₀ hγL _ hθStar hmax).trans ih

/-- `Metric.IsFejerMonotone` predicate for projected gradient ascent iterates relative to the
constrained maximizer set `{θ ∈ Θ | IsMaxOn φ Θ θ}` (`0 ≤ γ`, `γ * L ≤ 2`). -/
theorem isFejerMonotone_projAscentIter {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2) (θ₀ : H) :
    Metric.IsFejerMonotone {θ ∈ Θ | IsMaxOn φ Θ θ} (projAscentIter P g γ θ₀) := by
  rw [Metric.isFejerMonotone_iff]
  rintro θStar ⟨hθStar, hmax⟩ s
  rw [projAscentIter_succ, dist_eq_norm, dist_eq_norm]
  exact norm_projAscentStep_sub_le_of_isMaxOn hP hφ hLip hγ₀ hγL _ hθStar hmax

end AscentConvergence

/-! ### Projected-origin norm bounds and sublinear convergence rate -/

section OriginAndRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pythagorean projection bound at the origin: `‖P 0 - θStar‖ ^ 2 + ‖P 0‖ ^ 2 ≤ ‖θStar‖ ^ 2`
for any `θStar ∈ Θ`, even when `0 ∉ Θ`. -/
theorem norm_proj_zero_sub_sq_add_norm_sq_le {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {θStar : H} (hθStar : θStar ∈ Θ) :
    ‖P 0 - θStar‖ ^ 2 + ‖P 0‖ ^ 2 ≤ ‖θStar‖ ^ 2 := by
  have hfne := hP.firmlyNonexpansive 0 θStar
  rwa [hP.eq_of_mem hθStar, sub_self, sub_zero, zero_sub, norm_neg, zero_sub, norm_neg] at hfne

/-- Projected-origin distance bound: `‖P 0 - θStar‖ ≤ ‖θStar‖` for any `θStar ∈ Θ`
(even when `0 ∉ Θ`). -/
theorem norm_proj_zero_sub_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {θStar : H} (hθStar : θStar ∈ Θ) :
    ‖P 0 - θStar‖ ≤ ‖θStar‖ := by
  have hsq : ‖P 0 - θStar‖ ^ 2 ≤ ‖θStar‖ ^ 2 := by
    linarith [norm_proj_zero_sub_sq_add_norm_sq_le hP hθStar, sq_nonneg ‖P 0‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- Projected-origin norm bound: `‖P 0‖ ≤ ‖θStar‖` for any `θStar ∈ Θ` (even when `0 ∉ Θ`). -/
theorem norm_proj_zero_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {θStar : H} (hθStar : θStar ∈ Θ) :
    ‖P 0‖ ≤ ‖θStar‖ := by
  have hsq : ‖P 0‖ ^ 2 ≤ ‖θStar‖ ^ 2 := by
    linarith [norm_proj_zero_sub_sq_add_norm_sq_le hP hθStar, sq_nonneg ‖P 0 - θStar‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- **Iterate norm bound from `P 0`**: if `θStar ∈ Θ` maximizes `φ` on `Θ`, `0 ≤ γ`, and
`γ * L ≤ 2`, then every projected ascent iterate from `P 0` satisfies
`‖projAscentIter P g γ (P 0) s‖ ≤ 2 * ‖θStar‖`. -/
theorem norm_projAscentIter_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    {θStar : H} (hθStar : θStar ∈ Θ) (hmax : IsMaxOn φ Θ θStar) (s : ℕ) :
    ‖projAscentIter P g γ (P 0) s‖ ≤ 2 * ‖θStar‖ := by
  have htri : ‖projAscentIter P g γ (P 0) s‖ ≤ ‖projAscentIter P g γ (P 0) s - θStar‖ + ‖θStar‖ :=
    norm_le_norm_sub_add _ _
  have hfejer := norm_projAscentIter_sub_le_of_isMaxOn hP hφ hLip hγ₀ hγL (P 0) hθStar hmax s
  have horg := norm_proj_zero_sub_le hP hθStar
  linarith

/-- **Sublinear `O(1 / (γ s))` rate of projected gradient ascent**: for `1 ≤ s`, `0 < γ`,
`γ * L ≤ 1`, and `z ∈ Θ`, `φ z - φ (projAscentIter P g γ θ₀ s) ≤ ‖θ₀ - z‖ ^ 2 / (2 * γ * s)`. -/
theorem apply_sub_projAscentIter_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    (θ₀ : H) {z : H} (hz : z ∈ Θ) {s : ℕ} (hs : 1 ≤ s) :
    φ z - φ (projAscentIter P g γ θ₀ s) ≤ ‖θ₀ - z‖ ^ 2 / (2 * γ * (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hγL2 : γ * L ≤ 2 := hγL.trans one_le_two
  have hmono_iter : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
      φ (projAscentIter P g γ θ₀ i) ≤ φ (projAscentIter P g γ θ₀ j) := fun hi hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step m him ih =>
      rw [projAscentIter_succ]
      exact ih.trans (projAscentStep_mono_apply hP hφ hLip hγ.le hγL2
        (projAscentIter_mem_of_one_le hP g γ θ₀ (hi.trans him)))
  have htel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, 2 * γ * (φ z - φ (projAscentIter P g γ θ₀ (j + 1)))) ≤
        ‖θ₀ - z‖ ^ 2 - ‖projAscentIter P g γ θ₀ n - z‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, projAscentIter_succ]
      have h3 := projAscentStep_three_point_le hP hφ hLip hγ (projAscentIter P g γ θ₀ n) hz
      have hmul : 2 * γ * (φ z - φ (projAscentStep P g γ (projAscentIter P g γ θ₀ n))) ≤
          ‖projAscentIter P g γ θ₀ n - z‖ ^ 2 -
            ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) - z‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * γ)
        have hrew :
            2 * γ * ((1 / (2 * γ)) * (‖projAscentIter P g γ θ₀ n - z‖ ^ 2 -
              ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) - z‖ ^ 2 -
              (1 - γ * L) *
                ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) -
                  projAscentIter P g γ θ₀ n‖ ^ 2)) =
              ‖projAscentIter P g γ θ₀ n - z‖ ^ 2 -
                ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) - z‖ ^ 2 -
                (1 - γ * L) *
                  ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) -
                    projAscentIter P g γ θ₀ n‖ ^ 2 := by
          have h2γ : 2 * γ ≠ 0 := by positivity
          field_simp
        rw [hrew] at hm
        linarith [mul_nonneg (sub_nonneg.mpr hγL)
          (sq_nonneg ‖projAscentStep P g γ (projAscentIter P g γ θ₀ n) -
            projAscentIter P g γ θ₀ n‖)]
      linarith
  have hlow : (s : ℝ) * (2 * γ * (φ z - φ (projAscentIter P g γ θ₀ s))) ≤
      ∑ j ∈ Finset.range s, 2 * γ * (φ z - φ (projAscentIter P g γ θ₀ (j + 1))) := by
    have hconst : ∑ _j ∈ Finset.range s, 2 * γ * (φ z - φ (projAscentIter P g γ θ₀ s)) =
        (s : ℝ) * (2 * γ * (φ z - φ (projAscentIter P g γ θ₀ s))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hfj := hmono_iter (Nat.le_add_left 1 j) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbd : (s : ℝ) * (2 * γ * (φ z - φ (projAscentIter P g γ θ₀ s))) ≤ ‖θ₀ - z‖ ^ 2 :=
    (hlow.trans (htel s)).trans (sub_le_self _ (sq_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Sublinear `O(1 / (γ s))` rate from the projected origin `P 0`**:
`φ z - φ (projAscentIter P g γ (P 0) s) ≤ ‖z‖ ^ 2 / (2 * γ * s)` (`1 ≤ s`, `0 < γ`, `γ * L ≤ 1`,
`z ∈ Θ`). -/
theorem apply_sub_projAscentIter_proj_zero_le {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {L γ : ℝ} {φ : H → ℝ} {g : H → H}
    (hφ : ConcaveOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1) {z : H} (hz : z ∈ Θ) {s : ℕ} (hs : 1 ≤ s) :
    φ z - φ (projAscentIter P g γ (P 0) s) ≤ ‖z‖ ^ 2 / (2 * γ * (s : ℝ)) := by
  have hrate := apply_sub_projAscentIter_le hP hφ hLip hγ hγL (P 0) hz hs
  have hsq : ‖P 0 - z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_proj_zero_sub_le hP hz) 2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  exact hrate.trans (div_le_div_of_nonneg_right hsq (by positivity))

/-- Corollary of `apply_sub_projAscentIter_proj_zero_le` under a norm bound `‖z‖ ≤ C`. -/
theorem apply_sub_projAscentIter_proj_zero_le_of_norm_le {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {L γ C : ℝ} {φ : H → ℝ} {g : H → H}
    (hφ : ConcaveOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1) {z : H} (hz : z ∈ Θ) (hzC : ‖z‖ ≤ C)
    {s : ℕ} (hs : 1 ≤ s) :
    φ z - φ (projAscentIter P g γ (P 0) s) ≤ C ^ 2 / (2 * γ * (s : ℝ)) := by
  have hrate := apply_sub_projAscentIter_proj_zero_le hP hφ hLip hγ hγL hz hs
  have hsq : ‖z‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzC 2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  exact hrate.trans (div_le_div_of_nonneg_right hsq (by positivity))

end OriginAndRate

/-! ### Gradient perturbation sensitivity and exact step-selection helper -/

section SensitivityAndStepSelection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **General parameter sensitivity of projected gradient ascent**: if `(φ₁, g₁)` is smooth
concave with constant `L`, `0 ≤ γ`, `γ * L ≤ 2`, `‖g₁ θ - g₂ θ‖ ≤ δ` on `Θ`, and `θ₂ ∈ Θ`, then
`‖projAscentIter P g₁ γ θ₁ s - projAscentIter P g₂ γ θ₂ s‖ ≤ ‖θ₁ - θ₂‖ + s * γ * δ`. -/
theorem norm_projAscentIter_sub_projAscentIter_le {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {L γ δ : ℝ} {φ₁ : H → ℝ} {g₁ g₂ : H → H}
    (hφ₁ : ConcaveOn ℝ univ φ₁) (hLip₁ : TauCeti.HasLipschitzGrad L φ₁ g₁)
    (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2) (hδ : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ)
    (θ₁ : H) {θ₂ : H} (hθ₂ : θ₂ ∈ Θ) (s : ℕ) :
    ‖projAscentIter P g₁ γ θ₁ s - projAscentIter P g₂ γ θ₂ s‖ ≤
      ‖θ₁ - θ₂‖ + (s : ℝ) * γ * δ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [projAscentIter_succ, projAscentIter_succ]
    set u : H := projAscentIter P g₁ γ θ₁ s
    set v : H := projAscentIter P g₂ γ θ₂ s
    have hv : v ∈ Θ := projAscentIter_mem hP g₂ γ hθ₂ s
    have h1 : ‖projAscentStep P g₁ γ u - projAscentStep P g₁ γ v‖ ≤ ‖u - v‖ :=
      norm_projAscentStep_sub_le hP hφ₁ hLip₁ hγ₀ hγL u v
    have h2 : ‖projAscentStep P g₁ γ v - projAscentStep P g₂ γ v‖ ≤ γ * δ := by
      rw [projAscentStep_apply, projAscentStep_apply]
      have hP_lip :
          ‖P (v + γ • g₁ v) - P (v + γ • g₂ v)‖ ≤ ‖(v + γ • g₁ v) - (v + γ • g₂ v)‖ := by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
          hP.lipschitzWith.dist_le_mul (v + γ • g₁ v) (v + γ • g₂ v)
      have hdiff : (v + γ • g₁ v) - (v + γ • g₂ v) = γ • (g₁ v - g₂ v) := by
        rw [smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg hγ₀] at hP_lip
      exact hP_lip.trans (mul_le_mul_of_nonneg_left (hδ v hv) hγ₀)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (projAscentStep P g₁ γ u) (projAscentStep P g₁ γ v) (projAscentStep P g₂ γ v)
    push_cast
    linarith

/-- **Parameter sensitivity from a shared initialization `θ₀ ∈ Θ`** (generalizing
`Lemma \ref{approximate1}` and `Lemma \ref{approximate2}`):
`‖projAscentIter P g₁ γ θ₀ s - projAscentIter P g₂ γ θ₀ s‖ ≤ s * γ * δ`. -/
theorem norm_projAscentIter_sub_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L γ δ : ℝ} {φ₁ : H → ℝ} {g₁ g₂ : H → H} (hφ₁ : ConcaveOn ℝ univ φ₁)
    (hLip₁ : TauCeti.HasLipschitzGrad L φ₁ g₁) (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    (hδ : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) :
    ‖projAscentIter P g₁ γ θ₀ s - projAscentIter P g₂ γ θ₀ s‖ ≤ (s : ℝ) * γ * δ := by
  have h := norm_projAscentIter_sub_projAscentIter_le hP hφ₁ hLip₁ hγ₀ hγL hδ θ₀ hθ₀ s
  simpa only [sub_self, norm_zero, zero_add] using h

end SensitivityAndStepSelection

section StepSelection

/-- Exact integer step-count and step-size selector `(s, γ)` for total horizon `η` and smoothness
constant `L`: `s = Nat.ceil (max 1 (L * η))` and `γ = η / s`, eliminating integer rounding loss
and handling `L = 0`. -/
def chooseAscentSteps (L η : ℝ) : ℕ × ℝ :=
  let s : ℕ := Nat.ceil (max 1 (L * η))
  (s, η / (s : ℝ))

/-- Defining formula for `chooseAscentSteps`. -/
theorem chooseAscentSteps_def (L η : ℝ) :
    chooseAscentSteps L η = (Nat.ceil (max 1 (L * η)), η / (Nat.ceil (max 1 (L * η)) : ℝ)) := by
  unfold chooseAscentSteps; rfl

@[simp]
theorem chooseAscentSteps_fst (L η : ℝ) :
    (chooseAscentSteps L η).1 = Nat.ceil (max 1 (L * η)) := by
  unfold chooseAscentSteps; rfl

@[simp]
theorem chooseAscentSteps_snd (L η : ℝ) :
    (chooseAscentSteps L η).2 = η / (Nat.ceil (max 1 (L * η)) : ℝ) := by
  unfold chooseAscentSteps; rfl

/-- The step count chosen by `chooseAscentSteps L η` is always at least `1`. -/
theorem one_le_chooseAscentSteps_fst (L η : ℝ) : 1 ≤ (chooseAscentSteps L η).1 := by
  rw [chooseAscentSteps_fst, ← Nat.ceil_one (R := ℝ)]
  exact Nat.ceil_mono (le_max_left 1 (L * η))

/-- When `0 < η`, the step size chosen by `chooseAscentSteps L η` is strictly positive. -/
theorem chooseAscentSteps_snd_pos (L : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < (chooseAscentSteps L η).2 := by
  rw [chooseAscentSteps_snd]
  have hs : (0 : ℝ) < Nat.ceil (max 1 (L * η)) := by
    exact_mod_cast (one_le_chooseAscentSteps_fst L η)
  exact div_pos hη hs

/-- The step size `γ = (chooseAscentSteps L η).2` always satisfies `γ * L ≤ 1`. -/
theorem chooseAscentSteps_snd_mul_le_one (L η : ℝ) :
    (chooseAscentSteps L η).2 * L ≤ 1 := by
  rw [chooseAscentSteps_snd]
  have hs_pos : (0 : ℝ) < Nat.ceil (max 1 (L * η)) := by
    exact_mod_cast (one_le_chooseAscentSteps_fst L η)
  rw [div_mul_eq_mul_div, div_le_one hs_pos]
  calc η * L = L * η := mul_comm η L
    _ ≤ max 1 (L * η) := le_max_right 1 (L * η)
    _ ≤ (Nat.ceil (max 1 (L * η)) : ℝ) := Nat.le_ceil _

/-- Exact product identity `(chooseAscentSteps L η).1 * (chooseAscentSteps L η).2 = η` with zero
integer rounding loss. -/
theorem chooseAscentSteps_fst_mul_snd (L η : ℝ) :
    ((chooseAscentSteps L η).1 : ℝ) * (chooseAscentSteps L η).2 = η := by
  rw [chooseAscentSteps_fst, chooseAscentSteps_snd]
  have hs_ne : (Nat.ceil (max 1 (L * η)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp (one_le_chooseAscentSteps_fst L η))
  exact mul_div_cancel₀ η hs_ne

/-- Combined step-selection specification when `0 < η`. -/
theorem chooseAscentSteps_spec (L : ℝ) {η : ℝ} (hη : 0 < η) :
    1 ≤ (chooseAscentSteps L η).1 ∧ 0 < (chooseAscentSteps L η).2 ∧
      (chooseAscentSteps L η).2 * L ≤ 1 ∧
      ((chooseAscentSteps L η).1 : ℝ) * (chooseAscentSteps L η).2 = η :=
  ⟨one_le_chooseAscentSteps_fst L η, chooseAscentSteps_snd_pos L hη,
    chooseAscentSteps_snd_mul_le_one L η, chooseAscentSteps_fst_mul_snd L η⟩

/-- Sublinear convergence rate evaluated at `chooseAscentSteps L η`:
`φ z - φ (projAscentIter P g γ (P 0) s) ≤ ‖z‖ ^ 2 / (2 * η)` for any `z ∈ Θ` and `0 < η`. -/
theorem apply_sub_projAscentIter_chooseAscentSteps_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L η : ℝ} {φ : H → ℝ} {g : H → H} (hφ : ConcaveOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ g) (hη : 0 < η) {z : H} (hz : z ∈ Θ) :
    φ z - φ (projAscentIter P g (chooseAscentSteps L η).2 (P 0) (chooseAscentSteps L η).1) ≤
      ‖z‖ ^ 2 / (2 * η) := by
  have hrate := apply_sub_projAscentIter_proj_zero_le hP hφ hLip
    (chooseAscentSteps_snd_pos L hη) (chooseAscentSteps_snd_mul_le_one L η) hz
    (one_le_chooseAscentSteps_fst L η)
  rwa [show 2 * (chooseAscentSteps L η).2 * ((chooseAscentSteps L η).1 : ℝ) =
      2 * (((chooseAscentSteps L η).1 : ℝ) * (chooseAscentSteps L η).2) by ring,
    chooseAscentSteps_fst_mul_snd] at hrate

/-- Sensitivity bound evaluated at `chooseAscentSteps L η` (`0 < η`):
`‖projAscentIter P g₁ γ θ₀ s - projAscentIter P g₂ γ θ₀ s‖ ≤ η * δ`. -/
theorem norm_projAscentIter_chooseAscentSteps_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {L η δ : ℝ} {φ₁ : H → ℝ} {g₁ g₂ : H → H} (hφ₁ : ConcaveOn ℝ univ φ₁)
    (hLip₁ : TauCeti.HasLipschitzGrad L φ₁ g₁) (hη : 0 < η)
    (hδ : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) :
    ‖projAscentIter P g₁ (chooseAscentSteps L η).2 θ₀ (chooseAscentSteps L η).1 -
        projAscentIter P g₂ (chooseAscentSteps L η).2 θ₀ (chooseAscentSteps L η).1‖ ≤
      η * δ := by
  have hγ₀ := (chooseAscentSteps_snd_pos L hη).le
  have hγL := (chooseAscentSteps_snd_mul_le_one L η).trans one_le_two
  have hsens := norm_projAscentIter_sub_le hP hφ₁ hLip₁ hγ₀ hγL hδ hθ₀ (chooseAscentSteps L η).1
  rwa [chooseAscentSteps_fst_mul_snd] at hsens

end StepSelection

end Papers.arxiv_2206_04502

end
