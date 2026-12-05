/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matúš Benko, Helmut Gfrerer, Jane J. Ye,
   Jin Zhang, Jinchuan Zhou, "Second-Order Optimality Conditions for General Nonconvex
   Optimization Problems and Variational Analysis of Disjunctive Systems", arXiv:2203.10015,
   https://arxiv.org/abs/2203.10015, DOI: https://doi.org/10.1137/22m1484742. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10015.OptimalityConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Sufficient Optimality Conditions and Quadratic Growth for (GP)

Continuation of `Papers.arxiv_2203_10015.OptimalityConditions` formalizing the second half of
Section 3 of `main.tex` (`arXiv:2203.10015`, Definition 3.2
through Corollary 3.6):

- **Quadratic growth and essential local minimality**: `SatisfiesQuadraticGrowthAt` (Eq. `(36)`),
  `IsEssentialLocalMinSecondOrder` (Definition 3.2), and Lemma 3.5 (i) ⇒ (ii).
- **Second-order sufficient condition (`Theorem5.9`)**:
  `isEssentialLocalMinSecondOrder_of_second_order_sufficient` (Theorem 3.3) and
  `mem_gpDirProxMultipliers_of_genLagrangian_sufficient` (Proposition 3.4).
- **Growth equivalence and proximal sufficient condition**:
  `isEssentialLocalMinSecondOrder_of_satisfiesQuadraticGrowthAt` (Lemma 3.5 (ii) ⇒ (i)),
  `satisfiesQuadraticGrowthAt_of_gpDirProxMultipliers_sufficient` (Corollary 3.6), and concrete
  `[Nontrivial]` witnesses in `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2203_10015.SatisfiesQuadraticGrowthAt`,
  `Papers.arxiv_2203_10015.IsEssentialLocalMinSecondOrder`,
  `Papers.arxiv_2203_10015.IsEssentialLocalMinSecondOrder.satisfiesQuadraticGrowthAt`,
  `Papers.arxiv_2203_10015.SatisfiesQuadraticGrowthAt.isLocalMinOn`.
- `Papers.arxiv_2203_10015.mem_gpDirProxMultipliers_of_genLagrangian_sufficient`,
  `Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_of_second_order_sufficient`,
  `Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_of_satisfiesQuadraticGrowthAt`,
  `Papers.arxiv_2203_10015.satisfiesQuadraticGrowthAt_of_gpDirProxMultipliers_sufficient`.
- `Papers.arxiv_2203_10015.singular_essentialLocalMinSecondOrder_sq_witness`,
  `Papers.arxiv_2203_10015.quadraticGrowth_not_essentialLocalMin_pow_four_witness`,
  `Papers.arxiv_2203_10015.parabolaEpiSet_optimality_witness`.

## Source correspondence

Anchored to `main.tex` (Section 3, lines 897–1004):
Definition 3.2, Theorem 3.3, Proposition 3.4, Eq. `(36)`,
Lemma 3.5, and Corollary 3.6.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace NNReal

namespace Papers.arxiv_2203_10015
open VariationalAnalysis

private lemma inv_nat_pos' (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma ereal_coe_mul_add_of_pos {c r : ℝ} (hc : 0 < c) (d : EReal) :
    (c : EReal) * ((r : EReal) + d) = ((c * r : ℝ) : EReal) + (c : EReal) * d := by
  cases d with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc, EReal.coe_add_top]
  | coe s => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma ereal_pos_mul_of_pos {c : ℝ} (hc : 0 < c) {a : EReal} (ha : 0 < a) :
    0 < (c : EReal) * a := by
  cases a with
  | bot => exact absurd ha not_lt_bot
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact EReal.coe_lt_top 0
  | coe s =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at ha
    rw [← EReal.coe_zero, ← EReal.coe_mul, EReal.coe_lt_coe_iff]; exact mul_pos hc ha

private lemma tendsto_inv_smul_secant {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {g : E₁ → E₂} {Dg : E₁ →L[ℝ] E₂} {xBar u : E₁}
    (hg : HasFDerivAt g Dg xBar) {t : ℕ → ℝ} {uSeq : ℕ → E₁} (ht_pos : ∀ k, 0 < t k)
    (ht0 : Tendsto t atTop (𝓝 0)) (hu : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar)) atTop (𝓝 (Dg u)) := by
  have hrem : Tendsto (fun k ↦ (t k)⁻¹ •
      (g (xBar + t k • uSeq k) - g xBar - Dg (t k • uSeq k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((by simpa using tendsto_const_nhds.add (ht0.smul hu) :
      Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar)).eventually
        (hg.isLittleO.bound (by positivity : 0 < ε / (‖u‖ + 2))))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds u zero_lt_one))
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hb := hK₁ k ((le_max_left _ _).trans hk)
    have hu_k : ‖uSeq k‖ ≤ ‖u‖ + 1 := by
      have htri := norm_add_le (uSeq k - u) u; rw [sub_add_cancel] at htri
      linarith [show ‖uSeq k - u‖ < 1 by
        simpa [Metric.mem_ball, dist_eq_norm] using hK₂ k ((le_max_right _ _).trans hk)]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le] at hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    calc (t k)⁻¹ * ‖g (xBar + t k • uSeq k) - g xBar - Dg (t k • uSeq k)‖
        ≤ (t k)⁻¹ * ((ε / (‖u‖ + 2)) * (t k * ‖uSeq k‖)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (ht_pos k).le)
      _ = (ε / (‖u‖ + 2)) * ‖uSeq k‖ := by field_simp [(ht_pos k).ne']
      _ ≤ (ε / (‖u‖ + 2)) * (‖u‖ + 1) := mul_le_mul_of_nonneg_left hu_k (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hsum := ((Dg.continuous.tendsto u).comp hu).add hrem; rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_; dsimp only [Function.comp_apply]
  rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]; abel

private lemma lipschitzOnWith_ball_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} {xBar : H} (hf : ContDiffAt ℝ 1 f xBar) :
    ∃ r > (0 : ℝ), ∃ l : ℝ≥0, LipschitzOnWith l f (Metric.ball xBar r) := by
  let L : ℝ := ‖fderiv ℝ f xBar‖ + 1
  have hev_op : ∀ᶠ y in 𝓝 xBar, ‖fderiv ℝ f y‖ ≤ L := by
    refine ((hf.continuousAt_fderiv one_ne_zero).tendsto.eventually
      (Metric.closedBall_mem_nhds _ zero_lt_one)).mono fun y hy ↦ ?_
    have htri := norm_add_le (fderiv ℝ f y - fderiv ℝ f xBar) (fderiv ℝ f xBar)
    rw [sub_add_cancel] at htri; linarith [show ‖fderiv ℝ f y - fderiv ℝ f xBar‖ ≤ 1 by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by decide)).and hev_op)
  exact ⟨r, hr, ⟨L, by positivity⟩,
    (convex_ball xBar r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ f)
      (fun y hy ↦ ((hball hy).1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ (hball hy).2)⟩

private lemma exists_feasible_secant_of_infDist_lt {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {g : E₁ → E₂}
    {Dg : E₁ →L[ℝ] E₂} {C : Set E₂} {xBar u : E₁} (hx : g xBar ∈ C)
    (hg : HasFDerivAt g Dg xBar) {xSeq : ℕ → E₁} {t : ℕ → ℝ} {uSeq : ℕ → E₁}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hu : Tendsto uSeq atTop (𝓝 u))
    (hx_eq : ∀ k, xSeq k = xBar + t k • uSeq k)
    (hg_lt : ∀ k, Metric.infDist (g (xSeq k)) C < (1 / ((k : ℝ) + 1)) * (t k) ^ 2) :
    ∃ (y r v : ℕ → E₂), (∀ k, y k ∈ C) ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 (Dg u)) ∧
      (∀ k, g xBar + t k • v k = y k) ∧
      (∀ k, t k • v k = g (xSeq k) - g xBar + t k ^ 2 • r k) := by
  choose y hyC hy_dist using fun k : ℕ ↦ (Metric.infDist_lt_iff ⟨g xBar, hx⟩).mp (hg_lt k)
  let r : ℕ → E₂ := fun k ↦ ((t k) ^ 2)⁻¹ • (y k - g (xSeq k))
  let v : ℕ → E₂ := fun k ↦ (t k)⁻¹ • (y k - g xBar)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_inv_nat'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), norm_sub_rev, ← dist_eq_norm]
    calc ((t k) ^ 2)⁻¹ * dist (g (xSeq k)) (y k)
        ≤ ((t k) ^ 2)⁻¹ * ((1 / ((k : ℝ) + 1)) * (t k) ^ 2) :=
          mul_le_mul_of_nonneg_left (hy_dist k).le (inv_nonneg.mpr (sq_nonneg _))
      _ = 1 / ((k : ℝ) + 1) := by field_simp [(ht_pos k).ne']
  have hv_lim : Tendsto v atTop (𝓝 (Dg u)) := by
    have hsum := ((tendsto_inv_smul_secant hg ht_pos ht0 hu).congr fun k ↦ by rw [← hx_eq k]).add
      (by simpa using ht0.smul hr_lim); rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    rw [show t k • r k = (t k)⁻¹ • (y k - g (xSeq k)) by
      dsimp [r]; rw [smul_smul]; congr 1; field_simp [(ht_pos k).ne'], ← smul_add]; congr 1; abel
  refine ⟨y, r, v, hyC, hr_lim, hv_lim, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  · dsimp [v, r]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul,
      smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (ht_pos k).ne'), one_smul]; abel

/-! ### Essential Local Minimizers, Quadratic Growth, and Sufficient Conditions -/

section QuadraticGrowthDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁]

/-- Quadratic growth condition: `xBar` satisfies the quadratic growth condition for `(GP)`. -/
def SatisfiesQuadraticGrowthAt (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Prop :=
  xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, g x ∈ C →
    f xBar + ε * ‖x - xBar‖ ^ 2 ≤ f x

theorem satisfiesQuadraticGrowthAt_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    SatisfiesQuadraticGrowthAt f g C xBar = (xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ, g x ∈ C → f xBar + ε * ‖x - xBar‖ ^ 2 ≤ f x) := rfl

@[simp, grind =] theorem satisfiesQuadraticGrowthAt_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} : SatisfiesQuadraticGrowthAt f g C xBar ↔ xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, g x ∈ C →
        f xBar + ε * ‖x - xBar‖ ^ 2 ≤ f x := Iff.rfl

/-- Feasibility extracted from `SatisfiesQuadraticGrowthAt`. -/
theorem SatisfiesQuadraticGrowthAt.mem_preimage {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} (h : SatisfiesQuadraticGrowthAt f g C xBar) : xBar ∈ g ⁻¹' C := h.1

/-- Every point satisfying `SatisfiesQuadraticGrowthAt` is a local minimizer of `f` on `g ⁻¹' C`.
-/
theorem SatisfiesQuadraticGrowthAt.isLocalMinOn {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} (h : SatisfiesQuadraticGrowthAt f g C xBar) : IsLocalMinOn f (g ⁻¹' C) xBar := by
  rcases h with ⟨_, ε, hε, δ, hδ, hgrow⟩
  refine Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hδ))) self_mem_nhdsWithin) fun x ⟨hxball, hxC⟩ ↦ ?_
  have h1 := hgrow x hxball hxC; have h2 : 0 ≤ ε * ‖x - xBar‖ ^ 2 := by positivity
  change f xBar ≤ f x; linarith

end QuadraticGrowthDefs

section GrowthDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [PseudoMetricSpace H₂]

/-- Essential local minimizer of second order: `xBar` is an essential local minimizer of second
order for `(GP)`. -/
def IsEssentialLocalMinSecondOrder (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Prop :=
  xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
    ε * ‖x - xBar‖ ^ 2 ≤ max (f x - f xBar) (Metric.infDist (g x) C)

theorem isEssentialLocalMinSecondOrder_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    IsEssentialLocalMinSecondOrder f g C xBar = (xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ,
        ε * ‖x - xBar‖ ^ 2 ≤ max (f x - f xBar) (Metric.infDist (g x) C)) := rfl

@[simp, grind =] theorem isEssentialLocalMinSecondOrder_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} : IsEssentialLocalMinSecondOrder f g C xBar ↔ xBar ∈ g ⁻¹' C ∧ ∃ ε > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
        ε * ‖x - xBar‖ ^ 2 ≤ max (f x - f xBar) (Metric.infDist (g x) C) := Iff.rfl

/-- Feasibility extracted from `IsEssentialLocalMinSecondOrder`. -/
theorem IsEssentialLocalMinSecondOrder.mem_preimage {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} (h : IsEssentialLocalMinSecondOrder f g C xBar) : xBar ∈ g ⁻¹' C := h.1

/-- Quadratic growth from essential second-order local minimality: every essential local
minimizer of second order satisfies the quadratic growth condition. -/
theorem IsEssentialLocalMinSecondOrder.satisfiesQuadraticGrowthAt {f : H₁ → ℝ} {g : H₁ → H₂}
    {C : Set H₂} {xBar : H₁} (h : IsEssentialLocalMinSecondOrder f g C xBar) :
    SatisfiesQuadraticGrowthAt f g C xBar := by
  rcases h with ⟨hx, ε, hε, δ, hδ, hball⟩
  refine ⟨hx, ε, hε, δ, hδ, fun x hxball hxC ↦ ?_⟩
  have hle := hball x hxball; rw [Metric.infDist_zero_of_mem hxC] at hle
  by_cases hfx : 0 ≤ f x - f xBar
  · rw [max_eq_left hfx] at hle; linarith
  · push Not at hfx; rw [max_eq_right hfx.le] at hle
    have hx_eq : x = xBar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_left hε.ne')))
    subst hx_eq; simp at hfx

/-- Every essential local minimizer of second order is a local minimizer of `f` on `g ⁻¹' C`. -/
theorem IsEssentialLocalMinSecondOrder.isLocalMinOn {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} (h : IsEssentialLocalMinSecondOrder f g C xBar) : IsLocalMinOn f (g ⁻¹' C) xBar :=
  h.satisfiesQuadraticGrowthAt.isLocalMinOn

end GrowthDefs

section SufficientGenLagrangian

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Multiplier non-triviality and scaling from generalized Lagrangian sufficient conditions: if
`xBar ∈ g ⁻¹' C`, `f` and `g` are differentiable at `xBar`, `u ∈ gpCriticalCone f g C xBar`, and
`(α, lam)` with `0 ≤ α` satisfies the generalized Lagrangian first- and second-order sufficient
conditions, then `(α, lam) ≠ (0, 0)`, `lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar
u)`, and whenever `α ≠ 0`, `α⁻¹ • lam ∈ gpDirProxMultipliers f g C xBar u` and the sufficient
conditions also hold at `(1, α⁻¹ • lam)`. -/
theorem mem_gpDirProxMultipliers_of_genLagrangian_sufficient {f : H₁ → ℝ} {g : H₁ → H₂}
    {C : Set H₂} {xBar u : H₁} {α : ℝ} {lam : H₂} (hx : xBar ∈ g ⁻¹' C)
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar)
    (hu : u ∈ gpCriticalCone f g C xBar) (hα : 0 ≤ α)
    (hgrad : gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0)
    (hsuf : 0 < (fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u : EReal) +
      secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u)) :
    ¬ (α = 0 ∧ lam = 0) ∧ lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
      (α ≠ 0 → α⁻¹ • lam ∈ gpDirProxMultipliers f g C xBar u ∧
        gradient (fun x ↦ lagrangian f g x (α⁻¹ • lam)) xBar = 0 ∧
        0 < (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (α⁻¹ • lam))) xBar u u : EReal) +
          secondSubderiv (charIndicator C) (g xBar) (α⁻¹ • lam) (fderiv ℝ g xBar u)) := by
  have hgx : g xBar ∈ C := hx
  have hnot_zero : ¬ (α = 0 ∧ lam = 0) := by
    rintro ⟨rfl, rfl⟩
    have hL0 : (fun x ↦ genLagrangian f g 0 x (0 : H₂)) = fun _ ↦ (0 : ℝ) := by ext x; simp
    have hD2_0 : fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g 0 x (0 : H₂))) xBar u u = 0 := by
      rw [hL0]; simp
    rw [hD2_0, secondSubderiv_charIndicator_zero_normal hgx hu.1, EReal.coe_zero, add_zero] at hsuf
    exact lt_irrefl (0 : EReal) hsuf
  have hne_bot : secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u) ≠ ⊥ := by
    intro hbot; rw [hbot, EReal.add_bot] at hsuf; exact not_lt_bot hsuf
  have hprenorm := (secondSubderiv_charIndicator_ne_bot_iff hgx hu.1).mp hne_bot
  have hle0 := dirProximalPrenormalCone_subset_inner_nonpos C (g xBar) (fderiv ℝ g xBar u) hprenorm
  have hL_fderiv : fderiv ℝ (fun x ↦ genLagrangian f g α x lam) xBar = 0 := by
    rw [← toDual_gradient, hgrad, map_zero]
  have hsum : α * fderiv ℝ f xBar u + ⟪lam, fderiv ℝ g xBar u⟫_ℝ = 0 := by
    have h := DFunLike.congr_fun
      (hasFDerivAt_genLagrangian (α := α) (lam := lam) hf.hasFDerivAt hg.hasFDerivAt).fderiv u
    rw [hL_fderiv, zero_apply] at h; exact h.symm
  have hge0 : 0 ≤ ⟪lam, fderiv ℝ g xBar u⟫_ℝ := by
    have hgrad_u : fderiv ℝ f xBar u = ⟪gradient f xBar, u⟫_ℝ := (inner_gradient_left).symm
    nlinarith [hu.2]
  have hprox : lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar u) :=
    ⟨hprenorm, le_antisymm hle0 hge0⟩
  refine ⟨hnot_zero, hprox, fun hα_ne ↦ ?_⟩
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr (lt_of_le_of_ne hα (Ne.symm hα_ne))
  have : Invertible α⁻¹ := invertibleOfNonzero hinv_pos.ne'
  have hfun_eq : (fun x ↦ lagrangian f g x (α⁻¹ • lam)) =
      α⁻¹ • (fun x ↦ genLagrangian f g α x lam) := by
    ext x; simp only [lagrangian_apply, Pi.smul_apply, smul_eq_mul, genLagrangian_apply,
      real_inner_smul_left]; field_simp [hα_ne]
  have hfd_eq : fderiv ℝ (fun x ↦ lagrangian f g x (α⁻¹ • lam)) =
      α⁻¹ • fderiv ℝ (fun x ↦ genLagrangian f g α x lam) := by
    ext x v; rw [hfun_eq, fderiv_const_smul_of_invertible α⁻¹]; rfl
  have hgrad_lam : gradient (fun x ↦ lagrangian f g x (α⁻¹ • lam)) xBar = 0 := by
    rw [gradient, hfd_eq, Pi.smul_apply, map_smul, ← gradient, hgrad, smul_zero]
  have hD2_eq : fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (α⁻¹ • lam))) xBar u u =
      α⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u := by
    rw [hfd_eq, fderiv_const_smul_of_invertible α⁻¹]; rfl
  have hsuf_inv : 0 < (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (α⁻¹ • lam))) xBar u u :
        EReal) + secondSubderiv (charIndicator C) (g xBar) (α⁻¹ • lam) (fderiv ℝ g xBar u) := by
    rw [hD2_eq, secondSubderiv_charIndicator_smul_normal _ _ _ hinv_pos,
      ← ereal_coe_mul_add_of_pos hinv_pos]; exact ereal_pos_mul_of_pos hinv_pos hsuf
  exact ⟨⟨smul_mem_dirProximalNormalCone hinv_pos.le hprox, hgrad_lam⟩, hgrad_lam, hsuf_inv⟩

end SufficientGenLagrangian

section SufficientAndGrowthBridge

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma exists_seq_critical_of_not_isEssentialLocalMinSecondOrder
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} (hx : xBar ∈ g ⁻¹' C)
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar)
    (hnot : ¬ IsEssentialLocalMinSecondOrder f g C xBar) :
    ∃ (u : H₁) (xSeq : ℕ → H₁) (t : ℕ → ℝ) (uSeq : ℕ → H₁),
      u ∈ gpCriticalCone f g C xBar \ {0} ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto uSeq atTop (𝓝 u) ∧ (∀ k, ‖uSeq k‖ = 1) ∧ (∀ k, xSeq k = xBar + t k • uSeq k) ∧
      (∀ k, f (xSeq k) - f xBar < (1 / ((k : ℝ) + 1)) * (t k) ^ 2) ∧
      (∀ k, Metric.infDist (g (xSeq k)) C < (1 / ((k : ℝ) + 1)) * (t k) ^ 2) := by
  rw [isEssentialLocalMinSecondOrder_iff] at hnot; push Not at hnot
  choose x0 hx0_ball hx0_lt using fun k : ℕ ↦
    (hnot hx) (1 / ((k : ℝ) + 1)) (inv_nat_pos' k) (1 / ((k : ℝ) + 1)) (inv_nat_pos' k)
  have hx0_ne : ∀ k, x0 k ≠ xBar := fun k heq ↦ by
    have hlt := hx0_lt k
    rw [heq, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      Metric.infDist_zero_of_mem (show g xBar ∈ C from hx), max_self] at hlt
    exact lt_irrefl 0 hlt
  let t0 : ℕ → ℝ := fun k ↦ ‖x0 k - xBar‖
  let u0 : ℕ → H₁ := fun k ↦ (t0 k)⁻¹ • (x0 k - xBar)
  have ht0_pos : ∀ k, 0 < t0 k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hx0_ne k))
  have hu0_norm : ∀ k, ‖u0 k‖ = 1 := fun k ↦ by
    dsimp [u0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0_pos k).le),
      inv_mul_cancel₀ (ht0_pos k).ne']
  obtain ⟨u, hu_sphere, φ, hφ_mono, hu_lim⟩ := (isCompact_sphere (0 : H₁) 1).tendsto_subseq
    fun k ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hu0_norm k
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by
    rw [show ‖u‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere]
    exact one_ne_zero)
  let xSeq : ℕ → H₁ := fun k ↦ x0 (φ k); let t : ℕ → ℝ := fun k ↦ t0 (φ k)
  let uSeq : ℕ → H₁ := fun k ↦ u0 (φ k); have ht_pos : ∀ k, 0 < t k := fun k ↦ ht0_pos (φ k)
  have hinv_le : ∀ k, (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := fun k ↦
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1)
  have ht_lim : Tendsto t atTop (𝓝 0) := squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ by
    have hb := hx0_ball (φ k); rw [Metric.mem_ball, dist_eq_norm] at hb
    exact hb.le.trans (hinv_le k)) tendsto_inv_nat'
  have hx_eq : ∀ k, xSeq k = xBar + t k • uSeq k := fun k ↦ by
    dsimp [xSeq, t, uSeq, t0, u0]; rw [smul_smul, mul_inv_cancel₀ (ht0_pos (φ k)).ne', one_smul,
      add_sub_cancel]
  have hf_lt : ∀ k, f (xSeq k) - f xBar < (1 / ((k : ℝ) + 1)) * (t k) ^ 2 := fun k ↦
    (max_lt_iff.mp (hx0_lt (φ k))).1.trans_le (mul_le_mul_of_nonneg_right (hinv_le k) (sq_nonneg _))
  have hg_lt : ∀ k, Metric.infDist (g (xSeq k)) C < (1 / ((k : ℝ) + 1)) * (t k) ^ 2 := fun k ↦
    (max_lt_iff.mp (hx0_lt (φ k))).2.trans_le (mul_le_mul_of_nonneg_right (hinv_le k) (sq_nonneg _))
  have hgrad_le : ⟪gradient f xBar, u⟫_ℝ ≤ 0 := by
    have hsec : Tendsto (fun k ↦ (t k)⁻¹ * (f (xSeq k) - f xBar)) atTop
        (𝓝 ⟪gradient f xBar, u⟫_ℝ) := by
      have h1 := tendsto_inv_smul_secant hf.hasFDerivAt ht_pos ht_lim hu_lim
      rw [← inner_gradient_left] at h1
      exact h1.congr fun k ↦ by
        change (t k)⁻¹ • (f (xBar + t k • uSeq k) - f xBar) = (t k)⁻¹ * (f (xSeq k) - f xBar)
        rw [← hx_eq k, smul_eq_mul]
    exact le_of_tendsto_of_tendsto hsec (by simpa using tendsto_inv_nat'.mul ht_lim)
      (Eventually.of_forall fun k ↦ (mul_le_mul_of_nonneg_left (hf_lt k).le
        (inv_nonneg.mpr (ht_pos k).le)).trans_eq (by field_simp [(ht_pos k).ne']))
  obtain ⟨y, _, v, hyC, _, hv_lim, hvy, _⟩ :=
    exists_feasible_secant_of_infDist_lt hx hg.hasFDerivAt ht_pos ht_lim hu_lim hx_eq hg_lt
  exact ⟨u, xSeq, t, uSeq, ⟨⟨mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, v, ht_pos, ht_lim, hv_lim, fun k ↦ hvy k ▸ hyC k⟩, hgrad_le⟩, hu_ne⟩,
    ht_pos, ht_lim, hu_lim, fun k ↦ hu0_norm (φ k), hx_eq, hf_lt, hg_lt⟩

/-- Generalized Lagrangian second-order sufficient optimality condition: if `xBar ∈ g ⁻¹' C`, `f`
and `g` are `C²` at `xBar`, and for every nonzero critical direction `u ∈ gpCriticalCone f g C
xBar \ {0}` there exist `α ≥ 0` and `lam : H₂` such that `gradient (fun x ↦ genLagrangian f g α x
lam) xBar = 0` and `0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u +`
`secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u)`, then `xBar` is an essential
local minimizer of second order for `(GP)`. -/
theorem isEssentialLocalMinSecondOrder_of_second_order_sufficient
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} (hx : xBar ∈ g ⁻¹' C)
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hsuf : ∀ u ∈ gpCriticalCone f g C xBar \ {0}, ∃ α ≥ (0 : ℝ), ∃ lam : H₂,
      gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0 ∧
      0 < (fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u : EReal) +
        secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u)) :
    IsEssentialLocalMinSecondOrder f g C xBar := by
  by_contra hnot
  have hf_diff := hf.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg_diff := hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨u, xSeq, t, uSeq, hu_crit, ht_pos, ht_lim, hu_lim, _, hx_eq, hf_lt, hg_lt⟩ :=
    exists_seq_critical_of_not_isEssentialLocalMinSecondOrder hx hf_diff hg_diff hnot
  obtain ⟨α, hα, lam, hgrad, hsuf_u⟩ := hsuf u hu_crit
  obtain ⟨y, r, v, hyC, hr_lim, hv_lim, hvy, hvk_eq⟩ :=
    exists_feasible_secant_of_infDist_lt hx hg_diff.hasFDerivAt ht_pos ht_lim hu_lim hx_eq hg_lt
  let Lα : H₁ → ℝ := fun x ↦ genLagrangian f g α x lam
  have hL_fderiv : fderiv ℝ Lα xBar = 0 := by rw [← toDual_gradient, hgrad, map_zero]
  have hL_quot : Tendsto (fun k ↦ -((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (Lα (xSeq k) - Lα xBar))
      atTop (𝓝 (-(fderiv ℝ (fderiv ℝ Lα) xBar u u))) := by
    refine (tendsto_second_order_quotient (contDiffAt_genLagrangian hf hg) ht_pos ht_lim
      hu_lim).neg.congr fun k ↦ ?_
    rw [← hx_eq k]; dsimp only [Lα] at hL_fderiv ⊢; rw [hL_fderiv, zero_apply, sub_zero]; ring
  let err : ℕ → ℝ := fun k ↦ 2 * α * (1 / ((k : ℝ) + 1)) - 2 * ⟪lam, r k⟫_ℝ
  have hrhs_lim : Tendsto (fun k ↦
      ((-((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (Lα (xSeq k) - Lα xBar) + err k : ℝ) : EReal)) atTop
      (𝓝 (-(fderiv ℝ (fderiv ℝ Lα) xBar u u) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simpa [err] using hL_quot.add ((tendsto_inv_nat'.const_mul (2 * α)).sub
      ((((continuous_const (y := lam)).inner (continuous_id (X := H₂))).tendsto 0).comp hr_lim
        |>.const_mul (2 : ℝ)))
  have hgx : g xBar ∈ C := hx
  have hsub_le : secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u) ≤
      ((-(fderiv ℝ (fderiv ℝ Lα) xBar u u) : ℝ) : EReal) := by
    rw [secondSubderiv_charIndicator_eq_liminf hgx]
    have hp : Tendsto (fun k ↦ (t k, v k)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (fderiv ℝ g xBar u)) :=
      (tendsto_nhdsWithin_iff.mpr
        ⟨ht_lim, Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (ht_pos k)⟩).prodMk hv_lim
    have hcomp : ((fun p : ℝ × H₂ ↦ by classical exact if g xBar + p.1 • p.2 ∈ C then
          ((-2 * ⟪lam, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) ∘ fun k ↦ (t k, v k)) =
        fun k ↦ ((-2 * ⟪lam, v k⟫_ℝ / t k : ℝ) : EReal) := by
      ext k; dsimp only [Function.comp_apply]
      classical exact ite_eq_left_iff.mpr fun h ↦ absurd (hvy k ▸ hyC k) h
    have hcomp_le : ∀ k, ((-2 * ⟪lam, v k⟫_ℝ / t k : ℝ) : EReal) ≤
        ((-((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (Lα (xSeq k) - Lα xBar) + err k : ℝ) : EReal) := fun k ↦ by
      rw [EReal.coe_le_coe_iff]
      have hinner_vk : ⟪lam, v k⟫_ℝ = (t k)⁻¹ * ⟪lam, g (xSeq k) - g xBar⟫_ℝ + t k * ⟪lam, r k⟫_ℝ :=
        mul_left_cancel₀ (ht_pos k).ne' (by
          have h1 : t k * ⟪lam, v k⟫_ℝ = ⟪lam, g (xSeq k) - g xBar⟫_ℝ + t k ^ 2 * ⟪lam, r k⟫_ℝ :=
            by rw [← real_inner_smul_right, hvk_eq k, inner_add_right, real_inner_smul_right]
          rw [h1]; field_simp [(ht_pos k).ne'])
      have hL_diff : Lα (xSeq k) - Lα xBar =
          α * (f (xSeq k) - f xBar) + ⟪lam, g (xSeq k) - g xBar⟫_ℝ := by
        dsimp [Lα, genLagrangian_apply]; rw [inner_sub_right]; ring
      have hfg : -(2 / t k ^ 2) * ⟪lam, g (xSeq k) - g xBar⟫_ℝ ≤
          -(2 / t k ^ 2) * (Lα (xSeq k) - Lα xBar) + 2 * α * (1 / ((k : ℝ) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_lt k).le hα)
          (by positivity : 0 ≤ 2 / t k ^ 2)
        have h2 : 2 / t k ^ 2 * (α * ((1 / ((k : ℝ) + 1)) * t k ^ 2)) =
            2 * α * (1 / ((k : ℝ) + 1)) := by field_simp [(ht_pos k).ne']
        rw [hL_diff]; linarith
      rw [show -2 * ⟪lam, v k⟫_ℝ / t k = -(2 / t k ^ 2) * ⟪lam, g (xSeq k) - g xBar⟫_ℝ -
          2 * ⟪lam, r k⟫_ℝ by rw [hinner_vk]; field_simp [(ht_pos k).ne']; ring,
        show -((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (Lα (xSeq k) - Lα xBar) =
          -(2 / t k ^ 2) * (Lα (xSeq k) - Lα xBar) by field_simp [(ht_pos k).ne']]
      dsimp [err]; linarith
    calc Filter.liminf (fun p : ℝ × H₂ ↦ by classical exact if g xBar + p.1 • p.2 ∈ C then
            ((-2 * ⟪lam, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal))
            (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (fderiv ℝ g xBar u))
        ≤ Filter.liminf (fun k ↦ ((-2 * ⟪lam, v k⟫_ℝ / t k : ℝ) : EReal)) atTop := by
          rw [← hcomp]; exact hp.liminf_le_liminf_comp
      _ ≤ Filter.liminf (fun k ↦ ((-((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (Lα (xSeq k) - Lα xBar) +
            err k : ℝ) : EReal)) atTop := Filter.liminf_le_liminf (Eventually.of_forall hcomp_le)
      _ = ((-(fderiv ℝ (fderiv ℝ Lα) xBar u u) : ℝ) : EReal) := hrhs_lim.liminf_eq
  have hle0 : (fderiv ℝ (fderiv ℝ Lα) xBar u u : EReal) +
      secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u) ≤ 0 := calc
    _ ≤ (fderiv ℝ (fderiv ℝ Lα) xBar u u : EReal) +
          ((-(fderiv ℝ (fderiv ℝ Lα) xBar u u) : ℝ) : EReal) := by gcongr
    _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  exact absurd hsuf_u (not_lt_of_ge hle0)

/-- Essential second-order local minimality from quadratic growth under directional MSCQ: if
`xBar` satisfies the quadratic growth condition, `f` is `C¹` at `xBar`, `g` is differentiable at
`xBar`, and directional MSCQ `HasDirMSCQ g C xBar u` holds for every nonzero critical direction
`u ∈ gpCriticalCone f g C xBar \ {0}`, then `xBar` is an essential local minimizer of second
order for `(GP)`. -/
theorem isEssentialLocalMinSecondOrder_of_satisfiesQuadraticGrowthAt
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar : H₁}
    (hgrow : SatisfiesQuadraticGrowthAt f g C xBar) (hf : ContDiffAt ℝ 1 f xBar)
    (hg : DifferentiableAt ℝ g xBar)
    (hmscq : ∀ u ∈ gpCriticalCone f g C xBar \ {0}, HasDirMSCQ g C xBar u) :
    IsEssentialLocalMinSecondOrder f g C xBar := by
  by_contra hnot
  obtain ⟨r_lip, hr_lip, l, hlip⟩ := lipschitzOnWith_ball_of_contDiffAt hf
  rcases hgrow with ⟨hx, ε_g, hε_g, δ_g, hδ_g, hgrow_ball⟩
  obtain ⟨u, xSeq, t, uSeq, hu_crit, ht_pos, ht_lim, hu_lim, huSeq_norm, hx_eq, hf_lt, hg_lt⟩ :=
    exists_seq_critical_of_not_isEssentialLocalMinSecondOrder hx
      (hf.differentiableAt one_ne_zero) hg hnot
  obtain ⟨κ, hκ, _, δ, hδ, ρ, hρ, hbound⟩ := hmscq u hu_crit
  have hinf_ev : ∀ᶠ k in atTop, Metric.infDist (xSeq k) (g ⁻¹' C) <
      ((κ + 1) / ((k : ℝ) + 1)) * (t k) ^ 2 :=
    (eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht_lim hu_lim).mono fun k hk ↦ by
      have hpos_t : 0 < (1 / ((k : ℝ) + 1)) * (t k) ^ 2 := by positivity [ht_pos k]
      calc Metric.infDist (xSeq k) (g ⁻¹' C)
          ≤ κ * Metric.infDist (g (xSeq k)) C := hbound (xSeq k) (by simpa [hx_eq k] using hk)
        _ ≤ κ * ((1 / ((k : ℝ) + 1)) * (t k) ^ 2) := mul_le_mul_of_nonneg_left (hg_lt k).le hκ.le
        _ < (κ + 1) * ((1 / ((k : ℝ) + 1)) * (t k) ^ 2) := mul_lt_mul_of_pos_right
            (lt_add_one κ) hpos_t
        _ = ((κ + 1) / ((k : ℝ) + 1)) * (t k) ^ 2 := by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hinf_ev
  have hx_tend : Tendsto xSeq atTop (𝓝 xBar) := Tendsto.congr (fun k ↦ (hx_eq k).symm)
    (by simpa using tendsto_const_nhds.add (ht_lim.smul hu_lim))
  choose xTilde hxTilde_mem hxTilde_dist using fun k : ℕ ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).mp (hN₁ (k + N₁) (Nat.le_add_left N₁ k))
  let s : ℕ → ℝ := fun k ↦ t (k + N₁)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ ht_pos (k + N₁)
  have hs_lim : Tendsto s atTop (𝓝 0) := ht_lim.comp (tendsto_add_atTop_nat N₁)
  have hdiff_o : Tendsto (fun k ↦ ‖xTilde k - xSeq (k + N₁)‖ / (s k) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) (by simpa [div_eq_mul_inv] using
      (tendsto_inv_nat'.comp (tendsto_add_atTop_nat N₁)).const_mul (κ + 1))
    rw [div_le_iff₀ (sq_pos_of_pos (hs_pos k)), norm_sub_rev, ← dist_eq_norm]
    exact (hxTilde_dist k).le.trans_eq (by dsimp [s]; push_cast; ring)
  have hdiff_t : Tendsto (fun k ↦ ‖xTilde k - xSeq (k + N₁)‖ / s k) atTop (𝓝 0) := by
    rw [show (fun k ↦ ‖xTilde k - xSeq (k + N₁)‖ / s k) = fun k ↦
      (‖xTilde k - xSeq (k + N₁)‖ / (s k) ^ 2) * s k from funext fun k ↦ by
        field_simp [(hs_pos k).ne']]; simpa using hdiff_o.mul hs_lim
  have hxTilde_lim : Tendsto xTilde atTop (𝓝 xBar) := by
    have hdiff_zero : Tendsto (fun k ↦ xTilde k - xSeq (k + N₁)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, show (fun k ↦ ‖xTilde k - xSeq (k + N₁)‖) = fun k ↦
        (‖xTilde k - xSeq (k + N₁)‖ / s k) * s k from funext fun k ↦ by
          field_simp [(hs_pos k).ne']]; simpa using hdiff_t.mul hs_lim
    simpa using (hx_tend.comp (tendsto_add_atTop_nat N₁)).add hdiff_zero
  have hev_balls : ∀ᶠ k in atTop, xSeq (k + N₁) ∈ Metric.ball xBar r_lip ∧
      xTilde k ∈ Metric.ball xBar r_lip ∧ xTilde k ∈ Metric.ball xBar δ_g :=
    ((hx_tend.comp (tendsto_add_atTop_nat N₁)).eventually (Metric.ball_mem_nhds xBar hr_lip)).and
      ((hxTilde_lim.eventually (Metric.ball_mem_nhds xBar hr_lip)).and
        (hxTilde_lim.eventually (Metric.ball_mem_nhds xBar hδ_g)))
  have hratio_lim : Tendsto (fun k ↦ (‖xTilde k - xBar‖ / s k) ^ 2) atTop (𝓝 1) := by
    have hs_norm : ∀ k, ‖xSeq (k + N₁) - xBar‖ = s k := fun k ↦ by
      rw [hx_eq (k + N₁), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos (k + N₁)).le,
        huSeq_norm (k + N₁), mul_one]
    have hratio1 : Tendsto (fun k ↦ ‖xTilde k - xBar‖ / s k) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_t)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiff_t) (fun k ↦ ?_) (fun k ↦ ?_)
      · have htri : s k ≤ ‖xTilde k - xBar‖ + ‖xTilde k - xSeq (k + N₁)‖ := by
          rw [← hs_norm k]; have h := norm_add_le (xSeq (k + N₁) - xTilde k) (xTilde k - xBar)
          rw [sub_add_sub_cancel, norm_sub_rev (xSeq (k + N₁)) (xTilde k)] at h; linarith
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hs_pos k), one_mul]; exact htri
      · have htri : ‖xTilde k - xBar‖ ≤ s k + ‖xTilde k - xSeq (k + N₁)‖ := by
          rw [← hs_norm k]; have h := norm_add_le (xTilde k - xSeq (k + N₁)) (xSeq (k + N₁) - xBar)
          rw [sub_add_sub_cancel] at h; linarith
        rw [← div_self (hs_pos k).ne', ← add_div, div_le_iff₀ (hs_pos k)]
        exact (div_mul_cancel₀ _ (hs_pos k).ne').symm ▸ htri
    simpa using hratio1.pow 2
  have hupper_ev : ∀ᶠ k in atTop, ε_g * (‖xTilde k - xBar‖ / s k) ^ 2 ≤
      (1 : ℝ) / (((k + N₁ : ℕ) : ℝ) + 1) + (l : ℝ) * (‖xTilde k - xSeq (k + N₁)‖ / (s k) ^ 2) := by
    filter_upwards [hev_balls] with k ⟨hxb, hxtb, hxtg⟩
    have hg_lo := hgrow_ball (xTilde k) hxtg (hxTilde_mem k)
    have hlip_neg : f (xTilde k) - f (xSeq (k + N₁)) ≤ (l : ℝ) * ‖xTilde k - xSeq (k + N₁)‖ := by
      have h1 := hlip.dist_le_mul (xSeq (k + N₁)) hxb (xTilde k) hxtb
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1; linarith [(abs_le.mp h1).1]
    have hs2_pos : 0 < (s k) ^ 2 := sq_pos_of_pos (hs_pos k)
    have hdiv := div_le_div_of_nonneg_right (show ε_g * ‖xTilde k - xBar‖ ^ 2 ≤
        (f (xSeq (k + N₁)) - f xBar) + (l : ℝ) * ‖xTilde k - xSeq (k + N₁)‖ by linarith) hs2_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc, ← div_pow] at hdiv
    have hf_div : (f (xSeq (k + N₁)) - f xBar) / (s k) ^ 2 < 1 / (((k + N₁ : ℕ) : ℝ) + 1) := by
      rw [div_lt_iff₀ hs2_pos]; exact hf_lt (k + N₁)
    linarith
  have hle0 : ε_g ≤ 0 := le_of_tendsto_of_tendsto (by simpa using hratio_lim.const_mul ε_g) (by
    simpa using (tendsto_inv_nat'.comp (tendsto_add_atTop_nat N₁)).add (hdiff_o.const_mul (l : ℝ)))
    hupper_ev
  linarith

/-- Quadratic growth from directional proximal multiplier sufficient conditions: if `xBar ∈ g ⁻¹'
C`, `f` and `g` are `C²` at `xBar`, and for every nonzero critical direction `u ∈ gpCriticalCone
f g C xBar \ {0}` there exists a directional proximal multiplier `lam ∈ gpDirProxMultipliers f g
C xBar u` satisfying `0 < fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u +`
`secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u)`, then `xBar` satisfies the
quadratic growth condition `SatisfiesQuadraticGrowthAt f g C xBar`. -/
theorem satisfiesQuadraticGrowthAt_of_gpDirProxMultipliers_sufficient
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} (hx : xBar ∈ g ⁻¹' C)
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hsuf : ∀ u ∈ gpCriticalCone f g C xBar \ {0}, ∃ lam ∈ gpDirProxMultipliers f g C xBar u,
      0 < (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u : EReal) +
        secondSubderiv (charIndicator C) (g xBar) lam (fderiv ℝ g xBar u)) :
    SatisfiesQuadraticGrowthAt f g C xBar :=
  (isEssentialLocalMinSecondOrder_of_second_order_sufficient hx hf hg fun u hu ↦
    let ⟨lam, hlam, hsuf_u⟩ := hsuf u hu; ⟨1, zero_le_one, lam, hlam.2, hsuf_u⟩)
    |>.satisfiesQuadraticGrowthAt

end SufficientAndGrowthBridge

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Active singular (`α = 0`) sufficient-optimality witness on `ℝ`: for `f x = x`, `g x = x ^ 2`,
`C = Set.Iic 0`, and `xBar = 0`, `gpDirMMultipliers f g C 0 (-1) = ∅` (so standard multiplier
conditions with `α = 1` do not apply), yet the generalized Lagrangian condition with `α = 0` and
`lam = 1` proves `IsEssentialLocalMinSecondOrder f g C 0` (and hence
`SatisfiesQuadraticGrowthAt`). -/
theorem singular_essentialLocalMinSecondOrder_sq_witness :
    let f : ℝ → ℝ := id; let g : ℝ → ℝ := fun x ↦ x ^ 2; let C : Set ℝ := Set.Iic (0 : ℝ)
    IsEssentialLocalMinSecondOrder f g C 0 ∧ SatisfiesQuadraticGrowthAt f g C 0 ∧
      (-1 : ℝ) ∈ gpCriticalCone f g C 0 ∧ gpDirMMultipliers f g C 0 (-1) = ∅ := by
  intro f g C
  have hf_c2 : ContDiffAt ℝ 2 f 0 := contDiff_id.contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g 0 := (contDiff_id.pow 2).contDiffAt
  have hgf0 : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa [g] using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
  have hf0 : HasGradientAt f (1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).hasGradientAt
  have hess : IsEssentialLocalMinSecondOrder f g C 0 := by
    refine isEssentialLocalMinSecondOrder_of_second_order_sufficient (by simp [g, C])
      hf_c2 hg_c2 fun u hu ↦ ?_
    have hL : (fun x ↦ genLagrangian f g 0 x (1 : ℝ)) = fun x ↦ x ^ 2 := by ext x; simp [g]
    refine ⟨0, le_rfl, 1, ?_, ?_⟩
    · rw [hL, gradient, (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt :
        HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0).fderiv, map_zero]
    · have hfg : fderiv ℝ (fun x : ℝ ↦ x ^ 2) = fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ :=
        funext fun x ↦ by
          have h1 := (hasDerivAt_pow 2 x).hasFDerivAt.fderiv; ext; rw [h1]; simp [mul_comm]
      have hfd2 : HasFDerivAt (fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ)
          (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).const_mul 2).smul_const (ContinuousLinearMap.id ℝ ℝ)
      have hD2 : fderiv ℝ (fderiv ℝ (fun x : ℝ ↦ x ^ 2)) 0 u u = 2 * u ^ 2 := by
        rw [hfg, hfd2.fderiv]; simp; ring
      have hsub_ge : (0 : EReal) ≤ secondSubderiv (charIndicator C) (g 0) (1 : ℝ)
          (fderiv ℝ g 0 u) := by
        rw [show g 0 = 0 by simp [g], hgf0.fderiv, zero_apply,
          secondSubderiv_charIndicator_eq_liminf (Set.mem_Iic.mpr le_rfl)]
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [tendsto_fst (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))]
          with p (hp_pos : 0 < p.1)
        classical simp only [Set.mem_Iic, smul_eq_mul, zero_add]
        by_cases hmem : p.1 * p.2 ≤ 0
        · have hp2_le : p.2 ≤ 0 := nonpos_of_mul_nonpos_right hmem hp_pos
          simp only [hmem, ↓reduceIte, EReal.coe_nonneg, RCLike.inner_apply, conj_trivial]
          exact div_nonneg (by nlinarith) hp_pos.le
        · simp [hmem]
      rw [hL, hD2]; have hu2 : 0 < 2 * u ^ 2 := mul_pos two_pos (sq_pos_iff.mpr hu.2)
      have hlt0 : (0 : EReal) < ((2 * u ^ 2 : ℝ) : EReal) + (0 : EReal) := by
        rw [add_zero]; exact EReal.coe_lt_coe_iff.mpr hu2
      exact hlt0.trans_le (add_le_add_right hsub_ge ((2 * u ^ 2 : ℝ) : EReal))
  refine ⟨hess, hess.satisfiesQuadraticGrowthAt, (mem_gpCriticalCone_iff_of_hasGradientAt hf0
    hgf0).mpr ⟨zero_mem_posTangentConeAt_of_mem (by simp [g, C]), by simp⟩,
    Set.eq_empty_of_forall_notMem fun lam hlam ↦ ?_⟩
  simp only [mem_gpDirMMultipliers_iff_of_differentiableAt (hf_c2.differentiableAt (by norm_num))
    (hg_c2.differentiableAt (by norm_num)), hf0.gradient, hgf0.fderiv, map_zero] at hlam
  have h1 : (1 : ℝ) = 0 := by simpa using hlam.2
  exact one_ne_zero h1

/-- Quadratic growth without essential local minimality when directional MSCQ fails on `ℝ`:
for `f x = x`, `g x = x ^ 4`, `C = Set.Iic 0`, and `xBar = 0`, `g ⁻¹' C = {0}` so
`SatisfiesQuadraticGrowthAt f g C 0` holds, yet `IsEssentialLocalMinSecondOrder f g C 0` fails. -/
theorem quadraticGrowth_not_essentialLocalMin_pow_four_witness :
    let f : ℝ → ℝ := id; let g : ℝ → ℝ := fun x ↦ x ^ 4; let C : Set ℝ := Set.Iic (0 : ℝ)
    SatisfiesQuadraticGrowthAt f g C 0 ∧ ¬ IsEssentialLocalMinSecondOrder f g C 0 := by
  intro f g C
  refine ⟨⟨by simp [g, C], 1, one_pos, 1, one_pos, fun x _ hxC ↦ ?_⟩, ?_⟩
  · have h2 : (x ^ 2) ^ 2 ≤ 0 := (show (x ^ 2) ^ 2 = x ^ 4 by ring).trans_le hxC
    have hx0 : x = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
    subst hx0; simp [f]
  · rintro ⟨_, ε, hε, δ, hδ, hball⟩
    let t : ℝ := min (δ / 2) (Real.sqrt (ε / 2))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (half_pos hε))
    have h1 := hball (-t) (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hinf_eq : Metric.infDist (g (-t)) C = t ^ 4 := by
      have hg_eq : g (-t) = t ^ 4 := by dsimp [g]; ring
      refine le_antisymm ?_ ((Metric.le_infDist ⟨0, Set.mem_Iic.mpr le_rfl⟩).mpr fun y hy ↦ ?_)
      · rw [hg_eq]; exact (Metric.infDist_le_dist_of_mem (x := t ^ 4)
          (Set.mem_Iic.mpr (le_rfl : (0 : ℝ) ≤ 0))).trans_eq
          (by rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)])
      · have hy0 : y ≤ 0 := hy
        rw [dist_eq_norm, Real.norm_eq_abs, hg_eq, abs_of_pos (by linarith [pow_pos ht_pos 4])]
        linarith
    rw [sub_zero, norm_neg, Real.norm_of_nonneg ht_pos.le, hinf_eq,
      max_eq_right (by dsimp [f]; linarith [pow_nonneg ht_pos.le 4])] at h1
    have ht2 : t ^ 2 ≤ ε / 2 := (sq_le_sq' (by linarith [Real.sqrt_nonneg (ε / 2)])
      (min_le_right (δ / 2) _)).trans_eq (Real.sq_sqrt (half_pos hε).le)
    have ht4 : t ^ 4 ≤ (ε / 2) * t ^ 2 :=
      (show t ^ 4 = t ^ 2 * t ^ 2 by ring) ▸ mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
    nlinarith [sq_pos_of_pos ht_pos]

/-- Positive 2D curvature witness on `EuclideanSpace ℝ (Fin 2)` with `C = parabolaEpiSet` and
`f x = x 1 - (1 / 2) * x 0 ^ 2`: even though `D²f(0)(e₀, e₀) = -1 < 0`, boundary curvature
stabilizes `0` into an essential local minimizer of second order (`IsEssentialLocalMinSecondOrder`
and `SatisfiesQuadraticGrowthAt`), and directional nondegeneracy yields
unique directional multipliers `{-e₁}` with `supportFun (innerₗ _) T² (-e₁) = -2 ≤ -1`. -/
theorem parabolaEpiSet_optimality_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 - (1 / 2 : ℝ) * x 0 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    e₀ ∈ gpCriticalCone f g parabolaEpiSet 0 \ {0} ∧
      gpDirSMultipliers f g parabolaEpiSet 0 e₀ = {-e₁} ∧
      gpDirMMultipliers f g parabolaEpiSet 0 e₀ = {-e₁} ∧
      supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (secondOrderTangentSet parabolaEpiSet (g 0) (fderiv ℝ g 0 e₀)) (-e₁) ≤
        (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (-e₁))) 0 e₀ e₀ : EReal) ∧
      IsEssentialLocalMinSecondOrder f g parabolaEpiSet 0 ∧
      SatisfiesQuadraticGrowthAt f g parabolaEpiSet 0 := by
  intro e₀ e₁ f g
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_c2 : ContDiffAt ℝ 2 f 0 :=
    (p1.contDiff.sub ((p0.contDiff.pow 2).const_smul (1 / 2 : ℝ))).contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g 0 := contDiff_id.contDiffAt
  have hf_grad0 : HasGradientAt f e₁ 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp0_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * x 0 ^ 2)
        (0 : _ →L[ℝ] ℝ) 0 := ((by simpa [p0] using
          (p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2 : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0).const_smul
          (1 / 2 : ℝ)).congr_fderiv (by simp)
    refine (p1.hasFDerivAt.sub hp0_sq).congr_fderiv ?_
    ext v; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp [p1]
  have hg_fd0 : HasFDerivAt g (ContinuousLinearMap.id ℝ _) 0 := hasFDerivAt_id 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g ⁻¹' parabolaEpiSet := by
    simp [g, mem_parabolaEpiSet_iff]
  have htan_y1 : ∀ u ∈ posTangentConeAt parabolaEpiSet 0, 0 ≤ u 1 := fun u hu ↦ by
    obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu
    exact le_of_tendsto_of_tendsto
      (by simpa using ht0.mul (((p0.continuous.tendsto u).comp hw_tend).pow 2))
      ((p1.continuous.tendsto u).comp hw_tend) (Eventually.of_forall fun k ↦ by
        have hk := mem_parabolaEpiSet_iff.mp (hmem k)
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul, mul_pow] at hk
        dsimp [p0, p1]; nlinarith [ht_pos k])
  have he₀_crit : e₀ ∈ gpCriticalCone f g parabolaEpiSet 0 \ {0} :=
    ⟨(mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0).mpr
      ⟨mem_posTangentConeAt_of_mem_secondOrderTangentSet
        two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet,
        by simp [e₀, e₁, EuclideanSpace.inner_single_left]⟩, by simp [e₀]⟩
  have hneg_e₁_prox : -e₁ ∈ innerProximalNormalCone parabolaEpiSet 0 :=
    ⟨h0_mem, 1, zero_lt_one, fun y hy ↦ by
      have hy' : y 0 ^ 2 ≤ y 1 := mem_parabolaEpiSet_iff.mp hy
      have hin : ⟪-e₁, y - 0⟫_ℝ = -y 1 := by
        rw [sub_zero, inner_neg_left, EuclideanSpace.inner_single_left]; simp
      linarith [sq_nonneg (y 0), sq_nonneg ‖y - 0‖]⟩
  have hclosed_parab : IsClosed parabolaEpiSet := by
    rw [show parabolaEpiSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 ^ 2 - u 1 ≤ 0} by
      ext u; simp [mem_parabolaEpiSet_iff]]
    exact isClosed_le ((p0.continuous.pow 2).sub p1.continuous) continuous_const
  have hgrad_L : gradient (fun x ↦ lagrangian f g x (-e₁)) 0 = 0 := by
    rw [gradient_lagrangian_eq (hf_c2.differentiableAt (by norm_num))
      (hg_c2.differentiableAt (by norm_num)), hf_grad0.gradient, hg_fd0.fderiv,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, add_neg_cancel]
  have hsuf_all : ∀ u ∈ gpCriticalCone f g parabolaEpiSet 0 \ {0},
      ∃ lam ∈ gpDirProxMultipliers f g parabolaEpiSet 0 u,
        0 < (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) 0 u u : EReal) +
          secondSubderiv (charIndicator parabolaEpiSet) (g 0) lam (fderiv ℝ g 0 u) := by
    intro u ⟨hu_crit, hu_ne⟩
    rw [mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0,
      ContinuousLinearMap.id_apply] at hu_crit
    have hu1 : u 1 = 0 := le_antisymm
      (by simpa [e₁, EuclideanSpace.inner_single_left] using hu_crit.2) (htan_y1 u hu_crit.1)
    have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu_ne (by ext i; fin_cases i <;> [exact h0; exact hu1])
    have horth : ⟪-e₁, fderiv ℝ g 0 u⟫_ℝ = 0 := by
      rw [hg_fd0.fderiv, ContinuousLinearMap.id_apply, inner_neg_left,
        EuclideanSpace.inner_single_left]; simp [hu1]
    refine ⟨-e₁, ⟨innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone
      (hg_fd0.fderiv ▸ hu_crit.1) ⟨hneg_e₁_prox, horth⟩, hgrad_L⟩, ?_⟩
    have hL_eq : (fun x ↦ lagrangian f g x (-e₁)) = fun x ↦ -(1 / 2 : ℝ) * x 0 ^ 2 := by
      ext x; simp only [lagrangian_apply, f, g, id_eq, inner_neg_left,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, e₁]; ring
    have hD2_L : fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (-e₁))) 0 u u = -(u 0) ^ 2 := by
      rw [hL_eq]
      have hfd1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * x 0 ^ 2) =
          fun x ↦ ((-p0) x) • p0 := funext fun x ↦ ((
            (by simpa [p0, smul_smul, mul_comm] using (p0.hasFDerivAt (x := x)).pow 2 :
              HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * x 0) • p0)
                x).const_smul (-(1 / 2 : ℝ))).congr_fderiv (by ext w; simp [p0, smul_smul]) :
            HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * z 0 ^ 2)
              (((-p0) x) • p0) x).fderiv
      rw [hfd1, (((-p0).hasFDerivAt (x := 0)).smul_const p0).fderiv]
      simp [p0]; ring
    have hsub_ge : ((2 * (u 0) ^ 2 : ℝ) : EReal) ≤
        secondSubderiv (charIndicator parabolaEpiSet) (g 0) (-e₁) (fderiv ℝ g 0 u) := by
      have htend : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ((2 * (p.2 0) ^ 2 : ℝ) : EReal))
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 ((2 * (u 0) ^ 2 : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        simpa [p0] using tendsto_const_nhds.mul (((p0.continuous.tendsto u).comp tendsto_snd).pow 2)
      rw [show g 0 = 0 by rfl, hg_fd0.fderiv, ContinuousLinearMap.id_apply,
        secondSubderiv_charIndicator_eq_liminf (show (0 : EuclideanSpace ℝ (Fin 2)) ∈
          parabolaEpiSet from h0_mem), ← htend.liminf_eq]
      refine Filter.liminf_le_liminf ?_
      filter_upwards [tendsto_fst (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))]
        with p (hp_pos : 0 < p.1)
      classical by_cases hmem : 0 + p.1 • p.2 ∈ parabolaEpiSet
      · simp only [hmem, ↓reduceIte, EReal.coe_le_coe_iff]
        rw [mem_parabolaEpiSet_iff, zero_add] at hmem
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow] at hmem
        have hdiv : 2 * (p.2 0) ^ 2 ≤ 2 * p.2 1 / p.1 := by rw [le_div_iff₀ hp_pos]; nlinarith
        have hin : -2 * ⟪-e₁, p.2⟫_ℝ / p.1 = 2 * p.2 1 / p.1 := by
          rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
        linarith
      · simp only [hmem, ↓reduceIte, le_top]
    rw [hD2_L]; have hu0_sq : 0 < u 0 ^ 2 := sq_pos_iff.mpr hu0_ne
    have hlt0 : (0 : EReal) < ((-(u 0) ^ 2 : ℝ) : EReal) + ((2 * (u 0) ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
    exact hlt0.trans_le (add_le_add_right hsub_ge _)
  have hess := isEssentialLocalMinSecondOrder_of_second_order_sufficient h0_mem hf_c2 hg_c2
    fun u hu ↦ let ⟨lam, hlam, hs⟩ := hsuf_all u hu; ⟨1, zero_le_one, lam, hlam.2, hs⟩
  have hgrow := satisfiesQuadraticGrowthAt_of_gpDirProxMultipliers_sufficient h0_mem hf_c2 hg_c2
    hsuf_all
  obtain ⟨lam₀, hS_sing, hM_sing, hsup_le, _⟩ := unique_gpDirSMultipliers_second_order_necessary
    hclosed_parab h0_mem hess.isLocalMinOn hf_c2 hg_c2 he₀_crit.1
    fun yStar _ hadj ↦ by simpa [hg_fd0.fderiv, ContinuousLinearMap.adjoint_id] using hadj
  have hlam₀_eq : lam₀ = -e₁ := by
    have hmem_S : -e₁ ∈ gpDirSMultipliers f g parabolaEpiSet 0 e₀ := by
      refine gpDirProxMultipliers_subset_gpDirSMultipliers f g parabolaEpiSet 0 e₀
        ⟨innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone
          (hg_fd0.fderiv ▸ he₀_crit.1.1) ⟨hneg_e₁_prox, ?_⟩, hgrad_L⟩
      change ⟪-e₁, fderiv ℝ g 0 e₀⟫_ℝ = 0
      rw [hg_fd0.fderiv, ContinuousLinearMap.id_apply, inner_neg_left,
        EuclideanSpace.inner_single_left]; simp [e₀]
    rw [hS_sing, Set.mem_singleton_iff] at hmem_S; exact hmem_S.symm
  rw [hlam₀_eq] at hS_sing hM_sing hsup_le
  exact ⟨he₀_crit, hS_sing, hM_sing, hsup_le, hess, hgrow⟩

end Witnesses

end Papers.arxiv_2203_10015
