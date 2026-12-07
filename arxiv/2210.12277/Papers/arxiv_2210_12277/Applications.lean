module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Assumptions
public import Papers.arxiv_2210_12277.ProximalDistance
public import Papers.arxiv_2210_12277.StochasticProcess
public import Papers.arxiv_2210_12277.Convergence
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Statistical Applications, Woodbury Proximal Updates, and Joint Non-Vacuity (`arXiv:2210.12277v4`)

Constraint sets, closed-form projections, indicator proximal equivalence, Woodbury linear and
damped-logistic Hessian updates, Huber and matrix regression models, and a joint non-vacuity
witness instantiating all standing hypotheses of Theorems 1, 2, and 3 for
*The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».convexProj_closedBall_one`, `Papers.«arxiv-2210.12277».indicatorEReal`,
  `Papers.«arxiv-2210.12277».proximalMap_indicatorEReal_eq_convexProj`,
  `Papers.«arxiv-2210.12277».sparsityConstraint`,
  `Papers.«arxiv-2210.12277».not_convex_sparsityConstraint`,
  `Papers.«arxiv-2210.12277».lowRankConstraint`,
  `Papers.«arxiv-2210.12277».not_convex_lowRankConstraint`: unit-ball projection, indicator
  proximal equivalence (`main.tex:407`), and non-convexity of sparsity/low-rank constraints.
* `Papers.«arxiv-2210.12277».linRegLoss`, `Papers.«arxiv-2210.12277».linRegGrad`,
  `Papers.«arxiv-2210.12277».linRegProxUpdate_eq_implicit`,
  `Papers.«arxiv-2210.12277».linRegProxUpdate_eq_woodbury`: linear regression loss, gradient,
  smoothness, and Woodbury mini-batch proximal update (`\eqref{prox_update_lin}`).
* `Papers.«arxiv-2210.12277».logisticRegLoss`, `Papers.«arxiv-2210.12277».logisticRegGrad`,
  `Papers.«arxiv-2210.12277».woodbury_logistic_hessian_inv`: logistic regression loss, gradient,
  `(1 / 4) * ‖x‖ ^ 2`-smoothness, and Woodbury damped Hessian inversion.
* `Papers.«arxiv-2210.12277».huberDeriv_eq_min_abs_mul_sign`,
  `Papers.«arxiv-2210.12277».huberRegLoss`, `Papers.«arxiv-2210.12277».huberRegGrad`:
  Huber derivative sign identity and Huber regression convexity and smoothness.
* `Papers.«arxiv-2210.12277».trace_transpose_mul_eq_sum`,
  `Papers.«arxiv-2210.12277».matrixRegLoss`, `Papers.«arxiv-2210.12277».matrixRegGrad`:
  Frobenius trace identity and matrix regression convexity and smoothness.
* `Papers.«arxiv-2210.12277».exists_joint_nonvacuity_witness`: explicit non-degenerate unit-ball
  constrained two-component quadratic problem on `ℕ → Bool` simultaneously satisfying all
  standing assumptions of Theorems 1, 2, and 3.

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):
lines 339–340, 395, 404–407, 432–434 (constraints/indicator), `\eqref{prox_update_lin}` at
lines 344–352 & 942–973 (linear regression), lines 355–370 & 978–1047 (logistic regression),
lines 412–427 & 1052–1079 (Huber regression), and lines 430–435 (matrix regression).
Standing domain parameters: `0 < b`, `0 < ρ`, `∀ i, 0 < w i`, `0 ≤ δ`, `1 ≤ s < p`, and
`1 ≤ r < min p q`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_12277

/-! ### Shared calculus and convexity helpers -/

private lemma convex_comb_sq_le {a b r₁ r₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
  have hid : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
    calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
        = (a + b) * (a * r₁ ^ 2 + b * r₂ ^ 2) - (a * r₁ + b * r₂) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (r₁ - r₂) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r₁ - r₂))]

private lemma sub_inner_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x θ₁ θ₂ : E) (y a b : ℝ) (hab : a + b = 1) :
    y - ⟪x, a • θ₁ + b • θ₂⟫ = a * (y - ⟪x, θ₁⟫) + b * (y - ⟪x, θ₂⟫) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc y - (a * ⟪x, θ₁⟫ + b * ⟪x, θ₂⟫)
      = (a + b) * y - (a * ⟪x, θ₁⟫ + b * ⟪x, θ₂⟫) := by rw [hab, one_mul]
    _ = a * (y - ⟪x, θ₁⟫) + b * (y - ⟪x, θ₂⟫) := by ring

private lemma hasFDerivAt_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (y : ℝ) (θ : E) : HasFDerivAt (fun z : E ↦ y - ⟪x, z⟫) (-innerSL ℝ x) θ := by
  have h : HasFDerivAt (fun z : E ↦ y + -⟪x, z⟫) (0 + -innerSL ℝ x) θ :=
    (hasFDerivAt_const y θ).add (innerSL ℝ x).hasFDerivAt.neg
  simpa [sub_eq_add_neg] using h

private lemma convexOn_sq_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (y : ℝ) : ConvexOn ℝ Set.univ (fun θ : E ↦ (y - ⟪x, θ⟫) ^ 2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [sub_inner_convex_comb x θ₁ θ₂ y a b hab]
  exact convex_comb_sq_le ha hb hab

private lemma hasFDerivAt_sq_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (y : ℝ) (θ : E) :
    HasFDerivAt (fun z : E ↦ (y - ⟪x, z⟫) ^ 2) (innerSL ℝ (-(2 * (y - ⟪x, θ⟫)) • x)) θ := by
  have hd_1d : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (y - ⟪x, θ⟫)) (y - ⟪x, θ⟫) := by
    have hmul := (hasDerivAt_id (y - ⟪x, θ⟫)).mul (hasDerivAt_id (y - ⟪x, θ⟫))
    convert hmul using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have hd_sq : HasFDerivAt (fun z : E ↦ (y - ⟪x, z⟫) ^ 2)
      ((2 * (y - ⟪x, θ⟫)) • (-innerSL ℝ x)) θ := by
    simpa [Function.comp_def] using hd_1d.comp_hasFDerivAt θ (hasFDerivAt_sub_inner x y θ)
  refine hd_sq.congr_fderiv ?_
  ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-! ### 1. Constraint sets, Euclidean projections, and indicator proximal equivalence -/

section ConstraintsAndProjections

open PaperLib

/-- **Unit ball Euclidean projection (`main.tex:339–340`)**: projection onto `Metric.closedBall 0 1`
in any real Hilbert space equals `θ` when `‖θ‖ ≤ 1` and `‖θ‖⁻¹ • θ` otherwise. -/
theorem convexProj_closedBall_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (θ : E) :
    Optimization.convexProj (Metric.closedBall (0 : E) 1) θ =
      if ‖θ‖ ≤ 1 then θ else ‖θ‖⁻¹ • θ := by
  have hne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hproj :
      TauCeti.projClosedBall 0 1 θ = Optimization.convexProj (Metric.closedBall (0 : E) 1) θ :=
    (Optimization.eq_convexProj_iff_inner_le_zero hne Metric.isClosed_closedBall
      (convex_closedBall 0 1)).mpr
      ⟨TauCeti.mem_closedBall_projClosedBall zero_le_one θ,
        fun y hy ↦ TauCeti.inner_sub_projClosedBall_nonpos 0 1 θ hy⟩
  rw [← hproj, TauCeti.projClosedBall_def]; simp only [sub_zero, zero_add, one_div]

/-- Extended-real convex indicator `q_C(θ) = 0` for `θ ∈ C` and `⊤` for `θ ∉ C` (`main.tex:407`). -/
noncomputable def indicatorEReal {E : Type*} (C : Set E) (θ : E) : EReal := by
  classical exact if θ ∈ C then (0 : EReal) else ⊤

/-- Definitional formula for `indicatorEReal`. -/
theorem indicatorEReal_def {E : Type*} (C : Set E) (θ : E) :
    indicatorEReal C θ = @ite EReal (θ ∈ C) (Classical.propDecidable _) (0 : EReal) ⊤ := (rfl)

/-- On `C`, `indicatorEReal C` evaluates to `0`. -/
@[simp, grind =] theorem indicatorEReal_of_mem {E : Type*} {C : Set E} {θ : E} (hθ : θ ∈ C) :
    indicatorEReal C θ = 0 := by rw [indicatorEReal_def]; simp [hθ]

/-- Outside `C`, `indicatorEReal C` evaluates to `⊤`. -/
@[simp, grind =] theorem indicatorEReal_of_notMem {E : Type*} {C : Set E} {θ : E} (hθ : θ ∉ C) :
    indicatorEReal C θ = ⊤ := by rw [indicatorEReal_def]; simp [hθ]

private lemma isProper_indicatorEReal {E : Type*} {C : Set E} (hCne : C.Nonempty) :
    TauCeti.IsProper (indicatorEReal C) := by
  classical
  have heq : indicatorEReal C = fun x ↦ if x ∈ C then ((0 : ℝ) : EReal) else ⊤ := by
    ext x; by_cases hx : x ∈ C <;> simp [hx]
  rw [heq]; exact TauCeti.isProper_ite hCne (fun _ : E ↦ (0 : ℝ))

private lemma convex_epigraph_indicatorEReal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hCconv : Convex ℝ C) : Convex ℝ {p : E × ℝ | indicatorEReal C p.1 ≤ p.2} := by
  classical
  have heq : indicatorEReal C = fun x ↦ if x ∈ C then ((0 : ℝ) : EReal) else ⊤ := by
    ext x; by_cases hx : x ∈ C <;> simp [hx]
  rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const 0 hCconv)

private lemma lowerSemicontinuous_indicatorEReal {E : Type*} [TopologicalSpace E] {C : Set E}
    (hCcl : IsClosed C) : LowerSemicontinuous (indicatorEReal C) := by
  intro x a ha
  by_cases ha0 : a < 0
  · refine Filter.Eventually.of_forall fun y ↦ ?_; change a < indicatorEReal C y
    by_cases hy : y ∈ C
    · rw [indicatorEReal_of_mem hy]; exact ha0
    · rw [indicatorEReal_of_notMem hy]; exact lt_of_lt_of_le ha0 le_top
  · push Not at ha0
    have hx_not : x ∉ C := fun hx ↦ not_lt_of_ge ha0 (by simpa [hx] using ha)
    filter_upwards [hCcl.isOpen_compl.mem_nhds hx_not] with y hy
    change a < indicatorEReal C y; rw [indicatorEReal_of_notMem hy]
    exact lt_top_iff_ne_top.mpr fun hat ↦ not_top_lt (hat ▸ ha)

/-- **Indicator proximal equivalence (`main.tex:407`: `Prox_{α_k q_C}(·) = P_C(·)`)**: for `0 < α`
and a nonempty closed convex set `C` in a Hilbert space, the proximal map of `indicatorEReal C`
with step `Real.toNNReal α` equals `Optimization.convexProj C`. -/
theorem proximalMap_indicatorEReal_eq_convexProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {α : ℝ} (hα : 0 < α) (y : E) :
    TauCeti.proximalMap (indicatorEReal C) (Real.toNNReal α) y = Optimization.convexProj C y := by
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hα
  have hCh : NormedSpace.IsChebyshev C :=
    Optimization.isChebyshev_of_convex_isClosed_nonempty hCne hCcl hCconv
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_indicatorEReal hCne)
      (convex_epigraph_indicatorEReal hCconv) (lowerSemicontinuous_indicatorEReal hCcl) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z; rw [indicatorEReal_of_mem (Optimization.convexProj_mem hCne hCcl hCconv y), zero_add]
  by_cases hz : z ∈ C
  · rw [indicatorEReal_of_mem hz, zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, EReal.coe_le_coe_iff, dist_eq_norm,
      dist_eq_norm]
    have hle : ‖y - Optimization.convexProj C y‖ ≤ ‖y - z‖ := by
      rw [Optimization.convexProj_eq_chebyshevProj hCh y]
      exact NormedSpace.norm_sub_chebyshevProj_le hCh y hz
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      (mul_pos two_pos (NNReal.coe_pos.mpr hτ)).le
  · rw [indicatorEReal_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- Exact `ℓ₀` sparsity constraint `C_s = {θ ∈ ℝ^p : ‖θ‖₀ ≤ s}` (`main.tex:339`). -/
def sparsityConstraint (p s : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {θ | (Finset.univ.filter fun j ↦ θ.ofLp j ≠ 0).card ≤ s}

/-- Definitional formula for `sparsityConstraint`. -/
theorem sparsityConstraint_def (p s : ℕ) :
    sparsityConstraint p s = {θ | (Finset.univ.filter fun j ↦ θ.ofLp j ≠ 0).card ≤ s} := (rfl)

/-- Membership characterization for `sparsityConstraint`. -/
@[simp, grind =] theorem mem_sparsityConstraint_iff {p s : ℕ} {θ : EuclideanSpace ℝ (Fin p)} :
    θ ∈ sparsityConstraint p s ↔ (Finset.univ.filter fun j ↦ θ.ofLp j ≠ 0).card ≤ s := (Iff.rfl)

/-- **Non-convexity of the exact sparsity constraint (`main.tex:340, 395`)**: for `1 ≤ s < p`,
`sparsityConstraint p s` is not convex. -/
theorem not_convex_sparsityConstraint {p s : ℕ} (hs : 1 ≤ s) (hsp : s < p) :
    ¬ Convex ℝ (sparsityConstraint p s) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ if j.1 < s then (1 : ℝ) else 0
  let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ if j.1 = s then (1 : ℝ) else 0
  have hx : x ∈ sparsityConstraint p s := by
    rw [mem_sparsityConstraint_iff]
    have hsub : (Finset.univ.filter fun j : Fin p ↦ x.ofLp j ≠ 0) ⊆
        Finset.univ.filter fun j : Fin p ↦ j.1 < s := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj ⊢; exact hj
    have hcard : (Finset.univ.filter fun j : Fin p ↦ j.1 < s).card ≤ (Finset.range s).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.card_range] at hcard; exact (Finset.card_le_card hsub).trans hcard
  have hy : y ∈ sparsityConstraint p s := by
    rw [mem_sparsityConstraint_iff]
    have hsub : (Finset.univ.filter fun j : Fin p ↦ y.ofLp j ≠ 0) ⊆
        ({⟨s, hsp⟩} : Finset (Fin p)) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not, Finset.mem_singleton] at hj ⊢
      exact Fin.ext hj
    exact (Finset.card_le_card hsub).trans ((Finset.card_singleton _).le.trans hs)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ sparsityConstraint p s :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  rw [mem_sparsityConstraint_iff] at hmid
  let embed : Fin (s + 1) → Fin p := fun k ↦ ⟨k.1, by omega⟩
  have hsub_mid : (Finset.univ.image embed) ⊆
      Finset.univ.filter fun j : Fin p ↦ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y).ofLp j ≠ 0 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change (1 / 2 : ℝ) * (if k.1 < s then (1 : ℝ) else 0) +
      (1 / 2 : ℝ) * (if k.1 = s then (1 : ℝ) else 0) ≠ 0
    by_cases hks : k.1 < s
    · simp only [hks, ↓reduceIte, Nat.ne_of_lt hks]; norm_num
    · have hkeq : k.1 = s := by omega
      simp only [↓reduceIte, hkeq]; norm_num
  have hcard_img : (Finset.univ.image embed).card = s + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hle : s + 1 ≤ s := hcard_img ▸ (Finset.card_le_card hsub_mid).trans hmid
  omega

/-- Exact low-rank matrix constraint `C_r = {Θ ∈ ℝ^{p × q} : rank(Θ) ≤ r}` (`main.tex:432`). -/
def lowRankConstraint (p q r : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) := {Θ | Θ.rank ≤ r}

/-- Definitional formula for `lowRankConstraint`. -/
theorem lowRankConstraint_def (p q r : ℕ) : lowRankConstraint p q r = {Θ | Θ.rank ≤ r} := (rfl)

/-- Membership characterization for `lowRankConstraint`. -/
@[simp, grind =] theorem mem_lowRankConstraint_iff {p q r : ℕ} {Θ : Matrix (Fin p) (Fin q) ℝ} :
    Θ ∈ lowRankConstraint p q r ↔ Θ.rank ≤ r := (Iff.rfl)

/-- **Non-convexity of the low-rank constraint (`main.tex:432`)**: for `1 ≤ r < min p q`,
`lowRankConstraint p q r` is not convex. -/
theorem not_convex_lowRankConstraint {p q r : ℕ} (hr : 1 ≤ r) (hrmin : r < min p q) :
    ¬ Convex ℝ (lowRankConstraint p q r) := by
  have hrp : r < p := (lt_min_iff.mp hrmin).1
  have hrq : r < q := (lt_min_iff.mp hrmin).2
  intro hconv
  let A : Matrix (Fin p) (Fin q) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∧ i.1 < r then (1 : ℝ) else 0
  let B : Matrix (Fin p) (Fin q) ℝ :=
    Matrix.of fun i j ↦ if i.1 = r ∧ j.1 = r then (1 : ℝ) else 0
  have hA : A ∈ lowRankConstraint p q r := by
    rw [mem_lowRankConstraint_iff]
    have hsupp : Function.support A.row ⊆ Finset.univ.filter fun i : Fin p ↦ i.1 < r := by
      intro i hi; rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge; apply hi; ext j
      simp only [Matrix.row_apply, A, Matrix.of_apply, Pi.zero_apply, ite_eq_right_iff]
      exact fun ⟨_, hlt⟩ ↦ False.elim (hge hlt)
    have hcard : (Finset.univ.filter fun i : Fin p ↦ i.1 < r).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.card_range] at hcard
    exact (Matrix.rank_le_card_of_support_subset A _ hsupp).trans hcard
  have hB : B ∈ lowRankConstraint p q r := by
    rw [mem_lowRankConstraint_iff]
    have hsupp : Function.support B.row ⊆ ({⟨r, hrp⟩} : Finset (Fin p)) := by
      intro i hi; rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hne; apply hi; ext j
      simp [Matrix.row_apply, B, show i.1 ≠ r from fun heq ↦ hne (Fin.ext heq)]
    exact (Matrix.rank_le_card_of_support_subset B _ hsupp).trans
      ((Finset.card_singleton _).le.trans hr)
  let M : Matrix (Fin p) (Fin q) ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hM : M ∈ lowRankConstraint p q r :=
    hconv hA hB (by norm_num) (by norm_num) (by norm_num)
  rw [mem_lowRankConstraint_iff] at hM
  let L : Matrix (Fin (r + 1)) (Fin p) ℝ := Matrix.of fun k i ↦ if k.1 = i.1 then 1 else 0
  let R : Matrix (Fin q) (Fin (r + 1)) ℝ := Matrix.of fun j k ↦ if j.1 = k.1 then 1 else 0
  have hLMR : L * M * R = (1 / 2 : ℝ) • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
    ext k₁ k₂; have hk₁ : k₁.1 < p := by omega
    have hk₂ : k₂.1 < q := by omega
    have hLM : ∀ j : Fin q, (L * M) k₁ j =
        (1 / 2 : ℝ) * (if k₁.1 = j.1 ∧ k₁.1 < r then 1 else 0) +
          (1 / 2 : ℝ) * (if k₁.1 = r ∧ j.1 = r then 1 else 0) := by
      intro j; simp only [Matrix.mul_apply, L, M, A, B, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨k₁.1, hk₁⟩]
      · simp
      · intro i _ hi; simp [show k₁.1 ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨k₂.1, hk₂⟩]
    · rw [hLM]; simp only [R, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases heq : k₁ = k₂
      · subst heq; simp only [↓reduceIte]; have hlt : k₁.1 < r + 1 := k₁.2
        by_cases hkr : k₁.1 < r
        · simp [hkr, Nat.ne_of_lt hkr]
        · have hkeq : k₁.1 = r := by omega
          simp [hkeq]
      · simp only [heq, ↓reduceIte]; have hne : k₁.1 ≠ k₂.1 := fun h ↦ heq (Fin.ext h)
        by_cases hkr : k₁.1 < r
        · simp [hne, hkr, Nat.ne_of_lt hkr]
        · have hkeq : k₁.1 = r := by have := k₁.2; omega
          have hk₂ne : k₂.1 ≠ r := fun h2 ↦ hne (hkeq.trans h2.symm); simp [hkeq, hk₂ne]
    · intro j _ hj; simp [R, show j.1 ≠ k₂.1 from fun h ↦ hj (Fin.ext h)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hhalf_ne : (1 / 2 : ℝ) ∈ nonZeroDivisors ℝ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hrank_eq : (L * M * R).rank = r + 1 := by
    rw [hLMR, Matrix.rank_smul_of_mem_nonZeroDivisors _ hhalf_ne, Matrix.rank_one, Fintype.card_fin]
  have hrank_le : (L * M * R).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)
  omega

end ConstraintsAndProjections

/-! ### 2. Constrained linear regression and Woodbury proximal update (`\eqref{prox_update_lin}`) -/

section LinearRegression

open scoped Matrix

/-- Quadratic linear regression component loss `(1 / 2) * (y - ⟪x, θ⟫)^2` (`main.tex:946`). -/
noncomputable def linRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := (1 / 2 : ℝ) * (y - ⟪x, θ⟫) ^ 2

/-- Definitional formula for `linRegLoss`. -/
theorem linRegLoss_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : linRegLoss x y θ = (1 / 2 : ℝ) * (y - ⟪x, θ⟫) ^ 2 := (rfl)

/-- Evaluation formula for `linRegLoss`. -/
@[simp, grind =] theorem linRegLoss_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : linRegLoss x y θ = (1 / 2 : ℝ) * (y - ⟪x, θ⟫) ^ 2 := (rfl)

/-- Gradient `-(y - ⟪x, θ⟫) • x` of `linRegLoss x y` (`main.tex:952`). -/
noncomputable def linRegGrad {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := -(y - ⟪x, θ⟫) • x

/-- Definitional formula for `linRegGrad`. -/
theorem linRegGrad_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : linRegGrad x y θ = -(y - ⟪x, θ⟫) • x := (rfl)

/-- Evaluation formula for `linRegGrad`. -/
@[simp, grind =] theorem linRegGrad_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : linRegGrad x y θ = -(y - ⟪x, θ⟫) • x := (rfl)

/-- Global convexity of `linRegLoss x y` on `Set.univ`. -/
theorem convexOn_linRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    ConvexOn ℝ Set.univ (linRegLoss x y) :=
  (convexOn_sq_sub_inner x y).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Fréchet differentiability of `linRegLoss x y` with gradient `linRegGrad x y θ`
(`main.tex:952`). -/
theorem hasFDerivAt_linRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (linRegLoss x y) (innerSL ℝ (linRegGrad x y θ)) θ := by
  refine ((hasFDerivAt_sq_sub_inner x y θ).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, linRegGrad_apply, real_inner_smul_left,
    smul_eq_mul]; ring

/-- `‖x‖ ^ 2`-Lipschitz gradient property of `linRegLoss x y`. -/
theorem hasLipschitzGrad_linRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    TauCeti.HasLipschitzGrad (‖x‖ ^ 2) (linRegLoss x y) (linRegGrad x y) := by
  refine ⟨sq_nonneg _, hasFDerivAt_linRegLoss x y, fun θ₁ θ₂ ↦ ?_⟩
  have hdiff : linRegGrad x y θ₁ - linRegGrad x y θ₂ = ⟪x, θ₁ - θ₂⟫ • x := by
    simp only [linRegGrad_apply, inner_sub_right, ← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc |⟪x, θ₁ - θ₂⟫| * ‖x‖
      ≤ (‖x‖ * ‖θ₁ - θ₂‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x (θ₁ - θ₂)) (norm_nonneg x)
    _ = ‖x‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring

/-- **Closed-form mini-batch linear proximal update (`\eqref{prox_update_lin}`, part (a),
`main.tex:347, 964–969`)**: for `0 < b` and `0 < ρ`,
`θNext := ((b * ρ) • 1 + Xᵀ * X)⁻¹ *ᵥ ((b * ρ) • pPrev + Xᵀ *ᵥ y)` solves the implicit
linear proximal stationarity equation `θNext = pPrev - (b * ρ)⁻¹ • (Xᵀ *ᵥ (X *ᵥ θNext - y))`. -/
theorem linRegProxUpdate_eq_implicit {b p : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix (Fin b) (Fin p) ℝ) (y : Fin b → ℝ) (pPrev : Fin p → ℝ) :
    let θNext : Fin p → ℝ :=
      (((b : ℝ) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X)⁻¹ *ᵥ
        (((b : ℝ) * ρ) • pPrev + Xᵀ *ᵥ y)
    θNext = pPrev - ((b : ℝ) * ρ)⁻¹ • (Xᵀ *ᵥ (X *ᵥ θNext - y)) := by
  intro θNext
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hbr : 0 < (b : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hb) hρ
  set A : Matrix (Fin p) (Fin p) ℝ := ((b : ℝ) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X
  have hP : (((b : ℝ) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    (Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul hbr
  have hA : A.PosDef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.add_div_smul_conjTranspose_mul_self (d := (1 : ℝ)) (μ := (1 : ℝ))
        zero_lt_one zero_le_one X
  have hA_mul : A *ᵥ θNext = ((b : ℝ) * ρ) • pPrev + Xᵀ *ᵥ y := by
    dsimp only [θNext]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hexp : ((b : ℝ) * ρ) • θNext + Xᵀ *ᵥ (X *ᵥ θNext) = ((b : ℝ) * ρ) • pPrev + Xᵀ *ᵥ y := by
    simpa [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using
      hA_mul
  have hsub : ((b : ℝ) * ρ) • θNext = ((b : ℝ) * ρ) • pPrev - Xᵀ *ᵥ (X *ᵥ θNext - y) := by
    rw [Matrix.mulVec_sub]; ext j; have hj := congrFun hexp j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
  have hinv := congrArg (((b : ℝ) * ρ)⁻¹ • ·) hsub
  rw [inv_smul_smul₀ hbr.ne', smul_sub, inv_smul_smul₀ hbr.ne'] at hinv; exact hinv

/-- **Woodbury reduced-dimension mini-batch linear proximal update (`\eqref{prox_update_lin}`,
part (b), `main.tex:347–349, 969–971`)**:
`((b * ρ) • I_p + Xᵀ * X)⁻¹ *ᵥ ((b * ρ) • pPrev + Xᵀ *ᵥ y) =
(I_p - Xᵀ * ((b * ρ) • I_b + X * Xᵀ)⁻¹ * X) *ᵥ (pPrev + (b * ρ)⁻¹ • (Xᵀ *ᵥ y))`. -/
theorem linRegProxUpdate_eq_woodbury {b p : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix (Fin b) (Fin p) ℝ) (y : Fin b → ℝ) (pPrev : Fin p → ℝ) :
    (((b : ℝ) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X)⁻¹ *ᵥ
        (((b : ℝ) * ρ) • pPrev + Xᵀ *ᵥ y) =
      ((1 : Matrix (Fin p) (Fin p) ℝ) -
          Xᵀ * (((b : ℝ) * ρ) • (1 : Matrix (Fin b) (Fin b) ℝ) + X * Xᵀ)⁻¹ * X) *ᵥ
        (pPrev + ((b : ℝ) * ρ)⁻¹ • (Xᵀ *ᵥ y)) := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hbr : 0 < (b : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hb) hρ
  set c : ℝ := (b : ℝ) * ρ
  set C : Matrix (Fin b) (Fin b) ℝ := c • (1 : Matrix (Fin b) (Fin b) ℝ) + X * Xᵀ
  have hPb : (c • (1 : Matrix (Fin b) (Fin b) ℝ)).PosDef :=
    (Matrix.PosDef.one (n := Fin b) (R := ℝ)).smul hbr
  have hC : C.PosDef := by
    simpa [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPb.add_div_smul_self_mul_conjTranspose (d := (1 : ℝ)) (μ := (1 : ℝ))
        zero_lt_one zero_le_one X
  have hC_expand : c • C⁻¹ + X * Xᵀ * C⁻¹ = 1 := by
    simpa [C, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hinv_mat :
      (c • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X)⁻¹ =
        c⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) - Xᵀ * C⁻¹ * X) := by
    apply Matrix.inv_eq_right_inv
    have hsubX : X - X * Xᵀ * C⁻¹ * X = (c • C⁻¹) * X := by
      have hsub1 : (1 : Matrix (Fin b) (Fin b) ℝ) - X * Xᵀ * C⁻¹ = c • C⁻¹ := by
        rw [← hC_expand]; exact add_sub_cancel_right _ _
      rw [← hsub1, Matrix.sub_mul, Matrix.one_mul]
    have hfacX : Xᵀ * X - Xᵀ * X * (Xᵀ * C⁻¹ * X) = Xᵀ * (X - X * Xᵀ * C⁻¹ * X) := by
      calc Xᵀ * X - Xᵀ * X * (Xᵀ * C⁻¹ * X)
          = Xᵀ * X - Xᵀ * (X * Xᵀ * C⁻¹ * X) := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * (X - X * Xᵀ * C⁻¹ * X) := (Matrix.mul_sub _ _ _).symm
    calc (c • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X) *
            (c⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) - Xᵀ * C⁻¹ * X))
        = (c * c⁻¹) • ((1 : Matrix (Fin p) (Fin p) ℝ) - Xᵀ * C⁻¹ * X) +
            c⁻¹ • (Xᵀ * (X - X * Xᵀ * C⁻¹ * X)) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_smul,
            Matrix.mul_sub, Matrix.mul_one, hfacX]
      _ = 1 := by
          rw [mul_inv_cancel₀ hbr.ne', one_smul, hsubX, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, inv_mul_cancel₀ hbr.ne', one_smul, Matrix.mul_assoc, sub_add_cancel]
  rw [hinv_mat, Matrix.smul_mulVec]
  have hvec : c • pPrev + Xᵀ *ᵥ y = c • (pPrev + c⁻¹ • (Xᵀ *ᵥ y)) := by
    rw [smul_add, smul_inv_smul₀ hbr.ne']
  rw [hvec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hbr.ne', one_smul]

end LinearRegression

/-! ### 3. Constrained logistic regression and Woodbury damped Hessian (`main.tex:355–370`) -/

section LogisticRegression

open scoped Matrix

/-- Logistic regression component loss `log(1 + exp ⟪x, θ⟫) - y * ⟪x, θ⟫` (`main.tex:981`). -/
noncomputable def logisticRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := Real.log (1 + Real.exp ⟪x, θ⟫) - y * ⟪x, θ⟫

/-- Definitional formula for `logisticRegLoss`. -/
theorem logisticRegLoss_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    logisticRegLoss x y θ = Real.log (1 + Real.exp ⟪x, θ⟫) - y * ⟪x, θ⟫ := (rfl)

/-- Evaluation formula for `logisticRegLoss`. -/
@[simp, grind =] theorem logisticRegLoss_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    logisticRegLoss x y θ = Real.log (1 + Real.exp ⟪x, θ⟫) - y * ⟪x, θ⟫ := (rfl)

/-- Gradient `(Real.sigmoid ⟪x, θ⟫ - y) • x` of `logisticRegLoss x y` (`main.tex:1008`). -/
noncomputable def logisticRegGrad {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := (Real.sigmoid ⟪x, θ⟫ - y) • x

/-- Definitional formula for `logisticRegGrad`. -/
theorem logisticRegGrad_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    logisticRegGrad x y θ = (Real.sigmoid ⟪x, θ⟫ - y) • x := (rfl)

/-- Evaluation formula for `logisticRegGrad`. -/
@[simp, grind =] theorem logisticRegGrad_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    logisticRegGrad x y θ = (Real.sigmoid ⟪x, θ⟫ - y) • x := (rfl)

private lemma hasDerivAt_logistic1D (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s) - y * s) (Real.sigmoid t - y) t :=
  (Real.hasDerivAt_log_one_add_exp t).sub (by simpa using (hasDerivAt_id t).const_mul y)

private lemma convexOn_logistic1D (y : ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ Real.log (1 + Real.exp s) - y * s) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_logistic1D y t).differentiableAt) ?_
  rw [show deriv (fun s : ℝ ↦ Real.log (1 + Real.exp s) - y * s) =
      fun t ↦ Real.sigmoid t - y from funext fun t ↦ (hasDerivAt_logistic1D y t).deriv]
  exact fun _ _ h ↦ sub_le_sub_right (Real.sigmoid_le h) y

/-- Global convexity of `logisticRegLoss x y` on `Set.univ`. -/
theorem convexOn_logisticRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    ConvexOn ℝ Set.univ (logisticRegLoss x y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [logisticRegLoss_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
  simpa only [smul_eq_mul] using
    (convexOn_logistic1D y).2 (mem_univ ⟪x, θ₁⟫) (mem_univ ⟪x, θ₂⟫) ha hb hab

/-- Fréchet differentiability of `logisticRegLoss x y` with gradient `logisticRegGrad x y θ`
(`main.tex:1008`). -/
theorem hasFDerivAt_logisticRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (logisticRegLoss x y) (innerSL ℝ (logisticRegGrad x y θ)) θ := by
  have hd_comp := (hasDerivAt_logistic1D y ⟪x, θ⟫).comp_hasFDerivAt θ (innerSL ℝ x).hasFDerivAt
  refine hd_comp.congr_fderiv ?_; ext v; simp [logisticRegGrad_apply]

/-- `(1 / 4) * ‖x‖ ^ 2`-Lipschitz gradient property of `logisticRegLoss x y`. -/
theorem hasLipschitzGrad_logisticRegLoss {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ‖x‖ ^ 2)
      (logisticRegLoss x y) (logisticRegGrad x y) := by
  refine ⟨by positivity, hasFDerivAt_logisticRegLoss x y, fun θ₁ θ₂ ↦ ?_⟩
  have hdiff : logisticRegGrad x y θ₁ - logisticRegGrad x y θ₂ =
      (Real.sigmoid ⟪x, θ₁⟫ - Real.sigmoid ⟪x, θ₂⟫) • x := by
    rw [logisticRegGrad_apply, logisticRegGrad_apply, ← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have habs_sig : ∀ a b : ℝ, |Real.sigmoid a - Real.sigmoid b| ≤ (1 / 4 : ℝ) * |a - b| := by
    intro a b
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm a b, abs_sub_comm (Real.sigmoid a) (Real.sigmoid b)]
      exact this b a (le_of_not_ge hab)
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
      (fun z ↦ Real.sigmoid z * (1 - Real.sigmoid z)) hlt
      (fun z _ ↦ (Real.hasDerivAt_sigmoid z).continuousAt.continuousWithinAt)
      (fun z _ ↦ Real.hasDerivAt_sigmoid z)
    have h0 : 0 < Real.sigmoid c := Real.sigmoid_pos c
    have h1 : Real.sigmoid c < 1 := Real.sigmoid_lt_one c
    have hderiv_nonneg : 0 ≤ Real.sigmoid c * (1 - Real.sigmoid c) := by nlinarith
    have hderiv_le : Real.sigmoid c * (1 - Real.sigmoid c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.sigmoid c - 1 / 2)]
    have hdiff : Real.sigmoid b - Real.sigmoid a =
        (Real.sigmoid c * (1 - Real.sigmoid c)) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm, hdiff, abs_mul, abs_of_nonneg hderiv_nonneg, abs_sub_comm b a]
    exact mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)
  have hsig : |Real.sigmoid ⟪x, θ₁⟫ - Real.sigmoid ⟪x, θ₂⟫| ≤
      (1 / 4 : ℝ) * (‖x‖ * ‖θ₁ - θ₂‖) := by
    calc |Real.sigmoid ⟪x, θ₁⟫ - Real.sigmoid ⟪x, θ₂⟫|
        ≤ (1 / 4 : ℝ) * |⟪x, θ₁⟫ - ⟪x, θ₂⟫| := habs_sig _ _
      _ = (1 / 4 : ℝ) * |⟪x, θ₁ - θ₂⟫| := by rw [← inner_sub_right]
      _ ≤ (1 / 4 : ℝ) * (‖x‖ * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (θ₁ - θ₂)) (by norm_num)
  calc |Real.sigmoid ⟪x, θ₁⟫ - Real.sigmoid ⟪x, θ₂⟫| * ‖x‖
      ≤ ((1 / 4 : ℝ) * (‖x‖ * ‖θ₁ - θ₂‖)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hsig (norm_nonneg x)
    _ = ((1 / 4 : ℝ) * ‖x‖ ^ 2) * ‖θ₁ - θ₂‖ := by ring

/-- **Woodbury damped logistic Hessian identity (`main.tex:368, 1044–1046`)**: for `0 < ρ`,
`0 < b`, `X : Matrix (Fin b) (Fin p) ℝ`, and positive diagonal weights `w : Fin b → ℝ`
(`∀ i, 0 < w i`, `W := Matrix.diagonal w`),
`(ρ • I_p + b⁻¹ • (Xᵀ * W * X))⁻¹ =
ρ⁻¹ • I_p - ρ⁻¹ • (Xᵀ * ((b * ρ) • I_b + W * X * Xᵀ)⁻¹ * W * X)`. -/
theorem woodbury_logistic_hessian_inv {b p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
    (X : Matrix (Fin b) (Fin p) ℝ) {w : Fin b → ℝ} (hw : ∀ i : Fin b, 0 < w i) :
    (ρ • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (b : ℝ)⁻¹ • (Xᵀ * Matrix.diagonal w * X))⁻¹ =
      ρ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) -
        ρ⁻¹ • (Xᵀ * (((b : ℝ) * ρ) • (1 : Matrix (Fin b) (Fin b) ℝ) +
          Matrix.diagonal w * X * Xᵀ)⁻¹ * Matrix.diagonal w * X) := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbr : (0 : ℝ) < (b : ℝ) * ρ := mul_pos hb_pos hρ
  let s : Fin b → ℝ := fun i ↦ Real.sqrt (w i)
  let D : Matrix (Fin b) (Fin b) ℝ := Matrix.diagonal s
  let Dinv : Matrix (Fin b) (Fin b) ℝ := Matrix.diagonal (fun i ↦ (s i)⁻¹)
  have hs_pos : ∀ i : Fin b, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hw i)
  have hDD : D * D = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hw i).le
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one (α := ℝ) (n := Fin b) using 2
    ext i; exact mul_inv_cancel₀ (hs_pos i).ne'
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one (α := ℝ) (n := Fin b) using 2
    ext i; exact inv_mul_cancel₀ (hs_pos i).ne'
  set U : Matrix (Fin b) (Fin p) ℝ := D * X
  set M : Matrix (Fin b) (Fin b) ℝ := ((b : ℝ) * ρ) • (1 : Matrix (Fin b) (Fin b) ℝ) + U * Uᵀ
  have hPb : (((b : ℝ) * ρ) • (1 : Matrix (Fin b) (Fin b) ℝ)).PosDef :=
    (Matrix.PosDef.one (n := Fin b) (R := ℝ)).smul hbr
  have hM : M.PosDef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPb.add_div_smul_self_mul_conjTranspose (d := (1 : ℝ)) (μ := (1 : ℝ))
        zero_lt_one zero_le_one U
  set C : Matrix (Fin b) (Fin b) ℝ :=
    ((b : ℝ) * ρ) • (1 : Matrix (Fin b) (Fin b) ℝ) + Matrix.diagonal w * X * Xᵀ
  have hC_conj : C = D * M * Dinv := by
    have hDT : Dᵀ = D := Matrix.diagonal_transpose s
    have hUUT : U * Uᵀ = D * X * Xᵀ * D := by
      simp only [U, Matrix.transpose_mul, hDT, Matrix.mul_assoc]
    symm
    calc D * M * Dinv
        = ((b : ℝ) * ρ) • (D * Dinv) + (D * D) * X * Xᵀ * (D * Dinv) := by
          simp only [M, hUUT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = C := by rw [hDD, hDDinv, Matrix.mul_one]
  have hC_unit : IsUnit C := by
    have hD_unit : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
    have hDinv_unit : IsUnit Dinv := ⟨⟨Dinv, D, hDinvD, hDDinv⟩, rfl⟩
    rw [hC_conj]; exact (hD_unit.mul hM.isUnit).mul hDinv_unit
  set W : Matrix (Fin b) (Fin b) ℝ := Matrix.diagonal w
  have hC_expand : ((b : ℝ) * ρ) • C⁻¹ + W * X * Xᵀ * C⁻¹ = 1 := by
    simpa [C, W, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC_unit)
  apply Matrix.inv_eq_right_inv
  have hsubW : W * X - W * X * Xᵀ * C⁻¹ * W * X = ((b : ℝ) * ρ) • C⁻¹ * W * X := by
    have hsub1 : (1 : Matrix (Fin b) (Fin b) ℝ) - W * X * Xᵀ * C⁻¹ = ((b : ℝ) * ρ) • C⁻¹ := by
      rw [← hC_expand]; exact add_sub_cancel_right _ _
    calc W * X - W * X * Xᵀ * C⁻¹ * W * X
        = ((1 : Matrix (Fin b) (Fin b) ℝ) - W * X * Xᵀ * C⁻¹) * (W * X) := by
          rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = ((b : ℝ) * ρ) • C⁻¹ * W * X := by rw [hsub1]; simp only [Matrix.mul_assoc]
  have hfacW :
      Xᵀ * W * X - Xᵀ * W * X * (Xᵀ * C⁻¹ * W * X) =
        Xᵀ * (W * X - W * X * Xᵀ * C⁻¹ * W * X) := by
    calc Xᵀ * W * X - Xᵀ * W * X * (Xᵀ * C⁻¹ * W * X)
        = Xᵀ * (W * X) - Xᵀ * (W * X * Xᵀ * C⁻¹ * W * X) := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * (W * X - W * X * Xᵀ * C⁻¹ * W * X) := (Matrix.mul_sub _ _ _).symm
  have hpullW :
      Xᵀ * (((b : ℝ) * ρ) • C⁻¹ * W * X) = ((b : ℝ) * ρ) • (Xᵀ * C⁻¹ * W * X) := by
    calc Xᵀ * (((b : ℝ) * ρ) • C⁻¹ * W * X)
        = Xᵀ * (((b : ℝ) * ρ) • (C⁻¹ * W * X)) := by simp only [Matrix.smul_mul]
      _ = ((b : ℝ) * ρ) • (Xᵀ * C⁻¹ * W * X) := by
          rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have hscalar : ((b : ℝ)⁻¹ * ρ⁻¹) * ((b : ℝ) * ρ) = 1 := by field_simp [hb_pos.ne', hρ.ne']
  calc (ρ • (1 : Matrix (Fin p) (Fin p) ℝ) + (b : ℝ)⁻¹ • (Xᵀ * W * X)) *
          (ρ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - ρ⁻¹ • (Xᵀ * C⁻¹ * W * X))
      = (ρ * ρ⁻¹) • ((1 : Matrix (Fin p) (Fin p) ℝ) - Xᵀ * C⁻¹ * W * X) +
          ((b : ℝ)⁻¹ * ρ⁻¹) • (Xᵀ * (W * X - W * X * Xᵀ * C⁻¹ * W * X)) := by
        rw [← smul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.mul_one, hfacW]
    _ = 1 := by
        rw [mul_inv_cancel₀ hρ.ne', one_smul, hsubW, hpullW, smul_smul, hscalar, one_smul,
          sub_add_cancel]

end LogisticRegression

/-! ### 4. Constrained Huber regression (`main.tex:412–427, 1052–1079`) -/

section HuberRegression

/-- **Huber derivative sign identity (`main.tex:1079`)**: for `0 ≤ δ`,
`Optimization.huberDeriv δ a = min |a| δ * Real.sign a`. -/
theorem huberDeriv_eq_min_abs_mul_sign {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    Optimization.huberDeriv δ a = min |a| δ * Real.sign a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, mul_neg_one, abs_of_neg hneg]
    rcases le_total (-a) δ with hle | hge
    · rw [min_eq_left hle, Optimization.huberDeriv_of_abs_le (by rw [abs_of_neg hneg]; exact hle),
        neg_neg]
    · rw [min_eq_right hge, Optimization.huberDeriv_of_le_neg hδ (by linarith)]
  · simp [hδ]
  · rw [Real.sign_of_pos hpos, mul_one, abs_of_pos hpos]
    rcases le_total a δ with hle | hge
    · rw [min_eq_left hle, Optimization.huberDeriv_of_abs_le (by rw [abs_of_pos hpos]; exact hle)]
    · rw [min_eq_right hge, Optimization.huberDeriv_of_le hδ hge]

/-- Huber regression component loss `L_δ(y - ⟪x, θ⟫)` (`main.tex:417`). -/
noncomputable def huberRegLoss {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := Optimization.huber δ (y - ⟪x, θ⟫)

/-- Definitional formula for `huberRegLoss`. -/
theorem huberRegLoss_def {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    huberRegLoss δ x y θ = Optimization.huber δ (y - ⟪x, θ⟫) := (rfl)

/-- Evaluation formula for `huberRegLoss`. -/
@[simp, grind =] theorem huberRegLoss_apply {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    huberRegLoss δ x y θ = Optimization.huber δ (y - ⟪x, θ⟫) := (rfl)

/-- Gradient `-(Optimization.huberDeriv δ (y - ⟪x, θ⟫)) • x` of `huberRegLoss δ x y`
(`main.tex:1060`). -/
noncomputable def huberRegGrad {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  -(Optimization.huberDeriv δ (y - ⟪x, θ⟫)) • x

/-- Definitional formula for `huberRegGrad`. -/
theorem huberRegGrad_def {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    huberRegGrad δ x y θ = -(Optimization.huberDeriv δ (y - ⟪x, θ⟫)) • x := (rfl)

/-- Evaluation formula for `huberRegGrad`. -/
@[simp, grind =] theorem huberRegGrad_apply {p : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    huberRegGrad δ x y θ = -(Optimization.huberDeriv δ (y - ⟪x, θ⟫)) • x := (rfl)

/-- Global convexity of `huberRegLoss δ x y` on `Set.univ` for `0 ≤ δ` (`main.tex:1057`). -/
theorem convexOn_huberRegLoss {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin p))
    (y : ℝ) : ConvexOn ℝ Set.univ (huberRegLoss δ x y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [huberRegLoss_apply, smul_eq_mul]; rw [sub_inner_convex_comb x θ₁ θ₂ y a b hab]
  simpa only [smul_eq_mul] using
    (Optimization.convexOn_huber hδ).2 (mem_univ (y - ⟪x, θ₁⟫)) (mem_univ (y - ⟪x, θ₂⟫)) ha hb hab

/-- Fréchet differentiability of `huberRegLoss δ x y` with gradient `huberRegGrad δ x y θ`
for `0 ≤ δ` (`main.tex:1060`). -/
theorem hasFDerivAt_huberRegLoss {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin p))
    (y : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (huberRegLoss δ x y) (innerSL ℝ (huberRegGrad δ x y θ)) θ := by
  have hd_comp := (Optimization.hasDerivAt_huber hδ (y - ⟪x, θ⟫)).comp_hasFDerivAt θ
    (hasFDerivAt_sub_inner x y θ)
  refine hd_comp.congr_fderiv ?_
  ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply, huberRegGrad_apply,
    real_inner_smul_left, smul_eq_mul]; ring

/-- `‖x‖ ^ 2`-Lipschitz gradient property of `huberRegLoss δ x y` for `0 ≤ δ`. -/
theorem hasLipschitzGrad_huberRegLoss {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin p))
    (y : ℝ) : TauCeti.HasLipschitzGrad (‖x‖ ^ 2) (huberRegLoss δ x y) (huberRegGrad δ x y) := by
  refine ⟨sq_nonneg _, hasFDerivAt_huberRegLoss hδ x y, fun θ₁ θ₂ ↦ ?_⟩
  have hdiff : huberRegGrad δ x y θ₁ - huberRegGrad δ x y θ₂ =
      (-(Optimization.huberDeriv δ (y - ⟪x, θ₁⟫) -
          Optimization.huberDeriv δ (y - ⟪x, θ₂⟫))) • x := by
    simp only [huberRegGrad_apply, ← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg]
  have hlip1 := (Optimization.hasLipschitzGrad_huber hδ).lipschitz (y - ⟪x, θ₁⟫) (y - ⟪x, θ₂⟫)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hlip1
  have hres : |(y - ⟪x, θ₁⟫) - (y - ⟪x, θ₂⟫)| ≤ ‖x‖ * ‖θ₁ - θ₂‖ := by
    have heq : (y - ⟪x, θ₁⟫) - (y - ⟪x, θ₂⟫) = ⟪x, θ₂ - θ₁⟫ := by rw [inner_sub_right]; ring
    rw [heq, norm_sub_rev θ₁ θ₂]; exact abs_real_inner_le_norm x (θ₂ - θ₁)
  calc |Optimization.huberDeriv δ (y - ⟪x, θ₁⟫) - Optimization.huberDeriv δ (y - ⟪x, θ₂⟫)| * ‖x‖
      ≤ (‖x‖ * ‖θ₁ - θ₂‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hlip1.trans hres) (norm_nonneg x)
    _ = ‖x‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring

end HuberRegression

/-! ### 5. Constrained matrix regression (`main.tex:430–435`) -/

section MatrixRegression

open scoped Matrix.Norms.Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- **Frobenius inner product trace identity (`main.tex:430`)**:
`Matrix.trace (Matrix.transpose X * Θ) = ∑ i, ∑ j, X i j * Θ i j`. -/
theorem trace_transpose_mul_eq_sum {p q : ℕ} (X Θ : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.trace (Matrix.transpose X * Θ) = ∑ i : Fin p, ∑ j : Fin q, X i j * Θ i j := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Matrix regression quadratic component loss `(y - Matrix.trace (Matrix.transpose X * Θ)) ^ 2`
(`main.tex:430`). -/
noncomputable def matrixRegLoss {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) : ℝ := (y - Matrix.trace (Matrix.transpose X * Θ)) ^ 2

/-- Definitional formula for `matrixRegLoss`. -/
theorem matrixRegLoss_def {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) :
    matrixRegLoss X y Θ = (y - Matrix.trace (Matrix.transpose X * Θ)) ^ 2 := (rfl)

/-- Evaluation formula for `matrixRegLoss`. -/
@[simp, grind =] theorem matrixRegLoss_apply {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) :
    matrixRegLoss X y Θ = (y - Matrix.trace (Matrix.transpose X * Θ)) ^ 2 := (rfl)

/-- Frobenius gradient `-(2 * (y - Matrix.trace (Matrix.transpose X * Θ))) • X` of
`matrixRegLoss X y`. -/
noncomputable def matrixRegGrad {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  -(2 * (y - Matrix.trace (Matrix.transpose X * Θ))) • X

/-- Definitional formula for `matrixRegGrad`. -/
theorem matrixRegGrad_def {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) :
    matrixRegGrad X y Θ = -(2 * (y - Matrix.trace (Matrix.transpose X * Θ))) • X := (rfl)

/-- Evaluation formula for `matrixRegGrad`. -/
@[simp, grind =] theorem matrixRegGrad_apply {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) :
    matrixRegGrad X y Θ = -(2 * (y - Matrix.trace (Matrix.transpose X * Θ))) • X := (rfl)

/-- Continuous linear functional `Z ↦ Matrix.trace (Matrix.transpose A * Z)` on Frobenius-normed
matrices. -/
noncomputable def frobeniusLinear {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ Matrix.trace (Matrix.transpose A * Z)
      map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r Z ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }

/-- Evaluation formula for `frobeniusLinear`. -/
@[simp, grind =] theorem frobeniusLinear_apply {p q : ℕ} (A Z : Matrix (Fin p) (Fin q) ℝ) :
    frobeniusLinear A Z = Matrix.trace (Matrix.transpose A * Z) := (rfl)

private lemma trace_transpose_mul_eq_frobenius_inner {p q : ℕ}
    (X Θ : Matrix (Fin p) (Fin q) ℝ) : Matrix.trace (Matrix.transpose X * Θ) = ⟪X, Θ⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Global convexity of `matrixRegLoss X y` on `Set.univ`. -/
theorem convexOn_matrixRegLoss {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ) :
    ConvexOn ℝ Set.univ (matrixRegLoss X y) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [matrixRegLoss_apply, smul_eq_mul]
  have hlin : y - Matrix.trace (Matrix.transpose X * (a • Θ₁ + b • Θ₂)) =
      a * (y - Matrix.trace (Matrix.transpose X * Θ₁)) +
        b * (y - Matrix.trace (Matrix.transpose X * Θ₂)) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    calc y - (a * Matrix.trace (Matrix.transpose X * Θ₁) +
            b * Matrix.trace (Matrix.transpose X * Θ₂))
        = (a + b) * y - (a * Matrix.trace (Matrix.transpose X * Θ₁) +
            b * Matrix.trace (Matrix.transpose X * Θ₂)) := by rw [hab, one_mul]
      _ = a * (y - Matrix.trace (Matrix.transpose X * Θ₁)) +
            b * (y - Matrix.trace (Matrix.transpose X * Θ₂)) := by ring
  rw [hlin]; exact convex_comb_sq_le ha hb hab

/-- Fréchet differentiability of `matrixRegLoss X y` with Frobenius gradient
`matrixRegGrad X y Θ`. -/
theorem hasFDerivAt_matrixRegLoss {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ : Matrix (Fin p) (Fin q) ℝ) :
    HasFDerivAt (matrixRegLoss X y) (frobeniusLinear (matrixRegGrad X y Θ)) Θ := by
  have hd_aff : HasFDerivAt (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ y - frobeniusLinear X Z)
      (-frobeniusLinear X) Θ := by
    have h : HasFDerivAt (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ y + -frobeniusLinear X Z)
        (0 + -frobeniusLinear X) Θ :=
      (hasFDerivAt_const y Θ).add (frobeniusLinear X).hasFDerivAt.neg
    simpa [sub_eq_add_neg] using h
  have hd_1d : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (y - frobeniusLinear X Θ))
      (y - frobeniusLinear X Θ) := by
    have hmul := (hasDerivAt_id (y - frobeniusLinear X Θ)).mul
      (hasDerivAt_id (y - frobeniusLinear X Θ))
    convert hmul using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  refine (hd_1d.comp_hasFDerivAt Θ hd_aff).congr_fderiv ?_
  ext Z
  change (2 * (y - frobeniusLinear X Θ)) * (-frobeniusLinear X Z) =
    frobeniusLinear (matrixRegGrad X y Θ) Z
  simp only [frobeniusLinear_apply, matrixRegGrad_apply, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- `2 * ‖X‖ ^ 2`-Lipschitz gradient bound for `matrixRegGrad X y` in the Frobenius norm. -/
theorem lipschitz_matrixRegGrad {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (y : ℝ)
    (Θ₁ Θ₂ : Matrix (Fin p) (Fin q) ℝ) :
    ‖matrixRegGrad X y Θ₁ - matrixRegGrad X y Θ₂‖ ≤ (2 * ‖X‖ ^ 2) * ‖Θ₁ - Θ₂‖ := by
  have hdiff : matrixRegGrad X y Θ₁ - matrixRegGrad X y Θ₂ =
      (2 * Matrix.trace (Matrix.transpose X * (Θ₁ - Θ₂))) • X := by
    simp only [matrixRegGrad_apply, Matrix.mul_sub, Matrix.trace_sub, ← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    trace_transpose_mul_eq_frobenius_inner]
  calc 2 * |⟪X, Θ₁ - Θ₂⟫| * ‖X‖
      ≤ 2 * (‖X‖ * ‖Θ₁ - Θ₂‖) * ‖X‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X (Θ₁ - Θ₂)) (by norm_num))
          (norm_nonneg X)
    _ = 2 * ‖X‖ ^ 2 * ‖Θ₁ - Θ₂‖ := by ring

end MatrixRegression

/-! ### 6. Concrete joint non-vacuity witness for Theorems 1, 2, and 3 -/

section JointNonVacuityWitness

open PaperLib

private lemma quad1D_props (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) ∧
    (∀ x : ℝ, HasFDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) (innerSL ℝ (x - c)) x) ∧
    TauCeti.HasLipschitzGrad 1
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) (fun x : ℝ ↦ x - c) ∧
    StrongConvexOn Set.univ 1 (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) := by
  have hd : ∀ x : ℝ, HasFDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d)
      (innerSL ℝ (x - c)) x := by
    intro x
    have h1 : HasDerivAt (fun θ : ℝ ↦ (θ - c) ^ 2) (2 * (x - c)) x := by
      have hmul := ((hasDerivAt_id x).sub_const c).mul ((hasDerivAt_id x).sub_const c)
      convert hmul using 1
      · ext θ; simp [sq]
      · simp only [id_eq]; ring
    have h2 : HasDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) (x - c) x := by
      convert (h1.const_mul (1 / 2 : ℝ)).add_const d using 1; ring
    refine h2.hasFDerivAt.congr_fderiv ?_; ext; simp [mul_comm]
  have hsc : StrongConvexOn Set.univ 1 (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - c) ^ 2 + d) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    rw [hlin]
    have hid : a * ((1 / 2 : ℝ) * (x - c) ^ 2 + d) + b * ((1 / 2 : ℝ) * (y - c) ^ 2 + d) -
        ((1 / 2 : ℝ) * (a * (x - c) + b * (y - c)) ^ 2 + d) =
        (1 / 2 : ℝ) * (a * b) * (x - y) ^ 2 := by
      calc a * ((1 / 2 : ℝ) * (x - c) ^ 2 + d) + b * ((1 / 2 : ℝ) * (y - c) ^ 2 + d) -
            ((1 / 2 : ℝ) * (a * (x - c) + b * (y - c)) ^ 2 + d)
          = (a + b) * (a * ((1 / 2 : ℝ) * (x - c) ^ 2 + d) +
              b * ((1 / 2 : ℝ) * (y - c) ^ 2 + d)) -
              ((1 / 2 : ℝ) * (a * (x - c) + b * (y - c)) ^ 2 + (a + b) ^ 2 * d) := by
            rw [hab]; norm_num
        _ = (1 / 2 : ℝ) * (a * b) * (x - y) ^ 2 := by ring
    simp only [mul_assoc] at hid; linarith [hid]
  refine ⟨hsc.convexOn (fun _ ↦ by positivity), hd, ?_, hsc⟩
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, hd, fun x y ↦ ?_⟩
  simp only [Real.norm_eq_abs, one_mul]; rw [show x - c - (y - c) = x - y by ring]

/-- **Concrete joint non-vacuity witness for Theorems 1, 2, and 3**: on the unit-ball constrained
domain `C = Metric.closedBall (0 : ℝ) 1` with two distinct quadratic losses
`f₀(θ) = (1 / 2) * (θ - 1)^2` and `f₁(θ) = (1 / 2) * (θ + 1 / 2)^2`, penalty schedule
`ρ₁ = 1, γ = 1`, canonical proximal step `proxStep`, and fair-coin i.i.d. sampling on `ℕ → Bool`,
all standing assumptions of Theorems 1, 2, and 3 (`IsRobbinsMonroPenalty`,
`IsConvexCoerciveProblem`, `HasConvexDiffComponents`, `HasUniformLipschitzGrad`,
`IsStronglyConvexAtMin`, `IsUniformIIDSampling`, and `hstep`) hold simultaneously, the unique
constrained minimizer is `θ_* = 1 / 4 ≠ 0`, and `P_C(θ_k) → 1 / 4` almost surely. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (ρ₁ γ L μ : ℝ) (C : Set ℝ) (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ)
      (step : ℕ → Fin 2 → ℝ → ℝ) (μProb : Measure (ℕ → Bool)) (ξ : ℕ → (ℕ → Bool) → Fin 2),
      IsProbabilityMeasure μProb ∧
      IsRobbinsMonroPenalty ρ₁ γ ∧
      ∃ (hFC : IsConvexCoerciveProblem C (finiteSumAvg f)),
        constrainedMin hFC = 1 / 4 ∧
        HasConvexDiffComponents f g ∧
        HasUniformLipschitzGrad L f g ∧
        IsStronglyConvexAtMin C (finiteSumAvg f)
          (fun θ ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, g i θ) (constrainedMin hFC) μ ∧
        IsUniformIIDSampling μProb ξ ∧
        (∀ (k : ℕ) (i : Fin 2) (θ : ℝ),
          step (k + 1) i θ = Optimization.convexProj C θ -
            (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ)) ∧
        (∀ᵐ ω ∂μProb, Tendsto (fun k : ℕ ↦ Optimization.convexProj C (spdIterate step 0 ξ k ω))
          atTop (𝓝 (constrainedMin hFC))) := by
  let C : Set ℝ := Metric.closedBall (0 : ℝ) 1
  let f : Fin 2 → ℝ → ℝ := fun i θ ↦
    if i = 0 then (1 / 2 : ℝ) * (θ - 1) ^ 2 else (1 / 2 : ℝ) * (θ + 1 / 2) ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then θ - 1 else θ + 1 / 2
  let step : ℕ → Fin 2 → ℝ → ℝ := fun k i θ ↦
    proxStep (penaltySchedule 1 1 k) (f i) (Optimization.convexProj C θ)
  let bern : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num, by norm_num⟩
  let μProb : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bern)
  let toIdx : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  let ξ : ℕ → (ℕ → Bool) → Fin 2 := fun k ω ↦ toIdx (ω k)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf0_eq : f 0 = fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - 1) ^ 2 + 0 := by ext θ; simp [f]
  have hf1_eq : f 1 = fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - (-1 / 2)) ^ 2 + 0 := by
    ext θ; simp [f, h10]; ring
  have hg0_app : ∀ x : ℝ, g 0 x = x - 1 := fun x ↦ by simp [g]
  have hg1_app : ∀ x : ℝ, g 1 x = x - (-1 / 2) := fun x ↦ by simp [g, h10]; ring
  have hF_eq : finiteSumAvg f = fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - 1 / 4) ^ 2 + 9 / 32 := by
    ext θ; simp only [finiteSumAvg_apply, Fin.sum_univ_two, f, ↓reduceIte, h10]; norm_num; ring
  obtain ⟨hconv0, hd0, hlip0, _⟩ := quad1D_props 1 0
  obtain ⟨hconv1, hd1, hlip1, _⟩ := quad1D_props (-1 / 2) 0
  obtain ⟨_, _, _, hFC_sconv⟩ := quad1D_props (1 / 4) (9 / 32)
  rw [← hf0_eq] at hconv0 hd0 hlip0; simp_rw [← hg0_app] at hd0 hlip0
  rw [← hf1_eq] at hconv1 hd1 hlip1; simp_rw [← hg1_app] at hd1 hlip1
  rw [← hF_eq] at hFC_sconv
  have hRM : IsRobbinsMonroPenalty 1 1 :=
    isRobbinsMonroPenalty_iff.mpr ⟨zero_lt_one, by norm_num, le_rfl⟩
  have hcom : HasConvexDiffComponents f g := by
    refine hasConvexDiffComponents_iff.mpr ⟨by decide, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨hconv0, hd0⟩
    · exact ⟨hconv1, hd1⟩
  have hLip : HasUniformLipschitzGrad 1 f g := by
    refine hasUniformLipschitzGrad_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hlip0
    · exact hlip1
  have hFC : IsConvexCoerciveProblem C (finiteSumAvg f) := by
    refine isConvexCoerciveProblem_iff.mpr
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
        convex_closedBall 0 1, ?_, hFC_sconv.strictConvexOn zero_lt_one, ?_⟩
    · rw [hF_eq]; fun_prop
    · refine isCoerciveReal_iff.mpr fun M ↦ ⟨Real.sqrt (2 * max M 0) + 1 / 4, fun θ hθ ↦ ?_⟩
      have hdiff_ge : Real.sqrt (2 * max M 0) ≤ |θ - 1 / 4| := by
        have htri : |θ| - |1 / 4| ≤ |θ - 1 / 4| := abs_sub_abs_le_abs_sub θ (1 / 4)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
        have hθ' : Real.sqrt (2 * max M 0) + 1 / 4 ≤ |θ| := by simpa [Real.norm_eq_abs] using hθ
        linarith
      have hsq : 2 * max M 0 ≤ (θ - 1 / 4) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_ge 2
        rw [Real.sq_sqrt (by positivity), sq_abs] at h1; exact h1
      rw [hF_eq]; linarith [le_max_left M 0]
  have hmin_eq : constrainedMin hFC = 1 / 4 := by
    symm
    refine eq_constrainedMin_of_isMinOn hFC ?_ (fun θ _ ↦ ?_)
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
    · rw [hF_eq]; dsimp only; norm_num; nlinarith [sq_nonneg (θ - 1 / 4)]
  have hsc_min : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun θ ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, g i θ) (constrainedMin hFC) 1 :=
    strongConvexOn_isStronglyConvexAtMin zero_lt_one hFC_sconv hcom.hasFDerivAt_finiteSumAvg
  have hξ : IsUniformIIDSampling μProb ξ := by
    refine isUniformIIDSampling_iff.mpr ⟨by decide, fun k ↦ ?_, fun k i ↦ ?_, ?_⟩
    · change Measurable (toIdx ∘ fun ω : ℕ → Bool ↦ ω k)
      exact (measurable_of_finite toIdx).comp (measurable_pi_apply k)
    · fin_cases i
      · have hpre : {ω : ℕ → Bool | ξ k ω = ⟨0, by omega⟩} =
            (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {false} := by
          ext ω; cases h : ω k <;> simp [ξ, toIdx, h]
        rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
          Measure.infinitePi_map_eval]
        have hreal : (bern {false}).toReal = (((2 : ℕ) : ℝ≥0∞)⁻¹).toReal := by
          dsimp only [bern]
          rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
          simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte,
            ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_num
        rcases (ENNReal.toReal_eq_toReal_iff _ _).mp hreal with h | ⟨_, htop⟩ | ⟨htop, _⟩
        · exact h
        · exact False.elim (ENNReal.inv_ne_top.mpr (by norm_num) htop)
        · exact False.elim (measure_ne_top bern _ htop)
      · have hpre : {ω : ℕ → Bool | ξ k ω = ⟨1, by omega⟩} =
            (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := by
          ext ω; cases h : ω k <;> simp [ξ, toIdx, h]
        rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
          Measure.infinitePi_map_eval]
        have hreal : (bern {true}).toReal = (((2 : ℕ) : ℝ≥0∞)⁻¹).toReal := by
          dsimp only [bern]
          rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
          simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte,
            ENNReal.coe_toReal, unitInterval.coe_toNNReal,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_num
        rcases (ENNReal.toReal_eq_toReal_iff _ _).mp hreal with h | ⟨_, htop⟩ | ⟨htop, _⟩
        · exact h
        · exact False.elim (ENNReal.inv_ne_top.mpr (by norm_num) htop)
        · exact False.elim (measure_ne_top bern _ htop)
    · exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ toIdx)
        (fun _ ↦ measurable_of_finite toIdx)
  have hstep : ∀ (k : ℕ) (i : Fin 2) (θ : ℝ),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule 1 1 (k + 1))⁻¹ • g i (step (k + 1) i θ) :=
    fun k i θ ↦ proxStep_satisfies_implicit_step hRM hcom C k i θ
  exact ⟨1, 1, 1, 1, C, f, g, step, μProb, ξ, inferInstance, hRM, hFC, hmin_eq, hcom, hLip,
    hsc_min, hξ, hstep, ae_tendsto_proj_spdIterate hRM hFC hcom hLip hstep 0 hξ⟩

end JointNonVacuityWitness

end Papers.arxiv_2210_12277
