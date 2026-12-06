module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.OrderClosedExtr
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Quasiconvexity, Limit-Set, and Convex-Hull Lemmas for Subgradients

This module establishes the convex-analytic and topological lemmas underlying the subgradient
characterization and quasiconvex Hamiltonian estimates in the derivation of the Aronsson equation
in Carnot-Carathéodory spaces.

## Main declarations

- **Quasiconvexity and first-order characterization**:
  - `IsQuasiconvex`: quasiconvexity of a real-valued function on a real vector space,
    together with `isQuasiconvex_def`, `isQuasiconvex_iff`,
    `IsQuasiconvex.apply_comb_le`, `isQuasiconvex_iff_convex_sublevel`,
    `ConvexOn.isQuasiconvex`, and `IsQuasiconvex.comp_affine`.
  - `quasiconvex_fderiv_nonpos`, `quasiconvex_fderiv_nonpos_of_contDiff`,
    `quasiconvex_inner_gradient_nonpos`, and
    `quasiconvex_inner_gradient_nonpos_of_contDiff`: first-order necessary condition for
    differentiable and $C^1$ quasiconvex functions.
- **Avoided-null-set limit sets and closed convex hulls**:
  - `limitSetAvoid` (with `limitSetAvoid_def` and
    `mem_limitSetAvoid_iff`) and
    `iInter_closure_image_ball_subset_limitSetAvoid`.
  - `iInter_closure_convexHull_closure_subset` and
    `iInter_closure_convexHull_subset`: nested intersection of closed convex hulls in
    finite-dimensional real normed spaces via Carathéodory's theorem.
- **Bochner integral convex-hull inclusion**:
  - `integral_smul_mem_closure_convexHull`: weighted Bochner averages with nonnegative
    unit-mass density vanish outside `s` and ignore any null set `N`, hence lie in the closed
    convex hull of the image of `s \ N`.

## Source correspondence

Corresponds to the following parts of `main.tex`
(`arXiv:2202.14008`):

- Quasiconvexity definition (Section 1, lines 130–134) and Proposition 2.8 (`\label{quasiconvex}`,
  lines 693–699): `IsQuasiconvex`, `quasiconvex_fderiv_nonpos`,
  `quasiconvex_inner_gradient_nonpos`.
- Lemma 2.3 (`\label{lemmauno}`, lines 496–505; Appendix proof lines 937–945):
  `limitSetAvoid`, `iInter_closure_image_ball_subset_limitSetAvoid`.
- Lemma 2.4 (`\label{lemmadue}`, lines 506–515; Appendix proof lines 947–963):
  `iInter_closure_convexHull_closure_subset`,
  `iInter_closure_convexHull_subset`.
- Closed convex-hull inclusion `\eqref{ch1}` in the proof of Proposition 2.5 (lines 568–584):
  `integral_smul_mem_closure_convexHull`.

## Formalization notes

Note that in the proof of `\eqref{ch1}` (lines 576–584), the source text argues using scalar
infimum and supremum $[m, M]$ for the vector-valued map $Xu$ (valid directly when $m = 1$);
`integral_smul_mem_closure_convexHull` proves the vector-valued statement directly in
arbitrary Banach spaces via the geometric Hahn-Banach separation theorem. Also, in Lemma 2.4
(`\label{lemmadue}`), boundedness of `A 0` suffices to guarantee compactness of `closure (A k)` for
all `k` (so `A k` being nonempty and `S` being nonempty/bounded are not needed in the proof; they
are omitted from `iInter_closure_convexHull_closure_subset` to state the sharper form).
-/

public section

namespace Papers.arxiv_2202_14008

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Quasiconvexity and First-Order Condition -/

section Quasiconvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real-valued function `g` on a real vector space is quasiconvex if for all distinct
`p₁, p₂` and `t ∈ (0, 1)`, `g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂)`. -/
def IsQuasiconvex (g : E → ℝ) : Prop :=
  ∀ p₁ p₂ : E, p₁ ≠ p₂ → ∀ t ∈ Ioo (0 : ℝ) 1, g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂)

lemma isQuasiconvex_def (g : E → ℝ) :
    IsQuasiconvex g =
      (∀ p₁ p₂ : E, p₁ ≠ p₂ → ∀ t ∈ Ioo (0 : ℝ) 1,
        g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂)) := by
  rfl

@[simp, grind =]
lemma isQuasiconvex_iff (g : E → ℝ) :
    IsQuasiconvex g ↔
      ∀ p₁ p₂ : E, p₁ ≠ p₂ → ∀ t ∈ Ioo (0 : ℝ) 1,
        g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂) := by
  rfl

/-- For a quasiconvex function `g`, the inequality `g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂)`
holds for all `p₁, p₂` (not necessarily distinct) and all `t ∈ [0, 1]`. -/
theorem IsQuasiconvex.apply_comb_le {g : E → ℝ} (hg : IsQuasiconvex g) (p₁ p₂ : E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g (t • p₁ + (1 - t) • p₂) ≤ max (g p₁) (g p₂) := by
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · rw [← add_smul, add_sub_cancel, one_smul, max_self]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [zero_smul, zero_add, sub_zero, one_smul, le_max_right]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [one_smul, sub_self, zero_smul, add_zero, le_max_left]
      · exact hg p₁ p₂ hne t ⟨ht0, ht1⟩

/-- A real-valued function on a real vector space is quasiconvex if and only if all of its
sublevel sets `{p | g p ≤ K}` are convex. -/
theorem isQuasiconvex_iff_convex_sublevel (g : E → ℝ) :
    IsQuasiconvex g ↔ ∀ K : ℝ, Convex ℝ {p | g p ≤ K} := by
  constructor
  · intro hg K p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    exact (hg.apply_comb_le p₁ p₂ ha_mem).trans (max_le hp₁ hp₂)
  · intro h p₁ p₂ _ t ht
    have hp₁ : p₁ ∈ {p | g p ≤ max (g p₁) (g p₂)} := le_max_left (g p₁) (g p₂)
    have hp₂ : p₂ ∈ {p | g p ≤ max (g p₁) (g p₂)} := le_max_right (g p₁) (g p₂)
    exact h (max (g p₁) (g p₂)) hp₁ hp₂ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)

/-- Every convex function on `Set.univ` is quasiconvex. -/
theorem ConvexOn.isQuasiconvex {g : E → ℝ} (hg : ConvexOn ℝ univ g) : IsQuasiconvex g := by
  intro p₁ p₂ _ t ht
  have h1 : 0 ≤ t := ht.1.le
  have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hconv := hg.2 (mem_univ p₁) (mem_univ p₂) h1 h2 (add_sub_cancel t 1)
  calc
    g (t • p₁ + (1 - t) • p₂) ≤ t * g p₁ + (1 - t) * g p₂ := hconv
    _ ≤ t * max (g p₁) (g p₂) + (1 - t) * max (g p₁) (g p₂) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max (g p₁) (g p₂) := by ring

/-- Precomposing a quasiconvex function with an affine scaling `p ↦ b + a • p` preserves
quasiconvexity. -/
theorem IsQuasiconvex.comp_affine {g : E → ℝ} (hg : IsQuasiconvex g) (a : ℝ) (b : E) :
    IsQuasiconvex (fun p ↦ g (b + a • p)) := by
  intro p₁ p₂ _ t ht
  dsimp only
  have hcomb :
      b + a • (t • p₁ + (1 - t) • p₂) = t • (b + a • p₁) + (1 - t) • (b + a • p₂) := by
    have hb : t • b + (1 - t) • b = b := by rw [← add_smul, add_sub_cancel, one_smul]
    calc
      b + a • (t • p₁ + (1 - t) • p₂)
          = (t • b + (1 - t) • b) + (t • (a • p₁) + (1 - t) • (a • p₂)) := by
            rw [hb, smul_add, smul_comm a t p₁, smul_comm a (1 - t) p₂]
      _ = t • (b + a • p₁) + (1 - t) • (b + a • p₂) := by
            rw [smul_add, smul_add]
            abel
  rw [hcomb]
  exact hg.apply_comb_le (b + a • p₁) (b + a • p₂) ⟨ht.1.le, ht.2.le⟩

end Quasiconvex

section QuasiconvexDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order necessary condition for a differentiable quasiconvex function on a real normed
space: if `g q ≤ g p`, then `fderiv ℝ g p (q - p) ≤ 0`. -/
theorem quasiconvex_fderiv_nonpos {g : E → ℝ} (hg : IsQuasiconvex g) {p q : E}
    (hdiff : DifferentiableAt ℝ g p) (hle : g q ≤ g p) :
    fderiv ℝ g p (q - p) ≤ 0 := by
  let γ : ℝ → E := fun t ↦ p + t • (q - p)
  have hγ : HasDerivAt γ (q - p) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (q - p)) ((1 : ℝ) • (q - p)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (q - p)
    have h2 : HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) ((1 : ℝ) • (q - p)) 0 :=
      h1.const_add p
    simpa [γ] using h2
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g p (q - p)) 0 := by
    have hgp : HasFDerivAt g (fderiv ℝ g p) (γ 0) := by
      simpa [γ] using hdiff.hasFDerivAt
    exact hgp.comp_hasDerivAt 0 hγ
  have hslope : Tendsto (fun t : ℝ ↦ (g (γ t) - g (γ 0)) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ g p (q - p))) := by
    have hlim := hcomp.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using hlim
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (g (γ t) - g (γ 0)) / t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hγt : γ t = t • q + (1 - t) • p := by
      dsimp only [γ]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hgt : g (γ t) ≤ g p := by
      rw [hγt]
      exact (hg.apply_comb_le q p ⟨ht.1.le, ht.2.le⟩).trans (max_le hle le_rfl)
    have hnum : g (γ t) - g (γ 0) ≤ 0 := by
      have h0 : γ 0 = p := by simp [γ]
      rw [h0]
      exact sub_nonpos.mpr hgt
    exact div_nonpos_of_nonpos_of_nonneg hnum ht.1.le
  exact le_of_tendsto hslope hev

/-- Specialization of `quasiconvex_fderiv_nonpos` to `C¹` quasiconvex functions on a real normed
space. -/
theorem quasiconvex_fderiv_nonpos_of_contDiff {g : E → ℝ} (hg : IsQuasiconvex g)
    (hC1 : ContDiff ℝ 1 g) {p q : E} (hle : g q ≤ g p) :
    fderiv ℝ g p (q - p) ≤ 0 :=
  quasiconvex_fderiv_nonpos hg (hC1.differentiable one_ne_zero p) hle

end QuasiconvexDeriv

section QuasiconvexGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner-product form of the first-order condition for a differentiable quasiconvex function on a
real Hilbert space: if `g q ≤ g p`, then `⟪gradient g p, q - p⟫_ℝ ≤ 0`. -/
theorem quasiconvex_inner_gradient_nonpos {g : E → ℝ} (hg : IsQuasiconvex g) {p q : E}
    (hdiff : DifferentiableAt ℝ g p) (hle : g q ≤ g p) :
    ⟪gradient g p, q - p⟫_ℝ ≤ 0 := by
  rw [inner_gradient_left]
  exact quasiconvex_fderiv_nonpos hg hdiff hle

/-- Specialization of `quasiconvex_inner_gradient_nonpos` to `C¹` quasiconvex functions on a real
Hilbert space. -/
theorem quasiconvex_inner_gradient_nonpos_of_contDiff {g : E → ℝ} (hg : IsQuasiconvex g)
    (hC1 : ContDiff ℝ 1 g) {p q : E} (hle : g q ≤ g p) :
    ⟪gradient g p, q - p⟫_ℝ ≤ 0 :=
  quasiconvex_inner_gradient_nonpos hg (hC1.differentiable one_ne_zero p) hle

end QuasiconvexGradient

/-! ### Limit Sets Avoiding a Set -/

section LimitSetAvoid

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The set of sequential cluster values of `h` at `x` along sequences in `U \ N` converging
to `x`. -/
def limitSetAvoid (U : Set E) (h : E → F) (N : Set E) (x : E) : Set F :=
  {w | ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ (∀ k, y k ∈ U \ N) ∧
    Tendsto (fun k ↦ h (y k)) atTop (𝓝 w)}

lemma limitSetAvoid_def (U : Set E) (h : E → F) (N : Set E) (x : E) :
    limitSetAvoid U h N x =
      {w | ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ (∀ k, y k ∈ U \ N) ∧
        Tendsto (fun k ↦ h (y k)) atTop (𝓝 w)} := by
  rfl

@[simp, grind =]
lemma mem_limitSetAvoid_iff {U : Set E} {h : E → F} {N : Set E} {x : E} {w : F} :
    w ∈ limitSetAvoid U h N x ↔
      ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ (∀ k, y k ∈ U \ N) ∧
        Tendsto (fun k ↦ h (y k)) atTop (𝓝 w) := by
  rfl

end LimitSetAvoid

section LimitSetAvoidMetric

variable {E F : Type*} [PseudoMetricSpace E] [MetricSpace F]

/-- Every point belonging to the closure of `h '' ((U ∩ B(x, 1 / (k + 1))) \ N)` for all `k : ℕ`
is a sequential limit of `h (y k)` along a sequence `y k ∈ U \ N` converging to `x`. -/
theorem iInter_closure_image_ball_subset_limitSetAvoid
    (U : Set E) (h : E → F) (N : Set E) (x : E) :
    ⋂ k : ℕ, closure (h '' ((U ∩ ball x (1 / ((k : ℝ) + 1))) \ N)) ⊆ limitSetAvoid U h N x := by
  intro w hw
  rw [mem_iInter] at hw
  have hpick : ∀ k : ℕ, ∃ y ∈ U \ N,
      dist y x < 1 / ((k : ℝ) + 1) ∧ dist (h y) w < 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp (hw k) (1 / ((k : ℝ) + 1)) hpos
    obtain ⟨y, hy_mem, rfl⟩ := hz_mem
    refine ⟨y, ⟨hy_mem.1.1, hy_mem.2⟩, mem_ball.mp hy_mem.1.2, ?_⟩
    simpa [dist_comm] using hz_dist
  choose y hy_mem hy_dist hhy_dist using hpick
  refine ⟨y, ?_, hy_mem, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (hy_dist k).trans_le ?_⟩
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
    exact hle.trans hK.le
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (hhy_dist k).trans_le ?_⟩
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
    exact hle.trans hK.le

end LimitSetAvoidMetric

/-! ### Nested Intersections of Closed Convex Hulls -/

section NestedConvexHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let `A : ℕ → Set E` be a decreasing sequence of bounded subsets of a finite-dimensional real
normed space `E`, and let `S : Set E` contain `⋂ k, closure (A k)`. Then
`⋂ k, closure (convexHull ℝ (closure (A k)))` is contained in `convexHull ℝ S`. -/
theorem iInter_closure_convexHull_closure_subset {A : ℕ → Set E} (hanti : Antitone A)
    (hbdd : ∀ k, Bornology.IsBounded (A k)) {S : Set E}
    (hsub : (⋂ k, closure (A k)) ⊆ S) :
    (⋂ k, closure (convexHull ℝ (closure (A k)))) ⊆ convexHull ℝ S := by
  classical
  intro z hz
  rw [mem_iInter] at hz
  have hz_hull : ∀ k : ℕ, z ∈ convexHull ℝ (closure (A k)) := by
    intro k
    have hcomp : IsCompact (convexHull ℝ (closure (A k))) :=
      (hbdd k).isCompact_closure.convexHull
    have hzk := hz k
    rwa [hcomp.isClosed.closure_eq] at hzk
  set m := Module.finrank ℝ E + 1
  have hrep : ∀ k : ℕ,
      ∃ (w : Fin m → ℝ) (y : Fin m → E),
        (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧
        (∑ i, w i = 1) ∧
        (∀ i, y i ∈ closure (A k)) ∧
        (∑ i, w i • y i = z) := by
    intro k
    obtain ⟨ι, _, y₀, w₀, hy₀, hind, hw₀, hw₁, hsum⟩ :=
      eq_pos_convex_span_of_mem_convexHull (hz_hull k)
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      simp [not_nonempty_iff.mp h] at hw₁
    have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hw_le (i : ι) : w₀ i ≤ 1 :=
      hw₁ ▸ Finset.single_le_sum (fun j _ ↦ (hw₀ j).le) (Finset.mem_univ i)
    refine ⟨Function.extend e w₀ 0, Function.extend e y₀ (fun _ ↦ y₀ i₀), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact ⟨(hw₀ i).le, hw_le i⟩
      · rw [Function.extend_apply' _ _ _ hj]
        exact ⟨le_rfl, zero_le_one⟩
    · rw [← hw₁]
      exact (Fintype.sum_of_injective e e.injective w₀ (Function.extend e w₀ 0)
        (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj)
        fun i ↦ (e.injective.extend_apply w₀ 0 i).symm).symm
    · intro j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact hy₀ (mem_range_self i)
      · rw [Function.extend_apply' _ _ _ hj]
        exact hy₀ (mem_range_self i₀)
    · rw [← hsum]
      exact (Fintype.sum_of_injective e e.injective (fun i ↦ w₀ i • y₀ i)
        (fun j ↦ Function.extend e w₀ 0 j • Function.extend e y₀ (fun _ ↦ y₀ i₀) j)
        (fun j hj ↦ by
          simp only [Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
        fun i ↦ by simp only [e.injective.extend_apply]).symm
  choose w y hw_icc hw_sum hy_mem hwy_sum using hrep
  set K : Set ((Fin m → ℝ) × (Fin m → E)) :=
    (univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ (univ.pi fun _ ↦ closure (A 0))
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ (hbdd 0).isCompact_closure)
  have hmemK : ∀ k : ℕ, (w k, y k) ∈ K := by
    intro k
    refine ⟨fun i _ ↦ hw_icc k i, fun i _ ↦ ?_⟩
    exact closure_mono (hanti (Nat.zero_le k)) (hy_mem k i)
  obtain ⟨⟨wLim, yLim⟩, ⟨hwLim_icc, _⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    hK.tendsto_subseq hmemK
  have hw_tendsto : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 wLim) :=
    (continuous_fst.tendsto _).comp hφ_tendsto
  have hy_tendsto : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yLim) :=
    (continuous_snd.tendsto _).comp hφ_tendsto
  have hwLim_sum : ∑ i, wLim i = 1 := by
    have hcont : Continuous (fun v : Fin m → ℝ ↦ ∑ i, v i) := by fun_prop
    have hlim : Tendsto (fun k ↦ ∑ i, w (φ k) i) atTop (𝓝 (∑ i, wLim i)) :=
      (hcont.tendsto wLim).comp hw_tendsto
    have hconst : (fun k ↦ ∑ i, w (φ k) i) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hw_sum (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hyLim_mem : ∀ i, yLim i ∈ S := by
    intro i
    apply hsub
    rw [mem_iInter]
    intro N
    have hcoord : Tendsto (fun k ↦ y (φ k) i) atTop (𝓝 (yLim i)) :=
      (continuous_apply i).tendsto _ |>.comp hy_tendsto
    have hev : ∀ᶠ k in atTop, y (φ k) i ∈ closure (A N) := by
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hle : N ≤ φ k := hk.trans (hφ_mono.id_le k)
      exact closure_mono (hanti hle) (hy_mem (φ k) i)
    exact isClosed_closure.mem_of_tendsto hcoord hev
  have hz_eq : ∑ i, wLim i • yLim i = z := by
    have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, p.1 i • p.2 i) := by
      fun_prop
    have hlim : Tendsto (fun k ↦ ∑ i, w (φ k) i • y (φ k) i) atTop
        (𝓝 (∑ i, wLim i • yLim i)) :=
      (hcont.tendsto (wLim, yLim)).comp hφ_tendsto
    have hconst : (fun k ↦ ∑ i, w (φ k) i • y (φ k) i) = fun _ ↦ z :=
      funext fun k ↦ hwy_sum (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← hz_eq]
  exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ (hwLim_icc i (mem_univ i)).1) hwLim_sum
    (fun i _ ↦ subset_convexHull ℝ S (hyLim_mem i))

/-- Immediate corollary of `iInter_closure_convexHull_closure_subset` for the closed convex hulls
`closure (convexHull ℝ (A k))`. -/
theorem iInter_closure_convexHull_subset {A : ℕ → Set E} (hanti : Antitone A)
    (hbdd : ∀ k, Bornology.IsBounded (A k)) {S : Set E}
    (hsub : (⋂ k, closure (A k)) ⊆ S) :
    (⋂ k, closure (convexHull ℝ (A k))) ⊆ closure (convexHull ℝ S) := by
  have hmono : (⋂ k, closure (convexHull ℝ (A k))) ⊆
      ⋂ k, closure (convexHull ℝ (closure (A k))) :=
    iInter_mono fun k ↦ closure_mono (convexHull_mono subset_closure)
  exact (hmono.trans
    (iInter_closure_convexHull_closure_subset hanti hbdd hsub)).trans subset_closure

end NestedConvexHull

/-! ### Bochner Integral Convex-Hull Inclusion -/

section IntegralConvexHull

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- If `ρ : E → ℝ` is a nonnegative integrable weight vanishing outside `s` with total mass
`∫ x, ρ x ∂μ = 1`, `N` is a `μ`-null set, and `x ↦ ρ x • h x` is Bochner integrable, then the
weighted average `∫ x, ρ x • h x ∂μ` lies in `closure (convexHull ℝ (h '' (s \ N)))`. -/
theorem integral_smul_mem_closure_convexHull {μ : Measure E} {ρ : E → ℝ} {h : E → F}
    {s N : Set E} (hN : μ N = 0) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : ∀ x, x ∉ s → ρ x = 0) (hρ_one : ∫ x, ρ x ∂μ = 1)
    (hρ_int : Integrable ρ μ) (hρh_int : Integrable (fun x ↦ ρ x • h x) μ) :
    (∫ x, ρ x • h x ∂μ) ∈ closure (convexHull ℝ (h '' (s \ N))) := by
  set C : Set F := closure (convexHull ℝ (h '' (s \ N)))
  by_contra hnot
  obtain ⟨L, u, hLu, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hnot
  have hae : ∀ᵐ x ∂μ, L (ρ x • h x) ≤ ρ x * u := by
    have hnotN : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]
      simpa using hN
    filter_upwards [hnotN] with x hxN
    rw [map_smul, smul_eq_mul]
    by_cases hxs : x ∈ s
    · have hmem : h x ∈ C := subset_closure (subset_convexHull ℝ _ ⟨x, ⟨hxs, hxN⟩, rfl⟩)
      exact mul_le_mul_of_nonneg_left (hLu (h x) hmem).le (hρ_nonneg x)
    · simp [hρ_supp x hxs]
  have hint_lhs : Integrable (fun x ↦ L (ρ x • h x)) μ := L.integrable_comp hρh_int
  have hint_rhs : Integrable (fun x ↦ ρ x * u) μ := hρ_int.mul_const u
  have hle_int : (∫ x, L (ρ x • h x) ∂μ) ≤ ∫ x, ρ x * u ∂μ :=
    integral_mono_ae hint_lhs hint_rhs hae
  rw [L.integral_comp_comm hρh_int, integral_mul_const, hρ_one, one_mul] at hle_int
  linarith

end IntegralConvexHull

end Papers.arxiv_2202_14008
