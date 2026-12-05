module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milen Ivanov, Nadia Zlateva, "Hadamard
   Inverse Function Theorem Proved by Variational Analysis", arXiv:2202.09327v1,
   https://arxiv.org/abs/2202.09327v1, DOI: https://doi.org/10.55630/serdica.2023.49.97-106.
===
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import «Papers».arxiv_2202_09327.Preliminaries

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Continuous Right Inverses on Compact Sets via Ekeland--Séré Variational Descent

This module formalizes the Ekeland--Séré variational argument establishing that a $C^1$ map
`f : X → X` on a Banach space whose Fréchet derivative is everywhere invertible with uniformly
bounded inverse admits a continuous right inverse on every compact set `K ⊆ X` (preserving `0`
when `f 0 = 0 ∈ K`).

## Main declarations

- `Papers.arxiv_2202_09327.rightInverseResidual`: the bounded continuous residual map
  `y ↦ ι y - f (g y)` on a compact space `K`.
- `Papers.arxiv_2202_09327.rightInversePenalty`: the extended-nonnegative penalty functional
  `μ(g) = ENNReal.ofReal ‖y ↦ ι y - f (g y)‖` on `K →ᵇ X`.
- `Papers.arxiv_2202_09327.exists_continuous_rightInverse_on_compact`: existence of a continuous
  right inverse `g : K → X` of `f` on any compact subset `K ⊆ X`.
- `Papers.arxiv_2202_09327.exists_continuous_rightInverse_on_compact_zero`: pointed version
  yielding `g ⟨0, h0⟩ = 0` whenever `f 0 = 0` and `0 ∈ K`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:mainpro}`):
  `exists_continuous_rightInverse_on_compact` and
  `exists_continuous_rightInverse_on_compact_zero` (`\label{pro:main}`, `\label{eq:norm-w}`,
  `\label{eq:mufi}`, `\label{eq:diff}`).
-/

public section

namespace Papers.arxiv_2202_09327

open BoundedContinuousFunction Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise

section CompactRightInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Given a continuous map `f : X → X`, a continuous target map `ι : C(K, X)` on a compact space
`K`, and `g : K →ᵇ X`, the residual bounded continuous function `y ↦ ι y - f (g y)`. -/
noncomputable def rightInverseResidual (f : X → X) (hf : Continuous f) (ι : C(K, X))
    (g : K →ᵇ X) : K →ᵇ X :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => ι y - f (g y), ι.continuous.sub (hf.comp g.continuous)⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
@[simp]
theorem rightInverseResidual_apply (f : X → X) (hf : Continuous f) (ι : C(K, X))
    (g : K →ᵇ X) (y : K) :
    rightInverseResidual f hf ι g y = ι y - f (g y) :=
  BoundedContinuousFunction.mkOfCompact_apply _ y

/-- The variational penalty functional `μ(g) = ENNReal.ofReal ‖y ↦ ι y - f (g y)‖` measuring how
far `g : K →ᵇ X` deviates from being a right inverse to `f` along `ι : C(K, X)`. -/
noncomputable def rightInversePenalty (f : X → X) (hf : Continuous f) (ι : C(K, X))
    (g : K →ᵇ X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖rightInverseResidual f hf ι g‖

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem rightInversePenalty_ne_top (f : X → X) (hf : Continuous f) (ι : C(K, X))
    (g : K →ᵇ X) :
    rightInversePenalty f hf ι g ≠ ⊤ :=
  ENNReal.ofReal_ne_top

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem rightInversePenalty_eq_zero_iff (f : X → X) (hf : Continuous f) (ι : C(K, X))
    (g : K →ᵇ X) :
    rightInversePenalty f hf ι g = 0 ↔ ∀ y : K, f (g y) = ι y := by
  simp only [rightInversePenalty, ENNReal.ofReal_eq_zero, norm_le_zero_iff,
    BoundedContinuousFunction.ext_iff, FunLike.coe_zero, Pi.zero_apply,
    rightInverseResidual_apply, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuous_rightInverseResidual (f : X → X) (hf : Continuous f) (ι : C(K, X)) :
    Continuous (rightInverseResidual f hf ι) := by
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  rcases isEmpty_or_nonempty K with hemp | hKne
  · refine ⟨1, zero_lt_one, fun g _ => ?_⟩
    have heq : rightInverseResidual f hf ι g = rightInverseResidual f hf ι g₀ :=
      BoundedContinuousFunction.ext fun y => IsEmpty.elim hemp y
    simpa [heq] using hε
  have hε4 : 0 < ε / 4 := by linarith
  let δfun : K → ℝ := fun y => Classical.choose
    (Metric.continuousAt_iff.mp (hf.continuousAt (x := g₀ y)) (ε / 4) hε4)
  have hδpos : ∀ y : K, 0 < δfun y := fun y =>
    (Classical.choose_spec
      (Metric.continuousAt_iff.mp (hf.continuousAt (x := g₀ y)) (ε / 4) hε4)).1
  have hδspec : ∀ y : K, ∀ z : X, dist z (g₀ y) < δfun y →
      dist (f z) (f (g₀ y)) < ε / 4 := fun y =>
    (Classical.choose_spec
      (Metric.continuousAt_iff.mp (hf.continuousAt (x := g₀ y)) (ε / 4) hε4)).2
  let U : K → Set K := fun c => {y : K | dist (g₀ y) (g₀ c) < δfun c / 2}
  have hU_open : ∀ c : K, IsOpen (U c) := fun c =>
    isOpen_lt (continuous_dist.comp (g₀.continuous.prodMk continuous_const)) continuous_const
  have hcover : (Set.univ : Set K) ⊆ ⋃ c ∈ (Set.univ : Set K), U c := fun c _ =>
    Set.mem_iUnion₂.mpr ⟨c, trivial, by simp [U, half_pos (hδpos c)]⟩
  obtain ⟨t, _, ht_fin, htcover⟩ := isCompact_univ.elim_finite_subcover_image
    (fun c _ => hU_open c) hcover
  let tfin : Finset K := ht_fin.toFinset
  have htne : tfin.Nonempty := by
    rcases hKne with ⟨y₀⟩
    obtain ⟨c, hct, _⟩ := Set.mem_iUnion₂.mp (htcover (Set.mem_univ y₀))
    exact ⟨c, ht_fin.mem_toFinset.mpr hct⟩
  let δ : ℝ := tfin.inf' htne (fun c => δfun c / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff htne).mpr fun c _ => half_pos (hδpos c)
  refine ⟨δ, hδ_pos, fun g hg => ?_⟩
  rw [dist_eq_norm] at hg ⊢
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_)
    (half_lt_self hε)
  obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (htcover (Set.mem_univ y))
  have hδc : δ ≤ δfun c / 2 := Finset.inf'_le (fun c => δfun c / 2) (ht_fin.mem_toFinset.mpr hct)
  have hyc_dist : dist (g₀ y) (g₀ c) < δfun c / 2 := hyc
  have hgy_gc : dist (g y) (g₀ c) < δfun c := by
    calc dist (g y) (g₀ c)
        ≤ dist (g y) (g₀ y) + dist (g₀ y) (g₀ c) := dist_triangle _ _ _
      _ ≤ ‖g - g₀‖ + dist (g₀ y) (g₀ c) := by
          rw [dist_eq_norm]
          exact add_le_add (BoundedContinuousFunction.norm_coe_le_norm (g - g₀) y) le_rfl
      _ < δ + δfun c / 2 := add_lt_add hg hyc_dist
      _ ≤ δfun c / 2 + δfun c / 2 := add_le_add hδc le_rfl
      _ = δfun c := add_halves _
  have h1 : dist (f (g y)) (f (g₀ c)) < ε / 4 := hδspec c (g y) hgy_gc
  have h2 : dist (f (g₀ y)) (f (g₀ c)) < ε / 4 :=
    hδspec c (g₀ y) (lt_trans hyc_dist (half_lt_self (hδpos c)))
  have hlt : ‖(rightInverseResidual f hf ι g - rightInverseResidual f hf ι g₀) y‖ < ε / 2 := by
    calc ‖(rightInverseResidual f hf ι g - rightInverseResidual f hf ι g₀) y‖
        = ‖f (g₀ y) - f (g y)‖ := by
            simp only [sub_apply, rightInverseResidual_apply]
            congr 1
            abel
      _ = dist (f (g y)) (f (g₀ y)) := by rw [dist_comm, dist_eq_norm]
      _ ≤ dist (f (g y)) (f (g₀ c)) + dist (f (g₀ c)) (f (g₀ y)) := dist_triangle _ _ _
      _ = dist (f (g y)) (f (g₀ c)) + dist (f (g₀ y)) (f (g₀ c)) := by rw [dist_comm (f (g₀ c))]
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  exact hlt.le

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- The variational penalty functional `rightInversePenalty` is continuous, hence lower
semicontinuous, on `K →ᵇ X`. -/
theorem lowerSemicontinuous_rightInversePenalty (f : X → X) (hf : Continuous f) (ι : C(K, X)) :
    LowerSemicontinuous (rightInversePenalty f hf ι) :=
  (ENNReal.continuous_ofReal.comp
    (continuous_norm.comp (continuous_rightInverseResidual f hf ι))).lowerSemicontinuous

private noncomputable def descentDirection (f : X → X) (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) (ι : C(K, X)) (g : K →ᵇ X) : K →ᵇ X :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => Ring.inverse (fderiv ℝ f (g y)) (rightInverseResidual f hf.continuous ι g y),
      by
        have h_inv_cont : Continuous (fun x : X => Ring.inverse (fderiv ℝ f x)) :=
          continuous_iff_continuousAt.mpr fun x =>
            continuousAt_ringInverse_operator
              ((hf.continuous_fderiv one_ne_zero).continuousAt) (hinv x)
        exact (h_inv_cont.comp g.continuous).clm_apply
          (rightInverseResidual f hf.continuous ι g).continuous⟩

private lemma descentDirection_apply (f : X → X) (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) (ι : C(K, X)) (g : K →ᵇ X) (y : K) :
    descentDirection f hf hinv ι g y =
      Ring.inverse (fderiv ℝ f (g y)) (rightInverseResidual f hf.continuous ι g y) :=
  BoundedContinuousFunction.mkOfCompact_apply _ y

private lemma norm_descentDirection_le (f : X → X) (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) (ι : C(K, X)) (g : K →ᵇ X) :
    ‖descentDirection f hf hinv ι g‖ ≤ M * ‖rightInverseResidual f hf.continuous ι g‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hM_pos.le (norm_nonneg _))).mpr fun y => ?_
  rw [descentDirection_apply]
  calc ‖Ring.inverse (fderiv ℝ f (g y)) (rightInverseResidual f hf.continuous ι g y)‖
      ≤ ‖Ring.inverse (fderiv ℝ f (g y))‖ * ‖rightInverseResidual f hf.continuous ι g y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖rightInverseResidual f hf.continuous ι g‖ :=
        mul_le_mul (hM (g y)) (norm_coe_le_norm _ y) (norm_nonneg _) hM_pos.le

private lemma exists_descentStep_along_direction {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) (ι : C(K, X))
    {g : K →ᵇ X} (hpos : 0 < rightInversePenalty f hf.continuous ι g) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      let g' := g + t₀ • descentDirection f hf hinv ι g
      rightInversePenalty f hf.continuous ι g' +
        ENNReal.ofReal ((1 / (2 * M)) * ‖g' - g‖) <
        rightInversePenalty f hf.continuous ι g := by
  let u := rightInverseResidual f hf.continuous ι g
  let w := descentDirection f hf hinv ι g
  have hu_pos : 0 < ‖u‖ := ENNReal.ofReal_pos.mp hpos
  have hKne : Nonempty K := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [u] at hu_pos
  rcases hKne with ⟨y₀⟩
  let R : ℝ := ‖w‖ + 1
  have hR_pos : 0 < R := by positivity
  have hw_ball : ∀ y : K, w y ∈ R • Metric.closedBall (0 : X) 1 := by
    intro y
    refine Set.mem_smul_set.mpr ⟨R⁻¹ • w y, ?_, smul_inv_smul₀ hR_pos.ne' (w y)⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos]
    calc ‖w y‖ ≤ ‖w‖ := norm_coe_le_norm w y
      _ ≤ R * 1 := by dsimp [R]; linarith
  have hg_comp : IsCompact (Set.range g) := isCompact_range g.continuous
  obtain ⟨α, hα_lim, _, hα_ev⟩ := uniform_taylor_on_compact hf hg_comp hR_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hα_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hα_lim (‖u‖ / 2) (half_pos hu_pos))
  let t₀ : ℝ := min (min 1 δ₁) δ₂ / 2
  have ht₀_pos : 0 < t₀ := half_pos (lt_min (lt_min zero_lt_one hδ₁_pos) hδ₂_pos)
  have ht₀_lt_one : t₀ < 1 :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min zero_lt_one hδ₁_pos) hδ₂_pos))
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht₀_lt_δ₁ : |t₀| < δ₁ := by
    rw [abs_of_pos ht₀_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min (lt_min zero_lt_one hδ₁_pos) hδ₂_pos))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht₀_lt_δ₂ : |t₀| < δ₂ := by
    rw [abs_of_pos ht₀_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min (lt_min zero_lt_one hδ₁_pos) hδ₂_pos))
      (min_le_right _ _)
  have hα_t₀ : α t₀ < ‖u‖ / 2 := by
    have habs := hδ₂ (by simpa [dist_zero_right, Real.norm_eq_abs] using ht₀_lt_δ₂)
    rw [dist_zero_right, Real.norm_eq_abs] at habs
    exact lt_of_le_of_lt (le_abs_self _) habs
  let g' : K →ᵇ X := g + t₀ • w
  have h_ptwise : ∀ y : K, ‖rightInverseResidual f hf.continuous ι g' y‖ ≤
      (1 - t₀) * ‖u‖ + α t₀ * t₀ := by
    intro y
    have hf'_w : fderiv ℝ f (g y) (w y) = u y := by
      rcases hinv (g y) with ⟨unit, hunit⟩
      simp only [w, descentDirection_apply, ← hunit, Ring.inverse_unit]
      have h1 : (↑(unit * unit⁻¹) : X →L[ℝ] X) (u y) = u y := by rw [mul_inv_cancel]; rfl
      rw [Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
      exact h1
    have hrem : ‖f (g y + t₀ • w y) - f (g y) - t₀ • fderiv ℝ f (g y) (w y)‖ ≤ α t₀ * t₀ :=
      (hδ₁ (by simpa [dist_zero_right, Real.norm_eq_abs] using ht₀_lt_δ₁)).2
        (g y) (Set.mem_range_self y) (w y) (hw_ball y)
    rw [hf'_w] at hrem
    have hid : rightInverseResidual f hf.continuous ι g' y =
        (1 - t₀) • u y - (f (g y + t₀ • w y) - f (g y) - t₀ • u y) := by
      simp only [g', rightInverseResidual_apply, add_apply, smul_apply, u, sub_smul, one_smul]
      abel
    rw [hid]
    calc ‖(1 - t₀) • u y - (f (g y + t₀ • w y) - f (g y) - t₀ • u y)‖
        ≤ ‖(1 - t₀) • u y‖ + ‖f (g y + t₀ • w y) - f (g y) - t₀ • u y‖ := norm_sub_le _ _
      _ ≤ (1 - t₀) * ‖u‖ + α t₀ * t₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          exact add_le_add (mul_le_mul_of_nonneg_left (norm_coe_le_norm u y) (by linarith)) hrem
  have hu'_le : ‖rightInverseResidual f hf.continuous ι g'‖ ≤
      (1 - t₀) * ‖u‖ + α t₀ * t₀ :=
    (BoundedContinuousFunction.norm_le
      (le_trans (norm_nonneg _) (h_ptwise y₀))).mpr h_ptwise
  have hw_le : ‖w‖ ≤ M * ‖u‖ := norm_descentDirection_le f hf hinv hM_pos hM ι g
  have hstep_norm : (1 / (2 * M)) * ‖g' - g‖ ≤ (t₀ / 2) * ‖u‖ := by
    have hdiff_eq : g' - g = t₀ • w := add_sub_cancel_left g (t₀ • w)
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
    have hM2_pos : 0 < 2 * M := by positivity
    rw [one_div, inv_mul_le_iff₀ hM2_pos]
    calc t₀ * ‖w‖ ≤ t₀ * (M * ‖u‖) := mul_le_mul_of_nonneg_left hw_le ht₀_pos.le
      _ = 2 * M * ((t₀ / 2) * ‖u‖) := by ring
  have hstrict_real : ‖rightInverseResidual f hf.continuous ι g'‖ +
      (1 / (2 * M)) * ‖g' - g‖ < ‖u‖ := by
    have hα_mul : α t₀ * t₀ < (‖u‖ / 2) * t₀ := mul_lt_mul_of_pos_right hα_t₀ ht₀_pos
    linarith
  refine ⟨t₀, ht₀_pos, ?_⟩
  change rightInversePenalty f hf.continuous ι g' +
    ENNReal.ofReal ((1 / (2 * M)) * ‖g' - g‖) < rightInversePenalty f hf.continuous ι g
  simp only [rightInversePenalty]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hstrict_real

private lemma exists_rightInverse_in_closedSubmodule {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M) (ι : C(K, X))
    (S : Submodule ℝ (K →ᵇ X)) (hS_closed : IsClosed (S : Set (K →ᵇ X)))
    (hS_inv : ∀ g ∈ S, descentDirection f hf hinv ι g ∈ S) :
    ∃ g ∈ S, ∀ y : K, f (g y) = ι y := by
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let μS : S → ℝ≥0∞ := fun g => rightInversePenalty f hf.continuous ι g.1
  have hμS_lsc : LowerSemicontinuous μS :=
    (lowerSemicontinuous_rightInversePenalty f hf.continuous ι).comp continuous_subtype_val
  have hr_pos : 0 < 1 / (2 * M) := by positivity
  obtain ⟨g, hg0, _⟩ := ekeland_temam_iteration hμS_lsc hr_pos
    (fun g hpos _ => by
      obtain ⟨t₀, _, hstep⟩ := exists_descentStep_along_direction hf hinv hM_pos hM ι hpos
      let g' : S := ⟨g.1 + t₀ • descentDirection f hf hinv ι g.1,
        S.add_mem g.2 (S.smul_mem t₀ (hS_inv g.1 g.2))⟩
      refine ⟨g', ?_⟩
      have hnorm : ‖g' - g‖ = ‖g'.1 - g.1‖ := by
        change ‖(g' - g).1‖ = ‖g'.1 - g.1‖
        rw [Submodule.coe_sub]
      dsimp only [μS]
      rw [hnorm]
      exact hstep)
    (rightInversePenalty_ne_top f hf.continuous ι (0 : S).1)
  exact ⟨g.1, g.2, (rightInversePenalty_eq_zero_iff f hf.continuous ι g.1).mp hg0⟩

/-- Existence of a continuous right inverse on any compact subset: if `f : X → X` is $C^1$ on a
Banach space `X` with everywhere invertible derivative satisfying `‖[f'(x)]⁻¹‖ ≤ M`, and
`K ⊆ X` is compact, then there exists a continuous map `g : K → X` such that `f (g y) = y` for
all `y ∈ K`. -/
theorem exists_continuous_rightInverse_on_compact {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M)
    {K : Set X} (hK : IsCompact K) :
    ∃ g : K → X, Continuous g ∧ ∀ y : K, f (g y) = y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, _, hg⟩ := exists_rightInverse_in_closedSubmodule hf hinv hM_pos hM ι ⊤
    isClosed_univ (fun _ _ => trivial)
  exact ⟨g, g.continuous, hg⟩

/-- Pointed continuous right inverse on a compact subset containing `0`: under the hypotheses of
`exists_continuous_rightInverse_on_compact`, if additionally `f 0 = 0` and `0 ∈ K`, then there
exists a continuous right inverse `g : K → X` satisfying `g ⟨0, h0⟩ = 0`. -/
theorem exists_continuous_rightInverse_on_compact_zero {f : X → X} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ x : X, IsUnit (fderiv ℝ f x)) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x : X, ‖Ring.inverse (fderiv ℝ f x)‖ ≤ M)
    (hf0 : f 0 = 0) {K : Set X} (hK : IsCompact K) (h0 : (0 : X) ∈ K) :
    ∃ g : K → X, Continuous g ∧ g ⟨0, h0⟩ = 0 ∧ ∀ y : K, f (g y) = y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let x₀ : K := ⟨0, h0⟩
  let S : Submodule ℝ (K →ᵇ X) := (BoundedContinuousFunction.evalCLM ℝ x₀).ker
  obtain ⟨g, hgS, hg⟩ := exists_rightInverse_in_closedSubmodule hf hinv hM_pos hM ι S
    (BoundedContinuousFunction.evalCLM ℝ x₀).isClosed_ker
    (fun g hg => by
      change descentDirection f hf hinv ι g x₀ = 0
      have hgx₀ : g x₀ = 0 := hg
      simp [descentDirection_apply, rightInverseResidual_apply, ι, x₀, hgx₀, hf0])
  exact ⟨g, g.continuous, hgS, hg⟩

end CompactRightInverse

end Papers.arxiv_2202_09327
