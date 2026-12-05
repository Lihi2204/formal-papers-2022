module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2210_00307.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Metric Regularity, Derivative Range Closedness, and Uniform Linear Openness

This module formalizes Proposition 3.1 and Lemma 3.1
of Section 3 from Wei, Théra, and Yao, *Primal Characterizations of Error Bounds for
Composite-convex Inequalities* (`arXiv:2210.00307v1`), under standard Lean axioms.

## Main declarations

- **Derivative range closedness, surjectivity, and metric regularity persistence**:
  `isClosed_range_fderiv_of_infEDist_preimage_le`,
  `surjective_fderiv_of_isMetricallyRegularSingleAt`,
  `eventually_isMetricallyRegularSingleAt_of_continuousAt`,
  `isMetricallyRegularSingleAt_prodMap_id`.
- **Linearized preimage distance bounds under non-meagre derivative range**:
  `exists_infEDist_preimage_fderiv_le_of_not_isMeagre`,
  `exists_ball_infEDist_preimage_fderiv_le_of_contDiffAt`.

## Source correspondence

- Proposition 3.1 (`\label{lemma:lem1}`, equation `\label{3.20}`) and derivative surjectivity:
  `isClosed_range_fderiv_of_infEDist_preimage_le`,
  `surjective_fderiv_of_isMetricallyRegularSingleAt`,
  `eventually_isMetricallyRegularSingleAt_of_continuousAt`,
  `isMetricallyRegularSingleAt_prodMap_id`.
- Lemma 3.1 (`\label{lemma:lem2}`, equations `\label{3-13}` and `\label{4.13}`):
  `exists_infEDist_preimage_fderiv_le_of_not_isMeagre`,
  `exists_ball_infEDist_preimage_fderiv_le_of_contDiffAt`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Derivative Range Closedness, Surjectivity, and Metric Regularity Helpers -/

section DerivativeClosedRange

/-- Inductive Cauchy-step helper for closedness of `Set.range (fderiv ℝ φ xBar)` under directional
subregularity of preimages at `xBar`. -/
private theorem exists_next_fderiv_approx_of_infEDist_preimage_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {xBar : X} (hdiff : DifferentiableAt ℝ φ xBar)
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hsub : ∀ y : Y, ‖y - φ xBar‖ < r →
      Metric.infEDist xBar (φ ⁻¹' {y}) ≤ ENNReal.ofReal κ * ENNReal.ofReal ‖φ xBar - y‖)
    {yCur yNext : Y} (hyNext : yNext ∈ Set.range (fderiv ℝ φ xBar))
    {xCur : X} {η : ℝ} (hη : 0 < η)
    (hy_step : ‖yNext - yCur‖ < η) (hx_approx : ‖yCur - fderiv ℝ φ xBar xCur‖ < η) :
    ∃ xNext : X, ‖xNext - xCur‖ < 3 * κ * η ∧
      ‖yNext - fderiv ℝ φ xBar xNext‖ < η / 2 := by
  set L : X →L[ℝ] Y := fderiv ℝ φ xBar
  rcases hyNext with ⟨zNext, hzNext⟩
  let u : X := zNext - xCur
  have hLu_eq : L (u + xCur) = yNext := by
    dsimp [u]
    rw [sub_add_cancel, hzNext]
  have hLu_norm : ‖L u‖ < 2 * η := by
    have hLu_sub : L u = (yNext - yCur) + (yCur - L xCur) := by
      rw [← hLu_eq, map_add]
      abel
    calc
      ‖L u‖ = ‖(yNext - yCur) + (yCur - L xCur)‖ := by rw [hLu_sub]
      _ ≤ ‖yNext - yCur‖ + ‖yCur - L xCur‖ := norm_add_le _ _
      _ < η + η := add_lt_add hy_step hx_approx
      _ = 2 * η := by ring
  set ε : ℝ := min (η / (8 * (‖u‖ + 1))) (1 / (16 * κ))
  have hε : 0 < ε := by
    refine lt_min ?_ (by positivity)
    exact div_pos hη (by positivity)
  have hεu : ε * ‖u‖ < η / 4 := by
    have hle : ε ≤ η / (8 * (‖u‖ + 1)) := min_le_left _ _
    have hu_lt : ‖u‖ < ‖u‖ + 1 := lt_add_one ‖u‖
    calc
      ε * ‖u‖ ≤ (η / (8 * (‖u‖ + 1))) * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg u)
      _ < (η / (8 * (‖u‖ + 1))) * (‖u‖ + 1) :=
          mul_lt_mul_of_pos_left hu_lt (div_pos hη (by positivity))
      _ = η / 8 := by field_simp
      _ < η / 4 := by linarith
  have hεκ : ε * (3 * κ * η) < η / 4 := by
    have hle : ε ≤ 1 / (16 * κ) := min_le_right _ _
    calc
      ε * (3 * κ * η) ≤ (1 / (16 * κ)) * (3 * κ * η) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (3 / 16) * η := by field_simp
      _ < η / 4 := by linarith
  have h_littleo :
      ∀ᶠ w : X in 𝓝 0, ‖φ (xBar + w) - φ xBar - L w‖ ≤ ε * ‖w‖ := by
    have hf := hdiff.hasFDerivAt.isLittleO.bound hε
    have hshift : Tendsto (fun w : X ↦ xBar + w) (𝓝 0) (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (tendsto_id (x := 𝓝 (0 : X)))
    filter_upwards [hshift.eventually hf] with w hw
    simpa [add_sub_cancel_left] using hw
  obtain ⟨δ₀, hδ₀, h_taylor⟩ := Metric.eventually_nhds_iff.mp h_littleo
  set δ : ℝ := min δ₀ r
  have hδ : 0 < δ := lt_min hδ₀ hr
  set M : ℝ := max (3 * η) (max (3 * κ * η) (‖u‖ + 1))
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 3 * η) (le_max_left _ _)
  set t : ℝ := δ / (2 * M)
  have ht : 0 < t := div_pos hδ (by positivity)
  have htM : t * M < δ := by
    dsimp [t]
    calc
      δ / (2 * M) * M = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have htu_lt_δ : ‖t • u‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have huM : ‖u‖ < M :=
      (lt_add_one ‖u‖).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    exact (mul_lt_mul_of_pos_left huM ht).trans htM
  have htu_taylor : ‖φ (xBar + t • u) - φ xBar - L (t • u)‖ ≤ t * (ε * ‖u‖) := by
    have hw := h_taylor (y := t • u) (by
      rw [dist_zero_right]
      exact htu_lt_δ.trans_le (min_le_left _ _))
    rwa [norm_smul, Real.norm_of_nonneg ht.le, ← mul_assoc, mul_comm ε t, mul_assoc] at hw
  have hLtu_norm : ‖L (t • u)‖ = t * ‖L u‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  have hφ_step : ‖φ (xBar + t • u) - φ xBar‖ < 3 * η * t := by
    calc
      ‖φ (xBar + t • u) - φ xBar‖
        = ‖(φ (xBar + t • u) - φ xBar - L (t • u)) + L (t • u)‖ := by congr 1; abel
      _ ≤ ‖φ (xBar + t • u) - φ xBar - L (t • u)‖ + ‖L (t • u)‖ := norm_add_le _ _
      _ ≤ t * (ε * ‖u‖) + t * ‖L u‖ := by
          rw [hLtu_norm]
          exact add_le_add_left htu_taylor _
      _ < t * (η / 4) + t * (2 * η) :=
          add_lt_add (mul_lt_mul_of_pos_left hεu ht) (mul_lt_mul_of_pos_left hLu_norm ht)
      _ = (9 / 4) * η * t := by ring
      _ < 3 * η * t := by nlinarith
  have hφ_lt_r : ‖φ (xBar + t • u) - φ xBar‖ < r := by
    have h3ηM : 3 * η * t ≤ t * M := by
      rw [mul_comm (3 * η) t]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le
    exact hφ_step.trans_le (h3ηM.trans (htM.le.trans (min_le_right _ _)))
  have hw_exists :
      ∃ w : X, φ w = φ (xBar + t • u) ∧ ‖w - xBar‖ < 3 * κ * η * t := by
    by_cases h_eq : φ (xBar + t • u) = φ xBar
    · exact ⟨xBar, h_eq.symm, by simp only [sub_self, norm_zero]; positivity⟩
    · have hed := hsub (φ (xBar + t • u)) hφ_lt_r
      rw [norm_sub_rev, ← ENNReal.ofReal_mul hκ.le] at hed
      have hlt_ed :
          Metric.infEDist xBar (φ ⁻¹' {φ (xBar + t • u)}) < ENNReal.ofReal (3 * κ * η * t) := by
        refine hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
        nlinarith
      obtain ⟨w, hw_mem, hw_dist⟩ := Metric.infEDist_lt_iff.mp hlt_ed
      rw [edist_dist, dist_comm, dist_eq_norm,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hw_dist
      exact ⟨w, hw_mem, hw_dist⟩
  obtain ⟨w, hw_φ, hw_norm⟩ := hw_exists
  let v : X := t⁻¹ • (w - xBar)
  let xNext : X := xCur + v
  have hv_norm : ‖v‖ < 3 * κ * η := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
    linarith
  have hx_diff : ‖xNext - xCur‖ < 3 * κ * η := by
    simpa [xNext] using hv_norm
  have htv_eq : xBar + t • v = w := by
    dsimp [v]
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  have htv_lt_δ₀ : ‖t • v‖ < δ₀ := by
    have htv_w : ‖t • v‖ = ‖w - xBar‖ := by
      dsimp [v]
      rw [smul_inv_smul₀ ht.ne']
    have h3κM : 3 * κ * η * t ≤ t * M := by
      rw [mul_comm (3 * κ * η) t]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) ht.le
    rw [htv_w]
    exact hw_norm.trans_le (h3κM.trans (htM.le.trans (min_le_left _ _)))
  have htv_taylor : ‖φ (xBar + t • v) - φ xBar - L (t • v)‖ < t * (η / 4) := by
    have hw_t := h_taylor (y := t • v) (by rwa [dist_zero_right])
    have htv_w : ‖t • v‖ = ‖w - xBar‖ := by
      dsimp [v]
      rw [smul_inv_smul₀ ht.ne']
    calc
      ‖φ (xBar + t • v) - φ xBar - L (t • v)‖
        ≤ ε * ‖t • v‖ := hw_t
      _ = ε * ‖w - xBar‖ := by rw [htv_w]
      _ < ε * (3 * κ * η * t) := mul_lt_mul_of_pos_left hw_norm hε
      _ = t * (ε * (3 * κ * η)) := by ring
      _ < t * (η / 4) := mul_lt_mul_of_pos_left hεκ ht
  have hL_diff_t : ‖L (t • u) - L (t • v)‖ < t * (η / 2) := by
    have hφ_eq : φ (xBar + t • v) = φ (xBar + t • u) := by rw [htv_eq, hw_φ]
    have hrew :
        L (t • u) - L (t • v) =
          (φ (xBar + t • v) - φ xBar - L (t • v)) -
            (φ (xBar + t • u) - φ xBar - L (t • u)) := by
      rw [hφ_eq]
      abel
    calc
      ‖L (t • u) - L (t • v)‖
        ≤ ‖φ (xBar + t • v) - φ xBar - L (t • v)‖ +
            ‖φ (xBar + t • u) - φ xBar - L (t • u)‖ := by
          rw [hrew]
          exact norm_sub_le _ _
      _ < t * (η / 4) + t * (η / 4) :=
          add_lt_add_of_lt_of_le htv_taylor (htu_taylor.trans
            (mul_le_mul_of_nonneg_left hεu.le ht.le))
      _ = t * (η / 2) := by ring
  have hL_diff : ‖L u - L v‖ < η / 2 := by
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le] at hL_diff_t
    exact lt_of_mul_lt_mul_left hL_diff_t ht.le
  refine ⟨xNext, hx_diff, ?_⟩
  have hfinal : yNext - L xNext = L u - L v := by
    dsimp [xNext]
    rw [← hLu_eq, map_add, map_add]
    abel
  rwa [hfinal]

/-- If `φ : X → Y` from a real Banach space `X` to a real normed space `Y` is Fréchet differentiable
at `xBar` and satisfies the directional preimage subregularity bound
`Metric.infEDist xBar (φ ⁻¹' {y}) ≤ ENNReal.ofReal κ * ENNReal.ofReal ‖φ xBar - y‖` for all `y`
near `φ xBar`, then `Set.range (fderiv ℝ φ xBar)` is closed in `Y`. -/
theorem isClosed_range_fderiv_of_infEDist_preimage_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {xBar : X} (hdiff : DifferentiableAt ℝ φ xBar)
    (hsub : ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ y : Y, ‖y - φ xBar‖ < r →
      Metric.infEDist xBar (φ ⁻¹' {y}) ≤ ENNReal.ofReal κ * ENNReal.ofReal ‖φ xBar - y‖) :
    IsClosed (Set.range (fderiv ℝ φ xBar)) := by
  obtain ⟨κ, hκ, r, hr, Hsub⟩ := hsub
  set L : X →L[ℝ] Y := fderiv ℝ φ xBar
  rw [← closure_subset_iff_isClosed]
  intro y₀ hy₀
  have hy_seq : ∀ k : ℕ, ∃ y ∈ Set.range L, ‖y - y₀‖ < (1 / 2 : ℝ) ^ (k + 3) := fun k ↦ by
    obtain ⟨y, hyL, hyd⟩ := Metric.mem_closure_iff.mp hy₀ ((1 / 2 : ℝ) ^ (k + 3)) (by positivity)
    rw [dist_comm, dist_eq_norm] at hyd
    exact ⟨y, hyL, hyd⟩
  choose y hyL hy_norm using hy_seq
  have hy_step : ∀ k : ℕ, ‖y (k + 1) - y k‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    calc
      ‖y (k + 1) - y k‖ = ‖(y (k + 1) - y₀) - (y k - y₀)‖ := by congr 1; abel
      _ ≤ ‖y (k + 1) - y₀‖ + ‖y k - y₀‖ := norm_sub_le _ _
      _ < (1 / 2 : ℝ) ^ (k + 4) + (1 / 2 : ℝ) ^ (k + 3) :=
          add_lt_add (hy_norm (k + 1)) (hy_norm k)
      _ < (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_add (1 / 2 : ℝ) (k + 1) 3, pow_add (1 / 2 : ℝ) (k + 1) 2]
          have hpow : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
          nlinarith
  obtain ⟨x₀_init, hx₀_init⟩ := hyL 0
  have hstep : ∀ (k : ℕ) (xCur : X),
      ‖y k - L xCur‖ < (1 / 2 : ℝ) ^ (k + 1) →
      ∃ xNext : X, ‖xNext - xCur‖ < 3 * κ * (1 / 2 : ℝ) ^ (k + 1) ∧
        ‖y (k + 1) - L xNext‖ < (1 / 2 : ℝ) ^ (k + 2) := by
    intro k xCur hx_cur
    obtain ⟨xNext, h1, h2⟩ := exists_next_fderiv_approx_of_infEDist_preimage_le
      hdiff hκ hr Hsub (hyL (k + 1)) (by positivity : 0 < (1 / 2 : ℝ) ^ (k + 1))
      (hy_step k) hx_cur
    refine ⟨xNext, h1, ?_⟩
    convert h2 using 1
    ring
  let state (k : ℕ) := { x : X // ‖y k - L x‖ < (1 / 2 : ℝ) ^ (k + 1) }
  let nextState : ∀ (k : ℕ) (s : state k),
      { s' : state (k + 1) // ‖s'.1 - s.1‖ < 3 * κ * (1 / 2 : ℝ) ^ (k + 1) } :=
    fun k s ↦
      let h := hstep k s.1 s.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩
  let seqState : ∀ k : ℕ, state k :=
    Nat.rec ⟨x₀_init, by simp [hx₀_init]⟩ (fun k s ↦ (nextState k s).1)
  let x : ℕ → X := fun k ↦ (seqState k).1
  have hx_approx : ∀ k : ℕ, ‖y k - L (x k)‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ (seqState k).2
  have hx_dist : ∀ k : ℕ, dist (x k) (x (k + 1)) ≤ (3 * κ / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hlt : ‖x (k + 1) - x k‖ < 3 * κ * (1 / 2 : ℝ) ^ (k + 1) := (nextState k (seqState k)).2
    rw [dist_comm, dist_eq_norm]
    refine hlt.le.trans_eq ?_
    rw [pow_succ]
    ring
  have hcauchy : CauchySeq x :=
    cauchySeq_of_le_geometric (1 / 2) (3 * κ / 2) (by norm_num) hx_dist
  obtain ⟨xLim, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLx_lim : Tendsto (fun k ↦ L (x k)) atTop (𝓝 (L xLim)) :=
    (L.continuous.tendsto xLim).comp hx_lim
  have hy_lim : Tendsto y atTop (𝓝 y₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hy_norm k).le) ?_
    refine Tendsto.congr (fun k ↦ by rw [pow_add]) ?_
    have hlim0 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ((1 / 2 : ℝ) ^ 3)
    rwa [zero_mul] at hlim0
  have hdiff_lim : Tendsto (fun k ↦ y k - L (x k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hx_approx k).le) ?_
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hLx_lim' : Tendsto (fun k ↦ L (x k)) atTop (𝓝 y₀) := by
    have h := hy_lim.sub hdiff_lim
    simpa [sub_sub_cancel] using h
  exact ⟨xLim, tendsto_nhds_unique hLx_lim hLx_lim'⟩

/-- If `φ : X → Y` from a real Banach space `X` to a real normed space `Y` is Fréchet differentiable
at `xBar` and metrically regular at `xBar`, then `fderiv ℝ φ xBar` is surjective. -/
theorem surjective_fderiv_of_isMetricallyRegularSingleAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {xBar : X} (hdiff : DifferentiableAt ℝ φ xBar)
    (hreg : IsMetricallyRegularSingleAt φ xBar) :
    Function.Surjective (fderiv ℝ φ xBar) := by
  set L : X →L[ℝ] Y := fderiv ℝ φ xBar
  obtain ⟨κ, hκ, r₁, hr₁, r₂, hr₂, Hball⟩ := isMetricallyRegularSingleAt_iff_ball.mp hreg
  have hclosed : IsClosed (Set.range L) := by
    refine isClosed_range_fderiv_of_infEDist_preimage_le hdiff ⟨κ, hκ, r₂, hr₂, fun y hy ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball (φ xBar) r₂ := by rwa [Metric.mem_ball, dist_eq_norm]
    have h := Hball xBar (Metric.mem_ball_self hr₁) y hy_ball
    rwa [edist_dist, dist_comm, dist_eq_norm] at h
  obtain ⟨κ', hκ', r₁', hr₁', r₂', hr₂', Hsol⟩ :=
    VariationalAnalysis.isMetricallyRegularAt_iff_ball.mp
      (isMetricallyRegularSingleAt_iff_isMetricallyRegularAt.mp hreg)
  intro v
  suffices hv_cl : v ∈ closure (Set.range L) by
    rwa [hclosed.closure_eq] at hv_cl
  rw [Metric.mem_closure_iff]
  intro ε hε
  set η : ℝ := ε / (2 * (κ' * (‖v‖ + 1)))
  have hη : 0 < η := div_pos hε (by positivity)
  have h_littleo : ∀ᶠ w : X in 𝓝 0, ‖φ (xBar + w) - φ xBar - L w‖ ≤ η * ‖w‖ := by
    have hf := hdiff.hasFDerivAt.isLittleO.bound hη
    have hshift : Tendsto (fun w : X ↦ xBar + w) (𝓝 0) (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (tendsto_id (x := 𝓝 (0 : X)))
    filter_upwards [hshift.eventually hf] with w hw
    simpa [add_sub_cancel_left] using hw
  obtain ⟨δ, hδ, h_taylor⟩ := Metric.eventually_nhds_iff.mp h_littleo
  set M : ℝ := max ((‖v‖ + 1) / r₂') (κ' * (‖v‖ + 1) / δ) + 1
  have hM : 0 < M := by positivity
  set t : ℝ := 1 / M
  have ht : 0 < t := by positivity
  have htv_ball : φ xBar + t • v ∈ Metric.ball (φ xBar) r₂' := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hltM : (‖v‖ + 1) / r₂' < M := (le_max_left _ _).trans_lt (lt_add_one _)
    have h1 : t * ‖v‖ < t * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) ht
    have h2 : t * (‖v‖ + 1) < r₂' := by
      dsimp [t]
      rw [one_div_mul_eq_div, div_lt_iff₀ hM]
      exact (div_lt_iff₀ hr₂').mp hltM |>.trans_eq (mul_comm M r₂')
    exact h1.trans h2
  obtain ⟨z, hz_eq, hz_norm⟩ := Hsol xBar (Metric.mem_ball_self hr₁') (φ xBar + t • v) htv_ball
  have hz_norm' : ‖z - xBar‖ ≤ κ' * (t * ‖v‖) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hz_norm
    exact hz_norm
  have hz_lt_δ : ‖z - xBar‖ < δ := by
    have hltM : κ' * (‖v‖ + 1) / δ < M := (le_max_right _ _).trans_lt (lt_add_one _)
    calc
      ‖z - xBar‖ ≤ κ' * (t * ‖v‖) := hz_norm'
      _ < κ' * (t * (‖v‖ + 1)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_one ‖v‖) ht) hκ'
      _ = (κ' * (‖v‖ + 1)) / M := by dsimp [t]; ring
      _ < δ := by
          rw [div_lt_iff₀ hM]
          exact ((div_lt_iff₀ hδ).mp hltM).trans_eq (mul_comm M δ)
  have htaylor_z : ‖φ z - φ xBar - L (z - xBar)‖ ≤ η * ‖z - xBar‖ := by
    have h := h_taylor (y := z - xBar) (by rwa [dist_zero_right])
    simpa [add_sub_cancel] using h
  refine ⟨L (t⁻¹ • (z - xBar)), ⟨t⁻¹ • (z - xBar), rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hmul : t * ‖v - L (t⁻¹ • (z - xBar))‖ ≤ η * (κ' * (t * ‖v‖)) := by
    have hrew : t • (v - L (t⁻¹ • (z - xBar))) = φ z - φ xBar - L (z - xBar) := by
      rw [smul_sub, map_smul, smul_inv_smul₀ ht.ne', hz_eq, add_sub_cancel_left]
    calc
      t * ‖v - L (t⁻¹ • (z - xBar))‖
        = ‖t • (v - L (t⁻¹ • (z - xBar)))‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ = ‖φ z - φ xBar - L (z - xBar)‖ := by rw [hrew]
      _ ≤ η * ‖z - xBar‖ := htaylor_z
      _ ≤ η * (κ' * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hz_norm' hη.le
  have hbound : ‖v - L (t⁻¹ • (z - xBar))‖ ≤ η * (κ' * ‖v‖) := by
    refine le_of_mul_le_mul_left ?_ ht
    linarith
  have hlt_eps : η * (κ' * ‖v‖) < ε := by
    dsimp [η]
    have hden : 0 < 2 * (κ' * (‖v‖ + 1)) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have : κ' * ‖v‖ < κ' * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hκ'
    nlinarith
  exact hbound.trans_lt hlt_eps

/-- Openness of the locus of metric regularity under continuity at the reference point: if
`g : X → Y` is metrically regular at `xBar` and continuous at `xBar`, then `g` is metrically
regular at every `x` in an open ball around `xBar`. -/
theorem eventually_isMetricallyRegularSingleAt_of_continuousAt
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {g : X → Y} {xBar : X} (hreg : IsMetricallyRegularSingleAt g xBar)
    (hcont : ContinuousAt g xBar) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, IsMetricallyRegularSingleAt g x := by
  obtain ⟨κ, hκ, U, hU, V, hV, H⟩ := isMetricallyRegularSingleAt_iff.mp hreg
  have hU_int : interior U ∈ 𝓝 xBar := interior_mem_nhds.mpr hU
  have hV_int : g ⁻¹' interior V ∈ 𝓝 xBar :=
    hcont.preimage_mem_nhds (interior_mem_nhds.mpr hV)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_int hV_int)
  refine ⟨δ, hδ, fun x hx ↦ isMetricallyRegularSingleAt_iff.mpr ?_⟩
  obtain ⟨hxU, hxV⟩ := hsub hx
  exact ⟨κ, hκ, interior U, isOpen_interior.mem_nhds hxU, interior V,
    isOpen_interior.mem_nhds hxV, fun z hz y hy ↦
      H z (interior_subset hz) y (interior_subset hy)⟩

/-- Metric regularity of `g` at `xBar` passes to the product mapping `(x, r) ↦ (g x, r)` at
`(xBar, r₀)` for any `r₀ : ℝ`. -/
theorem isMetricallyRegularSingleAt_prodMap_id
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {g : X → Y} {xBar : X} (hreg : IsMetricallyRegularSingleAt g xBar) (r₀ : ℝ) :
    IsMetricallyRegularSingleAt (fun p : X × ℝ ↦ (g p.1, p.2)) (xBar, r₀) := by
  obtain ⟨κ, hκ, r₁, hr₁, r₂, hr₂, H⟩ := isMetricallyRegularSingleAt_iff_ball.mp hreg
  refine isMetricallyRegularSingleAt_iff_ball.mpr
    ⟨max κ 1, lt_of_lt_of_le zero_lt_one (le_max_right κ 1), r₁, hr₁, r₂, hr₂, ?_⟩
  rintro ⟨x, s⟩ hxs ⟨y, t⟩ hyt
  have hx : x ∈ Metric.ball xBar r₁ :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hxs))
  have hy : y ∈ Metric.ball (g xBar) r₂ :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hyt))
  set B : ℝ≥0∞ := ENNReal.ofReal (max κ 1) * edist (y, t) (g x, s)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  have h1 : Metric.infEDist x (g ⁻¹' {y}) < B + ε := by
    have hle1 : ENNReal.ofReal κ ≤ ENNReal.ofReal (max κ 1) :=
      ENNReal.ofReal_le_ofReal (le_max_left κ 1)
    have hle2 : edist y (g x) ≤ edist (y, t) (g x, s) := le_max_left _ _
    exact (H x hx y hy).trans_lt
      ((mul_le_mul hle1 hle2 zero_le zero_le).trans_lt (ENNReal.lt_add_right (by
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hε_pos.ne'))
  obtain ⟨z, hzy, hxz⟩ := Metric.infEDist_lt_iff.mp h1
  have hzt_mem : (z, t) ∈ (fun p : X × ℝ ↦ (g p.1, p.2)) ⁻¹' {(y, t)} := by
    simp [show g z = y from hzy]
  have hst : edist s t ≤ B := by
    calc
      edist s t = 1 * edist t s := by rw [one_mul, edist_comm]
      _ ≤ ENNReal.ofReal (max κ 1) * edist (y, t) (g x, s) := by
          refine mul_le_mul ?_ (le_max_right _ _) zero_le zero_le
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_right κ 1)
  calc
    Metric.infEDist (x, s) ((fun p : X × ℝ ↦ (g p.1, p.2)) ⁻¹' {(y, t)})
      ≤ edist (x, s) (z, t) := Metric.infEDist_le_edist_of_mem hzt_mem
    _ = max (edist x z) (edist s t) := rfl
    _ ≤ B + ε := max_le hxz.le (hst.trans le_self_add)

end DerivativeClosedRange

/-! ### Linearized Preimage Distance Bounds under Second-Category Range -/

section SecondCategoryLinearOpenness

/-- Geometric-series exact right-inverse step: if `L : X →L[ℝ] Y` from a real Banach space `X`
approximates every `y : Y` within `(1 / 2) * ‖y‖` using norms bounded by `C * ‖y‖`, then every
`y : Y` admits an exact preimage `x` with `‖x‖ ≤ (2 * C + 1) * ‖y‖`. -/
private theorem exists_preimage_norm_le_of_half_approx
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (happr : ∀ y : Y, ∃ x : X, ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    ∀ y : Y, ∃ x : X, L x = y ∧ ‖x‖ ≤ (2 * C + 1) * ‖y‖ := by
  choose g hg_err hg_norm using happr
  let h : Y → Y := fun y ↦ y - L (g y)
  intro y
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ']
      calc
        ‖h (h^[n] y)‖ ≤ (1 / 2 : ℝ) * ‖h^[n] y‖ := hg_err (h^[n] y)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by rw [pow_succ']; ring
  let u : ℕ → X := fun n ↦ g (h^[n] y)
  have ule : ∀ n : ℕ, ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := fun n ↦ by
    calc
      ‖u n‖ ≤ C * ‖h^[n] y‖ := hg_norm (h^[n] y)
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnle n) hC
      _ = (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n ↦ ‖u n‖ :=
    .of_nonneg_of_le (fun n ↦ norm_nonneg _) ule
      (Summable.mul_right _ summable_geometric_two)
  have su : Summable u := sNu.of_norm
  let x : X := ∑' n, u n
  have hx_norm : ‖x‖ ≤ (2 * C + 1) * ‖y‖ := by
    calc
      ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm sNu
      _ ≤ ∑' n, (1 / 2 : ℝ) ^ n * (C * ‖y‖) :=
          sNu.tsum_le_tsum ule (Summable.mul_right _ summable_geometric_two)
      _ = (∑' n, (1 / 2 : ℝ) ^ n) * (C * ‖y‖) := tsum_mul_right
      _ = 2 * C * ‖y‖ := by rw [tsum_geometric_two, mul_assoc]
      _ ≤ (2 * C + 1) * ‖y‖ := by linarith [norm_nonneg y]
  have fsumeq : ∀ n : ℕ, L (∑ i ∈ Finset.range n, u i) = y - h^[n] y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply', sub_add]
  have L₁ : Tendsto (fun n ↦ L (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (L x)) :=
    (L.continuous.tendsto x).comp su.hasSum.tendsto_sum_nat
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n ↦ y - h^[n] y) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.sub <|
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) hnle <| by
          simpa using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖y‖
  exact ⟨x, tendsto_nhds_unique L₁ L₂, hx_norm⟩

/-- Banach–Schauder surjectivity from non-meagre range: if `L : X →L[ℝ] Y` from a real Banach
space `X` has non-meagre range (`¬ IsMeagre (Set.range L)`), then `L` is surjective. -/
private theorem surjective_of_not_isMeagre_range
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X →L[ℝ] Y} (hmeagre : ¬ IsMeagre (Set.range L)) :
    Function.Surjective L := by
  have hcov : Set.range L = ⋃ n : ℕ, L '' Metric.ball 0 ((n : ℝ) + 1) := by
    refine Subset.antisymm (fun y ⟨x, hx⟩ ↦ ?_) (iUnion_subset fun _ ↦ image_subset_range _ _)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.mpr ⟨n, x, ?_, hx⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans (lt_add_one _)
  have hnot_all : ¬ ∀ n : ℕ, IsMeagre (L '' Metric.ball 0 ((n : ℝ) + 1)) := by
    intro hall
    exact hmeagre (hcov ▸ isMeagre_iUnion hall)
  push Not at hnot_all
  obtain ⟨n, hn_not_meagre⟩ := hnot_all
  set R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by positivity
  have hnot_nd : ¬ IsNowhereDense (L '' Metric.ball 0 R) := fun hnd ↦ hn_not_meagre hnd.isMeagre
  have hint_ne : (interior (closure (L '' Metric.ball 0 R))).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hcl_nd : IsNowhereDense (closure (L '' Metric.ball 0 R)) :=
      (isClosed_closure.isNowhereDense_iff).mpr hemp
    exact hnot_nd (hcl_nd.mono subset_closure)
  obtain ⟨a, ha_int⟩ := hint_ne
  obtain ⟨ε, hε, hball_a⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int)
  have hball_zero : Metric.ball (0 : Y) ε ⊆ closure (L '' Metric.ball 0 (2 * R)) := by
    intro z hz
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have haz : a + z ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have ha0 : a ∈ Metric.ball a ε := Metric.mem_ball_self hε
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hd₁⟩ := Metric.mem_closure_iff.mp (hball_a haz) (δ / 2) (half_pos hδ)
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hd₂⟩ := Metric.mem_closure_iff.mp (hball_a ha0) (δ / 2) (half_pos hδ)
    refine ⟨L (x₁ - x₂), ⟨x₁ - x₂, ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hx₁ hx₂ ⊢
      calc
        ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le _ _
        _ < R + R := add_lt_add hx₁ hx₂
        _ = 2 * R := by ring
    · rw [dist_eq_norm] at hd₁ hd₂
      rw [dist_eq_norm, map_sub]
      have hrew : z - (L x₁ - L x₂) = (a + z - L x₁) - (a - L x₂) := by abel
      calc
        ‖z - (L x₁ - L x₂)‖ ≤ ‖a + z - L x₁‖ + ‖a - L x₂‖ := by
            rw [hrew]; exact norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hd₁ hd₂
        _ = δ := add_halves δ
  have happr :
      ∀ y : Y, ∃ x : X, ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ (4 * R / ε) * ‖y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, by simp, by simp⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set c : ℝ := (ε / 2) / ‖y‖
      have hc : 0 < c := div_pos (half_pos hε) hy_pos
      have hcy_ball : c • y ∈ Metric.ball (0 : Y) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
        dsimp [c]
        rw [div_mul_cancel₀ _ hy_pos.ne']
        exact half_lt_self hε
      obtain ⟨_, ⟨x', hx', rfl⟩, hd'⟩ :=
        Metric.mem_closure_iff.mp (hball_zero hcy_ball) (ε / 4) (by positivity)
      rw [Metric.mem_ball, dist_zero_right] at hx'
      rw [dist_eq_norm] at hd'
      refine ⟨c⁻¹ • x', ?_, ?_⟩
      · have hrew : y - L (c⁻¹ • x') = c⁻¹ • (c • y - L x') := by
          rw [map_smul, smul_sub, inv_smul_smul₀ hc.ne']
        rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        calc
          c⁻¹ * ‖c • y - L x'‖ ≤ c⁻¹ * (ε / 4) :=
              mul_le_mul_of_nonneg_left hd'.le (inv_nonneg.mpr hc.le)
          _ = (1 / 2 : ℝ) * ‖y‖ := by
              dsimp [c]
              field_simp [hε.ne', hy_pos.ne']
              ring
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        calc
          c⁻¹ * ‖x'‖ ≤ c⁻¹ * (2 * R) :=
              mul_le_mul_of_nonneg_left hx'.le (inv_nonneg.mpr hc.le)
          _ = (4 * R / ε) * ‖y‖ := by
              dsimp [c]
              field_simp [hε.ne', hy_pos.ne']
              ring
  intro y
  obtain ⟨x, hx_eq, -⟩ :=
    exists_preimage_norm_le_of_half_approx L (by positivity) happr y
  exact ⟨x, hx_eq⟩

/-- Linear preimage `infEDist` bound from a norm-bounded right inverse of `L : X →L[ℝ] Y`. -/
private theorem infEDist_preimage_le_of_exists_preimage_norm_le
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X →L[ℝ] Y} {μ : ℝ} (hμ : 0 < μ)
    (hpre : ∀ w : Y, ∃ z : X, L z = w ∧ ‖z‖ ≤ μ * ‖w‖) (u : X) (v : Y) :
    Metric.infEDist u (L ⁻¹' {v}) ≤ ENNReal.ofReal μ * ENNReal.ofReal ‖L u - v‖ := by
  obtain ⟨z, hz_eq, hz_norm⟩ := hpre (v - L u)
  have huz : u + z ∈ L ⁻¹' {v} := by
    simp [map_add, hz_eq]
  calc
    Metric.infEDist u (L ⁻¹' {v}) ≤ edist u (u + z) := Metric.infEDist_le_edist_of_mem huz
    _ = ENNReal.ofReal ‖z‖ := by
        rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg]
    _ ≤ ENNReal.ofReal (μ * ‖v - L u‖) := ENNReal.ofReal_le_ofReal hz_norm
    _ = ENNReal.ofReal μ * ENNReal.ofReal ‖L u - v‖ := by
        rw [norm_sub_rev, ENNReal.ofReal_mul hμ.le]

/-- If `X` and `Y` are real Banach spaces and `Set.range (fderiv ℝ φ xBar)` is non-meagre (of the
second category), then there exists `μ₀ > 0` such that
`infEDist u ((fderiv ℝ φ xBar) ⁻¹' {v}) ≤`
`ENNReal.ofReal μ₀ * ENNReal.ofReal ‖fderiv ℝ φ xBar u - v‖`
for all `u : X` and `v : Y`. -/
theorem exists_infEDist_preimage_fderiv_le_of_not_isMeagre
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : X → Y} {xBar : X} (hmeagre : ¬ IsMeagre (Set.range (fderiv ℝ φ xBar))) :
    ∃ μ₀ > (0 : ℝ), ∀ (u : X) (v : Y),
      Metric.infEDist u ((fderiv ℝ φ xBar) ⁻¹' {v}) ≤
        ENNReal.ofReal μ₀ * ENNReal.ofReal ‖fderiv ℝ φ xBar u - v‖ := by
  have hsurj : Function.Surjective (fderiv ℝ φ xBar) := surjective_of_not_isMeagre_range hmeagre
  obtain ⟨μ₀, hμ₀, hpre⟩ := (fderiv ℝ φ xBar).exists_preimage_norm_le hsurj
  exact ⟨μ₀, hμ₀, infEDist_preimage_le_of_exists_preimage_norm_le hμ₀ hpre⟩

/-- If `φ : X → Y` between real Banach spaces is $C^1$ at `xBar` (`ContDiffAt ℝ 1 φ xBar`) and
`Set.range (fderiv ℝ φ xBar)` is non-meagre, then there exist `μ > 0` and `δ > 0` such that
`Metric.infEDist u ((fderiv ℝ φ x) ⁻¹' {v}) ≤`
`ENNReal.ofReal μ * ENNReal.ofReal ‖fderiv ℝ φ x u - v‖`
for all `x ∈ Metric.ball xBar δ`, `u : X`, and `v : Y`. -/
theorem exists_ball_infEDist_preimage_fderiv_le_of_contDiffAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : X → Y} {xBar : X} (hφ : ContDiffAt ℝ 1 φ xBar)
    (hmeagre : ¬ IsMeagre (Set.range (fderiv ℝ φ xBar))) :
    ∃ μ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ, ∀ (u : X) (v : Y),
        Metric.infEDist u ((fderiv ℝ φ x) ⁻¹' {v}) ≤
          ENNReal.ofReal μ * ENNReal.ofReal ‖fderiv ℝ φ x u - v‖ := by
  set L₀ : X →L[ℝ] Y := fderiv ℝ φ xBar
  have hsurj : Function.Surjective L₀ := surjective_of_not_isMeagre_range hmeagre
  obtain ⟨μ₀, hμ₀, hpre₀⟩ := L₀.exists_preimage_norm_le hsurj
  have hcont_fderiv : ContinuousAt (fderiv ℝ φ) xBar :=
    ContDiffAt.continuousAt_fderiv hφ one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont_fderiv.preimage_mem_nhds (Metric.ball_mem_nhds L₀ (by positivity : 0 < (2 * μ₀)⁻¹)))
  refine ⟨2 * μ₀ + 1, by positivity, δ, hδ, fun x hx u v ↦ ?_⟩
  have hnorm_diff : ‖fderiv ℝ φ x - L₀‖ ≤ (2 * μ₀)⁻¹ := by
    have := Metric.mem_ball.mp (hball hx)
    rw [dist_eq_norm] at this
    exact this.le
  have happr : ∀ y : Y, ∃ z : X,
      ‖y - fderiv ℝ φ x z‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖z‖ ≤ μ₀ * ‖y‖ := fun y ↦ by
    obtain ⟨z, hz_eq, hz_norm⟩ := hpre₀ y
    refine ⟨z, ?_, hz_norm⟩
    have hrew : y - fderiv ℝ φ x z = -(fderiv ℝ φ x - L₀) z := by
      simp [hz_eq]
    calc
      ‖y - fderiv ℝ φ x z‖ = ‖(fderiv ℝ φ x - L₀) z‖ := by rw [hrew, norm_neg]
      _ ≤ ‖fderiv ℝ φ x - L₀‖ * ‖z‖ := (fderiv ℝ φ x - L₀).le_opNorm z
      _ ≤ (2 * μ₀)⁻¹ * (μ₀ * ‖y‖) :=
          mul_le_mul hnorm_diff hz_norm (norm_nonneg z) (by positivity)
      _ = (1 / 2 : ℝ) * ‖y‖ := by field_simp [hμ₀.ne']
  have hpre_x := exists_preimage_norm_le_of_half_approx (fderiv ℝ φ x) hμ₀.le happr
  exact infEDist_preimage_le_of_exists_preimage_norm_le (by positivity) hpre_x u v

end SecondCategoryLinearOpenness

end Papers.arxiv_2210_00307
