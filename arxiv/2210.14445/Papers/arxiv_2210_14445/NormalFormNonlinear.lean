module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.NormalFormDerivation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-`C^2` Persistence and Normal-Form Conjugacy

This module extends `NormalFormDerivation` (`\S 2`–`\S 2.1` of `arXiv:2210.14445v1`) from the
leading-order piecewise-linear truncation to full continuous piecewise-`C^2` maps near
`(η, u, v) = (0, 0, 0)`:

1. Quadratic Taylor remainder `isBigO_sub_fderiv_sq_of_contDiffAt_two` and extraction of
   `IsGeneralBCBMap` from continuous piecewise-`C^2` data (`isGeneralBCBMap_of_piecewiseC2`).
2. `O(η^2)` asymptotic expansions (`\eqref{eq:xLyL}`–`\eqref{eq:xRyR}`) for fixed-point branches
   of any `IsGeneralBCBMap`, plus existence and uniqueness of `C^2` branches via the implicit
   function theorem (`exists_unique_{left,right}PieceFixedBranch_of_contDiffAt`,
   `piecewiseC2_fixedPt_cases_near_zero`).
3. Full `O(‖(η, x, y)‖^2)` normalizing conjugacy (`\eqref{eq:coordinateChange}` →
   `\eqref{eq:bcnf}`) for any `IsGeneralBCBMap` (`normalizingCoordChange_conj_isGeneralBCBMap`,
   `normalizingCoordChange_conj_bcnf_of_transverse`).

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 2 and Section 2.1,
  `\eqref{eq:fGeneral}`–`\eqref{eq:coordinateChange}` (lines 189–284).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Filter Topology Asymptotics

open scoped ContDiff

/-! ### 1. Piecewise-`C^2` Remainder and Linearization Extraction (`\eqref{eq:fGeneral}`) -/

/-- Any `C^2` map `g : E → F` at `x₀` agrees with its first-order Taylor expansion up to
`O(‖y - x₀‖^2)` near `x₀`. -/
theorem isBigO_sub_fderiv_sq_of_contDiffAt_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x₀ : E} (hg : ContDiffAt ℝ 2 g x₀) :
    (fun y ↦ g y - g x₀ - fderiv ℝ g x₀ (y - x₀)) =O[𝓝 x₀] fun y ↦ ‖y - x₀‖ ^ 2 := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ g) x₀ := by
    simpa using hg.fderiv_right (m := 1) (by norm_num)
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ g) x₀ := hdf.differentiableAt (by norm_num)
  have hbig : (fun y ↦ fderiv ℝ g y - fderiv ℝ g x₀) =O[𝓝 x₀] fun y ↦ y - x₀ :=
    hdiff_df.isBigO_sub
  obtain ⟨C, hC_ev⟩ := hbig.bound
  rw [Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ₁, hδ₁, hC_ball⟩ := hC_ev
  have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rw [Metric.eventually_nhds_iff] at hdiff_ev
  obtain ⟨r, hr_pos, hr_sub⟩ := hdiff_ev
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ r, lt_min hδ₁ hr_pos, fun y hy ↦ ?_⟩
  have hy_lt_δ : dist y x₀ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_lt_r : dist y x₀ < r := lt_of_lt_of_le hy (min_le_right _ _)
  have hs_diff : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖, DifferentiableAt ℝ g z := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    exact hr_sub (lt_of_le_of_lt hz (by simpa [dist_eq_norm] using hy_lt_r))
  have hs_bound : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖,
      ‖fderiv ℝ g z - fderiv ℝ g x₀‖ ≤ max C 0 * ‖y - x₀‖ := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    have hz_δ : dist z x₀ < δ₁ := lt_of_le_of_lt hz (by simpa [dist_eq_norm] using hy_lt_δ)
    have hcz : ‖fderiv ℝ g z - fderiv ℝ g x₀‖ ≤ C * ‖z - x₀‖ := by simpa using hC_ball hz_δ
    have h1 : C * ‖z - x₀‖ ≤ max C 0 * ‖z - x₀‖ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
    have h2 : max C 0 * ‖z - x₀‖ ≤ max C 0 * ‖y - x₀‖ :=
      mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) (le_max_right C 0)
    exact hcz.trans (h1.trans h2)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ g x₀)
    hs_diff hs_bound (convex_closedBall x₀ ‖y - x₀‖)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (le_of_eq (dist_eq_norm y x₀)))
  have hnorm_sq : ‖‖y - x₀‖ ^ 2‖ = ‖y - x₀‖ * ‖y - x₀‖ := by
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  rw [hnorm_sq]
  linarith

private def linearMap2 (a11 a12 a21 a22 : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a11 • ContinuousLinearMap.fst ℝ ℝ ℝ + a12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a21 • ContinuousLinearMap.fst ℝ ℝ ℝ + a22 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linearMap2_apply (a11 a12 a21 a22 x y : ℝ) :
    linearMap2 a11 a12 a21 a22 (x, y) = (a11 * x + a12 * y, a21 * x + a22 * y) := by
  simp [linearMap2]

private lemma isInvertible_linearMap2 {a11 a12 a21 a22 : ℝ}
    (hdet : a11 * a22 - a12 * a21 ≠ 0) :
    (linearMap2 a11 a12 a21 a22).IsInvertible := by
  let D : ℝ := a11 * a22 - a12 * a21
  have hD : D ≠ 0 := hdet
  let L := linearMap2 a11 a12 a21 a22
  let R := linearMap2 (a22 / D) (-a12 / D) (-a21 / D) (a11 / D)
  refine ⟨{ (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) with
    invFun := R
    left_inv := fun ⟨x, y⟩ ↦ by
      simp only [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe,
        L, R, linearMap2_apply, Prod.mk.injEq]
      constructor
      · field_simp [hD]; dsimp only [D]; ring
      · field_simp [hD]; dsimp only [D]; ring
    right_inv := fun ⟨x, y⟩ ↦ by
      simp only [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe,
        L, R, linearMap2_apply, Prod.mk.injEq]
      constructor
      · field_simp [hD]; dsimp only [D]; ring
      · field_simp [hD]; dsimp only [D]; ring
    continuous_toFun := L.continuous
    continuous_invFun := R.continuous }, rfl⟩

/-- Linearization coefficients extracted from the left and right `C^2` pieces of
`\eqref{eq:fGeneral}` at `(η, (u, v)) = (0, (0, 0))`. -/
def piecewiseC2LinearPart (fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : GeneralBCBLinearPart :=
  let DL := fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0))
  let DR := fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0))
  { aL11 := (DL (0, (1, 0))).1
    aL21 := (DL (0, (1, 0))).2
    aR11 := (DR (0, (1, 0))).1
    aR21 := (DR (0, (1, 0))).2
    a12 := (DL (0, (0, 1))).1
    a22 := (DL (0, (0, 1))).2
    b1 := (DL (1, (0, 0))).1
    b2 := (DL (1, (0, 0))).2 }

lemma piecewiseC2LinearPart_def (fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    piecewiseC2LinearPart fL fR =
      let DL := fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0))
      let DR := fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0))
      { aL11 := (DL (0, (1, 0))).1
        aL21 := (DL (0, (1, 0))).2
        aR11 := (DR (0, (1, 0))).1
        aR21 := (DR (0, (1, 0))).2
        a12 := (DL (0, (0, 1))).1
        a22 := (DL (0, (0, 1))).2
        b1 := (DL (1, (0, 0))).1
        b2 := (DL (1, (0, 0))).2 } := by
  delta piecewiseC2LinearPart; rfl

private lemma continuous_on_border_eq_of_piecewiseC2
    {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q) :
    ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), q.2.1 = 0 → fL q.1 q.2 = fR q.1 q.2 := by
  have hcontR : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) q :=
    (hgR.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun q hq ↦ hq.continuousAt
  refine (hcont.and hcontR).mono fun q ⟨hc_pw, hcR⟩ hq0 ↦ ?_
  let γ : ℝ → ℝ × (ℝ × ℝ) := fun ε ↦ (q.1, (ε, q.2.2))
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have hq_eq : q = (q.1, (0, q.2.2)) := by ext <;> simp [hq0]
    rw [hq_eq]
    have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
    exact (tendsto_const_nhds (x := q.1)).prodMk_nhds
      (hε.prodMk_nhds (tendsto_const_nhds (x := q.2.2)))
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (fun r : ℝ × (ℝ × ℝ) ↦ if r.2.1 ≤ 0 then fL r.1 r.2 else fR r.1 r.2) (γ ε) =
        fR (γ ε).1 (γ ε).2 :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      simp [γ, not_le.mpr hε]
  have ht1 := (hc_pw.tendsto.comp hγ).congr' hev_eq
  have ht2 := hcR.tendsto.comp hγ
  have hval : (if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) = fL q.1 q.2 := by
    simp [hq0]
  rw [hval] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma fderiv_piece_eq_basis_sum
    (D : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) (q : ℝ × (ℝ × ℝ)) :
    D q = q.1 • D (1, (0, 0)) + q.2.1 • D (0, (1, 0)) + q.2.2 • D (0, (0, 1)) := by
  have hdecomp : q = q.1 • (1, (0, 0)) + q.2.1 • (0, (1, 0)) + q.2.2 • (0, (0, 1)) := by
    ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [D.map_add, D.map_add, D.map_smul, D.map_smul, D.map_smul]

private lemma border_derivs_eq_of_piecewiseC2 {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hgL : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)))
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q) :
    fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)) (1, (0, 0)) =
      fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)) (1, (0, 0)) ∧
    fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)) (0, (0, 1)) =
      fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)) (0, (0, 1)) := by
  let FL : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ fL q.1 q.2
  let FR : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ fR q.1 q.2
  have hborder := continuous_on_border_eq_of_piecewiseC2 hgR hcont
  have hdiffL : DifferentiableAt ℝ FL (0, (0, 0)) := hgL.differentiableAt (by norm_num)
  have hdiffR : DifferentiableAt ℝ FR (0, (0, 0)) := hgR.differentiableAt (by norm_num)
  constructor
  · let γ : ℝ → ℝ × (ℝ × ℝ) := fun t ↦ (t, (0, 0))
    have hγL : HasFDerivAt γ
        ((ContinuousLinearMap.id ℝ ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk
        ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_const (0 : ℝ) 0))
    have hdL := (HasFDerivAt.comp (x := (0 : ℝ)) hdiffL.hasFDerivAt hγL).hasDerivAt
    have hdR := (HasFDerivAt.comp (x := (0 : ℝ)) hdiffR.hasFDerivAt hγL).hasDerivAt
    have hev : (fun t ↦ FL (γ t)) =ᶠ[𝓝 0] fun t ↦ FR (γ t) := by
      have hten : Tendsto γ (𝓝 0) (𝓝 (0, (0, 0))) := by
        simpa [γ] using hγL.continuousAt.tendsto
      exact (hten.eventually hborder).mono fun t ht ↦ ht rfl
    have heq := hdL.unique (hdR.congr_of_eventuallyEq hev)
    simpa [FL, FR] using heq
  · let γ : ℝ → ℝ × (ℝ × ℝ) := fun t ↦ (0, (0, t))
    have hγL : HasFDerivAt γ
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
      (hasFDerivAt_const (0 : ℝ) 0).prodMk
        ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_id 0))
    have hdL := (HasFDerivAt.comp (x := (0 : ℝ)) hdiffL.hasFDerivAt hγL).hasDerivAt
    have hdR := (HasFDerivAt.comp (x := (0 : ℝ)) hdiffR.hasFDerivAt hγL).hasDerivAt
    have hev : (fun t ↦ FL (γ t)) =ᶠ[𝓝 0] fun t ↦ FR (γ t) := by
      have hten : Tendsto γ (𝓝 0) (𝓝 (0, (0, 0))) := by
        simpa [γ] using hγL.continuousAt.tendsto
      exact (hten.eventually hborder).mono fun t ht ↦ ht rfl
    have heq := hdL.unique (hdR.congr_of_eventuallyEq hev)
    simpa [FL, FR] using heq

/-- Every continuous piecewise-`C^2` map `f` fixing `(0, 0)` at `η = 0` (`\eqref{eq:fGeneral}`)
satisfies `IsGeneralBCBMap (piecewiseC2LinearPart fL fR) f` near `(0, (0, 0))`. -/
theorem isGeneralBCBMap_of_piecewiseC2 {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (h0L : fL 0 (0, 0) = (0, 0)) (h0R : fR 0 (0, 0) = (0, 0))
    (hgL : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)))
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q) :
    let p := piecewiseC2LinearPart fL fR
    (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2 - generalLinearizedLeftPiece p q.1 q.2)
        =O[𝓝 (0, (0, 0))] (fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) ∧
      (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2 - generalLinearizedRightPiece p q.1 q.2)
        =O[𝓝 (0, (0, 0))] (fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) ∧
      IsGeneralBCBMap p (fun η z ↦ if z.1 ≤ 0 then fL η z else fR η z) := by
  intro p
  obtain ⟨hη_eq, hv_eq⟩ := border_derivs_eq_of_piecewiseC2 hgL hgR hcont
  have hfL_lin : ∀ q : ℝ × (ℝ × ℝ),
      fderiv ℝ (fun r : ℝ × (ℝ × ℝ) ↦ fL r.1 r.2) (0, (0, 0)) q =
        generalLinearizedLeftPiece p q.1 q.2 := by
    intro q
    rw [fderiv_piece_eq_basis_sum _ q, generalLinearizedLeftPiece_def]
    ext <;> simp [p, piecewiseC2LinearPart] <;> ring
  have hfR_lin : ∀ q : ℝ × (ℝ × ℝ),
      fderiv ℝ (fun r : ℝ × (ℝ × ℝ) ↦ fR r.1 r.2) (0, (0, 0)) q =
        generalLinearizedRightPiece p q.1 q.2 := by
    intro q
    rw [fderiv_piece_eq_basis_sum _ q, generalLinearizedRightPiece_def, ← hη_eq, ← hv_eq]
    ext <;> simp [p, piecewiseC2LinearPart] <;> ring
  have hsub0 : ∀ q : ℝ × (ℝ × ℝ), q - (0, (0, 0)) = q := fun q ↦
    Prod.ext (sub_zero _) (Prod.ext (sub_zero _) (sub_zero _))
  have hbigL : (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2 - generalLinearizedLeftPiece p q.1 q.2)
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    have ht := isBigO_sub_fderiv_sq_of_contDiffAt_two hgL
    refine ht.congr'
      (Filter.Eventually.of_forall fun q ↦ ?_) (Filter.Eventually.of_forall fun q ↦ ?_)
    · dsimp only
      have hzL : fL 0 (0, 0) = (0 : ℝ × ℝ) := h0L
      change fL q.1 q.2 - fL 0 (0, 0) -
          fderiv ℝ (fun r : ℝ × (ℝ × ℝ) ↦ fL r.1 r.2) (0, (0, 0)) (q - (0, (0, 0))) =
        fL q.1 q.2 - generalLinearizedLeftPiece p q.1 q.2
      rw [hzL, sub_zero, hsub0 q, hfL_lin q]
    · dsimp only
      rw [hsub0 q]
  have hbigR : (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2 - generalLinearizedRightPiece p q.1 q.2)
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    have ht := isBigO_sub_fderiv_sq_of_contDiffAt_two hgR
    refine ht.congr'
      (Filter.Eventually.of_forall fun q ↦ ?_) (Filter.Eventually.of_forall fun q ↦ ?_)
    · dsimp only
      have hzR : fR 0 (0, 0) = (0 : ℝ × ℝ) := h0R
      change fR q.1 q.2 - fR 0 (0, 0) -
          fderiv ℝ (fun r : ℝ × (ℝ × ℝ) ↦ fR r.1 r.2) (0, (0, 0)) (q - (0, (0, 0))) =
        fR q.1 q.2 - generalLinearizedRightPiece p q.1 q.2
      rw [hzR, sub_zero, hsub0 q, hfR_lin q]
    · dsimp only
      rw [hsub0 q]
  refine ⟨hbigL, hbigR, ?_⟩
  rw [isGeneralBCBMap_iff]
  obtain ⟨CL, hCL⟩ := hbigL.bound
  obtain ⟨CR, hCR⟩ := hbigR.bound
  refine Asymptotics.IsBigO.of_bound (max CL CR) ((hCL.and hCR).mono fun q ⟨h1, h2⟩ ↦ ?_)
  by_cases hq : q.2.1 ≤ 0
  · simp only [generalLinearizedMap_def, hq, ↓reduceIte]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left CL CR) (norm_nonneg _))
  · simp only [generalLinearizedMap_def, hq, ↓reduceIte]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right CL CR) (norm_nonneg _))

/-! ### 2. `O(η^2)` Fixed-Point Branches (`\eqref{eq:xLyL}`–`\eqref{eq:xRyR}`) -/

private lemma fixedPt_isBigO_of_linear_approx {a11 a12 a21 a22 b1 b2 : ℝ}
    (hΔ : (1 - a11) * (1 - a22) - a12 * a21 ≠ 0)
    {g : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hg : (fun q : ℝ × (ℝ × ℝ) ↦
        g q.1 q.2 - (a11 * q.2.1 + a12 * q.2.2 + b1 * q.1,
          a21 * q.2.1 + a22 * q.2.2 + b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2)
    {z : ℝ → ℝ × ℝ} (hz0 : Tendsto z (𝓝 0) (𝓝 (0, 0)))
    (hfix : ∀ᶠ η in 𝓝 0, g η (z η) = z η) :
    let Δ := (1 - a11) * (1 - a22) - a12 * a21
    let c := (1 - a22) * b1 + a12 * b2
    (fun η ↦ z η - (c * η / Δ, (a21 * b1 + (1 - a11) * b2) * η / Δ)) =O[𝓝 0]
      fun η ↦ η ^ 2 := by
  intro Δ c
  have hΔ' : Δ ≠ 0 := hΔ
  let Linv := linearMap2 ((1 - a22) / Δ) (a12 / Δ) (a21 / Δ) ((1 - a11) / Δ)
  let zlin : ℝ → ℝ × ℝ := fun η ↦
    (c * η / Δ, (a21 * b1 + (1 - a11) * b2) * η / Δ)
  have hcomp : ∀ η : ℝ,
      z η - zlin η =
        Linv (z η - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
          a21 * (z η).1 + a22 * (z η).2 + b2 * η)) := by
    intro η
    dsimp only [Linv, zlin]
    rw [linearMap2_apply]
    ext
    · simp only [Prod.fst_sub, Prod.snd_sub]; field_simp [hΔ']; dsimp only [Δ, c]; ring
    · simp only [Prod.fst_sub, Prod.snd_sub]; field_simp [hΔ']; dsimp only [Δ, c]; ring
  have hres_big : (fun η ↦ z η - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
      a21 * (z η).1 + a22 * (z η).2 + b2 * η)) =O[𝓝 0] fun η ↦ ‖(η, z η)‖ ^ 2 := by
    have hten : Tendsto (fun η : ℝ ↦ (η, z η)) (𝓝 0) (𝓝 (0, (0, 0))) :=
      tendsto_id.prodMk_nhds hz0
    obtain ⟨C, hC⟩ := hg.bound
    refine Asymptotics.IsBigO.of_bound C ((hfix.and (hten.eventually hC)).mono fun η ⟨hf, hb⟩ ↦ ?_)
    have heq : g η (z η) - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
        a21 * (z η).1 + a22 * (z η).2 + b2 * η) =
        z η - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
          a21 * (z η).1 + a22 * (z η).2 + b2 * η) := by rw [hf]
    rw [← heq]
    exact hb
  obtain ⟨Cr, hCr⟩ := hres_big.bound
  let M : ℝ := ‖Linv‖ * max Cr 0
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (le_max_right Cr 0)
  have hdiff_bd : ∀ᶠ η in 𝓝 0, ‖z η - zlin η‖ ≤ M * ‖(η, z η)‖ ^ 2 := by
    refine hCr.mono fun η hη ↦ ?_
    have h1 := Linv.le_opNorm (z η - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
      a21 * (z η).1 + a22 * (z η).2 + b2 * η))
    rw [← hcomp η] at h1
    have h2 : ‖z η - (a11 * (z η).1 + a12 * (z η).2 + b1 * η,
        a21 * (z η).1 + a22 * (z η).2 + b2 * η)‖ ≤ max Cr 0 * ‖(η, z η)‖ ^ 2 := by
      have hnorm : ‖‖(η, z η)‖ ^ 2‖ = ‖(η, z η)‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm] at hη
      exact hη.trans (mul_le_mul_of_nonneg_right (le_max_left Cr 0) (sq_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (by simp [M, mul_assoc]))
  let K0 : ℝ := max (|c / Δ|) (|(a21 * b1 + (1 - a11) * b2) / Δ|)
  have hK0 : 0 ≤ K0 := le_max_of_le_left (abs_nonneg _)
  have hzlin_bd : ∀ η : ℝ, ‖zlin η‖ ≤ K0 * |η| := by
    intro η
    rw [Prod.norm_def, max_le_iff]
    constructor
    · simp only [zlin, Real.norm_eq_abs]
      rw [show c * η / Δ = (c / Δ) * η by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · simp only [zlin, Real.norm_eq_abs]
      rw [show (a21 * b1 + (1 - a11) * b2) * η / Δ =
        ((a21 * b1 + (1 - a11) * b2) / Δ) * η by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hten_norm : Tendsto (fun η : ℝ ↦ ‖(η, z η)‖) (𝓝 0) (𝓝 0) := by
    have hten : Tendsto (fun η : ℝ ↦ (η, z η)) (𝓝 0) (𝓝 (0, (0, 0))) :=
      tendsto_id.prodMk_nhds hz0
    simpa [Prod.zero_eq_mk] using hten.norm
  have hsmall : ∀ᶠ η in 𝓝 0, M * ‖(η, z η)‖ ≤ 1 / 2 := by
    have hm : Tendsto (fun η : ℝ ↦ M * ‖(η, z η)‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul hten_norm
    exact hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono fun η h ↦ le_of_lt h
  have hz_lin : ∀ᶠ η in 𝓝 0, ‖z η‖ ≤ (2 * K0 + 1) * |η| := by
    refine (hdiff_bd.and hsmall).mono fun η ⟨hd, hs⟩ ↦ ?_
    have htri : ‖z η‖ ≤ ‖z η - zlin η‖ + ‖zlin η‖ := by
      simpa [sub_add_cancel] using norm_add_le (z η - zlin η) (zlin η)
    have hquad : M * ‖(η, z η)‖ ^ 2 ≤ (1 / 2) * (|η| + ‖z η‖) := by
      have hsq : M * ‖(η, z η)‖ ^ 2 = (M * ‖(η, z η)‖) * ‖(η, z η)‖ := by ring
      have hmax : ‖(η, z η)‖ ≤ |η| + ‖z η‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le (by linarith [norm_nonneg (z η)])
          (by linarith [abs_nonneg η])
      rw [hsq]
      exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hmax (by norm_num))
    linarith [hzlin_bd η]
  refine Asymptotics.IsBigO.of_bound (M * (2 * K0 + 1) ^ 2) ?_
  refine (hdiff_bd.and hz_lin).mono fun η ⟨hd, hzbd⟩ ↦ ?_
  have hqbd : ‖(η, z η)‖ ≤ (2 * K0 + 1) * |η| := by
    rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨le_mul_of_one_le_left (abs_nonneg _) (by linarith), hzbd⟩
  have hsq : ‖(η, z η)‖ ^ 2 ≤ (2 * K0 + 1) ^ 2 * |η| ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hqbd 2
    linarith [show ((2 * K0 + 1) * |η|) ^ 2 = (2 * K0 + 1) ^ 2 * |η| ^ 2 by ring]
  have hnsq : ‖η ^ 2‖ = |η| ^ 2 := by rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]
  rw [hnsq]
  calc ‖z η - zlin η‖ ≤ M * ‖(η, z η)‖ ^ 2 := hd
    _ ≤ M * ((2 * K0 + 1) ^ 2 * |η| ^ 2) := mul_le_mul_of_nonneg_left hsq hM
    _ = M * (2 * K0 + 1) ^ 2 * |η| ^ 2 := by ring

/-- Any fixed-point branch `z η → (0, 0)` in `u ≤ 0` of a map `f` satisfying `IsGeneralBCBMap p f`
agrees with `leftPieceFixedPt p η` (`\eqref{eq:xLyL}`) up to `O(η^2)`. -/
theorem leftPieceFixedPt_isBigO_of_isGeneralBCBMap
    {p : GeneralBCBLinearPart} {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : IsGeneralBCBMap p f) (hΔ : leftFixedPtDenom p ≠ 0)
    {z : ℝ → ℝ × ℝ} (hz0 : Tendsto z (𝓝 0) (𝓝 (0, 0)))
    (hfix : ∀ᶠ η in 𝓝 0, f η (z η) = z η)
    (hadm : ∀ᶠ η in 𝓝 0, (z η).1 ≤ 0) :
    (fun η ↦ z η - leftPieceFixedPt p η) =O[𝓝 0] fun η ↦ η ^ 2 := by
  let g : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun η w ↦
    if w.1 ≤ 0 then f η w else generalLinearizedLeftPiece p η w
  have hg : (fun q : ℝ × (ℝ × ℝ) ↦
      g q.1 q.2 - (p.aL11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
        p.aL21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    rw [isGeneralBCBMap_iff] at hf
    obtain ⟨C, hC⟩ := hf.bound
    refine Asymptotics.IsBigO.of_bound (max C 0) (hC.mono fun q hq ↦ ?_)
    by_cases hq1 : q.2.1 ≤ 0
    · simp only [g, hq1, ↓reduceIte]
      have hq' : ‖f q.1 q.2 - generalLinearizedMap p q.1 q.2‖ ≤ C * ‖‖q‖ ^ 2‖ := hq
      have hgen : generalLinearizedMap p q.1 q.2 =
          (p.aL11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
            p.aL21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1) := by
        simpa [generalLinearizedLeftPiece_def] using
          generalLinearizedMap_of_nonpos p q.1 (u := q.2.1) (v := q.2.2) hq1
      rw [hgen] at hq'
      have hnorm : ‖‖q‖ ^ 2‖ = ‖q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm] at hq' ⊢
      exact hq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    · simp only [g, hq1, ↓reduceIte, generalLinearizedLeftPiece_def, sub_self, norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hfix_g : ∀ᶠ η in 𝓝 0, g η (z η) = z η :=
    (hfix.and hadm).mono fun η ⟨hf1, ha1⟩ ↦ by simp [g, ha1, hf1]
  rw [leftFixedPtDenom_def] at hΔ
  simpa [leftPieceFixedPt_def, leftFixedPtDenom_def, transversalityCoeff_def] using
    fixedPt_isBigO_of_linear_approx hΔ hg hz0 hfix_g

/-- Any fixed-point branch `z η → (0, 0)` in `u ≥ 0` of a map `f` satisfying `IsGeneralBCBMap p f`
agrees with `rightPieceFixedPt p η` (`\eqref{eq:xRyR}`) up to `O(η^2)`. -/
theorem rightPieceFixedPt_isBigO_of_isGeneralBCBMap
    {p : GeneralBCBLinearPart} {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : IsGeneralBCBMap p f) (hΔ : rightFixedPtDenom p ≠ 0)
    {z : ℝ → ℝ × ℝ} (hz0 : Tendsto z (𝓝 0) (𝓝 (0, 0)))
    (hfix : ∀ᶠ η in 𝓝 0, f η (z η) = z η)
    (hadm : ∀ᶠ η in 𝓝 0, 0 ≤ (z η).1) :
    (fun η ↦ z η - rightPieceFixedPt p η) =O[𝓝 0] fun η ↦ η ^ 2 := by
  let g : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun η w ↦
    if 0 ≤ w.1 then f η w else generalLinearizedRightPiece p η w
  have hg : (fun q : ℝ × (ℝ × ℝ) ↦
      g q.1 q.2 - (p.aR11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
        p.aR21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    rw [isGeneralBCBMap_iff] at hf
    obtain ⟨C, hC⟩ := hf.bound
    refine Asymptotics.IsBigO.of_bound (max C 0) (hC.mono fun q hq ↦ ?_)
    by_cases hq1 : 0 ≤ q.2.1
    · simp only [g, hq1, ↓reduceIte]
      have hq' : ‖f q.1 q.2 - generalLinearizedMap p q.1 q.2‖ ≤ C * ‖‖q‖ ^ 2‖ := hq
      have hgen : generalLinearizedMap p q.1 q.2 =
          (p.aR11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
            p.aR21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1) := by
        simpa [generalLinearizedRightPiece_def] using
          generalLinearizedMap_of_nonneg p q.1 (u := q.2.1) (v := q.2.2) hq1
      rw [hgen] at hq'
      have hnorm : ‖‖q‖ ^ 2‖ = ‖q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm] at hq' ⊢
      exact hq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    · simp only [g, hq1, ↓reduceIte, generalLinearizedRightPiece_def, sub_self, norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hfix_g : ∀ᶠ η in 𝓝 0, g η (z η) = z η :=
    (hfix.and hadm).mono fun η ⟨hf1, ha1⟩ ↦ by simp [g, ha1, hf1]
  rw [rightFixedPtDenom_def] at hΔ
  simpa [rightPieceFixedPt_def, rightFixedPtDenom_def, transversalityCoeff_def] using
    fixedPt_isBigO_of_linear_approx hΔ hg hz0 hfix_g

private lemma exists_unique_pieceFixedBranch {a11 a12 a21 a22 b1 b2 : ℝ}
    (hΔ : (1 - a11) * (1 - a22) - a12 * a21 ≠ 0)
    {g : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (h0 : g 0 (0, 0) = (0, 0))
    (hg : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) (0, (0, 0)))
    (hlin : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) (0, (0, 0)) ∘SL
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = linearMap2 a11 a12 a21 a22)
    (hbig : (fun q : ℝ × (ℝ × ℝ) ↦
        g q.1 q.2 - (a11 * q.2.1 + a12 * q.2.2 + b1 * q.1,
          a21 * q.2.1 + a22 * q.2.2 + b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) :
    let Δ := (1 - a11) * (1 - a22) - a12 * a21
    let c := (1 - a22) * b1 + a12 * b2
    ∃ z : ℝ → ℝ × ℝ,
      z 0 = (0, 0) ∧
      ContDiffAt ℝ 2 z 0 ∧
      (∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), g q.1 q.2 = q.2 ↔ q.2 = z q.1) ∧
      (fun η ↦ z η - (c * η / Δ, (a21 * b1 + (1 - a11) * b2) * η / Δ)) =O[𝓝 0]
        fun η ↦ η ^ 2 := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ g q.1 q.2 - q.2
  have hG_cd : ContDiffAt ℝ 2 G (0, (0, 0)) := hg.sub contDiffAt_snd
  have hG0 : G (0, (0, 0)) = (0, 0) := by simp [G, h0, Prod.zero_eq_mk]
  have hfderivG : fderiv ℝ G (0, (0, 0)) =
      fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) (0, (0, 0)) -
        ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) := by
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) (0, (0, 0)) :=
      hg.differentiableAt (by norm_num)
    exact ((hdiff.hasFDerivAt).sub (hasFDerivAt_snd)).fderiv
  have hcomp : fderiv ℝ G (0, (0, 0)) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      linearMap2 (a11 - 1) a12 a21 (a22 - 1) := by
    rw [hfderivG]
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L (x, y)) hlin
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply, sub_apply, ContinuousLinearMap.coe_snd',
      linearMap2_apply] at h ⊢
    rw [Prod.ext_iff] at h ⊢
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hinv : (fderiv ℝ G (0, (0, 0)) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hcomp]
    exact isInvertible_linearMap2 (fun h ↦ hΔ (by linear_combination h))
  let z := hG_cd.implicitFunction (by simp : (2 : ℕ∞ω) ≠ 0) hinv
  have hz0 : z 0 = (0, 0) := hG_cd.implicitFunction_apply_self _ _
  have hz_cd : ContDiffAt ℝ 2 z 0 := hG_cd.contDiffAt_implicitFunction _ _
  have hz_iff : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), g q.1 q.2 = q.2 ↔ q.2 = z q.1 := by
    refine (hG_cd.eventually_apply_eq_iff_implicitFunction (by simp : (2 : ℕ∞ω) ≠ 0) hinv).mono
      fun q hq ↦ ?_
    change G q = G (0, (0, 0)) ↔ z q.1 = q.2 at hq
    rw [hG0] at hq
    dsimp only [G] at hq
    change g q.1 q.2 - q.2 = 0 ↔ z q.1 = q.2 at hq
    rw [sub_eq_zero, eq_comm (a := z q.1)] at hq
    exact hq
  have hz_tend : Tendsto z (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hz0] using (hz_cd.continuousAt).tendsto
  have hfix_z : ∀ᶠ η in 𝓝 0, g η (z η) = z η := by
    have hten : Tendsto (fun η : ℝ ↦ (η, z η)) (𝓝 0) (𝓝 (0, (0, 0))) :=
      tendsto_id.prodMk_nhds hz_tend
    exact (hten.eventually hz_iff).mono fun η hη ↦ hη.mpr rfl
  exact ⟨z, hz0, hz_cd, hz_iff, fixedPt_isBigO_of_linear_approx hΔ hbig hz_tend hfix_z⟩

/-- Existence, `C^2` regularity, local uniqueness, and `O(η^2)` asymptotic formula
(`\eqref{eq:xLyL}`) for the left-piece fixed-point branch of a continuous piecewise-`C^2` map
under the non-resonance assumption `Δ_L ≠ 0`. -/
theorem exists_unique_leftPieceFixedBranch_of_contDiffAt {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (h0L : fL 0 (0, 0) = (0, 0)) (h0R : fR 0 (0, 0) = (0, 0))
    (hgL : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)))
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q)
    (hΔL : leftFixedPtDenom (piecewiseC2LinearPart fL fR) ≠ 0) :
    let p := piecewiseC2LinearPart fL fR
    ∃ zL : ℝ → ℝ × ℝ,
      zL 0 = (0, 0) ∧
      ContDiffAt ℝ 2 zL 0 ∧
      (∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), fL q.1 q.2 = q.2 ↔ q.2 = zL q.1) ∧
      (fun η ↦ zL η - leftPieceFixedPt p η) =O[𝓝 0] (fun η ↦ η ^ 2) := by
  intro p
  obtain ⟨hbigL, _, _⟩ := isGeneralBCBMap_of_piecewiseC2 h0L h0R hgL hgR hcont
  have hlin : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)) ∘SL
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = linearMap2 p.aL11 p.a12 p.aL21 p.a22 := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      linearMap2_apply]
    have hd : ((0 : ℝ), (x, y)) =
        x • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + y • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    rw [hd, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul]
    ext <;> simp [p, piecewiseC2LinearPart] <;> ring
  have hbigL' : (fun q : ℝ × (ℝ × ℝ) ↦
      fL q.1 q.2 - (p.aL11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
        p.aL21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    simpa [generalLinearizedLeftPiece_def] using hbigL
  rw [leftFixedPtDenom_def] at hΔL
  simpa [leftPieceFixedPt_def, leftFixedPtDenom_def, transversalityCoeff_def] using
    exists_unique_pieceFixedBranch hΔL h0L hgL hlin hbigL'

/-- Existence, `C^2` regularity, local uniqueness, and `O(η^2)` asymptotic formula
(`\eqref{eq:xRyR}`) for the right-piece fixed-point branch of a continuous piecewise-`C^2` map
under the non-resonance assumption `Δ_R ≠ 0`. -/
theorem exists_unique_rightPieceFixedBranch_of_contDiffAt {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (h0L : fL 0 (0, 0) = (0, 0)) (h0R : fR 0 (0, 0) = (0, 0))
    (hgL : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)))
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q)
    (hΔR : rightFixedPtDenom (piecewiseC2LinearPart fL fR) ≠ 0) :
    let p := piecewiseC2LinearPart fL fR
    ∃ zR : ℝ → ℝ × ℝ,
      zR 0 = (0, 0) ∧
      ContDiffAt ℝ 2 zR 0 ∧
      (∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), fR q.1 q.2 = q.2 ↔ q.2 = zR q.1) ∧
      (fun η ↦ zR η - rightPieceFixedPt p η) =O[𝓝 0] (fun η ↦ η ^ 2) := by
  intro p
  obtain ⟨_, hbigR, _⟩ := isGeneralBCBMap_of_piecewiseC2 h0L h0R hgL hgR hcont
  obtain ⟨_, hv_eq⟩ := border_derivs_eq_of_piecewiseC2 hgL hgR hcont
  have hlin : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)) ∘SL
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = linearMap2 p.aR11 p.a12 p.aR21 p.a22 := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      linearMap2_apply]
    have hd : ((0 : ℝ), (x, y)) =
        x • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + y • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    rw [hd, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, ← hv_eq]
    ext <;> simp [p, piecewiseC2LinearPart] <;> ring
  have hbigR' : (fun q : ℝ × (ℝ × ℝ) ↦
      fR q.1 q.2 - (p.aR11 * q.2.1 + p.a12 * q.2.2 + p.b1 * q.1,
        p.aR21 * q.2.1 + p.a22 * q.2.2 + p.b2 * q.1))
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
    simpa [generalLinearizedRightPiece_def] using hbigR
  rw [rightFixedPtDenom_def] at hΔR
  simpa [rightPieceFixedPt_def, rightFixedPtDenom_def, transversalityCoeff_def] using
    exists_unique_pieceFixedBranch hΔR h0R hgR hlin hbigR'

/-- In a sufficiently small neighborhood of `(0, (0, 0))`, the only fixed points of a continuous
piecewise-`C^2` map `f` (`\eqref{eq:fGeneral}`) with `Δ_L ≠ 0` and `Δ_R ≠ 0` are the admissible
branches `zL` (`u^L ≤ 0`) and `zR` (`u^R ≥ 0`) (`\S 2.1`, lines 237–248). -/
theorem piecewiseC2_fixedPt_cases_near_zero {fL fR : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (h0L : fL 0 (0, 0) = (0, 0)) (h0R : fR 0 (0, 0) = (0, 0))
    (hgL : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fL q.1 q.2) (0, (0, 0)))
    (hgR : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fR q.1 q.2) (0, (0, 0)))
    (hcont : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
      ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ 0 then fL q.1 q.2 else fR q.1 q.2) q)
    (hΔL : leftFixedPtDenom (piecewiseC2LinearPart fL fR) ≠ 0)
    (hΔR : rightFixedPtDenom (piecewiseC2LinearPart fL fR) ≠ 0) :
    let p := piecewiseC2LinearPart fL fR
    let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun η z ↦ if z.1 ≤ 0 then fL η z else fR η z
    ∃ zL zR : ℝ → ℝ × ℝ,
      zL 0 = (0, 0) ∧ zR 0 = (0, 0) ∧
      ContDiffAt ℝ 2 zL 0 ∧ ContDiffAt ℝ 2 zR 0 ∧
      (fun η ↦ zL η - leftPieceFixedPt p η) =O[𝓝 0] (fun η ↦ η ^ 2) ∧
      (fun η ↦ zR η - rightPieceFixedPt p η) =O[𝓝 0] (fun η ↦ η ^ 2) ∧
      ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)),
        f q.1 q.2 = q.2 ↔ (q.2.1 ≤ 0 ∧ q.2 = zL q.1) ∨ (0 ≤ q.2.1 ∧ q.2 = zR q.1) := by
  intro p f
  obtain ⟨zL, hzL0, hzLcd, hiffL, hbigL⟩ :=
    exists_unique_leftPieceFixedBranch_of_contDiffAt h0L h0R hgL hgR hcont hΔL
  obtain ⟨zR, hzR0, hzRcd, hiffR, hbigR⟩ :=
    exists_unique_rightPieceFixedBranch_of_contDiffAt h0L h0R hgL hgR hcont hΔR
  have hborder := continuous_on_border_eq_of_piecewiseC2 hgR hcont
  refine ⟨zL, zR, hzL0, hzR0, hzLcd, hzRcd, hbigL, hbigR, ?_⟩
  refine (hiffL.and (hiffR.and hborder)).mono fun q ⟨hL, hR, hb⟩ ↦ ?_
  constructor
  · intro hfix
    by_cases hle : q.2.1 ≤ 0
    · simp only [f, hle, ↓reduceIte] at hfix
      exact Or.inl ⟨hle, hL.mp hfix⟩
    · push Not at hle
      simp only [f, not_le.mpr hle, ↓reduceIte] at hfix
      exact Or.inr ⟨le_of_lt hle, hR.mp hfix⟩
  · rintro (⟨hle, hqL⟩ | ⟨hge, hqR⟩)
    · simp only [f, hle, ↓reduceIte]
      exact hL.mpr hqL
    · rcases eq_or_lt_of_le hge with h0 | hpos
      · simp only [f, h0.symm, le_refl, ↓reduceIte, hb h0.symm]
        exact hR.mpr hqR
      · simp only [f, not_le.mpr hpos, ↓reduceIte]
        exact hR.mpr hqR

/-! ### 3. Full Normalizing Conjugacy (`\eqref{eq:coordinateChange}` → `\eqref{eq:bcnf}`) -/

/-- Full `O(‖(η, x, y)‖^2)` normalizing conjugacy (`\eqref{eq:coordinateChange}` +
`\eqref{eq:fGeneral}` → `\eqref{eq:bcnf}`): for any `f` satisfying `IsGeneralBCBMap p f` with
`a_{12} ≠ 0`, conjugating `f η` by `normalizingCoordChangeEquiv p ha12 η` agrees with
`bcnfMap τL δL τR δR (c η)` up to `O(‖(η, (x, y))‖^2)` near `(0, (0, 0))`. -/
theorem normalizingCoordChange_conj_isGeneralBCBMap {p : GeneralBCBLinearPart}
    (ha12 : p.a12 ≠ 0) {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hf : IsGeneralBCBMap p f) :
    (fun q : ℝ × (ℝ × ℝ) ↦
      normalizingCoordChange p q.1 (f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)) -
        bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
          (derivedTraceRight p) (derivedDetRight p)
          (transversalityCoeff p * q.1) q.2) =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
  let Lcoord : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := linearMap2 1 0 (-p.a22) p.a12
  let Linv : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((linearMap2 1 0 (p.a22 / p.a12) (1 / p.a12)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        ((0 : ℝ →L[ℝ] ℝ).prod ((-(p.a22 * p.b1 - p.a12 * p.b2) / p.a12) •
          ContinuousLinearMap.id ℝ ℝ)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
  have hLinv_eq : ∀ q : ℝ × (ℝ × ℝ),
      Linv q = (q.1, (normalizingCoordChangeEquiv p ha12 q.1).symm q.2) := by
    intro ⟨η, x, y⟩
    rw [normalizingCoordChangeEquiv_symm_apply, normalizingCoordChangeInv_def]
    dsimp only [Linv]
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, linearMap2_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> field_simp [ha12] <;> ring
  have hLdiff : ∀ (η : ℝ) (z₁ z₂ : ℝ × ℝ),
      normalizingCoordChange p η z₁ - normalizingCoordChange p η z₂ = Lcoord (z₁ - z₂) := by
    intro η ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp only [normalizingCoordChange_def, Lcoord, Prod.mk_sub_mk, linearMap2_apply]
    ext <;> dsimp only <;> ring
  have hten : Tendsto (fun q : ℝ × (ℝ × ℝ) ↦ Linv q) (𝓝 (0, (0, 0))) (𝓝 (0, (0, 0))) := by
    have hz : Linv (0, (0, 0)) = (0, (0, 0)) := Linv.map_zero
    have hc := (Linv.continuous.continuousAt (x := (0, (0, 0)))).tendsto
    rwa [hz] at hc
  rw [isGeneralBCBMap_iff] at hf
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound (‖Lcoord‖ * max C 0 * ‖Linv‖ ^ 2)
    ((hten.eventually hC).mono fun q hq ↦ ?_)
  have hconj : normalizingCoordChange p q.1
      (generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)) =
      bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
        (derivedTraceRight p) (derivedDetRight p) (transversalityCoeff p * q.1) q.2 := by
    have hs := normalizingCoordChange_semiconj_generalLinearizedMap p q.1
      ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)
    have hinv : normalizingCoordChange p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) =
        q.2 := by
      simpa [normalizingCoordChangeEquiv_apply] using
        (normalizingCoordChangeEquiv p ha12 q.1).apply_symm_apply q.2
    rwa [hinv] at hs
  rw [← hconj, hLdiff]
  have hnorm_sq : ‖‖q‖ ^ 2‖ = ‖q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  rw [hnorm_sq]
  have h1 := Lcoord.le_opNorm
    (f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) -
      generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2))
  have h2 : ‖f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) -
      generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)‖ ≤
      max C 0 * ‖Linv q‖ ^ 2 := by
    have hq_lhs : f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) -
        generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) =
        f (Linv q).1 (Linv q).2 - generalLinearizedMap p (Linv q).1 (Linv q).2 := by
      rw [hLinv_eq]
    rw [hq_lhs]
    have hq' : ‖f (Linv q).1 (Linv q).2 - generalLinearizedMap p (Linv q).1 (Linv q).2‖ ≤
        C * ‖‖Linv q‖ ^ 2‖ := hq
    have hns : ‖‖Linv q‖ ^ 2‖ = ‖Linv q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    rw [hns] at hq'
    exact hq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  have h3 : ‖Linv q‖ ^ 2 ≤ ‖Linv‖ ^ 2 * ‖q‖ ^ 2 := by
    have hn := Linv.le_opNorm q
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith [show (‖Linv‖ * ‖q‖) ^ 2 = ‖Linv‖ ^ 2 * ‖q‖ ^ 2 by ring]
  calc ‖Lcoord (f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) -
        generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2))‖
      ≤ ‖Lcoord‖ * ‖f q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2) -
        generalLinearizedMap p q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)‖ := h1
    _ ≤ ‖Lcoord‖ * (max C 0 * ‖Linv q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖Lcoord‖ * (max C 0 * (‖Linv‖ ^ 2 * ‖q‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (le_max_right C 0))
          (norm_nonneg _)
    _ = ‖Lcoord‖ * max C 0 * ‖Linv‖ ^ 2 * ‖q‖ ^ 2 := by ring

/-- When additionally `c ≠ 0` (transversality), reparameterizing `μ = c η` brings any
`IsGeneralBCBMap p f` into `bcnfMap τL δL τR δR μ + O(‖(μ, (x, y))‖^2)` near `(0, (0, 0))`. -/
theorem normalizingCoordChange_conj_bcnf_of_transverse {p : GeneralBCBLinearPart}
    (ha12 : p.a12 ≠ 0) (hc : transversalityCoeff p ≠ 0)
    {f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hf : IsGeneralBCBMap p f) :
    (fun q : ℝ × (ℝ × ℝ) ↦
      let η := q.1 / transversalityCoeff p
      normalizingCoordChange p η (f η ((normalizingCoordChangeEquiv p ha12 η).symm q.2)) -
        bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
          (derivedTraceRight p) (derivedDetRight p) q.1 q.2)
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
  let S : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
    ((1 / transversalityCoeff p) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hten : Tendsto (fun q : ℝ × (ℝ × ℝ) ↦ S q) (𝓝 (0, (0, 0))) (𝓝 (0, (0, 0))) := by
    have hz : S (0, (0, 0)) = (0, (0, 0)) := S.map_zero
    have hcont := (S.continuous.continuousAt (x := (0, (0, 0)))).tendsto
    rwa [hz] at hcont
  obtain ⟨C, hC⟩ := (normalizingCoordChange_conj_isGeneralBCBMap ha12 hf).bound
  refine Asymptotics.IsBigO.of_bound (max C 0 * ‖S‖ ^ 2) ((hten.eventually hC).mono fun q hq ↦ ?_)
  have hS1 : (S q).1 = q.1 / transversalityCoeff p := by
    simp [S, div_eq_inv_mul]
  have hS2 : (S q).2 = q.2 := rfl
  have hnorm_sq : ‖‖q‖ ^ 2‖ = ‖q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  rw [hnorm_sq]
  have hq' : ‖normalizingCoordChange p (q.1 / transversalityCoeff p)
      (f (q.1 / transversalityCoeff p)
        ((normalizingCoordChangeEquiv p ha12 (q.1 / transversalityCoeff p)).symm q.2)) -
      bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
        (derivedTraceRight p) (derivedDetRight p) q.1 q.2‖ ≤
      C * ‖S q‖ ^ 2 := by
    have hq0 := hq
    have hns : ‖‖S q‖ ^ 2‖ = ‖S q‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    rw [hns] at hq0
    simpa only [hS1, hS2, show transversalityCoeff p * (q.1 / transversalityCoeff p) = q.1 by
      field_simp [hc]] using hq0
  have hSbd : ‖S q‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖q‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm q) 2
    linarith [show (‖S‖ * ‖q‖) ^ 2 = ‖S‖ ^ 2 * ‖q‖ ^ 2 by ring]
  calc ‖normalizingCoordChange p (q.1 / transversalityCoeff p)
        (f (q.1 / transversalityCoeff p)
          ((normalizingCoordChangeEquiv p ha12 (q.1 / transversalityCoeff p)).symm q.2)) -
        bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
          (derivedTraceRight p) (derivedDetRight p) q.1 q.2‖
      ≤ C * ‖S q‖ ^ 2 := hq'
    _ ≤ max C 0 * ‖S q‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
    _ ≤ max C 0 * (‖S‖ ^ 2 * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hSbd (le_max_right C 0)
    _ = max C 0 * ‖S‖ ^ 2 * ‖q‖ ^ 2 := by ring

end Papers.arxiv_2210_14445
