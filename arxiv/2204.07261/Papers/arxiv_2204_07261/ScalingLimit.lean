module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v1), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Papers.arxiv_2204_07261.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Limit of Trained Weights and Finite 2-Variation (`prop:tanh_continuity`)

Layer-index discretization `scaledLayerIdx`, the finite `2`-variation scaling-limit theorem
under the sharp `O(L⁻¹/²)` uniform approximation hypothesis
(`scaling_limit_finite_two_variation_of_bigO`),
Proposition `prop:tanh_continuity` (`scaling_limit_finite_two_variation`) under uniform
`o(L⁻¹/²)` convergence `\eqref{ass:scaling-limit}` on `HasFinitePVariationOn 2`, and a concrete
non-degenerate joint non-vacuity witness on `Real.tanh`.

## Main declarations

- `Papers.arxiv_2204_07261.scaledLayerIdx`: layer index `min ⌊L s⌋ (L - 1) : Fin L` for
  `0 < L` and `s ∈ [0, 1]`.
- `Papers.arxiv_2204_07261.scaling_limit_finite_two_variation_of_bigO`: finite `2`-variation of
  the scaling limit `A^* : ℝ → Matrix (Fin d) (Fin d) ℝ` on `[0, 1]` under an `O(L⁻¹/²)`
  uniform rate.
- `Papers.arxiv_2204_07261.scaling_limit_finite_two_variation`: Proposition
  `prop:tanh_continuity` (`HasFinitePVariationOn 2 Astar (Set.Icc 0 1)` under
  `\eqref{ass:scaling-limit}`).
- `Papers.arxiv_2204_07261.scaling_limit_witness_nonvacuous`: concrete joint witness (`N = 2`,
  `d = 2`, `σ = Real.tanh`, `c₀ = 1`, `T_L = 1`, `0 < J₀`, `A^* ≠ 0`) satisfying all hypotheses of
  `scaling_limit_finite_two_variation`.

## Source correspondence

Corresponds to `arXiv:2204.07261v1`:
- `sec/3_results.tex`: Proposition `\ref{prop:tanh_continuity}` (`\eqref{ass:scaling-limit}`).

## Formalization Notes

- In `sec/3_results.tex`, `\eqref{scaling-limit}` omits the `L^{1/2}` factor written in
  `\eqref{ass:scaling-limit}` and `\eqref{ass:scaling-limit}` writes `A_{\lfloor Ls \rfloor}`
  with 1-indexed layers `1, …, L` (which gives `0` for `s < 1 / L`). We use `scaledLayerIdx`
  (`min ⌊L s⌋ (L - 1)` in `Fin L`) and the `L^{1/2}` scaling from `\eqref{ass:scaling-limit}`.
- Proposition `\ref{prop:tanh_continuity}` assumes `o(L^{-1/2})` convergence while the proof uses
  only `O(L^{-1/2})`, and restricts to partitions with small mesh; we prove the sharp
  `O(L^{-1/2})` theorem over all monotone chains in `[0, 1]` and deduce the `o(L^{-1/2})`
  statement as a corollary.
-/

public section

noncomputable section

open Filter Matrix
open scoped Gradient Matrix.Norms.Frobenius

namespace Papers.arxiv_2204_07261

/-! ### 1. Layer Index Discretization and Telescoping Difference Bounds -/

/-- Layer index `⌊L s⌋` clamped to `Fin L` (`min ⌊L s⌋ (L - 1)`), agreeing with `⌊L s⌋` on
`[0, 1)` and returning `L - 1` at `s = 1`. -/
def scaledLayerIdx (L : ℕ) (hL : 0 < L) (s : ℝ) : Fin L :=
  ⟨min (Nat.floor ((L : ℝ) * s)) (L - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hL zero_lt_one)⟩

/-- Definitional expansion of `scaledLayerIdx`. -/
theorem scaledLayerIdx_def (L : ℕ) (hL : 0 < L) (s : ℝ) :
    (scaledLayerIdx L hL s : ℕ) = min (Nat.floor ((L : ℝ) * s)) (L - 1) := by
  simp [scaledLayerIdx]

private lemma scaledLayerIdx_mono {L : ℕ} (hL : 0 < L) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    (scaledLayerIdx L hL s₁ : ℕ) ≤ (scaledLayerIdx L hL s₂ : ℕ) := by
  simp only [scaledLayerIdx_def]
  exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L)))

private lemma scaledLayerIdx_sub_le {L : ℕ} (hL : 0 < L) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    (((scaledLayerIdx L hL s₂ : ℕ) - (scaledLayerIdx L hL s₁ : ℕ) : ℕ) : ℝ) ≤
      (L : ℝ) * (s₂ - s₁) + 1 := by
  let a := Nat.floor ((L : ℝ) * s₂)
  let b := Nat.floor ((L : ℝ) * s₁)
  have hba : b ≤ a := Nat.floor_mono (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L))
  have hmin : min a (L - 1) - min b (L - 1) ≤ a - b := by omega
  have hcast : ((min a (L - 1) - min b (L - 1) : ℕ) : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
    rw [← Nat.cast_sub hba]
    exact Nat.cast_le.mpr hmin
  have ha_le : (a : ℝ) ≤ (L : ℝ) * s₂ :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hs₁.trans hs))
  have hb_lt : (L : ℝ) * s₁ < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    (((scaledLayerIdx L hL s₂ : ℕ) - (scaledLayerIdx L hL s₁ : ℕ) : ℕ) : ℝ)
        ≤ (a : ℝ) - (b : ℝ) := hcast
    _ ≤ (L : ℝ) * s₂ - ((L : ℝ) * s₁ - 1) := by linarith
    _ = (L : ℝ) * (s₂ - s₁) + 1 := by ring

private lemma norm_weightLayer_sub_le_telescoping {L d : ℕ} (hL : 0 < L)
    (α : ParamSpace L d) {M : ℝ}
    (hdiff : ∀ (k : ℕ) (hk : k + 1 < L),
      (L : ℝ) * ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤ M)
    {a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ‖weightLayer α ⟨b, hb⟩ - weightLayer α ⟨a, hab.trans_lt hb⟩‖ ≤
      ((b - a : ℕ) : ℝ) * (M / (L : ℝ)) := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hbL : b < L := Nat.lt_of_succ_lt hb
      have hstep : ‖weightLayer α ⟨b + 1, hb⟩ - weightLayer α ⟨b, hbL⟩‖ ≤ M / (L : ℝ) :=
        (le_div_iff₀' hLr).mpr (hdiff b hb)
      have htri : ‖weightLayer α ⟨b + 1, hb⟩ - weightLayer α ⟨a, hab.trans_lt hb⟩‖ ≤
          ‖weightLayer α ⟨b + 1, hb⟩ - weightLayer α ⟨b, hbL⟩‖ +
            ‖weightLayer α ⟨b, hbL⟩ - weightLayer α ⟨a, hab'.trans_lt hbL⟩‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (weightLayer α ⟨b + 1, hb⟩ - weightLayer α ⟨b, hbL⟩)
            (weightLayer α ⟨b, hbL⟩ - weightLayer α ⟨a, hab'.trans_lt hbL⟩)
      have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        rw [Nat.sub_add_comm hab', Nat.cast_add, Nat.cast_one]
      calc
        ‖weightLayer α ⟨b + 1, hb⟩ - weightLayer α ⟨a, hab.trans_lt hb⟩‖
            ≤ M / (L : ℝ) + ((b - a : ℕ) : ℝ) * (M / (L : ℝ)) :=
              htri.trans (add_le_add hstep (ih hab' hbL))
        _ = ((b + 1 - a : ℕ) : ℝ) * (M / (L : ℝ)) := by rw [hcast]; ring

private lemma norm_sqrt_smul_weightLayer_sub_le {L d : ℕ} (hL : 0 < L)
    (α : ParamSpace L d)
    (hdiff : ∀ (k : ℕ) (hk : k + 1 < L),
      (L : ℝ) * ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤
        8 * Real.sqrt 2)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    ‖(Real.sqrt L) • weightLayer α (scaledLayerIdx L hL s₂) -
        (Real.sqrt L) • weightLayer α (scaledLayerIdx L hL s₁)‖ ≤
      8 * Real.sqrt 2 * (Real.sqrt L * (s₂ - s₁) + (Real.sqrt L)⁻¹) := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLr
  let k₁ := scaledLayerIdx L hL s₁
  let k₂ := scaledLayerIdx L hL s₂
  have hk₁₂ : (k₁ : ℕ) ≤ (k₂ : ℕ) := scaledLayerIdx_mono hL hs
  have htel := norm_weightLayer_sub_le_telescoping hL α hdiff hk₁₂ k₂.isLt
  have hsub := scaledLayerIdx_sub_le hL hs₁ hs
  have hfac : Real.sqrt L * (8 * Real.sqrt 2 / (L : ℝ)) = 8 * Real.sqrt 2 * (Real.sqrt L)⁻¹ := by
    calc
      Real.sqrt L * (8 * Real.sqrt 2 / (L : ℝ))
          = Real.sqrt L * (8 * Real.sqrt 2 / (Real.sqrt L * Real.sqrt L)) := by
            rw [Real.mul_self_sqrt hLr.le]
      _ = 8 * Real.sqrt 2 * (Real.sqrt L)⁻¹ := by field_simp [hLs.ne']
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hLs.le]
  calc
    Real.sqrt L * ‖weightLayer α k₂ - weightLayer α k₁‖
        ≤ Real.sqrt L * ((((k₂ : ℕ) - (k₁ : ℕ) : ℕ) : ℝ) * (8 * Real.sqrt 2 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left htel hLs.le
    _ = (((k₂ : ℕ) - (k₁ : ℕ) : ℕ) : ℝ) * (Real.sqrt L * (8 * Real.sqrt 2 / (L : ℝ))) := by ring
    _ = (((k₂ : ℕ) - (k₁ : ℕ) : ℕ) : ℝ) * (8 * Real.sqrt 2 * (Real.sqrt L)⁻¹) := by rw [hfac]
    _ ≤ ((L : ℝ) * (s₂ - s₁) + 1) * (8 * Real.sqrt 2 * (Real.sqrt L)⁻¹) :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = 8 * Real.sqrt 2 * (((L : ℝ) * (Real.sqrt L)⁻¹) * (s₂ - s₁) + (Real.sqrt L)⁻¹) := by ring
    _ = 8 * Real.sqrt 2 * (Real.sqrt L * (s₂ - s₁) + (Real.sqrt L)⁻¹) := by
          have hLdiv : (L : ℝ) * (Real.sqrt L)⁻¹ = Real.sqrt L :=
            (mul_inv_eq_iff_eq_mul₀ hLs.ne').mpr (Real.mul_self_sqrt hLr.le).symm
          rw [hLdiv]

/-! ### 2. Scaling Limit Finite 2-Variation (`prop:tanh_continuity`) -/

/-- Sharp `O(L⁻¹/²)` form of Proposition `prop:tanh_continuity`: under the hypotheses of Theorem
`thm:global-convergence` (for all sufficiently large depths `L`), if
`L^{1/2} A_{\lfloor Ls \rfloor}^{(L)}(T_L)` approximates `A^*_s` uniformly on `[0, 1]` at rate
`O(L⁻¹/²)`, then `A^*` has finite `2`-variation on `[0, 1]`. -/
theorem scaling_limit_finite_two_variation_of_bigO {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α₀ : ∀ L, ParamSpace L d} {η : ℕ → ℕ → ℝ} {T : ℕ → ℕ}
    (hinit : ∀ᶠ L in atTop, HasSmallInitWeights N c₀ (α₀ L))
    (hloss : ∀ᶠ L in atTop, HasSmallInitialLoss σ c₀ x y (α₀ L))
    (hη_nn : ∀ᶠ L in atTop, ∀ t < T L, 0 ≤ η L t)
    (hη_ub : ∀ᶠ L in atTop, ∀ t < T L,
      η L t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀))
    (hη_sum : ∀ᶠ L in atTop, ∑ t ∈ Finset.range (T L), η L t ≤ (d : ℝ)⁻¹ * Real.log L)
    {Astar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hlim : ∃ C ≥ 0, ∀ᶠ (L : ℕ) in atTop, ∀ (hL : 0 < L), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt L *
        ‖(Real.sqrt L) •
            weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
              (scaledLayerIdx L hL s) -
          Astar s‖ ≤ C) :
    HasFinitePVariationOn (2 : ℝ) Astar (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨L₀, hL₀, htraj⟩ := trajectory_bounds hN hd hσ hc₀ hdata
  obtain ⟨C, hC_nn, hlim_ev⟩ := hlim
  have hall : ∀ᶠ (L : ℕ) in atTop,
      L₀ ≤ L ∧ 0 < L ∧ HasSmallInitWeights N c₀ (α₀ L) ∧
      HasSmallInitialLoss σ c₀ x y (α₀ L) ∧ (∀ t < T L, 0 ≤ η L t) ∧
      (∀ t < T L, η L t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) ∧
      (∑ t ∈ Finset.range (T L), η L t ≤ (d : ℝ)⁻¹ * Real.log L) ∧
      (∀ (hL : 0 < L), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt L *
          ‖(Real.sqrt L) •
              weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
                (scaledLayerIdx L hL s) -
            Astar s‖ ≤ C) :=
    (eventually_ge_atTop L₀).and <| (eventually_ge_atTop 1).and <|
      hinit.and <| hloss.and <| hη_nn.and <| hη_ub.and <| hη_sum.and hlim_ev
  obtain ⟨L_ev, hL_ev⟩ := eventually_atTop.mp hall
  let L_base : ℕ := max L_ev (max (Nat.ceil (C ^ 2)) 1)
  have hL_base_pos : 0 < L_base := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _)
    (le_max_right _ _))
  have hL_base_ev := hL_ev L_base (le_max_left _ _)
  have htraj_base := htraj hL_base_ev.1 hL_base_ev.2.2.1 hL_base_ev.2.2.2.1
    hL_base_ev.2.2.2.2.1 hL_base_ev.2.2.2.2.2.1 hL_base_ev.2.2.2.2.2.2.1 (T L_base) le_rfl
  have hAstar_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Astar s‖ ≤ c₀ + 1 := fun s hs ↦ by
    let w := (Real.sqrt L_base) •
      weightLayer (gdTrajectory σ (deltaScale L_base) x y (η L_base) (α₀ L_base) (T L_base))
        (scaledLayerIdx L_base hL_base_pos s)
    have hL_sq : C ^ 2 ≤ (L_base : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hC_le : C ≤ Real.sqrt L_base := Real.le_sqrt_of_sq_le hL_sq
    have hLs_pos : 0 < Real.sqrt L_base := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL_base_pos)
    have herr_s := hL_base_ev.2.2.2.2.2.2.2 hL_base_pos s hs
    have herr : ‖w - Astar s‖ ≤ 1 := by
      have h1 : Real.sqrt L_base * ‖w - Astar s‖ ≤ Real.sqrt L_base * 1 :=
        herr_s.trans (by linarith)
      exact (mul_le_mul_iff_right₀ hLs_pos).mp h1
    have hw_bd : ‖w‖ ≤ c₀ := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg hLs_pos.le]
      have hw_max := (norm_weightLayer_le_weightMaxFrobNorm _
        (scaledLayerIdx L_base hL_base_pos s)).trans htraj_base.2.2.1
      have hdelta : deltaScale L_base = (Real.sqrt L_base)⁻¹ := deltaScale_of_pos hL_base_pos
      have hmul := mul_le_mul_of_nonneg_left (hw_max.trans_eq (by rw [hdelta])) hLs_pos.le
      refine hmul.trans_eq ?_
      field_simp [hLs_pos.ne']
    have htri : ‖Astar s‖ ≤ ‖w‖ + ‖w - Astar s‖ := by
      calc ‖Astar s‖ = ‖w - (w - Astar s)‖ := by congr 1; abel
        _ ≤ ‖w‖ + ‖w - Astar s‖ := norm_sub_le w (w - Astar s)
    linarith
  let L_thr : ℕ := max L_ev 1
  have hL_thr_pos : 0 < L_thr := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K_small : ℝ := (2 * C + 8 * Real.sqrt 2 * (Real.sqrt 2 + 1)) ^ 2
  let K_large : ℝ := 4 * (c₀ + 1) ^ 2 * (L_thr : ℝ)
  let K : ℝ := max K_small K_large
  have hK_nn : 0 ≤ K := le_trans (sq_nonneg _) (le_max_left _ _)
  have hosc : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
      dist (Astar s₂) (Astar s₁) ^ 2 ≤ K * (s₂ - s₁) := fun {s₁ s₂} hs₁ hs₂ hs ↦ by
    rw [dist_eq_norm]
    rcases eq_or_lt_of_le hs with rfl | hlt
    · simp
    have hδ_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    by_cases hstep : s₂ - s₁ ≤ (L_thr : ℝ)⁻¹
    · let L := Nat.ceil (s₂ - s₁)⁻¹
      have hL_thr_le : (L_thr : ℝ) ≤ (s₂ - s₁)⁻¹ := by
        rw [← one_div, le_div_iff₀ (Nat.cast_pos.mpr hL_thr_pos)] at hstep
        rw [← one_div, le_div_iff₀ hδ_pos]
        linarith
      have hL_ge_thr : L_thr ≤ L := Nat.cast_le.mp (hL_thr_le.trans (Nat.le_ceil _))
      have hL_ge_ev : L_ev ≤ L := le_trans (le_max_left _ _) hL_ge_thr
      have hL_pos : 0 < L := lt_of_lt_of_le hL_thr_pos hL_ge_thr
      have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
      have hLs_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLr
      have hL_ev_L := hL_ev L hL_ge_ev
      have htraj_L := htraj hL_ev_L.1 hL_ev_L.2.2.1 hL_ev_L.2.2.2.1
        hL_ev_L.2.2.2.2.1 hL_ev_L.2.2.2.2.2.1 hL_ev_L.2.2.2.2.2.2.1 (T L) le_rfl
      have hinv_le : (L : ℝ)⁻¹ ≤ s₂ - s₁ :=
        inv_le_of_inv_le₀ hδ_pos (Nat.le_ceil _)
      have hL_ub : (L : ℝ) ≤ 2 * (s₂ - s₁)⁻¹ := by
        have h1_le : (1 : ℝ) ≤ (s₂ - s₁)⁻¹ :=
          (Nat.one_le_cast.mpr hL_thr_pos).trans hL_thr_le
        have hceil_lt : (L : ℝ) < (s₂ - s₁)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hsqrt_inv : (Real.sqrt L)⁻¹ ≤ Real.sqrt (s₂ - s₁) := by
        rw [← Real.sqrt_inv]
        exact Real.sqrt_le_sqrt hinv_le
      have hsqrt_mul : Real.sqrt L * (s₂ - s₁) ≤ Real.sqrt 2 * Real.sqrt (s₂ - s₁) := by
        have h1 : Real.sqrt L ≤ Real.sqrt (2 * (s₂ - s₁)⁻¹) := Real.sqrt_le_sqrt hL_ub
        have h2 : Real.sqrt (2 * (s₂ - s₁)⁻¹) * (s₂ - s₁) =
            Real.sqrt 2 * Real.sqrt (s₂ - s₁) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_inv, mul_assoc]
          congr 1
          exact (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hδ_pos).ne').mpr
            (Real.mul_self_sqrt hδ_pos.le).symm
        exact (mul_le_mul_of_nonneg_right h1 hδ_pos.le).trans_eq h2
      let w₁ := (Real.sqrt L) •
        weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
          (scaledLayerIdx L hL_pos s₁)
      let w₂ := (Real.sqrt L) •
        weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
          (scaledLayerIdx L hL_pos s₂)
      have herr₁ : ‖w₁ - Astar s₁‖ ≤ C * (Real.sqrt L)⁻¹ := by
        rw [mul_comm C]
        exact (le_inv_mul_iff₀ hLs_pos).mpr (hL_ev_L.2.2.2.2.2.2.2 hL_pos s₁ hs₁)
      have herr₂ : ‖Astar s₂ - w₂‖ ≤ C * (Real.sqrt L)⁻¹ := by
        rw [norm_sub_rev, mul_comm C]
        exact (le_inv_mul_iff₀ hLs_pos).mpr (hL_ev_L.2.2.2.2.2.2.2 hL_pos s₂ hs₂)
      have hw_diff : ‖w₂ - w₁‖ ≤
          8 * Real.sqrt 2 * (Real.sqrt L * (s₂ - s₁) + (Real.sqrt L)⁻¹) :=
        norm_sqrt_smul_weightLayer_sub_le hL_pos _ (fun k hk ↦ (htraj_L.2.2.2 k hk).2)
          hs₁.1 hs
      have htri : ‖Astar s₂ - Astar s₁‖ ≤
          ‖Astar s₂ - w₂‖ + ‖w₂ - w₁‖ + ‖w₁ - Astar s₁‖ := by
        calc
          ‖Astar s₂ - Astar s₁‖
              = ‖(Astar s₂ - w₂) + ((w₂ - w₁) + (w₁ - Astar s₁))‖ := by
                congr 1; abel
          _ ≤ ‖Astar s₂ - w₂‖ + ‖(w₂ - w₁) + (w₁ - Astar s₁)‖ := norm_add_le _ _
          _ ≤ ‖Astar s₂ - w₂‖ + (‖w₂ - w₁‖ + ‖w₁ - Astar s₁‖) :=
                add_le_add le_rfl (norm_add_le _ _)
          _ = _ := by ring
      have hnorm_le : ‖Astar s₂ - Astar s₁‖ ≤
          (2 * C + 8 * Real.sqrt 2 * (Real.sqrt 2 + 1)) * Real.sqrt (s₂ - s₁) := by
        calc
          ‖Astar s₂ - Astar s₁‖
              ≤ C * (Real.sqrt L)⁻¹ +
                  8 * Real.sqrt 2 * (Real.sqrt L * (s₂ - s₁) + (Real.sqrt L)⁻¹) +
                  C * (Real.sqrt L)⁻¹ := htri.trans (add_le_add (add_le_add herr₂ hw_diff) herr₁)
          _ ≤ C * Real.sqrt (s₂ - s₁) +
                  8 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (s₂ - s₁) + Real.sqrt (s₂ - s₁)) +
                  C * Real.sqrt (s₂ - s₁) := by gcongr
          _ = (2 * C + 8 * Real.sqrt 2 * (Real.sqrt 2 + 1)) * Real.sqrt (s₂ - s₁) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [mul_pow, Real.sq_sqrt hδ_pos.le] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    · have hlt_inv : (L_thr : ℝ)⁻¹ < s₂ - s₁ := lt_of_not_ge hstep
      have h1_lt : 1 < (L_thr : ℝ) * (s₂ - s₁) := by
        rw [← one_div, div_lt_iff₀ (Nat.cast_pos.mpr hL_thr_pos)] at hlt_inv
        linarith
      have hnorm : ‖Astar s₂ - Astar s₁‖ ≤ 2 * (c₀ + 1) := by
        calc
          ‖Astar s₂ - Astar s₁‖ ≤ ‖Astar s₂‖ + ‖Astar s₁‖ := norm_sub_le _ _
          _ ≤ (c₀ + 1) + (c₀ + 1) := add_le_add (hAstar_bd s₂ hs₂) (hAstar_bd s₁ hs₁)
          _ = 2 * (c₀ + 1) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hsq' : ‖Astar s₂ - Astar s₁‖ ^ 2 ≤ K_large * (s₂ - s₁) := by
        calc
          ‖Astar s₂ - Astar s₁‖ ^ 2 ≤ (2 * (c₀ + 1)) ^ 2 := hsq
          _ = 4 * (c₀ + 1) ^ 2 * 1 := by ring
          _ ≤ 4 * (c₀ + 1) ^ 2 * ((L_thr : ℝ) * (s₂ - s₁)) := by gcongr
          _ = K_large * (s₂ - s₁) := by dsimp [K_large]; ring
      exact hsq'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le)
  refine hasFinitePVariationOn_of_sum_dist_rpow_le (by norm_num : (0 : ℝ) < 2) (C := K)
    fun n u hu hus ↦ ?_
  have hsum_le : ∑ i ∈ Finset.range n, dist (Astar (u (i + 1))) (Astar (u i)) ^ (2 : ℝ) ≤
      ∑ i ∈ Finset.range n, K * (u (i + 1) - u i) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : i + 1 ≤ n := Finset.mem_range.mp hi
    have hi0 : i ≤ n := Nat.le_of_lt hi1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hosc (hus i hi0) (hus (i + 1) hi1) (hu hi0 hi1 (Nat.le_succ i))
  refine hsum_le.trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub u n]
  have hu0 : 0 ≤ u 0 := (hus 0 (Nat.zero_le n)).1
  have hun : u n ≤ 1 := (hus n le_rfl).2
  nlinarith

/-- Proposition `prop:tanh_continuity`: under the hypotheses of Theorem `thm:global-convergence`
(for all sufficiently large depths `L`), if `L^{1/2} A_{\lfloor Ls \rfloor}^{(L)}(T_L)`
converges uniformly on `[0, 1]` to `A^*` at rate `o(L⁻¹/²)` (`\eqref{ass:scaling-limit}`), then
`A^*` has finite `2`-variation on `[0, 1]`. -/
theorem scaling_limit_finite_two_variation {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α₀ : ∀ L, ParamSpace L d} {η : ℕ → ℕ → ℝ} {T : ℕ → ℕ}
    (hinit : ∀ᶠ L in atTop, HasSmallInitWeights N c₀ (α₀ L))
    (hloss : ∀ᶠ L in atTop, HasSmallInitialLoss σ c₀ x y (α₀ L))
    (hη_nn : ∀ᶠ L in atTop, ∀ t < T L, 0 ≤ η L t)
    (hη_ub : ∀ᶠ L in atTop, ∀ t < T L,
      η L t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀))
    (hη_sum : ∀ᶠ L in atTop, ∑ t ∈ Finset.range (T L), η L t ≤ (d : ℝ)⁻¹ * Real.log L)
    {Astar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hlim : ∀ ε > 0, ∀ᶠ (L : ℕ) in atTop, ∀ (hL : 0 < L), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt L *
        ‖(Real.sqrt L) •
            weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
              (scaledLayerIdx L hL s) -
          Astar s‖ < ε) :
    HasFinitePVariationOn (2 : ℝ) Astar (Set.Icc (0 : ℝ) 1) := by
  refine scaling_limit_finite_two_variation_of_bigO hN hd hσ hc₀ hdata hinit hloss
    hη_nn hη_ub hη_sum ⟨1, zero_le_one, (hlim 1 zero_lt_one).mono fun L hL hLpos s hs ↦
      (hL hLpos s hs).le⟩

/-! ### 3. Concrete Non-Vacuity Witness on `Real.tanh` -/

private def limWitnessU : ℝ := 1 / 10000000

private def limWitnessX : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 => EuclideanSpace.single 1 (1 : ℝ)

private def limWitnessY : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 =>
      EuclideanSpace.single 0 ((2 * limWitnessU) / (1 + limWitnessU ^ 2)) +
        EuclideanSpace.single 1 ((1 - limWitnessU ^ 2) / (1 + limWitnessU ^ 2))

private lemma limWitness_separated : IsSeparatedUnitData 1 limWitnessX limWitnessY := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;>
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [limWitnessX, PiLp.single_apply])
  · fin_cases i
    · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [limWitnessY, PiLp.single_apply])
    · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        simp [limWitnessY, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.single_apply,
          limWitnessU]; norm_num)
  · have hin : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (limWitnessX i) (limWitnessX j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [limWitnessX, EuclideanSpace.inner_single_left]
    rw [hin, abs_zero]
    positivity

private lemma hiddenState_zero_param_eq {L d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : hiddenState Real.tanh δ (0 : ParamSpace L d) x k = x := by
  induction k with
  | zero => rw [hiddenState_zero]
  | succ k ih =>
    by_cases hk : k < L
    · rw [hiddenState_succ _ _ _ _ hk, ih, weightLayer_zero, Matrix.zero_mulVec]
      ext m; simp [Real.tanh_zero]
    · rw [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hk), ih]

private lemma jacobianMat_zero_param_eq {L d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : jacobianMat Real.tanh δ (0 : ParamSpace L d) x k = 1 := by
  suffices h : ∀ r k, jacobianMat Real.tanh δ (0 : ParamSpace L d) x (L - r) = 1 by
    by_cases hk : k ≤ L
    · simpa [Nat.sub_sub_self hk] using h (L - k) k
    · exact jacobianMat_of_le _ _ _ _ (le_of_not_ge hk)
  intro r _
  induction r with
  | zero => simpa using jacobianMat_of_le Real.tanh δ (0 : ParamSpace L d) x le_rfl
  | succ r ih =>
    by_cases hr : r < L
    · have hlt : L - (r + 1) < L := by omega
      have hsucc : L - (r + 1) + 1 = L - r := by omega
      rw [jacobianMat_lt _ _ _ _ hlt, hsucc, ih, one_mul, layerJac_def, weightLayer_zero,
        Matrix.mul_zero, smul_zero, add_zero]
    · have h0 : L - (r + 1) = 0 := by omega
      have hr' : L - r = 0 := by omega
      rw [h0]; rw [hr'] at ih; exact ih

private lemma backpropSens_zero_param_eq {L d : ℕ} (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : backpropSens Real.tanh δ (0 : ParamSpace L d) x y k = x - y := by
  rw [backpropSens_def, jacobianMat_zero_param_eq, Matrix.transpose_one, Matrix.one_mulVec,
    resnetOutput_def, hiddenState_zero_param_eq]

/-- Concrete joint non-vacuity witness for `scaling_limit_finite_two_variation`: on `N = 2`,
`d = 2`, `σ = Real.tanh`, `c₀ = 1`, zero initialization `α₀ = 0` (`0 < J₀`), and one gradient
step (`T_L = 1`) with constant step `η₀`, the rescaled trained weights converge uniformly (in
fact identically for all `L ≥ 1`) to a non-zero constant matrix `A^* ≠ 0` of finite `2`-variation.
-/
theorem scaling_limit_witness_nonvacuous :
    ∃ (N d : ℕ) (σ : ℝ → ℝ) (c₀ : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d))
      (α₀ : ∀ L, ParamSpace L d) (η : ℕ → ℕ → ℝ) (T : ℕ → ℕ)
      (Astar : ℝ → Matrix (Fin d) (Fin d) ℝ),
      0 < N ∧ 0 < d ∧ 0 < c₀ ∧ IsSmoothActivation σ ∧ IsSeparatedUnitData c₀ x y ∧
      (∀ᶠ L in atTop, HasSmallInitWeights N c₀ (α₀ L)) ∧
      (∀ᶠ L in atTop, HasSmallInitialLoss σ c₀ x y (α₀ L)) ∧
      (∀ᶠ L in atTop, ∀ t < T L,
        0 < η L t ∧ η L t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) ∧
      (∀ᶠ L in atTop, ∑ t ∈ Finset.range (T L), η L t ≤ (d : ℝ)⁻¹ * Real.log L) ∧
      (∀ᶠ L in atTop, 0 < mseLoss σ (deltaScale L) x y (α₀ L) ∧ 0 < T L) ∧
      (∃ s ∈ Set.Icc (0 : ℝ) 1, Astar s ≠ 0) ∧
      (∀ ε > 0, ∀ᶠ (L : ℕ) in atTop, ∀ (hL : 0 < L), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt L *
          ‖(Real.sqrt L) •
              weightLayer (gdTrajectory σ (deltaScale L) x y (η L) (α₀ L) (T L))
                (scaledLayerIdx L hL s) -
            Astar s‖ < ε) ∧
      HasFinitePVariationOn (2 : ℝ) Astar (Set.Icc (0 : ℝ) 1) := by
  let η₀ : ℝ := (160 * 2 * 2 : ℝ)⁻¹ * Real.exp (-10.5 * 1)
  have hη₀_pos : 0 < η₀ := by positivity
  let α₀ : ∀ L, ParamSpace L 2 := fun L ↦ 0
  let η : ℕ → ℕ → ℝ := fun _ _ ↦ η₀
  let T : ℕ → ℕ := fun _ ↦ 1
  let G₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun m n ↦
    (-(η₀ / 2)) * ∑ i : Fin 2, limWitnessX i n * (limWitnessX i m - limWitnessY i m)
  let Astar : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ G₀
  have hmse0 : ∀ L : ℕ,
      mseLoss Real.tanh (deltaScale L) limWitnessX limWitnessY (0 : ParamSpace L 2) =
        limWitnessU ^ 2 / (1 + limWitnessU ^ 2) := fun L ↦ by
    have h0 : resnetOutput Real.tanh (deltaScale L) (0 : ParamSpace L 2) (limWitnessX 0) =
        limWitnessX 0 := by
      rw [resnetOutput_def]; exact hiddenState_zero_param_eq (deltaScale L) _ L
    have h1 : resnetOutput Real.tanh (deltaScale L) (0 : ParamSpace L 2) (limWitnessX 1) =
        limWitnessX 1 := by
      rw [resnetOutput_def]; exact hiddenState_zero_param_eq (deltaScale L) _ L
    rw [mseLoss_def, Fin.sum_univ_two, sampleLoss_def, sampleLoss_def, h0, h1]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, limWitnessX,
      limWitnessY, PiLp.single_apply, Fin.isValue, PiLp.add_apply, limWitnessU]
    norm_num
  have hinit : ∀ᶠ L in atTop, HasSmallInitWeights 2 1 (α₀ L) :=
    Eventually.of_forall fun L ↦ by
      rw [hasSmallInitWeights_def]
      intro k m
      have h0 : WithLp.toLp 2 ((weightLayer (0 : ParamSpace L 2) k) m) = 0 := by ext n; simp
      dsimp [α₀]; rw [h0, norm_zero]; positivity
  have hloss : ∀ᶠ L in atTop, HasSmallInitialLoss Real.tanh 1 limWitnessX limWitnessY (α₀ L) :=
    Eventually.of_forall fun L ↦ by
      rw [hasSmallInitialLoss_def]; dsimp [α₀]; rw [hmse0 L]
      have hexp_lb : ((4 : ℝ) ^ 11)⁻¹ ≤ Real.exp (-8.2 * 1) := by
        have h4 : Real.exp (8.2 * 1) ≤ (4 : ℝ) ^ 11 := by
          have h34 : Real.exp (3 / 4 : ℝ) ≤ 4 := by
            have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4)
              (by linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))] :
                (1 / 4 : ℝ) ≤ Real.exp (-(3 / 4 : ℝ)))
            rw [Real.exp_neg, one_div, inv_inv] at hinv; linarith
          calc Real.exp (8.2 * 1) ≤ Real.exp ((11 : ℕ) * (3 / 4 : ℝ)) :=
              Real.exp_le_exp.mpr (by norm_num)
            _ = (Real.exp (3 / 4 : ℝ)) ^ 11 := by rw [Real.exp_nat_mul]
            _ ≤ 4 ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le h34 11
        rw [show (-8.2 : ℝ) * 1 = -(8.2 * 1) by norm_num, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) h4
      have hnum : limWitnessU ^ 2 / (1 + limWitnessU ^ 2) ≤
          (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * ((2 : ℕ) : ℝ) ^ (-(2 : ℤ)) *
            ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) * (1 : ℝ) ^ 2 * ((4 : ℝ) ^ 11)⁻¹ := by
        norm_num [limWitnessU]
      simp only [Nat.cast_ofNat] at hnum
      exact hnum.trans (by gcongr)
  have hη_nn : ∀ᶠ L in atTop, ∀ t < T L, 0 ≤ η L t :=
    Eventually.of_forall fun _ _ _ ↦ hη₀_pos.le
  have hη_ub : ∀ᶠ L in atTop, ∀ t < T L,
      η L t ≤ (160 * (2 : ℝ) * (2 : ℝ))⁻¹ * Real.exp (-10.5 * 1) :=
    Eventually.of_forall fun _ _ _ ↦ le_rfl
  have hη_ub2 : ∀ᶠ L in atTop, ∀ t < T L,
      0 < η L t ∧ η L t ≤ (160 * (2 : ℝ) * (2 : ℝ))⁻¹ * Real.exp (-10.5 * 1) :=
    Eventually.of_forall fun _ _ _ ↦ ⟨hη₀_pos, le_rfl⟩
  have hη_sum : ∀ᶠ L in atTop, ∑ t ∈ Finset.range (T L), η L t ≤ (2 : ℝ)⁻¹ * Real.log L :=
    (eventually_ge_atTop 3).mono fun L hL3 ↦ by
      have heq : ∑ t ∈ Finset.range (T L), η L t = η₀ := by simp [T, η]
      rw [heq]
      have h3 : Real.exp 1 ≤ (L : ℝ) := by
        have h3' : (3 : ℝ) ≤ L := by exact_mod_cast hL3
        have h2 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
        linarith
      have hlog1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (by positivity)).mpr h3
      have hη_le : η₀ ≤ (2 : ℝ)⁻¹ := by
        have hexp1 : Real.exp (-10.5 * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        dsimp [η₀]; norm_num; linarith
      nlinarith
  have hexact : ∀ (L : ℕ) (hL : 0 < L) s,
      (Real.sqrt L) • weightLayer (gdTrajectory Real.tanh (deltaScale L) limWitnessX
        limWitnessY (η L) (α₀ L) (T L)) (scaledLayerIdx L hL s) = Astar s := fun L hL s ↦ by
    have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hLs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLr
    have h1 : gdTrajectory Real.tanh (deltaScale L) limWitnessX limWitnessY (η L) (α₀ L)
        (T L) = -(η₀ • ∇ (mseLoss Real.tanh (deltaScale L) limWitnessX limWitnessY)
          (0 : ParamSpace L 2)) := by
      have hT : T L = 0 + 1 := rfl
      rw [hT, gdTrajectory_succ, gdTrajectory_zero, gradStep_def]
      change (0 : ParamSpace L 2) - η₀ • _ = _
      rw [zero_sub]
    rw [h1, ← neg_smul, weightLayer_smul, smul_smul]
    ext m n
    rw [Matrix.smul_apply, smul_eq_mul, weightLayer_apply,
      gradient_mseLoss_apply Real.tanh (deltaScale L) tanh_isSmoothActivation.contDiff,
      deltaScale_of_pos hL]
    have hterm : ∀ i : Fin 2,
        hiddenState Real.tanh (Real.sqrt L)⁻¹ (0 : ParamSpace L 2) (limWitnessX i)
          (scaledLayerIdx L hL s).1 n *
        deriv Real.tanh
          ((weightLayer (0 : ParamSpace L 2) (scaledLayerIdx L hL s) *ᵥ
            (hiddenState Real.tanh (Real.sqrt L)⁻¹ (0 : ParamSpace L 2)
              (limWitnessX i) (scaledLayerIdx L hL s).1).ofLp) m) *
        backpropSens Real.tanh (Real.sqrt L)⁻¹ (0 : ParamSpace L 2) (limWitnessX i)
          (limWitnessY i) ((scaledLayerIdx L hL s).1 + 1) m =
        limWitnessX i n * (limWitnessX i m - limWitnessY i m) := fun i ↦ by
      rw [hiddenState_zero_param_eq, weightLayer_zero, Matrix.zero_mulVec, Pi.zero_apply,
        tanh_isSmoothActivation.deriv_zero, mul_one, backpropSens_zero_param_eq, PiLp.sub_apply]
    simp_rw [hterm]
    rw [Nat.cast_ofNat]
    change (Real.sqrt L * -η₀) * ((Real.sqrt L)⁻¹ / 2 * _) =
      (-(η₀ / 2)) * ∑ i : Fin 2, limWitnessX i n * (limWitnessX i m - limWitnessY i m)
    field_simp [hLs.ne']
  have hlim : ∀ ε > 0, ∀ᶠ (L : ℕ) in atTop, ∀ (hL : 0 < L), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt L *
        ‖(Real.sqrt L) •
            weightLayer (gdTrajectory Real.tanh (deltaScale L) limWitnessX limWitnessY (η L)
              (α₀ L) (T L)) (scaledLayerIdx L hL s) -
          Astar s‖ < ε :=
    fun ε hε ↦ (eventually_ge_atTop 1).mono fun L _ hL s _ ↦ by
      rw [hexact L hL s, sub_self, norm_zero, mul_zero]; exact hε
  have hG0_ne : Astar 0 ≠ 0 := by
    intro hzero
    have h11 := congrFun (congrFun hzero 1) 1
    simp only [Astar, G₀, Matrix.of_apply, Fin.sum_univ_two, limWitnessX, limWitnessY,
      PiLp.single_apply, Fin.isValue, PiLp.add_apply, Matrix.zero_apply, limWitnessU] at h11
    norm_num at h11
    have hexp_pos : 0 < Real.exp (-10.5 : ℝ) := Real.exp_pos _
    dsimp [η₀] at h11
    nlinarith
  have hpos_all : ∀ᶠ L in atTop,
      0 < mseLoss Real.tanh (deltaScale L) limWitnessX limWitnessY (α₀ L) ∧ 0 < T L :=
    Eventually.of_forall fun L ↦ by
      dsimp [α₀, T]; rw [hmse0 L]; norm_num [limWitnessU]
  have hpvar := scaling_limit_finite_two_variation (by decide : 0 < 2) (by decide : 0 < 2)
    tanh_isSmoothActivation zero_lt_one limWitness_separated hinit hloss hη_nn hη_ub hη_sum hlim
  exact ⟨2, 2, Real.tanh, 1, limWitnessX, limWitnessY, α₀, η, T, Astar, by decide, by decide,
    zero_lt_one, tanh_isSmoothActivation, limWitness_separated, hinit, hloss, hη_ub2, hη_sum,
    hpos_all, ⟨0, ⟨le_rfl, zero_le_one⟩, hG0_ne⟩, hlim, hpvar⟩

end Papers.arxiv_2204_07261
