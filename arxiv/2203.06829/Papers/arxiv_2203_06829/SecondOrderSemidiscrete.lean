module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.SecondOrderPredictorError

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Semidiscrete $O(\tau^2)$ Error Estimate for `sESAV2`

Fixed-mesh $O(\tau^2)$ temporal convergence of the second-order predictor–corrector stabilized
exponential scalar auxiliary variable (`sESAV2`) scheme toward the space-discrete periodic
Allen–Cahn ODE solution `IsSemidiscreteAllenCahnSolution` on `ZMod M × ZMod M` for every
`[NeZero M]` and discrete initial datum $u_0$ with $\|u_0\|_\infty \le \beta$ (without requiring
$h \le h_0$), following Section 3.2.2 and Section 4.1 of Ju–Li–Qiao (`arXiv:2203.06829v2`).

Both convex open-domain formulations (`U ⊆ ℝ` convex and open with `[-β, β] ⊆ U`, covering
singular potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) and global `C^2`
formulations are proved directly under standard Lean axioms, folding the repaired fixed-mesh 2D
periodic MBP CFL condition `(κ G_h^* / 2 + 2 ε^2 / h^2)⁻¹` into `τ₀ > 0`.

## Main declarations

* **Semidiscrete `sESAV2` $O(\tau^2)$ temporal convergence**:
  `sESAV2_semidiscrete_error_estimate_on_open`,
  `sESAV2_semidiscrete_error_estimate`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Semidiscrete fixed-mesh $O(\tau^2)$ convergence (Section 3.2.2 & Section 4.1):
    `sESAV2_semidiscrete_error_estimate_on_open`, `sESAV2_semidiscrete_error_estimate`.

## Formalization Notes

The convergence proof uses the sharp 2D periodic five-point discrete Laplacian CFL threshold
`(κ G_h^* / 2 + 2 ε^2 / h^2)⁻¹` (corresponding to `sESAV2TimeStepBound` in
`Papers/arxiv_2203_06829/SecondOrderScheme.lean`, repairing the 1D factor in Eq. (3.36)
(`sESAV_MBP_rev1.tex:1402`; see `README.md#formalization-notes`), incorporated directly
into the fixed-mesh step-size threshold `τ₀ > 0`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Semidiscrete $O(\tau^2)$ Error Estimate at Fixed Mesh -/

section SemidiscreteSecondOrder

private lemma discreteL2Norm_midpoint_sub_le {L β : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L)
    {v1 v0 w : ZMod M × ZMod M → ℝ} (h1 : ‖v1‖ ≤ β) (h0 : ‖v0‖ ≤ β) (hw : ‖w‖ ≤ β) :
    discreteL2Norm L M (discreteMidpoint v1 v0 - w) ≤ L * (2 * max 0 β) :=
  (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
    (norm_grid_le_iff.mpr fun p ↦ by
      rw [Pi.sub_apply, discreteMidpoint_apply]
      have a1 := abs_le.mp ((abs_apply_le_norm v1 p).trans (h1.trans (le_max_right 0 β)))
      have a0 := abs_le.mp ((abs_apply_le_norm v0 p).trans (h0.trans (le_max_right 0 β)))
      have aw := abs_le.mp ((abs_apply_le_norm w p).trans (hw.trans (le_max_right 0 β)))
      rw [abs_le]
      constructor <;> linarith) hL)

private lemma abs_discreteLaplacian_le_cn {L B : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ q : ZMod M × ZMod M, |v q| ≤ B)
    (p : ZMod M × ZMod M) : |discreteLaplacian L M v p| ≤ 8 * B / (meshStep L M) ^ 2 := by
  rcases p with ⟨i, j⟩
  have hh2 : 0 < (meshStep L M) ^ 2 := sq_pos_of_pos (meshStep_pos hL)
  rw [discreteLaplacian_apply, abs_div, abs_of_pos hh2]
  refine div_le_div_of_nonneg_right ?_ hh2.le
  have h1 := abs_add_le (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1))
    (-(4 * v (i, j)))
  have h2 := abs_add_le (v (i + 1, j) + v (i - 1, j) + v (i, j + 1)) (v (i, j - 1))
  have h3 := abs_add_le (v (i + 1, j) + v (i - 1, j)) (v (i, j + 1))
  have h4 := abs_add_le (v (i + 1, j)) (v (i - 1, j))
  have h5 : |-(4 * v (i, j))| ≤ 4 * B := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hv (i, j)]
  rw [sub_eq_add_neg]; linarith [hv (i + 1, j), hv (i - 1, j), hv (i, j + 1), hv (i, j - 1)]

private lemma hasDerivAt_discreteLaplacian_cn
    {L : ℝ} {M : ℕ} [NeZero M] {u : ℝ → ZMod M × ZMod M → ℝ}
    {u' : ZMod M × ZMod M → ℝ} {t : ℝ}
    (hd : ∀ q : ZMod M × ZMod M, HasDerivAt (fun s ↦ u s q) (u' q) t)
    (p : ZMod M × ZMod M) :
    HasDerivAt (fun s ↦ discreteLaplacian L M (u s) p) (discreteLaplacian L M u' p) t := by
  rcases p with ⟨i, j⟩
  have hsum := (((((hd (i + 1, j)).add (hd (i - 1, j))).add (hd (i, j + 1))).add
    (hd (i, j - 1))).sub ((hd (i, j)).const_mul 4)).div_const ((meshStep L M) ^ 2)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_ <;>
    simp [discreteLaplacian_apply]

private lemma continuousOn_discreteLaplacian_cn
    {L : ℝ} {M : ℕ} [NeZero M] {u : ℝ → ZMod M × ZMod M → ℝ} {S : Set ℝ}
    (hc : ∀ q : ZMod M × ZMod M, ContinuousOn (fun s ↦ u s q) S) (p : ZMod M × ZMod M) :
    ContinuousOn (fun s ↦ discreteLaplacian L M (u s) p) S := by
  rcases p with ⟨i, j⟩
  have h := (((((hc (i + 1, j)).add (hc (i - 1, j))).add (hc (i, j + 1))).add
    (hc (i, j - 1))).sub ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (4 : ℝ)) S).mul
      (hc (i, j)))).mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ((meshStep L M) ^ 2)⁻¹) S)
  exact h.congr fun s _ ↦ by simp [discreteLaplacian_apply, div_eq_mul_inv]

private lemma continuousOn_sum_finset_cn {α : Type*} (s : Finset α) {S : Set ℝ}
    {g : α → ℝ → ℝ} (hg : ∀ a ∈ s, ContinuousOn (g a) S) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, g a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a s' ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s', g b t) = fun t ↦ g a t + ∑ b ∈ s', g b t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]; exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma abs_slope_sub_left_and_right_cn {g g₁ g₂ : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Set.Icc a b)) (hg1c : ContinuousOn g₁ (Set.Icc a b))
    (hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt g (g₁ r) r)
    (hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Ioo a b, |g₂ r| ≤ B) :
    |(g b - g a) / (b - a) - g₁ a| ≤ B * (b - a) ∧
      |(g b - g a) / (b - a) - g₁ b| ≤ B * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g₁ hab hgc hd1
  obtain ⟨d1, hd1_mem, hslope1⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc.1
    (hg1c.mono (Set.Icc_subset_Icc le_rfl hc.2.le))
    (fun r hr ↦ hd2 r ⟨hr.1, hr.2.trans hc.2⟩)
  obtain ⟨d2, hd2_mem, hslope2⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc.2
    (hg1c.mono (Set.Icc_subset_Icc hc.1.le le_rfl))
    (fun r hr ↦ hd2 r ⟨hc.1.trans hr.1, hr.2⟩)
  have hd1_in : d1 ∈ Set.Ioo a b := ⟨hd1_mem.1, hd1_mem.2.trans hc.2⟩
  have hd2_in : d2 ∈ Set.Ioo a b := ⟨hc.1.trans hd2_mem.1, hd2_mem.2⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB d1 hd1_in)
  refine ⟨?_, ?_⟩
  · have hdiff : g₁ c - g₁ a = g₂ d1 * (c - a) := by
      rw [hslope1, div_mul_cancel₀ _ (sub_ne_zero.mpr hc.1.ne')]
    rw [← hslope, hdiff, abs_mul, abs_of_pos (sub_pos.mpr hc.1)]
    exact mul_le_mul (hB d1 hd1_in) (by linarith [hc.2]) (sub_nonneg.mpr hc.1.le) hB0
  · have hdiff : g₁ c - g₁ b = -(g₂ d2 * (b - c)) := by
      have := congrArg (· * (b - c)) hslope2
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hc.2.ne')] at this; linarith
    rw [← hslope, hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hc.2)]
    exact mul_le_mul (hB d2 hd2_in) (by linarith [hc.1]) (sub_nonneg.mpr hc.2.le) hB0

private lemma abs_midpoint_sub_le_quarter {g g₁ g₂ : ℝ → ℝ} {a b B2 : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Set.Icc a b))
    (hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt g (g₁ r) r)
    (hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Ioo a b, |g₂ r| ≤ B2) :
    |(g b + g a) / 2 - g ((a + b) / 2)| ≤ B2 * (b - a) ^ 2 / 4 := by
  let m := (a + b) / 2; let η := (b - a) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let φ : ℝ → ℝ := fun r ↦ g (m + r) + g (m - r) - 2 * g m
  have hφc : ContinuousOn φ (Set.Icc 0 η) :=
    ((ContinuousOn.comp hgc (f := fun r ↦ m + r) (continuousOn_const.add continuousOn_id)
        fun r hr ↦ ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2],
          by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2]⟩).add
      (ContinuousOn.comp hgc (f := fun r ↦ m - r) (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2],
          by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2]⟩)).sub continuousOn_const
  have hdφ : ∀ r ∈ Set.Ioo 0 η, HasDerivAt φ (g₁ (m + r) - g₁ (m - r)) r := fun r hr ↦ by
    have hp : HasDerivAt (fun t ↦ g (m + t)) (g₁ (m + r)) r :=
      ((hd1 (m + r) ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1],
        by dsimp only [m, η] at hr ⊢; linarith [hr.2]⟩).comp r
        ((hasDerivAt_id r).const_add m)).congr_deriv (mul_one _)
    have hm : HasDerivAt (fun t ↦ g (m - t)) (-g₁ (m - r)) r :=
      ((hd1 (m - r) ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.2],
        by dsimp only [m, η] at hr ⊢; linarith [hr.1]⟩).comp r
        ((hasDerivAt_const r m).sub (hasDerivAt_id r))).congr_deriv (by ring)
    exact ((hp.add hm).sub_const (2 * g m)).congr_deriv (by ring)
  obtain ⟨r₁, hr₁, hslope1⟩ := exists_hasDerivAt_eq_slope φ (fun r ↦ g₁ (m + r) - g₁ (m - r))
    hη hφc hdφ
  have hsub_r1 : ∀ x ∈ Set.Icc (m - r₁) (m + r₁), x ∈ Set.Ioo a b := fun x hx ↦
    ⟨by dsimp only [m, η] at hr₁ hx ⊢; linarith [hr₁.1, hr₁.2, hx.1],
      by dsimp only [m, η] at hr₁ hx ⊢; linarith [hr₁.1, hr₁.2, hx.2]⟩
  obtain ⟨c, hc, hslope2⟩ := exists_hasDerivAt_eq_slope g₁ g₂ (by linarith [hr₁.1])
    (fun x hx ↦ (hd2 x (hsub_r1 x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd2 x (hsub_r1 x (Set.Ioo_subset_Icc_self hx)))
  have hc_in : c ∈ Set.Ioo a b := hsub_r1 c (Set.Ioo_subset_Icc_self hc)
  have hB0 : 0 ≤ B2 := (abs_nonneg _).trans (hB c hc_in)
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp only [add_zero, sub_zero]; ring
  rw [hφ0, sub_zero, sub_zero] at hslope1
  have hdiff1 : g₁ (m + r₁) - g₁ (m - r₁) = g₂ c * (2 * r₁) := by
    have := congrArg (· * (2 * r₁)) hslope2
    rw [show m + r₁ - (m - r₁) = 2 * r₁ by ring] at this
    rw [div_mul_cancel₀ _ (by linarith [hr₁.1])] at this; exact this.symm
  have hφη : φ η = g₂ c * (2 * r₁) * η := by
    have := congrArg (· * η) hslope1
    rw [div_mul_cancel₀ _ hη.ne', hdiff1] at this; exact this.symm
  have htarget : (g b + g a) / 2 - g m = φ η / 2 := by
    dsimp only [φ, m, η]
    rw [show (a + b) / 2 + (b - a) / 2 = b by ring,
      show (a + b) / 2 - (b - a) / 2 = a by ring]; ring
  rw [htarget, hφη, show g₂ c * (2 * r₁) * η / 2 = g₂ c * (r₁ * η) by ring, abs_mul,
    abs_of_pos (mul_pos hr₁.1 hη)]
  calc |g₂ c| * (r₁ * η) ≤ B2 * (η * η) :=
        mul_le_mul (hB c hc_in) (mul_le_mul_of_nonneg_right hr₁.2.le hη.le)
          (mul_nonneg hr₁.1.le hη.le) hB0
    _ = B2 * (b - a) ^ 2 / 4 := by dsimp only [η]; ring

private lemma abs_central_diff_sub_le_quarter {g g₁ g₂ g₃ : ℝ → ℝ} {a b B3 : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Set.Icc a b))
    (hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt g (g₁ r) r)
    (hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ r) r)
    (hd3 : ∀ r ∈ Set.Ioo a b, HasDerivAt g₂ (g₃ r) r)
    (hB : ∀ r ∈ Set.Ioo a b, |g₃ r| ≤ B3) :
    |(g b - g a) / (b - a) - g₁ ((a + b) / 2)| ≤ B3 * (b - a) ^ 2 / 4 := by
  let m := (a + b) / 2; let η := (b - a) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let ψ : ℝ → ℝ := fun r ↦ g (m + r) - g (m - r) - 2 * r * g₁ m
  have hψc : ContinuousOn ψ (Set.Icc 0 η) :=
    ((ContinuousOn.comp hgc (f := fun r ↦ m + r) (continuousOn_const.add continuousOn_id)
        fun r hr ↦ ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2],
          by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2]⟩).sub
      (ContinuousOn.comp hgc (f := fun r ↦ m - r) (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2],
          by dsimp only [m, η] at hr ⊢; linarith [hr.1, hr.2]⟩)).sub
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hdψ : ∀ r ∈ Set.Ioo 0 η, HasDerivAt ψ (g₁ (m + r) + g₁ (m - r) - 2 * g₁ m) r :=
    fun r hr ↦ by
      have hp : HasDerivAt (fun t ↦ g (m + t)) (g₁ (m + r)) r :=
        ((hd1 (m + r) ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.1],
          by dsimp only [m, η] at hr ⊢; linarith [hr.2]⟩).comp r
          ((hasDerivAt_id r).const_add m)).congr_deriv (mul_one _)
      have hm : HasDerivAt (fun t ↦ g (m - t)) (-g₁ (m - r)) r :=
        ((hd1 (m - r) ⟨by dsimp only [m, η] at hr ⊢; linarith [hr.2],
          by dsimp only [m, η] at hr ⊢; linarith [hr.1]⟩).comp r
          ((hasDerivAt_const r m).sub (hasDerivAt_id r))).congr_deriv (by ring)
      have hl : HasDerivAt (fun t ↦ 2 * t * g₁ m) (2 * g₁ m) r :=
        (((hasDerivAt_id r).const_mul 2).mul_const (g₁ m)).congr_deriv (by ring)
      exact ((hp.sub hm).sub hl).congr_deriv (by ring)
  obtain ⟨r₁, hr₁, hslope1⟩ := exists_hasDerivAt_eq_slope ψ
    (fun r ↦ g₁ (m + r) + g₁ (m - r) - 2 * g₁ m) hη hψc hdψ
  have hsub_r1 : ∀ x ∈ Set.Icc (m - r₁) (m + r₁), x ∈ Set.Ioo a b := fun x hx ↦
    ⟨by dsimp only [m, η] at hr₁ hx ⊢; linarith [hr₁.1, hr₁.2, hx.1],
      by dsimp only [m, η] at hr₁ hx ⊢; linarith [hr₁.1, hr₁.2, hx.2]⟩
  have hmid := abs_midpoint_sub_le_quarter (a := m - r₁) (b := m + r₁) (B2 := B3)
    (by linarith [hr₁.1])
    (fun x hx ↦ (hd2 x (hsub_r1 x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd2 x (hsub_r1 x (Set.Ioo_subset_Icc_self hx)))
    (fun x hx ↦ hd3 x (hsub_r1 x (Set.Ioo_subset_Icc_self hx)))
    (fun x hx ↦ hB x (hsub_r1 x (Set.Ioo_subset_Icc_self hx)))
  rw [show (m - r₁ + (m + r₁)) / 2 = m by ring,
    show m + r₁ - (m - r₁) = 2 * r₁ by ring] at hmid
  have hB0 : 0 ≤ B3 := (abs_nonneg _).trans (hB m ⟨by dsimp only [m]; linarith,
    by dsimp only [m]; linarith⟩)
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; simp only [add_zero, sub_zero]; ring
  rw [hψ0, sub_zero, sub_zero] at hslope1
  have hdiv_le : |ψ η / η| ≤ 2 * B3 * η ^ 2 := by
    rw [← hslope1, show g₁ (m + r₁) + g₁ (m - r₁) - 2 * g₁ m =
      2 * ((g₁ (m + r₁) + g₁ (m - r₁)) / 2 - g₁ m) by ring, abs_mul,
      abs_of_pos zero_lt_two]
    have hr_sq : r₁ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hr₁.1.le hr₁.2.le 2
    linarith [hmid, show B3 * (2 * r₁) ^ 2 / 4 = B3 * r₁ ^ 2 by ring,
      mul_le_mul_of_nonneg_left hr_sq hB0]
  have htarget : (g b - g a) / (b - a) - g₁ m = (ψ η / η) / 2 := by
    dsimp only [ψ, m, η]
    rw [show (a + b) / 2 + (b - a) / 2 = b by ring,
      show (a + b) / 2 - (b - a) / 2 = a by ring]
    field_simp [(sub_pos.mpr hab).ne']
  rw [htarget, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
  linarith [hdiv_le, show 2 * B3 * η ^ 2 / 2 = B3 * (b - a) ^ 2 / 4 by dsimp only [η]; ring]

private lemma exists_semidiscrete_ode_time_bounds
    {L T ε β : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi)
    (huSemi_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, uSemi t p ∈ U) :
    let g1 : ℝ → ZMod M × ZMod M → ℝ :=
      fun t p ↦ ε ^ 2 * discreteLaplacian L M (uSemi t) p + f (uSemi t p)
    let s1 : ℝ → ℝ := fun t ↦ -discreteInner L M (fun p ↦ f (uSemi t p)) (g1 t)
    (∀ t ∈ Set.Icc 0 T, ‖uSemi t‖ ≤ β) ∧
    ∃ g2 g3 : ℝ → ZMod M × ZMod M → ℝ, ∃ s2 s3 : ℝ → ℝ,
    ∃ B1 ≥ 0, ∃ B2 ≥ 0, ∃ B3 ≥ 0, ∃ Bs2 ≥ 0, ∃ Bs3 ≥ 0,
      (∀ p, ContinuousOn (fun t ↦ g1 t p) (Set.Icc 0 T)) ∧
      ContinuousOn (fun t ↦ discretePotentialEnergy L M F (uSemi t)) (Set.Icc 0 T) ∧
      ContinuousOn s1 (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt (fun r ↦ g1 r p) (g2 t p) t) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt (fun r ↦ g2 r p) (g3 t p) t) ∧
      (∀ t ∈ Set.Ioc 0 T, HasDerivAt (fun r ↦ discretePotentialEnergy L M F (uSemi r)) (s1 t) t) ∧
      (∀ t ∈ Set.Ioc 0 T, HasDerivAt s1 (s2 t) t) ∧
      (∀ t ∈ Set.Ioc 0 T, HasDerivAt s2 (s3 t) t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p, |g1 t p| ≤ B1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p, |g2 t p| ≤ B2) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p, |g3 t p| ≤ B3) ∧
      (∀ t ∈ Set.Icc 0 T, |s2 t| ≤ Bs2) ∧
      (∀ t ∈ Set.Icc 0 T, |s3 t| ≤ Bs3) := by
  dsimp only
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open (hf.of_le (by norm_num)) hFf
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_c2_U x (hU_sub hx)).continuousAt.continuousWithinAt
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  have hf'_c1_U : ContDiffOn ℝ 1 (deriv f) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU_open).mp hf).2.2
  have hf''_c0_U : ContDiffOn ℝ 0 (deriv (deriv f)) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU_open).mp hf'_c1_U).2.2
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans ((abs_apply_le_norm u0 0).trans hu0_norm)
  obtain ⟨q₂, _, hq₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, hβ_nn⟩
    ((hf''_c0_U.continuousOn.mono hU_sub).abs)
  let Mf2 := |deriv (deriv f) q₂|
  have hMf2_nn : 0 ≤ Mf2 := abs_nonneg _
  have hMf2_bd : ∀ x ∈ Set.Icc (-β) β, |deriv (deriv f) x| ≤ Mf2 := fun x hx ↦ hq₂ hx
  have huSemi_mbp : ∀ t ∈ Set.Icc 0 T, ‖uSemi t‖ ≤ β :=
    semidiscrete_allenCahn_mbp_on_interval hL hU_conv hU_open hU_sub (hf.of_le (by norm_num))
      hmbp hsemi huSemi_mem hu0_norm
  have huSemi_pt : ∀ t ∈ Set.Icc 0 T, ∀ p, |uSemi t p| ≤ β := fun t ht p ↦
    (abs_apply_le_norm (uSemi t) p).trans (huSemi_mbp t ht)
  let hh := meshStep L M; have hh_pos : 0 < hh := meshStep_pos hL
  let Mf := supNormIcc β f; let Mf1 := derivSupNorm β f
  have hMf_nn : 0 ≤ Mf := supNormIcc_nonneg β f; have hMf1_nn : 0 ≤ Mf1 := derivSupNorm_nonneg β f
  let g1 : ℝ → ZMod M × ZMod M → ℝ :=
    fun t p ↦ ε ^ 2 * discreteLaplacian L M (uSemi t) p + f (uSemi t p)
  let g2 : ℝ → ZMod M × ZMod M → ℝ :=
    fun t p ↦ ε ^ 2 * discreteLaplacian L M (g1 t) p + deriv f (uSemi t p) * g1 t p
  let g3 : ℝ → ZMod M × ZMod M → ℝ := fun t p ↦
    ε ^ 2 * discreteLaplacian L M (g2 t) p +
      deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2 + deriv f (uSemi t p) * g2 t p
  obtain ⟨B1, hB1_nn, hB1_eq⟩ : ∃ x ≥ 0, x = ε ^ 2 * (8 * β / hh ^ 2) + Mf :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B2, hB2_nn, hB2_eq⟩ : ∃ x ≥ 0, x = (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B3, hB3_nn, hB3_eq⟩ : ∃ x ≥ 0, x = (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B2 + Mf2 * B1 ^ 2 :=
    ⟨_, by positivity, rfl⟩
  have hg1_bd : ∀ t ∈ Set.Icc 0 T, ∀ p, |g1 t p| ≤ B1 := fun t ht p ↦ by
    have h1 := abs_discreteLaplacian_le_cn hL (huSemi_pt t ht) p
    have h2 : |f (uSemi t p)| ≤ Mf := abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt t ht p))
    have htri := abs_add_le (ε ^ 2 * discreteLaplacian L M (uSemi t) p) (f (uSemi t p))
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)] at htri
    dsimp only [g1]; rw [hB1_eq]; linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)]
  have hg2_bd : ∀ t ∈ Set.Icc 0 T, ∀ p, |g2 t p| ≤ B2 := fun t ht p ↦ by
    have h1 := abs_discreteLaplacian_le_cn hL (hg1_bd t ht) p
    have h2 := abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p))
    have htri := abs_add_le (ε ^ 2 * discreteLaplacian L M (g1 t) p) (deriv f (uSemi t p) * g1 t p)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)] at htri
    dsimp only [g2]; rw [hB2_eq]
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ε),
      mul_le_mul h2 (hg1_bd t ht p) (abs_nonneg _) hMf1_nn,
      show ε ^ 2 * (8 * B1 / hh ^ 2) + Mf1 * B1 = (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B1 by ring]
  have hg3_bd : ∀ t ∈ Set.Icc 0 T, ∀ p, |g3 t p| ≤ B3 := fun t ht p ↦ by
    have h1 := abs_discreteLaplacian_le_cn hL (hg2_bd t ht) p
    have h2 := abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p))
    have h3 := hMf2_bd _ (abs_le.mp (huSemi_pt t ht p))
    have hsq1 : |(g1 t p) ^ 2| ≤ B1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg1_bd t ht p) 2
    let a := ε ^ 2 * discreteLaplacian L M (g2 t) p
    let b := deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2
    let c := deriv f (uSemi t p) * g2 t p
    have ha : |a| ≤ ε ^ 2 * (8 * B2 / hh ^ 2) := by
      dsimp only [a]; rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have hb : |b| ≤ Mf2 * B1 ^ 2 := by
      dsimp only [b]; rw [abs_mul]; exact mul_le_mul h3 hsq1 (abs_nonneg _) hMf2_nn
    have hc : |c| ≤ Mf1 * B2 := by
      dsimp only [c]; rw [abs_mul]; exact mul_le_mul h2 (hg2_bd t ht p) (abs_nonneg _) hMf1_nn
    change |a + b + c| ≤ B3; rw [hB3_eq]
    linarith [(abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl), ha, hb, hc,
      show ε ^ 2 * (8 * B2 / hh ^ 2) + Mf2 * B1 ^ 2 + Mf1 * B2 =
        (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B2 + Mf2 * B1 ^ 2 by ring]
  have hg1_cont : ∀ p, ContinuousOn (fun t ↦ g1 t p) (Set.Icc 0 T) := fun p ↦
    (continuousOn_const.mul (continuousOn_discreteLaplacian_cn hsemi.continuousOn p)).add
      (hf.continuousOn.comp (hsemi.continuousOn p) fun t ht ↦ huSemi_mem t ht p)
  have hf_d_at : ∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt f (deriv f (uSemi t p)) (uSemi t p) :=
    fun t ht p ↦ ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hU_open.mem_nhds (huSemi_mem t (Set.Ioc_subset_Icc_self ht) p))).differentiableAt
      (by simp) |>.hasDerivAt
  have hf'_d_at : ∀ t ∈ Set.Ioc 0 T, ∀ p,
      HasDerivAt (deriv f) (deriv (deriv f) (uSemi t p)) (uSemi t p) :=
    fun t ht p ↦ (hf'_c1_U.contDiffAt
      (hU_open.mem_nhds (huSemi_mem t (Set.Ioc_subset_Icc_self ht) p))).differentiableAt
      (by simp) |>.hasDerivAt
  have hg1_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt (fun s ↦ g1 s p) (g2 t p) t :=
    fun t ht p ↦ ((hasDerivAt_discreteLaplacian_cn (hsemi.ode t ht) p).const_mul (ε ^ 2)).add
      ((hf_d_at t ht p).comp t (hsemi.ode t ht p))
  have hg2_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt (fun s ↦ g2 s p) (g3 t p) t :=
    fun t ht p ↦ by
      have hlap :=
        (hasDerivAt_discreteLaplacian_cn (L := L) (hg1_deriv t ht) p).const_mul (ε ^ 2)
      have hprod := ((hf'_d_at t ht p).comp t (hsemi.ode t ht p)).mul (hg1_deriv t ht p)
      exact (hlap.add hprod).congr_deriv (by dsimp only [g3, g1, Function.comp_apply]; ring)
  let s1 : ℝ → ℝ := fun t ↦ -discreteInner L M (fun p ↦ f (uSemi t p)) (g1 t)
  let s2 : ℝ → ℝ := fun t ↦
    -(discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g1 t) +
      discreteInner L M (fun p ↦ f (uSemi t p)) (g2 t))
  let s3 : ℝ → ℝ := fun t ↦
    -(discreteInner L M
        (fun p ↦ deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2 + deriv f (uSemi t p) * g2 t p)
        (g1 t) +
      2 * discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g2 t) +
      discreteInner L M (fun p ↦ f (uSemi t p)) (g3 t))
  have hse_cont : ContinuousOn (fun t ↦ discretePotentialEnergy L M F (uSemi t)) (Set.Icc 0 T) := by
    have heq : (fun t ↦ discretePotentialEnergy L M F (uSemi t)) =
        fun t ↦ hh ^ 2 * ∑ p : ZMod M × ZMod M, F (uSemi t p) := by
      ext t; simp [discretePotentialEnergy_def, discreteInner_def, hh]
    rw [heq]; exact continuousOn_const.mul (continuousOn_sum_finset_cn _ fun p _ ↦
      hF_cont.comp (hsemi.continuousOn p) fun t ht ↦ abs_le.mp (huSemi_pt t ht p))
  have hs1_cont : ContinuousOn s1 (Set.Icc 0 T) := by
    have heq : s1 = fun t ↦ -hh ^ 2 * ∑ p : ZMod M × ZMod M, f (uSemi t p) * g1 t p := by
      ext t; simp [s1, discreteInner_def, hh]
    rw [heq]; exact continuousOn_const.mul (continuousOn_sum_finset_cn _ fun p _ ↦
      (hf_cont.comp (hsemi.continuousOn p) fun t ht ↦ abs_le.mp (huSemi_pt t ht p)).mul
        (hg1_cont p))
  have hse_d : ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt (fun r ↦ discretePotentialEnergy L M F (uSemi r)) (s1 t) t := fun t ht ↦ by
    have heq : (fun r ↦ discretePotentialEnergy L M F (uSemi r)) =
        fun r ↦ hh ^ 2 * ∑ p : ZMod M × ZMod M, F (uSemi r p) := by
      ext r; simp [discretePotentialEnergy_def, discreteInner_def, hh]
    rw [heq]
    have hsum : HasDerivAt (fun r ↦ ∑ p : ZMod M × ZMod M, F (uSemi r p))
        (∑ p : ZMod M × ZMod M, -f (uSemi t p) * g1 t p) t :=
      HasDerivAt.fun_sum fun p _ ↦
        (hFf (uSemi t p) (huSemi_mem t (Set.Ioc_subset_Icc_self ht) p)).comp t (hsemi.ode t ht p)
    exact (hsum.const_mul (hh ^ 2)).congr_deriv (by
      simp only [s1, discreteInner_def, hh, neg_mul, Finset.sum_neg_distrib, mul_neg])
  have hs1_d : ∀ t ∈ Set.Ioc 0 T, HasDerivAt s1 (s2 t) t := fun t ht ↦ by
    have heq : s1 = fun r ↦ -hh ^ 2 * ∑ p : ZMod M × ZMod M, f (uSemi r p) * g1 r p := by
      ext r; simp [s1, discreteInner_def, hh]
    rw [heq]
    have hsum : HasDerivAt (fun r ↦ ∑ p : ZMod M × ZMod M, f (uSemi r p) * g1 r p)
        (∑ p : ZMod M × ZMod M,
          ((deriv f (uSemi t p) * g1 t p) * g1 t p + f (uSemi t p) * g2 t p)) t :=
      HasDerivAt.fun_sum fun p _ ↦
        ((hf_d_at t ht p).comp t (hsemi.ode t ht p)).mul (hg1_deriv t ht p)
    exact (hsum.const_mul (-hh ^ 2)).congr_deriv (by
      simp only [s2, discreteInner_def, hh, Finset.sum_add_distrib]; ring)
  have hs2_d : ∀ t ∈ Set.Ioc 0 T, HasDerivAt s2 (s3 t) t := fun t ht ↦ by
    have heq : s2 = fun r ↦ -hh ^ 2 * ∑ p : ZMod M × ZMod M,
        (deriv f (uSemi r p) * (g1 r p) ^ 2 + f (uSemi r p) * g2 r p) := by
      ext r
      have hsum1 : ∑ p : ZMod M × ZMod M, (deriv f (uSemi r p) * g1 r p) * g1 r p =
          ∑ p : ZMod M × ZMod M, deriv f (uSemi r p) * (g1 r p) ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by ring
      simp only [s2, discreteInner_def, hh]
      rw [hsum1, Finset.sum_add_distrib]
      ring
    rw [heq]
    have hsum : HasDerivAt
        (fun r ↦ ∑ p : ZMod M × ZMod M,
          (deriv f (uSemi r p) * (g1 r p) ^ 2 + f (uSemi r p) * g2 r p))
        (∑ p : ZMod M × ZMod M,
          ((deriv (deriv f) (uSemi t p) * g1 t p) * (g1 t p) ^ 2 +
            deriv f (uSemi t p) * (2 * g1 t p * g2 t p) +
            ((deriv f (uSemi t p) * g1 t p) * g2 t p + f (uSemi t p) * g3 t p))) t :=
      HasDerivAt.fun_sum fun p _ ↦ by
        have hsq : HasDerivAt (fun r ↦ (g1 r p) ^ 2) (2 * g1 t p * g2 t p) t :=
          ((hg1_deriv t ht p).pow 2).congr_deriv (by push_cast; ring)
        have ha := ((hf'_d_at t ht p).comp t (hsemi.ode t ht p)).mul hsq
        have hb := ((hf_d_at t ht p).comp t (hsemi.ode t ht p)).mul (hg2_deriv t ht p)
        exact ha.add hb
    have hsplit : ∀ p : ZMod M × ZMod M,
        (deriv (deriv f) (uSemi t p) * g1 t p) * (g1 t p) ^ 2 +
          deriv f (uSemi t p) * (2 * g1 t p * g2 t p) +
          ((deriv f (uSemi t p) * g1 t p) * g2 t p + f (uSemi t p) * g3 t p) =
        ((deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2 + deriv f (uSemi t p) * g2 t p) * g1 t p +
          2 * ((deriv f (uSemi t p) * g1 t p) * g2 t p)) + f (uSemi t p) * g3 t p :=
      fun p ↦ by ring
    exact (hsum.const_mul (-hh ^ 2)).congr_deriv (by
      rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [s3, discreteInner_def, hh]
      ring)
  have hl2_pt : ∀ (φ : ZMod M × ZMod M → ℝ) (B : ℝ), (∀ p, |φ p| ≤ B) →
      discreteL2Norm L M φ ≤ L * B := fun φ B hφ ↦
    (discreteL2Norm_le_mul_norm hL.le _).trans
      (mul_le_mul_of_nonneg_left (norm_grid_le_iff.mpr hφ) hL.le)
  have hinner_bd : ∀ {v w : ZMod M × ZMod M → ℝ} {A B : ℝ}, 0 ≤ A → (∀ p, |v p| ≤ A) →
      (∀ p, |w p| ≤ B) → |discreteInner L M v w| ≤ L ^ 2 * (A * B) :=
    fun {v w} {A B} hA hv hw ↦
      ((abs_discreteInner_le L M v w).trans (mul_le_mul (hl2_pt v A hv) (hl2_pt w B hw)
        (discreteL2Norm_nonneg L M w) (mul_nonneg hL.le hA))).trans_eq (by ring)
  obtain ⟨Bs2, hBs2_nn, hBs2_eq⟩ : ∃ x ≥ 0, x = L ^ 2 * (Mf1 * B1 ^ 2 + Mf * B2) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Bs3, hBs3_nn, hBs3_eq⟩ :
      ∃ x ≥ 0, x = L ^ 2 * (Mf2 * B1 ^ 3 + 3 * Mf1 * B1 * B2 + Mf * B3) :=
    ⟨_, by positivity, rfl⟩
  have hs2_bd : ∀ t ∈ Set.Icc 0 T, |s2 t| ≤ Bs2 := fun t ht ↦ by
    have h1 := hinner_bd (v := fun p ↦ deriv f (uSemi t p) * g1 t p) (w := g1 t)
      (mul_nonneg hMf1_nn hB1_nn)
      (fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p)))
          (hg1_bd t ht p) (abs_nonneg _) hMf1_nn)
      (hg1_bd t ht)
    have h2 := hinner_bd (v := fun p ↦ f (uSemi t p)) (w := g2 t) hMf_nn
      (fun p ↦ abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt t ht p))) (hg2_bd t ht)
    dsimp only [s2]; rw [abs_neg, hBs2_eq]
    linarith [abs_add_le (discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g1 t))
      (discreteInner L M (fun p ↦ f (uSemi t p)) (g2 t)), h1, h2,
      show L ^ 2 * (Mf1 * B1 * B1) + L ^ 2 * (Mf * B2) =
        L ^ 2 * (Mf1 * B1 ^ 2 + Mf * B2) by ring]
  have hs3_bd : ∀ t ∈ Set.Icc 0 T, |s3 t| ≤ Bs3 := fun t ht ↦ by
    have h1 := hinner_bd
      (v := fun p ↦ deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2 + deriv f (uSemi t p) * g2 t p)
      (w := g1 t) (add_nonneg (mul_nonneg hMf2_nn (sq_nonneg B1)) (mul_nonneg hMf1_nn hB2_nn))
      (fun p ↦ by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_pow]
          exact mul_le_mul (hMf2_bd _ (abs_le.mp (huSemi_pt t ht p)))
            (pow_le_pow_left₀ (abs_nonneg _) (hg1_bd t ht p) 2) (by positivity) hMf2_nn
        · rw [abs_mul]
          exact mul_le_mul (abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p)))
            (hg2_bd t ht p) (abs_nonneg _) hMf1_nn)
      (hg1_bd t ht)
    have h2 := hinner_bd (v := fun p ↦ deriv f (uSemi t p) * g1 t p) (w := g2 t)
      (mul_nonneg hMf1_nn hB1_nn)
      (fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p)))
          (hg1_bd t ht p) (abs_nonneg _) hMf1_nn)
      (hg2_bd t ht)
    have h3 := hinner_bd (v := fun p ↦ f (uSemi t p)) (w := g3 t) hMf_nn
      (fun p ↦ abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt t ht p))) (hg3_bd t ht)
    let I1 := discreteInner L M
      (fun p ↦ deriv (deriv f) (uSemi t p) * (g1 t p) ^ 2 + deriv f (uSemi t p) * g2 t p) (g1 t)
    let I2 := discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g2 t)
    let I3 := discreteInner L M (fun p ↦ f (uSemi t p)) (g3 t)
    have htri := (abs_add_le (I1 + 2 * I2) I3).trans (add_le_add (abs_add_le I1 (2 * I2)) le_rfl)
    have h2' : |2 * I2| ≤ 2 * (L ^ 2 * (Mf1 * B1 * B2)) := by
      rw [abs_mul, abs_of_pos zero_lt_two]; exact mul_le_mul_of_nonneg_left h2 zero_le_two
    change |-(I1 + 2 * I2 + I3)| ≤ Bs3; rw [abs_neg, hBs3_eq]
    linarith [htri, h1, h2', h3,
      show L ^ 2 * ((Mf2 * B1 ^ 2 + Mf1 * B2) * B1) +
          2 * (L ^ 2 * (Mf1 * B1 * B2)) + L ^ 2 * (Mf * B3) =
        L ^ 2 * (Mf2 * B1 ^ 3 + 3 * Mf1 * B1 * B2 + Mf * B3) by ring]
  exact ⟨huSemi_mbp, g2, g3, s2, s3, B1, hB1_nn, B2, hB2_nn, B3, hB3_nn, Bs2, hBs2_nn,
    Bs3, hBs3_nn, hg1_cont, hse_cont, hs1_cont, hg1_deriv, hg2_deriv, hse_d, hs1_d, hs2_d,
    hg1_bd, hg2_bd, hg3_bd, hs2_bd, hs3_bd⟩

private lemma exists_semidiscrete_cn_truncation_bounds
    {L T ε β κ : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hκ0 : 0 ≤ κ)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi)
    (huSemi_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, uSemi t p ∈ U) :
    (∀ t ∈ Set.Icc 0 T, ‖uSemi t‖ ≤ β) ∧
    ∃ B_ut_h ≥ 0, ∃ Ce_h > 0,
      ∀ tk tk1 τ : ℝ, 0 ≤ tk → 0 < τ → tk1 = tk + τ → tk1 ≤ T →
        let tHalf := tk + τ / 2
        discreteL2Norm L M (discreteTimeDiff τ (uSemi tk1) (uSemi tk)) ≤ L * B_ut_h ∧
        discreteL2Norm L M (uSemi tHalf - uSemi tk) ≤ (L * B_ut_h / 2) * τ ∧
        (∃ rU1 : ZMod M × ZMod M → ℝ, ∃ rS1 : ℝ,
          discreteL2Norm L M rU1 ≤ Ce_h * (τ + 0) ∧ |rS1| ≤ Ce_h * (τ + 0) ∧
          discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk) =
            ε ^ 2 • discreteLaplacian L M (uSemi tHalf) +
              savWeight L M F (uSemi tk) (discretePotentialEnergy L M F (uSemi tk)) •
                (fun p ↦ f (uSemi tk p)) -
              (κ * savWeight L M F (uSemi tk) (discretePotentialEnergy L M F (uSemi tk))) •
                (uSemi tHalf - uSemi tk) + rU1 ∧
          (discretePotentialEnergy L M F (uSemi tHalf) -
              discretePotentialEnergy L M F (uSemi tk)) / (τ / 2) =
            -savWeight L M F (uSemi tk) (discretePotentialEnergy L M F (uSemi tk)) *
              discreteInner L M (fun p ↦ f (uSemi tk p))
                (discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk)) + rS1) ∧
        (∃ rU2 : ZMod M × ZMod M → ℝ, ∃ rS2 : ℝ,
          discreteL2Norm L M rU2 ≤ Ce_h * (τ ^ 2 + 0) ∧ |rS2| ≤ Ce_h * (τ ^ 2 + 0) ∧
          discreteTimeDiff τ (uSemi tk1) (uSemi tk) =
            ε ^ 2 • discreteLaplacian L M (discreteMidpoint (uSemi tk1) (uSemi tk)) +
              savWeight L M F (uSemi tHalf) (discretePotentialEnergy L M F (uSemi tHalf)) •
                (fun p ↦ f (uSemi tHalf p)) -
              (κ * savWeight L M F (uSemi tHalf)
                  (discretePotentialEnergy L M F (uSemi tHalf))) •
                (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf) + rU2 ∧
          (discretePotentialEnergy L M F (uSemi tk1) -
              discretePotentialEnergy L M F (uSemi tk)) / τ =
            -savWeight L M F (uSemi tHalf) (discretePotentialEnergy L M F (uSemi tHalf)) *
              discreteInner L M (fun p ↦ f (uSemi tHalf p))
                (discreteTimeDiff τ (uSemi tk1) (uSemi tk)) +
              κ * savWeight L M F (uSemi tHalf) (discretePotentialEnergy L M F (uSemi tHalf)) *
                discreteInner L M (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
                  (discreteTimeDiff τ (uSemi tk1) (uSemi tk)) + rS2) := by
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let Mf := supNormIcc β f; let Mf1 := derivSupNorm β f
  have hMf_nn : 0 ≤ Mf := supNormIcc_nonneg β f; have hMf1_nn : 0 ≤ Mf1 := derivSupNorm_nonneg β f
  let hh := meshStep L M
  let g1 : ℝ → ZMod M × ZMod M → ℝ :=
    fun t p ↦ ε ^ 2 * discreteLaplacian L M (uSemi t) p + f (uSemi t p)
  let s1 : ℝ → ℝ := fun t ↦ -discreteInner L M (fun p ↦ f (uSemi t p)) (g1 t)
  obtain ⟨huSemi_mbp, g2, g3, s2, s3, B1, hB1_nn, B2, hB2_nn, B3, _, Bs2, hBs2_nn, Bs3, _,
    hg1_cont, hse_cont, hs1_cont, hg1_deriv, hg2_deriv, hse_d, hs1_d, hs2_d,
    hg1_bd, hg2_bd, hg3_bd, hs2_bd, hs3_bd⟩ :=
    exists_semidiscrete_ode_time_bounds hL hU_conv hU_open hU_sub hf hFf hmbp hu0_norm hsemi
      huSemi_mem
  have huSemi_pt : ∀ t ∈ Set.Icc 0 T, ∀ p, |uSemi t p| ≤ β := fun t ht p ↦
    (abs_apply_le_norm (uSemi t) p).trans (huSemi_mbp t ht)
  have hl2_pt : ∀ (φ : ZMod M × ZMod M → ℝ) (B : ℝ), (∀ p, |φ p| ≤ B) →
      discreteL2Norm L M φ ≤ L * B := fun φ B hφ ↦
    (discreteL2Norm_le_mul_norm hL.le _).trans
      (mul_le_mul_of_nonneg_left (norm_grid_le_iff.mpr hφ) hL.le)
  have hinner_bd : ∀ {v w : ZMod M × ZMod M → ℝ} {A B : ℝ}, 0 ≤ A → (∀ p, |v p| ≤ A) →
      (∀ p, |w p| ≤ B) → |discreteInner L M v w| ≤ L ^ 2 * (A * B) :=
    fun {v w} {A B} hA hv hw ↦
      ((abs_discreteInner_le L M v w).trans (mul_le_mul (hl2_pt v A hv) (hl2_pt w B hw)
        (discreteL2Norm_nonneg L M w) (mul_nonneg hL.le hA))).trans_eq (by ring)
  obtain ⟨Ce1_h, hCe1_pos, hCe1_eq⟩ : ∃ x > 0,
      x = max (L * (B2 + (Mf1 + κ) * B1)) (Bs2 + L ^ 2 * (Mf * B2)) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Ce2_u, hCe2u_eq⟩ : ∃ x,
      x = L * (B3 / 4 + ε ^ 2 * (2 * B2 / hh ^ 2) + κ * (B2 / 4)) := ⟨_, rfl⟩
  obtain ⟨Ce2_s, hCe2s_eq⟩ : ∃ x,
      x = Bs3 / 4 + L ^ 2 * Mf * (B3 / 4) + κ * L ^ 2 * (B2 / 4) * B1 := ⟨_, rfl⟩
  obtain ⟨Ce_h, hCe_pos, hCe1_le, hCe2u_le, hCe2s_le⟩ :
      ∃ x > 0, Ce1_h ≤ x ∧ Ce2_u ≤ x ∧ Ce2_s ≤ x :=
    ⟨max Ce1_h (max Ce2_u Ce2_s + 1), lt_max_of_lt_left hCe1_pos, le_max_left _ _,
      ((le_max_left Ce2_u Ce2_s).trans (by linarith)).trans (le_max_right _ _),
      ((le_max_right Ce2_u Ce2_s).trans (by linarith)).trans (le_max_right _ _)⟩
  refine ⟨huSemi_mbp, B1, hB1_nn, Ce_h, hCe_pos,
    fun tk tk1 τ htk_nn hτ htk1_eq htk1_leT ↦ ?_⟩
  dsimp only
  let tHalf := tk + τ / 2
  have htk_mem : tk ∈ Set.Icc 0 T := ⟨htk_nn, (by linarith [htk1_eq] : tk ≤ tk1).trans htk1_leT⟩
  have htHalf_mem : tHalf ∈ Set.Icc 0 T := ⟨by dsimp only [tHalf]; positivity,
    (by dsimp only [tHalf]; linarith [htk1_eq] : tHalf ≤ tk1).trans htk1_leT⟩
  have huDiff_any : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → ∀ p, |uSemi b p - uSemi a p| ≤
      B1 * (b - a) := fun a b ha hab hb p ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ uSemi s p) (fun s ↦ g1 s p)
      hab ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc ha hb))
      (fun r hr ↦ hsemi.ode r ⟨ha.trans_lt hr.1, hr.2.le.trans hb⟩ p)
    have hdiv : |(uSemi b p - uSemi a p) / (b - a)| ≤ B1 := by
      rw [← hslope]; exact hg1_bd c ⟨ha.trans hc.1.le, hc.2.le.trans hb⟩ p
    rw [abs_div, abs_of_pos (sub_pos.mpr hab)] at hdiv
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp hdiv
  have hduRef_pt : ∀ p, |discreteTimeDiff τ (uSemi tk1) (uSemi tk) p| ≤ B1 := fun p ↦ by
    rw [discreteTimeDiff_apply, abs_div, abs_of_pos hτ]
    exact (div_le_iff₀ hτ).mpr
      ((huDiff_any tk tk1 htk_nn (by linarith [htk1_eq]) htk1_leT p).trans_eq
        (by rw [htk1_eq]; ring))
  have hlt_half : tk < tHalf := by dsimp only [tHalf]; linarith
  have huHalf_l2 : discreteL2Norm L M (uSemi tHalf - uSemi tk) ≤ (L * B1 / 2) * τ :=
    (hl2_pt _ (B1 * (τ / 2)) fun p ↦
      (huDiff_any tk tHalf htk_nn hlt_half htHalf_mem.2 p).trans_eq
        (by dsimp only [tHalf]; ring)).trans_eq (by ring)
  have hsub_half : ∀ p, |(uSemi tHalf p - uSemi tk p) / (τ / 2) - g1 tk p| ≤ B2 * τ ∧
      |(uSemi tHalf p - uSemi tk p) / (τ / 2) - g1 tHalf p| ≤ B2 * τ := fun p ↦ by
    have hm := abs_slope_sub_left_and_right_cn hlt_half
      ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htHalf_mem.2))
      ((hg1_cont p).mono (Set.Icc_subset_Icc htk_nn htHalf_mem.2))
      (fun r hr ↦ hsemi.ode r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htHalf_mem.2⟩ p)
      (fun r hr ↦ hg1_deriv r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htHalf_mem.2⟩ p)
      (fun r hr ↦ hg2_bd r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htHalf_mem.2⟩ p)
    rw [show tHalf - tk = τ / 2 by dsimp only [tHalf]; ring] at hm
    exact ⟨hm.1.trans (mul_le_mul_of_nonneg_left (by linarith) hB2_nn),
      hm.2.trans (mul_le_mul_of_nonneg_left (by linarith) hB2_nn)⟩
  have huHalf_pt : ∀ p, |uSemi tHalf p - uSemi tk p| ≤ B1 * τ := fun p ↦
    (huDiff_any tk tHalf htk_nn hlt_half htHalf_mem.2 p).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [tHalf]; linarith) hB1_nn)
  let rU1 := discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk) -
    (ε ^ 2 • discreteLaplacian L M (uSemi tHalf) + (fun p ↦ f (uSemi tk p)) -
      κ • (uSemi tHalf - uSemi tk))
  let rS1 := (discretePotentialEnergy L M F (uSemi tHalf) -
    discretePotentialEnergy L M F (uSemi tk)) / (τ / 2) +
    discreteInner L M (fun p ↦ f (uSemi tk p)) (discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk))
  have hrU1_le : discreteL2Norm L M rU1 ≤ Ce_h * (τ + 0) := by
    rw [add_zero]
    have hpt : ∀ p, |rU1 p| ≤ B2 * τ + Mf1 * (B1 * τ) + κ * (B1 * τ) := fun p ↦ by
      have h1 := (hsub_half p).2
      have h2 := (abs_sub_le_derivSupNorm_mul hf_reg (abs_le.mp (huSemi_pt tHalf htHalf_mem p))
        (abs_le.mp (huSemi_pt tk htk_mem p))).trans
        (mul_le_mul_of_nonneg_left (huHalf_pt p) hMf1_nn)
      have h3 : |κ * (uSemi tHalf p - uSemi tk p)| ≤ κ * (B1 * τ) := by
        rw [abs_mul, abs_of_nonneg hκ0]; exact mul_le_mul_of_nonneg_left (huHalf_pt p) hκ0
      rw [show rU1 p = ((uSemi tHalf p - uSemi tk p) / (τ / 2) - g1 tHalf p) +
        (f (uSemi tHalf p) - f (uSemi tk p)) + κ * (uSemi tHalf p - uSemi tk p) by
          simp only [rU1, g1, discreteTimeDiff_apply, Pi.sub_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]; ring]
      linarith [abs_add_le (((uSemi tHalf p - uSemi tk p) / (τ / 2) - g1 tHalf p) +
        (f (uSemi tHalf p) - f (uSemi tk p))) (κ * (uSemi tHalf p - uSemi tk p)),
        abs_add_le ((uSemi tHalf p - uSemi tk p) / (τ / 2) - g1 tHalf p)
          (f (uSemi tHalf p) - f (uSemi tk p))]
    have hc1 : L * (B2 + (Mf1 + κ) * B1) ≤ Ce_h := by
      have : L * (B2 + (Mf1 + κ) * B1) ≤ Ce1_h := by
        rw [hCe1_eq]; exact (le_max_left _ _).trans (by linarith)
      exact this.trans hCe1_le
    exact (hl2_pt rU1 _ hpt).trans ((by ring :
      L * (B2 * τ + Mf1 * (B1 * τ) + κ * (B1 * τ)) = (L * (B2 + (Mf1 + κ) * B1)) * τ) ▸
        mul_le_mul_of_nonneg_right hc1 hτ.le)
  have hrS1_le : |rS1| ≤ Ce_h * (τ + 0) := by
    rw [add_zero]
    have hm_s := (abs_slope_sub_left_and_right_cn hlt_half
      (hse_cont.mono (Set.Icc_subset_Icc htk_nn htHalf_mem.2))
      (hs1_cont.mono (Set.Icc_subset_Icc htk_nn htHalf_mem.2))
      (fun r hr ↦ hse_d r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htHalf_mem.2⟩)
      (fun r hr ↦ hs1_d r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htHalf_mem.2⟩)
      (fun r hr ↦ hs2_bd r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htHalf_mem.2⟩)).1
    rw [show tHalf - tk = τ / 2 by dsimp only [tHalf]; ring] at hm_s
    have hm_s' := hm_s.trans (mul_le_mul_of_nonneg_left (by linarith : τ / 2 ≤ τ) hBs2_nn)
    have hin := hinner_bd (v := fun p ↦ f (uSemi tk p))
      (w := discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk) - g1 tk) hMf_nn
      (fun p ↦ abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt tk htk_mem p)))
      (fun p ↦ by simpa only [Pi.sub_apply, discreteTimeDiff_apply] using (hsub_half p).1)
    have hc2 : Bs2 + L ^ 2 * (Mf * B2) ≤ Ce_h := by
      have : Bs2 + L ^ 2 * (Mf * B2) ≤ Ce1_h := by
        rw [hCe1_eq]; exact (le_max_right _ _).trans (by linarith)
      exact this.trans hCe1_le
    rw [show rS1 = ((discretePotentialEnergy L M F (uSemi tHalf) -
        discretePotentialEnergy L M F (uSemi tk)) / (τ / 2) - s1 tk) +
        discreteInner L M (fun p ↦ f (uSemi tk p))
          (discreteTimeDiff (τ / 2) (uSemi tHalf) (uSemi tk) - g1 tk) by
      dsimp only [rS1, s1]; rw [discreteInner_sub_right]; ring]
    exact ((abs_add_le _ _).trans (add_le_add hm_s' hin)).trans
      ((by ring : Bs2 * τ + L ^ 2 * (Mf * (B2 * τ)) = (Bs2 + L ^ 2 * (Mf * B2)) * τ).trans_le
        (mul_le_mul_of_nonneg_right hc2 hτ.le))
  have hlt_tk1 : tk < tk1 := by linarith [htk1_eq]
  have htHalf_eq : (tk + tk1) / 2 = tHalf := by dsimp only [tHalf]; linarith [htk1_eq]
  have hmid_pt : ∀ p, |discreteMidpoint (uSemi tk1) (uSemi tk) p - uSemi tHalf p| ≤
      B2 * τ ^ 2 / 4 := fun p ↦ by
    have hm := abs_midpoint_sub_le_quarter hlt_tk1
      ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
      (fun r hr ↦ hsemi.ode r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg1_deriv r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg2_bd r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htk1_leT⟩ p)
    rw [htHalf_eq, show tk1 - tk = τ by linarith [htk1_eq], add_comm (uSemi tk1 p)] at hm
    simpa only [discreteMidpoint_apply, add_comm (uSemi tk p)] using hm
  have hcd_pt : ∀ p, |discreteTimeDiff τ (uSemi tk1) (uSemi tk) p - g1 tHalf p| ≤
      B3 * τ ^ 2 / 4 := fun p ↦ by
    have hm := abs_central_diff_sub_le_quarter hlt_tk1
      ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
      (fun r hr ↦ hsemi.ode r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg1_deriv r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg2_deriv r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg3_bd r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htk1_leT⟩ p)
    rw [htHalf_eq, show tk1 - tk = τ by linarith [htk1_eq]] at hm
    simpa only [discreteTimeDiff_apply] using hm
  let rU2 := discreteTimeDiff τ (uSemi tk1) (uSemi tk) -
    (ε ^ 2 • discreteLaplacian L M (discreteMidpoint (uSemi tk1) (uSemi tk)) +
      (fun p ↦ f (uSemi tHalf p)) - κ • (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf))
  let rS2 := (discretePotentialEnergy L M F (uSemi tk1) -
    discretePotentialEnergy L M F (uSemi tk)) / τ +
    discreteInner L M (fun p ↦ f (uSemi tHalf p)) (discreteTimeDiff τ (uSemi tk1) (uSemi tk)) -
    κ * discreteInner L M (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
      (discreteTimeDiff τ (uSemi tk1) (uSemi tk))
  have hrU2_le : discreteL2Norm L M rU2 ≤ Ce_h * (τ ^ 2 + 0) := by
    rw [add_zero]
    have hpt : ∀ p, |rU2 p| ≤
        (B3 / 4 + ε ^ 2 * (2 * B2 / hh ^ 2) + κ * (B2 / 4)) * τ ^ 2 := fun p ↦ by
      have hlap_d := abs_discreteLaplacian_le_cn hL
        (v := discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
        (fun q ↦ by simpa only [Pi.sub_apply] using hmid_pt q) p
      have hlap_sub := congrFun (discreteLaplacian_sub L M
        (discreteMidpoint (uSemi tk1) (uSemi tk)) (uSemi tHalf)) p
      rw [Pi.sub_apply] at hlap_sub
      have h2 : |-(ε ^ 2 * (discreteLaplacian L M (discreteMidpoint (uSemi tk1) (uSemi tk)) p -
          discreteLaplacian L M (uSemi tHalf) p))| ≤ ε ^ 2 * (2 * B2 / hh ^ 2) * τ ^ 2 := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε), ← hlap_sub]
        exact (mul_le_mul_of_nonneg_left hlap_d (sq_nonneg ε)).trans_eq (by dsimp only [hh]; ring)
      have h3 : |κ * (discreteMidpoint (uSemi tk1) (uSemi tk) p - uSemi tHalf p)| ≤
          κ * (B2 / 4) * τ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hκ0]
        exact (mul_le_mul_of_nonneg_left (hmid_pt p) hκ0).trans_eq (by ring)
      let c1 := discreteTimeDiff τ (uSemi tk1) (uSemi tk) p - g1 tHalf p
      let c2 := -(ε ^ 2 * (discreteLaplacian L M (discreteMidpoint (uSemi tk1) (uSemi tk)) p -
        discreteLaplacian L M (uSemi tHalf) p))
      let c3 := κ * (discreteMidpoint (uSemi tk1) (uSemi tk) p - uSemi tHalf p)
      rw [show rU2 p = c1 + c2 + c3 by
        simp only [rU2, c1, c2, c3, g1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring]
      linarith [abs_add_le (c1 + c2) c3, abs_add_le c1 c2, hcd_pt p, h2, h3]
    exact (hl2_pt rU2 _ hpt).trans ((by rw [hCe2u_eq]; ring :
      L * ((B3 / 4 + ε ^ 2 * (2 * B2 / hh ^ 2) + κ * (B2 / 4)) * τ ^ 2) = Ce2_u * τ ^ 2) ▸
        mul_le_mul_of_nonneg_right hCe2u_le (sq_nonneg τ))
  have hrS2_le : |rS2| ≤ Ce_h * (τ ^ 2 + 0) := by
    rw [add_zero]
    have hcd_s := abs_central_diff_sub_le_quarter hlt_tk1
      (hse_cont.mono (Set.Icc_subset_Icc htk_nn htk1_leT))
      (fun r hr ↦ hse_d r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩)
      (fun r hr ↦ hs1_d r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩)
      (fun r hr ↦ hs2_d r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩)
      (fun r hr ↦ hs3_bd r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htk1_leT⟩)
    rw [htHalf_eq, show tk1 - tk = τ by linarith [htk1_eq]] at hcd_s
    have hin1 := hinner_bd (v := fun p ↦ f (uSemi tHalf p))
      (w := discreteTimeDiff τ (uSemi tk1) (uSemi tk) - g1 tHalf) hMf_nn
      (fun p ↦ abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt tHalf htHalf_mem p)))
      (fun p ↦ by simpa only [Pi.sub_apply] using hcd_pt p)
    have hin2 := hinner_bd (v := discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
      (w := discreteTimeDiff τ (uSemi tk1) (uSemi tk)) (by positivity : 0 ≤ B2 * τ ^ 2 / 4)
      (fun p ↦ by simpa only [Pi.sub_apply] using hmid_pt p) hduRef_pt
    have hm_in2 : |-(κ * discreteInner L M (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
        (discreteTimeDiff τ (uSemi tk1) (uSemi tk)))| ≤ κ * L ^ 2 * (B2 / 4) * B1 * τ ^ 2 := by
      rw [abs_neg, abs_mul, abs_of_nonneg hκ0]
      exact (mul_le_mul_of_nonneg_left hin2 hκ0).trans_eq (by ring)
    let d1 := (discretePotentialEnergy L M F (uSemi tk1) -
      discretePotentialEnergy L M F (uSemi tk)) / τ - s1 tHalf
    let d2 := discreteInner L M (fun p ↦ f (uSemi tHalf p))
      (discreteTimeDiff τ (uSemi tk1) (uSemi tk) - g1 tHalf)
    let d3 := -(κ * discreteInner L M (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf)
      (discreteTimeDiff τ (uSemi tk1) (uSemi tk)))
    rw [show rS2 = d1 + d2 + d3 by
      dsimp only [rS2, d1, d2, d3, s1]; rw [discreteInner_sub_right]; ring]
    have hsum : |d1 + d2 + d3| ≤ Ce2_s * τ ^ 2 := by
      rw [hCe2s_eq]
      linarith [abs_add_le (d1 + d2) d3, abs_add_le d1 d2, hcd_s, hin1, hm_in2,
        show Bs3 * τ ^ 2 / 4 + L ^ 2 * (Mf * (B3 * τ ^ 2 / 4)) +
          κ * L ^ 2 * (B2 / 4) * B1 * τ ^ 2 =
          (Bs3 / 4 + L ^ 2 * Mf * (B3 / 4) + κ * L ^ 2 * (B2 / 4) * B1) * τ ^ 2 by ring]
    exact hsum.trans (mul_le_mul_of_nonneg_right hCe2s_le (sq_nonneg τ))
  have hg0_one := savWeight_discretePotentialEnergy L M F (uSemi tk)
  have hgHalf_one := savWeight_discretePotentialEnergy L M F (uSemi tHalf)
  refine ⟨hl2_pt _ B1 hduRef_pt, huHalf_l2, ⟨rU1, rS1, hrU1_le, hrS1_le, ?_, ?_⟩,
    ⟨rU2, rS2, hrU2_le, hrS2_le, ?_, ?_⟩⟩
  · dsimp only [rU1, tHalf]; rw [hg0_one, one_smul, mul_one]; ext p; simp
  · dsimp only [rS1, tHalf]; rw [hg0_one]; ring
  · dsimp only [rU2, tHalf]; rw [hgHalf_one, one_smul, mul_one]; ext p; simp
  · dsimp only [rS2, tHalf]; rw [hgHalf_one]; ring

private noncomputable def sESAV2CFLFixedMesh (L ε β κ : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  (κ * savWeightUpperBoundFixedMesh L ε β M F u0 / 2 + 2 * ε ^ 2 / (meshStep L M) ^ 2)⁻¹

private lemma sESAV2CFLFixedMesh_pos {L ε β κ : ℝ} {M : ℕ} [NeZero M] (F : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (hL : 0 < L) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    0 < sESAV2CFLFixedMesh L ε β κ M F u0 := by
  dsimp only [sESAV2CFLFixedMesh]
  have hh : 0 < meshStep L M := meshStep_pos hL
  have h1 : 0 ≤ κ * savWeightUpperBoundFixedMesh L ε β M F u0 / 2 :=
    div_nonneg (mul_nonneg hκ (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le) zero_le_two
  have h2 : 0 < 2 * ε ^ 2 / (meshStep L M) ^ 2 := by positivity
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos h1 h2)

private lemma sESAV2_rollout_mbp_both_fixedMesh
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hF_cont : ContinuousOn F (Set.Icc (-β) β))
    (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) :
    ∀ n : ℕ, ‖u n‖ ≤ β ∧ ‖uHat n‖ ≤ β := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  have hrec : ∀ n : ℕ, ‖u n‖ ≤ β := fun n ↦ by
    induction n with
    | zero => rwa [hroll.initU]
    | succ n ih =>
      have huHat_n : ‖uHat n‖ ≤ β :=
        norm_uNext_le_of_isSESAV1Step hL (half_pos hτ) hmbp hf_reg hκ ih (hroll.step n).predictor
      have hsHat_n := sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll n
      have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (uHat n) := by
        rw [potentialLowerBound_def]
        exact discretePotentialEnergy_ge_neg hF_cont huHat_n
      have hgHat_le : savWeight L M F (uHat n) (sHat n) ≤ G := by
        rw [savWeight_eq_exp_sub, show G = savWeightUpperBoundFixedMesh L ε β M F u0 from rfl,
          savWeightUpperBoundFixedMesh_def]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2τ_ge : κ * G + 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤ 2 / τ := by
        dsimp only [sESAV2CFLFixedMesh, G] at hdt ⊢
        have hinv_le := inv_anti₀ hτ hdt
        rw [inv_inv] at hinv_le
        have h2mul := mul_le_mul_of_nonneg_left hinv_le zero_le_two
        linarith [show 2 * (κ * savWeightUpperBoundFixedMesh L ε β M F u0 / 2 +
            2 * ε ^ 2 / (meshStep L M) ^ 2) =
            κ * savWeightUpperBoundFixedMesh L ε β M F u0 + 4 * ε ^ 2 / (meshStep L M) ^ 2 by ring,
          show 2 * τ⁻¹ = 2 / τ by ring]
      have hstab : 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤
          2 / τ - κ * savWeight L M F (uHat n) (sHat n) := by
        have hkg := mul_le_mul_of_nonneg_left hgHat_le hκ0
        linarith
      exact norm_uNext_le_of_isSESAV2Step_of_inv_dt_cond hL hκ0 hτ hmbp hf_reg hκ hstab ih
        huHat_n (hroll.step n)
  exact fun n ↦ ⟨hrec n, norm_uNext_le_of_isSESAV1Step hL (half_pos hτ) hmbp hf_reg hκ (hrec n)
    (hroll.step n).predictor⟩

private lemma sESAV2_savWeight_le_fixedMesh
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hF_cont : ContinuousOn F (Set.Icc (-β) β))
    (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) (n : ℕ) :
    savWeight L M F (u n) (s n) ≤ savWeightUpperBoundFixedMesh L ε β M F u0 ∧
      savWeight L M F (uHat n) (sHat n) ≤ savWeightUpperBoundFixedMesh L ε β M F u0 := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  obtain ⟨hu_n, huHat_n⟩ := sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0
    hdt hroll n
  have hs_n := s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hτ hroll n
  have hsHat_n := sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll n
  have hpot_u : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (u n) := by
    rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu_n
  have hpot_hat : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (uHat n) := by
    rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont huHat_n
  rw [savWeight_eq_exp_sub, savWeight_eq_exp_sub, savWeightUpperBoundFixedMesh_def]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

private noncomputable def sESAV2LapFactorFixedMesh (L ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ × ℝ :=
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let r1 := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  (r1, 1 + r1 / 2)

private noncomputable def sESAV2LapBoundFixedMesh (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  let fb := sESAV2LapFactorFixedMesh L ε β κ M F f u0
  Real.sqrt fb.2 * Real.exp (fb.1 * fb.2 * T / 2) *
    discreteL2Norm L M (discreteLaplacian L M u0)

private lemma sESAV2LapBoundFixedMesh_nonneg (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    0 ≤ sESAV2LapBoundFixedMesh L T ε β κ M F f u0 := by
  dsimp only [sESAV2LapBoundFixedMesh, sESAV2LapFactorFixedMesh]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (discreteL2Norm_nonneg L M _)

private noncomputable def sESAV2H2BoundFixedMesh (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  (1 + 2 * ε ^ 2) * sESAV2LapBoundFixedMesh L T ε β κ M F f u0 +
    savWeightUpperBoundFixedMesh L ε β M F u0 * |L| * (2 * supNormIcc β f + 2 * κ * max 0 β)

private lemma sESAV2H2BoundFixedMesh_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (L T ε β : ℝ) (M : ℕ)
    [NeZero M] (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    0 ≤ sESAV2H2BoundFixedMesh L T ε β κ M F f u0 := by
  dsimp only [sESAV2H2BoundFixedMesh]
  have h1 : 0 ≤ (1 + 2 * ε ^ 2) * sESAV2LapBoundFixedMesh L T ε β κ M F f u0 :=
    mul_nonneg (by positivity) (sESAV2LapBoundFixedMesh_nonneg L T ε β κ M F f u0)
  have h2 : 0 ≤ savWeightUpperBoundFixedMesh L ε β M F u0 * |L| *
      (2 * supNormIcc β f + 2 * κ * max 0 β) :=
    mul_nonneg (mul_nonneg (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le (abs_nonneg L))
      (add_nonneg (mul_nonneg zero_le_two (supNormIcc_nonneg β f))
        (mul_nonneg (mul_nonneg zero_le_two hκ) (le_max_left 0 β)))
  exact add_nonneg h1 h2

private lemma sESAV2_laplacian_growth_rec_fixedMesh
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat) :
    (∀ k : ℕ, k ≤ Nat.floor (T / τ) →
        discreteL2Norm L M (discreteLaplacian L M (uHat k)) ≤
          sESAV2LapBoundFixedMesh L T ε β κ M F f u0) ∧
    (∀ k : ℕ, k ≤ Nat.floor (T / τ) →
        discreteL2Norm L M (discreteLaplacian L M (u k)) ≤
          sESAV2LapBoundFixedMesh L T ε β κ M F f u0) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  let r1 := (sESAV2LapFactorFixedMesh L ε β κ M F f u0).1
  let b1 := (sESAV2LapFactorFixedMesh L ε β κ M F f u0).2
  let rate := r1 * b1
  have hr1_nn : 0 ≤ r1 := add_nonneg
    (mul_nonneg hκ0 (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le)
    (div_nonneg (sq_nonneg _) (by positivity))
  have hb1_ge1 : 1 ≤ b1 := by have hb_eq : b1 = 1 + r1 / 2 := rfl; linarith
  have hb1_nn : 0 ≤ b1 := by linarith
  have hrate_nn : 0 ≤ rate := mul_nonneg hr1_nn hb1_nn
  have hhat_sq : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (uHat k))) ^ 2 ≤
      b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := fun k ↦ by
    have hu_k := (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).1
    have hg_k := (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).1
    have hsq := discreteLaplacian_sq_le_of_isSESAV1Step hL hε hκ0 (half_pos hτ) hf_reg hu_k hg_k
      (hroll.step k).predictor
    have hcoeff : 1 + r1 * (τ / 2) ≤ b1 := by
      have hb_eq : b1 = 1 + r1 / 2 := rfl
      have hle : r1 * (τ / 2) ≤ r1 / 2 := by nlinarith
      linarith
    exact hsq.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  have hhat_step : ∀ k : ℕ, discreteL2Norm L M (discreteLaplacian L M (uHat k)) ≤
      Real.sqrt b1 * discreteL2Norm L M (discreteLaplacian L M (u k)) := fun k ↦ by
    have hsqrt := Real.sqrt_le_sqrt (hhat_sq k)
    rwa [Real.sqrt_sq (discreteL2Norm_nonneg L M _), Real.sqrt_mul hb1_nn,
      Real.sqrt_sq (discreteL2Norm_nonneg L M _)] at hsqrt
  have hrec : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 ≤
      (1 + rate * τ) ^ k * (discreteL2Norm L M (discreteLaplacian L M u0)) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [hroll.initU]
    | succ k ih =>
      have huHat_k :=
        (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).2
      have hgHat_k :=
        (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).2
      have hnext := discreteLaplacian_sq_le_of_isSESAV2Step hL hε hκ0 hτ hf_reg huHat_k hgHat_k
        (hroll.step k)
      have hhat_mul : r1 * τ * (discreteL2Norm L M (discreteLaplacian L M (uHat k))) ^ 2 ≤
          r1 * τ * (b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2) :=
        mul_le_mul_of_nonneg_left (hhat_sq k) (mul_nonneg hr1_nn hτ.le)
      have hfactor : (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 +
          r1 * τ * (b1 * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2) =
          (1 + rate * τ) * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := by
        dsimp [rate]; ring
      have hmid : (discreteL2Norm L M (discreteLaplacian L M (u (k + 1)))) ^ 2 ≤
          (1 + rate * τ) * (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 := by
        dsimp only [r1, sESAV2LapFactorFixedMesh] at hhat_mul hfactor
        linarith
      exact hmid.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by rw [pow_succ']; ring))
  have hraw : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      discreteL2Norm L M (discreteLaplacian L M (u k)) ≤
        Real.exp (rate * T / 2) * discreteL2Norm L M (discreteLaplacian L M u0) := fun k hk ↦ by
    have hpow_exp : (1 + rate * τ) ^ k ≤ (Real.exp (rate * T / 2)) ^ 2 := by
      have h2 : (1 + rate * τ) ^ k ≤ Real.exp ((k : ℝ) * (rate * τ)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rate * τ)]) k
      have hkτ : (k : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
        ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
      exact h2.trans ((Real.exp_le_exp.mpr (by
        calc (k : ℝ) * (rate * τ) = rate * ((k : ℝ) * τ) := by ring
          _ ≤ rate * T := mul_le_mul_of_nonneg_left hkτ hrate_nn)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring))
    have hsqrt := Real.sqrt_le_sqrt
      ((hrec k).trans (mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)))
    rwa [Real.sqrt_sq (discreteL2Norm_nonneg L M _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (discreteL2Norm_nonneg L M _))] at hsqrt
  have hb1_sqrt : 1 ≤ Real.sqrt b1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb1_ge1
  refine ⟨fun k hk ↦ (hhat_step k).trans ?_, fun k hk ↦ (hraw k hk).trans ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (hraw k hk) (Real.sqrt_nonneg b1)
    simpa only [sESAV2LapBoundFixedMesh, b1, rate, r1, mul_assoc] using hmul
  · have hnn : 0 ≤ Real.exp (rate * T / 2) * discreteL2Norm L M (discreteLaplacian L M u0) :=
      mul_nonneg (Real.exp_pos _).le (discreteL2Norm_nonneg L M _)
    simpa only [sESAV2LapBoundFixedMesh, b1, rate, r1, mul_assoc] using
      le_mul_of_one_le_left hnn hb1_sqrt

private lemma sESAV2_h2_and_timeDiff_le_fixedMesh
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat)
    {n : ℕ} (hn : n + 1 ≤ Nat.floor (T / τ)) :
    τ⁻¹ * discreteL2Norm L M (u (n + 1) - u n) +
      discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      sESAV2H2BoundFixedMesh L T ε β κ M F f u0 := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  obtain ⟨_, hlap_u⟩ := sESAV2_laplacian_growth_rec_fixedMesh (T := T) hL hT hε hτ hτ1 hF_cont
    hmbp hf_reg hκ hu0 hdt hroll
  have hlap_n1 := hlap_u (n + 1) hn
  have hlap_n := hlap_u n (Nat.le_of_succ_le hn)
  have htd := discreteTimeDiff_l2_le_of_isSESAV2Step hL.le hκ0
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).1
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).2
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll (n + 1)).1
    (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).2
    (hroll.step n)
  have htd_eq : discreteL2Norm L M (discreteTimeDiff τ (u (n + 1)) (u n)) =
      τ⁻¹ * discreteL2Norm L M (u (n + 1) - u n) := by
    rw [discreteTimeDiff_def, discreteL2Norm_smul, abs_of_pos (inv_pos.mpr hτ)]
  have hnl_le : savWeightUpperBoundFixedMesh L ε β M F u0 * L * (supNormIcc β f + 2 * κ * β) ≤
      savWeightUpperBoundFixedMesh L ε β M F u0 * |L| *
        (2 * supNormIcc β f + 2 * κ * max 0 β) := by
    rw [abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (by linarith [supNormIcc_nonneg β f])
        (mul_le_mul_of_nonneg_left (le_max_right 0 β) (by positivity)))
      (mul_nonneg (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le hL.le)
  have hε_lap : (ε ^ 2 / 2) * (discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) +
      discreteL2Norm L M (discreteLaplacian L M (u n))) ≤
      2 * ε ^ 2 * sESAV2LapBoundFixedMesh L T ε β κ M F f u0 := by
    have hsum := add_le_add hlap_n1 hlap_n
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ε ^ 2 / 2)
    have hnn := mul_nonneg (sq_nonneg ε) (sESAV2LapBoundFixedMesh_nonneg L T ε β κ M F f u0)
    linarith
  dsimp only [sESAV2H2BoundFixedMesh]; rw [← htd_eq]; linarith

private lemma sESAV2_hat_h2_and_timeDiff_le_fixedMesh
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    τ⁻¹ * discreteL2Norm L M (uHat n - u n) +
      discreteL2Norm L M (discreteLaplacian L M (uHat n)) ≤
      sESAV2H2BoundFixedMesh L T ε β κ M F f u0 := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  obtain ⟨hhat_u, _⟩ := sESAV2_laplacian_growth_rec_fixedMesh (T := T) hL hT hε hτ hτ1 hF_cont
    hmbp hf_reg hκ hu0 hdt hroll
  have hlap_hat := hhat_u n hn
  have htd := discreteTimeDiff_l2_le_of_isSESAV1Step hL.le hκ0 (half_pos hτ)
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).1
    (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).1
    (hroll.step n).predictor
  have htd_eq : discreteL2Norm L M (discreteTimeDiff (τ / 2) (uHat n) (u n)) =
      2 * (τ⁻¹ * discreteL2Norm L M (uHat n - u n)) := by
    rw [discreteTimeDiff_def, discreteL2Norm_smul, abs_of_pos (inv_pos.mpr (half_pos hτ)),
      inv_div, div_eq_mul_inv]; ring
  have htd_le : τ⁻¹ * discreteL2Norm L M (uHat n - u n) ≤
      ε ^ 2 * sESAV2LapBoundFixedMesh L T ε β κ M F f u0 +
        savWeightUpperBoundFixedMesh L ε β M F u0 * L * supNormIcc β f := by
    have hmul := mul_le_mul_of_nonneg_left hlap_hat (sq_nonneg ε)
    linarith [htd, htd_eq, mul_nonneg (inv_nonneg.mpr hτ.le)
      (discreteL2Norm_nonneg L M (uHat n - u n))]
  have hnl_le : savWeightUpperBoundFixedMesh L ε β M F u0 * L * supNormIcc β f ≤
      savWeightUpperBoundFixedMesh L ε β M F u0 * |L| *
        (2 * supNormIcc β f + 2 * κ * max 0 β) := by
    rw [abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left
      (by linarith [supNormIcc_nonneg β f, mul_nonneg hκ0 (le_max_left 0 β)])
      (mul_nonneg (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le hL.le)
  have hlap_nonneg := sESAV2LapBoundFixedMesh_nonneg L T ε β κ M F f u0
  dsimp only [sESAV2H2BoundFixedMesh]
  nlinarith [sq_nonneg ε]

private noncomputable def sESAV2WeightLowerBoundFixedMesh (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let F0 := supNormIcc β f
  let M2 := sESAV2H2BoundFixedMesh L T ε β κ M F f u0
  Real.exp (-potentialLowerBound L β F -
    G * |L| * (F0 + 2 * κ * max 0 β) * M2 * T - G * |L| * F0 * M2 - L ^ 2 * supNormIcc β F)

private lemma sESAV2_weight_lower_fixedMesh
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    {uHat : ℕ → ZMod M × ZMod M → ℝ} {sHat : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hdt : τ ≤ sESAV2CFLFixedMesh L ε β κ M F u0)
    (hroll : IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    sESAV2WeightLowerBoundFixedMesh L T ε β κ M F f u0 ≤ savWeight L M F (u n) (s n) ∧
      sESAV2WeightLowerBoundFixedMesh L T ε β κ M F f u0 ≤ savWeight L M F (uHat n) (sHat n) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let F0 := supNormIcc β f
  let M2 := sESAV2H2BoundFixedMesh L T ε β κ M F f u0
  have hG_pos : 0 < G := savWeightUpperBoundFixedMesh_pos L ε β M F u0
  have hF0_nn : 0 ≤ F0 := supNormIcc_nonneg β f
  have hM2_nn : 0 ≤ M2 := sESAV2H2BoundFixedMesh_nonneg hκ0 L T ε β M F f u0
  have hs_rec : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      s 0 - G * L * (F0 + 2 * κ * max 0 β) * M2 * (k : ℝ) * τ ≤ s k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hih := ih (Nat.le_of_succ_le hk1)
      obtain ⟨_, _, hs_step⟩ := (isSESAV2Step_iff_var hτ).mp (hroll.step k)
      have hu_k :=
        (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).1
      have huHat_k :=
        (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).2
      have hu_k1 :=
        (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll (k + 1)).1
      have hmid_l2 : discreteL2Norm L M (discreteMidpoint (u (k + 1)) (u k) - uHat k) ≤
          L * (2 * max 0 β) :=
        discreteL2Norm_midpoint_sub_le hL.le hu_k1 hu_k huHat_k
      have hh2 := sESAV2_h2_and_timeDiff_le_fixedMesh hL hT hε hτ hτ1 hF_cont hmbp hf_reg hκ
        hu0 hdt hroll hk1
      have hdiff_le : discreteL2Norm L M (u (k + 1) - u k) ≤ M2 * τ := by
        have h1 : τ⁻¹ * discreteL2Norm L M (u (k + 1) - u k) ≤ M2 := by
          linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (u (k + 1)))]
        have hmul := mul_le_mul_of_nonneg_right h1 hτ.le
        rw [mul_assoc, mul_comm _ τ, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hmul
        exact hmul
      have hinner_le : discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k) ≤ L * (F0 + 2 * κ * max 0 β) * M2 * τ := by
        have hf_l2 : discreteL2Norm L M (fun p ↦ f (uHat k p)) ≤ L * F0 :=
          (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
            (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
              (abs_le.mp ((abs_apply_le_norm (uHat k) p).trans huHat_k))) hL.le)
        have htri_l2 : discreteL2Norm L M
              ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k)) ≤
            L * (F0 + 2 * κ * max 0 β) := by
          refine (discreteL2Norm_sub_le L M _ _).trans ?_
          rw [discreteL2Norm_smul, abs_of_nonneg hκ0]
          linarith [mul_le_mul_of_nonneg_left hmid_l2 hκ0]
        calc discreteInner L M _ (u (k + 1) - u k)
            ≤ |discreteInner L M _ (u (k + 1) - u k)| := le_abs_self _
          _ ≤ discreteL2Norm L M _ * discreteL2Norm L M (u (k + 1) - u k) :=
              abs_discreteInner_le L M _ _
          _ ≤ (L * (F0 + 2 * κ * max 0 β)) * (M2 * τ) :=
              mul_le_mul htri_l2 hdiff_le (discreteL2Norm_nonneg L M _)
                (mul_nonneg hL.le (add_nonneg hF0_nn (mul_nonneg (mul_nonneg zero_le_two hκ0)
                  (le_max_left 0 β))))
          _ = L * (F0 + 2 * κ * max 0 β) * M2 * τ := by ring
      have hg_pos := savWeight_pos L M F (uHat k) (sHat k)
      have hg_le :=
        (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll k).2
      have hterm_le : savWeight L M F (uHat k) (sHat k) *
          discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k) ≤ G * L * (F0 + 2 * κ * max 0 β) * M2 * τ := by
        rcases le_or_gt 0 (discreteInner L M
            ((fun p ↦ f (uHat k p)) - κ • (discreteMidpoint (u (k + 1)) (u k) - uHat k))
            (u (k + 1) - u k)) with hnn | hneg
        · exact (mul_le_mul hg_le hinner_le hnn hG_pos.le).trans_eq (by ring)
        · exact (mul_nonpos_of_nonneg_of_nonpos hg_pos.le hneg.le).trans (by positivity)
      rw [hs_step, Nat.cast_add, Nat.cast_one]; linarith
  have hs_n := hs_rec n hn
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hprod_le : (G * L * (F0 + 2 * κ * max 0 β) * M2) * ((n : ℝ) * τ) ≤
      (G * L * (F0 + 2 * κ * max 0 β) * M2) * T :=
    mul_le_mul_of_nonneg_left hnτ (mul_nonneg (mul_nonneg (mul_nonneg hG_pos.le hL.le)
      (add_nonneg hF0_nn (mul_nonneg (mul_nonneg zero_le_two hκ0) (le_max_left 0 β))))
      hM2_nn)
  have hs0_ge : -potentialLowerBound L β F ≤ s 0 := by
    rw [hroll.initS, potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu0
  have hsn_ge : -potentialLowerBound L β F - G * L * (F0 + 2 * κ * max 0 β) * M2 * T ≤ s n := by
    linarith
  have hu_n := (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).1
  have huHat_n :=
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).2
  have hE1_u := discretePotentialEnergy_le_mul_supNormIcc L hF_cont hu_n
  have hE1_hat := discretePotentialEnergy_le_mul_supNormIcc L hF_cont huHat_n
  obtain ⟨_, hsHat_eq⟩ := (isSESAV1Step_iff_var (half_pos hτ)).mp (hroll.step n).predictor
  have hf_l2_n : discreteL2Norm L M (fun p ↦ f (u n p)) ≤ L * F0 :=
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm (u n) p).trans hu_n))) hL.le)
  have hhat_td := sESAV2_hat_h2_and_timeDiff_le_fixedMesh hL hT hε hτ hτ1 hF_cont hmbp hf_reg hκ
    hu0 hdt hroll hn
  have hhat_diff : discreteL2Norm L M (uHat n - u n) ≤ M2 := by
    have h1 : τ⁻¹ * discreteL2Norm L M (uHat n - u n) ≤ M2 := by
      linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (uHat n))]
    have hmul := mul_le_mul_of_nonneg_right h1 hτ.le
    rw [mul_assoc, mul_comm _ τ, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hmul
    exact hmul.trans (mul_le_of_le_one_right hM2_nn hτ1)
  have hinner_hat : discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n) ≤ L * F0 * M2 := by
    calc discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)
        ≤ |discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)| := le_abs_self _
      _ ≤ discreteL2Norm L M (fun p ↦ f (u n p)) * discreteL2Norm L M (uHat n - u n) :=
          abs_discreteInner_le L M _ _
      _ ≤ (L * F0) * M2 :=
          mul_le_mul hf_l2_n hhat_diff (discreteL2Norm_nonneg L M _) (mul_nonneg hL.le hF0_nn)
      _ = L * F0 * M2 := by ring
  have hg_u_pos := savWeight_pos L M F (u n) (s n)
  have hg_u_le := (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0 hdt hroll n).1
  have hterm_hat : savWeight L M F (u n) (s n) *
      discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n) ≤ G * L * F0 * M2 := by
    rcases le_or_gt 0 (discreteInner L M (fun p ↦ f (u n p)) (uHat n - u n)) with hnn | hneg
    · exact (mul_le_mul hg_u_le hinner_hat hnn hG_pos.le).trans_eq (by ring)
    · exact (mul_nonpos_of_nonneg_of_nonpos hg_u_pos.le hneg.le).trans (by positivity)
  have hsHat_ge : s n - G * L * F0 * M2 ≤ sHat n := by rw [hsHat_eq]; linarith
  dsimp only [sESAV2WeightLowerBoundFixedMesh]
  rw [abs_of_pos hL, savWeight_eq_exp_sub, savWeight_eq_exp_sub]
  dsimp only [G, F0, M2] at hsn_ge hsHat_ge
  constructor <;> refine Real.exp_le_exp.mpr ?_
  · have hnonneg : 0 ≤ G * L * F0 * M2 := by positivity
    linarith
  · linarith

/-- **Semidiscrete $O(\tau^2)$ error estimate for `sESAV2` (convex open-domain version)**:
for any fixed spatial mesh `M` (`[NeZero M]`) and discrete initial datum `u0` with `‖u0‖ ≤ β`,
if $u_{h,e}(t)$ solves the space-discrete Allen–Cahn ODE (`IsSemidiscreteAllenCahnSolution`) with
initial datum $u_0$ and takes values in $U$ on $[0, T]$, then there exist constants $\tau_0 > 0$
and $C_h > 0$ (independent of $\tau$, with the fixed-mesh 2D MBP CFL bound
$(\kappa G_h^* / 2 + 2 \varepsilon^2 / h^2)^{-1}$ incorporated into $\tau_0$) such that whenever
$0 < \tau \le \tau_0$,
$$\|u^n - u_{h,e}(t_n)\| + \|\nabla_h (u^n - u_{h,e}(t_n))\| + |s^n - E_{1h}(u_{h,e}(t_n))|
  \le C_h \tau^2, \qquad 0 \le n \le \lfloor T / \tau \rfloor.$$ -/
theorem sESAV2_semidiscrete_error_estimate_on_open
    {L T ε β κ : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi)
    (huSemi_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, uSemi t p ∈ U) :
    ∃ τ₀ > 0, ∃ Ch > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
        ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
          IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat →
            ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
              let tn := (n : ℝ) * τ
              let se := discretePotentialEnergy L M F (uSemi tn)
              let eu := u n - uSemi tn
              discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) +
                |s n - se| ≤ Ch * τ ^ 2 := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open (hf.of_le (by norm_num)) hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  obtain ⟨huSemi_mbp, B_ut_h, hB_ut_nn, Ce_h, _, htrunc⟩ :=
    exists_semidiscrete_cn_truncation_bounds hL hκ0 hU_conv hU_open hU_sub hf hFf hmbp hu0_norm
      hsemi huSemi_mem
  let Mf := supNormIcc β f
  let eBound := discreteAllenCahnEnergy L M ε F u0
  let gLower := sESAV2WeightLowerBoundFixedMesh L T ε β κ M F f u0
  let gUpper := savWeightUpperBoundFixedMesh L ε β M F u0
  let Cg := savNonlinearLipschitzConst L β F f eBound gUpper
  let uDiffBound := L * B_ut_h
  let uHalfDiffBound := L * B_ut_h / 2
  let uMidRefBound := L * (2 * max 0 β)
  let uStabBound := L * (2 * max 0 β)
  let cA := 4 + 2 * gUpper * κ + 8 * Cg ^ 2 + 8 * Cg ^ 2 * uHalfDiffBound ^ 2 * κ ^ 2
  let C5 := 4 * (gUpper * L * Mf) ^ 2
  let Chat := (C5 + 1) * cA + 5
  have hCg_pos : 0 < Cg := savNonlinearLipschitzConst_pos _ _ _ _ _ _
  have hgL_pos : 0 < gLower := Real.exp_pos _
  have hgU_pos : 0 < gUpper := savWeightUpperBoundFixedMesh_pos L ε β M F u0
  have hChat_pos : 0 < Chat := by
    have : 0 < cA := by dsimp only [cA, uHalfDiffBound]; positivity
    have : 0 ≤ C5 := by dsimp only [C5]; positivity
    dsimp only [Chat]; positivity
  let cHat := 12 * Cg ^ 2 + 12 * (κ * Cg * uMidRefBound) ^ 2 + 12 * (gUpper * κ) ^ 2 +
    Cg * uDiffBound + κ * Cg * uMidRefBound * uDiffBound + κ * gUpper * uDiffBound
  let C1 := cHat * Chat + (18 * (gUpper * κ) ^ 2 + κ * gUpper * uDiffBound + 3)
  let C2 := 2 * Cg * uDiffBound + 2 * κ * Cg * uMidRefBound * uDiffBound +
    3 * (gUpper * (L * Mf + κ * uStabBound)) ^ 2 + 2 * κ * gUpper * uDiffBound + 1
  let cMax := max (max C1 C2) 1
  have hcMax_pos : 0 < cMax := by dsimp only [cMax]; positivity
  let τ_pred := 1 / (4 * (2 * Cg * uHalfDiffBound + 1))
  have hτ_pred_pos : 0 < τ_pred := by dsimp only [τ_pred, uHalfDiffBound]; positivity
  let τ_cfl := sESAV2CFLFixedMesh L ε β κ M F u0
  have hτ_cfl_pos : 0 < τ_cfl := sESAV2CFLFixedMesh_pos F u0 hL hε hκ0
  let τ₀ := min (min (min 1 τ_pred) (1 / (2 * cMax))) τ_cfl
  have hτ₀_pos : 0 < τ₀ :=
    lt_min (lt_min (lt_min zero_lt_one hτ_pred_pos) (by positivity)) hτ_cfl_pos
  let Rconst := Real.sqrt
    (Real.exp (4 * cMax * T) * ((0 : ℝ) ^ 2 + 2 * T * (cHat * Chat + 7) * Ce_h ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr
    (by dsimp only [Rconst, cHat, uDiffBound, uMidRefBound]; positivity)
  let Ch := (1 / min 1 ε) * Real.sqrt 3 * Rconst
  refine ⟨τ₀, hτ₀_pos, Ch, by positivity, fun τ hτ hτ_le u s uHat sHat hroll n hn ↦ ?_⟩
  have hτ1 : τ ≤ 1 :=
    ((hτ_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hτ_pr : τ ≤ τ_pred :=
    ((hτ_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ_small : τ ≤ 1 / (2 * cMax) := (hτ_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hdt : τ ≤ τ_cfl := hτ_le.trans (min_le_right _ _)
  have hroll' : IsSESAV2Rollout L ε κ τ M F f (u 0) u s uHat sHat := by
    simpa only [hroll.initU] using hroll
  have hl2_pt : ∀ (φ : ZMod M × ZMod M → ℝ) (B : ℝ), (∀ p, |φ p| ≤ B) →
      discreteL2Norm L M φ ≤ L * B := fun φ B hφ ↦
    (discreteL2Norm_le_mul_norm hL.le _).trans
      (mul_le_mul_of_nonneg_left (norm_grid_le_iff.mpr hφ) hL.le)
  have hse_le_at : ∀ t ∈ Set.Icc 0 T,
      discretePotentialEnergy L M F (uSemi t) ≤ eBound := fun t ht ↦ by
    have he_anti := discreteAllenCahnEnergy_antitone_on_open hL hF_cont
      (fun x hx ↦ hFf x (hU_sub hx)) hsemi
      (fun r hr p ↦ abs_le.mp ((abs_apply_le_norm (uSemi r) p).trans (huSemi_mbp r hr)))
      ⟨le_rfl, hT.le⟩ ht ht.1
    rw [hsemi.init, discreteAllenCahnEnergy_def] at he_anti
    dsimp only [eBound]
    have hgrad_nn : 0 ≤ ε ^ 2 / 2 * (discreteVecL2Norm L M (discreteGrad L M (uSemi t))) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg ε) zero_le_two) (sq_nonneg _)
    exact (le_add_of_nonneg_left hgrad_nn).trans he_anti
  have hret := sESAV2_abstract_error_estimate (gLower := gLower) (gUpper := gUpper) (Cg := Cg)
    (Mf := Mf) (uDiffBound := uDiffBound) (uMidRefBound := uMidRefBound)
    (uStabBound := uStabBound) (Chat := Chat) (Ce := Ce_h) (C0 := 0) (δh := 0)
    (uRef := uSemi) (sRef := fun t ↦ discretePotentialEnergy L M F (uSemi t))
    hT hε hκ0 hτ hτ1 hgL_pos.le hgU_pos.le hCg_pos.le
    (mul_nonneg hL.le hB_ut_nn) (by dsimp only [uMidRefBound]; positivity) hChat_pos.le le_rfl
    hτ_small (by rw [hroll.initU, hsemi.init])
    (by rw [hroll.initS, hsemi.init, sub_self, abs_zero, mul_zero])
    (fun k hk ↦ ?_) hroll' hn
  · simpa only [add_zero] using hret
  let tk := (k : ℝ) * τ; let tHalf := tk + τ / 2; let tk1 := ((k + 1 : ℕ) : ℝ) * τ
  have htk1_eq : tk1 = tk + τ := by dsimp only [tk, tk1]; push_cast; ring
  have htk1_leT : tk1 ≤ T :=
    (le_div_iff₀ hτ).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have htk_nn : 0 ≤ tk := by positivity
  have htk_le_tk1 : tk ≤ tk1 := by rw [htk1_eq]; exact le_add_of_nonneg_right hτ.le
  have htHalf_le_tk1 : tHalf ≤ tk1 := by dsimp only [tHalf]; linarith
  have htk_mem : tk ∈ Set.Icc 0 T := ⟨htk_nn, htk_le_tk1.trans htk1_leT⟩
  have htHalf_mem : tHalf ∈ Set.Icc 0 T :=
    ⟨add_nonneg htk_nn (half_pos hτ).le, htHalf_le_tk1.trans htk1_leT⟩
  have htk1_mem : tk1 ∈ Set.Icc 0 T := ⟨htk_nn.trans htk_le_tk1, htk1_leT⟩
  obtain ⟨hduRef_l2, huHalf_l2, ⟨rU1, rS1, hrU1_le, hrS1_le, hrU1_eq, hrS1_eq⟩,
    ⟨rU2, rS2, hrU2_le, hrS2_le, hrU2_eq, hrS2_eq⟩⟩ :=
    htrunc tk tk1 τ htk_nn hτ htk1_eq htk1_leT
  have hu_k : ‖u k‖ ≤ β :=
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0_norm hdt hroll k).1
  have hu_k1 : ‖u (k + 1)‖ ≤ β :=
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0_norm hdt hroll (k + 1)).1
  have huHat_k : ‖uHat k‖ ≤ β :=
    (sESAV2_rollout_mbp_both_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0_norm hdt hroll k).2
  have hg_lo : gLower ≤ savWeight L M F (uHat k) (sHat k) :=
    (sESAV2_weight_lower_fixedMesh hL hT hε hτ hτ1 hF_cont hmbp hf_reg hκ hu0_norm hdt hroll
      hk.le).2
  have hg_hi : savWeight L M F (uHat k) (sHat k) ≤ gUpper :=
    (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0_norm hdt hroll k).2
  have hg_u_hi : savWeight L M F (u k) (s k) ≤ gUpper :=
    (sESAV2_savWeight_le_fixedMesh hL hτ hF_cont hmbp hf_reg hκ hu0_norm hdt hroll k).1
  have hs_k_le : s k ≤ eBound := s_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hτ hroll k
  have hsHat_k_le : sHat k ≤ eBound :=
    sHat_le_discreteAllenCahnEnergy_of_isSESAV2Rollout hκ0 hτ hroll k
  have hLip0 := savWeight_and_reaction_lipschitz_grid hL hF_cont
    (fun x hx ↦ hFf x (hU_sub hx)) hf_reg hu_k (huSemi_mbp tk htk_mem) hs_k_le
    (hse_le_at tk htk_mem) hg_u_hi
  have hLipHalf := savWeight_and_reaction_lipschitz_grid hL hF_cont
    (fun x hx ↦ hFf x (hU_sub hx)) hf_reg huHat_k (huSemi_mbp tHalf htHalf_mem) hsHat_k_le
    (hse_le_at tHalf htHalf_mem) hg_hi
  have hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * Mf :=
    hl2_pt _ Mf fun p ↦ abs_le_supNormIcc hf_cont
      (abs_le.mp ((abs_apply_le_norm (u k) p).trans hu_k))
  have hfHat_l2 : discreteL2Norm L M (fun p ↦ f (uHat k p)) ≤ L * Mf :=
    hl2_pt _ Mf fun p ↦ abs_le_supNormIcc hf_cont
      (abs_le.mp ((abs_apply_le_norm (uHat k) p).trans huHat_k))
  have hmidStab_l2 : discreteL2Norm L M (discreteMidpoint (u (k + 1)) (u k) - uHat k) ≤
      uStabBound :=
    discreteL2Norm_midpoint_sub_le hL.le hu_k1 hu_k huHat_k
  have hmidRef_l2 : discreteL2Norm L M
      (discreteMidpoint (uSemi tk1) (uSemi tk) - uSemi tHalf) ≤ uMidRefBound :=
    discreteL2Norm_midpoint_sub_le hL.le (huSemi_mbp tk1 htk1_mem) (huSemi_mbp tk htk_mem)
      (huSemi_mbp tHalf htHalf_mem)
  have hpred_err := sESAV2_predictor_step_error_bound (gUpper := gUpper) (Cg := Cg) (Mf := Mf)
    (uHalfDiffBound := uHalfDiffBound) (Ce1 := Ce_h) (δh := 0)
    (uCurr := u k) (uHat := uHat k) (uRef0 := uSemi tk) (uRefHalf := uSemi tHalf)
    (rU1 := rU1) (sCurr := s k) (sHat := sHat k)
    (sRef0 := discretePotentialEnergy L M F (uSemi tk))
    (sRefHalf := discretePotentialEnergy L M F (uSemi tHalf)) (rS1 := rS1)
    hκ0 hτ hτ1 hCg_pos.le (by dsimp only [uHalfDiffBound]; positivity)
    (hroll.step k).predictor hg_u_hi hfCurr_l2 huHalf_l2 hLip0.1 hLip0.2
    hrU1_le hrS1_le hrU1_eq hrS1_eq hτ_pr
  exact ⟨hg_lo, hg_hi, hfHat_l2, hmidStab_l2, hduRef_l2, hmidRef_l2, hLipHalf.1, hLipHalf.2,
    hpred_err, rU2, rS2, hrU2_le, hrS2_le, hrU2_eq, hrS2_eq⟩

/-- **Semidiscrete $O(\tau^2)$ error estimate for `sESAV2`** for globally $C^2$ reactions $f$ with
$F' = -f$ on $\mathbb{R}$, holding for every fixed mesh `M` (`[NeZero M]`) and discrete initial
datum `u0` with `‖u0‖ ≤ β`. -/
theorem sESAV2_semidiscrete_error_estimate
    {L T ε β κ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi) :
    ∃ τ₀ > 0, ∃ Ch > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
        ∀ uHat : ℕ → ZMod M × ZMod M → ℝ, ∀ sHat : ℕ → ℝ,
          IsSESAV2Rollout L ε κ τ M F f u0 u s uHat sHat →
            ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
              let tn := (n : ℝ) * τ
              let se := discretePotentialEnergy L M F (uSemi tn)
              let eu := u n - uSemi tn
              discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) +
                |s n - se| ≤ Ch * τ ^ 2 :=
  sESAV2_semidiscrete_error_estimate_on_open hL hT hε convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp hκ hu0_norm hsemi (fun _ _ _ ↦ trivial)

end SemidiscreteSecondOrder

end Papers.arxiv_2203_06829
