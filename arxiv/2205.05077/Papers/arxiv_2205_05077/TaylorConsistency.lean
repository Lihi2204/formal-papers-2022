module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial and Temporal Taylor Consistency Bounds

Formalizes the fourth-order spatial difference truncation estimates, forward Euler and
Crank–Nicolson half-step temporal Taylor bounds, and linear temporal interpolation and extrapolation
consistency bounds for `discreteAdvDiffOp`, `fourthOrderFirstDiff`, `fourthOrderSecondDiff`, and
nodal grid samples from Section 2 of Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- **Spatial consistency**: `abs_fourthOrderSecondDiff_sub_iteratedDeriv_le`,
  `abs_fourthOrderFirstDiff_sub_deriv_le`, `abs_discreteAdvDiffOp_sub_continuousAdvDiffOp_le`.
- **Temporal consistency**: `abs_forwardEulerHalfStep_sub_le`,
  `abs_crankNicolsonHalfStep_sub_le`, `abs_temporalInterp_sub_le`, `abs_temporalExtrap_sub_le`.
- **Combined space-time consistency**: `abs_temporalInterp_valAt_sub_le`,
  `abs_temporalExtrap_valAt_sub_le`, `abs_temporalInterp_fourthOrderFirstDiff_sub_le`,
  `abs_temporalExtrap_fourthOrderFirstDiff_sub_le`,
  `abs_temporalInterp_fourthOrderSecondDiff_sub_le`,
  `abs_temporalExtrap_fourthOrderSecondDiff_sub_le`,
  `abs_temporalInterp_discreteAdvDiffOp_sub_le`, `abs_temporalExtrap_discreteAdvDiffOp_sub_le`,
  `abs_temporalSum_discreteAdvDiffOp_sub_le`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex` (Section 2): equations
  `\label{5}`–`\label{6}`, `\label{23}`–`\label{24}`, `\label{27}`–`\label{28}`, and `\label{32}`.

## Formalization notes

None for the consistency bounds themselves (`\label{27}` prints a stray factor of `k` in
`(1 - 2α) k u_{mx,j}^n`, whereas `\label{28}` omits it; `abs_temporalInterp_*` matches
`\label{28}`).
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

section TaylorConsistency

private lemma sampleGrid_stencil_shifts' {L₀ h : ℝ} {j : ℕ} (hj2 : 2 ≤ j) :
    gridNodeX L₀ h (j + 1) = gridNodeX L₀ h j + h ∧
    gridNodeX L₀ h (j + 2) = gridNodeX L₀ h j + 2 * h ∧
    gridNodeX L₀ h (j - 1) = gridNodeX L₀ h j - h ∧
    gridNodeX L₀ h (j - 2) = gridNodeX L₀ h j - 2 * h :=
  ⟨gridNodeX_succ L₀ h j,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_add, Nat.cast_ofNat]; ring,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_sub (by omega)]; push_cast; ring,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_sub hj2]; push_cast; ring⟩

private lemma abs_iteratedDerivWithin_le_of_Ioo {f : ℝ → ℝ} {a b C : ℝ} {n : ℕ}
    (hab : a < b) (hf : ContDiffOn ℝ n f (Set.Icc a b))
    (hC : ∀ y ∈ Set.Ioo a b, |iteratedDeriv n f y| ≤ C) :
    ∀ y ∈ Set.Icc a b, |iteratedDerivWithin n f (Set.Icc a b) y| ≤ C := by
  have hcont := (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).abs
  have h_Ioo : ∀ y ∈ Set.Ioo a b, |iteratedDerivWithin n f (Set.Icc a b) y| ≤ C := fun y hy ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_Icc hab) (hf.contDiffAt (Icc_mem_nhds hy.1 hy.2))
      (Set.Ioo_subset_Icc_self hy), ← iteratedDeriv_eq_iteratedFDeriv]
    exact hC y hy
  intro y hy
  have hne : (𝓝[Set.Ioo a b] y).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact hy
  exact le_of_tendsto ((hcont y hy).mono_left (nhdsWithin_mono y Set.Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall h_Ioo)

private lemma taylorWithinEval_one_eq (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 s x₀ x = f x₀ + (x - x₀) * derivWithin f s x₀ := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_one]

private lemma taylor_shift_bound {f : ℝ → ℝ} {a b x R B σ : ℝ} {n : ℕ}
    (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) (hRx : a ≤ x - R) (hxR : x + R ≤ b)
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b))
    (hB : ∀ y ∈ Set.Icc a b, |iteratedDeriv (n + 1) f y| ≤ B) :
    ∀ t ∈ Set.Icc 0 R, |f (x + σ * t) - ∑ r ∈ Finset.range (n + 1),
        ((r.factorial : ℝ)⁻¹ * (σ * t) ^ r) * iteratedDeriv r f x| ≤
        B * t ^ (n + 1) / n.factorial := by
  have hx : x ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let g : ℝ → ℝ := fun t ↦ f (x + σ * t)
  have hg : ContDiffOn ℝ (n + 1) g (Set.Icc 0 R) :=
    hf.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun t ht ↦ by
      rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  have hbound : ∀ t ∈ Set.Icc 0 R, |iteratedDerivWithin (n + 1) g (Set.Icc 0 R) t| ≤ B := by
    refine abs_iteratedDerivWithin_le_of_Ioo hR hg fun t ht ↦ ?_
    have hcomp : iteratedDeriv (n + 1) g t = σ ^ (n + 1) * iteratedDeriv (n + 1) f (x + σ * t) := by
      rcases hσ with rfl | rfl
      · simp [g, iteratedDeriv_comp_const_add]
      · simp only [g, neg_one_mul, ← sub_eq_add_neg, iteratedDeriv_comp_const_sub, smul_eq_mul]
    rw [hcomp, abs_mul, abs_pow, hσ_abs, one_pow, one_mul]
    exact hB _ (by rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2])
  intro t ht; have htay := taylor_mean_remainder_bound (f := g) hg ht hbound
  rw [Real.norm_eq_abs, sub_zero] at htay
  have hpoly : taylorWithinEval g n (Set.Icc 0 R) 0 t =
      ∑ r ∈ Finset.range (n + 1), ((r.factorial : ℝ)⁻¹ * (σ * t) ^ r) * iteratedDeriv r f x := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [sub_zero, smul_eq_mul]
    have hca : ContDiffAt ℝ r f x :=
      (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast (by omega : r ≤ n + 1))
    have hca_g : ContDiffAt ℝ r g 0 := ContDiffWithinAt.comp_of_eq 0 hca
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (Set.mapsTo_univ _ _) (by simp)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_Icc hR) hca_g (Set.left_mem_Icc.mpr hR.le), ← iteratedDeriv_eq_iteratedFDeriv]
    have hcomp : iteratedDeriv r g 0 = σ ^ r * iteratedDeriv r f x := by
      rcases hσ with rfl | rfl
      · simp [g, iteratedDeriv_comp_const_add]
      · simp only [g, neg_one_mul, ← sub_eq_add_neg, iteratedDeriv_comp_const_sub, smul_eq_mul]
        simp
    rw [hcomp, mul_pow]; ring
  rwa [hpoly] at htay

private lemma taylor_stencil4_bounds {f : ℝ → ℝ} {a b x h B : ℝ} {n : ℕ}
    (hh : 0 < h) (hRx : a ≤ x - 2 * h) (hxR : x + 2 * h ≤ b)
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b))
    (hB : ∀ y ∈ Set.Icc a b, |iteratedDeriv (n + 1) f y| ≤ B) :
    let P : ℝ → ℝ := fun y ↦ ∑ r ∈ Finset.range (n + 1),
      ((r.factorial : ℝ)⁻¹ * y ^ r) * iteratedDeriv r f x
    |f (x + h) - P h| ≤ B * h ^ (n + 1) / n.factorial ∧
    |f (x + 2 * h) - P (2 * h)| ≤ B * (2 * h) ^ (n + 1) / n.factorial ∧
    |f (x - h) - P (-h)| ≤ B * h ^ (n + 1) / n.factorial ∧
    |f (x - 2 * h) - P (-2 * h)| ≤ B * (2 * h) ^ (n + 1) / n.factorial := by
  intro P
  have hp := taylor_shift_bound (n := n) (by positivity : 0 < 2 * h) (Or.inl rfl) hRx hxR hf hB
  have hn := taylor_shift_bound (n := n) (by positivity : 0 < 2 * h) (Or.inr rfl) hRx hxR hf hB
  have hp1 := hp h ⟨hh.le, by linarith⟩; have hp2 := hp (2 * h) ⟨by linarith, le_rfl⟩
  have hm1 := hn h ⟨hh.le, by linarith⟩; have hm2 := hn (2 * h) ⟨by linarith, le_rfl⟩
  simp only [one_mul, neg_one_mul] at hp1 hp2 hm1 hm2
  refine ⟨hp1, hp2, by rw [show x - h = x + -h by ring]; exact hm1, ?_⟩
  rw [show x - 2 * h = x + -(2 * h) by ring, show (-2 * h : ℝ) = -(2 * h) by ring]; exact hm2

private lemma abs_four_lin_le {w : ℝ} (hw : 0 ≤ w) (x₁ x₂ x₃ x₄ : ℝ) :
    |-x₁ + w * x₂ + w * x₃ - x₄| ≤ |x₁| + w * |x₂| + w * |x₃| + |x₄| ∧
    |-x₁ + w * x₂ - w * x₃ + x₄| ≤ |x₁| + w * |x₂| + w * |x₃| + |x₄| := by
  have ha : |-x₁ + w * x₂| ≤ |x₁| + w * |x₂| := by
    have := abs_add_le (-x₁) (w * x₂); rwa [abs_neg, abs_mul, abs_of_nonneg hw] at this
  constructor
  · have h1 := abs_sub (-x₁ + w * x₂ + w * x₃) x₄
    have h2 := abs_add_le (-x₁ + w * x₂) (w * x₃); rw [abs_mul, abs_of_nonneg hw] at h2; linarith
  · have h1 := abs_add_le (-x₁ + w * x₂ - w * x₃) x₄
    have h2 := abs_sub (-x₁ + w * x₂) (w * x₃); rw [abs_mul, abs_of_nonneg hw] at h2; linarith

/-- Fourth-order spatial consistency of `fourthOrderSecondDiff`:
`|δ_{2x}^4 f_j - f''(x_j)| ≤ (1 / 9) M₆ h^4`. -/
theorem abs_fourthOrderSecondDiff_sub_iteratedDeriv_le {L₀ L h M₆ : ℝ} {M j : ℕ}
    {f : ℝ → ℝ} (hh : 0 < h) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hleft : L₀ ≤ gridNodeX L₀ h j - 2 * h) (hright : gridNodeX L₀ h j + 2 * h ≤ L)
    (hf : ContDiffOn ℝ 6 f (Set.Icc L₀ L))
    (hM₆ : ∀ y ∈ Set.Icc L₀ L, |iteratedDeriv 6 f y| ≤ M₆) :
    |valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M f)) j -
        iteratedDeriv 2 f (gridNodeX L₀ h j)| ≤ (1 / 9 : ℝ) * M₆ * h ^ 4 := by
  set x := gridNodeX L₀ h j
  obtain ⟨hp1, hp2, hm1, hm2⟩ := taylor_stencil4_bounds (n := 5) hh hleft hright hf hM₆
  set P : ℝ → ℝ := fun y ↦ ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * y ^ r) * iteratedDeriv r f x
  obtain ⟨hx1, hx2, hxm1, hxm2⟩ := sampleGrid_stencil_shifts' (L₀ := L₀) (h := h) hj2
  have hval : valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M f)) j =
      (-f (x + 2 * h) + 16 * f (x + h) - 30 * f x + 16 * f (x - h) - f (x - 2 * h)) /
        (12 * h ^ 2) := by
    rw [valAt_fourthOrderSecondDiff _ _ (by omega), valAt_sampleGrid _ hjM,
      valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega),
      valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega), hx1, hx2, hxm1, hxm2]
  have hpid : (-P (2 * h) + 16 * P h - 30 * f x + 16 * P (-h) - P (-2 * h)) / (12 * h ^ 2) =
      iteratedDeriv 2 f x := by
    simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, iteratedDeriv_zero]; field_simp [hh.ne']; ring
  rw [show valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M f)) j - iteratedDeriv 2 f x =
    (-(f (x + 2 * h) - P (2 * h)) + 16 * (f (x + h) - P h) + 16 * (f (x - h) - P (-h)) -
      (f (x - 2 * h) - P (-2 * h))) / (12 * h ^ 2) by rw [hval, ← hpid]; ring,
    abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2)]
  have htri := (abs_four_lin_le (by norm_num : (0 : ℝ) ≤ 16) (f (x + 2 * h) - P (2 * h))
    (f (x + h) - P h) (f (x - h) - P (-h)) (f (x - 2 * h) - P (-2 * h))).1
  rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num] at hp1 hp2 hm1 hm2
  have hnum : |f (x + 2 * h) - P (2 * h)| + 16 * |f (x + h) - P h| +
      16 * |f (x - h) - P (-h)| + |f (x - 2 * h) - P (-2 * h)| ≤ (4 / 3 : ℝ) * M₆ * h ^ 6 := by
    dsimp only [P] at hp1 hp2 hm1 hm2
    linarith [show M₆ * (2 * h) ^ 6 / 120 = 64 / 120 * (M₆ * h ^ 6) by ring,
      show M₆ * h ^ 6 / 120 = 1 / 120 * (M₆ * h ^ 6) by ring]
  exact (div_le_div_of_nonneg_right (htri.trans hnum) (by positivity)).trans_eq
    (by field_simp [hh.ne']; ring)

/-- Fourth-order spatial consistency of `fourthOrderFirstDiff`:
`|δ_x^4 f_j - f'(x_j)| ≤ (5 / 18) M₅ h^4`. -/
theorem abs_fourthOrderFirstDiff_sub_deriv_le {L₀ L h M₅ : ℝ} {M j : ℕ}
    {f : ℝ → ℝ} (hh : 0 < h) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hleft : L₀ ≤ gridNodeX L₀ h j - 2 * h) (hright : gridNodeX L₀ h j + 2 * h ≤ L)
    (hf : ContDiffOn ℝ 5 f (Set.Icc L₀ L))
    (hM₅ : ∀ y ∈ Set.Icc L₀ L, |iteratedDeriv 5 f y| ≤ M₅) :
    |valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M f)) j - deriv f (gridNodeX L₀ h j)| ≤
      (5 / 18 : ℝ) * M₅ * h ^ 4 := by
  set x := gridNodeX L₀ h j
  obtain ⟨hp1, hp2, hm1, hm2⟩ := taylor_stencil4_bounds (n := 4) hh hleft hright hf hM₅
  set P : ℝ → ℝ := fun y ↦ ∑ r ∈ Finset.range 5, ((r.factorial : ℝ)⁻¹ * y ^ r) * iteratedDeriv r f x
  obtain ⟨hx1, hx2, hxm1, hxm2⟩ := sampleGrid_stencil_shifts' (L₀ := L₀) (h := h) hj2
  have hval : valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M f)) j =
      (-f (x + 2 * h) + 8 * f (x + h) - 8 * f (x - h) + f (x - 2 * h)) / (12 * h) := by
    rw [valAt_fourthOrderFirstDiff _ _ (by omega), valAt_sampleGrid _ hjM,
      valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega),
      valAt_sampleGrid _ (by omega), hx1, hx2, hxm1, hxm2]
  have hpid : (-P (2 * h) + 8 * P h - 8 * P (-h) + P (-2 * h)) / (12 * h) = deriv f x := by
    simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, iteratedDeriv_one]; field_simp [hh.ne']; ring
  rw [show valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M f)) j - deriv f x =
    (-(f (x + 2 * h) - P (2 * h)) + 8 * (f (x + h) - P h) - 8 * (f (x - h) - P (-h)) +
      (f (x - 2 * h) - P (-2 * h))) / (12 * h) by rw [hval, ← hpid]; ring,
    abs_div, abs_of_pos (by positivity : 0 < 12 * h)]
  have htri := (abs_four_lin_le (by norm_num : (0 : ℝ) ≤ 8) (f (x + 2 * h) - P (2 * h))
    (f (x + h) - P h) (f (x - h) - P (-h)) (f (x - 2 * h) - P (-2 * h))).2
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num] at hp1 hp2 hm1 hm2
  have hnum : |f (x + 2 * h) - P (2 * h)| + 8 * |f (x + h) - P h| +
      8 * |f (x - h) - P (-h)| + |f (x - 2 * h) - P (-2 * h)| ≤ (10 / 3 : ℝ) * M₅ * h ^ 5 := by
    dsimp only [P] at hp1 hp2 hm1 hm2
    linarith [show M₅ * (2 * h) ^ 5 / 24 = 32 / 24 * (M₅ * h ^ 5) by ring,
      show M₅ * h ^ 5 / 24 = 1 / 24 * (M₅ * h ^ 5) by ring]
  exact (div_le_div_of_nonneg_right (htri.trans hnum) (by positivity)).trans_eq
    (by field_simp [hh.ne']; ring)

private lemma stencil_domain_bounds {L₀ L : ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j)
    (hjM : j + 2 ≤ M) :
    let h := gridStepX L₀ L M
    L₀ ≤ gridNodeX L₀ h j - 2 * h ∧ gridNodeX L₀ h j + 2 * h ≤ L := by
  intro h; have hM : 0 < M := by omega
  have h1 := gridNodeX_mem_Icc hL.le hM (by omega : j - 2 ≤ M)
  have h2 := gridNodeX_mem_Icc hL.le hM hjM
  exact ⟨by have := (sampleGrid_stencil_shifts' (L₀ := L₀) (h := h) hj2).2.2.2; linarith [h1.1],
    by have := (sampleGrid_stencil_shifts' (L₀ := L₀) (h := h) hj2).2.1; linarith [h2.2]⟩

/-- Fourth-order spatial consistency of `discreteAdvDiffOp` (`L_h - L = O(h^4)`). -/
theorem abs_discreteAdvDiffOp_sub_continuousAdvDiffOp_le {L₀ L T_ext B : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        continuousAdvDiffOp u (gridNodeX L₀ h j) t| ≤ (7 / 18 : ℝ) * B * h ^ 4 := by
  intro h; have hh : 0 < h := gridStepX_pos hL (by omega)
  obtain ⟨hl, hr⟩ := stencil_domain_bounds hL hj2 hjM
  have h2 := abs_fourthOrderSecondDiff_sub_iteratedDeriv_le hh hj2 hjM hl hr
    (hu.spatial_contDiffOn ht) (fun y hy ↦ hu.abs_spatial_le ht hy (by omega))
  have h1 := abs_fourthOrderFirstDiff_sub_deriv_le hh hj2 hjM hl hr
    ((hu.spatial_contDiffOn ht).of_le (by norm_num)) (fun y hy ↦ hu.abs_spatial_le ht hy (by omega))
  rw [valAt_discreteAdvDiffOp _ _ (by omega), continuousAdvDiffOp_eq_iteratedDeriv,
    iteratedDeriv_one]
  rw [show valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
      valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
      (iteratedDeriv 2 (fun y ↦ u y t) (gridNodeX L₀ h j) -
        deriv (fun y ↦ u y t) (gridNodeX L₀ h j)) =
    (valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
      iteratedDeriv 2 (fun y ↦ u y t) (gridNodeX L₀ h j)) -
    (valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
      deriv (fun y ↦ u y t) (gridNodeX L₀ h j)) by ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_iteratedDerivWithin_le_of_Icc_Ioo {f : ℝ → ℝ} {a b c d M : ℝ} {n : ℕ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hf : ContDiffOn ℝ n f (Set.Icc a b))
    (hM : ∀ s ∈ Set.Icc a b, |iteratedDeriv n f s| ≤ M) :
    ∀ s ∈ Set.Icc c d, |iteratedDerivWithin n f (Set.Icc c d) s| ≤ M :=
  abs_iteratedDerivWithin_le_of_Ioo hcd (hf.mono (Set.Icc_subset_Icc hac hdb)) fun s hs ↦
    hM s (Set.Icc_subset_Icc hac hdb (Set.Ioo_subset_Icc_self hs))

/-- Forward Euler half-step temporal Taylor consistency:
`|g(t + k / 2) - g(t) - (k / 2) * g'(t)| ≤ (1 / 4) M₂ k^2`. -/
theorem abs_forwardEulerHalfStep_sub_le {g : ℝ → ℝ} {a b t k M₂ : ℝ}
    (hk : 0 ≤ k) (ht : t ∈ Set.Ioo a b) (htk : t + k / 2 ≤ b)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) (hM₂ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 2 g s| ≤ M₂) :
    |g (t + k / 2) - g t - (k / 2) * deriv g t| ≤ (1 / 4 : ℝ) * M₂ * k ^ 2 := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp
  · have htk_le : t ≤ t + k / 2 := by linarith
    have htay := taylor_mean_remainder_bound (f := g) (n := 1)
      (hg.mono (Set.Icc_subset_Icc ht.1.le htk))
      (Set.right_mem_Icc.mpr htk_le)
      (abs_iteratedDerivWithin_le_of_Icc_Ioo ht.1.le (by linarith) htk hg hM₂)
    have hd : derivWithin g (Set.Icc t (t + k / 2)) t = deriv g t :=
      ((hg.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).derivWithin
        (uniqueDiffOn_Icc (by linarith) t (Set.left_mem_Icc.mpr (by linarith)))
    rw [taylorWithinEval_one_eq, hd, add_sub_cancel_left, Real.norm_eq_abs, Nat.factorial_one,
      Nat.cast_one, div_one] at htay
    exact (by congr 1; ring : |g (t + k / 2) - g t - (k / 2) * deriv g t| =
      |g (t + k / 2) - (g t + (k / 2) * deriv g t)|).trans_le (htay.trans_eq (by ring))

/-- Crank–Nicolson half-step temporal Taylor consistency:
`|g(t + k / 2) - g(t) - (k / 4) * (g'(t + k / 2) + g'(t))| ≤ (3 / 64) M₃ k^3`. -/
theorem abs_crankNicolsonHalfStep_sub_le {g : ℝ → ℝ} {a b t k M₃ : ℝ}
    (hk : 0 ≤ k) (ht : t ∈ Set.Ioo a b) (htk : t + k / 2 ∈ Set.Ioo a b)
    (hg : ContDiffOn ℝ 3 g (Set.Icc a b)) (hM₃ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 3 g s| ≤ M₃) :
    |g (t + k / 2) - g t - (k / 4) * (deriv g (t + k / 2) + deriv g t)| ≤
      (3 / 64 : ℝ) * M₃ * k ^ 3 := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp
  · set c := t + k / 4; set δ := k / 4; have hδ : 0 < δ := by positivity
    have hcp : c + δ = t + k / 2 := by dsimp [c, δ]; ring
    have hcm : c - δ = t := by dsimp [c, δ]; ring
    have hp := taylor_shift_bound (x := c) (n := 2) hδ (Or.inl rfl) (by linarith [ht.1])
      (by linarith [htk.2]) hg hM₃ δ ⟨hδ.le, le_rfl⟩
    have hm := taylor_shift_bound (x := c) (n := 2) hδ (Or.inr rfl) (by linarith [ht.1])
      (by linarith [htk.2]) hg hM₃ δ ⟨hδ.le, le_rfl⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg,
      iteratedDeriv_zero, iteratedDeriv_one, hcp, hcm] at hp hm
    norm_num [Nat.succ_eq_add_one] at hp hm
    have hdiff_g : |g (t + k / 2) - g t - 2 * δ * deriv g c| ≤ M₃ * δ ^ 3 := by
      rw [show g (t + k / 2) - g t - 2 * δ * deriv g c =
        (g (t + k / 2) - (g c + δ * deriv g c + 1 / 2 * δ ^ 2 * iteratedDeriv 2 g c)) -
        (g t - (g c + -(δ * deriv g c) + 1 / 2 * δ ^ 2 * iteratedDeriv 2 g c)) by ring]
      exact (abs_sub _ _).trans (by linarith)
    set a' := (a + t) / 2; set b' := (t + k / 2 + b) / 2
    have hsub' : Set.Icc a' b' ⊆ Set.Ioo a b := fun s hs ↦
      ⟨by dsimp [a'] at hs; linarith [ht.1, hs.1], by dsimp [b'] at hs; linarith [htk.2, hs.2]⟩
    have hg'_sub : ContDiffOn ℝ 2 (deriv g) (Set.Icc a' b') :=
      ((hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hsub'
    have hM₃' : ∀ s ∈ Set.Icc a' b', |iteratedDeriv 2 (deriv g) s| ≤ M₃ := fun s hs ↦ by
      rw [← iteratedDeriv_succ']; exact hM₃ s (Set.Ioo_subset_Icc_self (hsub' hs))
    have hdp := taylor_shift_bound (x := c) (n := 1) hδ (Or.inl rfl)
      (by dsimp [a']; linarith [ht.1]) (by dsimp [b']; linarith [htk.2])
      hg'_sub hM₃' δ ⟨hδ.le, le_rfl⟩
    have hdm := taylor_shift_bound (x := c) (n := 1) hδ (Or.inr rfl)
      (by dsimp [a']; linarith [ht.1]) (by dsimp [b']; linarith [htk.2])
      hg'_sub hM₃' δ ⟨hδ.le, le_rfl⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg,
      iteratedDeriv_zero, iteratedDeriv_one, hcp, hcm, div_one] at hdp hdm
    norm_num [Nat.succ_eq_add_one] at hdp hdm
    have hdiff_d : |deriv g (t + k / 2) + deriv g t - 2 * deriv g c| ≤ 2 * M₃ * δ ^ 2 := by
      rw [show deriv g (t + k / 2) + deriv g t - 2 * deriv g c =
        (deriv g (t + k / 2) - (deriv g c + δ * deriv (deriv g) c)) +
        (deriv g t - (deriv g c + -(δ * deriv (deriv g) c))) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have htri := abs_sub (g (t + k / 2) - g t - 2 * δ * deriv g c)
      (δ * (deriv g (t + k / 2) + deriv g t - 2 * deriv g c))
    rw [abs_mul, abs_of_pos hδ] at htri
    have hmul := (mul_le_mul_of_nonneg_left hdiff_d hδ.le).trans_eq
      (show δ * (2 * M₃ * δ ^ 2) = 2 * M₃ * δ ^ 3 by ring)
    calc _ = |(g (t + k / 2) - g t - 2 * δ * deriv g c) -
          δ * (deriv g (t + k / 2) + deriv g t - 2 * deriv g c)| := by congr 1; dsimp [δ]; ring
      _ ≤ M₃ * δ ^ 3 + 2 * M₃ * δ ^ 3 := by linarith
      _ = (3 / 64 : ℝ) * M₃ * k ^ 3 := by dsimp [δ]; ring

private lemma abs_temporalAff_sub_le {g : ℝ → ℝ} {a b t k c M₂ R : ℝ}
    (hk : 0 ≤ k) (hc0 : 0 ≤ c) (hR : k / 2 ≤ R) (htR : t + R ≤ b)
    (htc : t + c * (k / 2) ≤ t + R) (ht : a ≤ t) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hM₂ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 2 g s| ≤ M₂) :
    |c * g (t + k / 2) + (1 - c) * g t - g (t + c * (k / 2))| ≤
      (c / 4 + c ^ 2 / 4) * M₂ * k ^ 2 := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp [show c * g t + (1 - c) * g t - g t = 0 by ring]
  · have hg_sub := hg.mono (Set.Icc_subset_Icc ht htR)
    have hbound := abs_iteratedDerivWithin_le_of_Icc_Ioo ht (by linarith) htR hg hM₂
    have htR_le : t ≤ t + R := by linarith
    have ht1 := taylor_mean_remainder_bound (f := g) (n := 1) hg_sub
      (⟨by linarith, by linarith⟩ : t + k / 2 ∈ Set.Icc t (t + R)) hbound
    have ht2 := taylor_mean_remainder_bound (f := g) (n := 1) hg_sub
      (⟨by nlinarith, htc⟩ : t + c * (k / 2) ∈ Set.Icc t (t + R)) hbound
    set d := derivWithin g (Set.Icc t (t + R)) t
    rw [taylorWithinEval_one_eq, add_sub_cancel_left, Real.norm_eq_abs, Nat.factorial_one,
      Nat.cast_one, div_one] at ht1 ht2
    have htri := abs_sub (c * (g (t + k / 2) - (g t + (k / 2) * d)))
      (g (t + c * (k / 2)) - (g t + c * (k / 2) * d))
    rw [abs_mul, abs_of_nonneg hc0] at htri
    rw [show c * g (t + k / 2) + (1 - c) * g t - g (t + c * (k / 2)) =
      c * (g (t + k / 2) - (g t + (k / 2) * d)) - (g (t + c * (k / 2)) - (g t + c * (k / 2) * d))
      by ring]
    linarith [mul_le_mul_of_nonneg_left ht1 hc0,
      show c * (M₂ * (k / 2) ^ 2) + M₂ * (c * (k / 2)) ^ 2 = (c / 4 + c ^ 2 / 4) * M₂ * k ^ 2
        by ring]

/-- Linear temporal interpolation bound:
`|2α g(t + k / 2) + (1 - 2α) g(t) - g(t + α k)| ≤ (1 / 2) M₂ k^2`. -/
theorem abs_temporalInterp_sub_le {g : ℝ → ℝ} {a b t k α M₂ : ℝ}
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (ht : a ≤ t) (htk : t + k / 2 ≤ b)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) (hM₂ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 2 g s| ≤ M₂) :
    |2 * α * g (t + k / 2) + (1 - 2 * α) * g t - g (t + α * k)| ≤ (1 / 2 : ℝ) * M₂ * k ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ a (Set.left_mem_Icc.mpr (by linarith)))
  have haff := abs_temporalAff_sub_le (R := k / 2) hk (by linarith : 0 ≤ 2 * α) le_rfl htk
    (by nlinarith) ht hg hM₂
  rw [show t + α * k = t + (2 * α) * (k / 2) by ring]
  exact haff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hM₂_nn)
    (sq_nonneg k))

/-- Linear temporal extrapolation bound:
`|(1 + 2α) g(t + k / 2) - 2α g(t) - g(t + (1 / 2 + α) k)| ≤ 2 M₂ k^2`. -/
theorem abs_temporalExtrap_sub_le {g : ℝ → ℝ} {a b t k α M₂ : ℝ}
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (ht : a ≤ t) (htk : t + (1 / 2 + α) * k ≤ b)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) (hM₂ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 2 g s| ≤ M₂) :
    |(1 + 2 * α) * g (t + k / 2) - 2 * α * g t - g (t + (1 / 2 + α) * k)| ≤ 2 * M₂ * k ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ a (Set.left_mem_Icc.mpr (by nlinarith)))
  have haff := abs_temporalAff_sub_le (R := (1 / 2 + α) * k) hk (by linarith : 0 ≤ 1 + 2 * α)
    (by nlinarith) htk (by nlinarith) ht hg hM₂
  rw [show t + (1 / 2 + α) * k = t + (1 + 2 * α) * (k / 2) by ring,
    show (1 + 2 * α) * g (t + k / 2) - 2 * α * g t =
      (1 + 2 * α) * g (t + k / 2) + (1 - (1 + 2 * α)) * g t by ring]
  exact haff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hM₂_nn)
    (sq_nonneg k))

private lemma abs_temporalAff_spatial_le {L₀ L T_ext B : ℝ} (r : ℕ) (hr : r ≤ 2) {M j : ℕ}
    (op : ℝ → (Fin (M + 1) → ℝ) → Fin (M + 1) → ℝ) (t k c R Ct Cs κ : ℝ)
    {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hc0 : 0 ≤ c) (hR : k / 2 ≤ R) (ht0 : 0 ≤ t) (htR : t + R ≤ T_ext)
    (htc : t + c * (k / 2) ≤ t + R) (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hc : c / 4 + c ^ 2 / 4 ≤ Ct) (hw : c + |1 - c| ≤ Cs)
    (hsp : ∀ s ∈ Set.Icc 0 T_ext,
      |valAt (op (gridStepX L₀ L M) (sampleGrid L₀ (gridStepX L₀ L M) M (fun y ↦ u y s))) j -
        iteratedDeriv r (fun y ↦ u y s) (gridNodeX L₀ (gridStepX L₀ L M) j)| ≤
      κ * B * gridStepX L₀ L M ^ 4) :
    let h := gridStepX L₀ L M
    |c * valAt (op h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j +
        (1 - c) * valAt (op h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        iteratedDeriv r (fun y ↦ u y (t + c * (k / 2))) (gridNodeX L₀ h j)| ≤
      Ct * B * k ^ 2 + κ * Cs * B * h ^ 4 := by
  intro h; have hmem := gridNodeX_mem_Icc hL.le (by omega) (by omega : j ≤ M)
  have hs1 := hsp (t + k / 2) ⟨by linarith, by linarith⟩; have hs0 := hsp t ⟨ht0, by linarith⟩
  have htt := abs_temporalAff_sub_le hk hc0 hR htR htc ht0 (hu.mixed_contDiffOn hr hmem)
    (fun s hs ↦ hu.abs_mixed_le hr le_rfl hmem hs)
  set D₁ := valAt (op h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j
  set D₀ := valAt (op h (sampleGrid L₀ h M (fun y ↦ u y t))) j
  set d₁ := iteratedDeriv r (fun y ↦ u y (t + k / 2)) (gridNodeX L₀ h j)
  set d₀ := iteratedDeriv r (fun y ↦ u y t) (gridNodeX L₀ h j)
  have h1 := abs_add_le (c * (D₁ - d₁) + (1 - c) * (D₀ - d₀))
    (c * d₁ + (1 - c) * d₀ - iteratedDeriv r (fun y ↦ u y (t + c * (k / 2))) (gridNodeX L₀ h j))
  have h2 := abs_add_le (c * (D₁ - d₁)) ((1 - c) * (D₀ - d₀))
  rw [abs_mul, abs_mul, abs_of_nonneg hc0] at h2
  have hm1 := mul_le_mul_of_nonneg_left hs1 hc0
  have hm0 := mul_le_mul_of_nonneg_left hs0 (abs_nonneg (1 - c))
  rw [show c * D₁ + (1 - c) * D₀ -
      iteratedDeriv r (fun y ↦ u y (t + c * (k / 2))) (gridNodeX L₀ h j) =
    (c * (D₁ - d₁) + (1 - c) * (D₀ - d₀)) + (c * d₁ + (1 - c) * d₀ -
      iteratedDeriv r (fun y ↦ u y (t + c * (k / 2))) (gridNodeX L₀ h j)) by ring]
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hu.nonneg (sq_nonneg k)),
    mul_le_mul_of_nonneg_left hw ((abs_nonneg _).trans hs0)]

/-- Combined nodal temporal interpolation bound (`O(k^2)`). -/
theorem abs_temporalInterp_valAt_sub_le {L₀ L T_ext B t k α : ℝ} {u : ℝ → ℝ → ℝ}
    {M j : ℕ} (hL : L₀ ≤ L) (hM : 0 < M) (hjM : j ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + k / 2 ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |2 * α * valAt (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2))) j +
        (1 - 2 * α) * valAt (sampleGrid L₀ h M (fun y ↦ u y t)) j -
        u (gridNodeX L₀ h j) (t + α * k)| ≤ (1 / 2 : ℝ) * B * k ^ 2 := by
  intro h; rw [valAt_sampleGrid _ hjM, valAt_sampleGrid _ hjM]
  simpa only [iteratedDeriv_zero] using abs_temporalInterp_sub_le hk hα0 hα1 ht0 htk
    (hu.mixed_contDiffOn (Nat.zero_le 2) (gridNodeX_mem_Icc hL hM hjM))
    fun s hs ↦ hu.abs_mixed_le (Nat.zero_le 2) le_rfl (gridNodeX_mem_Icc hL hM hjM) hs

/-- Combined nodal temporal extrapolation bound (`O(k^2)`). -/
theorem abs_temporalExtrap_valAt_sub_le {L₀ L T_ext B t k α : ℝ} {u : ℝ → ℝ → ℝ}
    {M j : ℕ} (hL : L₀ ≤ L) (hM : 0 < M) (hjM : j ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + (1 / 2 + α) * k ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |(1 + 2 * α) * valAt (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2))) j -
        2 * α * valAt (sampleGrid L₀ h M (fun y ↦ u y t)) j -
        u (gridNodeX L₀ h j) (t + (1 / 2 + α) * k)| ≤ 2 * B * k ^ 2 := by
  intro h; rw [valAt_sampleGrid _ hjM, valAt_sampleGrid _ hjM]
  simpa only [iteratedDeriv_zero] using abs_temporalExtrap_sub_le hk hα0 hα1 ht0 htk
    (hu.mixed_contDiffOn (Nat.zero_le 2) (gridNodeX_mem_Icc hL hM hjM))
    fun s hs ↦ hu.abs_mixed_le (Nat.zero_le 2) le_rfl (gridNodeX_mem_Icc hL hM hjM) hs

private lemma spatial_diff_err {L₀ L T_ext B : ℝ} {u : ℝ → ℝ → ℝ} {M j : ℕ}
    (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    (∀ s ∈ Set.Icc 0 T_ext, |valAt (fourthOrderFirstDiff (gridStepX L₀ L M)
          (sampleGrid L₀ (gridStepX L₀ L M) M (fun y ↦ u y s))) j -
        iteratedDeriv 1 (fun y ↦ u y s) (gridNodeX L₀ (gridStepX L₀ L M) j)| ≤
      (5 / 18 : ℝ) * B * gridStepX L₀ L M ^ 4) ∧
    (∀ s ∈ Set.Icc 0 T_ext, |valAt (fourthOrderSecondDiff (gridStepX L₀ L M)
          (sampleGrid L₀ (gridStepX L₀ L M) M (fun y ↦ u y s))) j -
        iteratedDeriv 2 (fun y ↦ u y s) (gridNodeX L₀ (gridStepX L₀ L M) j)| ≤
      (1 / 9 : ℝ) * B * gridStepX L₀ L M ^ 4) := by
  obtain ⟨hl, hr⟩ := stencil_domain_bounds hL hj2 hjM
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [iteratedDeriv_one]
    exact abs_fourthOrderFirstDiff_sub_deriv_le (gridStepX_pos hL (by omega)) hj2 hjM hl hr
      ((hu.spatial_contDiffOn hs).of_le (by norm_num)) fun y hy ↦ hu.abs_spatial_le hs hy (by omega)
  · exact abs_fourthOrderSecondDiff_sub_iteratedDeriv_le (gridStepX_pos hL (by omega)) hj2 hjM hl hr
      (hu.spatial_contDiffOn hs) fun y hy ↦ hu.abs_spatial_le hs hy (by omega)

/-- Combined space-time consistency for `fourthOrderFirstDiff` with temporal interpolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalInterp_fourthOrderFirstDiff_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + k / 2 ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |2 * α * valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j +
        (1 - 2 * α) * valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        deriv (fun y ↦ u y (t + α * k)) (gridNodeX L₀ h j)| ≤
      (1 / 2 : ℝ) * B * k ^ 2 + (5 / 18 : ℝ) * B * h ^ 4 := by
  intro h; have haff := abs_temporalAff_spatial_le 1 (by omega) fourthOrderFirstDiff t k (2 * α)
    (k / 2) (1 / 2) 1 (5 / 18) hL hjM hk (by linarith) le_rfl ht0 htk (by nlinarith) hu
    (by nlinarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (spatial_diff_err hL hj2 hjM hu).1
  rwa [iteratedDeriv_one, show (2 * α) * (k / 2) = α * k by ring, mul_one] at haff

/-- Combined space-time consistency for `fourthOrderFirstDiff` with temporal extrapolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalExtrap_fourthOrderFirstDiff_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + (1 / 2 + α) * k ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |(1 + 2 * α) * valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j -
        2 * α * valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        deriv (fun y ↦ u y (t + (1 / 2 + α) * k)) (gridNodeX L₀ h j)| ≤
      2 * B * k ^ 2 + (5 / 6 : ℝ) * B * h ^ 4 := by
  intro h; have haff := abs_temporalAff_spatial_le 1 (by omega) fourthOrderFirstDiff t k (1 + 2 * α)
    ((1 / 2 + α) * k) 2 3 (5 / 18) hL hjM hk (by linarith) (by nlinarith) ht0 htk (by nlinarith) hu
    (by nlinarith) (by rw [show 1 - (1 + 2 * α) = -(2 * α) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; linarith) (spatial_diff_err hL hj2 hjM hu).1
  rw [iteratedDeriv_one, show t + (1 + 2 * α) * (k / 2) = t + (1 / 2 + α) * k by ring,
    show 1 - (1 + 2 * α) = -(2 * α) by ring] at haff
  simpa only [← sub_eq_add_neg, neg_mul] using haff.trans_eq (by ring)

/-- Combined space-time consistency for `fourthOrderSecondDiff` with temporal interpolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalInterp_fourthOrderSecondDiff_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + k / 2 ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |2 * α * valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j +
        (1 - 2 * α) * valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        iteratedDeriv 2 (fun y ↦ u y (t + α * k)) (gridNodeX L₀ h j)| ≤
      (1 / 2 : ℝ) * B * k ^ 2 + (1 / 9 : ℝ) * B * h ^ 4 := by
  intro h; have haff := abs_temporalAff_spatial_le 2 le_rfl fourthOrderSecondDiff t k (2 * α)
    (k / 2) (1 / 2) 1 (1 / 9) hL hjM hk (by linarith) le_rfl ht0 htk (by nlinarith) hu
    (by nlinarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (spatial_diff_err hL hj2 hjM hu).2
  rwa [show (2 * α) * (k / 2) = α * k by ring, mul_one] at haff

/-- Combined space-time consistency for `fourthOrderSecondDiff` with temporal extrapolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalExtrap_fourthOrderSecondDiff_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + (1 / 2 + α) * k ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |(1 + 2 * α) *
          valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j -
        2 * α * valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        iteratedDeriv 2 (fun y ↦ u y (t + (1 / 2 + α) * k)) (gridNodeX L₀ h j)| ≤
      2 * B * k ^ 2 + (1 / 3 : ℝ) * B * h ^ 4 := by
  intro h; have haff := abs_temporalAff_spatial_le 2 le_rfl fourthOrderSecondDiff t k (1 + 2 * α)
    ((1 / 2 + α) * k) 2 3 (1 / 9) hL hjM hk (by linarith) (by nlinarith) ht0 htk (by nlinarith) hu
    (by nlinarith) (by rw [show 1 - (1 + 2 * α) = -(2 * α) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; linarith) (spatial_diff_err hL hj2 hjM hu).2
  rw [show t + (1 + 2 * α) * (k / 2) = t + (1 / 2 + α) * k by ring,
    show 1 - (1 + 2 * α) = -(2 * α) by ring] at haff
  simpa only [← sub_eq_add_neg, neg_mul] using haff.trans_eq (by ring)

private lemma abs_linComb_advDiff {w₁ w₂ s1 s0 f1 f0 d2 d1 E₂ E₁ : ℝ}
    (h2 : |w₁ * s1 + w₂ * s0 - d2| ≤ E₂) (h1 : |w₁ * f1 + w₂ * f0 - d1| ≤ E₁) :
    |w₁ * (s1 - f1) + w₂ * (s0 - f0) - (d2 - d1)| ≤ E₂ + E₁ := by
  rw [show w₁ * (s1 - f1) + w₂ * (s0 - f0) - (d2 - d1) =
    (w₁ * s1 + w₂ * s0 - d2) - (w₁ * f1 + w₂ * f0 - d1) by ring]
  exact (abs_sub _ _).trans (add_le_add h2 h1)

/-- Combined space-time consistency for `discreteAdvDiffOp` with temporal interpolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalInterp_discreteAdvDiffOp_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + k / 2 ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |2 * α * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j +
        (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        continuousAdvDiffOp u (gridNodeX L₀ h j) (t + α * k)| ≤
      B * k ^ 2 + (7 / 18 : ℝ) * B * h ^ 4 := by
  intro h; rw [valAt_discreteAdvDiffOp _ _ (by omega), valAt_discreteAdvDiffOp _ _ (by omega),
    continuousAdvDiffOp_eq_iteratedDeriv, iteratedDeriv_one]
  exact (abs_linComb_advDiff
    (abs_temporalInterp_fourthOrderSecondDiff_sub_le hL hj2 hjM hk hα0 hα1 ht0 htk hu)
    (abs_temporalInterp_fourthOrderFirstDiff_sub_le hL hj2 hjM hk hα0 hα1 ht0 htk hu)).trans_eq
    (by ring)

/-- Combined space-time consistency for `discreteAdvDiffOp` with temporal extrapolation
(`O(k^2 + h^4)`). -/
theorem abs_temporalExtrap_discreteAdvDiffOp_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + (1 / 2 + α) * k ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |(1 + 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j -
        2 * α * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        continuousAdvDiffOp u (gridNodeX L₀ h j) (t + (1 / 2 + α) * k)| ≤
      4 * B * k ^ 2 + (7 / 6 : ℝ) * B * h ^ 4 := by
  intro h; rw [valAt_discreteAdvDiffOp _ _ (by omega), valAt_discreteAdvDiffOp _ _ (by omega),
    continuousAdvDiffOp_eq_iteratedDeriv, iteratedDeriv_one]
  have h2 := abs_temporalExtrap_fourthOrderSecondDiff_sub_le hL hj2 hjM hk hα0 hα1 ht0 htk hu
  have h1 := abs_temporalExtrap_fourthOrderFirstDiff_sub_le hL hj2 hjM hk hα0 hα1 ht0 htk hu
  simpa only [neg_mul, ← sub_eq_add_neg] using
    (abs_linComb_advDiff (w₁ := 1 + 2 * α) (w₂ := -(2 * α))
      (by simpa only [neg_mul, ← sub_eq_add_neg] using h2)
      (by simpa only [neg_mul, ← sub_eq_add_neg] using h1)).trans_eq (by ring)

/-- Combined Crank–Nicolson space-time consistency for `discreteAdvDiffOp` (`O(k^2 + h^4)`). -/
theorem abs_temporalSum_discreteAdvDiffOp_sub_le {L₀ L T_ext B t k α : ℝ}
    {u : ℝ → ℝ → ℝ} {M j : ℕ} (hL : L₀ < L) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M)
    (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (htk : t + (1 / 2 + α) * k ≤ T_ext) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M
    |(1 + 4 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j +
        (1 - 4 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t))) j -
        (continuousAdvDiffOp u (gridNodeX L₀ h j) (t + (1 / 2 + α) * k) +
          continuousAdvDiffOp u (gridNodeX L₀ h j) (t + α * k))| ≤
      5 * B * k ^ 2 + (14 / 9 : ℝ) * B * h ^ 4 := by
  intro h
  have he := abs_temporalExtrap_discreteAdvDiffOp_sub_le hL hj2 hjM hk hα0 hα1 ht0 htk hu
  have hi := abs_temporalInterp_discreteAdvDiffOp_sub_le hL hj2 hjM hk hα0 hα1 ht0 (by nlinarith) hu
  set d1 := valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (t + k / 2)))) j
  set d0 := valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t))) j
  rw [show (1 + 4 * α) * d1 + (1 - 4 * α) * d0 -
      (continuousAdvDiffOp u (gridNodeX L₀ h j) (t + (1 / 2 + α) * k) +
        continuousAdvDiffOp u (gridNodeX L₀ h j) (t + α * k)) =
    ((1 + 2 * α) * d1 - 2 * α * d0 -
      continuousAdvDiffOp u (gridNodeX L₀ h j) (t + (1 / 2 + α) * k)) +
    (2 * α * d1 + (1 - 2 * α) * d0 - continuousAdvDiffOp u (gridNodeX L₀ h j) (t + α * k)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

end TaylorConsistency

end

end Papers.arxiv_2205_05077
