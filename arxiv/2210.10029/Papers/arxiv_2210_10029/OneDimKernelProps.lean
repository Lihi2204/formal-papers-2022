module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10029.OneDimKernel

/-!
# Monotonicity, Asymptotics, Lower Bounds, and Convexity of `ĝ_τ` (Corollary 1)

Formalization of Corollary 1 (`\label{pt-two}`, `\label{pt-three}`, `\label{pt-four}`,
`\label{gk-2nd}`, lines 250–292) of Husain and Littmann,
*Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):
* `strictMonoOn_gTauHat_zero`, `tendsto_gTauHat_zero_atTop`, `tendsto_gTauHat_diag_atTop`,
  `gTauHat_zero_zero_gt`, `gTauHat_zero_zero_lt_one`, `gTauHat_zero_pos`,
  `gTauHat_one_one_gt` (Corollary 1 (2a)–(2d))
* `deriv2_gTauHat`, `deriv2_gTauHat_nonpos_of_mem_Icc`, `concaveOn_gTauHat`,
  `gTauHat_ge_gTauHat_diag`, `gTauHat_pos_on_Icc`, `convexOn_inv_gTauHat` (Corollary 1 (3))
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real FourierTransform Interval RealInnerProductSpace

namespace Papers.arxiv_2210_10029

/-! ### 5. Corollary 1 (2): Monotonicity, Special Lower Bounds, and Asymptotics -/

private lemma gTauHat_zero_eq (τ : ℝ) : gTauHat τ 0 = 2 * (kernelAtom (τ + 1) - kernelAtom τ) := by
  rw [gTauHat_eq_closedForm, show (0 : ℝ) + τ + 1 = τ + 1 by ring, show (0 : ℝ) + τ = τ by ring,
    show (0 : ℝ) - τ - 1 = -(τ + 1) by ring, show (0 : ℝ) - τ = -τ by ring,
    kernelAtom_neg, kernelAtom_neg]; ring

private lemma gTauHat_diag_eq (τ : ℝ) : gTauHat τ τ = (gTauHat (2 * τ) 0 + gTauHat 0 0) / 2 := by
  rw [gTauHat_eq_closedForm, gTauHat_zero_eq (2 * τ), gTauHat_zero_eq 0,
    show τ + τ + 1 = 2 * τ + 1 by ring, show τ + τ = 2 * τ by ring,
    show τ - τ - 1 = -(1 : ℝ) by ring, sub_self τ, kernelAtom_neg, kernelAtom_zero, zero_add]
  ring

/-- `τ ↦ ĝ_τ(0)` is strictly increasing on all of `ℝ`. -/
theorem strictMono_gTauHat_zero : StrictMono (fun τ : ℝ ↦ gTauHat τ 0) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ gTauHat s 0)
      (2 * (kernelAtomDeriv (τ + 1) - kernelAtomDeriv τ)) τ := by
    refine (hasDerivAt_gTauHat_snd τ 0).congr_deriv ?_
    rw [show (0 : ℝ) + τ + 1 = τ + 1 by ring, show (0 : ℝ) + τ = τ by ring,
      show (0 : ℝ) - τ - 1 = -(τ + 1) by ring, show (0 : ℝ) - τ = -τ by ring,
      kernelAtomDeriv_neg, kernelAtomDeriv_neg]; ring
  rw [hd.deriv]; exact two_mul_kernelAtomDeriv_sub_pos τ

/-- **Corollary 1 (2a)**: `τ ↦ ĝ_τ(0)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_gTauHat_zero : StrictMonoOn (fun τ : ℝ ↦ gTauHat τ 0) (Ici 0) :=
  strictMono_gTauHat_zero.strictMonoOn (s := Ici 0)

/-- Diagonal `τ ↦ ĝ_τ(τ)` is strictly increasing on all of `ℝ`. -/
theorem strictMono_gTauHat_diag : StrictMono (fun τ : ℝ ↦ gTauHat τ τ) := by
  intro a b hab; dsimp only; rw [gTauHat_diag_eq a, gTauHat_diag_eq b]
  linarith [strictMono_gTauHat_zero (by linarith : 2 * a < 2 * b)]

private def polyAdd : List ℚ → List ℚ → List ℚ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: polyAdd xs ys
private def polyScale (c : ℚ) : List ℚ → List ℚ
  | [] => [] | x :: xs => (c * x) :: polyScale c xs
private def polySub (xs ys : List ℚ) : List ℚ := polyAdd xs (polyScale (-1) ys)
private def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => [] | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)
private def polyAntiAux (k : ℕ) : List ℚ → List ℚ
  | [] => [] | c :: cs => (c / ((k : ℚ) + 1)) :: polyAntiAux (k + 1) cs
private def polyAnti (cs : List ℚ) : List ℚ := 0 :: polyAntiAux 0 cs
private def polyEvalQ : List ℚ → ℚ → ℚ
  | [], _ => 0 | c :: cs, r => c + r * polyEvalQ cs r
private def polyEvalR : List ℚ → ℝ → ℝ
  | [], _ => 0 | c :: cs, x => (c : ℝ) + x * polyEvalR cs x

private lemma polyEvalR_ratCast (cs : List ℚ) (r : ℚ) :
    polyEvalR cs (r : ℝ) = ((polyEvalQ cs r : ℚ) : ℝ) := by
  induction cs with
  | nil => simp [polyEvalR, polyEvalQ] | cons c cs ih => simp [polyEvalR, polyEvalQ, ih]

private lemma polyEvalR_polyAdd (xs ys : List ℚ) (x : ℝ) :
    polyEvalR (polyAdd xs ys) x = polyEvalR xs x + polyEvalR ys x := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, polyEvalR]
  | cons a xs ih =>
    cases ys with
    | nil => simp [polyAdd, polyEvalR]
    | cons b ys => simp [polyAdd, polyEvalR, ih]; ring

private lemma polyEvalR_polyScale (c : ℚ) (xs : List ℚ) (x : ℝ) :
    polyEvalR (polyScale c xs) x = (c : ℝ) * polyEvalR xs x := by
  induction xs with
  | nil => simp [polyScale, polyEvalR] | cons a xs ih => simp [polyScale, polyEvalR, ih]; ring

private lemma polyEvalR_polySub (xs ys : List ℚ) (x : ℝ) :
    polyEvalR (polySub xs ys) x = polyEvalR xs x - polyEvalR ys x := by
  simp only [polySub, polyEvalR_polyAdd, polyEvalR_polyScale, Rat.cast_neg, Rat.cast_one]; ring

private lemma polyEvalR_polyMul (xs ys : List ℚ) (x : ℝ) :
    polyEvalR (polyMul xs ys) x = polyEvalR xs x * polyEvalR ys x := by
  induction xs with
  | nil => simp [polyMul, polyEvalR]
  | cons a xs ih => simp only [polyMul, polyEvalR_polyAdd, polyEvalR_polyScale, polyEvalR, ih]; ring

private lemma continuous_polyEvalR (cs : List ℚ) : Continuous (polyEvalR cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

private lemma hasDerivAt_polyAntiAux (cs : List ℚ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * polyEvalR (polyAntiAux k cs) t)
      (x ^ k * polyEvalR cs x) x := by
  induction cs generalizing k with
  | nil => simp [polyAntiAux, polyEvalR, hasDerivAt_const]
  | cons c cs ih =>
    have heq : (fun t : ℝ ↦ t ^ (k + 1) * polyEvalR (polyAntiAux k (c :: cs)) t) =
        fun t : ℝ ↦ ((c / ((k : ℚ) + 1) : ℚ) : ℝ) * t ^ (k + 1) +
          t ^ (k + 2) * polyEvalR (polyAntiAux (k + 1) cs) t := by
      ext t; simp only [polyAntiAux, polyEvalR]; ring
    rw [heq]
    refine ((hasDerivAt_pow (k + 1) x).const_mul ((c / ((k : ℚ) + 1) : ℚ) : ℝ) |>.add
      (ih (k + 1))).congr_deriv ?_
    simp only [polyEvalR, Nat.add_sub_cancel]; push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]; ring

private lemma integral_polyList (cs : List ℚ) (a b : ℝ) :
    ∫ t in a..b, polyEvalR cs t = polyEvalR (polyAnti cs) b - polyEvalR (polyAnti cs) a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ?_)
    ((continuous_polyEvalR cs).intervalIntegrable a b)
  have heq : polyEvalR (polyAnti cs) = fun s : ℝ ↦ s ^ 1 * polyEvalR (polyAntiAux 0 cs) s := by
    ext s; simp [polyAnti, polyEvalR]
  rw [heq]; simpa using hasDerivAt_polyAntiAux cs 0 t

private lemma integral_ge_of_le_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') {u : ℝ} (hu : 0 ≤ u) {g : ℝ → ℝ} (hg : Continuous g)
    (hle : ∀ x ∈ Icc 0 u, g x ≤ f' x) : ∫ x in (0 : ℝ)..u, g x ≤ f u - f 0 := by
  have hm := intervalIntegral.integral_mono_on hu (hg.intervalIntegrable (μ := volume) 0 u)
    (hf'.intervalIntegrable (μ := volume) 0 u) hle
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    (hf'.intervalIntegrable (μ := volume) 0 u)] at hm

private lemma integral_le_of_deriv_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') {u : ℝ} (hu : 0 ≤ u) {g : ℝ → ℝ} (hg : Continuous g)
    (hle : ∀ x ∈ Icc 0 u, f' x ≤ g x) : f u - f 0 ≤ ∫ x in (0 : ℝ)..u, g x := by
  have hm := intervalIntegral.integral_mono_on hu (hf'.intervalIntegrable (μ := volume) 0 u)
    (hg.intervalIntegrable (μ := volume) 0 u) hle
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    (hf'.intervalIntegrable (μ := volume) 0 u)] at hm

private lemma hasDerivAt_neg_cos (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -Real.cos y) (Real.sin x) x := by
  convert (Real.hasDerivAt_cos x).neg using 1; simp

private lemma sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have h3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
    have hm := integral_ge_of_le_deriv (fun x ↦ Real.hasDerivAt_sin x) Real.continuous_cos ht
      (continuous_polyEvalR [1, 0, -(1 / 2)]) fun x _ ↦ by
        simp only [polyEvalR]; push_cast; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    rw [integral_polyList, Real.sin_zero, sub_zero] at hm
    simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm; linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht ↦ by
    have hm := integral_ge_of_le_deriv hasDerivAt_neg_cos Real.continuous_sin ht
      (continuous_polyEvalR [0, 1, 0, -(1 / 6)]) fun x hx ↦ by
        have h := h3 x hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
    rw [integral_polyList, Real.cos_zero] at hm
    simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith
  have hm := integral_le_of_deriv_le (fun x ↦ Real.hasDerivAt_sin x) Real.continuous_cos hu
    (continuous_polyEvalR [1, 0, -(1 / 2), 0, 1 / 24]) fun x hx ↦ by
      have h := h4 x hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
  rw [integral_polyList, Real.sin_zero, sub_zero] at hm
  simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith

private lemma sin_ge_taylor7 {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u := by
  have h6 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := fun t ht ↦ by
    have hm := integral_le_of_deriv_le hasDerivAt_neg_cos Real.continuous_sin ht
      (continuous_polyEvalR [0, 1, 0, -(1 / 6), 0, 1 / 120]) fun x hx ↦ by
        have h := sin_le_taylor5 hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
    rw [integral_polyList, Real.cos_zero] at hm
    simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith
  have hm := integral_ge_of_le_deriv (fun x ↦ Real.hasDerivAt_sin x) Real.continuous_cos hu
    (continuous_polyEvalR [1, 0, -(1 / 2), 0, 1 / 24, 0, -(1 / 720)]) fun x hx ↦ by
      have h := h6 x hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
  rw [integral_polyList, Real.sin_zero, sub_zero] at hm
  simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith

private lemma sin_le_taylor9 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 := by
  have h8 : ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := fun t ht ↦ by
    have hm := integral_ge_of_le_deriv hasDerivAt_neg_cos Real.continuous_sin ht
      (continuous_polyEvalR [0, 1, 0, -(1 / 6), 0, 1 / 120, 0, -(1 / 5040)]) fun x hx ↦ by
        have h := sin_ge_taylor7 hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
    rw [integral_polyList, Real.cos_zero] at hm
    simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith
  have hm := integral_le_of_deriv_le (fun x ↦ Real.hasDerivAt_sin x) Real.continuous_cos hu
    (continuous_polyEvalR [1, 0, -(1 / 2), 0, 1 / 24, 0, -(1 / 720), 0, 1 / 40320]) fun x hx ↦ by
      have h := h8 x hx.1; simp only [polyEvalR]; push_cast; ring_nf at h ⊢; linarith
  rw [integral_polyList, Real.sin_zero, sub_zero] at hm
  simp only [polyEvalR, polyAnti, polyAntiAux] at hm; push_cast at hm; ring_nf at hm ⊢; linarith

private lemma integral_polyList_rat (cs : List ℚ) (a b : ℚ) :
    ∫ t in (a : ℝ)..(b : ℝ), polyEvalR cs t =
      ((polyEvalQ (polyAnti cs) b - polyEvalQ (polyAnti cs) a : ℚ) : ℝ) := by
  rw [integral_polyList, polyEvalR_ratCast, polyEvalR_ratCast, Rat.cast_sub]

private def polyZeroZeroList : List ℚ :=
  let s : List ℚ := [1, 0, -((315 / 100 : ℚ) ^ 2 / 6), 0, (314 / 100 : ℚ) ^ 4 / 120, 0,
    -((315 / 100 : ℚ) ^ 6 / 5040)]
  polyMul [2, -2] (polyMul s s)

private lemma polyZeroZeroList_gt :
    (13 / 20 : ℚ) < polyEvalQ (polyAnti polyZeroZeroList) (3 / 4) -
      polyEvalQ (polyAnti polyZeroZeroList) 0 := by
  dsimp only [polyZeroZeroList]
  norm_num [polyMul, polyAdd, polySub, polyScale, polyAnti, polyAntiAux, polyEvalQ]

/-- **Corollary 1 (2c)**: `ĝ_0(0) > 0.65`. -/
theorem gTauHat_zero_zero_gt : 0.65 < gTauHat 0 0 := by
  rw [gTauHat_eq_two_mul_integral, ← intervalIntegral.integral_const_mul]
  have hint_full :
      IntervalIntegrable (fun x : ℝ ↦ 2 * (gTau 0 x * Real.cos (2 * π * x * 0))) volume 0 1 :=
    (((continuous_gTau 0).mul (Real.continuous_cos.comp (by fun_prop))).const_mul 2)
      |>.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (3 / 4 : ℝ))
    (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num)))
    (hint_full.mono_set (uIcc_subset_uIcc_right (by norm_num)))]
  have htail_nn : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, 2 * (gTau 0 x * Real.cos (2 * π * x * 0)) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    rw [gTau_eq_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩, abs_of_nonneg (by linarith [hx.1])]
    simp only [mul_zero, Real.cos_zero, mul_one, zero_add]
    have hnn1 : 0 ≤ (1 - x) * Real.sinc (π * x) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (Real.sinc (π * x)))
    linarith [show 2 * ((1 - x) * Real.sinc (π * x) * Real.sinc (π * x)) =
      2 * ((1 - x) * Real.sinc (π * x) ^ 2) by ring]
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hmono : ∫ x in (0 : ℝ)..(3 / 4), polyEvalR polyZeroZeroList x ≤
      ∫ x in (0 : ℝ)..(3 / 4), 2 * (gTau 0 x * Real.cos (2 * π * x * 0)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_polyEvalR polyZeroZeroList).intervalIntegrable 0 (3 / 4))
      (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num))) fun x hx ↦ ?_
    rw [gTau_eq_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_of_nonneg hx.1]
    simp only [mul_zero, Real.cos_zero, mul_one, zero_add]
    set s0 : ℝ := 1 - (3.15 : ℝ) ^ 2 / 6 * x ^ 2 +
      (3.14 : ℝ) ^ 4 / 120 * x ^ 4 - (3.15 : ℝ) ^ 6 / 5040 * x ^ 6
    have haev : polyEvalR polyZeroZeroList x = 2 * (1 - x) * s0 ^ 2 := by
      simp only [polyZeroZeroList, polyEvalR_polyMul, polyEvalR, s0]; push_cast; ring
    rw [haev]
    have hx2 : x ^ 2 ≤ 9 / 16 := by nlinarith [hx.1, hx.2]
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1 4
    have hx64 : x ^ 6 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
    have hs0_nn : 0 ≤ s0 := by dsimp [s0]; linarith
    have hsinc_ge : s0 ≤ Real.sinc (π * x) := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · dsimp [s0]; norm_num
      · have hpix_pos : 0 < π * x := mul_pos Real.pi_pos hxpos
        rw [Real.sinc_of_ne_zero hpix_pos.ne', le_div_iff₀ hpix_pos]
        have hpi2 : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
        have hpi2_lo : (3.14 : ℝ) ^ 2 < π ^ 2 := by nlinarith
        have hpi4 : (3.14 : ℝ) ^ 4 < π ^ 4 := by nlinarith [sq_pos_of_pos Real.pi_pos]
        have hpi6 : π ^ 6 < (3.15 : ℝ) ^ 6 := by
          nlinarith [sq_pos_of_pos Real.pi_pos, pow_pos Real.pi_pos 4]
        have hbr : s0 ≤ 1 - π ^ 2 / 6 * x ^ 2 + π ^ 4 / 120 * x ^ 4 - π ^ 6 / 5040 * x ^ 6 := by
          dsimp [s0]; nlinarith [sq_nonneg x, pow_nonneg hx.1 6]
        have h1 : s0 * (π * x) ≤
            π * x - (π * x) ^ 3 / 6 + (π * x) ^ 5 / 120 - (π * x) ^ 7 / 5040 := by
          rw [show π * x - (π * x) ^ 3 / 6 + (π * x) ^ 5 / 120 - (π * x) ^ 7 / 5040 =
              (1 - π ^ 2 / 6 * x ^ 2 + π ^ 4 / 120 * x ^ 4 - π ^ 6 / 5040 * x ^ 6) * (π * x) by
            ring]
          exact mul_le_mul_of_nonneg_right hbr hpix_pos.le
        exact h1.trans (sin_ge_taylor7 hpix_pos.le)
    have hsq : s0 ^ 2 ≤ Real.sinc (π * x) ^ 2 := pow_le_pow_left₀ hs0_nn hsinc_ge 2
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    nlinarith
  have hint_rat : ∫ x in (0 : ℝ)..(3 / 4), polyEvalR polyZeroZeroList x =
      ((polyEvalQ (polyAnti polyZeroZeroList) (3 / 4) -
        polyEvalQ (polyAnti polyZeroZeroList) 0 : ℚ) : ℝ) := by
    simpa using integral_polyList_rat polyZeroZeroList 0 (3 / 4)
  rw [hint_rat] at hmono
  have hq : ((13 / 20 : ℚ) : ℝ) <
      ((polyEvalQ (polyAnti polyZeroZeroList) (3 / 4) -
        polyEvalQ (polyAnti polyZeroZeroList) 0 : ℚ) : ℝ) := by
    exact_mod_cast polyZeroZeroList_gt
  linarith

/-- Upper bound `ĝ_0(0) < 1`. -/
theorem gTauHat_zero_zero_lt_one : gTauHat 0 0 < 1 := by
  rw [gTauHat_eq_two_mul_integral]
  have hlt : ∫ x in (0 : ℝ)..1, gTau 0 x * Real.cos (2 * π * x * 0) <
      ∫ x in (0 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      ((continuous_gTau 0).mul (Real.continuous_cos.comp (by fun_prop))).continuousOn
      (continuous_const.sub continuous_id).continuousOn (fun x hx ↦ ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · rw [gTau_eq_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩, abs_of_pos hx.1]
      simp only [mul_zero, Real.cos_zero, mul_one, zero_add]
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have hs : Real.sinc (π * x) ^ 2 ≤ 1 := by
        have := Real.abs_sinc_le_one (π * x)
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.sinc (π * x))]
      nlinarith
    · rw [gTau_eq_of_mem_Icc ⟨by norm_num, by norm_num⟩,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simp only [mul_zero, Real.cos_zero, mul_one, zero_add, show π * (1 / 2) = π / 2 by ring,
        Real.sinc_pi_div_two]
      have hpi : 3 < π := Real.pi_gt_three
      have hsq : (2 / π) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
      linarith
  have hint : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
    have h := integral_polyList [1, -1] (0 : ℝ) (1 : ℝ)
    have hfun : polyEvalR [1, -1] = fun x : ℝ ↦ 1 - x := by ext x; simp [polyEvalR]; ring
    rw [hfun] at h; rw [h]; simp [polyEvalR, polyAnti, polyAntiAux]; norm_num
  linarith

/-- **Corollary 1 (2a)**: `ĝ_τ(0) > 0` for all `τ ≥ 0`. -/
theorem gTauHat_zero_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < gTauHat τ 0 := by
  linarith [strictMono_gTauHat_zero.monotone hτ, gTauHat_zero_zero_gt]

private lemma gTauHat_one_one_integrand {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ∈ Icc (0 : ℝ) 1) :
    2 * (gTau 1 x * Real.cos (2 * π * x)) =
      2 * (1 - x) * Real.sinc (π * x) ^ 2 *
        (3 - 10 * Real.sin (π * x) ^ 2 + 8 * Real.sin (π * x) ^ 4) := by
  rw [gTau_eq_cos_sub_cos ⟨by linarith [hx1.1], hx1.2⟩ hx0, abs_of_nonneg hx1.1,
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx0)]
  have hcos4 : Real.cos (2 * π * (1 + 1) * x) = 1 - 2 * Real.sin (2 * π * x) ^ 2 := by
    rw [show 2 * π * (1 + 1) * x = 2 * (2 * π * x) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hcos2 : Real.cos (2 * π * 1 * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
    rw [show 2 * π * 1 * x = 2 * (π * x) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hcos2' : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
    simpa only [mul_one] using hcos2
  have hsin2 : Real.sin (2 * π * x) = 2 * Real.sin (π * x) * Real.cos (π * x) := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
  have hcsq : Real.cos (π * x) ^ 2 = 1 - Real.sin (π * x) ^ 2 := Real.cos_sq' (π * x)
  rw [hcos4, hcos2, hcos2', hsin2]
  set s := Real.sin (π * x); set c := Real.cos (π * x)
  field_simp [Real.pi_ne_zero, hx0]
  linear_combination -16 * (1 - x) * s ^ 2 * (2 * s ^ 2 - 1) * hcsq

private def polyS0ShortList : List ℚ :=
  [1, 0, -((31416 / 10000 : ℚ) ^ 2 / 6), 0, 763 / 1000]

private def polyU0ShortList : List ℚ :=
  [1, 0, -((31415 / 10000 : ℚ) ^ 2 / 6), 0, (31416 / 10000 : ℚ) ^ 4 / 120, 0, -(184 / 1000)]

private def polyOneOnePos : List ℚ :=
  let L : List ℚ := polyMul [0, 31415 / 10000] polyS0ShortList
  let U : List ℚ := polyMul [0, 31416 / 10000] polyU0ShortList
  polyAdd (polySub [17 / 5] (polyScale 10 (polyMul U U)))
    (polyScale 8 (polyMul (polyMul L L) (polyMul L L)))

private def polyOneOneLeft : List ℚ :=
  let wLb : List ℚ := [1, -1, 0, 1, 2, 3, 4, 5]
  let sSq : List ℚ := polyScale ((31415 / 31416 : ℚ) ^ 2)
    (polyMul polyS0ShortList polyS0ShortList)
  polyMul (polyMul wLb sSq) polyOneOnePos

private def polyOneOneRight : List ℚ :=
  let wUb : List ℚ := [1, -1, 0, 1, 2, 3, 4, 5, 14]
  let uSq : List ℚ := polyScale ((31416 / 31415 : ℚ) ^ 2)
    (polyMul polyU0ShortList polyU0ShortList)
  polyScale (2 / 5) (polyMul wUb uSq)

private def polyOneOneList : List ℚ :=
  polyScale 2 (polySub polyOneOneLeft polyOneOneRight)

private lemma polyOneOneList_integral_gt :
    (4 / 5 : ℚ) < polyEvalQ (polyAnti polyOneOneList) (1 / 2) -
      polyEvalQ (polyAnti polyOneOneList) 0 := by
  dsimp only [polyOneOneList, polyOneOneLeft, polyOneOneRight, polyOneOnePos,
    polyS0ShortList, polyU0ShortList]
  norm_num [polyMul, polyAdd, polySub, polyScale, polyAnti, polyAntiAux, polyEvalQ]

private lemma quad_sinc_bounds_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    let s0 : ℝ := 1 - (3.1416 : ℝ) ^ 2 / 6 * y ^ 2 + 0.763 * y ^ 4
    let u0 : ℝ := 1 - (3.1415 : ℝ) ^ 2 / 6 * y ^ 2 + (3.1416 : ℝ) ^ 4 / 120 * y ^ 4 - 0.184 * y ^ 6
    let L : ℝ := (3.1415 : ℝ) * y * s0
    let U : ℝ := (3.1416 : ℝ) * y * u0
    0 ≤ 17 / 5 - 10 * U ^ 2 + 8 * L ^ 4 := by
  intro s0 u0 L U
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
  have hy4 : y ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg y]
  have hy6 : y ^ 6 ≤ 1 / 64 := by nlinarith [sq_nonneg y]
  have hs0_nn : 0 ≤ s0 := by dsimp [s0]; nlinarith [pow_nonneg hy.1 4]
  have hs0_le_u0 : s0 ≤ u0 := by
    dsimp [s0, u0]; nlinarith [sq_nonneg y, pow_nonneg hy.1 4, pow_nonneg hy.1 6]
  have hu0_le : u0 ≤ 1 - 1.43 * y ^ 2 := by
    dsimp [u0]; nlinarith [sq_nonneg y, pow_nonneg hy.1 6]
  have hU_ub : U ≤ 1.02 := by
    have : 0 ≤ (y - 0.48) ^ 2 := sq_nonneg _
    have hrem : 0 ≤ 4.492488 * (y - 0.48) ^ 2 * (y + 0.96) +
        0.0363922944 * (1 / 2 - y) + 0.008137387008 := by nlinarith [hy.1, hy.2]
    have h1 : U ≤ 3.1416 * y * (1 - 1.43 * y ^ 2) := by
      dsimp [U]; exact mul_le_mul_of_nonneg_left hu0_le (by positivity [hy.1])
    linarith [show 1.02 - 3.1416 * y * (1 - 1.43 * y ^ 2) =
      4.492488 * (y - 0.48) ^ 2 * (y + 0.96) + 0.0363922944 * (1 / 2 - y) + 0.008137387008 by
        ring]
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity [hy.1, hs0_nn]
  have hLU : L ≤ U := by
    dsimp [L, U]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hy.1) hs0_nn).trans
      (mul_le_mul_of_nonneg_left hs0_le_u0 (by positivity [hy.1]))
  have hUL : U - L ≤ 0.005 := by
    have hdiff : u0 - s0 ≤ 0.0031 := by
      dsimp [u0, s0]; nlinarith [sq_nonneg y, pow_nonneg hy.1 4, pow_nonneg hy.1 6]
    have hs01 : s0 ≤ 1 := hs0_le_u0.trans (by linarith [sq_nonneg y])
    have hid : U - L = y * (3.1416 * (u0 - s0) + 0.0001 * s0) := by dsimp [U, L]; ring
    rw [hid]; nlinarith [hy.1, hy.2]
  have hdiff4 : U ^ 4 - L ^ 4 ≤ 0.022 := by
    have h1 : (U - L) * (U + L) ≤ 0.005 * 2.04 :=
      mul_le_mul hUL (by linarith) (add_nonneg (hL_nn.trans hLU) hL_nn) (by norm_num)
    have h2 : ((U - L) * (U + L)) * (U ^ 2 + L ^ 2) ≤ (0.005 * 2.04) * 2.09 :=
      mul_le_mul h1 (by nlinarith) (by positivity : 0 ≤ U ^ 2 + L ^ 2) (by norm_num)
    nlinarith [show U ^ 4 - L ^ 4 = ((U - L) * (U + L)) * (U ^ 2 + L ^ 2) by ring]
  have hsq_nn : 0 ≤ 8 * (U ^ 2 - 5 / 8) ^ 2 := by positivity
  generalize hU_eq : U = U' at *
  generalize hL_eq : L = L' at *
  clear hU_eq hL_eq hU_ub hL_nn hLU hUL hy hy2 hy4 hy6 hs0_nn hs0_le_u0 hu0_le s0 u0 L U
  linarith [show 17 / 5 - 10 * U' ^ 2 + 8 * L' ^ 4 =
    8 * (U' ^ 2 - 5 / 8) ^ 2 + 11 / 40 - 8 * (U' ^ 4 - L' ^ 4) by ring]

private lemma sinc_lower_half {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    let s0 : ℝ := 1 - (3.1416 : ℝ) ^ 2 / 6 * y ^ 2 + 0.763 * y ^ 4
    0 ≤ s0 ∧ (31415 / 31416 : ℝ) * s0 ≤ Real.sinc (π * y) ∧
      (3.1415 : ℝ) * y * s0 ≤ Real.sin (π * y) := by
  intro s0
  have hypos : 0 < y := hy.1
  have hpi_lo : (3.1415 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hpi_hi : π < (3.1416 : ℝ) := by linarith [Real.pi_lt_d4]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
  have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy.1.le 4
  have hy6 : 0 ≤ y ^ 6 := pow_nonneg hy.1.le 6
  have hy6_le4 : y ^ 6 ≤ (1 / 4) * y ^ 4 := by nlinarith [sq_nonneg y]
  have hs0_nn : 0 ≤ s0 := by dsimp [s0]; nlinarith
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < π ^ 4 := by nlinarith [sq_pos_of_pos Real.pi_pos]
  have hpi6_hi : π ^ 6 < (3.1416 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpiy_lo : (3.1415 : ℝ) * y ≤ π * y := mul_le_mul_of_nonneg_right hpi_lo.le hy.1.le
  have hpiy_hi : π * y ≤ (3.1416 : ℝ) * y := mul_le_mul_of_nonneg_right hpi_hi.le hy.1.le
  have hL_le_sin : (3.1415 : ℝ) * y * s0 ≤ Real.sin (π * y) := by
    have hbr : s0 ≤ 1 - π ^ 2 / 6 * y ^ 2 + π ^ 4 / 120 * y ^ 4 - π ^ 6 / 5040 * y ^ 6 := by
      dsimp [s0]; nlinarith [sq_nonneg y]
    have h1 : (3.1415 : ℝ) * y * s0 ≤
        π * y - (π * y) ^ 3 / 6 + (π * y) ^ 5 / 120 - (π * y) ^ 7 / 5040 := by
      calc (3.1415 : ℝ) * y * s0 = s0 * ((3.1415 : ℝ) * y) := by ring
        _ ≤ (1 - π ^ 2 / 6 * y ^ 2 + π ^ 4 / 120 * y ^ 4 - π ^ 6 / 5040 * y ^ 6) * (π * y) :=
          mul_le_mul hbr hpiy_lo (mul_nonneg (by norm_num) hy.1.le) (hs0_nn.trans hbr)
        _ = π * y - (π * y) ^ 3 / 6 + (π * y) ^ 5 / 120 - (π * y) ^ 7 / 5040 := by ring
    exact h1.trans (sin_ge_taylor7 (mul_pos Real.pi_pos hypos).le)
  have hs0_sinc : (31415 / 31416 : ℝ) * s0 ≤ Real.sinc (π * y) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hypos.ne'),
      le_div_iff₀ (mul_pos Real.pi_pos hypos)]
    exact ((mul_le_mul_of_nonneg_left hpiy_hi (by positivity [hs0_nn])).trans_eq
      (by ring)).trans hL_le_sin
  exact ⟨hs0_nn, hs0_sinc, hL_le_sin⟩

private lemma sinc_upper_half {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    let u0 : ℝ :=
      1 - (3.1415 : ℝ) ^ 2 / 6 * y ^ 2 + (3.1416 : ℝ) ^ 4 / 120 * y ^ 4 - 0.184 * y ^ 6
    0 ≤ u0 ∧ Real.sinc (π * y) ≤ (31416 / 31415 : ℝ) * u0 ∧
      Real.sin (π * y) ≤ (3.1416 : ℝ) * y * u0 := by
  intro u0
  have hypos : 0 < y := hy.1
  have hpi_lo : (3.1415 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hpi_hi : π < (3.1416 : ℝ) := by linarith [Real.pi_lt_d4]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
  have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy.1.le 4
  have hy6 : 0 ≤ y ^ 6 := pow_nonneg hy.1.le 6
  have hy6_le : y ^ 6 ≤ 1 / 64 := by nlinarith [sq_nonneg y]
  have hy8_le6 : y ^ 8 ≤ (1 / 4) * y ^ 6 := by nlinarith [sq_nonneg y]
  have hu0_nn : 0 ≤ u0 := by dsimp [u0]; nlinarith
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi4_hi : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi6_lo : (3.1415 : ℝ) ^ 6 < π ^ 6 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi8_hi : π ^ 8 < (3.1416 : ℝ) ^ 8 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpiy_lo : (3.1415 : ℝ) * y ≤ π * y := mul_le_mul_of_nonneg_right hpi_lo.le hy.1.le
  have hpiy_hi : π * y ≤ (3.1416 : ℝ) * y := mul_le_mul_of_nonneg_right hpi_hi.le hy.1.le
  have hsin_le_U : Real.sin (π * y) ≤ (3.1416 : ℝ) * y * u0 := by
    have hpi2y2 : (3.1415 : ℝ) ^ 2 * y ^ 2 ≤ π ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_right hpi2_lo.le (sq_nonneg y)
    have hpi4y4 : π ^ 4 * y ^ 4 ≤ (3.1416 : ℝ) ^ 4 * y ^ 4 :=
      mul_le_mul_of_nonneg_right hpi4_hi.le hy4
    have hpi6y6 : (3.1415 : ℝ) ^ 6 * y ^ 6 ≤ π ^ 6 * y ^ 6 :=
      mul_le_mul_of_nonneg_right hpi6_lo.le hy6
    have hpi8y8 : π ^ 8 * y ^ 8 ≤ (3.1416 : ℝ) ^ 8 * ((1 / 4) * y ^ 6) :=
      mul_le_mul hpi8_hi.le hy8_le6 (pow_nonneg hy.1.le 8) (by norm_num)
    have hbr : 1 - π ^ 2 / 6 * y ^ 2 + π ^ 4 / 120 * y ^ 4 -
        π ^ 6 / 5040 * y ^ 6 + π ^ 8 / 362880 * y ^ 8 ≤ u0 := by
      dsimp [u0]; linarith
    have h1 : π * y - (π * y) ^ 3 / 6 + (π * y) ^ 5 / 120 -
        (π * y) ^ 7 / 5040 + (π * y) ^ 9 / 362880 ≤ (3.1416 : ℝ) * y * u0 := by
      calc π * y - (π * y) ^ 3 / 6 + (π * y) ^ 5 / 120 -
            (π * y) ^ 7 / 5040 + (π * y) ^ 9 / 362880
          = (1 - π ^ 2 / 6 * y ^ 2 + π ^ 4 / 120 * y ^ 4 -
              π ^ 6 / 5040 * y ^ 6 + π ^ 8 / 362880 * y ^ 8) * (π * y) := by ring
        _ ≤ u0 * ((3.1416 : ℝ) * y) :=
          mul_le_mul hbr hpiy_hi (mul_pos Real.pi_pos hypos).le hu0_nn
        _ = (3.1416 : ℝ) * y * u0 := by ring
    exact (sin_le_taylor9 (mul_pos Real.pi_pos hypos).le).trans h1
  have hsinc_u0 : Real.sinc (π * y) ≤ (31416 / 31415 : ℝ) * u0 := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hypos.ne'),
      div_le_iff₀ (mul_pos Real.pi_pos hypos)]
    have heq : (3.1416 : ℝ) * y * u0 = (31416 / 31415 : ℝ) * u0 * ((3.1415 : ℝ) * y) := by ring
    exact hsin_le_U.trans (heq ▸ mul_le_mul_of_nonneg_left hpiy_lo (by positivity [hu0_nn]))
  exact ⟨hu0_nn, hsinc_u0, hsin_le_U⟩

private lemma inv_one_sub_sq_bounds {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 ≤ (1 - y)⁻¹ ^ 2 ∧
      (1 - y)⁻¹ ^ 2 ≤ 1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5 := by
  have hy1_pos : 0 < 1 - y := by linarith [hy.2]
  constructor
  · rw [inv_pow, ← one_div, le_div_iff₀ (sq_pos_of_pos hy1_pos),
      show (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4) * (1 - y) ^ 2 =
        1 - y ^ 5 * (6 - 5 * y) by ring]
    have : 0 ≤ y ^ 5 := pow_nonneg hy.1.le 5
    nlinarith [hy.2]
  · rw [inv_pow, ← one_div, div_le_iff₀ (sq_pos_of_pos hy1_pos),
      show (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5) * (1 - y) ^ 2 =
        1 + y ^ 5 * (14 * (1 - y) ^ 2 - (6 - 5 * y)) by ring]
    have hquad : 0 ≤ 14 * (1 - y) ^ 2 - (6 - 5 * y) := by nlinarith [hy.1, hy.2]
    linarith [mul_nonneg (pow_nonneg hy.1.le 5) hquad]

private lemma polyOneOneList_expr (y : ℝ) :
    let S0 : ℝ := 1 - (3.1416 : ℝ) ^ 2 / 6 * y ^ 2 + 0.763 * y ^ 4
    let U0 : ℝ :=
      1 - (3.1415 : ℝ) ^ 2 / 6 * y ^ 2 + (3.1416 : ℝ) ^ 4 / 120 * y ^ 4 - 0.184 * y ^ 6
    let L0 : ℝ := (3.1415 : ℝ) * y * S0
    let U0' : ℝ := (3.1416 : ℝ) * y * U0
    polyEvalR polyOneOneList y =
      2 * (((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4)) *
          ((31415 / 31416 : ℝ) * S0) ^ 2 * (17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) -
        (2 / 5) * ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)) *
          ((31416 / 31415 : ℝ) * U0) ^ 2) := by
  intro S0 U0 L0 U0'
  have hs0 : polyEvalR polyS0ShortList y = S0 := by
    simp only [polyS0ShortList, polyEvalR, S0]; push_cast; ring
  have hu0 : polyEvalR polyU0ShortList y = U0 := by
    simp only [polyU0ShortList, polyEvalR, U0]; push_cast; ring
  have hL : polyEvalR (polyMul [0, 31415 / 10000] polyS0ShortList) y = L0 := by
    simp only [polyEvalR_polyMul, hs0, polyEvalR, L0]; push_cast; ring
  have hU : polyEvalR (polyMul [0, 31416 / 10000] polyU0ShortList) y = U0' := by
    simp only [polyEvalR_polyMul, hu0, polyEvalR, U0']; push_cast; ring
  have hpos : polyEvalR polyOneOnePos y = 17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4 := by
    simp only [polyOneOnePos, polyEvalR_polyAdd, polyEvalR_polySub, polyEvalR_polyScale,
      polyEvalR_polyMul, hL, hU, polyEvalR]; push_cast; ring
  have hleft : polyEvalR polyOneOneLeft y =
      ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4)) *
        ((31415 / 31416 : ℝ) * S0) ^ 2 * (17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) := by
    simp only [polyOneOneLeft, polyEvalR_polyMul, polyEvalR_polyScale, hs0, hpos,
      polyEvalR]; push_cast; ring
  have hright : polyEvalR polyOneOneRight y =
      (2 / 5) * ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)) *
        ((31416 / 31415 : ℝ) * U0) ^ 2 := by
    simp only [polyOneOneRight, polyEvalR_polyMul, polyEvalR_polyScale, hu0,
      polyEvalR]; push_cast; ring
  simp only [polyOneOneList, polyEvalR_polyScale, polyEvalR_polySub, hleft, hright]
  push_cast; rfl

private lemma gTauHat_one_one_combo_lb {S0 U0 L0 U0' y sinv sincv : ℝ}
    (hs0_nn : 0 ≤ S0) (hs0_sinc : (31415 / 31416 : ℝ) * S0 ≤ sincv)
    (hsinc_u0 : sincv ≤ (31416 / 31415 : ℝ) * U0)
    (hL_le_sin : L0 ≤ sinv) (hsin_le_U : sinv ≤ U0') (hL_nn : 0 ≤ L0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (hinv_lb : 1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 ≤ (1 - y)⁻¹ ^ 2)
    (hinv_ub : (1 - y)⁻¹ ^ 2 ≤ 1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)
    (hpos_nn : 0 ≤ 17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) :
    2 * (((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4)) *
          ((31415 / 31416 : ℝ) * S0) ^ 2 * (17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) -
        (2 / 5) * ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)) *
          ((31416 / 31415 : ℝ) * U0) ^ 2) ≤
      2 * (((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 *
        ((3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5) - 2 / 5)) := by
  have hsq2 : sinv ^ 2 ≤ U0' ^ 2 := pow_le_pow_left₀ (hL_nn.trans hL_le_sin) hsin_le_U 2
  have hsq4 : L0 ^ 4 ≤ sinv ^ 4 := pow_le_pow_left₀ hL_nn hL_le_sin 4
  have hpos_lb : 17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4 ≤
      3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5 := by
    have hdiff : 17 / 5 - (3 + 2 / 5 : ℝ) = 0 := by norm_num
    nlinarith
  have hy3_nn : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have hw_lb : (1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4) ≤
      (1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv_lb hy3_nn)
  have hw_ub : (1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2 ≤
      (1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv_ub hy3_nn)
  have hw_nn : 0 ≤ (1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4) := by
    have h1y : 0 ≤ 1 - y := by linarith
    have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
    have hy4_nn : 0 ≤ y ^ 4 := pow_nonneg hy0 4
    positivity
  have hsinc_nn : 0 ≤ sincv := (mul_nonneg (by norm_num) hs0_nn).trans hs0_sinc
  have hs0_sq : ((31415 / 31416 : ℝ) * S0) ^ 2 ≤ sincv ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hs0_nn) hs0_sinc 2
  have hu0_sq : sincv ^ 2 ≤ ((31416 / 31415 : ℝ) * U0) ^ 2 :=
    pow_le_pow_left₀ hsinc_nn hsinc_u0 2
  have hterm1 : ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4)) *
        ((31415 / 31416 : ℝ) * S0) ^ 2 * (17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) ≤
      ((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 *
        (3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5) :=
    mul_le_mul (mul_le_mul hw_lb hs0_sq (sq_nonneg _) (hw_nn.trans hw_lb)) hpos_lb hpos_nn
      (mul_nonneg (hw_nn.trans hw_lb) (sq_nonneg _))
  have hterm2 : ((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 ≤
      ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)) *
        ((31416 / 31415 : ℝ) * U0) ^ 2 :=
    mul_le_mul hw_ub hu0_sq (sq_nonneg _) ((hw_nn.trans hw_lb).trans hw_ub)
  have hmain :
      ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4)) *
          ((31415 / 31416 : ℝ) * S0) ^ 2 * (17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4) -
        (2 / 5) *
          ((1 - y) + y ^ 3 * (1 + 2 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4 + 14 * y ^ 5)) *
          ((31416 / 31415 : ℝ) * U0) ^ 2 ≤
      ((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 *
        ((3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5) - 2 / 5) := by
    have heq :
        ((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 *
            ((3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5) - 2 / 5) =
          ((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2 *
              (3 - 10 * sinv ^ 2 + 8 * sinv ^ 4 + 2 / 5) -
            (2 / 5) * (((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * sincv ^ 2) := by
      ring
    rw [heq]
    nlinarith
  exact mul_le_mul_of_nonneg_left hmain zero_le_two

private lemma gTauHat_one_one_integrand_ge {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    polyEvalR polyOneOneList y ≤
      2 * (gTau 1 y * Real.cos (2 * π * y)) +
        2 * (gTau 1 (1 - y) * Real.cos (2 * π * (1 - y))) := by
  have hy_ne : y ≠ 0 := hy.1.ne'
  have hy1_ne : 1 - y ≠ 0 := (by linarith [hy.2] : 0 < 1 - y).ne'
  rw [gTauHat_one_one_integrand hy_ne ⟨hy.1.le, by linarith [hy.2]⟩,
    gTauHat_one_one_integrand hy1_ne ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  have hsinc_symm : Real.sinc (π * (1 - y)) ^ 2 =
      (y / (1 - y)) ^ 2 * Real.sinc (π * y) ^ 2 := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hy1_ne),
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hy_ne),
      show π * (1 - y) = π - π * y by ring, Real.sin_pi_sub]
    field_simp [Real.pi_ne_zero, hy_ne, hy1_ne]
  rw [sub_sub_cancel, hsinc_symm, show π * (1 - y) = π - π * y by ring, Real.sin_pi_sub]
  let S0 : ℝ := 1 - (3.1416 : ℝ) ^ 2 / 6 * y ^ 2 + 0.763 * y ^ 4
  let U0 : ℝ :=
    1 - (3.1415 : ℝ) ^ 2 / 6 * y ^ 2 + (3.1416 : ℝ) ^ 4 / 120 * y ^ 4 - 0.184 * y ^ 6
  let L0 : ℝ := (3.1415 : ℝ) * y * S0
  let U0' : ℝ := (3.1416 : ℝ) * y * U0
  obtain ⟨hs0_nn, hs0_sinc, hL_le_sin⟩ := sinc_lower_half hy
  obtain ⟨_, hsinc_u0, hsin_le_U⟩ := sinc_upper_half hy
  obtain ⟨hinv_lb, hinv_ub⟩ := inv_one_sub_sq_bounds hy
  have hL_nn : 0 ≤ L0 := mul_nonneg (mul_nonneg (by norm_num) hy.1.le) hs0_nn
  have hpos_nn : 0 ≤ 17 / 5 - 10 * U0' ^ 2 + 8 * L0 ^ 4 :=
    quad_sinc_bounds_nonneg ⟨hy.1.le, hy.2⟩
  rw [show 2 * (1 - y) * Real.sinc (π * y) ^ 2 *
        (3 - 10 * Real.sin (π * y) ^ 2 + 8 * Real.sin (π * y) ^ 4) +
      2 * y * ((y / (1 - y)) ^ 2 * Real.sinc (π * y) ^ 2) *
        (3 - 10 * Real.sin (π * y) ^ 2 + 8 * Real.sin (π * y) ^ 4) =
    2 * (((1 - y) + y ^ 3 * (1 - y)⁻¹ ^ 2) * Real.sinc (π * y) ^ 2 *
      ((3 - 10 * Real.sin (π * y) ^ 2 + 8 * Real.sin (π * y) ^ 4 + 2 / 5) - 2 / 5)) by ring,
    polyOneOneList_expr y]
  exact gTauHat_one_one_combo_lb hs0_nn hs0_sinc hsinc_u0 hL_le_sin hsin_le_U hL_nn
    hy.1.le hy.2 hinv_lb hinv_ub hpos_nn


/-- **Corollary 1 (2d)**: `ĝ_1(1) > 0.8`. -/
theorem gTauHat_one_one_gt : 0.8 < gTauHat 1 1 := by
  rw [gTauHat_eq_two_mul_integral, ← intervalIntegral.integral_const_mul]
  simp only [mul_one]
  have hint_full :
      IntervalIntegrable (fun x : ℝ ↦ 2 * (gTau 1 x * Real.cos (2 * π * x))) volume 0 1 :=
    (((continuous_gTau 1).mul (Real.continuous_cos.comp (by fun_prop))).const_mul 2)
      |>.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num)))
    (hint_full.mono_set (uIcc_subset_uIcc_right (by norm_num)))]
  have hfold : ∫ x in (1 / 2 : ℝ)..1, 2 * (gTau 1 x * Real.cos (2 * π * x)) =
      ∫ y in (0 : ℝ)..(1 / 2), 2 * (gTau 1 (1 - y) * Real.cos (2 * π * (1 - y))) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ 2 * (gTau 1 x * Real.cos (2 * π * x))) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, sub_zero] at h; exact h.symm
  have hint_r :
      IntervalIntegrable (fun y : ℝ ↦ 2 * (gTau 1 (1 - y) * Real.cos (2 * π * (1 - y))))
        volume 0 (1 / 2) :=
    (((continuous_gTau 1).comp (continuous_const.sub continuous_id) |>.mul
      (Real.continuous_cos.comp (by fun_prop))).const_mul 2).intervalIntegrable 0 (1 / 2)
  rw [hfold, ← intervalIntegral.integral_add
    (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num))) hint_r]
  have hmono : ∫ y in (0 : ℝ)..(1 / 2), polyEvalR polyOneOneList y ≤
      ∫ y in (0 : ℝ)..(1 / 2),
        (2 * (gTau 1 y * Real.cos (2 * π * y)) +
          2 * (gTau 1 (1 - y) * Real.cos (2 * π * (1 - y)))) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      ((continuous_polyEvalR polyOneOneList).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
      (((hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num))).add hint_r).left.mono_set
        Ioo_subset_Ioc_self)
      measurableSet_Ioo fun y hy ↦ gTauHat_one_one_integrand_ge ⟨hy.1, hy.2.le⟩
  have hint_rat : ∫ y in (0 : ℝ)..(1 / 2), polyEvalR polyOneOneList y =
      ((polyEvalQ (polyAnti polyOneOneList) (1 / 2) -
        polyEvalQ (polyAnti polyOneOneList) 0 : ℚ) : ℝ) := by
    simpa using integral_polyList_rat polyOneOneList 0 (1 / 2)
  rw [hint_rat] at hmono
  have hq : ((4 / 5 : ℚ) : ℝ) <
      ((polyEvalQ (polyAnti polyOneOneList) (1 / 2) -
        polyEvalQ (polyAnti polyOneOneList) 0 : ℚ) : ℝ) := by
    exact_mod_cast polyOneOneList_integral_gt
  linarith

private def auxPsi (x : ℝ) : ℝ := (1 - x) * Real.sinc (π * x)
private def auxPhi (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, deriv auxPsi (x * u)

private lemma contDiff_auxPsi : ContDiff ℝ 2 auxPsi :=
  (contDiff_const.sub contDiff_id).mul ((contDiff_sinc 2).comp (contDiff_const.mul contDiff_id))

private lemma contDiff_deriv_auxPsi : ContDiff ℝ 1 (deriv auxPsi) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) auxPsi := by simpa using contDiff_auxPsi
  exact ((contDiff_succ_iff_deriv (n := 1)).mp h).2.2

private lemma continuous_deriv2_auxPsi : Continuous (deriv (deriv auxPsi)) :=
  contDiff_deriv_auxPsi.continuous_deriv le_rfl

private lemma mul_auxPhi_eq (x : ℝ) : x * auxPhi x = auxPsi x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp [auxPsi]
  · have hdiff : Differentiable ℝ auxPsi := contDiff_auxPsi.differentiable (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ auxPsi (x * u))
      (fun u _ ↦ (((hdiff (x * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul x)).congr_deriv
        (by ring) : HasDerivAt (fun t : ℝ ↦ auxPsi (x * t)) (x * deriv auxPsi (x * u)) u))
      ((((contDiff_auxPsi.continuous_deriv (by norm_num)).comp
        (continuous_const.mul continuous_id)).const_mul x).intervalIntegrable 0 1)
    dsimp only [auxPhi]
    rw [← intervalIntegral.integral_const_mul, hftc, mul_one, mul_zero]; simp [auxPsi]

private lemma hasDerivAt_auxPhi (x : ℝ) :
    HasDerivAt auxPhi (∫ u in (0 : ℝ)..1, u * deriv (deriv auxPsi) (x * u)) x := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(|x| + 1)) (b := |x| + 1)).exists_bound_of_continuousOn
    continuous_deriv2_auxPsi.continuousOn
  have hdiff2 : Differentiable ℝ (deriv auxPsi) := contDiff_deriv_auxPsi.differentiable one_ne_zero
  have hc1 : ∀ r : ℝ, Continuous fun u : ℝ ↦ deriv auxPsi (r * u) := fun r ↦
    (contDiff_auxPsi.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun u : ℝ ↦ u * deriv (deriv auxPsi) (x * u) :=
    continuous_id.mul (continuous_deriv2_auxPsi.comp (continuous_const.mul continuous_id))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r u ↦ deriv auxPsi (r * u)) (F' := fun r u ↦ u * deriv (deriv auxPsi) (r * u))
    (bound := fun _ ↦ |B|) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun r ↦ (hc1 r).aestronglyMeasurable)
    ((hc1 x).intervalIntegrable 0 1) hc2.aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · refine ae_of_all volume fun u hu r hr ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu; rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_abs : |r| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub r x]
    have hru : r * u ∈ Icc (-(|x| + 1)) (|x| + 1) :=
      abs_le.mp (by rw [abs_mul, abs_of_pos hu.1]; nlinarith [hu.1, hu.2, abs_nonneg r])
    have hb := hB (r * u) hru; rw [Real.norm_eq_abs] at hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hb.trans (le_abs_self B))
  · refine ae_of_all volume fun u _ r _ ↦ ?_
    have hd := (hdiff2 (r * u)).hasDerivAt.comp r (hasDerivAt_mul_const u)
    exact hd.congr_deriv (by ring)

private lemma continuous_auxPhi : Continuous auxPhi :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_auxPhi x).continuousAt

/-- **Corollary 1 (2b)**: `lim_{τ → ∞} ĝ_τ(0) = 1`. -/
theorem tendsto_gTauHat_zero_atTop : Tendsto (fun τ : ℝ ↦ gTauHat τ 0) atTop (𝓝 1) := by
  have hsi_lim : Tendsto (fun τ : ℝ ↦ (2 / π) * Real.sineIntegral (π * (2 * τ + 1)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun τ : ℝ ↦ π * (2 * τ + 1)) atTop atTop :=
      ((tendsto_id.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds).const_mul_atTop
        Real.pi_pos
    have h := (Real.tendsto_sineIntegral_atTop.comp harg).const_mul (2 / π)
    have hval : (2 / π) * (π / 2) = 1 := by field_simp [Real.pi_ne_zero]
    rwa [hval] at h
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((contDiff_auxPsi.continuous_deriv (by norm_num)).continuousOn)
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv2_auxPsi.continuousOn
  set C : ℝ := 2 * |M0| + |M2|
  let dPhi : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..1, u * deriv (deriv auxPsi) (x * u)
  have hdPhi_cont : Continuous dPhi :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_snd.mul (continuous_deriv2_auxPsi.comp (continuous_fst.mul continuous_snd))) 0 1
  have hnorm_unit : ∀ {f : ℝ → ℝ} {B : ℝ}, Continuous f → (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) →
      |∫ x in (0 : ℝ)..1, f x| ≤ B := fun {f B} hf hb ↦ by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hf.norm.intervalIntegrable 0 1) intervalIntegrable_const
      fun x hx ↦ by simpa [Real.norm_eq_abs] using hb x hx
  have hrem_lim : Tendsto (fun τ : ℝ ↦
      (2 / π) * ∫ x in (0 : ℝ)..1, auxPhi x * Real.sin (π * (2 * τ + 1) * x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨max 1 ((2 / π) * (C + 1) / ε), fun τ hτ ↦ ?_⟩
    set ω : ℝ := π * (2 * τ + 1)
    have hω_pos : 0 < ω := by
      have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ; dsimp [ω]; nlinarith [Real.pi_pos]
    have hdphi_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |dPhi x| ≤ |M2| := fun x hx ↦
      hnorm_unit (continuous_id.mul (continuous_deriv2_auxPsi.comp
        (continuous_const.mul continuous_id))) fun u hu ↦ by
        rw [abs_mul, abs_of_nonneg hu.1]
        have hb := hM2 (x * u) ⟨mul_nonneg hx.1 hu.1, by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
        rw [Real.norm_eq_abs] at hb
        exact (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self M2)) hu.1).trans
          (mul_le_of_le_one_left (abs_nonneg M2) hu.2)
    have hphi_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |auxPhi x| ≤ |M0| := fun x hx ↦
      hnorm_unit ((contDiff_auxPsi.continuous_deriv (by norm_num)).comp
        (continuous_const.mul continuous_id)) fun u hu ↦ by
        have hb := hM0 (x * u) ⟨mul_nonneg hx.1 hu.1, by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
        rw [Real.norm_eq_abs] at hb; exact hb.trans (le_abs_self M0)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := auxPhi) (v := fun x : ℝ ↦ -Real.cos (ω * x) / ω)
      (u' := dPhi) (v' := fun x : ℝ ↦ Real.sin (ω * x)) (fun x _ ↦ hasDerivAt_auxPhi x)
      (fun x _ ↦ (((Real.hasDerivAt_cos (ω * x)).comp x
        ((hasDerivAt_id x).const_mul ω)).neg.div_const ω).congr_deriv
        (by field_simp [hω_pos.ne']))
      (hdPhi_cont.intervalIntegrable 0 1)
      ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 1)
    have hint_bound : |∫ x in (0 : ℝ)..1, auxPhi x * Real.sin (ω * x)| ≤ C / ω := by
      rw [hibp]
      have hb_end : ∀ t ∈ Icc (0 : ℝ) 1, |auxPhi t * (-Real.cos (ω * t) / ω)| ≤ |M0| / ω :=
        fun t ht ↦ by
          rw [abs_mul, abs_div, abs_neg, abs_of_pos hω_pos]
          calc |auxPhi t| * (|Real.cos (ω * t)| / ω)
              ≤ |M0| * (1 / ω) := mul_le_mul (hphi_bdd t ht)
                (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω_pos.le) (by positivity)
                (abs_nonneg M0)
            _ = |M0| / ω := by ring
      have h3 : |∫ x in (0 : ℝ)..1, dPhi x * (-Real.cos (ω * x) / ω)| ≤ |M2| / ω :=
        hnorm_unit (hdPhi_cont.mul ((Real.continuous_cos.comp (by fun_prop)).neg.div_const ω))
          fun x hx ↦ by
            rw [abs_mul, abs_div, abs_neg, abs_of_pos hω_pos]
            calc |dPhi x| * (|Real.cos (ω * x)| / ω)
                ≤ |M2| * (1 / ω) := mul_le_mul (hdphi_bdd x hx)
                  (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω_pos.le) (by positivity)
                  (abs_nonneg M2)
              _ = |M2| / ω := by ring
      have h1 := hb_end 1 ⟨zero_le_one, le_rfl⟩; have h2 := hb_end 0 ⟨le_rfl, zero_le_one⟩
      have hsub1 := abs_sub (auxPhi 1 * (-Real.cos (ω * 1) / ω) -
        auxPhi 0 * (-Real.cos (ω * 0) / ω)) (∫ x in (0 : ℝ)..1, dPhi x * (-Real.cos (ω * x) / ω))
      have hsub2 := abs_sub (auxPhi 1 * (-Real.cos (ω * 1) / ω))
        (auxPhi 0 * (-Real.cos (ω * 0) / ω))
      linarith [show C / ω = |M0| / ω + |M0| / ω + |M2| / ω by dsimp [C]; ring]
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hω_gt : (2 / π) * (C + 1) / ε < ω := by
      have hN : (2 / π) * (C + 1) / ε ≤ τ := (le_max_right _ _).trans hτ
      dsimp [ω]; nlinarith [Real.pi_gt_three]
    calc (2 / π) * |∫ x in (0 : ℝ)..1, auxPhi x * Real.sin (ω * x)|
        ≤ (2 / π) * (C / ω) := by gcongr
      _ < (2 / π) * ((C + 1) / ω) := by gcongr; linarith
      _ < ε := by rw [div_lt_iff₀ hε] at hω_gt; rw [mul_div_assoc', div_lt_iff₀ hω_pos]; linarith
  have hsplit_eq : ∀ᶠ τ : ℝ in atTop,
      gTauHat τ 0 = (2 / π) * Real.sineIntegral (π * (2 * τ + 1)) +
        (2 / π) * ∫ x in (0 : ℝ)..1, auxPhi x * Real.sin (π * (2 * τ + 1) * x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [gTauHat_eq_two_mul_integral, ← intervalIntegral.integral_const_mul]
    have hphi_int : IntervalIntegrable (fun x : ℝ ↦ auxPhi x * Real.sin (π * (2 * τ + 1) * x))
        volume 0 1 :=
      (continuous_auxPhi.mul (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 1
    let fSinc : ℝ → ℝ := fun x ↦ (π * (2 * τ + 1)) * Real.sinc (π * (2 * τ + 1) * x)
    have hsin_div_int :
        IntervalIntegrable (fun x : ℝ ↦ Real.sin (π * (2 * τ + 1) * x) / x) volume 0 1 := by
      refine ((by unfold fSinc; fun_prop : Continuous fSinc).intervalIntegrable 0 1).congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      dsimp [fSinc]
      rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (by linarith)) hx0)]
      field_simp [hx0]
    rw [Real.sineIntegral_eq_integral_unit (π * (2 * τ + 1)), ← mul_add,
      ← intervalIntegral.integral_add hsin_div_int hphi_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hxmem
    have hx0 : x ≠ 0 := by simpa using hx
    rw [uIoc_of_le zero_le_one] at hxmem
    rw [gTau_eq_of_mem_Icc ⟨by linarith [hxmem.1], hxmem.2⟩, abs_of_pos hxmem.1]
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (by linarith)) hx0),
      (show auxPhi x = ((1 - x) * Real.sinc (π * x) - 1) / x by
        rw [eq_div_iff hx0, mul_comm]; exact mul_auxPhi_eq x)]
    field_simp [Real.pi_ne_zero, hx0]; ring
  simpa only [add_zero] using (hsi_lim.add hrem_lim).congr' (hsplit_eq.mono fun _ h ↦ h.symm)

/-- Along the diagonal `t = τ`, `lim_{τ → ∞} ĝ_τ(τ) = (1 + ĝ_0(0)) / 2`. -/
theorem tendsto_gTauHat_diag_atTop :
    Tendsto (fun τ : ℝ ↦ gTauHat τ τ) atTop (𝓝 ((1 + gTauHat 0 0) / 2)) := by
  rw [show (fun τ : ℝ ↦ gTauHat τ τ) = fun τ ↦ (gTauHat (2 * τ) 0 + gTauHat 0 0) / 2 from
    funext gTauHat_diag_eq]
  simpa using ((tendsto_gTauHat_zero_atTop.comp
    (tendsto_id.const_mul_atTop zero_lt_two)).add_const (gTauHat 0 0)).div_const 2

/-! ### 6. Corollary 1 (3): Second Derivative and Convexity of `(ĝ_τ)⁻¹` on `[-τ, τ]` -/

private lemma hasDerivAt_deriv_gTauHat (τ t : ℝ) :
    HasDerivAt (deriv (gTauHat τ))
      (-(Real.sinc (π * (t - τ))) ^ 2 - (Real.sinc (π * (t + τ))) ^ 2 +
        (Real.sinc (π * (t - τ - 1))) ^ 2 + (Real.sinc (π * (t + τ + 1))) ^ 2) t := by
  rw [show deriv (gTauHat τ) = fun s : ℝ ↦ kernelAtomDeriv (s + τ + 1) - kernelAtomDeriv (s + τ) +
      kernelAtomDeriv (s - τ - 1) - kernelAtomDeriv (s - τ) from
    funext fun s ↦ (hasDerivAt_gTauHat_fst τ s).deriv]
  have hd := (((hasDerivAt_kernelAtomDeriv (t + τ + 1)).comp t
      (((hasDerivAt_id' t).add_const τ).add_const 1)).sub
      ((hasDerivAt_kernelAtomDeriv (t + τ)).comp t ((hasDerivAt_id' t).add_const τ))).add
    (((hasDerivAt_kernelAtomDeriv (t - τ - 1)).comp t
      (((hasDerivAt_id' t).sub_const τ).sub_const 1)).sub
      ((hasDerivAt_kernelAtomDeriv (t - τ)).comp t ((hasDerivAt_id' t).sub_const τ)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]; ring
  · rw [show π * (t + τ + 1) = π + π * t + π * τ by ring,
      show π * (t - τ - 1) = -π + π * t - π * τ by ring]; ring

/-- **Corollary 1 (3)** (`\label{gk-2nd}`): explicit second derivative of `t ↦ ĝ_τ(t)`. -/
theorem deriv2_gTauHat (τ t : ℝ) :
    deriv (deriv (gTauHat τ)) t =
      -(Real.sinc (π * (t - τ))) ^ 2 - (Real.sinc (π * (t + τ))) ^ 2 +
        (Real.sinc (π * (t - τ - 1))) ^ 2 + (Real.sinc (π * (t + τ + 1))) ^ 2 :=
  (hasDerivAt_deriv_gTauHat τ t).deriv

private lemma sinc_sq_sub_one_le_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.sinc (π * (u - 1)) ^ 2 ≤ Real.sinc (π * u) ^ 2 := by
  rcases le_or_gt u 0 with hu0 | hupos
  · rcases eq_or_lt_of_le hu0 with rfl | huneg
    · simp
    · have hpiu : π * u ≠ 0 := mul_ne_zero Real.pi_ne_zero huneg.ne
      have hpiu1 : π * (u - 1) ≠ 0 := mul_ne_zero Real.pi_ne_zero (by linarith)
      rw [Real.sinc_of_ne_zero hpiu1, Real.sinc_of_ne_zero hpiu, div_pow, div_pow,
        show π * (u - 1) = π * u - π by ring, Real.sin_sub_pi, neg_sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hpiu)
        (by nlinarith [Real.pi_pos, mul_neg_of_pos_of_neg Real.pi_pos huneg])
  · have hpi1u_lt : π * (1 - u) < π := by nlinarith [Real.pi_pos]
    have hle : π * u ≤ π * (1 - u) := by nlinarith [Real.pi_pos]
    rw [show π * (u - 1) = -(π * (1 - u)) by ring, Real.sinc_neg]
    exact pow_le_pow_left₀
      (Real.sinc_nonneg_of_abs_le_pi
        (by rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]; exact hpi1u_lt.le))
      (Real.antitoneOn_sinc_Icc ⟨by positivity [Real.pi_pos], hle.trans hpi1u_lt.le⟩
        ⟨by nlinarith [Real.pi_pos], hpi1u_lt.le⟩ hle) 2

/-- On `[-τ - 1/2, τ + 1/2]`, `ĝ_τ''(t) ≤ 0`. -/
theorem deriv2_gTauHat_nonpos_of_mem_Icc {τ t : ℝ} (ht : t ∈ Icc (-τ - 1 / 2) (τ + 1 / 2)) :
    deriv (deriv (gTauHat τ)) t ≤ 0 := by
  rw [deriv2_gTauHat]
  have h1 := sinc_sq_sub_one_le_of_le_half (u := t - τ) (by linarith [ht.2])
  have h2 := sinc_sq_sub_one_le_of_le_half (u := -(t + τ)) (by linarith [ht.1])
  rw [show π * (-(t + τ) - 1) = -(π * (t + τ + 1)) by ring, Real.sinc_neg,
    mul_neg, Real.sinc_neg] at h2
  linarith

/-- **Corollary 1 (3)**: `t ↦ ĝ_τ(t)` is concave on `[-τ, τ]`. -/
theorem concaveOn_gTauHat (τ : ℝ) : ConcaveOn ℝ (Icc (-τ) τ) (gTauHat τ) := by
  have hdiff_f : Differentiable ℝ (gTauHat τ) :=
    fun t ↦ (hasDerivAt_gTauHat_fst τ t).differentiableAt
  have hdiff_d1 : Differentiable ℝ (deriv (gTauHat τ)) :=
    fun t ↦ (hasDerivAt_deriv_gTauHat τ t).differentiableAt
  have hanti : AntitoneOn (deriv (gTauHat τ)) (Icc (-τ) τ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (-τ) τ) hdiff_d1.continuous.continuousOn
      hdiff_d1.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht
        exact deriv2_gTauHat_nonpos_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨convex_Icc (-τ) τ, fun x hx y hy u v hu hv huv ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y u v
  · simpa only [add_comm, mul_comm] using this y hy x hx v u hv hu (by linarith) (not_le.mp hxy).le
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_add] at huv; subst huv; simp
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · simp only [add_zero] at huv; subst huv; simp
    · rcases eq_or_lt_of_le hxy with rfl | hxy
      · simp only [smul_eq_mul, ← add_mul, huv, one_mul, le_rfl]
      · set z : ℝ := u * x + v * y
        have hzx : z - x = v * (y - x) := by dsimp [z]; linear_combination x * huv
        have hyz : y - z = u * (y - x) := by dsimp [z]; linear_combination -y * huv
        have hxz : x < z := by rw [← sub_pos, hzx]; exact mul_pos hvpos (sub_pos.mpr hxy)
        have hzy : z < y := by rw [← sub_pos, hyz]; exact mul_pos hupos (sub_pos.mpr hxy)
        obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (gTauHat τ) (deriv (gTauHat τ)) hxz
          hdiff_f.continuous.continuousOn fun t _ ↦ (hdiff_f t).hasDerivAt
        obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (gTauHat τ) (deriv (gTauHat τ)) hzy
          hdiff_f.continuous.continuousOn fun t _ ↦ (hdiff_f t).hasDerivAt
        have hd : deriv (gTauHat τ) c2 ≤ deriv (gTauHat τ) c1 := hanti
          ⟨hx.1.trans hc1.1.le, hc1.2.le.trans (hzy.le.trans hy.2)⟩
          ⟨(hx.1.trans hxz.le).trans hc2.1.le, hc2.2.le.trans hy.2⟩ (hc1.2.trans hc2.1).le
        rw [hs1, hs2, div_le_div_iff₀ (sub_pos.mpr hzy) (sub_pos.mpr hxz), hzx, hyz] at hd
        have hyx : 0 < y - x := sub_pos.mpr hxy
        have hcancel : (gTauHat τ y - gTauHat τ z) * v ≤ (gTauHat τ z - gTauHat τ x) * u := by
          nlinarith
        simpa only [smul_eq_mul] using (by linear_combination hcancel + gTauHat τ z * huv :
          u * gTauHat τ x + v * gTauHat τ y ≤ gTauHat τ z)

/-- By concavity and evenness, `ĝ_τ(τ) ≤ ĝ_τ(t)` for all `t ∈ [-τ, τ]` (`τ ≥ 0`). -/
theorem gTauHat_ge_gTauHat_diag {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    gTauHat τ τ ≤ gTauHat τ t := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · obtain rfl : t = 0 := by linarith [ht.1, ht.2]
    exact le_rfl
  · let a : ℝ := (τ - t) / (2 * τ); let b : ℝ := (τ + t) / (2 * τ)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hτpos.ne']; ring
    have hconc := (concaveOn_gTauHat τ).2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (div_nonneg (by linarith [ht.2]) (by positivity))
      (div_nonneg (by linarith [ht.1]) (by positivity)) hab
    simp only [smul_eq_mul, gTauHat_neg] at hconc
    rw [show a * (-τ) + b * τ = t by dsimp [a, b]; field_simp [hτpos.ne']; ring] at hconc
    linarith [show a * gTauHat τ τ + b * gTauHat τ τ = gTauHat τ τ by
      linear_combination gTauHat τ τ * hab]

/-- Strict lower bound `0.65 < ĝ_τ(t)` on `[-τ, τ]` for all `τ ≥ 0`. -/
theorem gTauHat_pos_on_Icc {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    0.65 < gTauHat τ t := by
  linarith [strictMono_gTauHat_diag.monotone hτ, gTauHat_ge_gTauHat_diag hτ ht,
    gTauHat_zero_zero_gt]

/-- **Corollary 1 (3)**: `t ↦ (ĝ_τ(t))⁻¹` is convex on `[-τ, τ]` for all `τ ≥ 0`. -/
theorem convexOn_inv_gTauHat {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Icc (-τ) τ) (fun t : ℝ ↦ (gTauHat τ t)⁻¹) := by
  refine ⟨convex_Icc (-τ) τ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hgx : 0 < gTauHat τ x := by linarith [gTauHat_pos_on_Icc hτ hx]
  have hgy : 0 < gTauHat τ y := by linarith [gTauHat_pos_on_Icc hτ hy]
  have hconc : a * gTauHat τ x + b * gTauHat τ y ≤ gTauHat τ (a • x + b • y) := by
    simpa only [smul_eq_mul] using (concaveOn_gTauHat τ).2 hx hy ha hb hab
  have hcomb_pos : 0 < a * gTauHat τ x + b * gTauHat τ y := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simp only [zero_add] at hab; subst hab; simpa using hgy
    · nlinarith
  refine (inv_anti₀ hcomb_pos hconc).trans ?_
  rw [inv_le_iff_one_le_mul₀ hcomb_pos, smul_eq_mul, smul_eq_mul,
    show (a * (gTauHat τ x)⁻¹ + b * (gTauHat τ y)⁻¹) * (a * gTauHat τ x + b * gTauHat τ y) =
      1 + a * b * (gTauHat τ x - gTauHat τ y) ^ 2 / (gTauHat τ x * gTauHat τ y) by
        have hab1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
        field_simp [hgx.ne', hgy.ne']; linear_combination hab1 * (gTauHat τ x * gTauHat τ y)]
  have hsq : 0 ≤ a * b * (gTauHat τ x - gTauHat τ y) ^ 2 / (gTauHat τ x * gTauHat τ y) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hgx hgy).le
  linarith

end Papers.arxiv_2210_10029
