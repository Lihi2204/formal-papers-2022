module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.SpacelikeAxisGeometry
public import Papers.arxiv_2202_06131.SpacelikeTimelikeAxisCorollaries
public import Papers.arxiv_2202_06131.TimelikeSpacelikeAxisCosine
public import Papers.arxiv_2202_06131.TimelikeTimelikeAxis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Explicit Counterexamples to Curvature-Sign & Domain Discrepancies in `arXiv:2202.06131`

Formalizes compiling counterexamples on genuine rotational surfaces
(`rotSpacelikeAxisHyperbolicParam`, `rotTimelikeAxisParam`, `rotSpacelikeAxisCosineParam`)
documenting the statement discrepancies in `main.tex`:

1. **Section 3.2 (`main.tex` lines 297, 322, 344–361, 382–386)**: For `\eqref{p21}` in the
   spacelike regime `f'(r)² > 1`, `main.tex` writes `K = -f' f'' / (r (f'^2 - 1)^2)` instead of
   `+f' f'' / (r (f'^2 - 1)^2)` (`rotSpacelikeAxisHyperbolic_gaussCurv_spacelike`). Consequently,
   the closed-form `α = 1/4` profile
   `f(r) = (1/2)(r √(1 + m - r²) + (1 + m) arctan(r / √(1 + m - r²)))`
   (`m > -1`, `r ∈ (0, √(1 + m))`) produces `K = -1 / (m - r²)² < 0` rather than `K > 0`.
2. **Section 4.2 (`main.tex` lines 542, 546–573, 592–596)**: For `\eqref{p21}` in the
   timelike regime `f'(r)² < 1`, `main.tex` writes `K = -f' f'' / (r (1 - f'^2)^2)` instead of
   `+f' f'' / (r (1 - f'^2)^2)` (`rotSpacelikeAxisHyperbolic_gaussCurv_timelike`). Consequently,
   the closed-form `α = 1/4` profile
   `f(r) = (1/2)(r √(1 - m - r²) + (1 - m) arctan(r / √(1 - m - r²)))`
   (`m < 1`, `r ∈ (0, √(1 - m))`) produces `K = -1 / (m + r²)² < 0` rather than `K > 0`.
3. **Section 3.1, Corollary 3.3 (`main.tex` lines 244–248)**: `main.tex` line 247 writes
   `r ∈ (0, √(1 - m))` and `m < 1`, omitting the lower bound `r > √(-m)` from Theorem 3.2 when
   `m < 0`; on `(0, √(-m)]`, `rotTimelikeAxisParam f` is timelike (`r < √(-m)`) or degenerate
   (`r = √(-m)`), never spacelike.
4. **Section 4.1, Corollary 4.4 (`main.tex` lines 530–534)**: `main.tex` line 533 writes
   `r ∈ (0, √(1 + m))` and `m > -1`, contradicting Theorem 4.2 (`m > 0`, `r ∈ (0, √m)`): for
   `-1 < m ≤ 0` the surface is spacelike everywhere on `(0, √(1 + m))`, and for `m > 0` it is
   degenerate at `r = √m` and spacelike on `(√m, √(1 + m))`, so `(0, √(1 + m))` is never a
   timelike `K^{1/4}`-translator domain for any `m > -1`.
5. **Section 4.2, Corollary 4.9 (`main.tex` lines 640–643)**: `main.tex` line 642 restricts the
   parameter to `m ≤ 1`, whereas the same closed form is a genuine timelike `K^{1/4}`-translator
   on `(0, ∞)` for every `m > 1` as well (consistent with Theorem 4.8, line 630).

## Main declarations

- `erratumQuarterClosedForm`, `hasDerivAt_erratumQuarterClosedForm`
- `erratum1_spacelike_spacelikeAxis_quarter_neg_gaussCurv`, `erratum1_counterexample_m4_r1`,
  `erratum1_counterexample_m3_r1`
- `erratum2_timelike_spacelikeAxis_quarter_neg_gaussCurv`,
  `erratum2_counterexample_m_half_r_half`
- `erratum3_cor33_not_spacelike_le_sqrt_neg_m`, `erratum3_cor33_not_translator_full_domain`,
  `erratum3_counterexample_m_neg3_r1`
- `erratum4_cor44_nonpos_m_spacelike_everywhere`, `erratum4_cor44_pos_m_not_timelike_ge_sqrt_m`,
  `erratum4_cor44_not_translator_full_domain`, `erratum4_counterexample_m0_r_half`,
  `erratum4_counterexample_m1_r_six_fifths`
- `erratum5_cor49_gt_one_witness`
-/

@[expose] public section

namespace Papers.arxiv_2202_06131

private lemma gaussCurv_eq_of_normal_pm {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rcases h with hpos | hneg
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hpos]
    simp only [PseudoEuclidean.gaussCurv_def, hpos, hsff]
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hneg]
    simp only [PseudoEuclidean.gaussCurv_def, hneg, PseudoEuclidean.signedInner_neg_left,
      PseudoEuclidean.signedInner_neg_right, neg_neg, hsff, Matrix.det_neg, Fintype.card_fin]
    norm_num

/-! ### 1. Shared Arctangent Antiderivative and Calculus Lemmas -/

/-- Closed-form profile `(1/2) (r √(c - r²) + c arctan(r / √(c - r²)))` stated in `main.tex`
lines 384 (`c = 1 + m`) and 594 (`c = 1 - m`). -/
noncomputable def erratumQuarterClosedForm (c r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (c - r ^ 2) + c * Real.arctan (r / Real.sqrt (c - r ^ 2)))

theorem erratumQuarterClosedForm_def (c r : ℝ) :
    erratumQuarterClosedForm c r =
      (1 / 2) * (r * Real.sqrt (c - r ^ 2) + c * Real.arctan (r / Real.sqrt (c - r ^ 2))) := rfl

private lemma hasDerivAt_sq_local (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; exact sq t
  · simp only [id_eq]; ring

private lemma hasDerivAt_sqrt_sub_sq_local {c r : ℝ} (hc : 0 < c - r ^ 2) :
    HasDerivAt (fun t ↦ Real.sqrt (c - t ^ 2)) (-r / Real.sqrt (c - r ^ 2)) r := by
  have hs_ne : Real.sqrt (c - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  convert ((hasDerivAt_sq_local r).const_sub c).sqrt (ne_of_gt hc) using 1
  field_simp [hs_ne]

/-- Whenever `c - r² > 0`, `erratumQuarterClosedForm c` has derivative `√(c - r²)` at `r`. -/
theorem hasDerivAt_erratumQuarterClosedForm {c r : ℝ} (hc : 0 < c - r ^ 2) :
    HasDerivAt (erratumQuarterClosedForm c) (Real.sqrt (c - r ^ 2)) r := by
  have hs_pos : 0 < Real.sqrt (c - r ^ 2) := Real.sqrt_pos.mpr hc
  have hs_ne : Real.sqrt (c - r ^ 2) ≠ 0 := ne_of_gt hs_pos
  have hsq : Real.sqrt (c - r ^ 2) ^ 2 = c - r ^ 2 := Real.sq_sqrt (le_of_lt hc)
  have hu_ne : Real.sqrt (c - r ^ 2) ^ 2 + r ^ 2 ≠ 0 := by rw [hsq]; linarith [sq_nonneg r]
  have hterm1 : HasDerivAt (fun t ↦ t * Real.sqrt (c - t ^ 2))
      (1 * Real.sqrt (c - r ^ 2) + r * (-r / Real.sqrt (c - r ^ 2))) r :=
    (hasDerivAt_id r).fun_mul (hasDerivAt_sqrt_sub_sq_local hc)
  have hquot : HasDerivAt (fun t ↦ t / Real.sqrt (c - t ^ 2))
      (c / ((c - r ^ 2) * Real.sqrt (c - r ^ 2))) r := by
    have hd := (hasDerivAt_id r).div (hasDerivAt_sqrt_sub_sq_local hc) hs_ne
    have hval : (1 * Real.sqrt (c - r ^ 2) - r * (-r / Real.sqrt (c - r ^ 2))) /
        Real.sqrt (c - r ^ 2) ^ 2 = c / ((c - r ^ 2) * Real.sqrt (c - r ^ 2)) := by
      field_simp [hs_ne]; rw [hsq]; ring
    convert hd using 1
    · ext t; simp
    · simp only [id_eq]; exact hval.symm
  have hatan : HasDerivAt (fun t ↦ Real.arctan (t / Real.sqrt (c - t ^ 2)))
      (1 / Real.sqrt (c - r ^ 2)) r := by
    have hd := (Real.hasDerivAt_arctan (r / Real.sqrt (c - r ^ 2))).comp r hquot
    have hval : 1 / (1 + (r / Real.sqrt (c - r ^ 2)) ^ 2) *
        (c / ((c - r ^ 2) * Real.sqrt (c - r ^ 2))) = 1 / Real.sqrt (c - r ^ 2) := by
      have hc_ne : c ≠ 0 := by linarith [sq_nonneg r]
      field_simp [hs_ne, hu_ne, hc_ne]; rw [hsq]; ring
    convert hd using 1
    · ext t; rfl
    · exact hval.symm
  have hd := (hterm1.fun_add (hatan.const_mul c)).const_mul (1 / 2)
  have hval : (1 / 2 : ℝ) * ((1 * Real.sqrt (c - r ^ 2) + r * (-r / Real.sqrt (c - r ^ 2))) +
      c * (1 / Real.sqrt (c - r ^ 2))) = Real.sqrt (c - r ^ 2) := by
    field_simp [hs_ne]; rw [hsq]; ring
  convert hd using 1
  · ext t; rfl
  · exact hval.symm

/-! ### 2. Erratum 1 (`main.tex` Section 3.2, lines 297 & 382–386) -/

/-- **Erratum 1 (`main.tex` Section 3.2, lines 297 & 382–386)**: For `m > 0`, `s² = 1`, and
`r ∈ (0, √m) ⊂ (0, √(1 + m))` (where `f'(r)² = 1 + m - r² > 1`, so the surface is spacelike),
the profile `f(r) = c₀ + s * erratumQuarterClosedForm (1 + m) r` has strictly negative Gauss
curvature `K = -1 / (m - r²)² < 0` on `rotSpacelikeAxisHyperbolicParam`, so it cannot satisfy
`IsKAlphaTranslatorAt (1 / 4) v ...` for any speed `v` or unit normal `N`. -/
theorem erratum1_spacelike_spacelikeAxis_quarter_neg_gaussCurv {m c₀ s r θ : ℝ}
    (hs : s ^ 2 = 1) (hr_pos : 0 < r) (hm_gt : r ^ 2 < m) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * erratumQuarterClosedForm (1 + m) t
    let x : Fin 2 → ℝ := ![r, θ]
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = -1 / (m - r ^ 2) ^ 2 ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x < 0 ∧
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsKAlphaTranslatorAt (1 / 4) v (rotSpacelikeAxisHyperbolicParam f) N x := by
  intro f x
  have hc : 0 < 1 + m - r ^ 2 := by linarith
  have hsq : Real.sqrt (1 + m - r ^ 2) ^ 2 = 1 + m - r ^ 2 := Real.sq_sqrt (le_of_lt hc)
  have hs_ne : Real.sqrt (1 + m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hopen : IsOpen {t : ℝ | 0 < 1 + m - t ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hf_nhds : ∀ᶠ t in nhds r, DifferentiableAt ℝ f t := by
    filter_upwards [hopen.mem_nhds hc] with t ht
    exact (((hasDerivAt_erratumQuarterClosedForm ht).const_mul s).const_add c₀).differentiableAt
  have hf'_eq : deriv f =ᶠ[nhds r] fun t ↦ s * Real.sqrt (1 + m - t ^ 2) := by
    filter_upwards [hopen.mem_nhds hc] with t ht
    exact (((hasDerivAt_erratumQuarterClosedForm ht).const_mul s).const_add c₀).deriv
  have hf2_at : HasDerivAt (deriv f) (s * (-r / Real.sqrt (1 + m - r ^ 2))) r :=
    ((hasDerivAt_sqrt_sub_sq_local hc).const_mul s).congr_of_eventuallyEq hf'_eq
  have hdf : deriv f r = s * Real.sqrt (1 + m - r ^ 2) :=
    (((hasDerivAt_erratumQuarterClosedForm hc).const_mul s).const_add c₀).deriv
  have hddf : deriv (deriv f) r = s * (-r / Real.sqrt (1 + m - r ^ 2)) := hf2_at.deriv
  have hdf_sq : deriv f r ^ 2 = 1 + m - r ^ 2 := by rw [hdf, mul_pow, hs, one_mul, hsq]
  have hsp : 1 < deriv f r ^ 2 := by rw [hdf_sq]; linarith
  have hden_ne : m - r ^ 2 ≠ 0 := by linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = -1 / (m - r ^ 2) ^ 2 := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_spacelike (x := x) hf_nhds hf2_at.differentiableAt
      hr_ne hsp]
    change (deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) = _
    rw [hdf_sq, hdf, hddf]
    have hnum : (s * Real.sqrt (1 + m - r ^ 2)) * (s * (-r / Real.sqrt (1 + m - r ^ 2))) = -r := by
      calc (s * Real.sqrt (1 + m - r ^ 2)) * (s * (-r / Real.sqrt (1 + m - r ^ 2)))
          = s ^ 2 * (Real.sqrt (1 + m - r ^ 2) / Real.sqrt (1 + m - r ^ 2)) * (-r) := by ring
        _ = 1 * 1 * (-r) := by rw [hs, div_self hs_ne]
        _ = -r := by ring
    rw [hnum, show 1 + m - r ^ 2 - 1 = m - r ^ 2 by ring]
    field_simp [hr_ne, hden_ne]
  have hK_neg : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x < 0 := by
    rw [hK]; exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hden_ne)
  refine ⟨hK, hK_neg, fun v N ⟨_, hunit, hK_pos, _⟩ ↦ ?_⟩
  have huniq := (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg (x := x)
    hf_nhds.self_of_nhds hr_ne hunit).1 hsp
  rw [gaussCurv_eq_of_normal_pm huniq] at hK_pos
  linarith

/-- Concrete witness for Erratum 1 (`m = 4`, `r = 1`, `θ = 0`): `rotSpacelikeAxisHyperbolicParam f`
is genuinely spacelike (`f'(1)² = 4 > 1`), yet has `K = -1 / 9 < 0`. -/
theorem erratum1_counterexample_m4_r1 :
    let f : ℝ → ℝ := erratumQuarterClosedForm 5
    let x : Fin 2 → ℝ := ![1, 0]
    IsSpacelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = -1 / 9 ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x < 0 ∧
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsKAlphaTranslatorAt (1 / 4) v (rotSpacelikeAxisHyperbolicParam f) N x := by
  intro f x
  have hc : (0 : ℝ) < 5 - 1 ^ 2 := by norm_num
  have hsq : Real.sqrt (5 - 1 ^ 2) ^ 2 = 4 := by
    rw [Real.sq_sqrt (le_of_lt hc)]; norm_num
  have hdf : deriv f 1 = Real.sqrt (5 - 1 ^ 2) := (hasDerivAt_erratumQuarterClosedForm hc).deriv
  have hsp : IsSpacelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x := by
    refine (rotSpacelikeAxisHyperbolic_spacelike_iff (x := x)
      (hasDerivAt_erratumQuarterClosedForm hc).differentiableAt (by simp [x])).mpr ?_
    change 1 < deriv f 1 ^ 2
    rw [hdf, hsq]; norm_num
  have hgen := erratum1_spacelike_spacelikeAxis_quarter_neg_gaussCurv (m := 4) (c₀ := 0) (s := 1)
    (r := 1) (θ := 0) (by norm_num) (by norm_num) (by norm_num)
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * erratumQuarterClosedForm (1 + 4) t) = f := by
    ext t; dsimp [f]; norm_num
  rw [hfeq] at hgen
  obtain ⟨hK, hK_neg, hnot⟩ := hgen
  refine ⟨hsp, ?_, hK_neg, hnot⟩
  rw [hK]; norm_num

/-- Concrete witness for Erratum 1 (`m = 3`, `r = 1`, `θ = 0`): `rotSpacelikeAxisHyperbolicParam f`
is genuinely spacelike (`f'(1)² = 3 > 1`), yet has `K = -1 / 4 < 0`. -/
theorem erratum1_counterexample_m3_r1 :
    let f : ℝ → ℝ := erratumQuarterClosedForm 4
    let x : Fin 2 → ℝ := ![1, 0]
    IsSpacelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = -1 / 4 ∧
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsKAlphaTranslatorAt (1 / 4) v (rotSpacelikeAxisHyperbolicParam f) N x := by
  intro f x
  have hc : (0 : ℝ) < 4 - 1 ^ 2 := by norm_num
  have hsq : Real.sqrt (4 - 1 ^ 2) ^ 2 = 3 := by
    rw [Real.sq_sqrt (le_of_lt hc)]; norm_num
  have hdf : deriv f 1 = Real.sqrt (4 - 1 ^ 2) := (hasDerivAt_erratumQuarterClosedForm hc).deriv
  have hsp : IsSpacelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x := by
    refine (rotSpacelikeAxisHyperbolic_spacelike_iff (x := x)
      (hasDerivAt_erratumQuarterClosedForm hc).differentiableAt (by simp [x])).mpr ?_
    change 1 < deriv f 1 ^ 2
    rw [hdf, hsq]; norm_num
  have hgen := erratum1_spacelike_spacelikeAxis_quarter_neg_gaussCurv (m := 3) (c₀ := 0) (s := 1)
    (r := 1) (θ := 0) (by norm_num) (by norm_num) (by norm_num)
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * erratumQuarterClosedForm (1 + 3) t) = f := by
    ext t; dsimp [f]; norm_num
  rw [hfeq] at hgen
  obtain ⟨hK, _, hnot⟩ := hgen
  refine ⟨hsp, ?_, hnot⟩
  rw [hK]; norm_num

/-! ### 3. Erratum 2 (`main.tex` Section 4.2, lines 542 & 592–596) -/

/-- **Erratum 2 (`main.tex` Section 4.2, lines 542 & 592–596)**: For `m < 1`, `s² = 1`, and
`r ∈ (0, √(1 - m))` with `m + r² > 0` (so `f'(r)² = 1 - m - r² < 1`, hence the surface is
timelike), the profile `f(r) = c₀ + s * erratumQuarterClosedForm (1 - m) r` has strictly negative
Gauss curvature `K = -1 / (m + r²)² < 0` on `rotSpacelikeAxisHyperbolicParam`, so it cannot satisfy
`IsKAlphaTranslatorAt (1 / 4) v ...` for any speed `v` or unit normal `N`. -/
theorem erratum2_timelike_spacelikeAxis_quarter_neg_gaussCurv {m c₀ s r θ : ℝ}
    (hs : s ^ 2 = 1) (hr_pos : 0 < r) (hr_lt : r ^ 2 < 1 - m) (hm_pos : 0 < m + r ^ 2) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * erratumQuarterClosedForm (1 - m) t
    let x : Fin 2 → ℝ := ![r, θ]
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x = -1 / (m + r ^ 2) ^ 2 ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x < 0 ∧
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsKAlphaTranslatorAt (1 / 4) v (rotSpacelikeAxisHyperbolicParam f) N x := by
  intro f x
  have hc : 0 < 1 - m - r ^ 2 := sub_pos.mpr hr_lt
  have hsq : Real.sqrt (1 - m - r ^ 2) ^ 2 = 1 - m - r ^ 2 := Real.sq_sqrt (le_of_lt hc)
  have hs_ne : Real.sqrt (1 - m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hopen : IsOpen {t : ℝ | 0 < 1 - m - t ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hf_nhds : ∀ᶠ t in nhds r, DifferentiableAt ℝ f t := by
    filter_upwards [hopen.mem_nhds hc] with t ht
    exact (((hasDerivAt_erratumQuarterClosedForm ht).const_mul s).const_add c₀).differentiableAt
  have hf'_eq : deriv f =ᶠ[nhds r] fun t ↦ s * Real.sqrt (1 - m - t ^ 2) := by
    filter_upwards [hopen.mem_nhds hc] with t ht
    exact (((hasDerivAt_erratumQuarterClosedForm ht).const_mul s).const_add c₀).deriv
  have hf2_at : HasDerivAt (deriv f) (s * (-r / Real.sqrt (1 - m - r ^ 2))) r :=
    ((hasDerivAt_sqrt_sub_sq_local hc).const_mul s).congr_of_eventuallyEq hf'_eq
  have hdf : deriv f r = s * Real.sqrt (1 - m - r ^ 2) :=
    (((hasDerivAt_erratumQuarterClosedForm hc).const_mul s).const_add c₀).deriv
  have hddf : deriv (deriv f) r = s * (-r / Real.sqrt (1 - m - r ^ 2)) := hf2_at.deriv
  have hdf_sq : deriv f r ^ 2 = 1 - m - r ^ 2 := by rw [hdf, mul_pow, hs, one_mul, hsq]
  have htm : deriv f r ^ 2 < 1 := by rw [hdf_sq]; linarith
  have hden_ne : m + r ^ 2 ≠ 0 := ne_of_gt hm_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x = -1 / (m + r ^ 2) ^ 2 := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_timelike (x := x) hf_nhds hf2_at.differentiableAt
      hr_ne htm]
    change (deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) = _
    rw [hdf_sq, hdf, hddf]
    have hnum : (s * Real.sqrt (1 - m - r ^ 2)) * (s * (-r / Real.sqrt (1 - m - r ^ 2))) = -r := by
      calc (s * Real.sqrt (1 - m - r ^ 2)) * (s * (-r / Real.sqrt (1 - m - r ^ 2)))
          = s ^ 2 * (Real.sqrt (1 - m - r ^ 2) / Real.sqrt (1 - m - r ^ 2)) * (-r) := by ring
        _ = 1 * 1 * (-r) := by rw [hs, div_self hs_ne]
        _ = -r := by ring
    rw [hnum, show 1 - (1 - m - r ^ 2) = m + r ^ 2 by ring]
    field_simp [hr_ne, hden_ne]
  have hK_neg : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x < 0 := by
    rw [hK]; exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hden_ne)
  refine ⟨hK, hK_neg, fun v N ⟨_, hunit, hK_pos, _⟩ ↦ ?_⟩
  have huniq := (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg (x := x)
    hf_nhds.self_of_nhds hr_ne hunit).2 htm
  rw [gaussCurv_eq_of_normal_pm huniq] at hK_pos
  linarith

/-- Concrete witness for Erratum 2 (`m = 1/2`, `r = 1/2`, `θ = 0`):
`rotSpacelikeAxisHyperbolicParam f` is genuinely timelike (`f'(1/2)² = 1/4 < 1`), yet has
`K = -16 / 9 < 0`. -/
theorem erratum2_counterexample_m_half_r_half :
    let f : ℝ → ℝ := erratumQuarterClosedForm (1 / 2)
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    IsTimelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x = -16 / 9 ∧
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x < 0 ∧
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsKAlphaTranslatorAt (1 / 4) v (rotSpacelikeAxisHyperbolicParam f) N x := by
  intro f x
  have hc : (0 : ℝ) < 1 / 2 - (1 / 2) ^ 2 := by norm_num
  have hsq : Real.sqrt (1 / 2 - (1 / 2) ^ 2) ^ 2 = 1 / 4 := by
    rw [Real.sq_sqrt (le_of_lt hc)]; norm_num
  have hdf : deriv f (1 / 2) = Real.sqrt (1 / 2 - (1 / 2) ^ 2) :=
    (hasDerivAt_erratumQuarterClosedForm hc).deriv
  have htm : IsTimelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x := by
    refine (rotSpacelikeAxisHyperbolic_timelike_iff (x := x)
      (hasDerivAt_erratumQuarterClosedForm hc).differentiableAt (by simp [x])).mpr ?_
    change deriv f (1 / 2) ^ 2 < 1
    rw [hdf, hsq]; norm_num
  have hgen := erratum2_timelike_spacelikeAxis_quarter_neg_gaussCurv (m := 1 / 2) (c₀ := 0) (s := 1)
    (r := 1 / 2) (θ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * erratumQuarterClosedForm (1 - 1 / 2) t) = f := by
    ext t; dsimp [f]; norm_num
  rw [hfeq] at hgen
  obtain ⟨hK, hK_neg, hnot⟩ := hgen
  refine ⟨htm, ?_, hK_neg, hnot⟩
  rw [hK]; norm_num

/-! ### 4. Erratum 3: Domain Discrepancy in Corollary 3.3 (`main.tex` lines 244–248) -/

private lemma timelikeAxisSpacelikeQuarterClosedForm_eq_erratum (m : ℝ) :
    timelikeAxisSpacelikeQuarterClosedForm m = erratumQuarterClosedForm (1 - m) := by
  ext r
  rw [timelikeAxisSpacelikeQuarterClosedForm_def, erratumQuarterClosedForm_def]
  ring

private lemma timelikeAxisTimelikeQuarterClosedForm_eq_erratum (m : ℝ) :
    timelikeAxisTimelikeQuarterClosedForm m = erratumQuarterClosedForm (1 + m) := by
  ext r
  rw [timelikeAxisTimelikeQuarterClosedForm_def, erratumQuarterClosedForm_def]

/-- **Erratum 3 (`main.tex` Corollary 3.3, lines 244–248)**: For `m < 0`, `s² = 1`, and any
`r ∈ (0, √(-m)] ⊂ (0, √(1 - m))`, the Corollary 3.3 generating curve
`f(t) = c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m t` satisfies `f'(r)² = 1 - m - r² ≥ 1`:
`rotTimelikeAxisParam f` is timelike for `r ∈ (0, √(-m))`, metric-degenerate at `r = √(-m)`, and
never spacelike on `(0, √(-m)]`. -/
theorem erratum3_cor33_not_spacelike_le_sqrt_neg_m {m c₀ s r θ : ℝ}
    (hm : m < 0) (hs : s ^ 2 = 1) (hr_pos : 0 < r) (hr_le : r ≤ Real.sqrt (-m)) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m t
    let x : Fin 2 → ℝ := ![r, θ]
    r ∈ Set.Ioo 0 (Real.sqrt (1 - m)) ∧
      (r < Real.sqrt (-m) → IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x) ∧
      (r = Real.sqrt (-m) →
        (PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x).det = 0) ∧
      ¬ IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x := by
  intro f x
  have hsq_lt : Real.sqrt (-m) < Real.sqrt (1 - m) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hr_mem : r ∈ Set.Ioo 0 (Real.sqrt (1 - m)) := ⟨hr_pos, lt_of_le_of_lt hr_le hsq_lt⟩
  have hr2_le : r ^ 2 ≤ -m := by
    calc r ^ 2 ≤ Real.sqrt (-m) ^ 2 := by nlinarith [Real.sqrt_nonneg (-m)]
      _ = -m := Real.sq_sqrt (by linarith)
  have hc : 0 < 1 - m - r ^ 2 := by linarith
  have hf_at : HasDerivAt f (s * Real.sqrt (1 - m - r ^ 2)) r := by
    change HasDerivAt (fun t ↦ c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m t) _ r
    rw [timelikeAxisSpacelikeQuarterClosedForm_eq_erratum]
    exact ((hasDerivAt_erratumQuarterClosedForm hc).const_mul s).const_add c₀
  have hdf_sq : deriv f r ^ 2 = 1 - m - r ^ 2 := by
    rw [hf_at.deriv, mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt hc)]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  refine ⟨hr_mem, fun hr_lt ↦ ?_, fun hr_eq ↦ ?_, fun hsp ↦ ?_⟩
  · refine (rotTimelikeAxis_timelike_iff (x := x) hf_at.differentiableAt hr_ne).mpr ?_
    change 1 < deriv f r ^ 2
    have hr2_lt : r ^ 2 < -m := by
      calc r ^ 2 < Real.sqrt (-m) ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_lt)
        _ = -m := Real.sq_sqrt (by linarith)
    rw [hdf_sq]; linarith
  · rw [(rotTimelikeAxis_firstFundForm_det (x := x) hf_at.differentiableAt).2.2.2]
    change r ^ 2 * (1 - deriv f r ^ 2) = 0
    have hr2_eq : r ^ 2 = -m := by rw [hr_eq, Real.sq_sqrt (by linarith)]
    rw [hdf_sq, hr2_eq]; ring
  · have hlt1 : deriv f r ^ 2 < 1 :=
      (rotTimelikeAxis_spacelike_iff (x := x) hf_at.differentiableAt hr_ne).mp hsp
    linarith [hdf_sq, hr2_le]

/-- **Erratum 3 (global domain refutation for Corollary 3.3)**: For every `m < 0`, `s² = 1`, and
`θ₁ < θ₂`, the Corollary 3.3 generating curve `f` fails `IsSpacelikeKAlphaTranslatorOn (1 / 4)` on
the full un-repaired source domain `(0, √(1 - m)) × (θ₁, θ₂)` for every speed `v` and normal `N`. -/
theorem erratum3_cor33_not_translator_full_domain {m c₀ s θ₁ θ₂ : ℝ}
    (hm : m < 0) (hs : s ^ 2 = 1) (hθ : θ₁ < θ₂) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m t
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsSpacelikeKAlphaTranslatorOn (1 / 4) v (rotTimelikeAxisParam f) N
        (rectDom2 (Set.Ioo 0 (Real.sqrt (1 - m))) (Set.Ioo θ₁ θ₂)) := by
  intro f v N htrans
  let r : ℝ := Real.sqrt (-m)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  obtain ⟨hr_mem, _, _, hnot_sp⟩ := erratum3_cor33_not_spacelike_le_sqrt_neg_m (c₀ := c₀)
    (θ := (θ₁ + θ₂) / 2) hm hs hr_pos le_rfl
  exact hnot_sp (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr_mem, hθ₀⟩).1

/-- Concrete witness for Erratum 3 (`m = -3 < 1`, `r = 1 ∈ (0, 2) = (0, √(1 - (-3)))`, `θ = 0`):
`rotTimelikeAxisParam f` is timelike (`f'(1)² = 3 > 1`), not spacelike, so Corollary 3.3 fails on
`(0, √(1 - (-3))) × (-1, 1)`. -/
theorem erratum3_counterexample_m_neg3_r1 :
    let f : ℝ → ℝ := timelikeAxisSpacelikeQuarterClosedForm (-3)
    let x : Fin 2 → ℝ := ![1, 0]
    (1 : ℝ) ∈ Set.Ioo 0 (Real.sqrt (1 - (-3))) ∧
      IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ¬ IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
        ¬ IsSpacelikeKAlphaTranslatorOn (1 / 4) v (rotTimelikeAxisParam f) N
          (rectDom2 (Set.Ioo 0 (Real.sqrt (1 - (-3)))) (Set.Ioo (-1) 1)) := by
  intro f x
  have hlt_sq : (1 : ℝ) < Real.sqrt (-(-3 : ℝ)) := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hgen := erratum3_cor33_not_spacelike_le_sqrt_neg_m (m := -3) (c₀ := 0) (s := 1)
    (r := 1) (θ := 0) (by norm_num) (by norm_num) (by norm_num) (le_of_lt hlt_sq)
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * timelikeAxisSpacelikeQuarterClosedForm (-3) t) = f := by
    ext t; simp [f]
  rw [hfeq] at hgen
  have hdom := erratum3_cor33_not_translator_full_domain (m := -3) (c₀ := 0) (s := 1)
    (θ₁ := -1) (θ₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [hfeq] at hdom
  exact ⟨hgen.1, hgen.2.1 hlt_sq, hgen.2.2.2, hdom⟩

/-! ### 5. Erratum 4: Parameter & Domain Discrepancy in Corollary 4.4 (`main.tex` lines 530–534) -/

/-- **Erratum 4a (`main.tex` Corollary 4.4, `-1 < m ≤ 0`)**: For `-1 < m ≤ 0`, `s² = 1`, and every
`r ∈ (0, √(1 + m))`, the Corollary 4.4 generating curve
`f(t) = c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t` satisfies `f'(r)² = 1 + m - r² < 1`, so
`rotTimelikeAxisParam f` is spacelike everywhere on `(0, √(1 + m))` and never timelike. -/
theorem erratum4_cor44_nonpos_m_spacelike_everywhere {m c₀ s r θ : ℝ}
    (hm_gt : -1 < m) (hm_le : m ≤ 0) (hs : s ^ 2 = 1)
    (hr : r ∈ Set.Ioo 0 (Real.sqrt (1 + m))) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t
    let x : Fin 2 → ℝ := ![r, θ]
    IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ¬ IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x := by
  intro f x
  have hm1_pos : 0 < 1 + m := by linarith
  have hr2_lt : r ^ 2 < 1 + m := by
    calc r ^ 2 < Real.sqrt (1 + m) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos (Real.sqrt_pos.mpr hm1_pos)]; exact hr.2)
      _ = 1 + m := Real.sq_sqrt (le_of_lt hm1_pos)
  have hc : 0 < 1 + m - r ^ 2 := by linarith
  have hf_at : HasDerivAt f (s * Real.sqrt (1 + m - r ^ 2)) r := by
    change HasDerivAt (fun t ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t) _ r
    rw [timelikeAxisTimelikeQuarterClosedForm_eq_erratum]
    exact ((hasDerivAt_erratumQuarterClosedForm hc).const_mul s).const_add c₀
  have hdf_sq : deriv f r ^ 2 = 1 + m - r ^ 2 := by
    rw [hf_at.deriv, mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt hc)]
  have hr_ne : r ≠ 0 := ne_of_gt hr.1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hlt1 : deriv f r ^ 2 < 1 := by rw [hdf_sq]; linarith
  have hsp : IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x :=
    (rotTimelikeAxis_spacelike_iff (x := x) hf_at.differentiableAt hr_ne).mpr hlt1
  refine ⟨hsp, fun htm ↦ ?_⟩
  have hgt1 : 1 < deriv f r ^ 2 :=
    (rotTimelikeAxis_timelike_iff (x := x) hf_at.differentiableAt hr_ne).mp htm
  linarith

/-- **Erratum 4b (`main.tex` Corollary 4.4, `m > 0` on `[√m, √(1 + m))`)**: For `m > 0`, `s² = 1`,
and `r ∈ [√m, √(1 + m))`, the Corollary 4.4 generating curve
`f(t) = c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t` is metric-degenerate at `r = √m`,
spacelike for `r ∈ (√m, √(1 + m))`, and never timelike on `[√m, √(1 + m))`. -/
theorem erratum4_cor44_pos_m_not_timelike_ge_sqrt_m {m c₀ s r θ : ℝ}
    (hm : 0 < m) (hs : s ^ 2 = 1) (hr_ge : Real.sqrt m ≤ r) (hr_lt : r < Real.sqrt (1 + m)) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t
    let x : Fin 2 → ℝ := ![r, θ]
    r ∈ Set.Ioo 0 (Real.sqrt (1 + m)) ∧
      (r = Real.sqrt m →
        (PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x).det = 0) ∧
      (Real.sqrt m < r → IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x) ∧
      ¬ IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x := by
  intro f x
  have hsqm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hr_pos : 0 < r := lt_of_lt_of_le hsqm_pos hr_ge
  have hm1_pos : 0 < 1 + m := by linarith
  have hr2_lt : r ^ 2 < 1 + m := by
    calc r ^ 2 < Real.sqrt (1 + m) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hr_pos, abs_of_pos (Real.sqrt_pos.mpr hm1_pos)]; exact hr_lt)
      _ = 1 + m := Real.sq_sqrt (le_of_lt hm1_pos)
  have hr2_ge : m ≤ r ^ 2 := by
    calc m = Real.sqrt m ^ 2 := (Real.sq_sqrt (le_of_lt hm)).symm
      _ ≤ r ^ 2 := by nlinarith [hsqm_pos, hr_ge]
  have hc : 0 < 1 + m - r ^ 2 := by linarith
  have hf_at : HasDerivAt f (s * Real.sqrt (1 + m - r ^ 2)) r := by
    change HasDerivAt (fun t ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t) _ r
    rw [timelikeAxisTimelikeQuarterClosedForm_eq_erratum]
    exact ((hasDerivAt_erratumQuarterClosedForm hc).const_mul s).const_add c₀
  have hdf_sq : deriv f r ^ 2 = 1 + m - r ^ 2 := by
    rw [hf_at.deriv, mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt hc)]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  refine ⟨⟨hr_pos, hr_lt⟩, fun hr_eq ↦ ?_, fun hr_gt ↦ ?_, fun htm ↦ ?_⟩
  · rw [(rotTimelikeAxis_firstFundForm_det (x := x) hf_at.differentiableAt).2.2.2]
    change r ^ 2 * (1 - deriv f r ^ 2) = 0
    have hr2_eq : r ^ 2 = m := by rw [hr_eq, Real.sq_sqrt (le_of_lt hm)]
    rw [hdf_sq, hr2_eq]; ring
  · refine (rotTimelikeAxis_spacelike_iff (x := x) hf_at.differentiableAt hr_ne).mpr ?_
    change deriv f r ^ 2 < 1
    have hr2_gt : m < r ^ 2 := by
      calc m = Real.sqrt m ^ 2 := (Real.sq_sqrt (le_of_lt hm)).symm
        _ < r ^ 2 := by nlinarith [hsqm_pos, hr_gt]
    rw [hdf_sq]; linarith
  · have hgt1 : 1 < deriv f r ^ 2 :=
      (rotTimelikeAxis_timelike_iff (x := x) hf_at.differentiableAt hr_ne).mp htm
    linarith [hdf_sq, hr2_ge]

/-- **Erratum 4 (universal refutation of Corollary 4.4's un-repaired domain `(0, √(1 + m))`)**:
For **every** `m > -1`, `s² = 1`, and `θ₁ < θ₂`,
`f(t) = c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t` is **never** a timelike
`K^{1/4}`-translator on the full `main.tex:533` domain `(0, √(1 + m)) × (θ₁, θ₂)` for any speed
`v` and normal `N`. -/
theorem erratum4_cor44_not_translator_full_domain {m c₀ s θ₁ θ₂ : ℝ}
    (hm : -1 < m) (hs : s ^ 2 = 1) (hθ : θ₁ < θ₂) :
    let f : ℝ → ℝ := fun t ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m t
    ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsTimelikeKAlphaTranslatorOn (1 / 4) v (rotTimelikeAxisParam f) N
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 (Real.sqrt (1 + m)) ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  intro f v N htrans
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  rcases le_or_gt m 0 with hm_le | hm_pos
  · have hb_pos : 0 < Real.sqrt (1 + m) := Real.sqrt_pos.mpr (by linarith)
    have hr_mem : Real.sqrt (1 + m) / 2 ∈ Set.Ioo 0 (Real.sqrt (1 + m)) :=
      ⟨by linarith, by linarith⟩
    exact (erratum4_cor44_nonpos_m_spacelike_everywhere (c₀ := c₀) (θ := (θ₁ + θ₂) / 2)
      hm hm_le hs hr_mem).2 (htrans ![Real.sqrt (1 + m) / 2, (θ₁ + θ₂) / 2] ⟨hr_mem, hθ₀⟩).1
  · have hr_lt : Real.sqrt m < Real.sqrt (1 + m) :=
      Real.sqrt_lt_sqrt (le_of_lt hm_pos) (by linarith)
    obtain ⟨hr_mem, _, _, hnot_tm⟩ := erratum4_cor44_pos_m_not_timelike_ge_sqrt_m
      (c₀ := c₀) (θ := (θ₁ + θ₂) / 2) hm_pos hs le_rfl hr_lt
    exact hnot_tm (htrans ![Real.sqrt m, (θ₁ + θ₂) / 2] ⟨hr_mem, hθ₀⟩).1

/-- Concrete witness for Erratum 4a (`m = 0 > -1`, `r = 1/2 ∈ (0, √(1 + 0))`, `θ = 0`):
`rotTimelikeAxisParam f` is spacelike (`f'(1/2)² = 3/4 < 1`), not timelike. -/
theorem erratum4_counterexample_m0_r_half :
    let f : ℝ → ℝ := timelikeAxisTimelikeQuarterClosedForm 0
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.sqrt (1 + 0)) ∧
      IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ¬ IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
        ¬ IsTimelikeKAlphaTranslatorOn (1 / 4) v (rotTimelikeAxisParam f) N
          {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 (Real.sqrt (1 + 0)) ∧ x 1 ∈ Set.Ioo (-1) 1} := by
  intro f x
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.sqrt (1 + 0)) := by
    rw [add_zero, Real.sqrt_one]; constructor <;> norm_num
  have hgen := erratum4_cor44_nonpos_m_spacelike_everywhere (m := 0) (c₀ := 0) (s := 1)
    (r := 1 / 2) (θ := 0) (by norm_num) le_rfl (by norm_num) hmem
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * timelikeAxisTimelikeQuarterClosedForm 0 t) = f := by
    ext t; simp [f]
  rw [hfeq] at hgen
  have hdom := erratum4_cor44_not_translator_full_domain (m := 0) (c₀ := 0) (s := 1)
    (θ₁ := -1) (θ₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [hfeq] at hdom
  exact ⟨hmem, hgen.1, hgen.2, hdom⟩

/-- Concrete witness for Erratum 4b (`m = 1 > 0`, `r = 6/5 ∈ (√1, √(1 + 1))`, `θ = 0`):
`rotTimelikeAxisParam f` is spacelike (`f'(6/5)² = 14/25 < 1`), not timelike. -/
theorem erratum4_counterexample_m1_r_six_fifths :
    let f : ℝ → ℝ := timelikeAxisTimelikeQuarterClosedForm 1
    let x : Fin 2 → ℝ := ![6 / 5, 0]
    (6 / 5 : ℝ) ∈ Set.Ioo 0 (Real.sqrt (1 + 1)) ∧
      IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ¬ IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x ∧
      ∀ (v : Fin 3 → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
        ¬ IsTimelikeKAlphaTranslatorOn (1 / 4) v (rotTimelikeAxisParam f) N
          {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 (Real.sqrt (1 + 1)) ∧ x 1 ∈ Set.Ioo (-1) 1} := by
  intro f x
  have hgt_sq1 : Real.sqrt 1 < (6 / 5 : ℝ) := by rw [Real.sqrt_one]; norm_num
  have hlt_sq2 : (6 / 5 : ℝ) < Real.sqrt (1 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hgen := erratum4_cor44_pos_m_not_timelike_ge_sqrt_m (m := 1) (c₀ := 0) (s := 1)
    (r := 6 / 5) (θ := 0) zero_lt_one (by norm_num) (le_of_lt hgt_sq1) hlt_sq2
  have hfeq : (fun t ↦ (0 : ℝ) + 1 * timelikeAxisTimelikeQuarterClosedForm 1 t) = f := by
    ext t; simp [f]
  rw [hfeq] at hgen
  have hdom := erratum4_cor44_not_translator_full_domain (m := 1) (c₀ := 0) (s := 1)
    (θ₁ := -1) (θ₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [hfeq] at hdom
  exact ⟨hgen.1, hgen.2.2.1 hgt_sq1, hgen.2.2.2, hdom⟩

/-! ### 6. Erratum 5: Omitted `m > 1` Parameter Branch in Corollary 4.9 (`main.tex` line 642) -/

/-- Concrete witness (`m = 2 > 1`) demonstrating that `spacelikeAxisCosineQuarterClosedForm m`
defines a genuine timelike rotational `K^{1/4}`-translator parametrized by `\eqref{p22}` on
`(0, b)` for every `b > 0`, matching Theorem 4.8 (`main.tex` line 630) whereas Corollary 4.9
(`main.tex` line 642) writes `m ≤ 1`. -/
theorem erratum5_cor49_gt_one_witness (b : ℝ) :
    let f : ℝ → ℝ := spacelikeAxisCosineQuarterClosedForm 2
    IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisCosineParam f) (rotSpacelikeAxisCosineNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b} := by
  have ha : (if (2 : ℝ) < 1 then Real.sqrt (1 - 2) else 0) ≤ 0 := by
    rw [ite_eq_right (by norm_num)]
  have hgen := timelike_spacelikeAxis_cosine_quarter_all (m := 2) (c₀ := 0) (s := 1)
    (a := 0) (b := b) (by norm_num) ha
  have hfeq : (fun r ↦ (0 : ℝ) + 1 * spacelikeAxisCosineQuarterClosedForm 2 r) =
      spacelikeAxisCosineQuarterClosedForm 2 := by ext r; simp
  rwa [hfeq] at hgen

end Papers.arxiv_2202_06131
