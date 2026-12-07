module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v2), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes
public import Papers.arxiv_2205_01585.EulerApproximation
public import Papers.arxiv_2205_01585.SurfaceBasis
public import Papers.arxiv_2205_01585.SymmetricModes

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Mode Equilibria, Gravity Rescaling Symmetry, and Truncated Wave Run-up

Single-mode spectral truncation and complete $O(\epsilon^{-1})$ fixed-point classification, exact
self-interaction identities and proof of four distinct equilibria for mode $n = 2$, exact gravity
rescaling symmetry for the finite-mode spectral ODE system, and truncated Euler free-surface graph
and wall-avoidance properties, $O(\epsilon^2)$ volume conservation, and wave run-up for
Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v2`),
§3.1 and §3.2, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01585.spectralRhsB_oneMode`,
  `Papers.arxiv_2205_01585.spectralRhsA_oneMode`,
  `Papers.arxiv_2205_01585.oneMode_fixedPoint_iff`: single-mode spectral ODE and complete
  algebraic classification of equilibria.
- `Papers.arxiv_2205_01585.two_mul_tripleIntegralSecondDeriv_self_even`,
  `Papers.arxiv_2205_01585.tripleIntegralDeriv_self_even_eq_bdry`,
  `Papers.arxiv_2205_01585.interactionA_self_even_eq`,
  `Papers.arxiv_2205_01585.interactionA_2_2_2_neg`,
  `Papers.arxiv_2205_01585.tripleIntegral0_self_even_eq`,
  `Papers.arxiv_2205_01585.tripleIntegral0_2_2_2_eq`,
  `Papers.arxiv_2205_01585.interactionB_2_2_2_neg`,
  `Papers.arxiv_2205_01585.exists_four_oneMode_fixedPoints_mode2`: closed-form self-interaction
  formulas, sign proofs for mode $n = 2$, and existence of four distinct fixed points.
- `Papers.arxiv_2205_01585.interactionA_gravity_eq`,
  `Papers.arxiv_2205_01585.interactionB_gravity_eq`,
  `Papers.arxiv_2205_01585.spectralRhsB_gravity_rescaling`,
  `Papers.arxiv_2205_01585.spectralRhsA_gravity_rescaling`,
  `Papers.arxiv_2205_01585.spectralODE_gravity_rescaling`,
  `Papers.arxiv_2205_01585.gravity_rescaling_divide_V_disproof`: exact gravity rescaling
  symmetry and disproof of the text's `V / √g` rescaling remark.
- `Papers.arxiv_2205_01585.isWedgePotential_sum_normalMode`,
  `Papers.arxiv_2205_01585.truncatedEulerSurface`,
  `Papers.arxiv_2205_01585.truncatedEulerSurface_twoMode_pi`,
  `Papers.arxiv_2205_01585.truncatedEulerSurface_endpoints_mem_wedgeBoundary`,
  `Papers.arxiv_2205_01585.truncatedEulerSurface_approximate_volume_conservation`,
  `Papers.arxiv_2205_01585.waveRunup`,
  `Papers.arxiv_2205_01585.waveRunup_twoMode_pi`: finite-mode truncated Euler free surface,
  Proposition 2.5 properties, and inclined-wall wave run-up.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §3.1--§3.2 (,
  , lines 1540--1720, ,
  , lines 1720--2014).

## Formalization Notes

- `Beach-Model-1-May19-2022-Text.tex`, §3.1 (lines 1710--1712, `arXiv:2205.01585v2`): the text
  claims that solutions of `(3.2)`--`(3.5)` for general `g` are obtained by dividing `t` and `V`
  by `√g` ("i.e. the value of `g`"). While `b(t) = b₁(√g t) / √g`, `a(t) = a₁(√g t)` rescales
  the linearized (`ε = 0`) system, `gravity_rescaling_divide_V_disproof` proves that it fails the
  nonlinear spectral ODE whenever `g ≠ 1` and `ε ≠ 0`; the exact nonlinear symmetry leaves `V`
  (`b`) unchanged and multiplies `ψ` (`a`) by `√g` (`spectralODE_gravity_rescaling`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter MeasureTheory Set
open scoped Real Topology
open Real hiding pi
open intervalIntegral (integral_eq_sub_of_hasDerivAt)

private lemma hd_cos (a s : ℝ) : HasDerivAt (fun τ ↦ cos (a * τ)) (-a * sin (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cos (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sin (a s : ℝ) : HasDerivAt (fun τ ↦ sin (a * τ)) (a * cos (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sin (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_cosh (a s : ℝ) : HasDerivAt (fun τ ↦ cosh (a * τ)) (a * sinh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cosh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sinh (a s : ℝ) : HasDerivAt (fun τ ↦ sinh (a * τ)) (a * cosh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sinh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma even_ge_two_eq {m : ℕ} (hm : 2 ≤ m) (hev : Even m) : ∃ j : ℕ, m = 2 * j + 2 := by
  obtain ⟨k, rfl⟩ := hev; exact ⟨k - 1, by omega⟩

private lemma ci_int {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume (-1 : ℝ) 1 := hf.intervalIntegrable _ _

private lemma int_add_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (-1 : ℝ)..1, f t + g t) =
      (∫ t in (-1 : ℝ)..1, f t) + ∫ t in (-1 : ℝ)..1, g t :=
  intervalIntegral.integral_add (ci_int hf) (ci_int hg)

private lemma integral_B_scaling {B : ℝ} (hB : 0 < B) (F : ℝ → ℝ) :
    (∫ s in (-B)..B, F s) = B * ∫ t in (-1 : ℝ)..1, F (B * t) := by
  have hchg := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := (1 : ℝ))
    (f := F) (c := B) hB.ne'
  rw [mul_one, mul_neg_one, smul_eq_mul] at hchg; rw [hchg]; field_simp [hB.ne']

private lemma integral_cosh_mul (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cosh (a * t)) = 2 * sinh a / a := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ sinh (a * s) / a) (cosh (a * t)) t :=
    fun t _ ↦ ((hd_sinh a t).div_const a).congr_deriv (by field_simp [ha])
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  simp only [mul_one, mul_neg_one, sinh_neg]; ring

private lemma integral_cos_mul (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cos (a * t)) = 2 * sin a / a := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ sin (a * s) / a) (cos (a * t)) t :=
    fun t _ ↦ ((hd_sin a t).div_const a).congr_deriv (by field_simp [ha])
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  simp only [mul_one, mul_neg_one, sin_neg]; ring

private lemma integral_cosh_mul_cos (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cosh (a * t) * cos (b * t)) =
      2 * (a * sinh a * cos b + b * cosh a * sin b) / (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ (a * sinh (a * s) * cos (b * s) + b * cosh (a * s) * sin (b * s)) /
    (a ^ 2 + b ^ 2)
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (cosh (a * t) * cos (b * t)) t := fun t _ ↦ by
    have h := ((((hd_sinh a t).const_mul a).mul (hd_cos b t)).add
      (((hd_cosh a t).const_mul b).mul (hd_sin b t))).div_const (a ^ 2 + b ^ 2)
    refine h.congr_deriv ?_; field_simp [hab]; ring
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  dsimp [F]; simp only [mul_one, mul_neg_one, sinh_neg, cos_neg, cosh_neg, sin_neg]; ring

/-! ### One-mode truncation, fixed points, and mode `n = 2` equilibria -/

/-- Exact evaluation of `spectralRhsB` on the single-mode truncation `{n}`. -/
theorem spectralRhsB_oneMode (B g ε : ℝ) (b a : ℕ → ℝ) (n : ℕ) :
    spectralRhsB B g ε {n} b a n =
      a n + ε * (dispersionFreqSq B g n)⁻¹ * interactionA B g n n n * a n * b n := by
  simp [spectralRhsB_def]; ring

/-- Exact evaluation of `spectralRhsA` on the single-mode truncation `{n}`. -/
theorem spectralRhsA_oneMode (B g ε : ℝ) (b a : ℕ → ℝ) (n : ℕ) :
    spectralRhsA B g ε {n} b a n =
      -dispersionFreqSq B g n * b n + ε * interactionA B g n n n * b n ^ 2 -
        (ε / 2) * interactionB B g n n n * a n ^ 2 := by
  simp [spectralRhsA_def]; ring

/-- Complete classification of fixed points for the one-mode spectral ODE on `{n}` (`1 ≤ n`,
`ε ≠ 0`): trivial `(0, 0)`, pure-displacement `(ω_n² / (ε A), 0)`, and the two mixed `O(ε⁻¹)`
equilibria when `0 < A(n,n,n) * B(n,n,n)`. -/
theorem oneMode_fixedPoint_iff {B g ε : ℝ} (hB : 0 < B) (hg : 0 < g) (hε : ε ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (b a : ℕ → ℝ) :
    (spectralRhsB B g ε {n} b a n = 0 ∧ spectralRhsA B g ε {n} b a n = 0) ↔
      (b n = 0 ∧ a n = 0) ∨
      (interactionA B g n n n ≠ 0 ∧
        b n = dispersionFreqSq B g n / (ε * interactionA B g n n n) ∧ a n = 0) ∨
      (0 < interactionA B g n n n * interactionB B g n n n ∧
        b n = -(dispersionFreqSq B g n / (ε * interactionA B g n n n)) ∧
        (a n = 2 * dispersionFreqSq B g n /
            (|ε| * sqrt (interactionA B g n n n * interactionB B g n n n)) ∨
          a n = -(2 * dispersionFreqSq B g n /
            (|ε| * sqrt (interactionA B g n n n * interactionB B g n n n))))) := by
  rw [spectralRhsB_oneMode, spectralRhsA_oneMode]
  set ωSq := dispersionFreqSq B g n
  set A := interactionA B g n n n
  set Bcoef := interactionB B g n n n
  have hω : 0 < ωSq := dispersionFreqSq_pos hB hg hn
  constructor
  · rintro ⟨hb_eq, ha_eq⟩
    have hfact : a n * (1 + ε * ωSq⁻¹ * A * b n) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with ha0 | hfac0
    · rw [ha0] at ha_eq
      have hbf : b n * (-ωSq + ε * A * b n) = 0 := by linarith
      rcases mul_eq_zero.mp hbf with hb0 | hb1
      · exact .inl ⟨hb0, ha0⟩
      · have hA : A ≠ 0 := fun h ↦ by simp [h] at hb1; exact hω.ne' (by linarith)
        refine .inr (.inl ⟨hA, ?_, ha0⟩)
        field_simp [hε, hA]; linarith
    · have hA : A ≠ 0 := fun h ↦ by simp [h] at hfac0
      have hb_val : b n = -(ωSq / (ε * A)) := by
        have h1 : ε * A * b n = -ωSq := by
          have := congrArg (· * ωSq) hfac0
          field_simp [hω.ne'] at this; linarith
        field_simp [hε, hA]; linarith
      have ha_sq : ε ^ 2 * (A * Bcoef) * a n ^ 2 = 4 * ωSq ^ 2 := by
        rw [hb_val] at ha_eq
        have := congrArg (· * (2 * ε * A)) ha_eq
        field_simp [hε, hA] at this; linarith
      have ha_ne : a n ≠ 0 := fun h ↦ by
        rw [h, zero_pow two_ne_zero, mul_zero] at ha_sq
        nlinarith [sq_pos_of_pos hω]
      have hAB_pos : 0 < A * Bcoef := by
        by_contra hle; push Not at hle
        have : ε ^ 2 * (A * Bcoef) * a n ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hle)
            (sq_nonneg (a n))
        nlinarith [sq_pos_of_pos hω]
      refine .inr (.inr ⟨hAB_pos, hb_val, ?_⟩)
      have hs : (|ε| * sqrt (A * Bcoef)) ^ 2 = ε ^ 2 * (A * Bcoef) := by
        rw [mul_pow, sq_abs, sq_sqrt hAB_pos.le]
      have hdiff : (a n - 2 * ωSq / (|ε| * sqrt (A * Bcoef))) *
          (a n + 2 * ωSq / (|ε| * sqrt (A * Bcoef))) = 0 := by
        have hden : (|ε| * sqrt (A * Bcoef)) ^ 2 ≠ 0 := by
          rw [hs]; exact mul_ne_zero (pow_ne_zero 2 hε) hAB_pos.ne'
        rw [show (a n - 2 * ωSq / (|ε| * sqrt (A * Bcoef))) *
              (a n + 2 * ωSq / (|ε| * sqrt (A * Bcoef))) =
              a n ^ 2 - 4 * ωSq ^ 2 / (|ε| * sqrt (A * Bcoef)) ^ 2 by ring,
          hs, sub_eq_zero, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hε) hAB_pos.ne')]
        linarith
      rcases mul_eq_zero.mp hdiff with hm | hp
      · exact .inl (sub_eq_zero.mp hm)
      · exact .inr (eq_neg_of_add_eq_zero_left hp)
  · rintro (⟨hb0, ha0⟩ | ⟨hA, hb0, ha0⟩ | ⟨hAB, hb0, ha_cases⟩)
    · simp [hb0, ha0]
    · rw [hb0, ha0]; constructor <;> [ring; (field_simp [hε, hA]; ring)]
    · have hA : A ≠ 0 := left_ne_zero_of_mul hAB.ne'
      have hBcoef : Bcoef ≠ 0 := right_ne_zero_of_mul hAB.ne'
      have hs : (|ε| * sqrt (A * Bcoef)) ^ 2 = ε ^ 2 * (A * Bcoef) := by
        rw [mul_pow, sq_abs, sq_sqrt hAB.le]
      have ha_sq : a n ^ 2 = 4 * ωSq ^ 2 / (ε ^ 2 * (A * Bcoef)) := by
        rcases ha_cases with ha | ha <;> rw [ha]
        · rw [div_pow, hs]; ring
        · rw [neg_sq, div_pow, hs]; ring
      rw [hb0]; constructor
      · rcases ha_cases with ha | ha <;> rw [ha] <;>
          [(field_simp [hε, hA, hω.ne']; ring); (field_simp [hε, hA, hω.ne']; ring)]
      · rw [ha_sq]; field_simp [hε, hA, hBcoef, hAB.ne']; ring

/-- Exact FTC identity for even modes (`m ≥ 2`, `0 < B`):
`2 * tripleIntegralSecondDeriv B m m m = tripleIntegralDeriv B m m m`. -/
theorem two_mul_tripleIntegralSecondDeriv_self_even {B : ℝ} {m : ℕ} (hB : 0 < B)
    (hm : 2 ≤ m) (hev : Even m) :
    2 * tripleIntegralSecondDeriv B m m m = tripleIntegralDeriv B m m m := by
  obtain ⟨j, rfl⟩ := even_ge_two_eq hm hev
  set u := scaledWavenumber (2 * j + 2); set α := modeWavenumber B (2 * j + 2)
  set c₁ := cos u / cosh u; set C := (tildeC B (2 * j + 2))⁻¹
  have hc : cosh u ≠ 0 := (cosh_pos u).ne'
  have hk_bd : c₁ * sinh (α * B) + sin (α * B) = 0 := by
    rw [modeWavenumber_mul_self hB.ne', show c₁ * sinh u = cos u * tanh u by
        dsimp [c₁]; rw [tanh_eq_sinh_div_cosh]; ring,
      tanh_scaledWavenumber_even j]
    field_simp [cos_scaledWavenumber_ne_zero hm]; ring
  let k : ℝ → ℝ := fun s ↦ c₁ * sinh (α * s) + sin (α * s)
  let F : ℝ → ℝ := fun s ↦ C ^ 3 * α * (k s ^ 3 / 3 + 2 * (c₁ ^ 2 - 1) * k s)
  have hd : ∀ s ∈ uIcc (-B) B, HasDerivAt F
      (2 * deriv (deriv (surfaceMode B (2 * j + 2))) s * surfaceMode B (2 * j + 2) s *
        surfaceMode B (2 * j + 2) s -
      deriv (surfaceMode B (2 * j + 2)) s * deriv (surfaceMode B (2 * j + 2)) s *
        surfaceMode B (2 * j + 2) s) s := fun s _ ↦ by
    have hk' : HasDerivAt k (α * (c₁ * cosh (α * s) + cos (α * s))) s := by
      convert ((hd_sinh α s).const_mul c₁).add (hd_sin α s) using 1; ring
    have hF : HasDerivAt F (C ^ 3 * α ^ 2 * ((k s ^ 2 + 2 * (c₁ ^ 2 - 1)) *
        (c₁ * cosh (α * s) + cos (α * s)))) s := by
      convert (((hk'.pow 3).div_const 3).add (hk'.const_mul (2 * (c₁ ^ 2 - 1)))).const_mul
        (C ^ 3 * α) using 1
      simp only [Nat.add_one_sub_one]; ring
    refine hF.congr_deriv ?_
    rw [deriv_deriv_surfaceMode_even hB.ne' hm hev s, deriv_surfaceMode_even hB.ne' hm hev s,
      surfaceMode_of_even hB.ne' hm hev s, tildeXi_def, edgeFun_def]
    have hch2 := cosh_sq_sub_sinh_sq (α * s); have hcs2 := sin_sq_add_cos_sq (α * s)
    have hcore : (c₁ * sinh (α * s) + sin (α * s)) ^ 2 + 2 * (c₁ ^ 2 - 1) =
        2 * ((c₁ * cosh (α * s)) ^ 2 - cos (α * s) ^ 2) -
          (c₁ * sinh (α * s) - sin (α * s)) ^ 2 := by
      linear_combination -2 * c₁ ^ 2 * hch2 + 2 * hcs2
    change C ^ 3 * α ^ 2 * ((k s ^ 2 + 2 * (c₁ ^ 2 - 1)) * (c₁ * cosh (α * s) + cos (α * s))) =
      2 * (C * α ^ 2 * (cos u * (cosh (α * s) / cosh u) - cos (α * s))) *
        (C * (cos u * (cosh (α * s) / cosh u) + cos (α * s))) *
        (C * (cos u * (cosh (α * s) / cosh u) + cos (α * s))) -
      (C * α * (cos u * (sinh (α * s) / cosh u) - sin (α * s))) *
        (C * α * (cos u * (sinh (α * s) / cosh u) - sin (α * s))) *
        (C * (cos u * (cosh (α * s) / cosh u) + cos (α * s)))
    dsimp [k]; rw [hcore]; dsimp [c₁]; field_simp [hc]; ring
  have hc0 : Continuous (surfaceMode B (2 * j + 2)) :=
    (contDiff_surfaceMode (k := 0) B (2 * j + 2)).continuous
  have hc1 := cont_deriv_surfaceMode_even hB.ne' hm hev
  have hc2 := cont_deriv2_surfaceMode_even hB.ne' hm hev
  have hi2 : IntervalIntegrable
      (fun x ↦ 2 * deriv (deriv (surfaceMode B (2 * j + 2))) x *
        surfaceMode B (2 * j + 2) x * surfaceMode B (2 * j + 2) x) volume (-B) B :=
    (((continuous_const.mul hc2).mul hc0).mul hc0).intervalIntegrable (-B) B
  have hi1 : IntervalIntegrable
      (fun x ↦ deriv (surfaceMode B (2 * j + 2)) x *
        deriv (surfaceMode B (2 * j + 2)) x * surfaceMode B (2 * j + 2) x) volume (-B) B :=
    ((hc1.mul hc1).mul hc0).intervalIntegrable (-B) B
  have hint := integral_eq_sub_of_hasDerivAt hd (hi2.sub hi1)
  have hk_neg : k (-B) = 0 := by
    dsimp [k]; rw [mul_neg, sinh_neg, sin_neg]; linarith [hk_bd]
  have hFB : F B = 0 := by dsimp [F, k]; rw [hk_bd]; ring
  have hFneg : F (-B) = 0 := by dsimp [F]; rw [hk_neg]; ring
  rw [hFB, hFneg, sub_zero, intervalIntegral.integral_sub hi2 hi1,
    show (fun x ↦ 2 * deriv (deriv (surfaceMode B (2 * j + 2))) x * surfaceMode B (2 * j + 2) x *
        surfaceMode B (2 * j + 2) x) = fun x ↦ 2 * (deriv (deriv (surfaceMode B (2 * j + 2))) x *
        surfaceMode B (2 * j + 2) x * surfaceMode B (2 * j + 2) x) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, ← tripleIntegralSecondDeriv_def,
    ← tripleIntegralDeriv_def] at hint
  linarith

/-- Boundary evaluation of the self-derivative triple integral for even modes (`m ≥ 2`, `0 < B`):
`tripleIntegralDeriv B m m m = (4 / 5) * deriv (surfaceMode B m) B * surfaceMode B m B ^ 2`. -/
theorem tripleIntegralDeriv_self_even_eq_bdry {B : ℝ} {m : ℕ} (hB : 0 < B)
    (hm : 2 ≤ m) (hev : Even m) :
    tripleIntegralDeriv B m m m =
      (4 / 5 : ℝ) * deriv (surfaceMode B m) B * surfaceMode B m B ^ 2 := by
  have hc0 : Continuous (surfaceMode B m) := (contDiff_surfaceMode (k := 0) B m).continuous
  have hc1 := cont_deriv_surfaceMode_even hB.ne' hm hev
  have hc2 := cont_deriv2_surfaceMode_even hB.ne' hm hev
  have hi2 : IntervalIntegrable (fun s ↦ deriv (deriv (surfaceMode B m)) s *
      surfaceMode B m s ^ 2) volume (-B) B := (hc2.mul (hc0.pow 2)).intervalIntegrable (-B) B
  have hi1 : IntervalIntegrable (fun s ↦ 2 * (deriv (surfaceMode B m) s *
      deriv (surfaceMode B m) s * surfaceMode B m s)) volume (-B) B :=
    (((hc1.mul hc1).mul hc0).const_mul 2).intervalIntegrable (-B) B
  have hfd : ∀ s ∈ uIcc (-B) B,
      HasDerivAt (fun τ ↦ deriv (surfaceMode B m) τ * surfaceMode B m τ ^ 2)
        (deriv (deriv (surfaceMode B m)) s * surfaceMode B m s ^ 2 +
          2 * (deriv (surfaceMode B m) s * deriv (surfaceMode B m) s * surfaceMode B m s)) s :=
    fun s _ ↦ by
      refine ((hasDerivAt_deriv_surfaceMode_even hB.ne' hm hev s).mul
        ((hasDerivAt_surfaceMode_even hB.ne' hm hev s).pow 2)).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      rw [deriv_deriv_surfaceMode_even hB.ne' hm hev s, deriv_surfaceMode_even hB.ne' hm hev s]
      ring
  have hftc := integral_eq_sub_of_hasDerivAt hfd (hi2.add hi1)
  rw [intervalIntegral.integral_add hi2 hi1, intervalIntegral.integral_const_mul] at hftc
  have hneg_d : deriv (surfaceMode B m) (-B) = -deriv (surfaceMode B m) B := by
    rw [deriv_surfaceMode_even hB.ne' hm hev (-B), deriv_surfaceMode_even hB.ne' hm hev B,
      mul_neg, sinh_neg, sin_neg]; ring
  rw [hneg_d, surfaceMode_neg_of_even B hev B] at hftc
  have hrel := two_mul_tripleIntegralSecondDeriv_self_even hB hm hev
  rw [tripleIntegralSecondDeriv_def, tripleIntegralDeriv_def] at hrel
  rw [tripleIntegralDeriv_def]
  simp_rw [sq, mul_assoc] at hftc hrel ⊢
  linarith

/-- Exact closed-form formula for the self-interaction coefficient `A(2j+2, 2j+2, 2j+2)`. -/
theorem interactionA_self_even_eq {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (j : ℕ) :
    interactionA B g (2 * j + 2) (2 * j + 2) (2 * j + 2) =
      (-1 : ℝ) ^ (j + 1) * (2 / 5 : ℝ) * g⁻¹ * dispersionFreqSq B g (2 * j + 2) ^ 2 *
        (2 / B) ^ ((3 : ℝ) / 2) := by
  set m := 2 * j + 2
  have hm : 2 ≤ m := by omega
  have hev : Even m := ⟨j + 1, by dsimp [m]; omega⟩
  have hrel := two_mul_tripleIntegralSecondDeriv_self_even hB hm hev
  have hbd := tripleIntegralDeriv_self_even_eq_bdry hB hm hev
  have hdw := deriv_surfaceMode_right_wall hB hg m
  have hbm := (surfaceMode_even_at_boundary hB j).1
  have h3pow : ((-1 : ℝ) ^ (j + 1)) ^ 3 = (-1 : ℝ) ^ (j + 1) := by
    have hsq : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
      rw [← pow_add, show j + 1 + (j + 1) = 2 * (j + 1) by omega, pow_mul]; norm_num
    calc ((-1 : ℝ) ^ (j + 1)) ^ 3
        = ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1)) * (-1 : ℝ) ^ (j + 1) := by ring
      _ = (-1 : ℝ) ^ (j + 1) := by rw [hsq, one_mul]
  have hrpow : sqrt (2 / B) ^ 3 = (2 / B) ^ ((3 : ℝ) / 2) := by
    rw [show sqrt (2 / B) ^ 3 = (2 / B) * sqrt (2 / B) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt (by positivity)],
      sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / (2 : ℝ) by norm_num,
      rpow_add (by positivity), rpow_one]
  have hdiff : dispersionFreqSq B g m * tripleIntegralDeriv B m m m -
      dispersionFreqSq B g m * tripleIntegralSecondDeriv B m m m =
      (1 / 2 : ℝ) * dispersionFreqSq B g m * tripleIntegralDeriv B m m m := by
    rw [← hrel]; ring
  rw [interactionA_def, hdiff, hbd, hdw, hbm]
  calc (1 / 2 : ℝ) * dispersionFreqSq B g m *
        (4 / 5 * (g⁻¹ * dispersionFreqSq B g m * ((-1 : ℝ) ^ (j + 1) * sqrt (2 / B))) *
          ((-1 : ℝ) ^ (j + 1) * sqrt (2 / B)) ^ 2)
      = (2 / 5 : ℝ) * g⁻¹ * dispersionFreqSq B g m ^ 2 *
          (((-1 : ℝ) ^ (j + 1)) ^ 3 * sqrt (2 / B) ^ 3) := by ring
    _ = _ := by rw [h3pow, hrpow]; ring

/-- Negativity of `interactionA B g 2 2 2` for all `0 < B` and `0 < g`. -/
theorem interactionA_2_2_2_neg {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    interactionA B g 2 2 2 < 0 := by
  have h := interactionA_self_even_eq hB hg 0
  simp only [Nat.mul_zero, zero_add, pow_one, neg_mul, one_mul] at h
  rw [h]
  have hω : 0 < dispersionFreqSq B g 2 := dispersionFreqSq_pos hB hg (by omega)
  have hrp : 0 < (2 / B) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos (div_pos two_pos hB) _
  have : 0 < (2 / 5 : ℝ) * g⁻¹ * dispersionFreqSq B g 2 ^ 2 * (2 / B) ^ ((3 : ℝ) / 2) := by
    positivity
  linarith

/-- Exact closed-form evaluation of `tripleIntegral0 B (2*j+2) (2*j+2) (2*j+2)`:
`(-1)^(j+1) * (8 * √2) / (15 * √B * u_{2j+2}) * tanh(u_{2j+2})^3`. -/
theorem tripleIntegral0_self_even_eq {B : ℝ} (hB : 0 < B) (j : ℕ) :
    tripleIntegral0 B (2 * j + 2) (2 * j + 2) (2 * j + 2) =
      (-1 : ℝ) ^ (j + 1) * (8 * sqrt 2) /
        (15 * sqrt B * scaledWavenumber (2 * j + 2)) *
        tanh (scaledWavenumber (2 * j + 2)) ^ 3 := by
  set m := 2 * j + 2
  have hm : 2 ≤ m := by omega
  have hev : Even m := ⟨j + 1, by dsimp [m]; omega⟩
  set u := scaledWavenumber m; set c₁ := cos u / cosh u; set th := tanh u
  have hu_pos : 0 < u := scaledWavenumber_pos hm
  have hcos : cos u ≠ 0 := cos_scaledWavenumber_ne_zero hm
  have hch : cosh u ≠ 0 := (cosh_pos u).ne'
  have hsh : sinh u = th * cosh u := by
    dsimp [th]; rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch]
  have hsn : sin u = -th * cos u := by
    dsimp [th]
    rw [show tanh u = -(sin u / cos u) from tanh_scaledWavenumber_even j]
    field_simp [hcos]
  have hc_m : cosh u ^ 2 * (1 - th ^ 2) = 1 := by
    rw [show cosh u ^ 2 * (1 - th ^ 2) = cosh u ^ 2 - (th * cosh u) ^ 2 by ring, ← hsh]
    exact cosh_sq_sub_sinh_sq u
  have hc_p : cos u ^ 2 * (1 + th ^ 2) = 1 := by
    have h := sin_sq_add_cos_sq u; rw [hsn] at h; linear_combination h
  have hch_inv : (cosh u ^ 2)⁻¹ = 1 - th ^ 2 := (eq_inv_of_mul_eq_one_right hc_m).symm
  have hcos_inv : (cos u ^ 2)⁻¹ = 1 + th ^ 2 := (eq_inv_of_mul_eq_one_right hc_p).symm
  have i1 : (∫ t in (-1 : ℝ)..1, cosh (u * t) ^ 3) = 2 * (sinh u ^ 3 / 3 + sinh u) / u := by
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ (sinh (u * s) ^ 3 / 3 + sinh (u * s)) / u)
        (cosh (u * t) ^ 3) t := fun t _ ↦ by
      have h := (((hd_sinh u t).pow 3 |>.div_const 3).add (hd_sinh u t)).div_const u
      refine h.congr_deriv ?_; simp only [Nat.add_one_sub_one]
      field_simp [hu_pos.ne']
      rw [show sinh (u * t) ^ 2 = cosh (u * t) ^ 2 - 1 by linarith [cosh_sq_sub_sinh_sq (u * t)]]
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
    simp only [mul_one, mul_neg_one, sinh_neg]; ring
  have i2 : (∫ t in (-1 : ℝ)..1, cos (u * t) ^ 3) = 2 * (sin u - sin u ^ 3 / 3) / u := by
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ (sin (u * s) - sin (u * s) ^ 3 / 3) / u)
        (cos (u * t) ^ 3) t := fun t _ ↦ by
      have h := ((hd_sin u t).sub ((hd_sin u t).pow 3 |>.div_const 3)).div_const u
      refine h.congr_deriv ?_; simp only [Nat.add_one_sub_one]
      field_simp [hu_pos.ne']
      rw [show sin (u * t) ^ 2 = 1 - cos (u * t) ^ 2 by linarith [sin_sq_add_cos_sq (u * t)]]
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
    simp only [mul_one, mul_neg_one, sin_neg]; ring
  have i3 : (∫ t in (-1 : ℝ)..1, cosh (u * t) ^ 2 * cos (u * t)) =
      sin u / u + (2 * u * sinh (2 * u) * cos u + u * cosh (2 * u) * sin u) / (5 * u ^ 2) := by
    rw [show (fun t ↦ cosh (u * t) ^ 2 * cos (u * t)) = fun t ↦ (1 / 2 : ℝ) * cos (u * t) +
        (1 / 2 : ℝ) * (cosh (2 * u * t) * cos (u * t)) from funext fun t ↦ by
          rw [show 2 * u * t = 2 * (u * t) by ring, cosh_two_mul]
          rw [show sinh (u * t) ^ 2 = cosh (u * t) ^ 2 - 1 by
            linarith [cosh_sq_sub_sinh_sq (u * t)]]; ring,
      int_add_eq (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_mul u hu_pos.ne',
      integral_cosh_mul_cos (2 * u) u (by positivity)]
    ring
  have i4 : (∫ t in (-1 : ℝ)..1, cosh (u * t) * cos (u * t) ^ 2) =
      sinh u / u + (u * sinh u * cos (2 * u) + 2 * u * cosh u * sin (2 * u)) / (5 * u ^ 2) := by
    rw [show (fun t ↦ cosh (u * t) * cos (u * t) ^ 2) = fun t ↦ (1 / 2 : ℝ) * cosh (u * t) +
        (1 / 2 : ℝ) * (cosh (u * t) * cos (2 * u * t)) from funext fun t ↦ by
          rw [show 2 * u * t = 2 * (u * t) by ring, cos_two_mul]; ring,
      int_add_eq (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cosh_mul u hu_pos.ne',
      integral_cosh_mul_cos u (2 * u) (by positivity)]
    ring
  have hscaled : (∫ s in (-B)..B, surfaceMode B m s * surfaceMode B m s * surfaceMode B m s) =
      B * (tildeC B m)⁻¹ ^ 3 * ∫ t in (-1 : ℝ)..1,
        (c₁ ^ 3 * cosh (u * t) ^ 3 + 3 * c₁ ^ 2 * (cosh (u * t) ^ 2 * cos (u * t)) +
          3 * c₁ * (cosh (u * t) * cos (u * t) ^ 2) + cos (u * t) ^ 3) := by
    rw [integral_B_scaling hB, show (fun t ↦ surfaceMode B m (B * t) * surfaceMode B m (B * t) *
        surfaceMode B m (B * t)) = fun t ↦ (tildeC B m)⁻¹ ^ 3 *
          (c₁ ^ 3 * cosh (u * t) ^ 3 + 3 * c₁ ^ 2 * (cosh (u * t) ^ 2 * cos (u * t)) +
            3 * c₁ * (cosh (u * t) * cos (u * t) ^ 2) + cos (u * t) ^ 3) from funext fun t ↦ by
      rw [surfaceMode_of_even hB.ne' hm hev (B * t), tildeXi_def, edgeFun_def,
        modeWavenumber_def, show u / B * (B * t) = u * t by field_simp [hB.ne']]; dsimp [c₁]; ring,
      intervalIntegral.integral_const_mul]; ring
  rw [tripleIntegral0_def, hscaled, int_add_eq (by fun_prop) (by fun_prop),
    int_add_eq (by fun_prop) (by fun_prop), int_add_eq (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, i1, i2, i3, i4]
  have ht1 : c₁ ^ 3 * (2 * (sinh u ^ 3 / 3 + sinh u) / u) =
      cos u ^ 3 * (2 / 3 * th ^ 3 + 2 * th * (1 - th ^ 2)) / u := by
    dsimp [c₁]; rw [hsh, ← hch_inv]; field_simp [hu_pos.ne', hch]
  have ht2 : 3 * c₁ ^ 2 * (sin u / u + (2 * u * sinh (2 * u) * cos u + u * cosh (2 * u) * sin u) /
        (5 * u ^ 2)) =
      cos u ^ 3 * (-3 * th * (1 - th ^ 2) + 3 * (4 * th - th * (1 + th ^ 2)) / 5) / u := by
    dsimp [c₁]; rw [sinh_two_mul, cosh_two_mul, hsh, hsn, ← hch_inv]
    field_simp [hu_pos.ne', hch]; ring
  have ht3 : 3 * c₁ * (sinh u / u + (u * sinh u * cos (2 * u) + 2 * u * cosh u * sin (2 * u)) /
        (5 * u ^ 2)) =
      cos u ^ 3 * (3 * th * (1 + th ^ 2) + 3 * (th * (1 - th ^ 2) - 4 * th) / 5) / u := by
    dsimp [c₁]
    rw [cos_two_mul,
      show 2 * cos u ^ 2 - 1 = cos u ^ 2 - sin u ^ 2 by linarith [sin_sq_add_cos_sq u],
      sin_two_mul, hsh, hsn, ← hcos_inv]
    field_simp [hu_pos.ne', hch, hcos]; ring
  have ht4 : 2 * (sin u - sin u ^ 3 / 3) / u =
      cos u ^ 3 * (-2 * th * (1 + th ^ 2) + 2 / 3 * th ^ 3) / u := by
    rw [hsn, ← hcos_inv]; field_simp [hu_pos.ne', hcos]; ring
  have hcore : c₁ ^ 3 * (2 * (sinh u ^ 3 / 3 + sinh u) / u) +
      3 * c₁ ^ 2 * (sin u / u + (2 * u * sinh (2 * u) * cos u + u * cosh (2 * u) * sin u) /
        (5 * u ^ 2)) +
      3 * c₁ * (sinh u / u + (u * sinh u * cos (2 * u) + 2 * u * cosh u * sin (2 * u)) /
        (5 * u ^ 2)) +
      2 * (sin u - sin u ^ 3 / 3) / u = (32 / 15 : ℝ) * cos u ^ 3 * th ^ 3 / u := by
    rw [ht1, ht2, ht3, ht4]; ring
  have hc_pow : tildeC B m ^ 3 = (-1 : ℝ) ^ (j + 1) * (2 * sqrt 2 * B * sqrt B) * cos u ^ 3 := by
    have hsq1 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpow3 : ((-1 : ℝ) ^ (j + 1)) ^ 3 = (-1 : ℝ) ^ (j + 1) := by
      calc ((-1 : ℝ) ^ (j + 1)) ^ 3
          = ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1)) * (-1 : ℝ) ^ (j + 1) := by ring
        _ = (-1 : ℝ) ^ (j + 1) := by rw [hsq1, one_mul]
    rw [tildeC_eq_sqrt_two_mul_abs_cos hB hm hev, abs_cos_scaledWavenumber_even j, mul_pow, mul_pow,
      hpow3, sqrt_mul zero_le_two, mul_pow,
      show sqrt 2 ^ 3 = 2 * sqrt 2 by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt zero_le_two],
      show sqrt B ^ 3 = B * sqrt B by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt hB.le]]
    ring
  rw [hcore, inv_pow, hc_pow]
  field_simp [hB.ne', (sqrt_pos.mpr hB).ne', (sqrt_pos.mpr zero_lt_two).ne', hcos, hu_pos.ne',
    pow_ne_zero (j + 1) (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [show ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
    show sqrt 2 ^ 2 = 2 from sq_sqrt zero_le_two]
  ring

/-- Exact closed-form evaluation and negativity of `tripleIntegral0 B 2 2 2`:
`tripleIntegral0 B 2 2 2 = -(8 * √2) / (15 * √B * u₂) * tanh(u₂)^3 < 0`. -/
theorem tripleIntegral0_2_2_2_eq {B : ℝ} (hB : 0 < B) :
    tripleIntegral0 B 2 2 2 =
      -(8 * sqrt 2) / (15 * sqrt B * scaledWavenumber 2) * tanh (scaledWavenumber 2) ^ 3 ∧
      tripleIntegral0 B 2 2 2 < 0 := by
  have heq : tripleIntegral0 B 2 2 2 =
      -(8 * sqrt 2) / (15 * sqrt B * scaledWavenumber 2) * tanh (scaledWavenumber 2) ^ 3 := by
    have h := tripleIntegral0_self_even_eq hB 0
    simp only [Nat.mul_zero, zero_add, pow_one, neg_mul, one_mul] at h; rw [h]
  have hu : 0 < scaledWavenumber 2 := scaledWavenumber_pos (by omega)
  have hth : 0 < tanh (scaledWavenumber 2) := by simpa using tanh_lt_tanh_iff.mpr hu
  refine ⟨heq, ?_⟩
  rw [heq, neg_div]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (pow_pos hth 3)

/-- Negativity of `interactionB B g 2 2 2` for all `0 < B` and `0 < g`. -/
theorem interactionB_2_2_2_neg {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    interactionB B g 2 2 2 < 0 := by
  have hIp : tripleIntegralDeriv B 2 2 2 < 0 := by
    rw [tripleIntegralDeriv_self_even_eq_bdry hB (by omega) even_two,
      deriv_surfaceMode_right_wall hB hg 2, (surfaceMode_two_at_B hB).1]
    have hω : 0 < dispersionFreqSq B g 2 := dispersionFreqSq_pos hB hg (by omega)
    have hsq : 0 < sqrt (2 / B) := sqrt_pos.mpr (div_pos two_pos hB)
    rw [show (4 / 5 : ℝ) * (g⁻¹ * dispersionFreqSq B g 2 * -sqrt (2 / B)) * (-sqrt (2 / B)) ^ 2 =
      -(4 / 5 * g⁻¹ * dispersionFreqSq B g 2 * sqrt (2 / B) ^ 3) by ring]
    exact neg_lt_zero.mpr (by positivity)
  have hI0 := (tripleIntegral0_2_2_2_eq hB).2
  have hω : 0 < dispersionFreqSq B g 2 := dispersionFreqSq_pos hB hg (by omega)
  rw [interactionB_def]
  have h2 : g⁻¹ ^ 2 * dispersionFreqSq B g 2 * dispersionFreqSq B g 2 *
      tripleIntegral0 B 2 2 2 < 0 := mul_neg_of_pos_of_neg (by positivity) hI0
  linarith

/-- For every `0 < B`, `0 < g`, and `ε ≠ 0`, the physical one-mode truncation for `n = 2`
possesses four distinct fixed points: `(0, 0)` and three nonzero `O(ε⁻¹)` equilibria. -/
theorem exists_four_oneMode_fixedPoints_mode2 {B g ε : ℝ} (hB : 0 < B) (hg : 0 < g)
    (hε : ε ≠ 0) :
    ∃ pts : Fin 4 → ℝ × ℝ, Function.Injective pts ∧
      pts 0 = (0, 0) ∧
      (∀ i : Fin 4,
        spectralRhsB B g ε {2} (fun _ ↦ (pts i).1) (fun _ ↦ (pts i).2) 2 = 0 ∧
        spectralRhsA B g ε {2} (fun _ ↦ (pts i).1) (fun _ ↦ (pts i).2) 2 = 0) := by
  set ωSq := dispersionFreqSq B g 2
  set A := interactionA B g 2 2 2; set Bcoef := interactionB B g 2 2 2
  have hω : 0 < ωSq := dispersionFreqSq_pos hB hg (by omega)
  have hA : A < 0 := interactionA_2_2_2_neg hB hg
  have hBcoef : Bcoef < 0 := interactionB_2_2_2_neg hB hg
  have hAB : 0 < A * Bcoef := mul_pos_of_neg_of_neg hA hBcoef
  set bPlus := ωSq / (ε * A); set bMinus := -(ωSq / (ε * A))
  set aPlus := 2 * ωSq / (|ε| * sqrt (A * Bcoef))
  have hb_ne : bPlus ≠ 0 := div_ne_zero hω.ne' (mul_ne_zero hε hA.ne)
  have ha_pos : 0 < aPlus := div_pos (by positivity) (mul_pos (abs_pos.mpr hε) (sqrt_pos.mpr hAB))
  let pts : Fin 4 → ℝ × ℝ
    | 0 => (0, 0)
    | 1 => (bPlus, 0)
    | 2 => (bMinus, aPlus)
    | 3 => (bMinus, -aPlus)
  refine ⟨pts, ?_, rfl, ?_⟩
  · intro i j hij
    rcases Prod.ext_iff.mp hij with ⟨h1, h2⟩
    fin_cases i <;> fin_cases j <;> dsimp [pts] at h1 h2
    all_goals first
      | rfl
      | exact absurd h1 hb_ne | exact absurd h1.symm hb_ne
      | exact absurd h2 ha_pos.ne' | exact absurd h2.symm ha_pos.ne'
      | exact absurd h2 (by linarith)
  · intro i
    rw [oneMode_fixedPoint_iff hB hg hε (by omega : 1 ≤ 2)]
    fin_cases i
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨hA.ne, rfl, rfl⟩)
    · exact .inr (.inr ⟨hAB, rfl, .inl rfl⟩)
    · exact .inr (.inr ⟨hAB, rfl, .inr rfl⟩)

/-! ### Gravity rescaling symmetry and truncated Euler surface / wave run-up -/

/-- Exact gravity scaling of `interactionA`: `A_{B, g}(n₁, n₂, m) = g * A_{B, 1}(n₁, n₂, m)`. -/
theorem interactionA_gravity_eq (B g : ℝ) (n₁ n₂ m : ℕ) :
    interactionA B g n₁ n₂ m = g * interactionA B 1 n₁ n₂ m := by
  rw [interactionA_def, interactionA_def, dispersionFreqSq_eq_mul_one B g n₁,
    dispersionFreqSq_eq_mul_one B g n₂]; ring

/-- Exact gravity invariance of `interactionB`: `B_{B, g}(n₁, n₂, m) = B_{B, 1}(n₁, n₂, m)` for
`g ≠ 0`. -/
theorem interactionB_gravity_eq {B g : ℝ} (hg : g ≠ 0) (n₁ n₂ m : ℕ) :
    interactionB B g n₁ n₂ m = interactionB B 1 n₁ n₂ m := by
  rw [interactionB_def, interactionB_def, dispersionFreqSq_eq_mul_one B g n₁,
    dispersionFreqSq_eq_mul_one B g n₂]
  field_simp [hg]

/-- Gravity rescaling of `spectralRhsB` under `(b, a) = (b₁, √g * a₁)`. -/
theorem spectralRhsB_gravity_rescaling {B g : ℝ} (hg : 0 < g) (ε : ℝ) (S : Finset ℕ)
    (b₁ a₁ : ℕ → ℝ) (m : ℕ) :
    spectralRhsB B g ε S b₁ (fun n ↦ sqrt g * a₁ n) m =
      sqrt g * spectralRhsB B 1 ε S b₁ a₁ m := by
  rw [spectralRhsB_def, spectralRhsB_def, dispersionFreqSq_eq_mul_one B g m]
  simp_rw [interactionA_gravity_eq B g, mul_inv, mul_comm (g⁻¹)]
  have hsum : (∑ n₁ ∈ S, ∑ n₂ ∈ S, g * interactionA B 1 n₁ n₂ m * (sqrt g * a₁ n₁) * b₁ n₂) =
      g * sqrt g * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ m * a₁ n₁ * b₁ n₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ ↦ ?_; ring
  rw [hsum]; have hne : g ≠ 0 := hg.ne'
  calc sqrt g * a₁ m + ε * ((dispersionFreqSq B 1 m)⁻¹ * g⁻¹) *
        (g * sqrt g * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ m * a₁ n₁ * b₁ n₂)
      = sqrt g * a₁ m + sqrt g * (ε * (dispersionFreqSq B 1 m)⁻¹ *
          ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ m * a₁ n₁ * b₁ n₂) * (g⁻¹ * g) := by ring
    _ = sqrt g * (a₁ m + ε * (dispersionFreqSq B 1 m)⁻¹ *
          ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ m * a₁ n₁ * b₁ n₂) := by
        rw [inv_mul_cancel₀ hne, mul_one]; ring

/-- Gravity rescaling of `spectralRhsA` under `(b, a) = (b₁, √g * a₁)`. -/
theorem spectralRhsA_gravity_rescaling {B g : ℝ} (hg : 0 < g) (ε : ℝ) (S : Finset ℕ)
    (b₁ a₁ : ℕ → ℝ) (m : ℕ) :
    spectralRhsA B g ε S b₁ (fun n ↦ sqrt g * a₁ n) m =
      g * spectralRhsA B 1 ε S b₁ a₁ m := by
  rw [spectralRhsA_def, spectralRhsA_def, dispersionFreqSq_eq_mul_one B g m]
  simp_rw [interactionA_gravity_eq B g, interactionB_gravity_eq hg.ne']
  have hA : (∑ n₁ ∈ S, ∑ n₂ ∈ S, g * interactionA B 1 n₁ n₂ m * b₁ n₁ * b₁ n₂) =
      g * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ m * b₁ n₁ * b₁ n₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ ↦ ?_; ring
  have hB : (∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionB B 1 n₁ n₂ m * (sqrt g * a₁ n₁) * (sqrt g * a₁ n₂)) =
      g * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionB B 1 n₁ n₂ m * a₁ n₁ * a₁ n₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    have hsq : sqrt g * sqrt g = g := mul_self_sqrt hg.le
    calc interactionB B 1 n₁ n₂ m * (sqrt g * a₁ n₁) * (sqrt g * a₁ n₂)
        = (sqrt g * sqrt g) * (interactionB B 1 n₁ n₂ m * a₁ n₁ * a₁ n₂) := by ring
      _ = g * (interactionB B 1 n₁ n₂ m * a₁ n₁ * a₁ n₂) := by rw [hsq]
  rw [hA, hB]; ring

/-- Gravity rescaling symmetry of the full finite-mode spectral ODE system:
any solution `(b₁, a₁)` at `g = 1` rescales to `b(t) = b₁(√g t)`, `a(t) = √g a₁(√g t)` for
arbitrary `g > 0`. -/
theorem spectralODE_gravity_rescaling {B g : ℝ} (hg : 0 < g) (ε : ℝ) (S : Finset ℕ)
    (b₁ a₁ : ℕ → ℝ → ℝ)
    (hsol : ∀ m ∈ S, ∀ τ : ℝ,
      HasDerivAt (b₁ m) (spectralRhsB B 1 ε S (fun n ↦ b₁ n τ) (fun n ↦ a₁ n τ) m) τ ∧
      HasDerivAt (a₁ m) (spectralRhsA B 1 ε S (fun n ↦ b₁ n τ) (fun n ↦ a₁ n τ) m) τ) :
    let b : ℕ → ℝ → ℝ := fun n t ↦ b₁ n (sqrt g * t)
    let a : ℕ → ℝ → ℝ := fun n t ↦ sqrt g * a₁ n (sqrt g * t)
    ∀ m ∈ S, ∀ t : ℝ,
      HasDerivAt (b m) (spectralRhsB B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m) t ∧
      HasDerivAt (a m) (spectralRhsA B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m) t := by
  intro b a m hm t
  have hd_arg : HasDerivAt (fun s ↦ sqrt g * s) (sqrt g) t := by
    simpa using (hasDerivAt_id' t).const_mul (sqrt g)
  have h1 := (hsol m hm (sqrt g * t)).1.comp t hd_arg
  have h2 := ((hsol m hm (sqrt g * t)).2.comp t hd_arg).const_mul (sqrt g)
  refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · rw [spectralRhsB_gravity_rescaling hg ε S (fun n ↦ b₁ n (sqrt g * t))
      (fun n ↦ a₁ n (sqrt g * t)) m]; ring
  · rw [spectralRhsA_gravity_rescaling hg ε S (fun n ↦ b₁ n (sqrt g * t))
      (fun n ↦ a₁ n (sqrt g * t)) m,
      show sqrt g * (spectralRhsA B 1 ε S (fun n ↦ b₁ n (sqrt g * t))
        (fun n ↦ a₁ n (sqrt g * t)) m * sqrt g) =
        (sqrt g * sqrt g) * spectralRhsA B 1 ε S (fun n ↦ b₁ n (sqrt g * t))
          (fun n ↦ a₁ n (sqrt g * t)) m by ring,
      mul_self_sqrt hg.le]

/-- Disproof of the gravity-rescaling remark in §3.1 (`Beach-Model-1-May19-2022-Text.tex:1710–1712`)
claiming that solutions of the nonlinear spectral system `(3.2)`–`(3.5)` for general `g > 0` are
obtained from `g = 1` solutions by dividing `t` and `V` (the `b`-coefficients) by `√g` (leaving
`ψ` / `a` unchanged). For any mode set `S` containing mode `2` (in particular `S = {2, 4}`), any
`B > 0`, `g > 0` with `g ≠ 1`, and `ε ≠ 0`, dividing `b` by `√g` mismatches the `g = 1` time
derivative `(d/dt)(b₁(√g t) / √g) = b₁'(√g t)` on the mode-`2` unit state `b₁ = a₁ = δ_{n,2}`. -/
theorem gravity_rescaling_divide_V_disproof {B g ε : ℝ} (hB : 0 < B) (hg : 0 < g) (hg1 : g ≠ 1)
    (hε : ε ≠ 0) {S : Finset ℕ} (h2 : 2 ∈ S) :
    let b₁ : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    let a₁ : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    spectralRhsB B g ε S (fun n ↦ (sqrt g)⁻¹ * b₁ n) a₁ 2 ≠
      spectralRhsB B 1 ε S b₁ a₁ 2 := by
  intro b₁ a₁ heq
  have hsum_g :
      (∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ 2 * a₁ n₁ * ((sqrt g)⁻¹ * b₁ n₂)) =
        interactionA B g 2 2 2 * (sqrt g)⁻¹ := by
    rw [Finset.sum_eq_single 2 (fun n₁ _ hn₁ ↦ by simp [a₁, hn₁]) (fun h ↦ (h h2).elim),
      Finset.sum_eq_single 2 (fun n₂ _ hn₂ ↦ by simp [b₁, hn₂]) (fun h ↦ (h h2).elim)]
    simp [a₁, b₁]
  have hsum_1 :
      (∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B 1 n₁ n₂ 2 * a₁ n₁ * b₁ n₂) =
        interactionA B 1 2 2 2 := by
    rw [Finset.sum_eq_single 2 (fun n₁ _ hn₁ ↦ by simp [a₁, hn₁]) (fun h ↦ (h h2).elim),
      Finset.sum_eq_single 2 (fun n₂ _ hn₂ ↦ by simp [b₁, hn₂]) (fun h ↦ (h h2).elim)]
    simp [a₁, b₁]
  rw [spectralRhsB_def, spectralRhsB_def, hsum_g, hsum_1, interactionA_gravity_eq B g,
    dispersionFreqSq_eq_mul_one B g 2, mul_inv] at heq
  have hdiff :
      ε * (dispersionFreqSq B 1 2)⁻¹ * interactionA B 1 2 2 2 * ((sqrt g)⁻¹ - 1) = 0 := by
    have hmul :
        ε * (g⁻¹ * (dispersionFreqSq B 1 2)⁻¹) * (g * interactionA B 1 2 2 2 * (sqrt g)⁻¹) =
          ε * (dispersionFreqSq B 1 2)⁻¹ * interactionA B 1 2 2 2 * (sqrt g)⁻¹ := by
      have hg0 : g ≠ 0 := hg.ne'
      field_simp [hg0]
    rw [hmul] at heq
    linarith
  have hω : (dispersionFreqSq B 1 2)⁻¹ ≠ 0 :=
    inv_ne_zero (dispersionFreqSq_pos hB zero_lt_one (by decide)).ne'
  have hA : interactionA B 1 2 2 2 ≠ 0 := (interactionA_2_2_2_neg hB zero_lt_one).ne
  have hsg : (sqrt g)⁻¹ - 1 ≠ 0 := by
    intro h0
    have hinv : (sqrt g)⁻¹ = 1 := sub_eq_zero.mp h0
    have hs1 : sqrt g = 1 := by simpa using congr_arg Inv.inv hinv
    exact hg1 (by nlinarith [mul_self_sqrt hg.le, hs1])
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε hω) hA) hsg hdiff

/-- Any finite modal superposition `∑ n ∈ S, b n * normalMode B n r` is an admissible wedge
potential (`HarmonicOnNhd` and `SatisfiesWallNeumann`). -/
theorem isWedgePotential_sum_normalMode (B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) :
    IsWedgePotential (fun r ↦ ∑ n ∈ S, b n * normalMode B n r) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using isWedgePotential_const 0
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact isWedgePotential_add
      (isWedgePotential_const_mul (isWedgePotential_normalMode B k) (b k)) ih

private lemma partialX_sum_normalMode (B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (r : Plane) :
    partialX (fun p ↦ ∑ n ∈ S, b n * normalMode B n p) r =
      ∑ n ∈ S, b n * partialX (normalMode B n) r := by
  have hd : ∀ n : ℕ, DifferentiableAt ℝ (normalMode B n) r :=
    fun n ↦ (contDiff_normalMode (k := 1) B n).differentiable one_ne_zero r
  rw [partialX_finset_sum S (fun n p ↦ b n * normalMode B n p)
    fun n _ ↦ (hd n).const_mul (b n)]
  refine Finset.sum_congr rfl fun n _ ↦ partialX_const_mul (b n) (hd n)

private lemma partialY_sum_normalMode (B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (r : Plane) :
    partialY (fun p ↦ ∑ n ∈ S, b n * normalMode B n p) r =
      ∑ n ∈ S, b n * partialY (normalMode B n) r := by
  have hd : ∀ n : ℕ, DifferentiableAt ℝ (normalMode B n) r :=
    fun n ↦ (contDiff_normalMode (k := 1) B n).differentiable one_ne_zero r
  rw [partialY_finset_sum S (fun n p ↦ b n * normalMode B n p)
    fun n _ ↦ (hd n).const_mul (b n)]
  refine Finset.sum_congr rfl fun n _ ↦ partialY_const_mul (b n) (hd n)

/-- Finite-mode truncated Euler free-surface map evaluated on a modal superposition. -/
def truncatedEulerSurface (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) : Plane :=
  eulerSurface ε B (fun r ↦ ∑ n ∈ S, b n * normalMode B n r) s

/-- Defining equation for `truncatedEulerSurface`. -/
theorem truncatedEulerSurface_def (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) :
    truncatedEulerSurface ε B S b s =
      eulerSurface ε B (fun r ↦ ∑ n ∈ S, b n * normalMode B n r) s := by rfl

/-- Horizontal coordinate of the finite-mode truncated Euler free surface. -/
@[simp, grind =]
theorem truncatedEulerSurface_zero_apply (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) :
    truncatedEulerSurface ε B S b s 0 =
      s + ε * ∑ n ∈ S, b n * partialX (normalMode B n) (point2 s B) := by
  rw [truncatedEulerSurface_def, eulerSurface_zero_apply, partialX_sum_normalMode]

/-- Vertical coordinate of the finite-mode truncated Euler free surface. -/
@[simp, grind =]
theorem truncatedEulerSurface_one_apply (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) :
    truncatedEulerSurface ε B S b s 1 =
      B + ε * ∑ n ∈ S, b n * partialY (normalMode B n) (point2 s B) := by
  rw [truncatedEulerSurface_def, eulerSurface_one_apply, partialY_sum_normalMode]

/-- Vertical coordinate of `truncatedEulerSurface` expressed directly in surface modes `ξ_n`. -/
theorem truncatedEulerSurface_one_apply_eq_sum {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (ε : ℝ)
    (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) :
    truncatedEulerSurface ε B S b s 1 =
      B + ε * ∑ n ∈ S, b n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) := by
  rw [truncatedEulerSurface_one_apply]; congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [partialY_normalMode_restSurface hB hg n s]

/-- Specialization of `truncatedEulerSurface` to `B = π` and `S = {2, 4}`. -/
theorem truncatedEulerSurface_twoMode_pi (ε : ℝ) (b : ℕ → ℝ) (s : ℝ) :
    truncatedEulerSurface ε π {2, 4} b s =
      point2
        (s + ε * (b 2 * partialX (normalMode π 2) (point2 s π) +
          b 4 * partialX (normalMode π 4) (point2 s π)))
        (π + ε * (b 2 * partialY (normalMode π 2) (point2 s π) +
          b 4 * partialY (normalMode π 4) (point2 s π))) := by
  rw [← point2_eta (truncatedEulerSurface ε π {2, 4} b s), truncatedEulerSurface_zero_apply,
    truncatedEulerSurface_one_apply, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4),
    Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4)]

/-- Wall-boundary permanence of endpoints for the truncated Euler free surface. -/
theorem truncatedEulerSurface_endpoints_mem_wedgeBoundary {B ε : ℝ} (hB : 0 < B) (S : Finset ℕ)
    (b : ℕ → ℝ)
    (hR : 0 ≤ truncatedEulerSurface ε B S b B 1)
    (hL : 0 ≤ truncatedEulerSurface ε B S b (-B) 1) :
    truncatedEulerSurface ε B S b B ∈ wedgeBoundary ∧
      truncatedEulerSurface ε B S b (-B) ∈ wedgeBoundary := by
  rw [truncatedEulerSurface_def]
  exact eulerSurface_endpoints_mem_wedgeBoundary hB (isWedgePotential_sum_normalMode B S b)
    (by simpa [eulerSurface_one_apply, partialY_sum_normalMode] using hR)
    (by simpa [eulerSurface_one_apply, partialY_sum_normalMode] using hL)

/-- Approximate $O(\epsilon^2)$ volume conservation and small-amplitude graph/wall-avoidance
properties for any finite-mode truncated Euler surface. -/
theorem truncatedEulerSurface_approximate_volume_conservation {B : ℝ} (hB : 0 < B) (S : Finset ℕ)
    (b : ℕ → ℝ) :
    (∀ᶠ ε in 𝓝 (0 : ℝ),
      StrictMonoOn (fun s ↦ truncatedEulerSurface ε B S b s 0) (Icc (-B) B) ∧
        (∀ s ∈ Ioo (-B) B, truncatedEulerSurface ε B S b s ∈ wedgeInterior) ∧
        ∀ s ∈ Icc (-B) B, truncatedEulerSurface ε B S b s ∈ wedgeBoundary ↔ s = -B ∨ s = B) ∧
    ((fun ε ↦ fluidVolume B (fun s ↦ truncatedEulerSurface ε B S b s 0)
      (fun s ↦ truncatedEulerSurface ε B S b s 1) - B ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2)) := by
  have h := proposition_2_5_approximate_volume_conservation hB
    (isWedgePotential_sum_normalMode B S b)
  exact ⟨h.1, h.2.2⟩

/-- Wave run-up on the right inclined wall: height of the truncated Euler surface at `s = B`. -/
def waveRunup (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) : ℝ :=
  truncatedEulerSurface ε B S b B 1

/-- Defining equation for `waveRunup`. -/
theorem waveRunup_def (ε B : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) :
    waveRunup ε B S b = truncatedEulerSurface ε B S b B 1 := by rfl

/-- Modal series formula for the wave run-up on the right wall. -/
theorem waveRunup_eq_sum {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (ε : ℝ) (S : Finset ℕ)
    (b : ℕ → ℝ) :
    waveRunup ε B S b =
      B + ε * ∑ n ∈ S, b n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n B) := by
  rw [waveRunup_def, truncatedEulerSurface_one_apply_eq_sum hB hg]

/-- Exact two-mode `{2, 4}` beach run-up at `B = π` (`g = 1`). -/
theorem waveRunup_twoMode_pi (ε : ℝ) (b : ℕ → ℝ) :
    waveRunup ε π {2, 4} b =
      π + ε * (b 2 * (dispersionFreqSq π 1 2 * (-sqrt (2 / π))) +
        b 4 * (dispersionFreqSq π 1 4 * sqrt (2 / π))) := by
  rw [waveRunup_eq_sum pi_pos zero_lt_one, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4),
    (surfaceMode_two_at_B pi_pos).1, (surfaceMode_four_at_B pi_pos).1]
  simp

end Papers.arxiv_2205_01585
