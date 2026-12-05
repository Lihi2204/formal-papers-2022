module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16964.JacobianAndStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Period-2 Orbits, Coefficient Decoupling, and Period-4 Bifurcation

Formalization of Section 3.2 (`lines 205–239`, Figures 3(b) and 3(d)) of Vinícius S. Borges and
Marcio Eisencraft, *A filtered Hénon map*
(`CSF-Vinicius-Marcio-Final.tex`, `arXiv:2211.16964`):

1. **Period-2 characterization**: `minimalPeriod_two_filteredHenonMap_iff`,
   `not_minimalPeriod_two_of_sq_eq`, `periodTwoDiffSq`, and
   `minimalPeriod_two_filteredHenonMap_iff_diffSq`.
2. **Jacobians and Fig. 3(b) ($c_0 = 0.7$) slice**:
   `hasFDerivAt_iterate_two_filteredHenonMap`, `periodTwoPoint0702`,
   `isDiscreteExpStable_periodTwoPoint0702`, and `not_minimalPeriod_two_paper_07_04`.
3. **$c_0 = 0$ decoupling and line 238 discrepancy**: `quad1D`,
   `iterate_two_filteredHenonMap_c0_zero`, `iterate_two_mul_filteredHenonMap_c0_zero`,
   `minimalPeriod_two_filteredHenonMap_c0_zero_iff`,
   `erratum_line238_exists_unstable_periodTwo_c0_zero`, `not_exists_stable_periodTwo_c0_zero`.
4. **$\bm{P}_2$ threshold and period-4 orbit at $c_0 = 0$**: `p2_stability_threshold_c0_zero`
   ($c_1^2 < 351/560$) and `erratum_line238_stable_periodFour_c0_zero` at $(0, 9/10)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `filteredHenonMap_eq_swap_of_isPeriodicPt_two`, `minimalPeriod_two_filteredHenonMap_iff`,
  `not_minimalPeriod_two_of_sq_eq`, `periodTwoDiffSq`,
  `minimalPeriod_two_filteredHenonMap_iff_diffSq`.
* `hasFDerivAt_iterate_two_filteredHenonMap`, `periodTwoPoint0702`,
  `minimalPeriod_periodTwoPoint0702`, `periodTwoJacobian0702`,
  `hasFDerivAt_iterate_two_periodTwoPoint0702`, `matrixMaxEigModulus_periodTwoJacobian0702_lt_one`,
  `isDiscreteExpStable_periodTwoPoint0702`, `not_minimalPeriod_two_paper_07_04`.
* `quad1D`, `hasDerivAt_quad1D`, `iterate_two_filteredHenonMap_c0_zero`,
  `iterate_two_mul_filteredHenonMap_c0_zero`, `minimalPeriod_two_filteredHenonMap_c0_zero_iff`,
  `diag2Matrix`, `matrixMaxEigModulus_diag2Matrix`,
  `hasFDerivAt_iterate_two_filteredHenonMap_c0_zero`,
  `erratum_line238_exists_unstable_periodTwo_c0_zero`,
  `erratum_line238_unstable_periodTwo_half`, `not_exists_stable_periodTwo_c0_zero`,
  `p2_stability_threshold_c0_zero`, `isDiscreteExpStable_fixedPoint2_c0_zero`,
  `not_isDiscreteLyapunovStable_fixedPoint2_c0_zero`, `periodFourCoordA09`, `periodFourCoordB09`,
  `periodFourPoint09`, `erratum_line238_stable_periodFour_c0_zero`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`, Section 3.2 (`lines 205–239`):
  - `line 224` (Fig. 3(b), $c_0 = 0.7$): `minimalPeriod_two_filteredHenonMap_iff`,
    `minimalPeriod_two_filteredHenonMap_iff_diffSq`, `minimalPeriod_periodTwoPoint0702`,
    `isDiscreteExpStable_periodTwoPoint0702`, `not_minimalPeriod_two_paper_07_04`.
  - `line 238` (Fig. 3(d), $c_0 = 0$): `iterate_two_filteredHenonMap_c0_zero`,
    `minimalPeriod_two_filteredHenonMap_c0_zero_iff`, `p2_stability_threshold_c0_zero`,
    `erratum_line238_exists_unstable_periodTwo_c0_zero`,
    `erratum_line238_stable_periodFour_c0_zero`.

## Formalization Notes

* Section 3.2 (`line 238`, `arXiv:2211.16964`): the text asserts that for $c_0 = 0$ the
  negative Lyapunov exponent region lies inside the stability region of $\bm{P}_2$ and that
  there are no period-2 orbits. In fact, (1) for every $c_1 \neq 0$ at $(\alpha, \beta) =
  (7/5, 3/10)$, `{(p₁, p₂), (p₂, p₁)}` is a minimal period-2 orbit
  (`erratum_line238_exists_unstable_periodTwo_c0_zero`), every minimal period-2 point being
  Lyapunov-unstable under $F^2$ (`not_exists_stable_periodTwo_c0_zero`), and (2) beyond
  $c_1^2 = 351/560$ (`p2_stability_threshold_c0_zero`), at $(0, 9/10)$ the fixed point $\bm{P}_2$
  is Lyapunov-unstable while $F^4$ admits a locally exponentially stable period-4 point
  (`erratum_line238_stable_periodFour_c0_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

/-! ### 1. Exact Closed-Form Period-2 Characterization -/

section PeriodTwoCharacterization

/-- Any point of period `2` under `filteredHenonMap` is mapped to its coordinate swap. -/
lemma filteredHenonMap_eq_swap_of_isPeriodicPt_two {α β c₀ c₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : Function.IsPeriodicPt (filteredHenonMap α β c₀ c₁) 2 x) :
    filteredHenonMap α β c₀ c₁ x = planeVec (x 1) (x 0) := by
  have h := hx.eq
  rw [Function.iterate_succ_apply', Function.iterate_one, planeVec_ext, filteredHenonMap_one] at h
  rw [planeVec_ext, filteredHenonMap_one, planeVec_zero, planeVec_one]; exact ⟨h.2, rfl⟩

/-- Exact algebraic characterization of minimal period-2 points of `filteredHenonMap α β c₀ c₁`. -/
theorem minimalPeriod_two_filteredHenonMap_iff {α β c₀ c₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    Function.minimalPeriod (filteredHenonMap α β c₀ c₁) x = 2 ↔
      x 0 ≠ x 1 ∧
        (c₀ ^ 2 - c₁ ^ 2) * (x 0 + x 1) = 1 - β ∧
        (c₀ * x 0 + c₁ * x 1) ^ 2 + (c₀ * x 1 + c₁ * x 0) ^ 2 + (1 - β) * (x 0 + x 1) =
          2 * α := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Function.minimalPeriod_eq_prime_iff]
  constructor
  · rintro ⟨hper, hnfix⟩
    have hswap := filteredHenonMap_eq_swap_of_isPeriodicPt_two hper
    have hne : x 0 ≠ x 1 := fun heq ↦ hnfix <| by
      rw [Function.IsFixedPt, hswap, planeVec_ext, planeVec_zero, planeVec_one]
      exact ⟨heq.symm, heq⟩
    have he1 : (c₀ * x 0 + c₁ * x 1) ^ 2 + (1 - β) * x 1 = α := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hswap
      rw [filteredHenonMap_zero, planeVec_zero] at h0; linarith
    have he2 : (c₀ * x 1 + c₁ * x 0) ^ 2 + (1 - β) * x 0 = α := by
      have h2 := hper.eq
      rw [Function.iterate_succ_apply', Function.iterate_one, hswap] at h2
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
      rw [filteredHenonMap_zero, planeVec_zero, planeVec_one] at h0; linarith
    have hfac : (x 0 - x 1) * ((c₀ ^ 2 - c₁ ^ 2) * (x 0 + x 1) - (1 - β)) = 0 := by
      linear_combination he1 - he2
    exact ⟨hne, sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)),
      by linear_combination he1 + he2⟩
  · rintro ⟨hne, hlin, hsum⟩
    have hdiff : (c₀ * x 0 + c₁ * x 1) ^ 2 - (c₀ * x 1 + c₁ * x 0) ^ 2 +
        (1 - β) * (x 1 - x 0) = 0 :=
      calc _ = (x 0 - x 1) * ((c₀ ^ 2 - c₁ ^ 2) * (x 0 + x 1) - (1 - β)) := by ring
        _ = 0 := by rw [hlin, sub_self, mul_zero]
    have hswap : filteredHenonMap α β c₀ c₁ x = planeVec (x 1) (x 0) := by
      rw [planeVec_ext, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one]
      exact ⟨by linarith, rfl⟩
    refine ⟨?_, fun hfix ↦ hne ?_⟩
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
        Function.iterate_one, hswap, planeVec_ext, filteredHenonMap_zero, filteredHenonMap_one,
        planeVec_zero, planeVec_one]
      exact ⟨by linarith, rfl⟩
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix.eq
      simpa [filteredHenonMap_one] using h1

/-- When `β ≠ 1` and `c₀ ^ 2 = c₁ ^ 2`, `filteredHenonMap α β c₀ c₁` admits no point of minimal
period `2`. -/
theorem not_minimalPeriod_two_of_sq_eq {α β c₀ c₁ : ℝ} (hβ : β ≠ 1) (hc : c₀ ^ 2 = c₁ ^ 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Function.minimalPeriod (filteredHenonMap α β c₀ c₁) x ≠ 2 := by
  intro h
  have hlin := (minimalPeriod_two_filteredHenonMap_iff.mp h).2.1
  rw [hc, sub_self, zero_mul] at hlin; exact hβ (by linarith)

/-- Squared scaled coordinate difference `((c₀ - c₁) * (x 0 - x 1)) ^ 2` required for a minimal
period-2 point when `c₀ ^ 2 ≠ c₁ ^ 2`. Guard with `c₀ ^ 2 ≠ c₁ ^ 2` to avoid `ℝ` division by
zero. -/
noncomputable def periodTwoDiffSq (α β c₀ c₁ : ℝ) : ℝ :=
  4 * α - (1 - β) ^ 2 * (3 * c₀ - c₁) / ((c₀ - c₁) ^ 2 * (c₀ + c₁))
/-- Definitional unfolding of `periodTwoDiffSq`. -/
lemma periodTwoDiffSq_def (α β c₀ c₁ : ℝ) :
    periodTwoDiffSq α β c₀ c₁ =
      4 * α - (1 - β) ^ 2 * (3 * c₀ - c₁) / ((c₀ - c₁) ^ 2 * (c₀ + c₁)) := rfl

/-- When `c₀ ^ 2 ≠ c₁ ^ 2`, minimal period `2` holds if and only if `x 0 ≠ x 1`, the coordinate
sum equals `(1 - β) / (c₀ ^ 2 - c₁ ^ 2)`, and `((c₀ - c₁) * (x 0 - x 1)) ^ 2 = periodTwoDiffSq`. -/
theorem minimalPeriod_two_filteredHenonMap_iff_diffSq {α β c₀ c₁ : ℝ} (hc : c₀ ^ 2 ≠ c₁ ^ 2)
    {x : EuclideanSpace ℝ (Fin 2)} :
    Function.minimalPeriod (filteredHenonMap α β c₀ c₁) x = 2 ↔
      x 0 ≠ x 1 ∧ x 0 + x 1 = (1 - β) / (c₀ ^ 2 - c₁ ^ 2) ∧
        ((c₀ - c₁) * (x 0 - x 1)) ^ 2 = periodTwoDiffSq α β c₀ c₁ := by
  have hden : c₀ ^ 2 - c₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hc
  have hfac : (c₀ - c₁) * (c₀ + c₁) = c₀ ^ 2 - c₁ ^ 2 := by ring
  have hc_sub : c₀ - c₁ ≠ 0 := fun h ↦ hden (by rw [← hfac, h, zero_mul])
  have hc_add : c₀ + c₁ ≠ 0 := fun h ↦ hden (by rw [← hfac, h, mul_zero])
  rw [minimalPeriod_two_filteredHenonMap_iff]
  have hsum_eq (hs : x 0 + x 1 = (1 - β) / (c₀ ^ 2 - c₁ ^ 2)) :
      (c₀ + c₁) ^ 2 * (x 0 + x 1) ^ 2 + 2 * (1 - β) * (x 0 + x 1) =
        (1 - β) ^ 2 * (3 * c₀ - c₁) / ((c₀ - c₁) ^ 2 * (c₀ + c₁)) := by
    rw [hs, ← hfac]; field_simp [hc_sub, hc_add]; ring
  have hid :
      2 * ((c₀ * x 0 + c₁ * x 1) ^ 2 + (c₀ * x 1 + c₁ * x 0) ^ 2 + (1 - β) * (x 0 + x 1)) =
        (c₀ + c₁) ^ 2 * (x 0 + x 1) ^ 2 + ((c₀ - c₁) * (x 0 - x 1)) ^ 2 +
          2 * (1 - β) * (x 0 + x 1) := by ring
  constructor
  · rintro ⟨hne, hlin, hquad⟩
    have hs : x 0 + x 1 = (1 - β) / (c₀ ^ 2 - c₁ ^ 2) := by
      rw [eq_div_iff hden, mul_comm]; exact hlin
    exact ⟨hne, hs, by rw [periodTwoDiffSq_def, ← hsum_eq hs]; linarith⟩
  · rintro ⟨hne, hs, hdiff⟩
    have hlin : (c₀ ^ 2 - c₁ ^ 2) * (x 0 + x 1) = 1 - β := by
      rw [mul_comm, ← eq_div_iff hden]; exact hs
    rw [periodTwoDiffSq_def] at hdiff; have htmp := hsum_eq hs; exact ⟨hne, hlin, by linarith⟩

end PeriodTwoCharacterization

/-! ### 2. Jacobian Derivatives and Fig. 3(b) ($c_0 = 0.7$) Slice -/

section JacobianAndSlice07

private abbrev coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_planeVec_matrix {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a b c d : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf₁ : HasFDerivAt f₁ (a • coordProj 0 + b • coordProj 1) x)
    (hf₂ : HasFDerivAt f₂ (c • coordProj 0 + d • coordProj 1) x) :
    HasFDerivAt (fun y ↦ planeVec (f₁ y) (f₂ y))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d))) x := by
  have hpi : HasFDerivAt (fun y (i : Fin 2) ↦ if i = 0 then f₁ y else f₂ y)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then a • coordProj 0 + b • coordProj 1
        else c • coordProj 0 + d • coordProj 1) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> simpa using ‹_›
  have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun i : Fin 2 ↦ if i = 0 then f₁ x else f₂ x)).comp x hpi
  have hfun : (WithLp.toLp 2 ∘ fun y (i : Fin 2) ↦ if i = 0 then f₁ y else f₂ y) =
      fun y ↦ planeVec (f₁ y) (f₂ y) := by
    funext y; rw [planeVec_ext]; simp [Function.comp_apply]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i; fin_cases i <;> simp [coordProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Fréchet derivative of the second iterate `(filteredHenonMap α β c₀ c₁)^[2]` at `x` via the
chain rule. -/
theorem hasFDerivAt_iterate_two_filteredHenonMap (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ((filteredHenonMap α β c₀ c₁)^[2])
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (filteredHenonJacobian β c₀ c₁ (filteredHenonMap α β c₀ c₁ x) *
          filteredHenonJacobian β c₀ c₁ x)) x := by
  have hcomp := (hasFDerivAt_filteredHenonMap α β c₀ c₁ (filteredHenonMap α β c₀ c₁ x)).comp x
    (hasFDerivAt_filteredHenonMap α β c₀ c₁ x)
  have hfun : filteredHenonMap α β c₀ c₁ ∘ filteredHenonMap α β c₀ c₁ =
      (filteredHenonMap α β c₀ c₁)^[2] := funext fun y ↦ by simp [Function.iterate_succ_apply']
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (filteredHenonJacobian β c₀ c₁ (filteredHenonMap α β c₀ c₁ x))).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ x)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (filteredHenonJacobian β c₀ c₁ (filteredHenonMap α β c₀ c₁ x) *
          filteredHenonJacobian β c₀ c₁ x) := by rw [map_mul]; rfl
  rwa [hfun, hmul] at hcomp

/-- Explicit period-2 point at `(paperAlpha, paperBeta, 7 / 10, 1 / 5)` (Fig. 3(b)). -/
noncomputable def periodTwoPoint0702 : EuclideanSpace ℝ (Fin 2) :=
  planeVec (7 / 9 + Real.sqrt 329 / 15) (7 / 9 - Real.sqrt 329 / 15)
/-- Definitional unfolding of `periodTwoPoint0702`. -/
lemma periodTwoPoint0702_def :
    periodTwoPoint0702 = planeVec (7 / 9 + Real.sqrt 329 / 15) (7 / 9 - Real.sqrt 329 / 15) := rfl
@[simp, grind =] lemma periodTwoPoint0702_zero :
    periodTwoPoint0702 0 = 7 / 9 + Real.sqrt 329 / 15 := rfl
@[simp, grind =] lemma periodTwoPoint0702_one :
    periodTwoPoint0702 1 = 7 / 9 - Real.sqrt 329 / 15 := rfl

/-- At `(paperAlpha, paperBeta, 7 / 10, 1 / 5)`, `periodTwoPoint0702` has minimal period `2`. -/
theorem minimalPeriod_periodTwoPoint0702 :
    Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))
      periodTwoPoint0702 = 2 := by
  rw [minimalPeriod_two_filteredHenonMap_iff_diffSq (by norm_num)]
  have hs_pos : 0 < Real.sqrt 329 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 329 ^ 2 = 329 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [periodTwoPoint0702_zero, periodTwoPoint0702_one]; linarith
  · simp only [periodTwoPoint0702_zero, periodTwoPoint0702_one, paperBeta_def]; norm_num
  · simp only [periodTwoPoint0702_zero, periodTwoPoint0702_one, periodTwoDiffSq_def, paperAlpha_def,
      paperBeta_def]; ring_nf; rw [hs_sq]; norm_num

/-- Two-step Jacobian matrix of `filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5)` at
`periodTwoPoint0702`. -/
noncomputable def periodTwoJacobian0702 : Matrix (Fin 2) (Fin 2) ℝ :=
  filteredHenonJacobian paperBeta (7 / 10) (1 / 5)
      (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5) periodTwoPoint0702) *
    filteredHenonJacobian paperBeta (7 / 10) (1 / 5) periodTwoPoint0702
/-- Definitional unfolding of `periodTwoJacobian0702`. -/
lemma periodTwoJacobian0702_def :
    periodTwoJacobian0702 =
      filteredHenonJacobian paperBeta (7 / 10) (1 / 5)
          (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5) periodTwoPoint0702) *
        filteredHenonJacobian paperBeta (7 / 10) (1 / 5) periodTwoPoint0702 := rfl

/-- Fréchet derivative of `(filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))^[2]` at
`periodTwoPoint0702`. -/
theorem hasFDerivAt_iterate_two_periodTwoPoint0702 :
    HasFDerivAt ((filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))^[2])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) periodTwoJacobian0702) periodTwoPoint0702 :=
  hasFDerivAt_iterate_two_filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5)
    periodTwoPoint0702

private lemma trace_and_det_periodTwoJacobian0702 :
    periodTwoJacobian0702.trace = 1597 / 5625 ∧ periodTwoJacobian0702.det = -1307 / 22500 := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hper := (Function.minimalPeriod_eq_prime_iff.mp minimalPeriod_periodTwoPoint0702).1
  have hswap := filteredHenonMap_eq_swap_of_isPeriodicPt_two hper
  have hs_sq : Real.sqrt 329 ^ 2 = 329 := Real.sq_sqrt (by norm_num)
  rw [periodTwoJacobian0702_def, hswap, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, filteredHenonJacobian_zero_zero,
    filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
    filteredHenonJacobian_one_one, planeVec_zero, planeVec_one, periodTwoPoint0702_zero,
    periodTwoPoint0702_one, paperBeta_def]
  constructor <;> (ring_nf; rw [hs_sq]; norm_num)

/-- The 2-step Jacobian `periodTwoJacobian0702` has spectral radius strictly less than `1`. -/
theorem matrixMaxEigModulus_periodTwoJacobian0702_lt_one :
    matrixMaxEigModulus periodTwoJacobian0702 < 1 := by
  obtain ⟨htr, hdet⟩ := trace_and_det_periodTwoJacobian0702
  rw [matrixMaxEigModulus_def, quadSpectralRadius_lt_one_iff, htr, hdet]; norm_num

/-- At `(paperAlpha, paperBeta, 7 / 10, 1 / 5)`, `periodTwoPoint0702` is locally exponentially
stable under `(filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))^[2]`. -/
theorem isDiscreteExpStable_periodTwoPoint0702 :
    IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))^[2])
      periodTwoPoint0702 := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfp := (Function.minimalPeriod_eq_prime_iff.mp minimalPeriod_periodTwoPoint0702).1.eq
  exact isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hfp
    hasFDerivAt_iterate_two_periodTwoPoint0702 matrixMaxEigModulus_periodTwoJacobian0702_lt_one

/-- At `(paperAlpha, paperBeta, 7 / 10, 2 / 5)` (Fig. 3(b)), there are no points of minimal
period `2`. -/
theorem not_minimalPeriod_two_paper_07_04 (x : EuclideanSpace ℝ (Fin 2)) :
    Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (7 / 10) (2 / 5)) x ≠ 2 := by
  intro h
  have hsq := ((minimalPeriod_two_filteredHenonMap_iff_diffSq (by norm_num)).mp h).2.2
  rw [periodTwoDiffSq_def, paperAlpha_def, paperBeta_def] at hsq
  have hnonneg : 0 ≤ ((7 / 10 - 2 / 5 : ℝ) * (x 0 - x 1)) ^ 2 := sq_nonneg _
  linarith

end JacobianAndSlice07

/-! ### 3. Complete $c_0 = 0$ Decoupling and Unstable Period-2 Orbits -/

section DecouplingC0Zero

/-- One-dimensional quadratic map `t ↦ α - c₁ ^ 2 * t ^ 2 + β * t` governing the decoupled
second iterate of `filteredHenonMap α β 0 c₁`. -/
def quad1D (α β c₁ t : ℝ) : ℝ := α - c₁ ^ 2 * t ^ 2 + β * t
/-- Definitional unfolding of `quad1D`. -/
lemma quad1D_def (α β c₁ t : ℝ) : quad1D α β c₁ t = α - c₁ ^ 2 * t ^ 2 + β * t := rfl

/-- Derivative of `quad1D α β c₁` at `t`. -/
theorem hasDerivAt_quad1D (α β c₁ t : ℝ) :
    HasDerivAt (quad1D α β c₁) (-2 * c₁ ^ 2 * t + β) t :=
  (((hasDerivAt_const t α).sub ((hasDerivAt_pow 2 t).const_mul (c₁ ^ 2))).add
    ((hasDerivAt_id t).const_mul β)).congr_deriv (by ring)

/-- When `c₀ = 0`, the second iterate `(filteredHenonMap α β 0 c₁)^[2]` decouples into independent
applications of `quad1D α β c₁` on each coordinate. -/
theorem iterate_two_filteredHenonMap_c0_zero (α β c₁ x₁ x₂ : ℝ) :
    (filteredHenonMap α β 0 c₁)^[2] (planeVec x₁ x₂) =
      planeVec (quad1D α β c₁ x₁) (quad1D α β c₁ x₂) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, planeVec_ext]
  simp only [filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
    quad1D_def, zero_mul, zero_add]
  constructor <;> ring

/-- Coordinate-level version of `iterate_two_filteredHenonMap_c0_zero`. -/
theorem iterate_two_filteredHenonMap_c0_zero_apply (α β c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (filteredHenonMap α β 0 c₁)^[2] x = planeVec (quad1D α β c₁ (x 0)) (quad1D α β c₁ (x 1)) := by
  conv_lhs => rw [← planeVec_eta x]
  exact iterate_two_filteredHenonMap_c0_zero α β c₁ (x 0) (x 1)

/-- For every `k : ℕ`, `(filteredHenonMap α β 0 c₁)^[2 * k]` applies `(quad1D α β c₁)^[k]`
independently to each coordinate. -/
theorem iterate_two_mul_filteredHenonMap_c0_zero (α β c₁ x₁ x₂ : ℝ) :
    ∀ k : ℕ, (filteredHenonMap α β 0 c₁)^[2 * k] (planeVec x₁ x₂) =
      planeVec ((quad1D α β c₁)^[k] x₁) ((quad1D α β c₁)^[k] x₂)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply,
      iterate_two_mul_filteredHenonMap_c0_zero α β c₁ x₁ x₂ k, iterate_two_filteredHenonMap_c0_zero,
      Function.iterate_succ_apply' (quad1D α β c₁) k x₁,
      Function.iterate_succ_apply' (quad1D α β c₁) k x₂]

/-- Coordinate-level version of `iterate_two_mul_filteredHenonMap_c0_zero`. -/
theorem iterate_two_mul_filteredHenonMap_c0_zero_apply (α β c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (filteredHenonMap α β 0 c₁)^[2 * k] x =
      planeVec ((quad1D α β c₁)^[k] (x 0)) ((quad1D α β c₁)^[k] (x 1)) := by
  conv_lhs => rw [← planeVec_eta x]
  exact iterate_two_mul_filteredHenonMap_c0_zero α β c₁ (x 0) (x 1) k

/-- When `c₀ = 0`, `c₁ ≠ 0`, and `0 < fixedPointDisc α β 0 c₁`, the minimal period-2 points of
`filteredHenonMap α β 0 c₁` are precisely `(p₁, p₂)` and `(p₂, p₁)`. -/
theorem minimalPeriod_two_filteredHenonMap_c0_zero_iff {α β c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β 0 c₁) {x : EuclideanSpace ℝ (Fin 2)} :
    Function.minimalPeriod (filteredHenonMap α β 0 c₁) x = 2 ↔
      x = planeVec (fixedPoint1Coord α β 0 c₁) (fixedPoint2Coord α β 0 c₁) ∨
      x = planeVec (fixedPoint2Coord α β 0 c₁) (fixedPoint1Coord α β 0 c₁) := by
  have hc01 : (0 : ℝ) + c₁ ≠ 0 := by simpa using hc₁
  have hlt := fixedPoint1Coord_lt_fixedPoint2Coord hc01 hd
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Function.minimalPeriod_eq_prime_iff]
  have hfp_iff (t : ℝ) : quad1D α β c₁ t = t ↔
      t = fixedPoint1Coord α β 0 c₁ ∨ t = fixedPoint2Coord α β 0 c₁ := by
    rw [← fixedPoint_quad_eq_zero_iff hc01 hd.le, quad1D_def]
    constructor <;> intro h <;> linarith
  have hper_iff : Function.IsPeriodicPt (filteredHenonMap α β 0 c₁) 2 x ↔
      (x 0 = fixedPoint1Coord α β 0 c₁ ∨ x 0 = fixedPoint2Coord α β 0 c₁) ∧
      (x 1 = fixedPoint1Coord α β 0 c₁ ∨ x 1 = fixedPoint2Coord α β 0 c₁) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_two_filteredHenonMap_c0_zero_apply,
      planeVec_ext, planeVec_zero, planeVec_one, hfp_iff, hfp_iff]
  constructor
  · rintro ⟨hper, hnfix⟩
    obtain ⟨hx0, hx1⟩ := hper_iff.mp hper
    have hswap := filteredHenonMap_eq_swap_of_isPeriodicPt_two hper
    have hne : x 0 ≠ x 1 := fun heq ↦ hnfix <| by
      rw [Function.IsFixedPt, hswap, planeVec_ext, planeVec_zero, planeVec_one]
      exact ⟨heq.symm, heq⟩
    rw [planeVec_ext, planeVec_ext]; simp only [planeVec_zero, planeVec_one]
    rcases hx0 with h01 | h02 <;> rcases hx1 with h11 | h12
    · exact (hne (h01.trans h11.symm)).elim
    · exact Or.inl ⟨h01, h12⟩
    · exact Or.inr ⟨h02, h11⟩
    · exact (hne (h02.trans h12.symm)).elim
  · rintro (rfl | rfl) <;> refine ⟨hper_iff.mpr (by simp), fun hfix ↦ ?_⟩ <;>
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix.eq <;>
      rw [filteredHenonMap_one, planeVec_zero, planeVec_one] at h1 <;>
      [exact hlt.ne h1; exact hlt.ne.symm h1]

/-- Diagonal `2 × 2` real matrix with diagonal entries `d₀` and `d₁`. -/
def diag2Matrix (d₀ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then d₀ else d₁) else 0

/-- Definitional unfolding of `diag2Matrix`. -/
lemma diag2Matrix_def (d₀ d₁ : ℝ) :
    diag2Matrix d₀ d₁ = Matrix.of fun i j ↦ if i = j then (if i = 0 then d₀ else d₁) else 0 := rfl
@[simp, grind =] lemma diag2Matrix_trace (d₀ d₁ : ℝ) : (diag2Matrix d₀ d₁).trace = d₀ + d₁ := by
  rw [Matrix.trace_fin_two, diag2Matrix_def]; simp
@[simp, grind =] lemma diag2Matrix_det (d₀ d₁ : ℝ) : (diag2Matrix d₀ d₁).det = d₀ * d₁ := by
  rw [Matrix.det_fin_two, diag2Matrix_def]; simp
/-- Equal-diagonal `diag2Matrix c c` equals scalar multiple `c • 1`. -/
lemma diag2Matrix_eq_smul_one (c : ℝ) :
    diag2Matrix c c = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2Matrix_def]

/-- The spectral radius of a diagonal `2 × 2` real matrix is `max |d₀| |d₁|`. -/
theorem matrixMaxEigModulus_diag2Matrix (d₀ d₁ : ℝ) :
    matrixMaxEigModulus (diag2Matrix d₀ d₁) = max |d₀| |d₁| := by
  rw [matrixMaxEigModulus_def, diag2Matrix_trace, diag2Matrix_det]
  have hdisc_eq : (-(d₀ + d₁)) ^ 2 - 4 * (d₀ * d₁) = (d₀ - d₁) ^ 2 := by ring
  have hdisc : 0 ≤ (-(d₀ + d₁)) ^ 2 - 4 * (d₀ * d₁) := hdisc_eq ▸ sq_nonneg _
  have hsqrt : Real.sqrt ((-(d₀ + d₁)) ^ 2 - 4 * (d₀ * d₁)) = |d₀ - d₁| := by
    rw [hdisc_eq, Real.sqrt_sq_eq_abs]
  rw [quadSpectralRadius_def, quadRootPlus_of_disc_nonneg hdisc,
    quadRootMinus_of_disc_nonneg hdisc, hsqrt, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total d₀ d₁ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle),
      show (-(-(d₀ + d₁)) + -(d₀ - d₁)) / 2 = d₁ by ring,
      show (-(-(d₀ + d₁)) - -(d₀ - d₁)) / 2 = d₀ by ring, max_comm]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle),
      show (-(-(d₀ + d₁)) + (d₀ - d₁)) / 2 = d₀ by ring,
      show (-(-(d₀ + d₁)) - (d₀ - d₁)) / 2 = d₁ by ring]

private lemma hasFDerivAt_planeVec_decoupled {g : ℝ → ℝ} {d₀ d₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₀ : HasDerivAt g d₀ (x 0)) (h₁ : HasDerivAt g d₁ (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ planeVec (g (y 0)) (g (y 1)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (diag2Matrix d₀ d₁)) x := by
  have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (coordProj 0) x :=
    PiLp.hasFDerivAt_apply 2 x 0
  have hx1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (coordProj 1) x :=
    PiLp.hasFDerivAt_apply 2 x 1
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0))
      (d₀ • coordProj 0 + (0 : ℝ) • coordProj 1) x := by
    refine (h₀.hasFDerivAt.comp x hx0).congr_fderiv ?_; ext v; simp [coordProj]; ring
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1))
      ((0 : ℝ) • coordProj 0 + d₁ • coordProj 1) x := by
    refine (h₁.hasFDerivAt.comp x hx1).congr_fderiv ?_; ext v; simp [coordProj]; ring
  have hM : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then d₀ else 0) else (if j = 0 then 0 else d₁)) =
      diag2Matrix d₀ d₁ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hM ▸ hasFDerivAt_planeVec_matrix hf0 hf1

/-- Fréchet derivative of `(filteredHenonMap α β 0 c₁)^[2]` at any `x` in diagonal form. -/
theorem hasFDerivAt_iterate_two_filteredHenonMap_c0_zero (α β c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ((filteredHenonMap α β 0 c₁)^[2])
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (diag2Matrix (-2 * c₁ ^ 2 * x 0 + β) (-2 * c₁ ^ 2 * x 1 + β))) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      planeVec (quad1D α β c₁ (y 0)) (quad1D α β c₁ (y 1))) =
      (filteredHenonMap α β 0 c₁)^[2] :=
    funext fun y ↦ (iterate_two_filteredHenonMap_c0_zero_apply α β c₁ y).symm
  rw [← hfun]
  exact hasFDerivAt_planeVec_decoupled (hasDerivAt_quad1D α β c₁ (x 0))
    (hasDerivAt_quad1D α β c₁ (x 1))

private lemma eig_p1_c0_zero_gt_one {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    -2 * c₁ ^ 2 * fixedPoint1Coord paperAlpha paperBeta 0 c₁ + paperBeta =
      1 + Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) ∧
    1 < -2 * c₁ ^ 2 * fixedPoint1Coord paperAlpha paperBeta 0 c₁ + paperBeta := by
  have hc01 : (0 : ℝ) + c₁ ≠ 0 := by simpa using hc₁
  have hid := two_mul_sq_mul_fixedPoint1Coord_add (α := paperAlpha) (β := paperBeta) hc01
  have heq : -2 * c₁ ^ 2 * fixedPoint1Coord paperAlpha paperBeta 0 c₁ + paperBeta =
      1 + Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) := by
    linarith [show (0 + c₁) ^ 2 = c₁ ^ 2 by ring]
  have hsqrt := Real.sqrt_pos.mpr (fixedPointDisc_paper_pos 0 c₁)
  exact ⟨heq, by linarith⟩

/-- Counterexample to Section 3.2, line 238 (`arXiv:2211.16964`): for every `c₁ ≠ 0` at
`(paperAlpha, paperBeta, 0, c₁)`, `(p₁, p₂)` has minimal period `2`, yet its 2-step Jacobian has
eigenvalue `1 + √Δ > 1`, so `(p₁, p₂)` is Lyapunov-unstable under `F^[2]`. -/
theorem erratum_line238_exists_unstable_periodTwo_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    let p₁ := fixedPoint1Coord paperAlpha paperBeta 0 c₁
    let p₂ := fixedPoint2Coord paperAlpha paperBeta 0 c₁
    let M := diag2Matrix (-2 * c₁ ^ 2 * p₁ + paperBeta) (-2 * c₁ ^ 2 * p₂ + paperBeta)
    Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 c₁) (planeVec p₁ p₂) = 2 ∧
      -2 * c₁ ^ 2 * p₁ + paperBeta =
        1 + Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) ∧
      1 < -2 * c₁ ^ 2 * p₁ + paperBeta ∧
      HasFDerivAt ((filteredHenonMap paperAlpha paperBeta 0 c₁)^[2])
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (planeVec p₁ p₂) ∧
      1 < matrixMaxEigModulus M ∧
      ¬ IsDiscreteLyapunovStable ((filteredHenonMap paperAlpha paperBeta 0 c₁)^[2])
        (planeVec p₁ p₂) := by
  dsimp only
  let p₁ := fixedPoint1Coord paperAlpha paperBeta 0 c₁
  let p₂ := fixedPoint2Coord paperAlpha paperBeta 0 c₁
  let M := diag2Matrix (-2 * c₁ ^ 2 * p₁ + paperBeta) (-2 * c₁ ^ 2 * p₂ + paperBeta)
  have hper : Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 c₁)
      (planeVec p₁ p₂) = 2 :=
    (minimalPeriod_two_filteredHenonMap_c0_zero_iff hc₁ (fixedPointDisc_paper_pos 0 c₁)).mpr
      (Or.inl rfl)
  obtain ⟨heig, hgt⟩ := eig_p1_c0_zero_gt_one hc₁
  have hfd : HasFDerivAt ((filteredHenonMap paperAlpha paperBeta 0 c₁)^[2])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (planeVec p₁ p₂) := by
    have hfd0 := hasFDerivAt_iterate_two_filteredHenonMap_c0_zero paperAlpha paperBeta c₁
      (planeVec p₁ p₂)
    rwa [planeVec_zero, planeVec_one] at hfd0
  have hrad : 1 < matrixMaxEigModulus M := by
    rw [matrixMaxEigModulus_diag2Matrix]; exact lt_max_of_lt_left (hgt.trans_le (le_abs_self _))
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfp := (Function.minimalPeriod_eq_prime_iff.mp hper).1.eq
  exact ⟨hper, heig, hgt, hfd, hrad,
    not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus hfp hfd hrad⟩

/-- Explicit specialization of `erratum_line238_exists_unstable_periodTwo_c0_zero` at `c₁ = 1 / 2`
(inside the $\bm{P}_2$ stability region). -/
theorem erratum_line238_unstable_periodTwo_half :
    let p₁ := fixedPoint1Coord paperAlpha paperBeta 0 (1 / 2)
    let p₂ := fixedPoint2Coord paperAlpha paperBeta 0 (1 / 2)
    Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 (1 / 2))
        (planeVec p₁ p₂) = 2 ∧
      ¬ IsDiscreteLyapunovStable ((filteredHenonMap paperAlpha paperBeta 0 (1 / 2))^[2])
        (planeVec p₁ p₂) := by
  have h := erratum_line238_exists_unstable_periodTwo_c0_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact ⟨h.1, h.2.2.2.2.2⟩

/-- Every minimal period-2 point of `filteredHenonMap paperAlpha paperBeta 0 c₁` (`c₁ ≠ 0`) is
Lyapunov-unstable under `F^[2]`. -/
theorem not_exists_stable_periodTwo_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 c₁) x = 2) :
    ¬ IsDiscreteLyapunovStable ((filteredHenonMap paperAlpha paperBeta 0 c₁)^[2]) x := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfp := (Function.minimalPeriod_eq_prime_iff.mp hx).1.eq
  obtain ⟨_, hgt⟩ := eig_p1_c0_zero_gt_one hc₁
  let M := diag2Matrix (-2 * c₁ ^ 2 * x 0 + paperBeta) (-2 * c₁ ^ 2 * x 1 + paperBeta)
  have hfd := hasFDerivAt_iterate_two_filteredHenonMap_c0_zero paperAlpha paperBeta c₁ x
  have hrad : 1 < matrixMaxEigModulus M := by
    rw [matrixMaxEigModulus_diag2Matrix]
    rcases (minimalPeriod_two_filteredHenonMap_c0_zero_iff hc₁
        (fixedPointDisc_paper_pos 0 c₁)).mp hx with hx_eq | hx_eq <;> rw [hx_eq]
    · rw [planeVec_zero]; exact lt_max_of_lt_left (hgt.trans_le (le_abs_self _))
    · rw [planeVec_one]; exact lt_max_of_lt_right (hgt.trans_le (le_abs_self _))
  exact not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus hfp hfd hrad

end DecouplingC0Zero

/-! ### 4. $\bm{P}_2$ Stability Threshold and Stable Period-4 Orbit at $c_0 = 0$ -/

section PeriodFourC0Zero

/-- Spectral radius of the Jacobian of `filteredHenonMap paperAlpha paperBeta 0 c₁` at
`fixedPoint2 paperAlpha paperBeta 0 c₁` (`c₁ ≠ 0`) expressed via `quadSpectralRadius`. -/
lemma matrixMaxEigModulus_fixedPoint2_c0_zero_eq {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    matrixMaxEigModulus
        (filteredHenonJacobian paperBeta 0 c₁ (fixedPoint2 paperAlpha paperBeta 0 c₁)) =
      quadSpectralRadius 0
        (2 * c₁ ^ 2 * fixedPoint2Coord paperAlpha paperBeta 0 c₁ - paperBeta) := by
  have h2p2 := two_mul_sq_mul_fixedPoint2Coord_add (α := paperAlpha) (β := paperBeta)
    (by simpa using hc₁ : (0 : ℝ) + c₁ ≠ 0)
  have hdet : (filteredHenonJacobian paperBeta 0 c₁
      (fixedPoint2 paperAlpha paperBeta 0 c₁)).det =
      Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1 := by
    rw [Matrix.det_fin_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one, fixedPoint2_zero,
      fixedPoint2_one]
    linarith [show (0 + c₁) ^ 2 = c₁ ^ 2 by ring]
  have htr : (filteredHenonJacobian paperBeta 0 c₁
      (fixedPoint2 paperAlpha paperBeta 0 c₁)).trace = 0 := by
    rw [Matrix.trace_fin_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_one_one]
    simp
  have hrhs : 2 * c₁ ^ 2 * fixedPoint2Coord paperAlpha paperBeta 0 c₁ - paperBeta =
      Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1 := by
    linarith [show (0 + c₁) ^ 2 = c₁ ^ 2 by ring]
  rw [matrixMaxEigModulus_def, htr, neg_zero, hdet, hrhs]

/-- At `(paperAlpha, paperBeta, 0, c₁)` (`c₁ ≠ 0`), the spectral radius of the Jacobian at
`fixedPoint2` is `< 1` if and only if `c₁ ^ 2 < 351 / 560`, and `> 1` if and only if
`351 / 560 < c₁ ^ 2`. -/
theorem p2_stability_threshold_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    (quadSpectralRadius 0
        (2 * c₁ ^ 2 * fixedPoint2Coord paperAlpha paperBeta 0 c₁ - paperBeta) < 1 ↔
      c₁ ^ 2 < 351 / 560) ∧
    (1 < quadSpectralRadius 0
        (2 * c₁ ^ 2 * fixedPoint2Coord paperAlpha paperBeta 0 c₁ - paperBeta) ↔
      351 / 560 < c₁ ^ 2) := by
  have hc01 : (0 : ℝ) + c₁ ≠ 0 := by simpa using hc₁
  have hdisc_pos := fixedPointDisc_paper_pos 0 c₁
  have hdisc_val : fixedPointDisc paperAlpha paperBeta 0 c₁ = 49 / 100 + 28 / 5 * c₁ ^ 2 := by
    rw [fixedPointDisc_def, paperAlpha_def, paperBeta_def]; ring
  have h2p2 := two_mul_sq_mul_fixedPoint2Coord_add (α := paperAlpha) (β := paperBeta) hc01
  have hB_eq : 2 * c₁ ^ 2 * fixedPoint2Coord paperAlpha paperBeta 0 c₁ - paperBeta =
      Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1 := by
    linarith [show (0 + c₁) ^ 2 = c₁ ^ 2 by ring]
  have hs_pos := Real.sqrt_pos.mpr hdisc_pos
  rw [hB_eq]
  constructor
  · rw [quadSpectralRadius_lt_one_iff]
    have h1 : 1 + 0 + (Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1) > 0 := by
      linarith
    have h2 : 1 - 0 + (Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1) > 0 := by
      linarith
    simp only [h1, h2, true_and]
    rw [sub_lt_iff_lt_add, one_add_one_eq_two, Real.sqrt_lt' (by norm_num), hdisc_val]
    constructor <;> intro h <;> linarith
  · by_cases hB : Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1 ≤ 0
    · have hrad_lt : quadSpectralRadius 0
          (Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1) < 1 := by
        rw [quadSpectralRadius_lt_one_iff]; refine ⟨by linarith, by linarith, by linarith⟩
      have hd_le : fixedPointDisc paperAlpha paperBeta 0 c₁ ≤ 1 := by
        calc _ = Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) ^ 2 :=
              (Real.sq_sqrt hdisc_pos.le).symm
          _ ≤ 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
          _ = 1 := one_pow 2
      rw [hdisc_val] at hd_le; constructor <;> intro h <;> linarith
    · have hB_pos := not_le.mp hB
      have hdisc_q : (0 : ℝ) ^ 2 - 4 * (Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1) <
          0 := by linarith
      rw [quadSpectralRadius_disc_neg hdisc_q, Real.lt_sqrt (by norm_num),
        show (1 : ℝ) ^ 2 < Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) - 1 ↔
          2 < Real.sqrt (fixedPointDisc paperAlpha paperBeta 0 c₁) by
          norm_num; constructor <;> intro h <;> linarith,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_lt_sqrt_iff (by norm_num), hdisc_val]
      constructor <;> intro h <;> linarith

private lemma fixed_and_fderiv_fixedPoint2_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    filteredHenonMap paperAlpha paperBeta 0 c₁ (fixedPoint2 paperAlpha paperBeta 0 c₁) =
        fixedPoint2 paperAlpha paperBeta 0 c₁ ∧
      HasFDerivAt (filteredHenonMap paperAlpha paperBeta 0 c₁)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (filteredHenonJacobian paperBeta 0 c₁ (fixedPoint2 paperAlpha paperBeta 0 c₁)))
        (fixedPoint2 paperAlpha paperBeta 0 c₁) :=
  ⟨Function.mem_fixedPoints_iff.mp
      (fixedPoint2_mem_fixedPoints (by simpa using hc₁) (fixedPointDisc_paper_pos 0 c₁).le),
    hasFDerivAt_filteredHenonMap paperAlpha paperBeta 0 c₁ _⟩

/-- When `c₁ ≠ 0` and `c₁ ^ 2 < 351 / 560`, `fixedPoint2 paperAlpha paperBeta 0 c₁` is locally
exponentially stable under `filteredHenonMap paperAlpha paperBeta 0 c₁`. -/
theorem isDiscreteExpStable_fixedPoint2_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (hc_lt : c₁ ^ 2 < 351 / 560) :
    IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta 0 c₁)
      (fixedPoint2 paperAlpha paperBeta 0 c₁) := by
  obtain ⟨hfp, hfd⟩ := fixed_and_fderiv_fixedPoint2_c0_zero hc₁
  have hspec : matrixMaxEigModulus
      (filteredHenonJacobian paperBeta 0 c₁ (fixedPoint2 paperAlpha paperBeta 0 c₁)) < 1 := by
    rw [matrixMaxEigModulus_fixedPoint2_c0_zero_eq hc₁]
    exact (p2_stability_threshold_c0_zero hc₁).1.mpr hc_lt
  exact isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hfp hfd hspec

/-- When `c₁ ≠ 0` and `351 / 560 < c₁ ^ 2`, `fixedPoint2 paperAlpha paperBeta 0 c₁` is not
discrete Lyapunov stable under `filteredHenonMap paperAlpha paperBeta 0 c₁`. -/
theorem not_isDiscreteLyapunovStable_fixedPoint2_c0_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (hc_gt : 351 / 560 < c₁ ^ 2) :
    ¬ IsDiscreteLyapunovStable (filteredHenonMap paperAlpha paperBeta 0 c₁)
      (fixedPoint2 paperAlpha paperBeta 0 c₁) := by
  obtain ⟨hfp, hfd⟩ := fixed_and_fderiv_fixedPoint2_c0_zero hc₁
  have hspec : 1 < matrixMaxEigModulus
      (filteredHenonJacobian paperBeta 0 c₁ (fixedPoint2 paperAlpha paperBeta 0 c₁)) := by
    rw [matrixMaxEigModulus_fixedPoint2_c0_zero_eq hc₁]
    exact (p2_stability_threshold_c0_zero hc₁).2.mpr hc_gt
  exact not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus hfp hfd hspec

/-- Larger coordinate `a₀` of the explicit period-2 orbit of `quad1D paperAlpha paperBeta (9 / 10)`
(reduced parameter `μ = 2013 / 2000`, `4 * μ - 3 = 513 / 500`). -/
noncomputable def periodFourCoordA09 : ℝ :=
  (paperBeta / 2 + (1 + Real.sqrt (513 / 500)) / 2) / (9 / 10) ^ 2
/-- Definitional unfolding of `periodFourCoordA09`. -/
lemma periodFourCoordA09_def :
    periodFourCoordA09 = (paperBeta / 2 + (1 + Real.sqrt (513 / 500)) / 2) / (9 / 10) ^ 2 := rfl
/-- Smaller coordinate `b₀` of the explicit period-2 orbit of
`quad1D paperAlpha paperBeta (9 / 10)`. -/
noncomputable def periodFourCoordB09 : ℝ :=
  (paperBeta / 2 + (1 - Real.sqrt (513 / 500)) / 2) / (9 / 10) ^ 2
/-- Definitional unfolding of `periodFourCoordB09`. -/
lemma periodFourCoordB09_def :
    periodFourCoordB09 = (paperBeta / 2 + (1 - Real.sqrt (513 / 500)) / 2) / (9 / 10) ^ 2 := rfl
/-- Diagonal period-4 point `(a₀, a₀)` at `(paperAlpha, paperBeta, 0, 9 / 10)`. -/
noncomputable def periodFourPoint09 : EuclideanSpace ℝ (Fin 2) :=
  planeVec periodFourCoordA09 periodFourCoordA09
/-- Definitional unfolding of `periodFourPoint09`. -/
lemma periodFourPoint09_def :
    periodFourPoint09 = planeVec periodFourCoordA09 periodFourCoordA09 := rfl
@[simp, grind =] lemma periodFourPoint09_zero : periodFourPoint09 0 = periodFourCoordA09 := rfl
@[simp, grind =] lemma periodFourPoint09_one : periodFourPoint09 1 = periodFourCoordA09 := rfl

private lemma quad1D_periodFour09_swap :
    periodFourCoordA09 ≠ periodFourCoordB09 ∧
      quad1D paperAlpha paperBeta (9 / 10) periodFourCoordA09 = periodFourCoordB09 ∧
      quad1D paperAlpha paperBeta (9 / 10) periodFourCoordB09 = periodFourCoordA09 := by
  have hs_pos : 0 < Real.sqrt (513 / 500) := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt (513 / 500) ^ 2 = 513 / 500 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [periodFourCoordA09_def, periodFourCoordB09_def]
    intro h; have := (div_left_inj₀ (by norm_num : (9 / 10 : ℝ) ^ 2 ≠ 0)).mp h; linarith
  · rw [quad1D_def, periodFourCoordA09_def, periodFourCoordB09_def, paperAlpha_def, paperBeta_def]
    ring_nf; rw [hs_sq]; linarith
  · rw [quad1D_def, periodFourCoordA09_def, periodFourCoordB09_def, paperAlpha_def, paperBeta_def]
    ring_nf; rw [hs_sq]; linarith

/-- Counterexample to Section 3.2, line 238 (`arXiv:2211.16964`): at
`(paperAlpha, paperBeta, 0, 9 / 10)`, `(9 / 10) ^ 2 > 351 / 560` makes `fixedPoint2`
Lyapunov-unstable, yet `filteredHenonMap` admits the locally exponentially stable period-4 point
`periodFourPoint09 = planeVec periodFourCoordA09 periodFourCoordA09` with 4-step multiplier
`4 * (1 - 2013 / 2000) = -13 / 500`. -/
theorem erratum_line238_stable_periodFour_c0_zero :
    let F := filteredHenonMap paperAlpha paperBeta 0 (9 / 10)
    let μ : ℝ := (9 / 10) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2
    1 < matrixMaxEigModulus
        (filteredHenonJacobian paperBeta 0 (9 / 10) (fixedPoint2 paperAlpha paperBeta 0 (9 / 10))) ∧
      ¬ IsDiscreteLyapunovStable F (fixedPoint2 paperAlpha paperBeta 0 (9 / 10)) ∧
      μ = 2013 / 2000 ∧
      periodFourCoordA09 ≠ periodFourCoordB09 ∧
      quad1D paperAlpha paperBeta (9 / 10) periodFourCoordA09 = periodFourCoordB09 ∧
      quad1D paperAlpha paperBeta (9 / 10) periodFourCoordB09 = periodFourCoordA09 ∧
      Function.minimalPeriod F periodFourPoint09 = 4 ∧
      HasFDerivAt (F^[4]) (Matrix.toEuclideanCLM (𝕜 := ℝ) ((4 * (1 - μ)) • 1))
        periodFourPoint09 ∧
      matrixMaxEigModulus ((4 * (1 - μ)) • 1) < 1 ∧
      IsDiscreteExpStable (F^[4]) periodFourPoint09 := by
  dsimp only
  have hc9 : (9 / 10 : ℝ) ≠ 0 := by norm_num
  have hgt_thresh : (351 : ℝ) / 560 < (9 / 10) ^ 2 := by norm_num
  have hspec_p2 : 1 < matrixMaxEigModulus
      (filteredHenonJacobian paperBeta 0 (9 / 10)
        (fixedPoint2 paperAlpha paperBeta 0 (9 / 10))) := by
    rw [matrixMaxEigModulus_fixedPoint2_c0_zero_eq hc9]
    exact (p2_stability_threshold_c0_zero hc9).2.mpr hgt_thresh
  have hmu : (9 / 10 : ℝ) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2 = 2013 / 2000 := by
    rw [paperAlpha_def, paperBeta_def]; norm_num
  obtain ⟨hne, hab, hba⟩ := quad1D_periodFour09_swap
  have h4_eq (x : EuclideanSpace ℝ (Fin 2)) :
      (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))^[4] x =
        planeVec (quad1D paperAlpha paperBeta (9 / 10) (quad1D paperAlpha paperBeta (9 / 10) (x 0)))
          (quad1D paperAlpha paperBeta (9 / 10) (quad1D paperAlpha paperBeta (9 / 10) (x 1))) := by
    simpa [Function.iterate_succ_apply', Function.iterate_one] using
      iterate_two_mul_filteredHenonMap_c0_zero_apply paperAlpha paperBeta (9 / 10) x 2
  have hper2 : ¬ Function.IsPeriodicPt (filteredHenonMap paperAlpha paperBeta 0 (9 / 10)) (2 ^ 1)
      periodFourPoint09 := by
    rw [pow_one, Function.IsPeriodicPt, Function.IsFixedPt,
      iterate_two_filteredHenonMap_c0_zero_apply, periodFourPoint09_zero, periodFourPoint09_one,
      hab, periodFourPoint09_def, planeVec_ext, planeVec_zero, planeVec_one]
    rintro ⟨h0, _⟩; exact hne h0.symm
  have hper4 : Function.IsPeriodicPt (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
      (2 ^ (1 + 1)) periodFourPoint09 := by
    rw [show (2 ^ (1 + 1) : ℕ) = 4 by norm_num, Function.IsPeriodicPt, Function.IsFixedPt, h4_eq,
      periodFourPoint09_zero, periodFourPoint09_one, hab, hba, periodFourPoint09_def]
  have hmin4 : Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
      periodFourPoint09 = 4 :=
    have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by simpa using Function.minimalPeriod_eq_prime_pow hper2 hper4
  have hs_sq : Real.sqrt (513 / 500) ^ 2 = 513 / 500 := Real.sq_sqrt (by norm_num)
  have hda : HasDerivAt (quad1D paperAlpha paperBeta (9 / 10))
      (-(1 + Real.sqrt (513 / 500))) periodFourCoordA09 :=
    (hasDerivAt_quad1D paperAlpha paperBeta (9 / 10) periodFourCoordA09).congr_deriv
      (by rw [periodFourCoordA09_def, paperBeta_def]; ring)
  have hdb : HasDerivAt (quad1D paperAlpha paperBeta (9 / 10)) (-(1 - Real.sqrt (513 / 500)))
      (quad1D paperAlpha paperBeta (9 / 10) periodFourCoordA09) := by
    rw [hab]
    exact (hasDerivAt_quad1D paperAlpha paperBeta (9 / 10) periodFourCoordB09).congr_deriv
      (by rw [periodFourCoordB09_def, paperBeta_def]; ring)
  have hd_comp : HasDerivAt
      (fun t ↦ quad1D paperAlpha paperBeta (9 / 10) (quad1D paperAlpha paperBeta (9 / 10) t))
      (4 * (1 - ((9 / 10 : ℝ) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2)))
      periodFourCoordA09 := by
    refine (hdb.comp periodFourCoordA09 hda).congr_deriv ?_; rw [hmu]; ring_nf; rw [hs_sq]; norm_num
  have hfd4 : HasFDerivAt ((filteredHenonMap paperAlpha paperBeta 0 (9 / 10))^[4])
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((4 * (1 - ((9 / 10 : ℝ) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2))) • 1))
      periodFourPoint09 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        planeVec (quad1D paperAlpha paperBeta (9 / 10) (quad1D paperAlpha paperBeta (9 / 10) (y 0)))
          (quad1D paperAlpha paperBeta (9 / 10) (quad1D paperAlpha paperBeta (9 / 10) (y 1)))) =
        (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))^[4] := funext fun y ↦ (h4_eq y).symm
    rw [← hfun, ← diag2Matrix_eq_smul_one]
    exact hasFDerivAt_planeVec_decoupled (periodFourPoint09_zero ▸ hd_comp)
      (periodFourPoint09_one ▸ hd_comp)
  have hspec4 : matrixMaxEigModulus
      ((4 * (1 - ((9 / 10 : ℝ) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2))) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 := by
    rw [← diag2Matrix_eq_smul_one, matrixMaxEigModulus_diag2Matrix, max_self, hmu]; norm_num
  exact ⟨hspec_p2, not_isDiscreteLyapunovStable_fixedPoint2_c0_zero hc9 hgt_thresh,
    hmu, hne, hab, hba, hmin4, hfd4, hspec4,
    isDiscreteExpStable_of_matrixMaxEigModulus_lt_one
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hper4) hfd4 hspec4⟩

end PeriodFourC0Zero

end Papers.arxiv_2211_16964
