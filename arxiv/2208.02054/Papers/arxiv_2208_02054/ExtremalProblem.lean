module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054 (2022-08-03),
https://arxiv.org/abs/2208.02054.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_02054.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Positivity

/-!
# Extremal Problem for Odd Univalent Polynomials and Closed-Form Representation

This module establishes the first two main theorems of Dmitrishin, Gray, Stokolos, and Tarasenko
(`arXiv:2208.02054`, `2022-08-03`):

1. **Coefficient transformations and boundary nonnegativity**:
   alternating-tail factorization of the boundary real part `Re(F_ℂ(exp (t * I)))` along the unit
   semicircle, bijective equivalence between alternating-tail and consecutive-sum coefficient
   relations, and boundary nonnegativity for `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly` and
   `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly`.
2. **Minimum value, uniqueness, and semidisc admissibility of the extremizer**:
   sharp lower bound
   `Papers.arxiv_2208_02054.extremalValue N ≤ Papers.arxiv_2208_02054.imagEvalAtI F` for
   `1 ≤ N`, uniqueness of `Papers.arxiv_2208_02054.extPolynomial N` at equality, proof via the
   maximum modulus principle that `Papers.arxiv_2208_02054.extPolynomial N` maps the open right
   unit semidisc into the open right half-plane, and characterization of
   `Papers.arxiv_2208_02054.semidiscMinValue N`.
3. **Closed-form rational representations**:
   the denominator polynomial `Papers.arxiv_2208_02054.extDenomPoly N`, cleared polynomial
   identities in `ℝ[X]` and rational complex evaluation formulas for
   `Papers.arxiv_2208_02054.extPolynomial N`, and the unit-circle evaluation formula for
   `Papers.arxiv_2208_02054.extDenomPoly N`.

## Main declarations

* `Papers.arxiv_2208_02054.oddCosineSum_alternatingTail_eq`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_iff_add_succ`,
  `Papers.arxiv_2208_02054.oddRealPoly_coeff_eq_alternatingTail_add`,
  `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly.re_exp_mul_I_nonneg`,
  `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly.re_exp_mul_I_nonneg`.
* `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddSemidiscRHPPoly`,
  `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddSemidiscRHPPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddSchlichtPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_exp_re`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_extPolynomial`,
  `Papers.arxiv_2208_02054.isOddTypicallyRealRotPoly_extPolynomial`,
  `Papers.arxiv_2208_02054.isLeast_imagEvalAtI_semidisc`,
  `Papers.arxiv_2208_02054.semidiscMinValue_eq`,
  `Papers.arxiv_2208_02054.isOddTypicallyRealRotPoly_eq_iff`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_eq_iff`.
* `Papers.arxiv_2208_02054.extDenomPoly`, `Papers.arxiv_2208_02054.extDenomPoly_def`,
  `Papers.arxiv_2208_02054.extDenomPoly_complex_eval`,
  `Papers.arxiv_2208_02054.extPolynomial_mul_denom_sq_eq_one`,
  `Papers.arxiv_2208_02054.extPolynomial_mul_denom_sq_eq_two`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_eq_one`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_eq_two`,
  `Papers.arxiv_2208_02054.extDenomPoly_complex_eval_exp_mul_I`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* `\label{sum}`, `\label{ca}`:
  `Papers.arxiv_2208_02054.oddCosineSum_alternatingTail_eq`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_iff_add_succ`,
  `Papers.arxiv_2208_02054.oddRealPoly_coeff_eq_alternatingTail_add`,
  `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly.re_exp_mul_I_nonneg`,
  `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly.re_exp_mul_I_nonneg`
  (together with `Papers.arxiv_2208_02054.imagEvalAtI_oddRealPoly_eq_alternatingTailCoeff` from
  `Defs`).
* `\label{01}`, `\label{extr2}`:
  `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddSemidiscRHPPoly`,
  `Papers.arxiv_2208_02054.extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddSemidiscRHPPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.eq_extPolynomial_of_isOddSchlichtPoly_of_imagEvalAtI_eq`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_exp_re`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_extPolynomial`,
  `Papers.arxiv_2208_02054.isOddTypicallyRealRotPoly_extPolynomial`,
  `Papers.arxiv_2208_02054.isLeast_imagEvalAtI_semidisc`,
  `Papers.arxiv_2208_02054.semidiscMinValue_eq`,
  `Papers.arxiv_2208_02054.isOddTypicallyRealRotPoly_eq_iff`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_eq_iff`.
* `\label{02}`, `\label{extr}`:
  `Papers.arxiv_2208_02054.extDenomPoly`, `Papers.arxiv_2208_02054.extDenomPoly_def`,
  `Papers.arxiv_2208_02054.extDenomPoly_complex_eval`,
  `Papers.arxiv_2208_02054.extPolynomial_mul_denom_sq_eq_one`,
  `Papers.arxiv_2208_02054.extPolynomial_mul_denom_sq_eq_two`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_eq_one`,
  `Papers.arxiv_2208_02054.extPolynomial_complex_eval_eq_two`,
  `Papers.arxiv_2208_02054.extDenomPoly_complex_eval_exp_mul_I`.

## Formalization Notes

* In `\label{01}`, the paper leaves `1 ≤ N` and the polynomial normalization/degree cap from
  Section 1 implicit; here these are explicit via `1 ≤ N` and `IsOddTypicallyRealRotPoly N F`.
  The proof of `\label{01}` also writes `0 < γ₁ < 1`, whereas admissible polynomials can have
  `1 ≤ γ₁` (e.g. `X - (1 / 3) X^3` at `N = 2` is schlicht with `γ₁ = 4 / 3`); only `0 < γ₁` is
  needed for the lower bound `J_N ≤ γ₁`, which is proved unconditionally.
* In `\label{02}`, the rational identities have removable singularities at the
  roots of `z^4 - 2 z^2 \cos(\pi / (N + 1)) + 1 = 0`; we record both the cleared polynomial
  identities in `ℝ[X]` and the complex evaluation formulas guarded by denominator nonvanishing.
-/

public section

namespace Papers.arxiv_2208_02054

open Metric Set
open scoped Polynomial Topology

/-! ### 1. Coefficient transformations and boundary nonnegativity -/

/-- Factorization of `Re(F_ℂ(exp (t * I)))` for `F = oddRealPoly N a` (`1 ≤ N`) as `cos t`
times the even cosine polynomial with alternating-tail coefficients `alternatingTailCoeff N a`.
-/
theorem oddCosineSum_alternatingTail_eq {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (t : ℝ) :
    (((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re =
      Real.cos t * (alternatingTailCoeff N a 0 +
        2 * ∑ k ∈ Finset.Icc 1 (N - 1),
          alternatingTailCoeff N a k * Real.cos (2 * (k : ℝ) * t)) := by
  rw [oddRealPoly_complex_eval_exp_re, oddCosineSum_eq_cos_mul_evenCosineSum hN a t]

/-- Bijective equivalence between the alternating-tail formula and the consecutive-sum relation
`a s = γ s + γ (s + 1)` (`s < N`) under the boundary convention `γ N = 0`. -/
theorem alternatingTailCoeff_iff_add_succ {N : ℕ} {a γ : ℕ → ℝ} (hγN : γ N = 0) :
    (∀ s ≤ N, γ s = alternatingTailCoeff N a s) ↔
      ∀ s < N, a s = γ s + γ (s + 1) := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [h s hs.le, h (s + 1) hs, alternatingTailCoeff_add_succ a hs]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s + m = N := ⟨N - s, by omega⟩
    induction m generalizing s with
    | zero =>
      have hsN : s = N := by omega
      subst hsN
      rw [hγN, alternatingTailCoeff_of_le a le_rfl]
    | succ m ih =>
      have hsN : s < N := by omega
      have hsucc : γ (s + 1) = alternatingTailCoeff N a (s + 1) :=
        ih (s + 1) (by omega) (by omega)
      have ha_eq : a s = γ s + γ (s + 1) := h s hsN
      have htail : alternatingTailCoeff N a s + alternatingTailCoeff N a (s + 1) = a s :=
        alternatingTailCoeff_add_succ a hsN
      linarith

/-- For `s < N`, the `(2 * s + 1)`-st coefficient of `oddRealPoly N a` equals the sum of
adjacent alternating tail coefficients `γ s + γ (s + 1)`. -/
theorem oddRealPoly_coeff_eq_alternatingTail_add {N s : ℕ} (a : ℕ → ℝ) (hs : s < N) :
    (oddRealPoly N a).coeff (2 * s + 1) =
      alternatingTailCoeff N a s + alternatingTailCoeff N a (s + 1) := by
  rw [oddRealPoly_coeff_two_mul_add_one, ite_eq_left hs,
    alternatingTailCoeff_add_succ a hs]

/-- Boundary nonnegativity of `Re(F_ℂ(exp (t * I)))` on `t ∈ [0, π / 2]` for every polynomial in
`Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly N`. -/
theorem IsOddSemidiscRHPPoly.re_exp_mul_I_nonneg {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSemidiscRHPPoly N F) :
    ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      0 ≤ ((F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re := by
  have hmaps := (isOddSemidiscRHPPoly_iff.mp hF).2
  have hcont : ContinuousOn (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) (Metric.closedBall 0 1) :=
    (F.map (algebraMap ℝ ℂ)).differentiable.continuous.continuousOn
  have hnonneg := Complex.re_exp_mul_I_nonneg_of_continuousOn_of_mapsTo_semidisc_rhp hcont hmaps
  intro t ht
  exact hnonneg t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩

/-- Boundary nonnegativity of `Re(F_ℂ(exp (t * I)))` on `t ∈ [0, π / 2]` for every polynomial in
`Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly N`. -/
theorem IsOddTypicallyRealRotPoly.re_exp_mul_I_nonneg {N : ℕ} {F : ℝ[X]}
    (hF : IsOddTypicallyRealRotPoly N F) :
    ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      0 ≤ ((F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re :=
  (isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly.mpr hF).re_exp_mul_I_nonneg

/-! ### 2. Optimality, uniqueness, and semidisc admissibility -/

/-- Lower bound `extremalValue N ≤ imagEvalAtI F` for every polynomial `F` of order `1 ≤ N` whose
rotation `z ↦ i * F_ℂ(-i * z)` is typically real. -/
theorem extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly {N : ℕ} {F : ℝ[X]}
    (hN : 1 ≤ N) (hF : IsOddTypicallyRealRotPoly N F) :
    extremalValue N ≤ imagEvalAtI F := by
  have hnorm : IsNormalizedOddRealPoly N F := (isOddTypicallyRealRotPoly_iff.mp hF).1
  have hre := hF.re_exp_mul_I_nonneg
  rcases isNormalizedOddRealPoly_iff.mp hnorm with ⟨a, ha0, rfl⟩
  have hpos : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      0 ≤ ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t) := by
    intro t ht
    have h := hre t ht
    rwa [oddRealPoly_complex_eval_exp_re] at h
  have hbound := (oddCosineSum_alternatingTail_lower_bound hN a ha0 hpos).2.2
  rwa [extremalValue_def, imagEvalAtI_oddRealPoly_eq_alternatingTailCoeff]

/-- Lower bound `extremalValue N ≤ imagEvalAtI F` for every polynomial `F` in
`Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly N` (`1 ≤ N`). -/
theorem extremalValue_le_imagEvalAtI_of_isOddSemidiscRHPPoly {N : ℕ} {F : ℝ[X]}
    (hN : 1 ≤ N) (hF : IsOddSemidiscRHPPoly N F) :
    extremalValue N ≤ imagEvalAtI F :=
  extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly hN
    (isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly.mp hF)

/-- Lower bound `extremalValue N ≤ imagEvalAtI F` for every normalized odd schlicht polynomial
`F` of order `N`. -/
theorem extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) :
    extremalValue N ≤ imagEvalAtI F :=
  extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly hF.one_le hF.isOddTypicallyRealRotPoly

/-- Uniqueness of the extremizer among `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly N`
(`1 ≤ N`): any admissible polynomial attaining `imagEvalAtI F = extremalValue N` equals
`extPolynomial N`. -/
theorem eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq {N : ℕ} {F : ℝ[X]}
    (hN : 1 ≤ N) (hF : IsOddTypicallyRealRotPoly N F) (heq : imagEvalAtI F = extremalValue N) :
    F = extPolynomial N := by
  have hnorm : IsNormalizedOddRealPoly N F := (isOddTypicallyRealRotPoly_iff.mp hF).1
  have hre := hF.re_exp_mul_I_nonneg
  rcases isNormalizedOddRealPoly_iff.mp hnorm with ⟨a, ha0, rfl⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [extPolynomial_def, oddRealPoly_eq_iff]
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [ha0, extCoeff_zero le_rfl]
  · have hpos : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
        0 ≤ ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t) := by
      intro t ht
      have h := hre t ht
      rwa [oddRealPoly_complex_eval_exp_re] at h
    have hlow := oddCosineSum_alternatingTail_lower_bound hN a ha0 hpos
    have hγ0_pos : 0 < alternatingTailCoeff N a 0 := hlow.1
    have hQ_nonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1),
        (alternatingTailCoeff N a k / alternatingTailCoeff N a 0) *
          Real.cos ((k : ℝ) * θ) := hlow.2.1
    have hγ0_eq : alternatingTailCoeff N a 0 = extremalValue N := by
      rwa [← imagEvalAtI_oddRealPoly_eq_alternatingTailCoeff]
    have hc1 :
        alternatingTailCoeff N a 1 / alternatingTailCoeff N a 0 =
          Real.cos (Real.pi / (((N - 1 : ℕ) : ℝ) + 2)) := by
      have ha0_sum := alternatingTailCoeff_add_succ a (by omega : 0 < N)
      have hγ1_eq : alternatingTailCoeff N a 1 = 1 - extremalValue N := by linarith
      have hcos_pos : 0 < 1 + Real.cos (Real.pi / ((N : ℝ) + 1)) := by
        have h1 : extremalValue N = 1 / (1 + Real.cos (Real.pi / ((N : ℝ) + 1))) :=
          extremalValue_eq_one_div_one_add_cos N
        have hex_pos : 0 < extremalValue N := extremalValue_pos hN
        rw [h1] at hex_pos
        exact one_div_pos.mp hex_pos
      have hdiv_eq :
          (1 - 1 / (1 + Real.cos (Real.pi / ((N : ℝ) + 1)))) /
            (1 / (1 + Real.cos (Real.pi / ((N : ℝ) + 1)))) =
          Real.cos (Real.pi / ((N : ℝ) + 1)) := by
        have hcne : 1 + Real.cos (Real.pi / ((N : ℝ) + 1)) ≠ 0 := hcos_pos.ne'
        field_simp [hcne]
        ring
      have hNcast : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
        ring
      rw [hγ1_eq, hγ0_eq, extremalValue_eq_one_div_one_add_cos, hdiv_eq, hNcast]
    have huniq := Real.eq_egervarySzaszCoeff_of_cos_eq (by omega : 1 ≤ N - 1)
      (fun k ↦ alternatingTailCoeff N a k / alternatingTailCoeff N a 0) hQ_nonneg hc1
    have hγ_eq : ∀ k ≤ N, alternatingTailCoeff N a k =
        extremalValue N * Real.egervarySzaszCoeff (N - 1) k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [Real.egervarySzaszCoeff_zero, mul_one, hγ0_eq]
      · rcases eq_or_lt_of_le hk with rfl | hk_lt
        · rw [alternatingTailCoeff_of_le a le_rfl,
            Real.egervarySzaszCoeff_of_lt (by omega), mul_zero]
        · have hmem : k ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩
          have hk_div := huniq k hmem
          rw [div_eq_iff hγ0_pos.ne', hγ0_eq] at hk_div
          linarith
    rw [extPolynomial_def, oddRealPoly_eq_iff]
    intro s hs
    have hadd := alternatingTailCoeff_add_succ a hs
    rw [hγ_eq s hs.le, hγ_eq (s + 1) hs] at hadd
    rw [← hadd, ← mul_add, extCoeff_eq_egervarySzasz_add hs]

/-- Uniqueness of the extremizer among `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly N` (`1 ≤ N`).
-/
theorem eq_extPolynomial_of_isOddSemidiscRHPPoly_of_imagEvalAtI_eq {N : ℕ} {F : ℝ[X]}
    (hN : 1 ≤ N) (hF : IsOddSemidiscRHPPoly N F) (heq : imagEvalAtI F = extremalValue N) :
    F = extPolynomial N :=
  eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq hN
    (isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly.mp hF) heq

/-- Uniqueness of the extremizer among `Papers.arxiv_2208_02054.IsOddSchlichtPoly N`. -/
theorem eq_extPolynomial_of_isOddSchlichtPoly_of_imagEvalAtI_eq {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) (heq : imagEvalAtI F = extremalValue N) :
    F = extPolynomial N :=
  eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq hF.one_le
    hF.isOddTypicallyRealRotPoly heq

/-- Boundary real-part formula for `extPolynomial N` along the unit circle `exp (t * I)`:
`Re((extPolynomial N)_ℂ(exp (t * I)))` equals
`cos t * extremalValue N * egervarySzaszPoly (N - 1) (2 * t)`. -/
theorem extPolynomial_complex_eval_exp_re {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re =
      Real.cos t *
        (extremalValue N * Real.egervarySzaszPoly (N - 1) (2 * t)) := by
  rw [extPolynomial_def, oddCosineSum_alternatingTail_eq hN (extCoeff N) t,
    alternatingTailCoeff_extCoeff hN 0, Real.egervarySzaszCoeff_zero, mul_one,
    Real.egervarySzaszPoly_def]
  have hsum : ∑ k ∈ Finset.Icc 1 (N - 1),
        alternatingTailCoeff N (extCoeff N) k * Real.cos (2 * (k : ℝ) * t) =
      extremalValue N * ∑ k ∈ Finset.Icc 1 (N - 1),
        Real.egervarySzaszCoeff (N - 1) k * Real.cos ((k : ℝ) * (2 * t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [alternatingTailCoeff_extCoeff hN k]
    ring_nf
  rw [hsum]
  ring

/-- For every `1 ≤ N`, the extremal polynomial `extPolynomial N` maps the open right unit semidisc
into the open right half-plane. -/
theorem isOddSemidiscRHPPoly_extPolynomial {N : ℕ} (hN : 1 ≤ N) :
    IsOddSemidiscRHPPoly N (extPolynomial N) := by
  have hnorm : IsNormalizedOddRealPoly N (extPolynomial N) :=
    isNormalizedOddRealPoly_extPolynomial hN
  rw [isOddSemidiscRHPPoly_iff]
  refine ⟨hnorm, ?_⟩
  let f : ℂ → ℂ := fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-f z)
  let U : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re}
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hU_bounded : Bornology.IsBounded U := Metric.isBounded_ball.subset fun _ hz ↦ hz.1
  have hU_convex : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨convex_ball (0 : ℂ) 1 hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith [hx.2, hy.2]
  have hg_diff : Differentiable ℂ g :=
    ((extPolynomial N).map (algebraMap ℝ ℂ)).differentiable.neg.cexp
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re}
  have hK_closed : IsClosed K :=
    isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
  have hcl_sub : closure U ⊆ K :=
    closure_minimal (fun _ hz ↦ ⟨ball_subset_closedBall hz.1, hz.2.le⟩) hK_closed
  have hfrontier : ∀ z ∈ frontier U, ‖g z‖ ≤ 1 := by
    intro z hz
    have hz_cl : z ∈ K := hcl_sub hz.1
    have hz_not : z ∉ U := by
      rw [← hU_open.interior_eq]
      exact hz.2
    by_cases hre0 : z.re = 0
    · have hconj_z : starRingEnd ℂ z = -z :=
        Complex.ext (by simp [hre0]) (by simp)
      have hconj_f : starRingEnd ℂ (f z) = -f z := by
        dsimp [f]
        rw [← hnorm.eval_conj z, hconj_z, hnorm.eval_neg]
      have hf_re : (f z).re = 0 := by
        have hre_eq := congrArg Complex.re hconj_f
        simp only [Complex.conj_re, Complex.neg_re] at hre_eq
        linarith
      simp [g, Complex.norm_exp, hf_re]
    · have hz_pos : 0 < z.re := lt_of_le_of_ne hz_cl.2 (Ne.symm hre0)
      have hz_not_ball : z ∉ Metric.ball (0 : ℂ) 1 := fun hmem ↦ hz_not ⟨hmem, hz_pos⟩
      have hz_norm : ‖z‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp hz_cl.1)
          (not_lt.mp (mt mem_ball_zero_iff.mpr hz_not_ball))
      let t : ℝ := Complex.arg z
      have hz_exp : z = Complex.exp ((t : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        rw [hz_norm, Complex.ofReal_one, one_mul] at h
        exact h.symm
      have ht_mem : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz_cl.2)
      have hf_re : 0 ≤ (f z).re := by
        dsimp [f]
        rw [hz_exp, extPolynomial_complex_eval_exp_re hN t]
        exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ht_mem)
          (mul_nonneg (extremalValue_pos hN).le (Real.egervarySzaszPoly_nonneg (N - 1) (2 * t)))
      have hle : (-f z).re ≤ 0 := by simpa using hf_re
      rw [show ‖g z‖ = Real.exp (-f z).re from Complex.norm_exp (-f z)]
      exact Real.exp_le_one_iff.mpr hle
  have hle_one : ∀ z ∈ U, ‖g z‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bounded hg_diff.diffContOnCl hfrontier
      (subset_closure hz)
  intro z₀ hz₀
  change 0 < (f z₀).re
  have hz₀_le : ‖g z₀‖ ≤ 1 := hle_one z₀ hz₀
  have hf_nonneg : 0 ≤ (f z₀).re := by
    rw [show ‖g z₀‖ = Real.exp (-f z₀).re from Complex.norm_exp (-f z₀),
      Real.exp_le_one_iff, Complex.neg_re, neg_nonpos] at hz₀_le
    exact hz₀_le
  by_contra hnot
  have hf_re0 : (f z₀).re = 0 := le_antisymm (not_lt.mp hnot) hf_nonneg
  have hz₀_norm : ‖g z₀‖ = 1 := by
    simp [g, Complex.norm_exp, hf_re0]
  have hmax : IsMaxOn (norm ∘ g) U z₀ := fun w hw ↦ by
    change ‖g w‖ ≤ ‖g z₀‖
    rw [hz₀_norm]
    exact hle_one w hw
  have heq_U : Set.EqOn g (Function.const ℂ (g z₀)) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_convex.isPreconnected hU_open
      hg_diff.differentiableOn hz₀ hmax
  have heq_nhds : g =ᶠ[𝓝 z₀] Function.const ℂ (g z₀) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz₀) fun w hw ↦ heq_U hw
  have hg_const : g = Function.const ℂ (g z₀) :=
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      analyticOnNhd_const heq_nhds
  have hderiv_zero : deriv g 0 = 0 := by
    rw [hg_const]
    exact deriv_const 0 (g z₀)
  have hf_at : HasDerivAt f 1 0 := by
    have hd := (((extPolynomial N).map (algebraMap ℝ ℂ)).differentiable 0).hasDerivAt
    rwa [show deriv f 0 = 1 from hnorm.deriv_zero hN] at hd
  have hg_at : HasDerivAt g (Complex.exp (-f 0) * (-1)) 0 := hf_at.neg.cexp
  have hderiv_neg_one : deriv g 0 = -1 := by
    rw [hg_at.deriv, show f 0 = 0 from hnorm.eval_zero, neg_zero, Complex.exp_zero, one_mul]
  rw [hderiv_zero] at hderiv_neg_one
  norm_num at hderiv_neg_one

/-- For every `1 ≤ N`, the rotated extremal polynomial `z ↦ i * (extPolynomial N)_ℂ(-i * z)` is
typically real on `Metric.ball (0 : ℂ) 1`. -/
theorem isOddTypicallyRealRotPoly_extPolynomial {N : ℕ} (hN : 1 ≤ N) :
    IsOddTypicallyRealRotPoly N (extPolynomial N) :=
  isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly.mp
    (isOddSemidiscRHPPoly_extPolynomial hN)

/-- `extremalValue N` is the minimum value of `imagEvalAtI` on `IsOddSemidiscRHPPoly N` when
`1 ≤ N`. -/
theorem isLeast_imagEvalAtI_semidisc {N : ℕ} (hN : 1 ≤ N) :
    IsLeast (imagEvalAtI '' {F | IsOddSemidiscRHPPoly N F}) (extremalValue N) := by
  refine ⟨⟨extPolynomial N, isOddSemidiscRHPPoly_extPolynomial hN, imagEvalAtI_extPolynomial hN⟩,
    ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact extremalValue_le_imagEvalAtI_of_isOddSemidiscRHPPoly hN hF

/-- For `1 ≤ N`, the infimum `semidiscMinValue N` equals `extremalValue N`. -/
theorem semidiscMinValue_eq {N : ℕ} (hN : 1 ≤ N) :
    semidiscMinValue N = extremalValue N := by
  rw [semidiscMinValue_def]
  exact (isLeast_imagEvalAtI_semidisc hN).csInf_eq

/-- Characterization of the extremizer among
`Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly N` (`1 ≤ N`): `F = extPolynomial N` if and
only if `imagEvalAtI F = extremalValue N`. -/
theorem isOddTypicallyRealRotPoly_eq_iff {N : ℕ} {F : ℝ[X]} (hN : 1 ≤ N)
    (hF : IsOddTypicallyRealRotPoly N F) :
    F = extPolynomial N ↔ imagEvalAtI F = extremalValue N :=
  ⟨fun h ↦ by rw [h, imagEvalAtI_extPolynomial hN],
    fun h ↦ eq_extPolynomial_of_isOddTypicallyRealRotPoly_of_imagEvalAtI_eq hN hF h⟩

/-- Characterization of the extremizer among `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly N`
(`1 ≤ N`): `F = extPolynomial N` if and only if `imagEvalAtI F = extremalValue N`. -/
theorem isOddSemidiscRHPPoly_eq_iff {N : ℕ} {F : ℝ[X]} (hN : 1 ≤ N)
    (hF : IsOddSemidiscRHPPoly N F) :
    F = extPolynomial N ↔ imagEvalAtI F = extremalValue N :=
  ⟨fun h ↦ by rw [h, imagEvalAtI_extPolynomial hN],
    fun h ↦ eq_extPolynomial_of_isOddSemidiscRHPPoly_of_imagEvalAtI_eq hN hF h⟩

/-! ### 3. Closed-form polynomial and rational representations -/

/-- The quadratic-in-`X^2` denominator polynomial
$X^4 - 2\cos(\pi / (N + 1)) X^2 + 1$ appearing in the closed-form representation of
`Papers.arxiv_2208_02054.extPolynomial N`. -/
noncomputable def extDenomPoly (N : ℕ) : ℝ[X] :=
  Polynomial.X ^ 4 -
    Polynomial.C (2 * Real.cos (Real.pi / ((N : ℝ) + 1))) * Polynomial.X ^ 2 + 1

/-- Definitional formula for `Papers.arxiv_2208_02054.extDenomPoly`. -/
theorem extDenomPoly_def (N : ℕ) :
    extDenomPoly N =
      Polynomial.X ^ 4 -
        Polynomial.C (2 * Real.cos (Real.pi / ((N : ℝ) + 1))) * Polynomial.X ^ 2 + 1 := by
  rfl

/-- Complex evaluation formula for `Papers.arxiv_2208_02054.extDenomPoly`. -/
theorem extDenomPoly_complex_eval (N : ℕ) (z : ℂ) :
    ((extDenomPoly N).map (algebraMap ℝ ℂ)).eval z =
      z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1 := by
  rw [extDenomPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Complex.coe_algebraMap,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma poly_form2_ring_identity {R : Type*} [CommRing R] (w w_inv X Y N1 : R)
    (hw : w * w_inv = 1) :
    X *
        ((1 - w_inv * X ^ 2) ^ 2 *
            ((w - 1) * (N1 - (N1 + 1) * (w * X ^ 2) - w * (Y * X ^ 2)) +
              (1 - w * X ^ 2) * (1 + Y)) -
          (1 - w * X ^ 2) ^ 2 *
            ((w_inv - 1) * (N1 - (N1 + 1) * (w_inv * X ^ 2) - w_inv * (Y * X ^ 2)) +
              (1 - w_inv * X ^ 2) * (1 + Y))) =
      (w - w_inv) *
        (-(N1 * X * (X ^ 2 - 1) * ((1 - w * X ^ 2) * (1 - w_inv * X ^ 2))) +
          (1 - w) * (1 - w_inv) * X ^ 3 * (X ^ 2 + 1) * (Y + 1)) := by
  linear_combination (w - w_inv) * X ^ 3 * (X ^ 2 - 1) * (1 + Y) * hw

private lemma geom_sum_one_sub_mul (N : ℕ) (y : ℂ[X]) :
    (1 - y) * ∑ j ∈ Finset.range (N + 1), y ^ j = 1 - y ^ (N + 1) := by
  rw [mul_comm]
  exact geom_sum_mul_neg y (N + 1)

private lemma weighted_geom_sum_sq_mul (N : ℕ) (y : ℂ[X]) :
    (1 - y) ^ 2 * ∑ j ∈ Finset.range (N + 1), Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ j =
      Polynomial.C ((N : ℂ) + 1) - Polynomial.C ((N : ℂ) + 2) * y + y ^ (N + 2) := by
  let S0 : ℂ[X] := ∑ j ∈ Finset.range (N + 1), y ^ j
  let S1 : ℂ[X] := ∑ j ∈ Finset.range (N + 1), Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ j
  have hstep : (1 - y) * S1 = Polynomial.C ((N : ℂ) + 2) - S0 - y ^ (N + 1) := by
    rw [sub_mul, one_mul]
    have h1 : S1 = Polynomial.C ((N : ℂ) + 1) +
        ∑ j ∈ Finset.range N, Polynomial.C ((N - j : ℕ) : ℂ) * y ^ (j + 1) := by
      dsimp [S1]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : N + 1 - (j + 1) = N - j := by omega
      rw [hsub]
    have h2 : y * S1 =
        (∑ j ∈ Finset.range N, Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ (j + 1)) +
          y ^ (N + 1) := by
      dsimp [S1]
      rw [Finset.mul_sum, Finset.sum_range_succ]
      simp only [add_tsub_cancel_left, Nat.cast_one, Polynomial.C_1, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      · rw [← pow_succ']
    have hdiff : (∑ j ∈ Finset.range N, Polynomial.C ((N - j : ℕ) : ℂ) * y ^ (j + 1)) -
        (∑ j ∈ Finset.range N, Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ (j + 1)) =
        -∑ j ∈ Finset.range N, y ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hcast : ((N + 1 - j : ℕ) : ℂ) = ((N - j : ℕ) : ℂ) + 1 := by
        exact_mod_cast show N + 1 - j = (N - j) + 1 by omega
      rw [hcast, Polynomial.C_add, Polynomial.C_1]
      ring
    have hS0 : S0 = 1 + ∑ j ∈ Finset.range N, y ^ (j + 1) := by
      dsimp [S0]
      rw [Finset.sum_range_succ', pow_zero, add_comm]
    have hsub_val : S1 - y * S1 = Polynomial.C ((N : ℂ) + 2) - S0 - y ^ (N + 1) := by
      rw [h2, h1, show Polynomial.C ((N : ℂ) + 1) +
          (∑ j ∈ Finset.range N, Polynomial.C ((N - j : ℕ) : ℂ) * y ^ (j + 1)) -
          ((∑ j ∈ Finset.range N, Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ (j + 1)) +
            y ^ (N + 1)) =
          Polynomial.C ((N : ℂ) + 1) +
            ((∑ j ∈ Finset.range N, Polynomial.C ((N - j : ℕ) : ℂ) * y ^ (j + 1)) -
              ∑ j ∈ Finset.range N, Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ (j + 1)) -
            y ^ (N + 1) by ring, hdiff, hS0]
      simp only [Polynomial.C_add, Polynomial.C_ofNat, Polynomial.C_1]
      ring
    exact hsub_val
  calc
    (1 - y) ^ 2 * S1 = (1 - y) * ((1 - y) * S1) := by ring
    _ = (1 - y) * (Polynomial.C ((N : ℂ) + 2) - y ^ (N + 1)) - (1 - y) * S0 := by
      rw [hstep]
      ring
    _ = (1 - y) * (Polynomial.C ((N : ℂ) + 2) - y ^ (N + 1)) - (1 - y ^ (N + 1)) := by
      rw [geom_sum_one_sub_mul N y]
    _ = Polynomial.C ((N : ℂ) + 1) - Polynomial.C ((N : ℂ) + 2) * y + y ^ (N + 2) := by
      simp only [Polynomial.C_add, Polynomial.C_ofNat, Polynomial.C_1]
      rw [show y ^ (N + 2) = y * y ^ (N + 1) by rw [pow_succ']]
      ring

private lemma sin_pi_div_add_one_pos' {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.sin (Real.pi / ((N : ℝ) + 1)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

/-- Cleared polynomial closed form (second representation) in `ℝ[X]` for
`Papers.arxiv_2208_02054.extPolynomial N` (`1 ≤ N`). -/
theorem extPolynomial_mul_denom_sq_eq_two {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.C ((N : ℝ) + 1) * extDenomPoly N ^ 2 * extPolynomial N =
      -(Polynomial.C ((N : ℝ) + 1) * Polynomial.X * (Polynomial.X ^ 2 - 1) * extDenomPoly N) +
        Polynomial.C (4 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) * Polynomial.X ^ 3 *
          (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ (2 * N + 2) + 1) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  let δ : ℝ := Real.pi / ((N : ℝ) + 1)
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let w : ℂ := Complex.exp ((δ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_inv : w⁻¹ = Complex.exp (-(δ : ℂ) * Complex.I) := by
    dsimp [w]
    rw [← Complex.exp_neg, neg_mul]
  have hw_pow : w ^ (N + 1) = -1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have harg : ((N + 1 : ℕ) : ℂ) * ((δ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      have hden : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
      dsimp [δ]
      push_cast
      field_simp [hden]
    rw [harg, Complex.exp_pi_mul_I]
  have hwinv_pow : (w⁻¹) ^ (N + 1) = -1 := by
    rw [inv_pow, hw_pow, inv_neg, inv_one]
  have hw_add : w + w⁻¹ = (2 * Real.cos δ : ℂ) := by
    rw [hw_inv]
    dsimp [w]
    rw [Complex.exp_mul_I,
      show -(δ : ℂ) * Complex.I = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hw_sub : w - w⁻¹ = 2 * Complex.I * (Real.sin δ : ℂ) := by
    rw [hw_inv]
    dsimp [w]
    rw [Complex.exp_mul_I,
      show -(δ : ℂ) * Complex.I = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hsin_sq : (1 - w) * (1 - w⁻¹) = ((4 * Real.sin α ^ 2 : ℝ) : ℂ) := by
    have h2α : δ = 2 * α := by
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp [δ, α]
      field_simp [hden]
    have htrig : 2 - 2 * Real.cos δ = 4 * Real.sin α ^ 2 := by
      rw [h2α, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq α]
    calc
      (1 - w) * (1 - w⁻¹) = 1 + w * w⁻¹ - (w + w⁻¹) := by ring
      _ = 2 - (2 * Real.cos δ : ℂ) := by rw [mul_inv_cancel₀ hw_ne, hw_add]; norm_num
      _ = ((2 - 2 * Real.cos δ : ℝ) : ℂ) := by push_cast; ring
      _ = ((4 * Real.sin α ^ 2 : ℝ) : ℂ) := by rw [htrig]
  let u : ℂ[X] := Polynomial.C w * Polynomial.X ^ 2
  let v : ℂ[X] := Polynomial.C w⁻¹ * Polynomial.X ^ 2
  let D_C : ℂ[X] := (extDenomPoly N).map (algebraMap ℝ ℂ)
  have hD_C : D_C = (1 - u) * (1 - v) := by
    dsimp [D_C, u, v]
    rw [extDenomPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, Complex.coe_algebraMap]
    have hmul : (1 - Polynomial.C w * Polynomial.X ^ 2) *
        (1 - Polynomial.C w⁻¹ * Polynomial.X ^ 2) =
        Polynomial.X ^ 4 * Polynomial.C (w * w⁻¹) -
          Polynomial.C (w + w⁻¹) * Polynomial.X ^ 2 + 1 := by
      simp only [Polynomial.C_mul, Polynomial.C_add]
      ring
    rw [hmul, mul_inv_cancel₀ hw_ne, Polynomial.C_1, mul_one, hw_add]
    simp [δ]
  let S0 : ℂ[X] → ℂ[X] := fun y ↦ ∑ j ∈ Finset.range (N + 1), y ^ j
  let S1 : ℂ[X] → ℂ[X] := fun y ↦
    ∑ j ∈ Finset.range (N + 1), Polynomial.C ((N + 1 - j : ℕ) : ℂ) * y ^ j
  have hsin_k : ∀ k : ℕ,
      (2 * Complex.I) * (Real.sin ((k : ℝ) * δ) : ℂ) = w ^ k - (w⁻¹) ^ k := by
    intro k
    have hwk : w ^ k = Complex.exp ((((k : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hwk_inv : (w⁻¹) ^ k = Complex.exp (((-((k : ℝ) * δ) : ℝ) : ℂ) * Complex.I) := by
      rw [hw_inv, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hwk, hwk_inv, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  let F_C : ℂ[X] := (extPolynomial N).map (algebraMap ℝ ℂ)
  have hF_expand :
      Polynomial.C ((2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ)) * F_C =
        Polynomial.X *
          ((Polynomial.C (w - 1) * S1 u + S0 u) - (Polynomial.C (w⁻¹ - 1) * S1 v + S0 v)) := by
    have hterm : ∀ j ∈ Finset.range N,
        Polynomial.C ((2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ)) *
          (Polynomial.C (extCoeff N j : ℂ) * Polynomial.X ^ (2 * j + 1)) =
        Polynomial.X *
          ((Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C (w ^ (j + 1)) -
              Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C (w ^ j)) *
            Polynomial.X ^ (2 * j) -
          (Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ (j + 1)) -
              Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ j)) *
            Polynomial.X ^ (2 * j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsinδ_ne : Real.sin δ ≠ 0 := (sin_pi_div_add_one_pos' hN).ne'
      have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      have hext := extCoeff_eq_sin_div hj
      have hmul_real : ((N : ℝ) + 1) * Real.sin δ * extCoeff N j =
          ((N : ℝ) - (j : ℝ) + 1) * Real.sin ((((j + 1 : ℕ) : ℝ) * δ)) -
            ((N : ℝ) - (j : ℝ)) * Real.sin ((j : ℝ) * δ) := by
        rw [hext]
        have harg1 : ((j : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) = (((j + 1 : ℕ) : ℝ) * δ) := by
          dsimp [δ]; push_cast; ring
        have harg2 : (j : ℝ) * Real.pi / ((N : ℝ) + 1) = (j : ℝ) * δ := by dsimp [δ]; ring
        have hpiδ : Real.pi / ((N : ℝ) + 1) = δ := rfl
        rw [harg1, harg2, hpiδ]
        field_simp [hN1_ne, hsinδ_ne]
      have hmul_C :
          (2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ) * (extCoeff N j : ℂ) =
            ((N + 1 - j : ℕ) : ℂ) * (w ^ (j + 1) - (w⁻¹) ^ (j + 1)) -
              ((N - j : ℕ) : ℂ) * (w ^ j - (w⁻¹) ^ j) := by
        have hmul_C0 := congrArg (fun r : ℝ ↦ (2 * Complex.I) * (r : ℂ)) hmul_real
        simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.ofReal_one] at hmul_C0
        have hcast1 : ((N + 1 - j : ℕ) : ℂ) = (N : ℂ) - (j : ℂ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          ring
        have hcast2 : ((N - j : ℕ) : ℂ) = (N : ℂ) - (j : ℂ) := by
          rw [Nat.cast_sub hj.le]
        rw [hcast1, hcast2]
        calc
          (2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ) * (extCoeff N j : ℂ)
            = (2 * Complex.I) * (((N : ℂ) + 1) * (Real.sin δ : ℂ) * (extCoeff N j : ℂ)) := by
                ring
          _ = (2 * Complex.I) * (((N : ℂ) - (j : ℂ) + 1) * (Real.sin (((j + 1 : ℕ) : ℝ) * δ) : ℂ) -
                ((N : ℂ) - (j : ℂ)) * (Real.sin ((j : ℝ) * δ) : ℂ)) := by
                push_cast at hmul_C0 ⊢
                exact hmul_C0
          _ = ((N : ℂ) - (j : ℂ) + 1) * ((2 * Complex.I) * (Real.sin (((j + 1 : ℕ) : ℝ) * δ) : ℂ)) -
                ((N : ℂ) - (j : ℂ)) * ((2 * Complex.I) * (Real.sin ((j : ℝ) * δ) : ℂ)) := by ring
          _ = ((N : ℂ) - (j : ℂ) + 1) * (w ^ (j + 1) - (w⁻¹) ^ (j + 1)) -
                ((N : ℂ) - (j : ℂ)) * (w ^ j - (w⁻¹) ^ j) := by
                rw [hsin_k (j + 1), hsin_k j]
      rw [← mul_assoc, ← Polynomial.C_mul, hmul_C,
        show Polynomial.X ^ (2 * j + 1) = Polynomial.X * Polynomial.X ^ (2 * j) by rw [pow_succ']]
      simp only [Polynomial.C_sub, Polynomial.C_mul]
      ring
    have hsum_F : F_C = ∑ j ∈ Finset.range N,
        Polynomial.C (extCoeff N j : ℂ) * Polynomial.X ^ (2 * j + 1) := by
      dsimp [F_C]
      rw [extPolynomial_def, oddRealPoly_def, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hsum_F, Finset.mul_sum, Finset.sum_congr rfl hterm]
    have hsplit_sum :
        ∑ j ∈ Finset.range N, Polynomial.X *
          ((Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C (w ^ (j + 1)) -
              Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C (w ^ j)) * Polynomial.X ^ (2 * j) -
            (Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ (j + 1)) -
              Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ j)) * Polynomial.X ^ (2 * j)) =
        Polynomial.X *
          ((∑ j ∈ Finset.range (N + 1),
              (Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C (w ^ (j + 1)) -
                Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C (w ^ j)) * Polynomial.X ^ (2 * j)) -
            ∑ j ∈ Finset.range (N + 1),
              (Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ (j + 1)) -
                Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C ((w⁻¹) ^ j)) *
                Polynomial.X ^ (2 * j)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_range_succ _ N,
        Finset.sum_range_succ _ N]
      simp only [Nat.sub_self, Nat.cast_zero, Polynomial.C_0, zero_mul, sub_zero,
        add_tsub_cancel_left, Nat.cast_one, Polynomial.C_1, one_mul, hw_pow, hwinv_pow]
      simp [Polynomial.C_neg]
    have hpair : ∀ z0 : ℂ,
        ∑ j ∈ Finset.range (N + 1),
          (Polynomial.C ((N + 1 - j : ℕ) : ℂ) * Polynomial.C (z0 ^ (j + 1)) -
            Polynomial.C ((N - j : ℕ) : ℂ) * Polynomial.C (z0 ^ j)) * Polynomial.X ^ (2 * j) =
        Polynomial.C (z0 - 1) * S1 (Polynomial.C z0 * Polynomial.X ^ 2) +
          S0 (Polynomial.C z0 * Polynomial.X ^ 2) := by
      intro z0
      dsimp [S1, S0]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hcast : ((N - j : ℕ) : ℂ) = ((N + 1 - j : ℕ) : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hsub_C : Polynomial.C ((N - j : ℕ) : ℂ) =
          Polynomial.C ((N + 1 - j : ℕ) : ℂ) - 1 := by
        rw [hcast, Polynomial.C_sub, Polynomial.C_1]
      rw [hsub_C, mul_pow, ← Polynomial.C_pow, ← pow_mul, pow_succ, Polynomial.C_mul,
        Polynomial.C_sub, Polynomial.C_1]
      ring
    rw [hsplit_sum, hpair w, hpair w⁻¹]
  have hu_pow1 : u ^ (N + 1) = -Polynomial.X ^ (2 * N + 2) := by
    dsimp [u]
    rw [mul_pow, ← Polynomial.C_pow, hw_pow, Polynomial.C_neg, Polynomial.C_1, ← pow_mul,
      show 2 * (N + 1) = 2 * N + 2 by ring]
    ring
  have hu_pow2 : u ^ (N + 2) = -Polynomial.C w * Polynomial.X ^ (2 * N + 4) := by
    rw [pow_succ, hu_pow1]
    dsimp [u]
    rw [show 2 * N + 4 = (2 * N + 2) + 2 by ring, pow_add]
    ring
  have hv_pow1 : v ^ (N + 1) = -Polynomial.X ^ (2 * N + 2) := by
    dsimp [v]
    rw [mul_pow, ← Polynomial.C_pow, hwinv_pow, Polynomial.C_neg, Polynomial.C_1, ← pow_mul,
      show 2 * (N + 1) = 2 * N + 2 by ring]
    ring
  have hv_pow2 : v ^ (N + 2) = -Polynomial.C w⁻¹ * Polynomial.X ^ (2 * N + 4) := by
    rw [pow_succ, hv_pow1]
    dsimp [v]
    rw [show 2 * N + 4 = (2 * N + 2) + 2 by ring, pow_add]
    ring
  have hpart_u :
      (1 - u) ^ 2 * (Polynomial.C (w - 1) * S1 u + S0 u) =
        Polynomial.C (w - 1) * (Polynomial.C ((N : ℂ) + 1) - Polynomial.C ((N : ℂ) + 2) * u -
          Polynomial.C w * Polynomial.X ^ (2 * N + 4)) +
        (1 - u) * (1 + Polynomial.X ^ (2 * N + 2)) := by
    rw [mul_add, ← mul_assoc, mul_comm ((1 - u) ^ 2) (Polynomial.C (w - 1)), mul_assoc,
      weighted_geom_sum_sq_mul N u, hu_pow2,
      show (1 - u) ^ 2 * S0 u = (1 - u) * ((1 - u) * S0 u) by ring,
      geom_sum_one_sub_mul N u, hu_pow1]
    ring
  have hpart_v :
      (1 - v) ^ 2 * (Polynomial.C (w⁻¹ - 1) * S1 v + S0 v) =
        Polynomial.C (w⁻¹ - 1) * (Polynomial.C ((N : ℂ) + 1) - Polynomial.C ((N : ℂ) + 2) * v -
          Polynomial.C w⁻¹ * Polynomial.X ^ (2 * N + 4)) +
        (1 - v) * (1 + Polynomial.X ^ (2 * N + 2)) := by
    rw [mul_add, ← mul_assoc, mul_comm ((1 - v) ^ 2) (Polynomial.C (w⁻¹ - 1)), mul_assoc,
      weighted_geom_sum_sq_mul N v, hv_pow2,
      show (1 - v) ^ 2 * S0 v = (1 - v) * ((1 - v) * S0 v) by ring,
      geom_sum_one_sub_mul N v, hv_pow1]
    ring
  have hbig_C :
      Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) *
        (Polynomial.C ((N : ℂ) + 1) * D_C ^ 2 * F_C) =
      Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) *
        (-(Polynomial.C ((N : ℂ) + 1) * Polynomial.X * (Polynomial.X ^ 2 - 1) * D_C) +
          Polynomial.C ((4 * Real.sin α ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 3 *
            (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ (2 * N + 2) + 1)) := by
    have hC1 : Polynomial.C ((2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ)) =
        Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) * Polynomial.C ((N : ℂ) + 1) := by
      rw [← Polynomial.C_mul]
      congr 1
      ring
    have hLHS :
        Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) *
          (Polynomial.C ((N : ℂ) + 1) * D_C ^ 2 * F_C) =
        Polynomial.X *
          ((1 - v) ^ 2 * ((1 - u) ^ 2 * (Polynomial.C (w - 1) * S1 u + S0 u)) -
            (1 - u) ^ 2 * ((1 - v) ^ 2 * (Polynomial.C (w⁻¹ - 1) * S1 v + S0 v))) := by
      calc
        Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) *
            (Polynomial.C ((N : ℂ) + 1) * D_C ^ 2 * F_C)
          = D_C ^ 2 *
              (Polynomial.C ((2 * Complex.I) * ((N : ℂ) + 1) * (Real.sin δ : ℂ)) * F_C) := by
              rw [hC1]
              ring
        _ = D_C ^ 2 * (Polynomial.X *
              ((Polynomial.C (w - 1) * S1 u + S0 u) -
                (Polynomial.C (w⁻¹ - 1) * S1 v + S0 v))) := by
              rw [hF_expand]
        _ = Polynomial.X *
              ((1 - v) ^ 2 * ((1 - u) ^ 2 * (Polynomial.C (w - 1) * S1 u + S0 u)) -
                (1 - u) ^ 2 * ((1 - v) ^ 2 * (Polynomial.C (w⁻¹ - 1) * S1 v + S0 v))) := by
              rw [hD_C]
              ring
    rw [hLHS, hpart_u, hpart_v, hD_C, ← hw_sub, ← hsin_sq]
    have hww : Polynomial.C w * Polynomial.C w⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hw_ne, Polynomial.C_1]
    have hx4 : (Polynomial.X : ℂ[X]) ^ (2 * N + 4) =
        (Polynomial.X : ℂ[X]) ^ (2 * N + 2) * Polynomial.X ^ 2 := by
      rw [← pow_add]
    have hid := poly_form2_ring_identity (Polynomial.C w) (Polynomial.C w⁻¹) Polynomial.X
      (Polynomial.X ^ (2 * N + 2)) (Polynomial.C ((N : ℂ) + 1)) hww
    have hC2 : Polynomial.C ((N : ℂ) + 2) = Polynomial.C ((N : ℂ) + 1) + 1 := by
      rw [← Polynomial.C_1, ← Polynomial.C_add]
      congr 1
      ring
    dsimp [u, v]
    rw [hx4, hC2]
    simpa only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1] using hid
  have hcoeff_ne : Polynomial.C (2 * Complex.I * (Real.sin δ : ℂ)) ≠ 0 := by
    refine Polynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_)
    exact Complex.ofReal_ne_zero.mpr (sin_pi_div_add_one_pos' hN).ne'
  have hcancel := mul_left_cancel₀ hcoeff_ne hbig_C
  dsimp only [F_C, D_C, α] at hcancel
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow] at hcancel
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  exact hcancel

/-- Cleared polynomial closed form (first representation) in `ℝ[X]` for
`Papers.arxiv_2208_02054.extPolynomial N` (`1 ≤ N`). -/
theorem extPolynomial_mul_denom_sq_eq_one {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.C ((N : ℝ) + 1) * extDenomPoly N ^ 2 * extPolynomial N =
      Polynomial.X *
        (Polynomial.C (4 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) * Polynomial.X ^ 2 *
            (Polynomial.X ^ (2 * N + 2) * (1 + Polynomial.X ^ 2) +
              Polynomial.C (N : ℝ) * (1 - Polynomial.X ^ 2) + 2) +
          Polynomial.C ((N : ℝ) + 1) * (1 - Polynomial.X ^ 2) ^ 3) := by
  rw [extPolynomial_mul_denom_sq_eq_two hN, extDenomPoly_def]
  have hcos : 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 - 4 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    have harg : Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
      field_simp [hden]
    rw [harg, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (N : ℝ) + 2))]
  rw [hcos]
  simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_ofNat,
    Polynomial.C_1]
  ring

/-- Rational complex evaluation formula (first form) for
`Papers.arxiv_2208_02054.extPolynomial N` (`1 ≤ N`) away from the roots of
`Papers.arxiv_2208_02054.extDenomPoly N`. -/
theorem extPolynomial_complex_eval_eq_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1 ≠ 0) :
    ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z =
      z * (4 * z ^ 2 * (z ^ (2 * N + 2) * (1 + z ^ 2) + (N : ℂ) * (1 - z ^ 2) + 2) *
          (Real.sin (Real.pi / (2 * (N : ℝ) + 2)) : ℂ) ^ 2 +
        ((N : ℂ) + 1) * (1 - z ^ 2) ^ 3) /
        (((N : ℂ) + 1) *
          (z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1) ^ 2) := by
  have hev := congrArg (fun P : ℝ[X] ↦ (P.map (algebraMap ℝ ℂ)).eval z)
    (extPolynomial_mul_denom_sq_eq_one hN)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow] at hev
  rw [extDenomPoly_complex_eval] at hev
  have hN_ne : ((N : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
  have hden_ne : ((N : ℂ) + 1) *
      (z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1) ^ 2 ≠ 0 :=
    mul_ne_zero hN_ne (pow_ne_zero 2 hz)
  refine (eq_div_iff hden_ne).mpr ?_
  linear_combination hev

/-- Rational complex evaluation formula (second form) for
`Papers.arxiv_2208_02054.extPolynomial N` (`1 ≤ N`) away from the roots of
`Papers.arxiv_2208_02054.extDenomPoly N`. -/
theorem extPolynomial_complex_eval_eq_two {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1 ≠ 0) :
    ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z =
      -(z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1)) +
        4 * (Real.sin (Real.pi / (2 * (N : ℝ) + 2)) : ℂ) ^ 2 *
          (z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1) /
            (((N : ℂ) + 1) *
              (z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1) ^ 2)) := by
  have hev := congrArg (fun P : ℝ[X] ↦ (P.map (algebraMap ℝ ℂ)).eval z)
    (extPolynomial_mul_denom_sq_eq_two hN)
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow] at hev
  rw [extDenomPoly_complex_eval] at hev
  have hN_ne : ((N : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
  set d : ℂ := z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1
  set s : ℂ := (Real.sin (Real.pi / (2 * (N : ℝ) + 2)) : ℂ)
  have hd : d ≠ 0 := hz
  have hden_ne : ((N : ℂ) + 1) * d ^ 2 ≠ 0 := mul_ne_zero hN_ne (pow_ne_zero 2 hd)
  have hcomb :
      -(z * (z ^ 2 - 1) / d) +
          4 * s ^ 2 * (z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1) / (((N : ℂ) + 1) * d ^ 2)) =
        (-(((N : ℂ) + 1) * z * (z ^ 2 - 1) * d) +
            4 * s ^ 2 * z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1)) /
          (((N : ℂ) + 1) * d ^ 2) := by
    field_simp [hN_ne, hd]
  rw [hcomb]
  refine (eq_div_iff hden_ne).mpr ?_
  linear_combination hev

/-- Evaluation of `Papers.arxiv_2208_02054.extDenomPoly N` along `exp (t * I)`. -/
theorem extDenomPoly_complex_eval_exp_mul_I (N : ℕ) (t : ℝ) :
    ((extDenomPoly N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (2 * (t : ℂ) * Complex.I) *
        (2 * (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) := by
  rw [extDenomPoly_complex_eval]
  let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hz2 : z ^ 2 = Complex.exp (2 * (t : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz2_inv : Complex.exp (-(2 * (t : ℂ) * Complex.I)) = (z ^ 2)⁻¹ := by
    rw [hz2, Complex.exp_neg]
  have hsum : z ^ 2 + (z ^ 2)⁻¹ = (2 * Real.cos (2 * t) : ℂ) := by
    rw [← hz2_inv, hz2,
      show 2 * (t : ℂ) * Complex.I = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((2 * t : ℝ) : ℂ) * Complex.I) = ((-(2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hprod : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by rw [hz2]; exact Complex.exp_ne_zero _)
  calc
    z ^ 4 - 2 * z ^ 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) + 1
      = z ^ 2 * (z ^ 2 + (z ^ 2)⁻¹ - 2 * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ)) := by
          linear_combination -hprod
    _ = Complex.exp (2 * (t : ℂ) * Complex.I) *
          (2 * (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) := by
          rw [hsum, hz2]
          push_cast
          ring

end Papers.arxiv_2208_02054
