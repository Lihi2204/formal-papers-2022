module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Tien Dung, "Some identities for the
   Narayana polynomial and its derivatives", arXiv:2206.08949 (v1),
   https://arxiv.org/abs/2206.08949v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Semicircle.Moments
public import TauCeti.Probability.Distributions.Semicircle.PDF
public import TauCeti.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Narayana Polynomials and Semicircular Expectation Identities

Formalizes the definitions of Narayana numbers and Narayana polynomials together with the
unit-radius Wigner semicircle density, the semicircular expectation representation of Narayana
polynomials, and the semicircular integration-by-parts (Stein-type) identity from Nguyen Tien
Dung's preprint (arXiv:2206.08949v1).

## Main declarations

* `Papers.arxiv_2206_08949.narayanaNumber_cast_eq`,
  `Papers.arxiv_2206_08949.narayanaNumber_eq_div`: field-valued formula
  `N(r, k) = (1 / r) * C(r, k - 1) * C(r, k)` for `1 ≤ k ≤ r`.
* `Papers.arxiv_2206_08949.narayanaPoly`, `Papers.arxiv_2206_08949.narayanaPoly_def`,
  `Papers.arxiv_2206_08949.narayanaPoly_zero`, `Papers.arxiv_2206_08949.narayanaPoly_succ`,
  `Papers.arxiv_2206_08949.narayanaPoly_eq_modNarayanaPoly`,
  `Papers.arxiv_2206_08949.eval_narayanaPoly`, `Papers.arxiv_2206_08949.aeval_narayanaPoly`,
  `Papers.arxiv_2206_08949.eval_narayanaPoly_zero`,
  `Papers.arxiv_2206_08949.narayanaPoly_one`, `Papers.arxiv_2206_08949.narayanaPoly_two`,
  `Papers.arxiv_2206_08949.narayanaPoly_three`,
  `Papers.arxiv_2206_08949.natDegree_narayanaPoly`: the Narayana polynomial
  `\mathcal{N}_r(z) = \sum_{k=1}^r N(r, k) z^{k-1}` and its basic API.
* `Papers.arxiv_2206_08949.semicircleDensity`, `Papers.arxiv_2206_08949.semicircleDensity_def`,
  `Papers.arxiv_2206_08949.semicircleDensity_eq_semicirclePDFReal`,
  `Papers.arxiv_2206_08949.semicircleMeasure_eq_withDensity_semicircleDensity`,
  `Papers.arxiv_2206_08949.hasLaw_semicircleMeasure_of_pdf_eq`: the Wigner semicircle density
  `f(x) = (2 / \pi) \sqrt{1 - x^2}` on `[-1, 1]` and its law characterization.
* `Papers.arxiv_2206_08949.integral_one_add_add_two_mul_semicircleMeasure`,
  `Papers.arxiv_2206_08949.narayanaPoly_eval_eq_integral_semicircleMeasure`,
  `Papers.arxiv_2206_08949.narayanaPoly_eval_eq_expectation`,
  `Papers.arxiv_2206_08949.narayanaPoly_aeval_complex_eq_expectation`: semicircular expectation
  representation `\mathcal{N}_r(z) = \mathbb{E}[(1 + z + 2 \sqrt{z} X)^{r - 1}]` for `r ≥ 1`.
* `Papers.arxiv_2206_08949.hasDerivAt_one_sub_sq_mul_sqrt`,
  `Papers.arxiv_2206_08949.integral_mul_id_semicircleMeasure_eq_of_hasDerivAt`,
  `Papers.arxiv_2206_08949.expectation_mul_eq_third_expectation_deriv_of_hasDerivAt`,
  `Papers.arxiv_2206_08949.expectation_mul_eq_third_expectation_deriv`,
  `Papers.arxiv_2206_08949.expectation_complex_mul_eq_third_expectation_deriv`: semicircular
  integration-by-parts identity `\mathbb{E}[h(X) X] = (1 / 3) \mathbb{E}[h'(X) (1 - X^2)]`.

## Source correspondence

* `main.tex` (`arXiv:2206.08949v1`, Section 1 & Section 2):
  - Eq. (1): `narayanaNumber_cast_eq`, `narayanaNumber_eq_div`.
  - Eq. (2): `narayanaPoly` and its evaluation/degree lemmas.
  - Section 2 density & Eq. (6): `semicircleDensity`,
    `hasLaw_semicircleMeasure_of_pdf_eq`, `narayanaPoly_eval_eq_expectation`,
    `narayanaPoly_aeval_complex_eq_expectation`.
  - Lemma 1: `hasDerivAt_one_sub_sq_mul_sqrt`,
    `integral_mul_id_semicircleMeasure_eq_of_hasDerivAt`,
    `expectation_mul_eq_third_expectation_deriv`,
    `expectation_complex_mul_eq_third_expectation_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08949

open MeasureTheory ProbabilityTheory Real PaperLib
open scoped ENNReal Topology Interval

section Narayana

/-- In any characteristic-zero field `K`, `N(r, k) = (1 / r) * C(r, k - 1) * C(r, k)` for
`1 ≤ k ≤ r`. -/
theorem narayanaNumber_cast_eq (K : Type*) [Field K] [CharZero K] {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (Nat.narayanaNumber r k : K) =
      (1 / (r : K)) * ((r.choose (k - 1) : K) * (r.choose k : K)) := by
  have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (r : K) * (Nat.narayanaNumber r k : K) =
      (r.choose k : K) * (r.choose (k - 1) : K) := by
    exact_mod_cast Nat.mul_narayanaNumber hk1
  rw [one_div, inv_mul_eq_div, eq_div_iff hr0]
  linear_combination hmul

/-- Over `ℝ`, `N(r, k) = (1 / r) * C(r, k - 1) * C(r, k)` for `1 ≤ k ≤ r`. -/
theorem narayanaNumber_eq_div {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (Nat.narayanaNumber r k : ℝ) =
      (1 / (r : ℝ)) * ((r.choose (k - 1) : ℝ) * (r.choose k : ℝ)) :=
  narayanaNumber_cast_eq ℝ hk1 hkr

/-- The `r`-th Narayana polynomial `\mathcal{N}_r(X) = \sum_{k=1}^r N(r, k) X^{k - 1}`
(equal to `0` for `r = 0`). -/
noncomputable def narayanaPoly (r : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 1 r,
    Polynomial.C (Nat.narayanaNumber r k : ℝ) * Polynomial.X ^ (k - 1)

/-- Definitional expansion of `narayanaPoly`. -/
theorem narayanaPoly_def (r : ℕ) :
    narayanaPoly r =
      ∑ k ∈ Finset.Icc 1 r,
        Polynomial.C (Nat.narayanaNumber r k : ℝ) * Polynomial.X ^ (k - 1) :=
  rfl

@[simp]
theorem narayanaPoly_zero : narayanaPoly 0 = 0 := by
  simp [narayanaPoly_def]

/-- Range-indexed expansion of `narayanaPoly (r + 1)`. -/
theorem narayanaPoly_succ (r : ℕ) :
    narayanaPoly (r + 1) =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (Nat.narayanaNumber (r + 1) (k + 1) : ℝ) * Polynomial.X ^ k := by
  rw [narayanaPoly_def, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- For `r ≥ 1`, `narayanaPoly r` coincides with the modified Narayana polynomial
`Polynomial.modNarayanaPoly (r - 1)`. -/
theorem narayanaPoly_eq_modNarayanaPoly {r : ℕ} (hr : 1 ≤ r) :
    narayanaPoly r = Polynomial.modNarayanaPoly (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, narayanaPoly_succ, Polynomial.modNarayanaPoly_def]

/-- Evaluation of `narayanaPoly r` at a real point `z`. -/
theorem eval_narayanaPoly (r : ℕ) (z : ℝ) :
    (narayanaPoly r).eval z =
      ∑ k ∈ Finset.Icc 1 r, (Nat.narayanaNumber r k : ℝ) * z ^ (k - 1) := by
  rw [narayanaPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `narayanaPoly r` in an `ℝ`-algebra `A` at `z : A`. -/
theorem aeval_narayanaPoly {A : Type*} [CommRing A] [Algebra ℝ A] (r : ℕ) (z : A) :
    Polynomial.aeval z (narayanaPoly r) =
      ∑ k ∈ Finset.Icc 1 r, (Nat.narayanaNumber r k : A) * z ^ (k - 1) := by
  rw [narayanaPoly_def, map_sum]
  simp

/-- Evaluation of `narayanaPoly 0` at `z` is `0`. -/
theorem eval_narayanaPoly_zero (z : ℝ) : (narayanaPoly 0).eval z = 0 := by
  simp

@[simp]
theorem narayanaPoly_one : narayanaPoly 1 = 1 := by
  rw [narayanaPoly_eq_modNarayanaPoly le_rfl]
  simp

@[simp]
theorem narayanaPoly_two : narayanaPoly 2 = 1 + Polynomial.X := by
  rw [narayanaPoly_eq_modNarayanaPoly (by omega), show 2 - 1 = 1 by rfl,
    Polynomial.modNarayanaPoly_one]

@[simp]
theorem narayanaPoly_three : narayanaPoly 3 = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [narayanaPoly_eq_modNarayanaPoly (by omega), show 3 - 1 = 2 by rfl,
    Polynomial.modNarayanaPoly_two]

@[simp]
theorem natDegree_narayanaPoly {r : ℕ} (hr : 1 ≤ r) : (narayanaPoly r).natDegree = r - 1 := by
  rw [narayanaPoly_eq_modNarayanaPoly hr, Polynomial.natDegree_modNarayanaPoly]

end Narayana

section Density

/-- The unit-radius Wigner semicircle density supported on `[-1, 1]`, given by
`f(x) = (2 / \pi) \sqrt{1 - x^2}` for `-1 ≤ x ≤ 1` and `0` otherwise. -/
noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 then 2 / Real.pi * √(1 - x ^ 2) else 0

/-- Definitional expansion of `semicircleDensity`. -/
theorem semicircleDensity_def (x : ℝ) :
    semicircleDensity x = if -1 ≤ x ∧ x ≤ 1 then 2 / Real.pi * √(1 - x ^ 2) else 0 :=
  rfl

/-- `semicircleDensity` agrees everywhere with `TauCeti.Probability.semicirclePDFReal`. -/
theorem semicircleDensity_eq_semicirclePDFReal (x : ℝ) :
    semicircleDensity x = TauCeti.Probability.semicirclePDFReal x := by
  rw [semicircleDensity_def, TauCeti.Probability.semicirclePDFReal_apply]
  split_ifs with hx
  · rfl
  · have hx' : 1 - x ^ 2 ≤ 0 := by
      push Not at hx
      by_cases h1 : -1 ≤ x
      · have := hx h1
        nlinarith
      · push Not at h1
        nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hx', mul_zero]

/-- The unit-radius semicircle law equals Lebesgue measure weighted by `semicircleDensity`. -/
theorem semicircleMeasure_eq_withDensity_semicircleDensity :
    TauCeti.Probability.semicircleMeasure =
      MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (semicircleDensity x)) := by
  rw [TauCeti.Probability.semicircleMeasure_eq_withDensity]
  congr 1
  ext x
  rw [TauCeti.Probability.semicirclePDF_apply, semicircleDensity_eq_semicirclePDFReal]

/-- A real random variable whose Lebesgue density agrees almost everywhere with
`semicircleDensity` has the unit-radius semicircle law. -/
theorem hasLaw_semicircleMeasure_of_pdf_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) [MeasureTheory.HasPDF X P]
    (hpdf : MeasureTheory.pdf X P =ᵐ[MeasureTheory.volume]
      fun x ↦ ENNReal.ofReal (semicircleDensity x)) :
    ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P := by
  have h : ProbabilityTheory.HasLaw X
      (MeasureTheory.volume.withDensity (MeasureTheory.pdf X P)) P :=
    ProbabilityTheory.HasPDF.hasLaw
  rwa [MeasureTheory.withDensity_congr_ae hpdf,
    ← semicircleMeasure_eq_withDensity_semicircleDensity] at h

end Density

section ExpectationRepresentation

private lemma choose_mul_catalan_term_eq {n i m : ℕ} (hmi : m ≤ i) (hin : i ≤ n) :
    (n + 1) * (n.choose (2 * m) * (n - 2 * m).choose (i - m) * catalan m) =
      (n + 1).choose i * (i.choose (i - m) * (n + 1 - i).choose (m + 1)) := by
  rcases lt_or_ge n (2 * m) with hnm | hnm
  · have hlt : n + 1 - i < m + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hnm, Nat.choose_eq_zero_of_lt hlt]
    ring
  · have hpos1 : 0 < m + 1 := Nat.succ_pos m
    have hpos2 : 0 < (m + i).choose i := Nat.choose_pos (by omega)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpos1 hpos2)
    have hcat : (m + 1) * catalan m = (2 * m).choose m :=
      succ_mul_catalan_eq_centralBinom m
    have h1 : n.choose (2 * m) * (n - 2 * m).choose (i - m) =
        n.choose (m + i) * (m + i).choose (2 * m) := by
      have h := (Nat.choose_mul (n := n) (k := m + i) (s := 2 * m) (by omega)).symm
      rwa [show m + i - 2 * m = i - m by omega] at h
    have h2 : n.choose (m + i) * (m + i).choose i = n.choose i * (n - i).choose m := by
      have h := Nat.choose_mul (n := n) (k := m + i) (s := i) (by omega)
      rwa [show m + i - i = m by omega] at h
    have h3 : (m + i).choose (2 * m) * (2 * m).choose m = (m + i).choose m * i.choose m := by
      have h := Nat.choose_mul (n := m + i) (k := 2 * m) (s := m) (by omega)
      rwa [show 2 * m - m = m by omega, show m + i - m = i by omega] at h
    have h4 : (m + i).choose m = (m + i).choose i := by
      rw [← Nat.choose_symm (by omega : m ≤ m + i), show m + i - m = i by omega]
    have h5 : i.choose (i - m) = i.choose m := Nat.choose_symm hmi
    have h6 : (n + 1 - i).choose (m + 1) * (m + 1) = (n + 1 - i) * (n - i).choose m := by
      have h := (Nat.add_one_mul_choose_eq (n - i) m).symm
      rwa [show n - i + 1 = n + 1 - i by omega] at h
    have h7 : (n + 1).choose i * (n + 1 - i) = (n + 1) * n.choose i := by
      rw [← Nat.choose_succ_right_eq (n + 1) i, ← Nat.add_one_mul_choose_eq n i]
    calc
      (m + 1) * (m + i).choose i *
          ((n + 1) * (n.choose (2 * m) * (n - 2 * m).choose (i - m) * catalan m))
        = (n + 1) * ((n.choose (2 * m) * (n - 2 * m).choose (i - m)) *
            (m + i).choose i * ((m + 1) * catalan m)) := by ring
      _ = (n + 1) * ((n.choose (m + i) * (m + i).choose i) *
            ((m + i).choose (2 * m) * (2 * m).choose m)) := by
            rw [h1, hcat]; ring
      _ = (n + 1) * ((n.choose i * (n - i).choose m) *
            ((m + i).choose i * i.choose m)) := by rw [h2, h3, h4]
      _ = (m + i).choose i * (((n + 1).choose i * (n + 1 - i)) *
            i.choose m * (n - i).choose m) := by rw [h7]; ring
      _ = (m + i).choose i * ((n + 1).choose i *
            (i.choose m * ((n + 1 - i) * (n - i).choose m))) := by ring
      _ = (m + 1) * (m + i).choose i *
          ((n + 1).choose i * (i.choose (i - m) * (n + 1 - i).choose (m + 1))) := by
            rw [h5, ← h6]; ring

private lemma sum_choose_mul_catalan_eq_narayanaNumber {n i : ℕ} (hin : i ≤ n) :
    ∑ m ∈ Finset.range (i + 1),
        n.choose (2 * m) * (n - 2 * m).choose (i - m) * catalan m =
      Nat.narayanaNumber (n + 1) (i + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [Finset.mul_sum]
  have hvand : (n + 1).choose (i + 1) =
      ∑ m ∈ Finset.range (i + 1), i.choose (i - m) * (n + 1 - i).choose (m + 1) := by
    have h := Nat.add_choose_eq i (n + 1 - i) (i + 1)
    rw [show i + (n + 1 - i) = n + 1 by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ i.choose a * (n + 1 - i).choose b) (i + 1),
      Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), zero_mul, add_zero] at h
    rw [h, ← Finset.sum_range_reflect
      (fun a ↦ i.choose a * (n + 1 - i).choose (i + 1 - a)) (i + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show i + 1 - 1 - m = i - m by omega, show i + 1 - (i - m) = m + 1 by omega]
  have hmul : (n + 1) * Nat.narayanaNumber (n + 1) (i + 1) =
      (n + 1).choose (i + 1) * (n + 1).choose i :=
    Nat.mul_narayanaNumber (Nat.succ_pos i)
  rw [hmul, mul_comm, hvand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact choose_mul_catalan_term_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hin

private lemma sum_choose_mul_catalan_ring_eq {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (∑ m ∈ Finset.range (n + 1),
        (n.choose (2 * m) : R) * (catalan m : R) * z ^ m * (1 + z) ^ (n - 2 * m)) =
      ∑ i ∈ Finset.range (n + 1), (Nat.narayanaNumber (n + 1) (i + 1) : R) * z ^ i := by
  have hexp : ∀ m ∈ Finset.range (n + 1),
      (n.choose (2 * m) : R) * (catalan m : R) * z ^ m * (1 + z) ^ (n - 2 * m) =
        ∑ l ∈ Finset.range (n + 1),
          ((n.choose (2 * m) * (n - 2 * m).choose l * catalan m : ℕ) : R) *
            z ^ (m + l) := by
    intro m _
    rcases lt_or_ge n (2 * m) with hnm | hnm
    · simp [Nat.choose_eq_zero_of_lt hnm]
    · rw [add_comm 1 z, add_pow, Finset.mul_sum]
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
        (fun l hl ↦ ?_) (fun l _ ↦ ?_)
      · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hl
        simp [Nat.choose_eq_zero_of_lt hl.2]
      · push_cast
        rw [pow_add]
        ring
  rw [Finset.sum_congr rfl hexp,
    ← Finset.sum_product (Finset.range (n + 1)) (Finset.range (n + 1))
      (fun p : ℕ × ℕ ↦
        ((n.choose (2 * p.1) * (n - 2 * p.1).choose p.2 * catalan p.1 : ℕ) : R) *
          z ^ (p.1 + p.2))]
  let g : ℕ → ℕ → R := fun m l ↦
    ((n.choose (2 * m) * (n - 2 * m).choose l * catalan m : ℕ) : R) * z ^ (m + l)
  change (∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), g p.1 p.2) = _
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hfilter : (∑ p ∈ S, g p.1 p.2) =
      ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ≤ n), g p.1 p.2 := by
    refine (Finset.sum_filter_of_ne fun p _ hp ↦ ?_).symm
    by_contra hle
    push Not at hle
    dsimp only [g] at hp
    rcases lt_or_ge n (2 * p.1) with h1 | h1
    · rw [Nat.choose_eq_zero_of_lt h1] at hp
      simp at hp
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 * p.1 < p.2)] at hp
      simp at hp
  rw [hfilter]
  have hbij : (∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ≤ n), g p.1 p.2) =
      ∑ q ∈ S.filter (fun q ↦ q.2 ≤ q.1), g q.2 (q.1 - q.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 + p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.ext_iff] at h
      ext <;> omega
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      refine ⟨(q.2, q.1 - q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, ?_⟩
      ext <;> simp
      omega
    · intro p _
      simp
  rw [hbij, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hrow : (∑ m ∈ Finset.range (n + 1), if m ≤ i then g m (i - m) else 0) =
      ∑ m ∈ Finset.range (i + 1), g m (i - m) := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hrow]
  have hterm : (∑ m ∈ Finset.range (i + 1), g m (i - m)) =
      (∑ m ∈ Finset.range (i + 1),
        (n.choose (2 * m) * (n - 2 * m).choose (i - m) * catalan m : ℕ) : R) * z ^ i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [g, Nat.add_sub_cancel' hmi]
  rw [hterm, ← Nat.cast_sum, sum_choose_mul_catalan_eq_narayanaNumber hin]

private lemma sum_binomial_semicircleMoments_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {z w : K} (hw : w ^ 2 = z) :
    (∑ j ∈ Finset.range (n + 1),
        (n.choose j : K) * (2 * w) ^ j * (1 + z) ^ (n - j) *
          (if Even j then (catalan (j / 2) : K) * (4⁻¹ : K) ^ (j / 2) else 0)) =
      ∑ i ∈ Finset.range (n + 1), (Nat.narayanaNumber (n + 1) (i + 1) : K) * z ^ i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd : (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
      (n.choose j : K) * (2 * w) ^ j * (1 + z) ^ (n - j) *
        (if Even j then (catalan (j / 2) : K) * (4⁻¹ : K) ^ (j / 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : ¬ Even j := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hodd, add_zero]
  have heven : (∑ j ∈ (Finset.range (n + 1)).filter Even,
      (n.choose j : K) * (2 * w) ^ j * (1 + z) ^ (n - j) *
        (if Even j then (catalan (j / 2) : K) * (4⁻¹ : K) ^ (j / 2) else 0)) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose (2 * m) : K) * (catalan m : K) * z ^ m * (1 + z) ^ (n - 2 * m) := by
    have hsub : (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
        (n.choose (2 * m) : K) * (catalan m : K) * z ^ m * (1 + z) ^ (n - 2 * m)) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose (2 * m) : K) * (catalan m : K) * z ^ m * (1 + z) ^ (n - 2 * m) := by
      refine Finset.sum_filter_of_ne fun m _ hm ↦ ?_
      by_contra hle
      push Not at hle
      rw [Nat.choose_eq_zero_of_lt hle] at hm
      simp at hm
    rw [← hsub]
    refine (Finset.sum_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_range.mpr (by omega), even_two_mul m⟩
    · intro m₁ _ m₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by ring⟩
    · intro m _
      simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right m (by norm_num : 0 < 2)]
      have h4 : (2 * w) ^ (2 * m) * (4⁻¹ : K) ^ m = z ^ m := by
        rw [mul_pow, pow_mul, pow_mul, hw]
        have h24 : (2 : K) ^ 2 = 4 := by norm_num
        rw [h24, mul_comm ((4 : K) ^ m) (z ^ m), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
      calc
        (n.choose (2 * m) : K) * (catalan m : K) * z ^ m * (1 + z) ^ (n - 2 * m)
          = (n.choose (2 * m) : K) * (catalan m : K) *
              ((2 * w) ^ (2 * m) * (4⁻¹ : K) ^ m) * (1 + z) ^ (n - 2 * m) := by rw [h4]
        _ = (n.choose (2 * m) : K) * (2 * w) ^ (2 * m) * (1 + z) ^ (n - 2 * m) *
              ((catalan m : K) * (4⁻¹ : K) ^ m) := by ring
  rw [heven, sum_choose_mul_catalan_ring_eq]

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log z * (2 : ℂ)⁻¹) = Complex.log z := by
      ring
    rw [h2, Complex.exp_log hz]

/-- General semicircular expectation identity for `(1 + z + 2 * w * x) ^ (r - 1)` when
`w ^ 2 = z` over `ℝ`. -/
theorem integral_one_add_add_two_mul_semicircleMeasure {r : ℕ} (hr : 1 ≤ r) {z w : ℝ}
    (hw : w ^ 2 = z) :
    ∫ x, (1 + z + 2 * w * x) ^ (r - 1) ∂TauCeti.Probability.semicircleMeasure =
      (narayanaPoly r).eval z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, narayanaPoly_succ, ← Polynomial.coe_evalRingHom, map_sum]
  have hexp : (fun x : ℝ ↦ (1 + z + 2 * w * x) ^ n) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (2 * w) ^ j * (1 + z) ^ (n - j)) * x ^ j := by
    ext x
    rw [add_comm (1 + z) (2 * w * x), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, MeasureTheory.integral_finsetSum _ (fun j _ ↦
    (TauCeti.Probability.integrable_pow_semicircleMeasure j).const_mul _)]
  have hterm : (∑ j ∈ Finset.range (n + 1),
      ∫ x, ((n.choose j : ℝ) * (2 * w) ^ j * (1 + z) ^ (n - j)) * x ^ j
        ∂TauCeti.Probability.semicircleMeasure) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (2 * w) ^ j * (1 + z) ^ (n - j) *
          (if Even j then (catalan (j / 2) : ℝ) * (4⁻¹ : ℝ) ^ (j / 2) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right m (by norm_num : 0 < 2),
        TauCeti.Probability.integral_pow_two_mul_semicircleMeasure]
      rw [div_eq_mul_inv, inv_pow]
    · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
      simp [hnot, TauCeti.Probability.integral_pow_two_mul_add_one_semicircleMeasure]
  rw [hterm, sum_binomial_semicircleMoments_eq n hw]
  simp

/-- Semicircular expectation representation of `narayanaPoly r` for `r ≥ 1` and `z ≥ 0`
against `TauCeti.Probability.semicircleMeasure`. -/
theorem narayanaPoly_eval_eq_integral_semicircleMeasure {r : ℕ} (hr : 1 ≤ r) {z : ℝ}
    (hz : 0 ≤ z) :
    (narayanaPoly r).eval z =
      ∫ x, (1 + z + 2 * √z * x) ^ (r - 1) ∂TauCeti.Probability.semicircleMeasure :=
  (integral_one_add_add_two_mul_semicircleMeasure hr (Real.sq_sqrt hz)).symm

/-- Semicircular expectation representation
`\mathcal{N}_r(z) = \mathbb{E}[(1 + z + 2\sqrt{z} X)^{r-1}]` for any real random variable `X` with
the semicircle law, `r ≥ 1`, and `z ≥ 0`. -/
theorem narayanaPoly_eval_eq_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    (narayanaPoly r).eval z = ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 1) ∂P := by
  rw [narayanaPoly_eval_eq_integral_semicircleMeasure hr hz]
  have hm : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 1))
      TauCeti.Probability.semicircleMeasure :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 1)).aestronglyMeasurable
  exact (hX.integral_comp hm).symm

/-- Complex semicircular expectation representation
`\mathcal{N}_r(z) = \mathbb{E}[(1 + z + 2\sqrt{z} X)^{r-1}]` for any complex parameter `z : ℂ`
and `r ≥ 1`. -/
theorem narayanaPoly_aeval_complex_eq_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    Polynomial.aeval z (narayanaPoly r) =
      ∫ ω, (1 + z + 2 * Complex.sqrt z * (X ω : ℂ)) ^ (r - 1) ∂P := by
  have hm : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ (1 + z + 2 * Complex.sqrt z * (x : ℂ)) ^ (r - 1))
      TauCeti.Probability.semicircleMeasure :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (1 + z + 2 * Complex.sqrt z * (x : ℂ)) ^ (r - 1)).aestronglyMeasurable
  have hcomp : ∫ ω, (1 + z + 2 * Complex.sqrt z * (X ω : ℂ)) ^ (r - 1) ∂P =
      ∫ x : ℝ, (1 + z + 2 * Complex.sqrt z * (x : ℂ)) ^ (r - 1)
        ∂TauCeti.Probability.semicircleMeasure :=
    hX.integral_comp hm
  rw [hcomp]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, narayanaPoly_succ, map_sum]
  have hexp : (fun x : ℝ ↦ (1 + z + 2 * Complex.sqrt z * (x : ℂ)) ^ n) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * (2 * Complex.sqrt z) ^ j * (1 + z) ^ (n - j)) *
          ((x ^ j : ℝ) : ℂ) := by
    ext x
    rw [add_comm (1 + z) (2 * Complex.sqrt z * (x : ℂ)), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hexp, MeasureTheory.integral_finsetSum _ (fun j _ ↦
    (TauCeti.Probability.integrable_pow_semicircleMeasure j).ofReal.const_mul _)]
  have hterm : (∑ j ∈ Finset.range (n + 1),
      ∫ x : ℝ, ((n.choose j : ℂ) * (2 * Complex.sqrt z) ^ j * (1 + z) ^ (n - j)) *
        ((x ^ j : ℝ) : ℂ) ∂TauCeti.Probability.semicircleMeasure) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (2 * Complex.sqrt z) ^ j * (1 + z) ^ (n - j) *
          (if Even j then (catalan (j / 2) : ℂ) * (4⁻¹ : ℂ) ^ (j / 2) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
    congr 1
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right m (by norm_num : 0 < 2),
        TauCeti.Probability.integral_pow_two_mul_semicircleMeasure]
      push_cast
      rw [div_eq_mul_inv, inv_pow]
    · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
      simp [hnot, TauCeti.Probability.integral_pow_two_mul_add_one_semicircleMeasure]
  rw [hterm, sum_binomial_semicircleMoments_eq n (complex_sqrt_sq z)]
  simp

end ExpectationRepresentation

section IntegrationByParts

/-- Derivative of `t ↦ (1 - t ^ 2) * √(1 - t ^ 2)` on all of `ℝ`, including the endpoints
`t = ±1`. -/
theorem hasDerivAt_one_sub_sq_mul_sqrt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * √(1 - t ^ 2)) (-3 * x * √(1 - x ^ 2)) x := by
  rcases lt_trichotomy (x ^ 2) 1 with hx | hx | hx
  · have hpos : 0 < 1 - x ^ 2 := sub_pos.mpr hx
    have hu : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) ((-2 * x) / (2 * √(1 - x ^ 2))) x :=
      hu.sqrt hpos.ne'
    convert hu.mul hsqrt using 1
    have hsne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    rw [Real.sq_sqrt hpos.le]
    ring
  · have hzero : 1 - x ^ 2 = 0 := sub_eq_zero.mpr hx.symm
    rw [hzero, Real.sqrt_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [hzero, Real.sqrt_zero, mul_zero, sub_zero, smul_zero]
    have h1 : (fun h : ℝ ↦ h) =O[nhds 0] (fun h ↦ h) := Asymptotics.isBigO_refl _ _
    have h2 : (fun h : ℝ ↦ 3 * √3 * √|h|) =o[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff ℝ]
      exact (by fun_prop : Continuous fun h : ℝ ↦ 3 * √3 * √|h|).tendsto' 0 0 (by simp)
    have hprod : (fun h : ℝ ↦ h * (3 * √3 * √|h|)) =o[nhds 0] (fun h : ℝ ↦ h) := by
      simpa using h1.mul_isLittleO h2
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨1, one_pos, fun h hh ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt (1 - (x + h) ^ 2) 0 with hle | hpos
    · rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, abs_zero]
      exact abs_nonneg _
    · have hxabs : |x| = 1 := by
        rw [← Real.sqrt_sq_eq_abs, hx, Real.sqrt_one]
      have hbd1 : 1 - (x + h) ^ 2 ≤ 3 * |h| := by
        have hid : 1 - (x + h) ^ 2 = -h * (2 * x + h) := by
          calc
            1 - (x + h) ^ 2 = (1 - x ^ 2) - h * (2 * x + h) := by ring
            _ = -h * (2 * x + h) := by rw [hzero]; ring
        rw [hid]
        calc
          -h * (2 * x + h) ≤ |-h * (2 * x + h)| := le_abs_self _
          _ = |h| * |2 * x + h| := by rw [abs_mul, abs_neg]
          _ ≤ |h| * (2 * |x| + |h|) := by
              gcongr
              calc
                |2 * x + h| ≤ |2 * x| + |h| := abs_add_le _ _
                _ = 2 * |x| + |h| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |h| * (2 * 1 + 1) := by
              rw [hxabs]
              gcongr
          _ = 3 * |h| := by ring
      have hpos3 : 0 ≤ 3 * √3 * √|h| := by positivity
      calc
        |(1 - (x + h) ^ 2) * √(1 - (x + h) ^ 2)|
          = (1 - (x + h) ^ 2) * √(1 - (x + h) ^ 2) :=
              abs_of_pos (mul_pos hpos (Real.sqrt_pos.mpr hpos))
        _ ≤ (3 * |h|) * √(3 * |h|) := by gcongr
        _ = |h| * (3 * √3 * √|h|) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
              ring
        _ = |h * (3 * √3 * √|h|)| := by
              rw [abs_mul, abs_of_nonneg hpos3]
  · have hneg : 1 - x ^ 2 < 0 := sub_neg.mpr hx
    have hev : (fun t : ℝ ↦ (1 - t ^ 2) * √(1 - t ^ 2)) =ᶠ[nhds x] (fun _ ↦ 0) := by
      have hopen : IsOpen {t : ℝ | 1 - t ^ 2 < 0} :=
        isOpen_lt (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2) continuous_const
      filter_upwards [hopen.mem_nhds hneg] with t ht
      rw [Real.sqrt_eq_zero_of_nonpos ht.le, mul_zero]
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma integral_smul_one_mul_id_semicircleMeasure_eq_of_hasDerivAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    {h h' : ℝ → 𝕜}
    (hh : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh' : ContinuousOn h' (Set.Icc (-1) 1)) :
    ∫ x, h x * (x • (1 : 𝕜)) ∂TauCeti.Probability.semicircleMeasure =
      (1 / 3 : 𝕜) * ∫ x, h' x * (1 - (x • (1 : 𝕜)) ^ 2)
        ∂TauCeti.Probability.semicircleMeasure := by
  let v : ℝ → 𝕜 := fun t ↦ ((1 - t ^ 2) * √(1 - t ^ 2)) • (1 : 𝕜)
  let v' : ℝ → 𝕜 := fun x ↦ (-3 * x * √(1 - x ^ 2)) • (1 : 𝕜)
  have hv : ∀ x ∈ [[(-1 : ℝ), 1]], HasDerivAt v (v' x) x :=
    fun x _ ↦ (hasDerivAt_one_sub_sq_mul_sqrt x).smul_const (1 : 𝕜)
  have hu : ∀ x ∈ [[(-1 : ℝ), 1]], HasDerivAt h (h' x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact hh x hx
  have hu' : IntervalIntegrable h' MeasureTheory.volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num)]
  have hv' : IntervalIntegrable v' MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous v').intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd : h 1 * v 1 - h (-1) * v (-1) = 0 := by
    simp [v]
  rw [hbd, zero_sub] at hibp
  have hlhs : ∫ x in -1..1, h x * v' x =
      (-3 : ℝ) • ∫ x in -1..1, √(1 - x ^ 2) • (h x * (x • (1 : 𝕜))) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [v', Algebra.mul_smul_comm]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hrhs : ∫ x in -1..1, h' x * v x =
      ∫ x in -1..1, √(1 - x ^ 2) • (h' x * (1 - (x • (1 : 𝕜)) ^ 2)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [v]
    have hsq : (1 : 𝕜) - (x • (1 : 𝕜)) ^ 2 = (1 - x ^ 2) • (1 : 𝕜) := by
      rw [smul_pow, one_pow, sub_smul, one_smul]
    rw [hsq, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, mul_comm (1 - x ^ 2)]
  rw [hlhs, hrhs] at hibp
  have hint : ∫ x in -1..1, √(1 - x ^ 2) • (h x * (x • (1 : 𝕜))) =
      (1 / 3 : ℝ) • ∫ x in -1..1, √(1 - x ^ 2) • (h' x * (1 - (x • (1 : 𝕜)) ^ 2)) := by
    calc
      ∫ x in -1..1, √(1 - x ^ 2) • (h x * (x • (1 : 𝕜)))
        = (-1 / 3 : ℝ) • ((-3 : ℝ) •
            ∫ x in -1..1, √(1 - x ^ 2) • (h x * (x • (1 : 𝕜)))) := by
              rw [smul_smul]
              norm_num
      _ = (-1 / 3 : ℝ) • (- ∫ x in -1..1,
            √(1 - x ^ 2) • (h' x * (1 - (x • (1 : 𝕜)) ^ 2))) := by
              rw [hibp]
      _ = (1 / 3 : ℝ) • ∫ x in -1..1,
            √(1 - x ^ 2) • (h' x * (1 - (x • (1 : 𝕜)) ^ 2)) := by
              rw [smul_neg, ← neg_smul]
              norm_num
  rw [TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral,
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral, hint,
    smul_smul, mul_comm (2 / Real.pi) (1 / 3 : ℝ), ← smul_smul,
    Algebra.smul_def]
  simp [map_ofNat]

/-- Integration-by-parts identity for the unit-radius semicircle measure:
`\int h(x) x \, d\sigma(x) = (1 / 3) \int h'(x) (1 - x^2) \, d\sigma(x)` for any function `h`
differentiable on `[-1, 1]` with continuous derivative on `[-1, 1]`. -/
theorem integral_mul_id_semicircleMeasure_eq_of_hasDerivAt {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh' : ContinuousOn h' (Set.Icc (-1) 1)) :
    ∫ x, h x * x ∂TauCeti.Probability.semicircleMeasure =
      (1 / 3 : ℝ) * ∫ x, h' x * (1 - x ^ 2) ∂TauCeti.Probability.semicircleMeasure := by
  simpa using integral_smul_one_mul_id_semicircleMeasure_eq_of_hasDerivAt hh hh'

private lemma aestronglyMeasurable_semicircleMeasure_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ → E} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    MeasureTheory.AEStronglyMeasurable f TauCeti.Probability.semicircleMeasure := by
  classical
  have hm : Measurable ((Set.Icc (-1 : ℝ) 1).piecewise f fun _ ↦ (0 : E)) :=
    hf.measurable_piecewise continuousOn_const measurableSet_Icc
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_semicircleMeasure] with x hx
  exact Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self hx)

private lemma expectation_smul_one_mul_eq_third_expectation_deriv_of_hasDerivAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h h' : ℝ → 𝕜}
    (hh : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh' : ContinuousOn h' (Set.Icc (-1) 1)) :
    ∫ ω, h (X ω) * (X ω • (1 : 𝕜)) ∂P =
      (1 / 3 : 𝕜) * ∫ ω, h' (X ω) * (1 - (X ω • (1 : 𝕜)) ^ 2) ∂P := by
  have hcont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) :=
    fun x hx ↦ (hh x hx).continuousAt.continuousWithinAt
  have hm1 : MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ h x * (x • (1 : 𝕜)))
      TauCeti.Probability.semicircleMeasure :=
    aestronglyMeasurable_semicircleMeasure_of_continuousOn
      (hcont.mul (continuous_id.smul continuous_const).continuousOn)
  have hm2 : MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ h' x * (1 - (x • (1 : 𝕜)) ^ 2))
      TauCeti.Probability.semicircleMeasure :=
    aestronglyMeasurable_semicircleMeasure_of_continuousOn
      (hh'.mul (continuous_const.sub ((continuous_id.smul continuous_const).pow 2)).continuousOn)
  change ∫ ω, ((fun x : ℝ ↦ h x * (x • (1 : 𝕜))) ∘ X) ω ∂P =
    (1 / 3 : 𝕜) * ∫ ω, ((fun x : ℝ ↦ h' x * (1 - (x • (1 : 𝕜)) ^ 2)) ∘ X) ω ∂P
  rw [hX.integral_comp hm1, hX.integral_comp hm2]
  exact integral_smul_one_mul_id_semicircleMeasure_eq_of_hasDerivAt hh hh'

/-- Semicircular integration-by-parts identity
`\mathbb{E}[h(X) X] = (1 / 3) \mathbb{E}[h'(X) (1 - X^2)]` for a random variable `X` with the
semicircle law and a function `h` differentiable on `[-1, 1]` with continuous derivative `h'` on
`[-1, 1]`. -/
theorem expectation_mul_eq_third_expectation_deriv_of_hasDerivAt
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh' : ContinuousOn h' (Set.Icc (-1) 1)) :
    ∫ ω, h (X ω) * X ω ∂P = (1 / 3 : ℝ) * ∫ ω, h' (X ω) * (1 - X ω ^ 2) ∂P := by
  simpa using expectation_smul_one_mul_eq_third_expectation_deriv_of_hasDerivAt hX hh hh'

/-- Semicircular integration-by-parts identity
`\mathbb{E}[h(X) X] = (1 / 3) \mathbb{E}[h'(X) (1 - X^2)]` for any continuously
differentiable real function `h`. -/
theorem expectation_mul_eq_third_expectation_deriv
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ∫ ω, h (X ω) * X ω ∂P = (1 / 3 : ℝ) * ∫ ω, deriv h (X ω) * (1 - X ω ^ 2) ∂P :=
  expectation_mul_eq_third_expectation_deriv_of_hasDerivAt hX
    (fun x _ ↦ (hh.differentiable one_ne_zero x).hasDerivAt)
    (hh.continuous_deriv le_rfl).continuousOn

/-- Semicircular integration-by-parts identity
`\mathbb{E}[h(X) X] = (1 / 3) \mathbb{E}[h'(X) (1 - X^2)]` for any continuously
differentiable complex-valued function `h : ℝ → ℂ`. -/
theorem expectation_complex_mul_eq_third_expectation_deriv
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) :
    ∫ ω, h (X ω) * (X ω : ℂ) ∂P =
      (1 / 3 : ℂ) * ∫ ω, deriv h (X ω) * (1 - (X ω : ℂ) ^ 2) ∂P := by
  simpa [Complex.real_smul] using
    expectation_smul_one_mul_eq_third_expectation_deriv_of_hasDerivAt hX
      (fun x _ ↦ (hh.differentiable one_ne_zero x).hasDerivAt)
      (hh.continuous_deriv le_rfl).continuousOn

end IntegrationByParts

end Papers.arxiv_2206_08949
