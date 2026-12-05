module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.JacobiEstimates
public import Papers.arxiv_2208_02891.WeightedSobolev

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import PaperLib.Analysis.SpecialFunctions.BesselUniform
import PaperLib.Analysis.SpecialFunctions.SchlaefliIntegral
import PaperLib.Analysis.SpecialFunctions.GammaBatir
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Dyadic-Shell Jacobi–Sobolev Decay Bound (`arXiv:2208.02891`)

This module proves the 1D weighted Sobolev-to-Jacobi coefficient decay inequality
`tsum_rpow_norm_sq_jacobi_le` under standard Lean axioms via a dyadic-shell decomposition of the
Fourier expansion:

* Near/upper Fourier frequency shells (`m ≤ q + 6`) are bounded using Bessel's inequality for
  `Polynomial.jacobiHilbertBasis` on `L²(jacobiMeasure α α)` together with orthogonality of
  complex exponentials on `[-1, 1]`.
* Low Fourier frequency tail shells (`q + 6 < m`) are bounded using the Fourier–Bessel identity,
  Batir's Gamma ratio estimate, and exponential sub-turning-point decay of `Real.besselJ`.

## Main declarations

* `Papers.arxiv_2208_02891.tsum_rpow_norm_sq_jacobi_le`: for `α ≥ 0` and `r > 1/2`, there exists
  `C > 0` such that `∑' k, (1 + k)^{2r} |⟪g, pTilde α k⟫_{w_α}|^2 ≤ C * ‖g‖_{H^r(𝕋)}^2` for all
  continuous `g : 𝕋 → ℂ` in `H^r(𝕋)`.
-/

public section

namespace Papers.arxiv_2208_02891

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section

/-! ### 1. Dyadic Frequency and Degree Shells -/

private def shellInt (q : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 ^ (q + 1) : ℤ)) (2 ^ (q + 1) : ℤ)).filter fun l ↦
    2 ^ q ≤ 1 + l.natAbs ∧ 1 + l.natAbs < 2 ^ (q + 1)

private lemma mem_shellInt_iff (q : ℕ) (l : ℤ) :
    l ∈ shellInt q ↔ 2 ^ q ≤ 1 + l.natAbs ∧ 1 + l.natAbs < 2 ^ (q + 1) := by
  rw [shellInt, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨_, hlt⟩
  have hle : (l.natAbs : ℤ) ≤ (2 ^ (q + 1) : ℤ) := by exact_mod_cast (by omega : l.natAbs ≤ _)
  rcases Int.natAbs_eq l with h | h <;> omega

private lemma log_two_eq_iff (q n : ℕ) (hn : 0 < n) :
    Nat.log 2 n = q ↔ 2 ^ q ≤ n ∧ n < 2 ^ (q + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by norm_num) n⟩
  · rintro ⟨hlo, hhi⟩; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hlt
      have hlt' := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      omega
    · have hpow : 2 ^ (q + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hgt
      have hle' := Nat.pow_log_le_self 2 hn.ne'
      omega

private lemma mem_shellInt_iff_log (q : ℕ) (l : ℤ) :
    l ∈ shellInt q ↔ Nat.log 2 (1 + l.natAbs) = q :=
  (mem_shellInt_iff q l).trans (log_two_eq_iff q (1 + l.natAbs) (by omega)).symm

private lemma card_shellInt_le (q : ℕ) : (shellInt q).card ≤ 2 ^ (q + 2) := by
  have hsub : shellInt q ⊆ Finset.Ico (-(2 ^ (q + 1) : ℤ)) (2 ^ (q + 1) : ℤ) := by
    intro l hl; rw [mem_shellInt_iff] at hl; rw [Finset.mem_Ico]
    have hlt : (l.natAbs : ℤ) < (2 ^ (q + 1) : ℤ) := by exact_mod_cast (by omega : l.natAbs < _)
    rcases Int.natAbs_eq l with h | h <;> omega
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ico] at hcard
  have hpow : (2 : ℤ) ^ (q + 1) - -(2 ^ (q + 1) : ℤ) = ((2 ^ (q + 2) : ℕ) : ℤ) := by
    push_cast; ring
  rwa [hpow, Int.toNat_natCast] at hcard

private lemma pairwiseDisjoint_shellInt :
    Pairwise (fun q₁ q₂ ↦ Disjoint (shellInt q₁) (shellInt q₂)) := by
  intro q₁ q₂ hne; rw [Finset.disjoint_left]; intro l hl₁ hl₂
  rw [mem_shellInt_iff_log] at hl₁ hl₂; exact hne (hl₁.symm.trans hl₂)

private def shellNat (m : ℕ) : Finset ℕ := Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)

private lemma mem_shellNat_iff (m k : ℕ) :
    k ∈ shellNat m ↔ 2 ^ m ≤ 1 + k ∧ 1 + k < 2 ^ (m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [shellNat, Finset.mem_Ico]; omega

private lemma mem_shellNat_iff_log (m k : ℕ) : k ∈ shellNat m ↔ Nat.log 2 (1 + k) = m :=
  (mem_shellNat_iff m k).trans (log_two_eq_iff m (1 + k) (by omega)).symm

private lemma pairwiseDisjoint_shellNat :
    Pairwise (fun m₁ m₂ ↦ Disjoint (shellNat m₁) (shellNat m₂)) := by
  intro m₁ m₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_shellNat_iff_log] at hk₁ hk₂; exact hne (hk₁.symm.trans hk₂)

private lemma range_subset_biUnion_shellNat (N : ℕ) :
    Finset.range N ⊆ (Finset.range (N + 1)).biUnion shellNat := by
  intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_biUnion]
  refine ⟨Nat.log 2 (1 + k), Finset.mem_range.mpr ?_, (mem_shellNat_iff_log _ k).mpr rfl⟩
  have h1 : Nat.log 2 (1 + k) < 2 ^ Nat.log 2 (1 + k) := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 (1 + k) ≤ 1 + k := Nat.pow_log_le_self 2 (by omega)
  omega

private lemma card_shellNat_le (m : ℕ) : (shellNat m).card ≤ 2 ^ m := by
  rw [shellNat, Nat.card_Ico]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

/-! ### 2. Complex Jacobi `L²` Bessel Inequality and Orthogonality on `[-1, 1]` -/

private lemma wAlpha_nonneg_of_mem_Icc {α y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ wAlpha α y := by
  rw [wAlpha_def]
  exact Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) α

private lemma wAlpha_le_one_of_mem_Icc {α y : ℝ} (hα : 0 ≤ α) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    wAlpha α y ≤ 1 := by
  rw [wAlpha_def]
  exact Real.rpow_le_one (by nlinarith [hy.1, hy.2]) (by nlinarith [sq_nonneg y]) hα

private lemma wAlpha_eq_jacobiWeight_Icc {α y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    wAlpha α y = Polynomial.jacobiWeight α α y := by
  rw [wAlpha_def, Polynomial.jacobiWeight_def,
    ← Real.mul_rpow (sub_nonneg.mpr hy.2) (by linarith [hy.1])]
  ring_nf

private lemma intervalIntegral_congr_Ioo_neg_one_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma measurable_jacobiWeight_symm (α : ℝ) :
    Measurable (Polynomial.jacobiWeight α α) := by
  have hfun : Polynomial.jacobiWeight α α = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ α := by
    ext x; exact Polynomial.jacobiWeight_def α α x
  rw [hfun]
  exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const α)

private lemma integral_jacobiMeasure_eq_intervalIntegral_complex (α : ℝ) (f : ℝ → ℂ) :
    ∫ x, f x ∂(Polynomial.jacobiMeasure α α) =
      ∫ x in (-1 : ℝ)..1, ((Polynomial.jacobiWeight α α x : ℝ) : ℂ) * f x := by
  rw [Polynomial.jacobiMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_jacobiWeight_symm α).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (Polynomial.jacobiWeight_nonneg α α (Set.Ioc_subset_Icc_self hx)),
    Complex.real_smul]

private lemma sum_shell_jacobi_coeff_sq_le {α : ℝ} (hα : 0 ≤ α) (m : ℕ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) :
    ∑ k ∈ shellNat m,
        ‖∫ y in (-1 : ℝ)..1,
          φ y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, ‖φ y‖ ^ 2 := by
  have hα' : -1 < α := by linarith
  have hfin : IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    Polynomial.isFiniteMeasure_jacobiMeasure hα' hα'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hmem : MemLp φ 2 (Polynomial.jacobiMeasure α α) := by
    refine MemLp.of_bound hφ.aestronglyMeasurable B ?_
    filter_upwards [Polynomial.ae_mem_Icc_jacobiMeasure α α] with y hy
    exact hB y hy
  let Φ : Lp ℂ 2 (Polynomial.jacobiMeasure α α) := hmem.toLp φ
  let b := Polynomial.jacobiHilbertBasis ℂ hα' hα'
  have hcoeff : ∀ k : ℕ, ⟪b k, Φ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        φ y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) := by
    intro k
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (∫ y, inner ℂ (b k y) (Φ y) ∂(Polynomial.jacobiMeasure α α)) =
        ∫ y, φ y * (((pTilde α k).eval y : ℝ) : ℂ) ∂(Polynomial.jacobiMeasure α α) := by
      refine integral_congr_ae ?_
      filter_upwards [Polynomial.coeFn_jacobiHilbertBasis ℂ hα' hα' k, hmem.coeFn_toLp]
        with y hbk hΦ
      have halg : ∀ t : ℝ, (algebraMap ℝ ℂ) t = (t : ℂ) := fun _ ↦ rfl
      rw [hbk, hΦ, RCLike.inner_apply, halg, Complex.conj_ofReal, pTilde_def]
    rw [hcongr, integral_jacobiMeasure_eq_intervalIntegral_complex]
    refine intervalIntegral_congr_Ioo_neg_one_one fun y hy ↦ ?_
    rw [wAlpha_eq_jacobiWeight hy]; ring
  have hbessel : ∑ k ∈ shellNat m, ‖⟪b k, Φ⟫_ℂ‖ ^ 2 ≤ ‖Φ‖ ^ 2 :=
    b.orthonormal.sum_inner_products_le Φ
  have hnorm_sq : ‖Φ‖ ^ 2 =
      ∫ y in (-1 : ℝ)..1, Polynomial.jacobiWeight α α y * ‖φ y‖ ^ 2 := by
    have hre : ‖Φ‖ ^ 2 = RCLike.re (inner ℂ Φ Φ) := (inner_self_eq_norm_sq Φ).symm
    rw [hre, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner Φ Φ)]
    have heq : (∫ y, RCLike.re (inner ℂ (Φ y) (Φ y)) ∂(Polynomial.jacobiMeasure α α)) =
        ∫ y, ‖φ y‖ ^ 2 ∂(Polynomial.jacobiMeasure α α) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hΦ
      rw [hΦ, RCLike.inner_apply, Complex.mul_conj', RCLike.re_eq_complex_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [heq, Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  have hint_w : IntervalIntegrable
      (fun y : ℝ ↦ Polynomial.jacobiWeight α α y * ‖φ y‖ ^ 2) volume (-1) 1 := by
    simpa [Polynomial.jacobiWeight_def] using
      Polynomial.intervalIntegrable_jacobiWeight_mul hα' hα'
        (hφ.norm.pow 2).continuousOn
  have hint_phi : IntervalIntegrable (fun y : ℝ ↦ ‖φ y‖ ^ 2) volume (-1) 1 :=
    (hφ.norm.pow 2).intervalIntegrable (-1) 1
  have hmono : ∫ y in (-1 : ℝ)..1, Polynomial.jacobiWeight α α y * ‖φ y‖ ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, ‖φ y‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_w hint_phi fun y hy ↦ ?_
    rw [← wAlpha_eq_jacobiWeight_Icc hy]
    exact mul_le_of_le_one_left (sq_nonneg _) (wAlpha_le_one_of_mem_Icc hα hy)
  calc ∑ k ∈ shellNat m,
        ‖∫ y in (-1 : ℝ)..1,
          φ y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2
      = ∑ k ∈ shellNat m, ‖⟪b k, Φ⟫_ℂ‖ ^ 2 := by simp_rw [hcoeff]
    _ ≤ ‖Φ‖ ^ 2 := hbessel
    _ = ∫ y in (-1 : ℝ)..1, Polynomial.jacobiWeight α α y * ‖φ y‖ ^ 2 := hnorm_sq
    _ ≤ ∫ y in (-1 : ℝ)..1, ‖φ y‖ ^ 2 := hmono

private lemma integral_exp_int_mul_two_pi_neg_one_one (n : ℤ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (y : ℂ)) =
      if n = 0 then (2 : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul,
      Complex.ofReal_ofNat, mul_one, ↓reduceIte]
  · have hc : Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have hr : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)
    rw [integral_exp_mul_complex hc]
    have h1 :
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have hm1 :
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((-1 : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [h1, hm1, sub_self, zero_div, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

private lemma integral_norm_sq_trigPoly_eq (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ y in (-1 : ℝ)..1,
        ‖∑ l ∈ S, a l *
          Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))‖ ^ 2 =
      2 * ∑ l ∈ S, ‖a l‖ ^ 2 := by
  let E : ℤ → ℝ → ℂ := fun l y ↦
    Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))
  have hE_mul : ∀ l₁ l₂ : ℤ, ∀ y : ℝ, E l₁ y * starRingEnd ℂ (E l₂ y) = E (l₁ - l₂) y := by
    intro l₁ l₂ y
    dsimp [E]
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * ((2 * Real.pi * (l₂ : ℝ) : ℝ) : ℂ) * (y : ℂ)) =
        -(Complex.I * ((2 * Real.pi * (l₂ : ℝ) : ℝ) : ℂ) * (y : ℂ)) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint : ∀ y : ℝ,
      ((‖∑ l ∈ S, a l * E l y‖ ^ 2 : ℝ) : ℂ) =
        ∑ l₁ ∈ S, ∑ l₂ ∈ S, (a l₁ * starRingEnd ℂ (a l₂)) * E (l₁ - l₂) y := by
    intro y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [map_mul, mul_mul_mul_comm, hE_mul]
  have hint_term : ∀ l₁ l₂ : ℤ,
      IntervalIntegrable (fun y : ℝ ↦ (a l₁ * starRingEnd ℂ (a l₂)) * E (l₁ - l₂) y)
        volume (-1) 1 := fun l₁ l₂ ↦
    (by dsimp [E]; fun_prop : Continuous (fun y : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint_inner : ∀ l₁ ∈ S,
      IntervalIntegrable (fun y : ℝ ↦ ∑ l₂ ∈ S, (a l₁ * starRingEnd ℂ (a l₂)) * E (l₁ - l₂) y)
        volume (-1) 1 := fun l₁ _ ↦
    (by dsimp [E]; fun_prop : Continuous (fun y : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hc_eq : ((∫ y in (-1 : ℝ)..1, ‖∑ l ∈ S, a l * E l y‖ ^ 2 : ℝ) : ℂ) =
      ((2 * ∑ l ∈ S, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum hint_inner]
    have hrow : ∀ l₁ ∈ S,
        (∫ y in (-1 : ℝ)..1, ∑ l₂ ∈ S, (a l₁ * starRingEnd ℂ (a l₂)) * E (l₁ - l₂) y) =
          a l₁ * starRingEnd ℂ (a l₁) * 2 := by
      intro l₁ hl₁
      rw [intervalIntegral.integral_finsetSum fun l₂ _ ↦ hint_term l₁ l₂]
      have hsub : ∀ l₂ ∈ S,
          (∫ y in (-1 : ℝ)..1, (a l₁ * starRingEnd ℂ (a l₂)) * E (l₁ - l₂) y) =
            if l₂ = l₁ then a l₁ * starRingEnd ℂ (a l₁) * 2 else 0 := by
        intro l₂ _
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi_neg_one_one]
        by_cases h12 : l₂ = l₁
        · subst h12; simp
        · have hne : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
          simp [h12, hne]
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq' S l₁,
        ite_eq_left_iff.mpr fun h ↦ absurd hl₁ h]
    rw [Finset.sum_congr rfl hrow]
    push_cast
    rw [← Finset.sum_mul, mul_comm _ (2 : ℂ)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  exact Complex.ofReal_injective hc_eq

/-! ### 3. Shell Expansion of `g` and `c k` -/

private def gShell (a : ℤ → ℂ) (q : ℕ) (y : ℝ) : ℂ :=
  ∑ l ∈ shellInt q, a l * Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))

private def cShell (α : ℝ) (a : ℤ → ℂ) (k q : ℕ) : ℂ :=
  ∫ y in (-1 : ℝ)..1,
    gShell a q y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)

private lemma continuous_gShell (a : ℤ → ℂ) (q : ℕ) : Continuous (gShell a q) := by
  have heq : gShell a q = fun y : ℝ ↦ ∑ l ∈ shellInt q,
      a l * Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) := rfl
  rw [heq]; fun_prop

private lemma norm_gShell_le (a : ℤ → ℂ) (q : ℕ) (y : ℝ) :
    ‖gShell a q y‖ ≤ ∑ l ∈ shellInt q, ‖a l‖ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
    rw [show Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) =
      ((2 * Real.pi * (l : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, mul_one]

private lemma summable_int_setup {r : ℝ} (hr : 1 / 2 < r) {g : UnitAddCircle → ℂ}
    (hg_cont : Continuous g)
    (hg_sob : MemWeightedSobolev 1 r (fun x : UnitAddTorus (Fin 1) ↦ g (x 0))) :
    let gTilde : UnitAddTorus (Fin 1) → ℂ := fun x ↦ g (x 0)
    let a : ℤ → ℂ := fun l ↦ torusFourierCoeff gTilde (fun _ ↦ l)
    Summable (fun l : ℤ ↦ ‖a l‖) ∧
      Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) ∧
      sobolevNormSq 1 r gTilde = ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 ∧
      ∀ y : ℝ, HasSum (fun l : ℤ ↦ a l *
        Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)))
          (g (y : UnitAddCircle)) := by
  intro gTilde a
  have hgTilde_cont : Continuous gTilde := hg_cont.comp (continuous_apply 0)
  let s : ℝ := r - 1 / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsob' : MemWeightedSobolev 1 (s + (1 : ℕ) / 2) gTilde := by simpa [s] using hg_sob
  have hsum_pi := summable_norm_torusFourierCoeff_of_memWeightedSobolev (d := 1) le_rfl hs hsob'
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have he_apply : ∀ l : ℤ, e.symm l = (fun _ : Fin 1 ↦ l) := fun l ↦
    funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  have ha_norm : Summable (fun l : ℤ ↦ ‖a l‖) :=
    (e.symm.summable_iff.mpr hsum_pi).congr fun l ↦ by
      simp only [Function.comp_apply, he_apply]; rfl
  have hw_eq : ∀ l : ℤ, sobolevWeight 1 r (fun _ ↦ l) ^ 2 = (1 + |(l : ℝ)|) ^ (2 * r) := by
    intro l
    rw [sobolevWeight_def, Fin.prod_univ_one, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hsob_pi := (memWeightedSobolev_iff 1 r gTilde).mp hg_sob
  have ha_sob : Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) :=
    (e.symm.summable_iff.mpr hsob_pi).congr fun l ↦ by
      simp only [Function.comp_apply, he_apply, hw_eq]; rfl
  have hnorm_eq : sobolevNormSq 1 r gTilde = ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
    rw [sobolevNormSq_def, ← e.symm.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    simp only [he_apply, hw_eq]; rfl
  have hhas : ∀ y : ℝ, HasSum (fun l : ℤ ↦ a l *
      Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)))
        (g (y : UnitAddCircle)) := by
    intro y
    have hpt := hasSum_torusFourier_of_memWeightedSobolev (d := 1) le_rfl hs hgTilde_cont hsob'
      (torusEmbed 1 (fun _ ↦ y))
    have hpt' := (e.symm.hasSum_iff).mpr hpt
    have hval : gTilde (torusEmbed 1 (fun _ ↦ y)) = g (y : UnitAddCircle) := by
      simp only [gTilde, torusEmbed_apply]
    rw [hval] at hpt'
    refine hpt'.congr_fun fun l ↦ ?_
    simp only [Function.comp_apply, he_apply]
    have hm : UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) (torusEmbed 1 (fun _ : Fin 1 ↦ y)) =
        Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) := by
      rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_one, torusEmbed_apply,
        fourier_coe_apply]
      congr 1; push_cast; ring
    rw [hm]
  exact ⟨ha_norm, ha_sob, hnorm_eq, hhas⟩

private lemma summable_shell_fibers {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable (fun l ↦ ‖f l‖)) :
    Summable (fun q : ℕ ↦ ∑ l ∈ shellInt q, f l) ∧
      ∑' q : ℕ, ∑ l ∈ shellInt q, f l = ∑' l : ℤ, f l := by
  let k : ℤ → ℕ := fun l ↦ Nat.log 2 (1 + l.natAbs)
  let e := Equiv.sigmaFiberEquiv k
  have hfs : Summable f := hf.of_norm
  have hsig : Summable (fun x : Σ q : ℕ, {l : ℤ // k l = q} ↦ f (e x)) := e.summable_iff.mpr hfs
  have hfiber : ∀ q : ℕ, (∑' l : {l : ℤ // k l = q}, f l.1) = ∑ l ∈ shellInt q, f l := by
    intro q
    let e_q : {l : ℤ // k l = q} ≃ ↥(shellInt q) :=
      ⟨fun x ↦ ⟨x.1, (mem_shellInt_iff_log q x.1).mpr x.2⟩,
       fun x ↦ ⟨x.1, (mem_shellInt_iff_log q x.1).mp x.2⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    exact (e_q.tsum_eq fun y : ↥(shellInt q) ↦ f y.1).trans (Finset.tsum_subtype (shellInt q) f)
  have hsum_q : Summable (fun q : ℕ ↦ ∑' l : {l : ℤ // k l = q}, f l.1) :=
    hsig.sigma.congr fun q ↦ tsum_congr fun x ↦ by simp [e]
  have heq_q : (∑' q : ℕ, ∑' l : {l : ℤ // k l = q}, f l.1) = ∑' l : ℤ, f l := by
    rw [← e.tsum_eq, hsig.tsum_sigma' fun q ↦ hfs.subtype fun l ↦ k l = q]
    exact tsum_congr fun q ↦ tsum_congr fun x ↦ by simp [e]
  refine ⟨hsum_q.congr hfiber, ?_⟩
  simpa only [hfiber] using heq_q

private lemma summable_shell_norm {a : ℤ → ℂ} (ha : Summable (fun l : ℤ ↦ ‖a l‖)) :
    Summable (fun q : ℕ ↦ ∑ l ∈ shellInt q, ‖a l‖) :=
  (summable_shell_fibers (ha.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).1

private lemma hasSum_gShell {a : ℤ → ℂ} (ha : Summable (fun l : ℤ ↦ ‖a l‖))
    {g : UnitAddCircle → ℂ}
    (hhas : ∀ y : ℝ, HasSum (fun l : ℤ ↦ a l *
      Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)))
        (g (y : UnitAddCircle))) (y : ℝ) :
    HasSum (fun q : ℕ ↦ gShell a q y) (g (y : UnitAddCircle)) := by
  let F : ℤ → ℂ := fun l ↦
    a l * Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))
  have hF_norm : Summable (fun l ↦ ‖F l‖) := by
    refine ha.congr fun l ↦ ?_
    dsimp [F]
    rw [norm_mul, show Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) =
      ((2 * Real.pi * (l : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfib := summable_shell_fibers hF_norm
  have htsum : ∑' q : ℕ, gShell a q y = g (y : UnitAddCircle) := by
    change (∑' q : ℕ, ∑ l ∈ shellInt q, F l) = _
    rw [hfib.2, (hhas y).tsum_eq]
  rw [← htsum]
  exact hfib.1.hasSum

private lemma integrableOn_cont_mul_pTilde_mul_wAlpha {α : ℝ} (hα : 0 ≤ α) (k : ℕ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    IntegrableOn (fun y : ℝ ↦ φ y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ))
      (Set.Ioc (-1 : ℝ) 1) volume := by
  have hmeas_w : Measurable (wAlpha α) := by
    have heq : wAlpha α = fun y : ℝ ↦ (1 - y ^ 2) ^ α := funext (wAlpha_def α)
    rw [heq]
    exact ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)
  have haesm : AEStronglyMeasurable
      (fun y : ℝ ↦ φ y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ))
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have hcont : Continuous (fun y : ℝ ↦ φ y * (((pTilde α k).eval y : ℝ) : ℂ)) :=
      hφ.mul (Complex.continuous_ofReal.comp (pTilde α k).continuous)
    exact (hcont.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.comp hmeas_w).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hφ.mul (Complex.continuous_ofReal.comp (pTilde α k).continuous)).continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound haesm (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hyIcc := Set.Ioc_subset_Icc_self hy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wAlpha_nonneg_of_mem_Icc hyIcc)]
  calc ‖φ y * (((pTilde α k).eval y : ℝ) : ℂ)‖ * wAlpha α y
      ≤ M * 1 := mul_le_mul (hM y hyIcc) (wAlpha_le_one_of_mem_Icc hα hyIcc)
        (wAlpha_nonneg_of_mem_Icc hyIcc) (le_trans (norm_nonneg _) (hM y hyIcc))
    _ ≤ max M 0 := by rw [mul_one]; exact le_max_left _ _

private lemma c_eq_tsum_cShell {α : ℝ} (hα : 0 ≤ α) {a : ℤ → ℂ}
    (ha : Summable (fun l : ℤ ↦ ‖a l‖)) {g : UnitAddCircle → ℂ}
    (hhas : ∀ y : ℝ, HasSum (fun l : ℤ ↦ a l *
      Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)))
        (g (y : UnitAddCircle))) (k : ℕ) :
    Summable (fun q : ℕ ↦ ‖cShell α a k q‖) ∧
      (∫ y in (-1 : ℝ)..1,
        g (y : UnitAddCircle) * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
        ∑' q : ℕ, cShell α a k q := by
  let μ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun q y ↦
    gShell a q y * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((pTilde α k).continuous.continuousOn)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩)
  have hF_int : ∀ q : ℕ, Integrable (F q) μ := fun q ↦
    integrableOn_cont_mul_pTilde_mul_wAlpha hα k (continuous_gShell a q)
  have hF_bd : ∀ q : ℕ, ∀ y ∈ Set.Ioc (-1 : ℝ) 1, ‖F q y‖ ≤ (∑ l ∈ shellInt q, ‖a l‖) * M := by
    intro q y hy
    have hyIcc := Set.Ioc_subset_Icc_self hy
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wAlpha_nonneg_of_mem_Icc hyIcc)]
    calc ‖gShell a q y‖ * |(pTilde α k).eval y| * wAlpha α y
        ≤ (∑ l ∈ shellInt q, ‖a l‖) * M * 1 :=
          mul_le_mul (mul_le_mul (norm_gShell_le a q y) (hM y hyIcc) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
            (wAlpha_le_one_of_mem_Icc hα hyIcc) (wAlpha_nonneg_of_mem_Icc hyIcc)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM0)
      _ = (∑ l ∈ shellInt q, ‖a l‖) * M := mul_one _
  have hF_norm_sum : Summable (fun q : ℕ ↦ ∫ y, ‖F q y‖ ∂μ) := by
    refine ((summable_shell_norm ha).mul_right (2 * M)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
    have hconst : ∫ _ : ℝ, (∑ l ∈ shellInt q, ‖a l‖) * M ∂μ =
        2 * M * (∑ l ∈ shellInt q, ‖a l‖) := by
      rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Ioc, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    rw [show (∑ l ∈ shellInt q, ‖a l‖) * (2 * M) = 2 * M * ∑ l ∈ shellInt q, ‖a l‖ by ring,
      ← hconst]
    have hfin : IsFiniteMeasure μ := ⟨by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hF_bd q y hy
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hpoint : ∀ y : ℝ, (∑' q : ℕ, F q y) =
      g (y : UnitAddCircle) * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) := by
    intro y
    have h1 := ((hasSum_gShell ha hhas y).mul_right (((pTilde α k).eval y : ℝ) : ℂ)).mul_right
      ((wAlpha α y : ℝ) : ℂ)
    simpa [F, mul_assoc] using h1.tsum_eq
  have hsum_c : Summable (fun q : ℕ ↦ ‖cShell α a k q‖) := by
    refine hF_norm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_
    dsimp [cShell]
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact norm_integral_le_integral_norm _
  refine ⟨hsum_c, ?_⟩
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [← hpoint]
  rw [← hint_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [cShell, intervalIntegral.integral_of_le (by norm_num)]

/-! ### 4. Upper/Main Frequency Shells (`m ≤ q + 6`) -/

private lemma tsum_mul_le_sqrt_mul_sqrt_type {ι : Type*} {a b : ι → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i ↦ a i ^ 2)) (hb2 : Summable (fun i ↦ b i ^ 2)) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) :=
    ((ha2.add hb2).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i))
      fun i ↦ by nlinarith [sq_nonneg (a i - b i)]
  have hle : ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
    refine hsum.tsum_le_of_sum_le fun s ↦ ?_
    have hmul : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
      (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
        (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
    have hnn : 0 ≤ ∑ i ∈ s, a i * b i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (hb_nn i)
    exact ((Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hmul)).trans_eq
      (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)
  have htsum_nn : 0 ≤ ∑' i, a i * b i := tsum_nonneg fun i ↦ mul_nonneg (ha_nn i) (hb_nn i)
  have hsq := pow_le_pow_left₀ htsum_nn hle 2
  rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsq

private lemma norm_cShell_sq_le_sum_sq {α : ℝ} (hα : 0 ≤ α) (a : ℤ → ℂ) (k q : ℕ) :
    ‖cShell α a k q‖ ^ 2 ≤ 2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2 := by
  let m := Nat.log 2 (1 + k)
  have hk_mem : k ∈ shellNat m := (mem_shellNat_iff_log m k).mpr rfl
  have h1 : ‖cShell α a k q‖ ^ 2 ≤ ∑ k' ∈ shellNat m, ‖cShell α a k' q‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ ‖cShell α a k' q‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk_mem
  exact h1.trans ((sum_shell_jacobi_coeff_sq_le hα m (continuous_gShell a q)).trans_eq
    (integral_norm_sq_trigPoly_eq (shellInt q) a))

private lemma main_shell_sum_le {α r : ℝ} (hα : 0 ≤ α) (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (a : ℤ → ℂ),
      Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) →
      (∀ k : ℕ, Summable (fun q : ℕ ↦ ‖cShell α a k q‖)) →
      ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m,
            (1 + (k : ℝ)) ^ (2 * r) *
              ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2 ≤
          C * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  let rho : ℝ := (2 : ℝ) ^ (-r)
  have hrho0 : 0 ≤ rho := Real.rpow_nonneg zero_le_two _
  have hrho1 : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo_sum : Summable (fun t : ℕ ↦ rho ^ t) := summable_geometric_of_lt_one hrho0 hrho1
  let Sgeo : ℝ := ∑' t : ℕ, rho ^ t
  have hSgeo_pos : 0 < Sgeo := by
    dsimp [Sgeo]; rw [tsum_geometric_of_lt_one hrho0 hrho1]; exact inv_pos.mpr (sub_pos.mpr hrho1)
  have h2r_gt1 : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr0
  let C : ℝ := 2 ^ (2 * r) * Sgeo * 2 * (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1))
  refine ⟨C, by positivity, fun a ha_sob hc_sum M ↦ ?_⟩
  have hsob_shell := summable_shell_fibers
    (ha_sob.congr fun l ↦ (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (sq_nonneg _))).symm)
  have hterm_sob : ∀ k q : ℕ, (2 : ℝ) ^ (r * (q : ℝ)) * ‖cShell α a k q‖ ^ 2 ≤
      2 * ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
    intro k q
    have h1 := mul_le_mul_of_nonneg_left (norm_cShell_sq_le_sum_sq hα a k q)
      (Real.rpow_nonneg zero_le_two (r * (q : ℝ)))
    refine h1.trans ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) zero_le_two
    rw [mem_shellInt_iff] at hl
    have hq_le : (2 : ℝ) ^ q ≤ 1 + |(l : ℝ)| := by
      have h1' : (2 : ℝ) ^ q ≤ 1 + (l.natAbs : ℝ) := by exact_mod_cast hl.1
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h1'; simpa using h1'
    have hr_le : (2 : ℝ) ^ (r * (q : ℝ)) ≤ (2 : ℝ) ^ (2 * r * (q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hrpow_q : (2 : ℝ) ^ (2 * r * (q : ℝ)) ≤ (1 + |(l : ℝ)|) ^ (2 * r) := by
      rw [show (2 : ℝ) ^ (2 * r * (q : ℝ)) = ((2 : ℝ) ^ q) ^ (2 * r) by
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_mul zero_le_two, mul_comm]]
      exact Real.rpow_le_rpow (by positivity) hq_le (by linarith)
    exact mul_le_mul_of_nonneg_right (hr_le.trans hrpow_q) (sq_nonneg _)
  have hb_sum : ∀ m k : ℕ, Summable (fun q : ℕ ↦
      if m ≤ q + 6 then (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0) := by
    intro m k
    refine ((hsob_shell.1.mul_left (2 * (2 : ℝ) ^ (6 * r))).of_nonneg_of_le
      (fun q ↦ by split_ifs <;> positivity) fun q ↦ ?_)
    split_ifs with hmq
    · have hexp : r * ((q + 6 - m : ℕ) : ℝ) ≤ r * (q : ℝ) + 6 * r := by
        have hle : ((q + 6 - m : ℕ) : ℝ) ≤ (q : ℝ) + 6 := by
          exact_mod_cast Nat.sub_le (q + 6) m
        nlinarith
      have hpow : (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (6 * r) * (2 : ℝ) ^ (r * (q : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
          (by rw [Real.rpow_add two_pos]; ring)
      calc (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2
          ≤ (2 : ℝ) ^ (6 * r) * ((2 : ℝ) ^ (r * (q : ℝ)) * ‖cShell α a k q‖ ^ 2) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ ≤ (2 : ℝ) ^ (6 * r) * (2 * ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hterm_sob k q) (Real.rpow_nonneg zero_le_two _)
        _ = 2 * (2 : ℝ) ^ (6 * r) * ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
            ring
    · positivity
  have hcs_main : ∀ m k : ℕ, ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2 ≤
      Sgeo * ∑' q : ℕ, (if m ≤ q + 6 then
        (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0) := by
    intro m k
    let f₁ : {q : ℕ // m ≤ q + 6} → ℝ := fun q ↦ (2 : ℝ) ^ (-(r / 2) * ((q.1 + 6 - m : ℕ) : ℝ))
    let f₂ : {q : ℕ // m ≤ q + 6} → ℝ :=
      fun q ↦ (2 : ℝ) ^ ((r / 2) * ((q.1 + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q.1‖
    have hf₁_sq : (fun q : {q : ℕ // m ≤ q + 6} ↦ f₁ q ^ 2) = fun q ↦ rho ^ (q.1 + 6 - m) := by
      ext q; dsimp [f₁, rho]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-r)) (q.1 + 6 - m), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hf₁_inj : Function.Injective (fun q : {q : ℕ // m ≤ q + 6} ↦ q.1 + 6 - m) := by
      intro q₁ q₂ h; have := q₁.2; have := q₂.2; dsimp only at h; exact Subtype.ext (by omega)
    have hf₁_sum : Summable (fun q ↦ f₁ q ^ 2) := hf₁_sq ▸ hgeo_sum.comp_injective hf₁_inj
    have hf₁_le : ∑' q : {q : ℕ // m ≤ q + 6}, f₁ q ^ 2 ≤ Sgeo :=
      hf₁_sq ▸ tsum_comp_le_tsum_of_inj hgeo_sum (fun _ ↦ pow_nonneg hrho0 _) hf₁_inj
    have hf₂_sq : (fun q : {q : ℕ // m ≤ q + 6} ↦ f₂ q ^ 2) =
        fun q ↦ (2 : ℝ) ^ (r * ((q.1 + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q.1‖ ^ 2 := by
      ext q; dsimp [f₂]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
      congr 2; push_cast; ring
    have hf₂_sum : Summable (fun q ↦ f₂ q ^ 2) := by
      rw [hf₂_sq]
      exact ((hb_sum m k).subtype (fun q : ℕ ↦ m ≤ q + 6)).congr fun q ↦ by
        simp [Function.comp_apply, q.2]
    have hprod_eq : (fun q : {q : ℕ // m ≤ q + 6} ↦ f₁ q * f₂ q) =
        fun q ↦ ‖cShell α a k q.1‖ := by
      ext q; dsimp [f₁, f₂]
      rw [← mul_assoc, ← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
    have hsq1 : ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2 ≤
        (∑' q : {q : ℕ // m ≤ q + 6}, f₁ q * f₂ q) ^ 2 := by
      rw [hprod_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm ((hc_sum k).subtype _)) 2
    have hcs := tsum_mul_le_sqrt_mul_sqrt_type
      (fun _ ↦ Real.rpow_nonneg zero_le_two _)
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)) hf₁_sum hf₂_sum
    have hf₂_eq : (∑' q : {q : ℕ // m ≤ q + 6}, f₂ q ^ 2) =
        ∑' q : ℕ, (if m ≤ q + 6 then
          (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0) := by
      rw [hf₂_sq]
      change (∑' q : {q : ℕ | m ≤ q + 6}, _) = _
      rw [tsum_subtype {q : ℕ | m ≤ q + 6}
        (fun q : ℕ ↦ (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2)]
      exact tsum_congr fun q ↦ by simp [Set.indicator_apply]
    calc ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2
        ≤ (∑' q : {q : ℕ // m ≤ q + 6}, f₁ q * f₂ q) ^ 2 := hsq1
      _ ≤ (∑' q : {q : ℕ // m ≤ q + 6}, f₁ q ^ 2) * (∑' q : {q : ℕ // m ≤ q + 6}, f₂ q ^ 2) := hcs
      _ ≤ Sgeo * (∑' q : ℕ, (if m ≤ q + 6 then
            (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0)) := by
          rw [hf₂_eq]
          exact mul_le_mul_of_nonneg_right hf₁_le
            (tsum_nonneg fun q ↦ by split_ifs <;> positivity)
  let term : ℕ → ℕ → ℕ → ℝ := fun m k q ↦
    if m ≤ q + 6 then (2 : ℝ) ^ (2 * r * (m : ℝ)) *
      (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0
  have hmk_le : ∀ m ∈ Finset.range M, ∀ k ∈ shellNat m,
      (1 + (k : ℝ)) ^ (2 * r) * ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2 ≤
        2 ^ (2 * r) * Sgeo * ∑' q : ℕ, term m k q := by
    intro m _ k hk
    rw [mem_shellNat_iff] at hk
    have hk_le : (1 + (k : ℝ)) ^ (2 * r) ≤ 2 ^ (2 * r) * (2 : ℝ) ^ (2 * r * (m : ℝ)) := by
      have hk_r : 1 + (k : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ m := by
        have h1 : (1 + k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk.2.le
        simpa [pow_succ'] using h1
      calc (1 + (k : ℝ)) ^ (2 * r)
          ≤ ((2 : ℝ) * (2 : ℝ) ^ m) ^ (2 * r) :=
            Real.rpow_le_rpow (by positivity) hk_r (by linarith)
        _ = 2 ^ (2 * r) * (2 : ℝ) ^ (2 * r * (m : ℝ)) := by
            rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
              ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ)]
    have hmul_tsum := mul_le_mul hk_le (hcs_main m k) (sq_nonneg _) (by positivity)
    refine hmul_tsum.trans_eq ?_
    have htsum_m : (2 : ℝ) ^ (2 * r * (m : ℝ)) *
        (∑' q : ℕ, if m ≤ q + 6 then
          (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) * ‖cShell α a k q‖ ^ 2 else 0) =
        ∑' q : ℕ, term m k q := by
      rw [← tsum_mul_left]
      exact tsum_congr fun q ↦ by dsimp [term]; split_ifs <;> ring
    rw [← htsum_m]; ring
  have hsum_swap : ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, ∑' q : ℕ, term m k q =
      ∑' q : ℕ, ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q := by
    have hinner : ∀ m k : ℕ, Summable fun q : ℕ ↦ term m k q := fun m k ↦
      ((hb_sum m k).mul_left ((2 : ℝ) ^ (2 * r * (m : ℝ)))).congr fun q ↦ by
        dsimp [term]; split_ifs <;> ring
    have hs1 : ∀ m ∈ Finset.range M, Summable fun q : ℕ ↦ ∑ k ∈ shellNat m, term m k q :=
      fun m _ ↦ summable_sum fun k _ ↦ hinner m k
    calc ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, ∑' q : ℕ, term m k q
        = ∑ m ∈ Finset.range M, ∑' q : ℕ, ∑ k ∈ shellNat m, term m k q :=
          Finset.sum_congr rfl fun m _ ↦ (Summable.tsum_finsetSum fun k _ ↦ hinner m k).symm
      _ = ∑' q : ℕ, ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q :=
          (Summable.tsum_finsetSum hs1).symm
  have hq_bound : ∀ q : ℕ, (∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q) ≤
      2 * (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)) *
        ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
    intro q
    have hstep1 : ∀ m ∈ Finset.range M, (∑ k ∈ shellNat m, term m k q) ≤
        (if m ≤ q + 6 then (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * ((2 : ℝ) ^ r) ^ m else 0) *
          (2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2) := by
      intro m _
      by_cases hmq : m ≤ q + 6
      · simp only [term, hmq, ↓reduceIte]; simp_rw [← Finset.mul_sum]
        have hexp : (2 : ℝ) ^ (2 * r * (m : ℝ)) * (2 : ℝ) ^ (r * ((q + 6 - m : ℕ) : ℝ)) =
            (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * ((2 : ℝ) ^ r) ^ m := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ r) m,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          congr 1; rw [Nat.cast_sub hmq]; push_cast; ring
        rw [hexp]
        have hsum_c : ∑ k ∈ shellNat m, ‖cShell α a k q‖ ^ 2 ≤ 2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2 :=
          (sum_shell_jacobi_coeff_sq_le hα m (continuous_gShell a q)).trans_eq
            (integral_norm_sq_trigPoly_eq (shellInt q) a)
        exact mul_le_mul_of_nonneg_left hsum_c (by positivity)
      · simp [term, hmq]
    have hfilt : (∑ m ∈ Finset.range M,
          if m ≤ q + 6 then (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * ((2 : ℝ) ^ r) ^ m else 0) ≤
        (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * ∑ m ∈ Finset.range (q + 7), ((2 : ℝ) ^ r) ^ m := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_filter] at hm; exact Finset.mem_range.mpr (by omega)
    have hgeom : ∑ m ∈ Finset.range (q + 7), ((2 : ℝ) ^ r) ^ m ≤
        ((2 : ℝ) ^ r) ^ (q + 7) / ((2 : ℝ) ^ r - 1) := by
      rw [geom_sum_eq h2r_gt1.ne']
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)
    have hpow_comb :
        (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * (((2 : ℝ) ^ r) ^ (q + 7) / ((2 : ℝ) ^ r - 1)) =
          (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)) * (2 : ℝ) ^ (2 * r * (q : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ r) (q + 7), ← Real.rpow_mul zero_le_two]; push_cast
      rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ ((2 : ℝ) ^ r - 1)⁻¹,
        ← Real.rpow_add two_pos,
        show r * ((q : ℝ) + 6) + r * ((q : ℝ) + 7) = 13 * r + 2 * r * (q : ℝ) by ring,
        Real.rpow_add two_pos]
    have hl_le : (2 : ℝ) ^ (2 * r * (q : ℝ)) * (2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2) ≤
        2 * ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) zero_le_two
      rw [mem_shellInt_iff] at hl
      have hq_le : (2 : ℝ) ^ q ≤ 1 + |(l : ℝ)| := by
        have h1' : (2 : ℝ) ^ q ≤ 1 + (l.natAbs : ℝ) := by exact_mod_cast hl.1
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h1'; simpa using h1'
      rw [show (2 : ℝ) ^ (2 * r * (q : ℝ)) = ((2 : ℝ) ^ q) ^ (2 * r) by
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_mul zero_le_two, mul_comm]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hq_le (by linarith)) (sq_nonneg _)
    calc ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q
        ≤ (∑ m ∈ Finset.range M,
            if m ≤ q + 6 then (2 : ℝ) ^ (r * ((q : ℝ) + 6)) * ((2 : ℝ) ^ r) ^ m else 0) *
            (2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hstep1
      _ ≤ ((2 : ℝ) ^ (r * ((q : ℝ) + 6)) * (((2 : ℝ) ^ r) ^ (q + 7) / ((2 : ℝ) ^ r - 1))) *
            (2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (hfilt.trans (mul_le_mul_of_nonneg_left hgeom (by positivity)))
            (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)) *
            ((2 : ℝ) ^ (2 * r * (q : ℝ)) * (2 * ∑ l ∈ shellInt q, ‖a l‖ ^ 2)) := by
          rw [hpow_comb, mul_assoc]
      _ ≤ 2 * (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)) *
            ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left hl_le (by positivity)).trans_eq (by ring)
  have hsum_q : Summable fun q : ℕ ↦ ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q :=
    (hsob_shell.1.mul_left (2 * (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)))).of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        dsimp [term]; split_ifs <;> positivity)
      hq_bound
  calc ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m,
        (1 + (k : ℝ)) ^ (2 * r) * ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2
      ≤ ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, 2 ^ (2 * r) * Sgeo * ∑' q : ℕ, term m k q :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun k hk ↦ hmk_le m hm k hk
    _ = 2 ^ (2 * r) * Sgeo * ∑' q : ℕ, ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m, term m k q := by
        simp_rw [← Finset.mul_sum, hsum_swap]
    _ ≤ 2 ^ (2 * r) * Sgeo * ∑' q : ℕ, 2 * (2 ^ (13 * r) / ((2 : ℝ) ^ r - 1)) *
          ∑ l ∈ shellInt q, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (hsum_q.tsum_le_tsum hq_bound (hsob_shell.1.mul_left _)) (by positivity)
    _ = C * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
        rw [tsum_mul_left, hsob_shell.2]; dsimp [C]; ring

/-! ### 5. Low-Frequency Tail Shells (`q + 6 < m`) -/

private lemma gamma_ratio_le_batir {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1) ≤
      Real.sqrt (Real.pi / Real.exp 1) * Real.exp (2 * α) * (2 / Real.exp 1) ^ (2 * α) *
        ((k : ℝ) + α + 1 / 2) ^ (2 * α) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hka_pos : 0 < (k : ℝ) + 2 * α + 1 / 2 := by linarith
  have hk12_pos : 0 < (k : ℝ) + 1 / 2 := by linarith
  have hnu_pos : 0 < (k : ℝ) + α + 1 / 2 := by linarith
  have hnum := Real.Gamma_le_batir (x := (k : ℝ) + 2 * α) (by linarith)
  rw [show ((k : ℝ) + 2 * α) + 1 / 2 = (k : ℝ) + 2 * α + 1 / 2 by ring] at hnum
  have hden := Real.batir_le_Gamma (x := (k : ℝ)) hk0.le
  have hden_pos : 0 < Real.sqrt (2 * Real.exp 1) *
      (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) := by positivity
  have hstep1 : Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1) ≤
      Real.sqrt (2 * Real.pi) *
          (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
        (Real.sqrt (2 * Real.exp 1) *
          (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2)) :=
    div_le_div₀ (by positivity) hnum hden_pos hden
  have hratio_exp : (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) ≤
      Real.exp (2 * α) := by
    have hid : ((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2) =
        (2 * α) / ((k : ℝ) + 1 / 2) + 1 := by
      field_simp [hk12_pos.ne']; ring
    have hadd : ((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2) ≤
        Real.exp ((2 * α) / ((k : ℝ) + 1 / 2)) := hid ▸ Real.add_one_le_exp _
    have hr := Real.rpow_le_rpow (div_pos hka_pos hk12_pos).le hadd hk12_pos.le
    rwa [← Real.exp_mul, div_mul_cancel₀ _ hk12_pos.ne'] at hr
  have hpow2a : (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ (2 * α) ≤
      (2 / Real.exp 1) ^ (2 * α) * ((k : ℝ) + α + 1 / 2) ^ (2 * α) := by
    have hle : ((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1 ≤
        (2 / Real.exp 1) * ((k : ℝ) + α + 1 / 2) := by
      have hid : (2 / Real.exp 1) * ((k : ℝ) + α + 1 / 2) =
          (2 * (k : ℝ) + 2 * α + 1) / Real.exp 1 := by ring
      rw [hid]
      exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    calc (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ (2 * α)
        ≤ ((2 / Real.exp 1) * ((k : ℝ) + α + 1 / 2)) ^ (2 * α) :=
          Real.rpow_le_rpow (by positivity) hle (by linarith)
      _ = (2 / Real.exp 1) ^ (2 * α) * ((k : ℝ) + α + 1 / 2) ^ (2 * α) :=
          Real.mul_rpow (by positivity) hnu_pos.le
  have hrew :
      Real.sqrt (2 * Real.pi) *
          (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
        (Real.sqrt (2 * Real.exp 1) *
          (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2)) =
      Real.sqrt (Real.pi / Real.exp 1) *
        (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
        (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ (2 * α) := by
    have hsplit : (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) =
        (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
          (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ (2 * α) := by
      rw [← Real.rpow_add (div_pos hka_pos (Real.exp_pos 1))]
      congr 1; ring
    rw [hsplit,
      Real.div_rpow hka_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hk12_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hka_pos.le hk12_pos.le,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
      Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.exp_pos 1).ne']
  refine hstep1.trans (hrew ▸ ?_)
  calc Real.sqrt (Real.pi / Real.exp 1) *
        (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
        (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ (2 * α)
      ≤ Real.sqrt (Real.pi / Real.exp 1) * Real.exp (2 * α) *
          ((2 / Real.exp 1) ^ (2 * α) * ((k : ℝ) + α + 1 / 2) ^ (2 * α)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio_exp (Real.sqrt_nonneg _)) hpow2a
          (by positivity) (by positivity)
    _ = Real.sqrt (Real.pi / Real.exp 1) * Real.exp (2 * α) * (2 / Real.exp 1) ^ (2 * α) *
          ((k : ℝ) + α + 1 / 2) ^ (2 * α) := by ring

private lemma norm_integral_exp_mul_pTilde_mul_wAlpha_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C_exp > 0, ∀ {k : ℕ} {l : ℤ}, 1 ≤ k →
      2 * Real.pi * |(l : ℝ)| ≤ ((k : ℝ) + α + 1 / 2) / 2 →
        ‖∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ≤
          C_exp * ((k : ℝ) + α + 1 / 2) ^ (α + 1 / 2) *
            Real.exp (-((k : ℝ) + α + 1 / 2) / 5) := by
  obtain ⟨CB, hCB_pos, hCB⟩ := Real.abs_besselJ_le_rpow_neg_third
  let C1 : ℝ := Real.sqrt (Real.sqrt (Real.pi / Real.exp 1) *
    Real.exp (2 * α) * (2 / Real.exp 1) ^ (2 * α))
  let C_exp : ℝ := CB * Real.sqrt Real.pi * Real.sqrt 2 * C1
  have hC1_pos : 0 < C1 := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_exp, by positivity, fun {k} {l} hk hfreq ↦ ?_⟩
  let nu : ℝ := (k : ℝ) + α + 1 / 2
  have hnu_ge : 1 ≤ nu := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [nu]; linarith
  have hnu_pos : 0 < nu := by linarith
  by_cases hl : l = 0
  · subst hl
    have hz : (∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((2 * Real.pi * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) = 0 := by
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul]
      have hreal : (fun y : ℝ ↦ (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
          fun y : ℝ ↦ (((pTilde α k).eval y * wAlpha α y : ℝ) : ℂ) :=
        funext fun y ↦ by push_cast; rfl
      rw [hreal, intervalIntegral.integral_ofReal,
        integral_pTilde_mul_wAlpha (by linarith : -1 < α) k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Complex.ofReal_zero]
    rw [hz, norm_zero]; positivity
  · let x : ℝ := 2 * Real.pi * (l : ℝ)
    have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    have hx_ne : x ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hl)
    have hx_eq : |x| = 2 * Real.pi * |(l : ℝ)| := by
      dsimp [x]; rw [abs_mul, abs_of_pos (by positivity)]
    have hax_ge1 : 1 ≤ |x| := by have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
    have hax_pos : 0 < |x| := by linarith
    have hax_le : |x| ≤ nu / 2 := by rwa [hx_eq]
    have hax_rpow : 1 ≤ |x| ^ (α + 1 / 2) := Real.one_le_rpow hax_ge1 (by linarith)
    have hfb : ‖∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ =
        Real.sqrt Real.pi * Real.sqrt (2 * nu) *
          Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
          (|Real.besselJ nu (|x|)| / |x| ^ (α + 1 / 2)) := by
      rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
      · rw [integral_exp_mul_pTilde_mul_wAlpha_neg (by linarith) k (Or.inl hk) hxlt]
        simp only [norm_mul, norm_pow, norm_neg, norm_one, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_div,
          abs_of_nonneg (Real.rpow_nonneg hax_pos.le _)]
        congr 2; congr 1; dsimp [nu]; ring
      · rw [integral_exp_mul_pTilde_mul_wAlpha (by linarith) k (Or.inl hk) hxgt]
        simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_div,
          abs_of_nonneg (Real.rpow_nonneg hxgt.le _), abs_of_pos hxgt]
        congr 2; congr 1; dsimp [nu]; ring
    have hsqrt_2nu : Real.sqrt (2 * nu) = Real.sqrt 2 * nu ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow nu]
    have hsqrt_gamma :
        Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) ≤
          C1 * nu ^ α := by
      refine (Real.sqrt_le_sqrt (gamma_ratio_le_batir hα hk)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (nu ^ (2 * α)),
        ← Real.rpow_mul hnu_pos.le, show (2 * α) * (1 / 2 : ℝ) = α by ring]
    have hx_Ioc : |x| ∈ Set.Ioc 0 nu := ⟨hax_pos, hax_le.trans (by linarith)⟩
    have hbessel_pos : 0 < Real.besselJ nu (|x|) := Real.besselJ_pos_on_Ioc hnu_pos hx_Ioc
    have hbessel_le : |Real.besselJ nu (|x|)| ≤ CB * Real.exp (-nu / 5) := by
      rw [abs_of_pos hbessel_pos]
      have hself := Real.besselJ_le_besselJ_self hnu_ge hx_Ioc
      have hnu_nu : Real.besselJ nu nu ≤ CB := by
        have h1 := (le_abs_self (Real.besselJ nu nu)).trans (hCB nu nu hnu_ge hnu_pos)
        have h2 : nu ^ (-(1 / 3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hnu_ge (by norm_num)
        exact h1.trans (mul_le_of_le_one_right hCB_pos.le h2)
      have h3s2 : 3 * Real.sqrt 2 ≤ 5 := by
        by_contra hlt; push Not at hlt
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hpow_32 : (nu / 2) ^ (3 / 2 : ℝ) = (nu / 2) * (Real.sqrt nu / Real.sqrt 2) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hnu_pos.le]
      have hexp_arg : -(2 / 3 : ℝ) * (nu - |x|) ^ (3 / 2 : ℝ) / Real.sqrt nu ≤ -nu / 5 := by
        have h1 : (nu / 2) ^ (3 / 2 : ℝ) ≤ (nu - |x|) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        have h2 : nu / 5 ≤ (2 / 3 : ℝ) * (nu / 2) ^ (3 / 2 : ℝ) / Real.sqrt nu := by
          rw [hpow_32]
          have hs_nu : 0 < Real.sqrt nu := Real.sqrt_pos.mpr hnu_pos
          have hs_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
          have hrew' : (2 / 3 : ℝ) * ((nu / 2) * (Real.sqrt nu / Real.sqrt 2)) / Real.sqrt nu =
              nu / (3 * Real.sqrt 2) := by field_simp [hs_nu.ne', hs_2.ne']
          rw [hrew']
          exact div_le_div_of_nonneg_left hnu_pos.le (by positivity) h3s2
        have h3 : (2 / 3 : ℝ) * (nu / 2) ^ (3 / 2 : ℝ) / Real.sqrt nu ≤
            (2 / 3 : ℝ) * (nu - |x|) ^ (3 / 2 : ℝ) / Real.sqrt nu := by gcongr
        rw [show -(2 / 3 : ℝ) * (nu - |x|) ^ (3 / 2 : ℝ) / Real.sqrt nu =
          -((2 / 3 : ℝ) * (nu - |x|) ^ (3 / 2 : ℝ) / Real.sqrt nu) by ring]
        linarith
      exact hself.trans (mul_le_mul hnu_nu (Real.exp_le_exp.mpr hexp_arg)
        (Real.exp_pos _).le hCB_pos.le)
    have hdiv_le : |Real.besselJ nu (|x|)| / |x| ^ (α + 1 / 2) ≤ CB * Real.exp (-nu / 5) :=
      (div_le_self (abs_nonneg _) hax_rpow).trans hbessel_le
    have hnu_pow : nu ^ (1 / 2 : ℝ) * nu ^ α = nu ^ (α + 1 / 2) := by
      rw [← Real.rpow_add hnu_pos, add_comm]
    calc ‖∫ y in (-1 : ℝ)..1,
            Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
              (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖
        = Real.sqrt Real.pi * Real.sqrt (2 * nu) *
            Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
            (|Real.besselJ nu (|x|)| / |x| ^ (α + 1 / 2)) := hfb
      _ ≤ Real.sqrt Real.pi * (Real.sqrt 2 * nu ^ (1 / 2 : ℝ)) * (C1 * nu ^ α) *
            (CB * Real.exp (-nu / 5)) := by
          rw [hsqrt_2nu]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_gamma (by positivity))
            hdiv_le (by positivity) (by positivity)
      _ = C_exp * nu ^ (α + 1 / 2) * Real.exp (-nu / 5) := by
          dsimp [C_exp]; rw [← hnu_pow]; ring

private lemma summable_two_pow_rpow_mul_exp (p : ℝ) :
    Summable (fun m : ℕ ↦ ((2 : ℝ) ^ m) ^ p * Real.exp (-((2 : ℝ) ^ m) / 5)) := by
  let N : ℕ := Nat.ceil (max p 0) + 1
  have hp_le : p ≤ (N : ℝ) := by
    have h1 : max p 0 ≤ (Nat.ceil (max p 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max p 0) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    exact (le_max_left p 0).trans (h1.trans h2)
  have hgeo :
      Summable (fun m : ℕ ↦ (((N + 1).factorial : ℝ) * 5 ^ (N + 1)) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine hgeo.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  let u : ℝ := (2 : ℝ) ^ m
  have hu1 : 1 ≤ u := one_le_pow₀ one_le_two
  have hu0 : 0 < u := by linarith
  have hpow_le : u ^ p ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hp_le
  have hfact := Real.pow_div_factorial_le_exp (u / 5) (by positivity) (N + 1)
  have hexp_inv :
      Real.exp (-u / 5) ≤ ((N + 1).factorial : ℝ) * 5 ^ (N + 1) / u ^ (N + 1) := by
    rw [show -u / 5 = -(u / 5) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos (u / 5))]
    have hpos_f : (0 : ℝ) < ((N + 1).factorial : ℝ) * 5 ^ (N + 1) := by positivity
    have hdiv : (u / 5) ^ (N + 1) / ((N + 1).factorial : ℝ) =
        u ^ (N + 1) / (((N + 1).factorial : ℝ) * 5 ^ (N + 1)) := by
      rw [div_pow, div_div, mul_comm (5 ^ (N + 1))]
    rw [hdiv] at hfact
    have hmul := mul_le_mul_of_nonneg_right hfact
      (by positivity : 0 ≤ ((N + 1).factorial : ℝ) * 5 ^ (N + 1) / u ^ (N + 1))
    have hcancel : u ^ (N + 1) / (((N + 1).factorial : ℝ) * 5 ^ (N + 1)) *
        (((N + 1).factorial : ℝ) * 5 ^ (N + 1) / u ^ (N + 1)) = 1 := by
      field_simp [hu0.ne', hpos_f.ne']
    linarith [hmul, hcancel]
  calc u ^ p * Real.exp (-u / 5)
      ≤ u ^ N * (((N + 1).factorial : ℝ) * 5 ^ (N + 1) / u ^ (N + 1)) := by
        rw [← Real.rpow_natCast u N]
        exact mul_le_mul hpow_le hexp_inv (Real.exp_pos _).le (by positivity)
    _ = (((N + 1).factorial : ℝ) * 5 ^ (N + 1)) * u⁻¹ := by
        have hpow : u ^ (N + 1) = u ^ N * u := pow_succ u N
        rw [hpow]; field_simp [hu0.ne']
    _ = (((N + 1).factorial : ℝ) * 5 ^ (N + 1)) * (1 / 2 : ℝ) ^ m := by
        simp [u, one_div, inv_pow]

private lemma tail_shell_sum_le {α r : ℝ} (hα : 0 ≤ α) (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (a : ℤ → ℂ),
      Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) →
      ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m,
            (1 + (k : ℝ)) ^ (2 * r) *
              ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2 ≤
          C * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
  obtain ⟨C_exp, hCexp_pos, hCexp⟩ := norm_integral_exp_mul_pTilde_mul_wAlpha_le hα
  let p_exp : ℝ := 2 * r + 2 * α + 3
  have hsum_m := summable_two_pow_rpow_mul_exp p_exp
  let S_tail : ℝ := ∑' m : ℕ, ((2 : ℝ) ^ m) ^ p_exp * Real.exp (-((2 : ℝ) ^ m) / 5)
  have hS_pos : 0 < S_tail :=
    lt_of_lt_of_le (by simp [Real.exp_pos]) (hsum_m.le_tsum 0 fun _ _ ↦ by positivity)
  let C_tail : ℝ := 4 * 2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1)
  have hCtail_pos : 0 < C_tail := by positivity
  refine ⟨C_tail * S_tail, mul_pos hCtail_pos hS_pos, fun a ha_sob M ↦ ?_⟩
  have hm_bound : ∀ m : ℕ, (∑ k ∈ shellNat m, (1 + (k : ℝ)) ^ (2 * r) *
        ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2) ≤
      C_tail * (((2 : ℝ) ^ m) ^ p_exp * Real.exp (-((2 : ℝ) ^ m) / 5)) *
        ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
    intro m
    by_cases hm7 : m < 7
    · have hm0 : m - 6 = 0 := by omega
      have hzero : ∑ k ∈ shellNat m, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [hm0, Finset.range_zero, Finset.sum_empty, norm_zero, zero_pow (by norm_num),
            mul_zero]
      rw [hzero]; positivity
    · have hm_ge : 7 ≤ m := by omega
      let S_m : Finset ℤ := (Finset.range (m - 6)).biUnion shellInt
      have hSm_card : (S_m.card : ℝ) ≤ 2 ^ (m + 2) := by
        have hc : S_m.card ≤ ∑ q ∈ Finset.range (m - 6), (shellInt q).card :=
          Finset.card_biUnion_le
        have hsum_q : ∑ q ∈ Finset.range (m - 6), (shellInt q).card ≤
            ∑ q ∈ Finset.range m, 4 * 2 ^ q := by
          refine (Finset.sum_le_sum fun q _ ↦ ?_).trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
          exact (card_shellInt_le q).trans_eq (by ring)
        have hgeo_nat : ∑ q ∈ Finset.range m, 4 * 2 ^ q ≤ 2 ^ (m + 2) := by
          rw [← Finset.mul_sum]
          have hpow : ∑ q ∈ Finset.range m, 2 ^ q = 2 ^ m - 1 := by
            simpa using Nat.geomSum_eq (by norm_num : 2 ≤ 2) m
          rw [hpow]
          exact (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)).trans_eq (by ring)
        exact_mod_cast hc.trans (hsum_q.trans hgeo_nat)
      have ha_Sm_sq : (∑ l ∈ S_m, ‖a l‖) ^ 2 ≤
          2 ^ (m + 2) * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_m (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖a l‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hsub_le : ∑ l ∈ S_m, ‖a l‖ ^ 2 ≤
            ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
          refine (Finset.sum_le_sum fun l _ ↦ ?_).trans
            (ha_sob.sum_le_tsum S_m fun _ _ ↦ by positivity)
          have h1 : (1 : ℝ) ≤ (1 + |(l : ℝ)|) ^ (2 * r) :=
            Real.one_le_rpow (by linarith [abs_nonneg (l : ℝ)]) (by linarith)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        exact hcs.trans (mul_le_mul hSm_card hsub_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))
      have hk_term : ∀ k ∈ shellNat m, ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ≤
          C_exp * ((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2) *
            Real.exp (-((2 : ℝ) ^ m) / 10) * ∑ l ∈ S_m, ‖a l‖ := by
        intro k hk
        rw [mem_shellNat_iff] at hk
        let nu : ℝ := (k : ℝ) + α + 1 / 2
        have hk_ge_1 : 1 ≤ k := by
          have h128 : 2 ^ 7 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge
          omega
        have h2m1_le_k : 2 ^ (m - 1) ≤ k := by
          have h64 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
        have h2m1_le_nu : (2 : ℝ) ^ (m - 1) ≤ nu := by
          have h1 : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h2m1_le_k
          dsimp [nu]; push_cast at h1; linarith
        have hnu_le : nu ≤ (2 + α) * (2 : ℝ) ^ m := by
          have hk1 : (1 : ℝ) + k ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk.2.le
          have hm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
          rw [pow_succ'] at hk1; push_cast at hk1; dsimp [nu]; nlinarith
        have hcShell_eq : ∀ q ∈ Finset.range (m - 6), cShell α a k q = ∑ l ∈ shellInt q, a l *
            ∫ y in (-1 : ℝ)..1,
              Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
                (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) := by
          intro q _; dsimp [cShell, gShell]; simp_rw [Finset.sum_mul]
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun y _ ↦ by ring
          · intro l _
            have h1 := integrableOn_cont_mul_pTilde_mul_wAlpha hα k
              (by fun_prop : Continuous fun y : ℝ ↦
                a l * Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)))
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
              (by simpa [mul_assoc] using h1)
        have hI_le : ∀ q ∈ Finset.range (m - 6), ∀ l ∈ shellInt q,
            ‖∫ y in (-1 : ℝ)..1,
              Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
                (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ≤
              C_exp * ((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2) * Real.exp (-((2 : ℝ) ^ m) / 10) := by
          intro q hq l hl
          rw [Finset.mem_range] at hq; rw [mem_shellInt_iff] at hl
          have hfreq : 2 * Real.pi * |(l : ℝ)| ≤ nu / 2 := by
            have hl_lt : |(l : ℝ)| ≤ (2 : ℝ) ^ (m - 6) := by
              have hlt : l.natAbs < 2 ^ (m - 6) := lt_of_lt_of_le (by omega)
                (Nat.pow_le_pow_right (by norm_num) (by omega : q + 1 ≤ m - 6))
              have h1' : (l.natAbs : ℝ) ≤ ((2 ^ (m - 6) : ℕ) : ℝ) := by exact_mod_cast hlt.le
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h1'; simpa using h1'
            have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d2]
            have hpow8 : (8 : ℝ) * (2 : ℝ) ^ (m - 6) = (2 : ℝ) ^ (m - 1) / 4 := by
              have h1 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (m - 5) := by
                rw [← pow_add, show 4 + (m - 5) = m - 1 by omega]
              have h2 : (2 : ℝ) ^ (m - 5) = 2 * (2 : ℝ) ^ (m - 6) := by
                rw [← pow_succ', show m - 6 + 1 = m - 5 by omega]
              rw [h1, h2]; ring
            have h2m1_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
            calc 2 * Real.pi * |(l : ℝ)|
                ≤ 8 * (2 : ℝ) ^ (m - 6) := mul_le_mul hpi hl_lt (abs_nonneg _) (by norm_num)
              _ = (2 : ℝ) ^ (m - 1) / 4 := hpow8
              _ ≤ nu / 2 := by linarith [h2m1_le_nu, h2m1_nn]
          have hbd := hCexp hk_ge_1 hfreq
          have hnu_pow : nu ^ (α + 1 / 2) ≤ ((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2) :=
            Real.rpow_le_rpow (by positivity) hnu_le (by linarith)
          have hexp_le : Real.exp (-nu / 5) ≤ Real.exp (-((2 : ℝ) ^ m) / 10) := by
            refine Real.exp_le_exp.mpr ?_
            have h2eq : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ (m - 1) := by
              rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring
            linarith
          exact hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hnu_pow hCexp_pos.le) hexp_le
            (Real.exp_pos _).le (by positivity))
        have hsum_tri : ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ≤
            (C_exp * ((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2) * Real.exp (-((2 : ℝ) ^ m) / 10)) *
              ∑ q ∈ Finset.range (m - 6), ∑ l ∈ shellInt q, ‖a l‖ := by
          calc ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖
              ≤ ∑ q ∈ Finset.range (m - 6), ‖cShell α a k q‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ Finset.range (m - 6), ∑ l ∈ shellInt q,
                  (C_exp * ((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2) *
                    Real.exp (-((2 : ℝ) ^ m) / 10)) * ‖a l‖ := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                rw [hcShell_eq q hq]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hI_le q hq l hl) (norm_nonneg _)
            _ = _ := by simp_rw [← Finset.mul_sum]
        have hbi : ∑ q ∈ Finset.range (m - 6), ∑ l ∈ shellInt q, ‖a l‖ = ∑ l ∈ S_m, ‖a l‖ :=
          (Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwiseDisjoint_shellInt hne).symm
        exact hsum_tri.trans_eq (by rw [hbi])
      have hk_sq : ∀ k ∈ shellNat m,
          (1 + (k : ℝ)) ^ (2 * r) * ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2 ≤
            (2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1) * 4) *
              (((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) * Real.exp (-((2 : ℝ) ^ m) / 5)) *
              ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
        intro k hk
        have hk_mem := hk; rw [mem_shellNat_iff] at hk
        have hk1 : (1 + (k : ℝ)) ^ (2 * r) ≤ 2 ^ (2 * r) * ((2 : ℝ) ^ m) ^ (2 * r) := by
          have h1 : 1 + (k : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
            have h' : (1 + k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk.2.le
            simpa [pow_succ'] using h'
          exact (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans_eq
            (Real.mul_rpow zero_le_two (by positivity))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hk_term k hk_mem) 2
        rw [mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast (((2 + α) * (2 : ℝ) ^ m) ^ (α + 1 / 2)) 2,
          ← Real.rpow_mul (by positivity),
          show (α + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 1 by push_cast; ring,
          Real.mul_rpow (by linarith : 0 ≤ 2 + α) (by positivity),
          ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-((2 : ℝ) ^ m) / 10) =
            -((2 : ℝ) ^ m) / 5 by push_cast; ring] at hsq
        have hcomb := hsq.trans (mul_le_mul_of_nonneg_left ha_Sm_sq (by positivity))
        rw [show (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m by rw [pow_add]; ring] at hcomb
        have hprod := mul_le_mul hk1 hcomb (sq_nonneg _) (by positivity)
        refine hprod.trans_eq ?_
        have hpow_2m : ((2 : ℝ) ^ m) ^ (2 * r) * ((2 : ℝ) ^ m) ^ (2 * α + 1) * (2 : ℝ) ^ m =
            ((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) := by
          have hmpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          calc ((2 : ℝ) ^ m) ^ (2 * r) * ((2 : ℝ) ^ m) ^ (2 * α + 1) * (2 : ℝ) ^ m
              = ((2 : ℝ) ^ m) ^ (2 * r + (2 * α + 1)) * ((2 : ℝ) ^ m) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hmpos, Real.rpow_one]
            _ = ((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) := by
                rw [← Real.rpow_add hmpos]; congr 1; ring
        calc 2 ^ (2 * r) * ((2 : ℝ) ^ m) ^ (2 * r) *
              (C_exp ^ 2 * ((2 + α) ^ (2 * α + 1) * ((2 : ℝ) ^ m) ^ (2 * α + 1)) *
                Real.exp (-((2 : ℝ) ^ m) / 5) *
                (4 * (2 : ℝ) ^ m * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2))
            = (2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1) * 4) *
                ((((2 : ℝ) ^ m) ^ (2 * r) * ((2 : ℝ) ^ m) ^ (2 * α + 1) * (2 : ℝ) ^ m) *
                  Real.exp (-((2 : ℝ) ^ m) / 5)) *
                ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by ring
          _ = _ := by rw [hpow_2m]
      have hcard_m : ((shellNat m).card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast card_shellNat_le m
      have hterm_nn : 0 ≤ (2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1) * 4) *
          (((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) * Real.exp (-((2 : ℝ) ^ m) / 5)) *
          ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by positivity
      have hmpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpow_p : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) =
          ((2 : ℝ) ^ m) ^ p_exp := by
        calc (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2)
            = ((2 : ℝ) ^ m) ^ (1 : ℝ) * ((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) := by
              rw [Real.rpow_one]
          _ = ((2 : ℝ) ^ m) ^ p_exp := by
              rw [← Real.rpow_add hmpos]; dsimp [p_exp]; congr 1; ring
      calc ∑ k ∈ shellNat m, (1 + (k : ℝ)) ^ (2 * r) *
            ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2
          ≤ ((shellNat m).card : ℝ) *
              ((2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1) * 4) *
                (((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) * Real.exp (-((2 : ℝ) ^ m) / 5)) *
                ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hk_sq
        _ ≤ (2 : ℝ) ^ m *
              ((2 ^ (2 * r) * C_exp ^ 2 * (2 + α) ^ (2 * α + 1) * 4) *
                (((2 : ℝ) ^ m) ^ (2 * r + 2 * α + 2) * Real.exp (-((2 : ℝ) ^ m) / 5)) *
                ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_m hterm_nn
        _ = C_tail * (((2 : ℝ) ^ m) ^ p_exp * Real.exp (-((2 : ℝ) ^ m) / 5)) *
              ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
            dsimp [C_tail]; rw [← hpow_p]; ring
  calc ∑ m ∈ Finset.range M, ∑ k ∈ shellNat m,
        (1 + (k : ℝ)) ^ (2 * r) * ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2
      ≤ ∑ m ∈ Finset.range M,
          C_tail * (((2 : ℝ) ^ m) ^ p_exp * Real.exp (-((2 : ℝ) ^ m) / 5)) *
            ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hm_bound m
    _ = C_tail * (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ p_exp * Real.exp (-((2 : ℝ) ^ m) / 5)) *
          ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C_tail * S_tail * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2 := by
        have hsum_le := hsum_m.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hCtail_pos.le)
          (tsum_nonneg fun _ ↦ by positivity)

/-! ### 6. Main Theorem -/

/-- Weighted Sobolev-to-Jacobi decay inequality on `𝕋`: for `α ≥ 0` and `r > 1 / 2`, there
exists `C > 0` such that for every continuous `g ∈ H^r(𝕋)`,
`∑' k, (1 + k)^{2r} |⟪g, pTilde α k⟫_{w_α}|^2 ≤ C * sobolevNormSq 1 r (fun x ↦ g (x 0))`. -/
theorem tsum_rpow_norm_sq_jacobi_le {α r : ℝ} (hα : 0 ≤ α) (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (g : UnitAddCircle → ℂ), Continuous g →
      MemWeightedSobolev 1 r (fun x : UnitAddTorus (Fin 1) ↦ g (x 0)) →
        ∑' k : ℕ, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
          C * sobolevNormSq 1 r (fun x : UnitAddTorus (Fin 1) ↦ g (x 0)) := by
  obtain ⟨C1, hC1, hMain⟩ := main_shell_sum_le (α := α) hα hr
  obtain ⟨C2, hC2, hTail⟩ := tail_shell_sum_le (α := α) hα hr
  refine ⟨2 * C1 + 2 * C2, by positivity, fun g hg_cont hg_sob ↦ ?_⟩
  let gTilde : UnitAddTorus (Fin 1) → ℂ := fun x ↦ g (x 0)
  let a : ℤ → ℂ := fun l ↦ torusFourierCoeff gTilde (fun _ ↦ l)
  obtain ⟨ha_norm, ha_sob, hsob_eq, hhas⟩ := summable_int_setup hr hg_cont hg_sob
  have hc_shell : ∀ k : ℕ, Summable (fun q : ℕ ↦ ‖cShell α a k q‖) ∧
      (∫ y in (-1 : ℝ)..1,
        g (y : UnitAddCircle) * (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
        ∑' q : ℕ, cShell α a k q :=
    fun k ↦ c_eq_tsum_cShell hα ha_norm hhas k
  have hsplit_k : ∀ m k : ℕ,
      ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) * (((pTilde α k).eval y : ℝ) : ℂ) *
          ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2 +
          2 * ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2 := by
    intro m k
    have hsum_c : Summable (fun q : ℕ ↦ cShell α a k q) := (hc_shell k).1.of_norm
    have hadd := hsum_c.sum_add_tsum_compl (s := Finset.range (m - 6))
    let Sc : Set ℕ := (↑(Finset.range (m - 6)) : Set ℕ)ᶜ
    have hcompl : (∑' q : Sc, cShell α a k q.1) =
        ∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1 := by
      let e : Sc ≃ {q : ℕ // m ≤ q + 6} :=
        ⟨fun q ↦ ⟨q.1, by
            have hq := q.2
            simp only [Sc, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range] at hq; omega⟩,
         fun q ↦ ⟨q.1, by
            have hq := q.2
            simp only [Sc, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]; omega⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      exact Equiv.tsum_eq e (fun q ↦ cShell α a k q.1)
    rw [(hc_shell k).2, ← hadd, hcompl]
    set u := ∑ q ∈ Finset.range (m - 6), cShell α a k q
    set v := ∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1
    have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]
  have hrange_bound : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 + (k : ℝ)) ^ (2 * r) *
        ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
      (2 * C1 + 2 * C2) * sobolevNormSq 1 r gTilde := by
    intro N
    have hsub : ∑ k ∈ Finset.range N, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
        ∑ k ∈ (Finset.range (N + 1)).biUnion shellNat, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_subset_biUnion_shellNat N)
        (fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
    rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_shellNat hne)] at hsub
    have hm_le : ∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
        2 * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m,
            (1 + (k : ℝ)) ^ (2 * r) * ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2) +
          2 * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m,
            (1 + (k : ℝ)) ^ (2 * r) * ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2) := by
      have hpoint : ∀ m k : ℕ, (1 + (k : ℝ)) ^ (2 * r) *
            ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
              (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
          2 * ((1 + (k : ℝ)) ^ (2 * r) * ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2) +
            2 * ((1 + (k : ℝ)) ^ (2 * r) * ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2) := by
        intro m k
        exact (mul_le_mul_of_nonneg_left (hsplit_k m k)
          (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
      calc ∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m, _
          ≤ ∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m,
              (2 * ((1 + (k : ℝ)) ^ (2 * r) *
                ‖∑' q : {q : ℕ // m ≤ q + 6}, cShell α a k q.1‖ ^ 2) +
               2 * ((1 + (k : ℝ)) ^ (2 * r) *
                ‖∑ q ∈ Finset.range (m - 6), cShell α a k q‖ ^ 2)) :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ hpoint m k
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hM := hMain a ha_sob (fun k ↦ (hc_shell k).1) (N + 1)
    have hT := hTail a ha_sob (N + 1)
    calc ∑ k ∈ Finset.range N, _
        ≤ ∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m, _ := hsub
      _ ≤ 2 * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m, _) +
            2 * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ shellNat m, _) := hm_le
      _ ≤ 2 * (C1 * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) +
            2 * (C2 * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * r) * ‖a l‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hM zero_le_two)
            (mul_le_mul_of_nonneg_left hT zero_le_two)
      _ = (2 * C1 + 2 * C2) * sobolevNormSq 1 r gTilde := by rw [← hsob_eq]; ring
  exact Real.tsum_le_of_sum_range_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) hrange_bound

end

end Papers.arxiv_2208_02891
