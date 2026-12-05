module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daher Mohammad, "Caracterisation d'une
   norme Frechet differentiable pour les Banach duaux complexes", arXiv:2209.02773 (v1),
   https://arxiv.org/abs/2209.02773v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2209_02773.FrechetDual
public import Papers.arxiv_2209_02773.GateauxDyadic
public import Papers.arxiv_2209_02773.WeakStarLpDuality
public import TauCeti.MeasureTheory.Function.Lp.Indicator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gâteaux Smoothness of Duals of Bochner `Lᵖ` Spaces

This module formalizes the final results of Daher Mohammad's preprint `arXiv:2209.02773v1` under
standard Lean axioms: Gâteaux differentiability of the norm on `VB^r(Ω, X*)` for dyadic exponents
`r = 2^n` (`n ≥ 1`) and arbitrary exponents `1 < q < ∞`, isometric reduction of closed separable
subspaces of `Lᵖ(Ω, X)` to `Lᵖ(Ω, X₁)` with `X₁ ⊆ X` closed and separable, and the main theorem
that `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm whenever `(Ω, μ)` is
a probability (or `σ`-finite) measure space, `1 < p < ∞`, and `StrongDual 𝕜 X` has a Gâteaux
differentiable norm.

## Main declarations

* `Papers.arxiv_2209_02773.exists_const_abs_rpow_symm_div_le`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_forall_rpow_ne_zero`: uniform
  `[-1, 1] \ {0}` domination and symmetric `q`-th-power difference-quotient characterization of
  Gâteaux smoothness for arbitrary real exponents `q > 1`.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_vbp`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_vbp_pow_two_pow`: Gâteaux smoothness of
  `VBp 𝕜 q μ X` for all `1 < q < ∞` and its dyadic-exponent specialization `r = 2^n` (`n ≥ 1`).
* `Papers.arxiv_2209_02773.exists_separable_subspace_linearIsometry_lp`: every closed separable
  `𝕜`-subspace `Y` of `MeasureTheory.Lp X p μ` embeds linearly isometrically into
  `MeasureTheory.Lp X₁ p μ` for a closed separable `𝕜`-subspace `X₁` of `X`.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_lp_of_sigmaFinite`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_lp`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_lp_complex`: main theorem that
  `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm for `1 < p < ∞`
  whenever `StrongDual 𝕜 X` has a Gâteaux differentiable norm.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_lp_bool_lp_three`,
  `Papers.arxiv_2209_02773.not_isGateauxDifferentiableNorm_strongDual_lp_dirac_piLp_one_fin_two`:
  joint intended-domain non-vacuity witness on a non-degenerate probability space with an
  infinite-dimensional non-Hilbert Banach target, and sharpness witness for a non-smooth dual
  target.

## Source correspondence

* `\label{UUU}`: `isGateauxDifferentiableNorm_vbp_pow_two_pow` and
  `isGateauxDifferentiableNorm_vbp`.
* `\label{ts}`: `exists_separable_subspace_linearIsometry_lp`,
  `isGateauxDifferentiableNorm_strongDual_lp_of_sigmaFinite`,
  `isGateauxDifferentiableNorm_strongDual_lp`,
  `isGateauxDifferentiableNorm_strongDual_lp_complex`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2209_02773

/-! ### 1. Real-Power `q > 1` Difference-Quotient Criterion for Gâteaux Smoothness -/

section RealPowerCriterion

private lemma rpow_sub_rpow_abs_le {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ q - b ^ q| ≤ q * (a + b) ^ (q - 1) * |a - b| := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u < v →
      v ^ q - u ^ q ≤ q * (u + v) ^ (q - 1) * (v - u) := by
    intro u v hu huv
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc u v) :=
      fun x _ ↦ (Real.continuousAt_rpow_const x q (Or.inr hq0.le)).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo u v, HasDerivAt (fun x : ℝ ↦ x ^ q) (q * x ^ (q - 1)) x :=
      fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans_lt hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
      (fun x : ℝ ↦ q * x ^ (q - 1)) huv hcont hderiv
    have hdiff_pos : 0 < v - u := sub_pos.mpr huv
    have hmul : v ^ q - u ^ q = q * c ^ (q - 1) * (v - u) := by
      rw [eq_div_iff hdiff_pos.ne'] at hslope; exact hslope.symm
    rw [hmul]
    have hc_nonneg : 0 ≤ c := hu.trans hc.1.le
    have hc_le : c ≤ u + v := by linarith [hc.2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_nonneg hc_le hq1) hq0.le) hdiff_pos.le
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.rpow_lt_rpow ha hab hq0)),
      abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    exact haux ha hab
  · simp
  · rw [abs_of_pos (sub_pos.mpr (Real.rpow_lt_rpow hb hba hq0)), abs_of_pos (sub_pos.mpr hba),
      add_comm a b]
    exact haux hb hba

private lemma add_rpow_le_two_rpow_mul {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax_nonneg : 0 ≤ max a b := le_max_of_le_left ha
  have hsum_le : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow_max : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)
  calc
    (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hsum_le hq
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two hmax_nonneg
    _ ≤ 2 ^ q * (a ^ q + b ^ q) :=
          mul_le_mul_of_nonneg_left hpow_max (Real.rpow_nonneg zero_le_two q)

/-- Uniform domination on `[-1, 1] \ {0}` for the symmetric `q`-th-power difference quotient
`(‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) / t` for any real exponent `q > 1`. -/
theorem exists_const_abs_rpow_symm_div_le {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x h : Y) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 \ {0} →
      |(‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) / t| ≤ C * (‖x‖ ^ q + ‖h‖ ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  refine ⟨q * (2 : ℝ) ^ (2 * q), mul_pos hq0 (Real.rpow_pos_of_pos zero_lt_two _), ?_⟩
  intro x h t ht
  have ht_abs_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.1, ht.1.2⟩
  have ht_ne : t ≠ 0 := ht.2
  have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
  have h_one_sided : ∀ u : Y,
      |‖x + t • u‖ ^ q - ‖x‖ ^ q| ≤ q * 2 ^ (q - 1) * (‖x‖ + ‖u‖) ^ q * |t| := by
    intro u
    have hdiff_le : |‖x + t • u‖ - ‖x‖| ≤ |t| * ‖u‖ := by
      calc
        |‖x + t • u‖ - ‖x‖| ≤ ‖(x + t • u) - x‖ := abs_norm_sub_norm_le _ _
        _ = ‖t • u‖ := by rw [add_sub_cancel_left]
        _ = |t| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hsum_le : ‖x + t • u‖ + ‖x‖ ≤ 2 * (‖x‖ + ‖u‖) := by
      have htri : ‖x + t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_add_le x (t • u)
      rw [norm_smul, Real.norm_eq_abs] at htri
      nlinarith [norm_nonneg u]
    have hpow_le : (‖x + t • u‖ + ‖x‖) ^ (q - 1) ≤ (2 * (‖x‖ + ‖u‖)) ^ (q - 1) :=
      Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum_le hq1
    have hu_le : ‖u‖ ≤ ‖x‖ + ‖u‖ := le_add_of_nonneg_left (norm_nonneg x)
    calc
      |‖x + t • u‖ ^ q - ‖x‖ ^ q|
          ≤ q * (‖x + t • u‖ + ‖x‖) ^ (q - 1) * |‖x + t • u‖ - ‖x‖| :=
            rpow_sub_rpow_abs_le hq (norm_nonneg _) (norm_nonneg _)
      _ ≤ q * (2 * (‖x‖ + ‖u‖)) ^ (q - 1) * (|t| * ‖u‖) := by gcongr
      _ = q * (2 ^ (q - 1) * (‖x‖ + ‖u‖) ^ (q - 1)) * (|t| * ‖u‖) := by
            rw [Real.mul_rpow zero_le_two (add_nonneg (norm_nonneg x) (norm_nonneg u))]
      _ ≤ q * (2 ^ (q - 1) * (‖x‖ + ‖u‖) ^ (q - 1)) * (|t| * (‖x‖ + ‖u‖)) := by gcongr
      _ = q * 2 ^ (q - 1) * ((‖x‖ + ‖u‖) ^ (q - 1) * (‖x‖ + ‖u‖) ^ (1 : ℝ)) * |t| := by
            rw [Real.rpow_one]; ring
      _ = q * 2 ^ (q - 1) * (‖x‖ + ‖u‖) ^ q * |t| := by
            rw [← Real.rpow_add_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg u)) hq1
              zero_le_one, sub_add_cancel]
  have hpos_bound := h_one_sided h
  have hneg_bound : |‖x - t • h‖ ^ q - ‖x‖ ^ q| ≤ q * 2 ^ (q - 1) * (‖x‖ + ‖h‖) ^ q * |t| := by
    simpa [sub_eq_add_neg, smul_neg, norm_neg] using h_one_sided (-h)
  have hnum_bound : |‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q| ≤
      (2 * q * 2 ^ (q - 1) * (‖x‖ + ‖h‖) ^ q) * |t| := by
    have hsplit : ‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q =
        (‖x + t • h‖ ^ q - ‖x‖ ^ q) + (‖x - t • h‖ ^ q - ‖x‖ ^ q) := by ring
    rw [hsplit]
    calc
      |(‖x + t • h‖ ^ q - ‖x‖ ^ q) + (‖x - t • h‖ ^ q - ‖x‖ ^ q)|
          ≤ |‖x + t • h‖ ^ q - ‖x‖ ^ q| + |‖x - t • h‖ ^ q - ‖x‖ ^ q| := abs_add_le _ _
      _ ≤ (2 * q * 2 ^ (q - 1) * (‖x‖ + ‖h‖) ^ q) * |t| := by linarith
  rw [abs_div, div_le_iff₀ ht_pos]
  calc
    |‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q|
        ≤ (2 * q * 2 ^ (q - 1) * (‖x‖ + ‖h‖) ^ q) * |t| := hnum_bound
    _ ≤ (2 * q * 2 ^ (q - 1) * (2 ^ q * (‖x‖ ^ q + ‖h‖ ^ q))) * |t| := by
          gcongr
          exact add_rpow_le_two_rpow_mul hq0.le (norm_nonneg x) (norm_nonneg h)
    _ = (q * (2 : ℝ) ^ (2 * q)) * (‖x‖ ^ q + ‖h‖ ^ q) * |t| := by
          have h2eq : (2 : ℝ) * 2 ^ (q - 1) * 2 ^ q = (2 : ℝ) ^ (2 * q) := by
            calc
              (2 : ℝ) * 2 ^ (q - 1) * 2 ^ q
                  = (2 : ℝ) ^ (1 : ℝ) * 2 ^ (q - 1) * 2 ^ q := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (1 + (q - 1) + q) := by
                    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
              _ = (2 : ℝ) ^ (2 * q) := by ring_nf
          calc
            (2 * q * 2 ^ (q - 1) * (2 ^ q * (‖x‖ ^ q + ‖h‖ ^ q))) * |t|
                = q * ((2 : ℝ) * 2 ^ (q - 1) * 2 ^ q) * (‖x‖ ^ q + ‖h‖ ^ q) * |t| := by ring
            _ = (q * (2 : ℝ) ^ (2 * q)) * (‖x‖ ^ q + ‖h‖ ^ q) * |t| := by rw [h2eq]

private lemma norm_sub_le_inv_mul_rpow_sub {q a c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hc : 0 < c) :
    a - c ≤ (1 / q) * c ^ (1 - q) * (a ^ q - c ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_inv_pos : 0 < 1 / q := one_div_pos.mpr hq0
  have hq_inv_lt_one : 1 / q < 1 := (div_lt_one hq0).mpr hq
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hq0.ne', zero_sub, zero_sub, mul_neg, neg_le_neg_iff]
    have hpow : c ^ (1 - q) * c ^ q = c := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
    calc
      (1 / q) * c ^ (1 - q) * c ^ q = (1 / q) * (c ^ (1 - q) * c ^ q) := by ring
      _ = (1 / q) * c := by rw [hpow]
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right hq_inv_lt_one.le hc.le
      _ = c := one_mul c
  · have hslope_bound : ∀ {u v : ℝ}, 0 < u → u < v →
        v ^ (1 / q) - u ^ (1 / q) ≤ (1 / q) * u ^ (1 / q - 1) * (v - u) ∧
          (1 / q) * v ^ (1 / q - 1) * (v - u) ≤ v ^ (1 / q) - u ^ (1 / q) := by
      intro u v hu huv
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 / q)) (Icc u v) :=
        fun x hx ↦ (Real.continuousAt_rpow_const x (1 / q)
          (Or.inl (hu.trans_le hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Ioo u v,
          HasDerivAt (fun x : ℝ ↦ x ^ (1 / q)) ((1 / q) * x ^ (1 / q - 1)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / q))
        (fun x : ℝ ↦ (1 / q) * x ^ (1 / q - 1)) huv hcont hderiv
      have hdiff_pos : 0 < v - u := sub_pos.mpr huv
      have hmul : v ^ (1 / q) - u ^ (1 / q) = (1 / q) * ξ ^ (1 / q - 1) * (v - u) := by
        rw [eq_div_iff hdiff_pos.ne'] at hslope; exact hslope.symm
      have hexp_neg : 1 / q - 1 ≤ 0 := sub_nonpos.mpr hq_inv_lt_one.le
      have hξ_pos : 0 < ξ := hu.trans hξ.1
      rw [hmul]
      refine ⟨?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu hξ.1.le hexp_neg) hq_inv_pos.le) hdiff_pos.le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le hexp_neg) hq_inv_pos.le) hdiff_pos.le
    have ha_eq : (a ^ q) ^ (1 / q) = a := by
      rw [← Real.rpow_mul ha, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hc_eq : (c ^ q) ^ (1 / q) = c := by
      rw [← Real.rpow_mul hc.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hcexp : (c ^ q) ^ (1 / q - 1) = c ^ (1 - q) := by
      rw [← Real.rpow_mul hc.le]
      congr 1; field_simp [hq0.ne']
    rcases lt_trichotomy a c with hac | rfl | hca
    · have hpow_lt : a ^ q < c ^ q := Real.rpow_lt_rpow ha_pos.le hac hq0
      have h2 := (hslope_bound (Real.rpow_pos_of_pos ha_pos q) hpow_lt).2
      rw [ha_eq, hc_eq, hcexp] at h2
      linarith
    · simp
    · have hpow_lt : c ^ q < a ^ q := Real.rpow_lt_rpow hc.le hca hq0
      have h1 := (hslope_bound (Real.rpow_pos_of_pos hc q) hpow_lt).1
      rw [ha_eq, hc_eq, hcexp] at h1
      exact h1

private lemma hasDerivAt_norm_rpow_add_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : ℝ} {x : Y} (hx : x ≠ 0) (h : Y)
    (hG : IsGateauxDifferentiableNorm Y) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ q) D 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨L, hL⟩ := isGateauxDifferentiableNorm_iff_hasDerivAt.mp hG x hx h
  refine ⟨q * ‖x‖ ^ (q - 1) * L, ?_⟩
  have hL' : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖) L 0 := hL
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * ‖x + (0 : ℝ) • h‖ ^ (q - 1))
      ‖x + (0 : ℝ) • h‖ := by
    rw [zero_smul, add_zero]
    exact Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
  convert hrpow.comp (0 : ℝ) hL' using 1
  · rfl
  · rw [zero_smul, add_zero]

/-- Characterization of Gâteaux smoothness of the norm via symmetric `q`-th-power difference
quotients for an arbitrary real exponent `q > 1`. -/
theorem isGateauxDifferentiableNorm_iff_forall_rpow_ne_zero {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ} (hq : 1 < q) :
    IsGateauxDifferentiableNorm Y ↔
      ∀ x : Y, x ≠ 0 → ∀ h : Y,
        Filter.Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) / t)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  constructor
  · intro hG x hx h
    obtain ⟨D, hD_pos⟩ := hasDerivAt_norm_rpow_add_smul hx h hG
    have hD_neg : HasDerivAt (fun t : ℝ ↦ ‖x - t • h‖ ^ q) (-D) 0 := by
      have heq : (fun t : ℝ ↦ ‖x - t • h‖ ^ q) = (fun t : ℝ ↦ ‖x + t • h‖ ^ q) ∘ Neg.neg := by
        ext t; simp [sub_eq_add_neg, neg_smul]
      rw [heq]
      have hD_pos' : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ q) D (-0) := by simpa using hD_pos
      convert hD_pos'.comp (0 : ℝ) (hasDerivAt_neg 0) using 1
      ring
    have hD_sum : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) 0 0 := by
      simpa using (hD_pos.add hD_neg).sub_const (2 * ‖x‖ ^ q)
    rw [hasDerivAt_iff_tendsto_slope] at hD_sum
    refine hD_sum.congr fun t ↦ ?_
    simp [slope_def_field]; ring
  · intro hrpow
    refine isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT.mpr fun x hx h ↦ ?_
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set C : ℝ := (1 / q) * ‖x‖ ^ (1 - q)
    have hlim : Tendsto (fun t : ℝ ↦ C * ((‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) / t))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
        nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      simpa using ((hrpow x hx h).mono_left hsub).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    · have ht_pos : 0 < t := ht
      have hconv : 2 * ‖x‖ ≤ ‖x + t • h‖ + ‖x - t • h‖ := by
        calc
          2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          _ = ‖(x + t • h) + (x - t • h)‖ := by
            congr 1; rw [two_smul]; abel
          _ ≤ ‖x + t • h‖ + ‖x - t • h‖ := norm_add_le _ _
      exact div_nonneg (sub_nonneg.mpr hconv) ht_pos.le
    · have ht_pos : 0 < t := ht
      have h1 := norm_sub_le_inv_mul_rpow_sub hq (norm_nonneg (x + t • h)) hx_pos
      have h2 := norm_sub_le_inv_mul_rpow_sub hq (norm_nonneg (x - t • h)) hx_pos
      have hnum : ‖x + t • h‖ + ‖x - t • h‖ - 2 * ‖x‖ ≤
          C * (‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) := by
        dsimp only [C]; linarith
      rw [div_le_iff₀ ht_pos]
      have hC_eq : C * ((‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) / t) * t =
          C * (‖x + t • h‖ ^ q + ‖x - t • h‖ ^ q - 2 * ‖x‖ ^ q) := by
        rw [mul_assoc, div_mul_cancel₀ _ ht_pos.ne']
      exact hnum.trans_eq hC_eq.symm

end RealPowerCriterion

/-! ### 2. Gâteaux Smoothness of `VBp 𝕜 q μ X` for `1 < q < ∞` and Dyadic `r = 2^n` -/

section VBpSmoothness

/-- **Gâteaux smoothness of `VB^q(Ω, X*)` for `1 < q < ∞`**: for a separable normed space `X`
over `RCLike 𝕜` and any exponent `1 < q < ∞`, if `StrongDual 𝕜 X` has a Gâteaux differentiable
norm, then `VBp 𝕜 q μ X` has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_vbp {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞)
    (hX : IsGateauxDifferentiableNorm (StrongDual 𝕜 X)) :
    have : Fact (1 ≤ q) := ⟨hq.le⟩
    IsGateauxDifferentiableNorm (VBp 𝕜 q μ X) := by
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  set r : ℝ := q.toReal
  have hr : 1 < r := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hq_top hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨C, _, hC⟩ := exists_const_abs_rpow_symm_div_le (Y := StrongDual 𝕜 X) hr
  refine (isGateauxDifferentiableNorm_iff_forall_rpow_ne_zero hr).mpr fun F _ H ↦ ?_
  let g : ℝ → Ω → ℝ := fun t ω ↦
    (‖F.rep ω + t • H.rep ω‖ ^ r + ‖F.rep ω - t • H.rep ω‖ ^ r - 2 * ‖F.rep ω‖ ^ r) / t
  let bound : Ω → ℝ := fun ω ↦ C * (‖F.rep ω‖ ^ r + ‖H.rep ω‖ ^ r)
  have hbound_int : Integrable bound μ :=
    ((F.integrable_norm_rep_rpow hq0 hq_top).add
      (H.integrable_norm_rep_rpow hq0 hq_top)).const_mul C
  have hg_meas : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, AEStronglyMeasurable (g t) μ :=
    Eventually.of_forall fun t ↦ by
      have hF_meas : Measurable (fun ω ↦ ‖F.rep ω‖) :=
        IsWeakStarMeasurable.measurable_norm F.isWeakStarMeasurable_rep
      have hH_meas : Measurable (fun ω ↦ ‖H.rep ω‖) :=
        IsWeakStarMeasurable.measurable_norm H.isWeakStarMeasurable_rep
      have hadd_meas : Measurable (fun ω ↦ ‖F.rep ω + t • H.rep ω‖) :=
        IsWeakStarMeasurable.measurable_norm
          (IsWeakStarMeasurable.add F.isWeakStarMeasurable_rep
            (IsWeakStarMeasurable.smul t H.isWeakStarMeasurable_rep))
      have hsub_meas : Measurable (fun ω ↦ ‖F.rep ω - t • H.rep ω‖) :=
        IsWeakStarMeasurable.measurable_norm
          (IsWeakStarMeasurable.sub F.isWeakStarMeasurable_rep
            (IsWeakStarMeasurable.smul t H.isWeakStarMeasurable_rep))
      exact (((hadd_meas.pow_const r).add (hsub_meas.pow_const r)).sub
        ((hF_meas.pow_const r).const_mul 2)).div_const t |>.aestronglyMeasurable
  have hg_dom : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ bound ω := by
    have hmem : Set.Icc (-1 : ℝ) 1 \ {0} ∈ nhdsWithin (0 : ℝ) {0}ᶜ := by
      rw [Set.sdiff_eq_compl_inter]
      exact inter_mem_nhdsWithin {0}ᶜ
        (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with t ht
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hC (F.rep ω) (H.rep ω) t ht
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ ↦ g t ω) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    refine Eventually.of_forall fun ω ↦ ?_
    rcases eq_or_ne (F.rep ω) 0 with hω0 | hω_ne
    · have heq : (fun t : ℝ ↦ g t ω) =
          fun t : ℝ ↦ (2 * ‖H.rep ω‖ ^ r) * (|t| ^ r / t) := by
        ext t
        simp only [g, hω0, zero_add, zero_sub, norm_zero, Real.zero_rpow hr0.ne', mul_zero,
          sub_zero, norm_neg, norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg t) (norm_nonneg (H.rep ω))]
        ring
      rw [heq]
      have hdiv_zero : Tendsto (fun t : ℝ ↦ |t| ^ r / t) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : (fun t : ℝ ↦ ‖|t| ^ r / t‖) = fun t : ℝ ↦ |t| ^ (r - 1) := by
          ext t
          rcases eq_or_ne t 0 with rfl | ht
          · simp [Real.zero_rpow hr0.ne', Real.zero_rpow (sub_pos.mpr hr).ne']
          · have ht_pos : 0 < |t| := abs_pos.mpr ht
            rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg ht_pos.le r)]
            have h1 : |t| ^ r = |t| ^ (r - 1) * |t| ^ (1 : ℝ) := by
              rw [← Real.rpow_add ht_pos, sub_add_cancel]
            rw [h1, Real.rpow_one, mul_div_cancel_right₀ _ ht_pos.ne']
        rw [hnorm_eq]
        have ht0 : Tendsto (fun t : ℝ ↦ |t|) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa [Real.zero_rpow (sub_pos.mpr hr).ne', Function.comp_def] using
          (Real.continuousAt_rpow_const 0 (r - 1) (Or.inr (sub_nonneg.mpr hr.le))).tendsto.comp ht0
      simpa using hdiv_zero.const_mul (2 * ‖H.rep ω‖ ^ r)
    · exact ((isGateauxDifferentiableNorm_iff_forall_rpow_ne_zero hr).mp hX) (F.rep ω) hω_ne
        (H.rep ω)
  have hint_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ ω, g t ω ∂μ) (nhdsWithin 0 {0}ᶜ) (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hg_meas hg_dom hbound_int hg_lim
  simp only [integral_zero] at hint_tendsto
  have hquot_eq : (fun t : ℝ ↦ (‖F + t • H‖ ^ r + ‖F - t • H‖ ^ r - 2 * ‖F‖ ^ r) / t) =
      fun t : ℝ ↦ ∫ ω, g t ω ∂μ := by
    ext t
    rw [F.norm_rpow_eq_integral_norm_rep_rpow hq0 hq_top,
      (F + t • H).norm_rpow_eq_integral_norm_rep_rpow hq0 hq_top,
      (F - t • H).norm_rpow_eq_integral_norm_rep_rpow hq0 hq_top]
    have hae_add : (fun ω ↦ ‖(F + t • H).rep ω‖ ^ r) =ᵐ[μ]
        fun ω ↦ ‖F.rep ω + t • H.rep ω‖ ^ r := by
      filter_upwards [VBp.rep_add_ae F (t • H), VBp.rep_smul_ae t H] with ω h₁ h₂
      have h1' : (F + t • H).rep ω = F.rep ω + (t • H).rep ω := h₁
      have h2' : (t • H).rep ω = t • H.rep ω := h₂
      rw [h1', h2']
    have hae_sub : (fun ω ↦ ‖(F - t • H).rep ω‖ ^ r) =ᵐ[μ]
        fun ω ↦ ‖F.rep ω - t • H.rep ω‖ ^ r := by
      filter_upwards [VBp.rep_sub_ae F (t • H), VBp.rep_smul_ae t H] with ω h₁ h₂
      have h1' : (F - t • H).rep ω = F.rep ω - (t • H).rep ω := h₁
      have h2' : (t • H).rep ω = t • H.rep ω := h₂
      rw [h1', h2']
    have hint_pos : Integrable (fun ω ↦ ‖F.rep ω + t • H.rep ω‖ ^ r) μ :=
      ((F + t • H).integrable_norm_rep_rpow hq0 hq_top).congr hae_add
    have hint_neg : Integrable (fun ω ↦ ‖F.rep ω - t • H.rep ω‖ ^ r) μ :=
      ((F - t • H).integrable_norm_rep_rpow hq0 hq_top).congr hae_sub
    have hint_base : Integrable (fun ω ↦ 2 * ‖F.rep ω‖ ^ r) μ :=
      (F.integrable_norm_rep_rpow hq0 hq_top).const_mul 2
    have hsum_int : ∫ ω, ‖F.rep ω + t • H.rep ω‖ ^ r ∂μ + ∫ ω, ‖F.rep ω - t • H.rep ω‖ ^ r ∂μ =
        ∫ ω, (‖F.rep ω + t • H.rep ω‖ ^ r + ‖F.rep ω - t • H.rep ω‖ ^ r) ∂μ :=
      (integral_add hint_pos hint_neg).symm
    have hsub_int : ∫ ω, (‖F.rep ω + t • H.rep ω‖ ^ r + ‖F.rep ω - t • H.rep ω‖ ^ r) ∂μ -
        ∫ ω, 2 * ‖F.rep ω‖ ^ r ∂μ =
        ∫ ω, (‖F.rep ω + t • H.rep ω‖ ^ r + ‖F.rep ω - t • H.rep ω‖ ^ r - 2 * ‖F.rep ω‖ ^ r) ∂μ :=
      (integral_sub (hint_pos.add hint_neg) hint_base).symm
    rw [integral_congr_ae hae_add, integral_congr_ae hae_sub,
      ← integral_const_mul 2 (fun ω ↦ ‖F.rep ω‖ ^ r),
      hsum_int, hsub_int, ← integral_div]
  exact hquot_eq.symm ▸ hint_tendsto

/-- **Dyadic-exponent Gâteaux smoothness of `VB^{2^n}(Ω, X*)`**: for `n ≥ 1` (`r = 2 ^ n`) and a
separable normed space `X` over `RCLike 𝕜`, if `StrongDual 𝕜 X` has a Gâteaux differentiable
norm, then `VBp 𝕜 (r : ℝ≥0∞) μ X` has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_vbp_pow_two_pow {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {n : ℕ} (hn : 1 ≤ n)
    (hX : IsGateauxDifferentiableNorm (StrongDual 𝕜 X)) :
    have : Fact (1 ≤ ((2 ^ n : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast Nat.one_le_two_pow⟩
    IsGateauxDifferentiableNorm (VBp 𝕜 ((2 ^ n : ℕ) : ℝ≥0∞) μ X) := by
  have h2n : 1 < 2 ^ n := one_lt_pow₀ one_lt_two (Nat.one_le_iff_ne_zero.mp hn)
  have hq : (1 : ℝ≥0∞) < (2 ^ n : ℕ) := by exact_mod_cast h2n
  exact isGateauxDifferentiableNorm_vbp hq (ENNReal.natCast_ne_top _) hX

end VBpSmoothness

/-! ### 3. Separable Subspace Isometric Embedding for Bochner `Lᵖ` Spaces -/

section BochnerSeparableSubspace

/-- Every separable `𝕜`-subspace `Y` of `MeasureTheory.Lp X p μ` embeds linearly isometrically
into `MeasureTheory.Lp X₁ p μ` for a closed separable `𝕜`-subspace `X₁` of `X`. -/
theorem exists_separable_subspace_linearIsometry_lp {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Y : Submodule 𝕜 (MeasureTheory.Lp X p μ))
    [TopologicalSpace.SeparableSpace Y] :
    ∃ (X₁ : Submodule 𝕜 X), IsClosed (X₁ : Set X) ∧ TopologicalSpace.SeparableSpace X₁ ∧
      Nonempty (Y →ₗᵢ[𝕜] MeasureTheory.Lp X₁ p μ) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let y : ℕ → Y := TopologicalSpace.denseSeq Y
  let f : ℕ → Ω → X := fun k ↦
    (Lp.aestronglyMeasurable (y k : Lp X p μ)).mk (y k : Lp X p μ)
  have hf_str : ∀ k : ℕ, StronglyMeasurable (f k) := fun k ↦
    (Lp.aestronglyMeasurable (y k : Lp X p μ)).stronglyMeasurable_mk
  have hf_ae : ∀ k : ℕ, (y k : Lp X p μ) =ᵐ[μ] f k := fun k ↦
    (Lp.aestronglyMeasurable (y k : Lp X p μ)).ae_eq_mk
  let S : Set X := ⋃ k : ℕ, Set.range (f k)
  have hS_sep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun k ↦ (hf_str k).isSeparable_range
  let X₁ : Submodule 𝕜 X := (Submodule.span 𝕜 S).topologicalClosure
  have hX₁_closed : IsClosed (X₁ : Set X) := Submodule.isClosed_topologicalClosure _
  have hX₁_sep : TopologicalSpace.SeparableSpace X₁ := hS_sep.span.closure.separableSpace
  have hS_sub : S ⊆ (X₁ : Set X) :=
    Set.Subset.trans Submodule.subset_span (Submodule.le_topologicalClosure _)
  let qCLM : X →L[𝕜] X ⧸ X₁ :=
    X₁.mkQ.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact Submodule.Quotient.norm_mk_le X₁ x
  have hq_yk : ∀ k : ℕ, qCLM.compLp (y k : Lp X p μ) = 0 := fun k ↦ by
    refine Lp.ext ?_
    filter_upwards [qCLM.coeFn_compLp (y k : Lp X p μ), hf_ae k,
      Lp.coeFn_zero (X ⧸ X₁) p μ] with ω h₁ h₂ h₃
    rw [h₁, h₂, h₃, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero X₁).mpr (hS_sub (Set.mem_iUnion.mpr ⟨k, ω, rfl⟩))
  have hv_mem_ae : ∀ v : Y, ∀ᵐ ω ∂μ, (v : Lp X p μ) ω ∈ X₁ := fun v ↦ by
    have hcomp_zero : qCLM.compLp (v : Lp X p μ) = 0 := by
      let Φ : Y →L[𝕜] Lp (X ⧸ X₁) p μ := (qCLM.compLpL p μ).comp Y.subtypeL
      have hΦ_eq : Φ = 0 := ContinuousLinearMap.ext fun w ↦ by
        refine congrFun ((TopologicalSpace.denseRange_denseSeq Y).equalizer
          Φ.continuous continuous_zero (funext fun k ↦ ?_)) w
        exact hq_yk k
      exact DFunLike.congr_fun hΦ_eq v
    have hae_q : (fun ω ↦ qCLM ((v : Lp X p μ) ω)) =ᵐ[μ] (0 : Ω → X ⧸ X₁) := by
      filter_upwards [qCLM.coeFn_compLp (v : Lp X p μ),
        hcomp_zero ▸ Lp.coeFn_zero (X ⧸ X₁) p μ] with ω h₁ h₂
      rw [← h₁, h₂, Pi.zero_apply]
    refine hae_q.mono fun ω hω ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero X₁).mp hω
  classical
  let projFun : Y → Ω → X₁ := fun v ω ↦
    if h : (v : Lp X p μ) ω ∈ X₁ then ⟨(v : Lp X p μ) ω, h⟩ else 0
  have hproj_coe_ae : ∀ v : Y, (fun ω ↦ ((projFun v ω : X₁) : X)) =ᵐ[μ] (v : Lp X p μ) := fun v ↦ by
    refine (hv_mem_ae v).mono fun ω hω ↦ ?_
    dsimp only [projFun]
    split_ifs
    rfl
  have hproj_mem : ∀ v : Y, MemLp (projFun v) p μ := fun v ↦ by
    have haes : AEStronglyMeasurable (projFun v) μ :=
      (X₁.subtypeₗᵢ.isEmbedding).aestronglyMeasurable_comp_iff.mp
        ((Lp.aestronglyMeasurable (v : Lp X p μ)).congr (hproj_coe_ae v).symm)
    have heLp : eLpNorm (projFun v) p μ < ∞ := by
      have hnorm_ae : (fun ω ↦ ‖projFun v ω‖) =ᵐ[μ] (fun ω ↦ ‖(v : Lp X p μ) ω‖) :=
        (hproj_coe_ae v).mono fun ω hω ↦ congrArg norm hω
      rw [eLpNorm_congr_norm_ae haes (Lp.aestronglyMeasurable (v : Lp X p μ)) hnorm_ae]
      exact Lp.eLpNorm_lt_top (v : Lp X p μ)
    exact memLp_iff.2 heLp
  let toLpSub : Y → Lp X₁ p μ := fun v ↦ (hproj_mem v).toLp (projFun v)
  have htoLpSub_coe_ae : ∀ v : Y, (fun ω ↦ ((toLpSub v : Lp X₁ p μ) ω : X)) =ᵐ[μ] (v : Lp X p μ) :=
    fun v ↦ by
      filter_upwards [(hproj_mem v).coeFn_toLp, hproj_coe_ae v] with ω h₁ h₂
      rw [h₁, h₂]
  refine ⟨X₁, hX₁_closed, hX₁_sep, ⟨?_⟩⟩
  refine
    { toFun := toLpSub
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(hproj_mem (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add (toLpSub v₁) (toLpSub v₂),
          htoLpSub_coe_ae (v₁ + v₂), htoLpSub_coe_ae v₁, htoLpSub_coe_ae v₂,
          Lp.coeFn_add (v₁ : Lp X p μ) (v₂ : Lp X p μ)] with ω _ h₂ h₃ h₄ h₅ h₆
        apply Subtype.ext
        rw [h₂, Pi.add_apply, Submodule.coe_add, h₃, h₄, h₅, Submodule.coe_add, h₆, Pi.add_apply]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_smul c (toLpSub v),
          htoLpSub_coe_ae (c • v), htoLpSub_coe_ae v,
          Lp.coeFn_smul c (v : Lp X p μ)] with ω h₁ h₂ h₃ h₄
        apply Subtype.ext
        rw [RingHom.id_apply, h₁, Pi.smul_apply, Submodule.coe_smul, h₂, h₃,
          Submodule.coe_smul, h₄, Pi.smul_apply]
      norm_map' := fun v ↦ by
        change ‖toLpSub v‖ = ‖(v : Lp X p μ)‖
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        have hnorm_ae : (fun ω ↦ ‖(toLpSub v : Lp X₁ p μ) ω‖) =ᵐ[μ]
            (fun ω ↦ ‖(v : Lp X p μ) ω‖) :=
          (htoLpSub_coe_ae v).mono fun ω hω ↦ congrArg norm hω
        exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
          (Lp.aestronglyMeasurable _) hnorm_ae }

end BochnerSeparableSubspace

/-! ### 4. Gâteaux Smoothness of `(Lᵖ(Ω, X))*` and Non-Vacuity / Sharpness Witnesses -/

section BochnerDualSmoothnessMain

/-- **Gâteaux smoothness of `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` on `σ`-finite measure spaces**:
if `(Ω, μ)` is `σ`-finite, `1 < p < ∞`, and `StrongDual 𝕜 X` has a Gâteaux differentiable norm,
then `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_strongDual_lp_of_sigmaFinite {𝕜 : Type*} [RCLike 𝕜]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hX : IsGateauxDifferentiableNorm (StrongDual 𝕜 X)) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    IsGateauxDifferentiableNorm (StrongDual 𝕜 (MeasureTheory.Lp X p μ)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : p.HolderConjugate q := ENNReal.holderConjugate_iff.2
    (by dsimp [q]; rw [inv_inv]; exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp.le))
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  have hq_gt : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  refine isGateauxDifferentiableNorm_strongDual_of_forall_separable_subspace fun Y _ _ ↦ ?_
  obtain ⟨X₁, _, _, ⟨ι⟩⟩ := exists_separable_subspace_linearIsometry_lp μ Y
  have hX₁_dual : IsGateauxDifferentiableNorm (StrongDual 𝕜 X₁) :=
    isGateauxDifferentiableNorm_strongDual_of_linearIsometry X₁.subtypeₗᵢ hX
  have hVB : IsGateauxDifferentiableNorm (VBp 𝕜 q μ X₁) :=
    isGateauxDifferentiableNorm_vbp hq_gt hq_top hX₁_dual
  have hLpX₁_dual : IsGateauxDifferentiableNorm (StrongDual 𝕜 (MeasureTheory.Lp X₁ p μ)) :=
    (isGateauxDifferentiableNorm_iff_of_rclike_linearIsometryEquiv
      (vbpDualEquiv 𝕜 μ X₁ p q hp hp_top)).mp hVB
  exact isGateauxDifferentiableNorm_strongDual_of_linearIsometry ι hLpX₁_dual

/-- **Gâteaux smoothness of `(Lᵖ(Ω, X))*` on probability spaces**: for a probability space
`(Ω, μ)`, a normed space `X` over `RCLike 𝕜`, and `1 < p < ∞`, if `StrongDual 𝕜 X` has a Gâteaux
differentiable norm, then `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable
norm. -/
theorem isGateauxDifferentiableNorm_strongDual_lp {𝕜 : Type*} [RCLike 𝕜]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hX : IsGateauxDifferentiableNorm (StrongDual 𝕜 X)) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    IsGateauxDifferentiableNorm (StrongDual 𝕜 (MeasureTheory.Lp X p μ)) :=
  isGateauxDifferentiableNorm_strongDual_lp_of_sigmaFinite μ hp hp_top hX

/-- Complex normed-space specialization (`𝕜 = ℂ`) of `isGateauxDifferentiableNorm_strongDual_lp`. -/
theorem isGateauxDifferentiableNorm_strongDual_lp_complex
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hX : IsGateauxDifferentiableNorm (StrongDual ℂ X)) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    IsGateauxDifferentiableNorm (StrongDual ℂ (MeasureTheory.Lp X p μ)) :=
  isGateauxDifferentiableNorm_strongDual_lp μ hp hp_top hX

/-! #### Joint intended-domain non-vacuity and sharpness witnesses -/

/-- Joint intended-domain witness: on the probability space `(Bool, uniformBoolProb)` (`(1/2) •
Measure.count`) and the infinite-dimensional non-Hilbert complex Banach space
`X = MeasureTheory.Lp ℂ 3 Measure.count` on `ℕ`, `StrongDual ℂ (MeasureTheory.Lp X 3 μ)` has a
Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_strongDual_lp_bool_lp_three :
    have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    let μ : Measure Bool := ((1 / 2 : ℝ≥0∞)) • Measure.count
    have : IsProbabilityMeasure μ :=
      ⟨by
        rw [smul_apply, Measure.count_apply_finite _ Set.finite_univ,
          Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_bool]
        norm_num
        exact ENNReal.inv_mul_cancel two_ne_zero (by simp)⟩
    IsGateauxDifferentiableNorm
      (StrongDual ℂ
        (MeasureTheory.Lp
          (MeasureTheory.Lp ℂ 3 (Measure.count : Measure ℕ)) 3 μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  dsimp only
  set μ : Measure Bool := ((1 / 2 : ℝ≥0∞)) • Measure.count
  have : IsProbabilityMeasure μ :=
    ⟨by
      rw [smul_apply, Measure.count_apply_finite _ Set.finite_univ,
        Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_bool]
      norm_num
      exact ENNReal.inv_mul_cancel two_ne_zero (by simp)⟩
  have hX_frechet :
      IsFrechetDifferentiableNorm
        (StrongDual ℂ (MeasureTheory.Lp ℂ 3 (Measure.count : Measure ℕ))) :=
    isFrechetDifferentiableNorm_strongDual_lp_three_count
  have hX_gateaux :
      IsGateauxDifferentiableNorm
        (StrongDual ℂ (MeasureTheory.Lp ℂ 3 (Measure.count : Measure ℕ))) := by
    rw [isGateauxDifferentiableNorm_iff_hasDerivAt]
    intro a ha h
    have hd :
        HasFDerivAt
          (fun y : StrongDual ℂ (MeasureTheory.Lp ℂ 3 (Measure.count : Measure ℕ)) ↦ ‖y‖)
          (fderiv ℝ (fun y ↦ ‖y‖) a) (a + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]
      exact (isFrechetDifferentiableNorm_iff_differentiableAt.mp hX_frechet a ha).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add a
    exact ⟨_, hd.comp_hasDerivAt (0 : ℝ) hline⟩
  exact isGateauxDifferentiableNorm_strongDual_lp_complex μ (p := 3) (by norm_num) (by simp)
    hX_gateaux

/-- Base-space dual smoothness sharpness: on the probability space `(Unit, Measure.dirac ())` and
`X = PiLp 1 (fun _ : Fin 2 ↦ ℂ)` (whose dual fails Gâteaux smoothness),
`StrongDual ℂ (MeasureTheory.Lp X 2 (Measure.dirac ()))` does not have a Gâteaux differentiable
norm. -/
theorem not_isGateauxDifferentiableNorm_strongDual_lp_dirac_piLp_one_fin_two :
    ¬ IsGateauxDifferentiableNorm
      (StrongDual ℂ
        (MeasureTheory.Lp (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2
          (Measure.dirac () : Measure Unit))) := by
  intro hLp
  let ι : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →ₗᵢ[ℂ]
      MeasureTheory.Lp (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2 (Measure.dirac () : Measure Unit) :=
    { toFun := fun x ↦ indicatorConstLp 2 MeasurableSet.univ (by simp) x
      map_add' := fun x y ↦ indicatorConstLp_add.symm
      map_smul' := fun c x ↦ TauCeti.indicatorConstLp_smul MeasurableSet.univ (by simp) c x
      norm_map' := fun x ↦ by
        change ‖indicatorConstLp 2 MeasurableSet.univ (by simp) x‖ = ‖x‖
        rw [norm_indicatorConstLp (by norm_num) (by simp)]
        simp }
  have hX_dual : IsGateauxDifferentiableNorm (StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ))) :=
    isGateauxDifferentiableNorm_strongDual_of_linearIsometry ι hLp
  let j_bound : ∀ (x : Fin 2 → ℝ) (y : PiLp 1 (fun _ : Fin 2 ↦ ℂ)),
      ‖(x 0 : ℂ) * y 0 + (x 1 : ℂ) * y 1‖ ≤ ‖x‖ * ‖y‖ := fun x y ↦ by
    have h0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
    have hy : ‖y‖ = ‖y 0‖ + ‖y 1‖ := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    calc
      ‖(x 0 : ℂ) * y 0 + (x 1 : ℂ) * y 1‖
          ≤ ‖(x 0 : ℂ) * y 0‖ + ‖(x 1 : ℂ) * y 1‖ := norm_add_le _ _
      _ = |x 0| * ‖y 0‖ + |x 1| * ‖y 1‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖x‖ * ‖y 0‖ + ‖x‖ * ‖y 1‖ := by gcongr
      _ = ‖x‖ * ‖y‖ := by rw [hy]; ring
  let j_lin : (Fin 2 → ℝ) →ₗ[ℝ] StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) :=
    { toFun := fun x ↦
        LinearMap.mkContinuous
          { toFun := fun y ↦ (x 0 : ℂ) * y 0 + (x 1 : ℂ) * y 1
            map_add' := fun y z ↦ by simp; ring
            map_smul' := fun c y ↦ by simp; ring }
          ‖x‖ (j_bound x)
      map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦ by
        change ((x₁ 0 + x₂ 0 : ℝ) : ℂ) * y 0 + ((x₁ 1 + x₂ 1 : ℝ) : ℂ) * y 1 =
          ((x₁ 0 : ℂ) * y 0 + (x₁ 1 : ℂ) * y 1) + ((x₂ 0 : ℂ) * y 0 + (x₂ 1 : ℂ) * y 1)
        push_cast; ring
      map_smul' := fun r x ↦ ContinuousLinearMap.ext fun y ↦ by
        change ((r * x 0 : ℝ) : ℂ) * y 0 + ((r * x 1 : ℝ) : ℂ) * y 1 =
          r • ((x 0 : ℂ) * y 0 + (x 1 : ℂ) * y 1)
        rw [Complex.real_smul]; push_cast; ring }
  let j : (Fin 2 → ℝ) →ₗᵢ[ℝ] StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) :=
    { toLinearMap := j_lin
      norm_map' := fun x ↦ le_antisymm
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (j_bound x))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg (j_lin x))).mpr fun i ↦ by
          fin_cases i
          · let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := (WithLp.equiv 1 (Fin 2 → ℂ)).symm ![1, 0]
            have he₀ : ‖e₀‖ = 1 := by
              rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [e₀]
            have h := (j_lin x).le_opNorm e₀
            rw [he₀, mul_one] at h
            simpa [j_lin, e₀] using h
          · let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := (WithLp.equiv 1 (Fin 2 → ℂ)).symm ![0, 1]
            have he₁ : ‖e₁‖ = 1 := by
              rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [e₁]
            have h := (j_lin x).le_opNorm e₁
            rw [he₁, mul_one] at h
            simpa [j_lin, e₁] using h) }
  have hFin2 : IsGateauxDifferentiableNorm (Fin 2 → ℝ) :=
    (isGateauxDifferentiableNorm_def (Fin 2 → ℝ)).2 fun a ha h ↦ by
      have hja : j a ≠ 0 := fun h0 ↦ ha (j.injective (by simpa using h0))
      obtain ⟨L, hL⟩ := (isGateauxDifferentiableNorm_def _).1 hX_dual (j a) hja (j h)
      refine ⟨L, hL.congr fun t ↦ ?_⟩
      rw [← map_smul j t h, ← map_add j a (t • h), j.norm_map, j.norm_map]
  exact not_isGateauxDifferentiableNorm_pi_fin_two hFin2

end BochnerDualSmoothnessMain

end Papers.arxiv_2209_02773
