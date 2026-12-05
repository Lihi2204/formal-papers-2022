module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Papers.arxiv_2210_05823.AnalyticLp
public import Papers.arxiv_2210_05823.PeakedBlaschke

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schur Synthesis and Neumann Inversion for $\ell^p_A$ Interpolation

Schur-test synthesis of peaked Blaschke systems and Neumann-series inversion of the perturbed
interpolation matrix $I + E$ for Section 3 of Raymond Cheng and Christopher Felder, *On
Interpolation by Functions in
$\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.isUniversalInterpSeq_of_dyadicBandBound_and_sep`: universal
  interpolation in $\ell^p_A$ ($1 < p < \infty$) for every pseudohyperbolically separated sequence
  satisfying a dyadic band bound.

## Source correspondence & errata

* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{bnd-cond}`, lines 505--523). Source
  discrepancies: None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

private noncomputable abbrev seqLp (p : ℝ) := lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)

/-! ### Schur Synthesis and Neumann Inversion -/

section SynthesisAndNeumann

private lemma sum_rpow_one_sub_inv_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-x)) ≤ ((N : ℝ) + 1) ^ (1 - x) / (1 - x) := by
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  suffices h : (1 - x) * (∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-x)) ≤
      ((N : ℝ) + 1) ^ (1 - x) by
    exact (le_div_iff₀ hx1_pos).mpr (by linarith)
  have hstep : ∀ n : ℕ, (1 - x) * ((n : ℝ) + 1) ^ (-x) ≤
      ((n : ℝ) + 1) ^ (1 - x) - (n : ℝ) ^ (1 - x) := fun n ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - x)) (Icc (n : ℝ) ((n : ℝ) + 1)) :=
      (Real.continuous_rpow_const hx1_pos.le).continuousOn
    have hdiff : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun s : ℝ ↦ s ^ (1 - x)) ((1 - x) * t ^ ((1 - x) - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl ((Nat.cast_nonneg n).trans_lt ht.1).ne')
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 - x)) _ (by linarith) hcont hdiff
    have hsub1 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rw [hsub1, div_one] at hslope
    have hc_pos : 0 < c := (Nat.cast_nonneg n).trans_lt hc.1
    have hpow_le : ((n : ℝ) + 1) ^ (-x) ≤ c ^ ((1 - x) - 1) := by
      have hexp_eq : (1 - x) - 1 = -x := by ring
      rw [hexp_eq, Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos x) (Real.rpow_le_rpow hc_pos.le hc.2.le hx0)
    linarith [mul_le_mul_of_nonneg_left hpow_le hx1_pos.le]
  calc (1 - x) * (∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-x))
      = ∑ n ∈ Finset.range (N + 1), (1 - x) * ((n : ℝ) + 1) ^ (-x) := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ Finset.range (N + 1), (((n : ℝ) + 1) ^ (1 - x) - (n : ℝ) ^ (1 - x)) :=
        Finset.sum_le_sum fun n _ ↦ hstep n
    _ = ((N : ℝ) + 1) ^ (1 - x) - (0 : ℝ) ^ (1 - x) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ (1 - x)) (N + 1)
    _ = ((N : ℝ) + 1) ^ (1 - x) := by simp [Real.zero_rpow hx1_pos.ne']

private lemma exists_tendsto_sum_range_of_coeff_bound {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q)
    {d : ℕ → ℝ} (hd_pos : ∀ k, 0 < d k) (hd_le1 : ∀ k, d k ≤ 1)
    {K : ℝ} (hK : 0 < K) (hband : HasDyadicBandBound d K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {C_coeff : ℝ} (hC : 0 < C_coeff)
    {h : ℕ → LpAnalytic p}
    (hh_coeff : ∀ k n : ℕ, ‖(h k).coeff n‖ ≤
      C_coeff * d k ^ (1 / p) * (1 + (ε / 2) * d k)⁻¹ ^ n)
    (u : seqLp p) :
    ∃ f : LpAnalytic p,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (u k : ℂ) • h k) atTop (𝓝 f) := by
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let R : ℕ → ℝ := fun k ↦ 1 + (ε / 2) * d k
  have hR_gt1 : ∀ k, 1 < R k := fun k ↦ by dsimp [R]; linarith [mul_pos (half_pos hε0) (hd_pos k)]
  have hR_pos : ∀ k, 0 < R k := fun k ↦ zero_lt_one.trans (hR_gt1 k)
  have hRinv_pos : ∀ k, 0 < (R k)⁻¹ := fun k ↦ inv_pos.mpr (hR_pos k)
  have hRinv_nn : ∀ k, 0 ≤ (R k)⁻¹ := fun k ↦ (hRinv_pos k).le
  have hRinv_lt : ∀ k, (R k)⁻¹ < 1 := fun k ↦ inv_lt_one_of_one_lt₀ (hR_gt1 k)
  set η : ℝ := 1 / (2 * q)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by rw [div_lt_one (by positivity)]; linarith
  set α : ℝ := 1 / (2 * p)
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2α_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have h2α1_lt : (2 : ℝ) ^ (-(1 - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hα1))
  set C₁ : ℝ := K / (1 - (2 : ℝ) ^ (-α)) +
    (4 / ε) * ((2 : ℝ) ^ (1 - α) * K / (1 - (2 : ℝ) ^ (-(1 - α))))
  have hC₁_pos : 0 < C₁ := by
    have : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr h2α_lt
    have : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) := sub_pos.mpr h2α1_lt
    dsimp [C₁]; positivity
  set C₂ : ℝ := 2 / (1 - η) + 8 / ε
  have hC₂_pos : 0 < C₂ := by positivity
  have hinner_bound : ∀ (J : Finset ℕ) (n : ℕ),
      ∑ k ∈ J, d k ^ α * (R k)⁻¹ ^ n ≤ C₁ * ((n : ℝ) + 1) ^ (-α) := fun J n ↦ by
    set s_n : ℝ := ((n : ℝ) + 1)⁻¹
    have hsn_pos : 0 < s_n := by positivity
    let J_le := J.filter fun k ↦ d k ≤ s_n
    let J_gt := J.filter fun k ↦ ¬ d k ≤ s_n
    have h1 : ∑ k ∈ J_le, d k ^ α * (R k)⁻¹ ^ n ≤ (K / (1 - (2 : ℝ) ^ (-α))) * s_n ^ α := by
      calc ∑ k ∈ J_le, d k ^ α * (R k)⁻¹ ^ n
          ≤ ∑ k ∈ J_le, d k ^ α * 1 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (hRinv_nn k) (hRinv_lt k).le)
              (Real.rpow_nonneg (hd_pos k).le _)
        _ = (∑ k ∈ J_le, (d k / s_n) ^ α) * s_n ^ α := by
            simp_rw [mul_one, Real.div_rpow (hd_pos _).le hsn_pos.le, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsn_pos _).ne']
        _ ≤ (K / (1 - (2 : ℝ) ^ (-α))) * s_n ^ α := mul_le_mul_of_nonneg_right
            (sum_rpow_div_le_of_dyadicBandBound hd_pos hK.le hband hα0 hsn_pos J_le
              fun k hk ↦ (Finset.mem_filter.mp hk).2)
            (Real.rpow_nonneg hsn_pos.le _)
    have h2 : ∑ k ∈ J_gt, d k ^ α * (R k)⁻¹ ^ n ≤
        ((4 / ε) * ((2 : ℝ) ^ (1 - α) * K / (1 - (2 : ℝ) ^ (-(1 - α))))) * s_n ^ α := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have hemp : J_gt = ∅ := Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
          simpa [s_n] using hd_le1 k
        have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) := sub_pos.mpr h2α1_lt
        rw [hemp, Finset.sum_empty]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hsn_pos.le _)
      · have hbern : ∀ k : ℕ, (R k)⁻¹ ^ n ≤ (4 / ε) * s_n * (d k)⁻¹ := fun k ↦ by
          have hge : 1 + (n : ℝ) * ((ε / 2) * d k) ≤ (R k) ^ n := by
            simpa [R] using one_add_mul_le_pow
              (by linarith [mul_pos hε0 (hd_pos k)] : -2 ≤ (ε / 2) * d k) n
          have hge2 : ((n : ℝ) + 1) * (ε / 4) * d k ≤ (R k) ^ n := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
            nlinarith [mul_pos hε0 (hd_pos k)]
          have hcoef_nn : 0 ≤ (4 / ε) * s_n * (d k)⁻¹ :=
            mul_nonneg (mul_nonneg (by positivity) hsn_pos.le) (inv_nonneg.mpr (hd_pos k).le)
          rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos (hR_pos k) n)]
          calc (1 : ℝ) = ((4 / ε) * s_n * (d k)⁻¹) * (((n : ℝ) + 1) * (ε / 4) * d k) := by
                dsimp [s_n]; field_simp [hε0.ne', (hd_pos k).ne']
            _ ≤ ((4 / ε) * s_n * (d k)⁻¹) * (R k) ^ n :=
                mul_le_mul_of_nonneg_left hge2 hcoef_nn
        calc ∑ k ∈ J_gt, d k ^ α * (R k)⁻¹ ^ n
            ≤ ∑ k ∈ J_gt, (4 / ε) * s_n ^ α * (s_n / d k) ^ (1 - α) :=
              Finset.sum_le_sum fun k _ ↦ by
              calc d k ^ α * (R k)⁻¹ ^ n
                  ≤ d k ^ α * ((4 / ε) * s_n * (d k)⁻¹) :=
                    mul_le_mul_of_nonneg_left (hbern k) (Real.rpow_nonneg (hd_pos k).le _)
                _ = (4 / ε) * s_n ^ α * (s_n / d k) ^ (1 - α) := by
                    rw [Real.div_rpow hsn_pos.le (hd_pos k).le, Real.rpow_sub hsn_pos,
                      Real.rpow_sub (hd_pos k), Real.rpow_one, Real.rpow_one]
                    have : d k ^ α ≠ 0 := (Real.rpow_pos_of_pos (hd_pos k) _).ne'
                    have : s_n ^ α ≠ 0 := (Real.rpow_pos_of_pos hsn_pos _).ne'
                    field_simp
          _ = ((4 / ε) * (∑ k ∈ J_gt, (s_n / d k) ^ (1 - α))) * s_n ^ α := by
              rw [← Finset.mul_sum]; ring
          _ ≤ ((4 / ε) * ((2 : ℝ) ^ (1 - α) * K / (1 - (2 : ℝ) ^ (-(1 - α))))) * s_n ^ α := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (Real.rpow_nonneg hsn_pos.le _)
              exact sum_div_rpow_le_of_dyadicBandBound hd_pos hK.le hband (sub_pos.mpr hα1) hsn_pos
                J_gt fun k hk ↦ le_of_not_ge (Finset.mem_filter.mp hk).2
    have hsn_pow : s_n ^ α = ((n : ℝ) + 1) ^ (-α) := by
      dsimp [s_n]; rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    rw [hsn_pow] at h1 h2
    calc ∑ k ∈ J, d k ^ α * (R k)⁻¹ ^ n
        = (∑ k ∈ J_le, d k ^ α * (R k)⁻¹ ^ n) + (∑ k ∈ J_gt, d k ^ α * (R k)⁻¹ ^ n) :=
          (Finset.sum_filter_add_sum_filter_not J (fun k ↦ d k ≤ s_n) _).symm
      _ ≤ C₁ * ((n : ℝ) + 1) ^ (-α) := by dsimp [C₁]; linarith
  have houter_bound : ∀ k : ℕ,
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) ≤ C₂ := fun k ↦ by
    have hdk_rpow_nn : 0 ≤ d k ^ (1 - η) := Real.rpow_nonneg (hd_pos k).le _
    have hterm_nn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n := fun n ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hdk_rpow_nn)
        (pow_nonneg (hRinv_nn k) n)
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) := by
      refine ((summable_geometric_of_lt_one (hRinv_nn k) (hRinv_lt k)).mul_left
        (d k ^ (1 - η))).of_nonneg_of_le hterm_nn fun n ↦ ?_
      have h1 : ((n : ℝ) + 1) ^ (-η) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hη0.le)
      calc ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n
          ≤ 1 * d k ^ (1 - η) * (R k)⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hdk_rpow_nn)
              (pow_nonneg (hRinv_nn k) n)
        _ = d k ^ (1 - η) * (R k)⁻¹ ^ n := by rw [one_mul]
    refine ⟨hsum, ?_⟩
    let N : ℕ := Nat.floor (d k)⁻¹
    have hN_gt : (d k)⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN_le : (N : ℝ) + 1 ≤ (d k)⁻¹ + 1 := by
      dsimp [N]; linarith [Nat.floor_le (inv_nonneg.mpr (hd_pos k).le)]
    have hhead : ∑ n ∈ Finset.range (N + 1),
        ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n ≤ 2 / (1 - η) := by
      calc ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n
          ≤ ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * 1 :=
            Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_one₀ (hRinv_nn k) (hRinv_lt k).le)
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) hdk_rpow_nn)
        _ = (∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-η)) * d k ^ (1 - η) := by
            simp_rw [mul_one, Finset.sum_mul]
        _ ≤ (((N : ℝ) + 1) ^ (1 - η) / (1 - η)) * d k ^ (1 - η) :=
            mul_le_mul_of_nonneg_right (sum_rpow_one_sub_inv_le hη0.le hη1 N) hdk_rpow_nn
        _ ≤ ((((d k)⁻¹ + 1) ^ (1 - η)) / (1 - η)) * d k ^ (1 - η) := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) hN_le (sub_nonneg.mpr hη1.le))
                (sub_pos.mpr hη1).le) hdk_rpow_nn
        _ ≤ ((((2 * (d k)⁻¹) ^ (1 - η)) / (1 - η)) * d k ^ (1 - η)) := by
            have h1dk : (1 : ℝ) ≤ (d k)⁻¹ := (one_le_inv₀ (hd_pos k)).mpr (hd_le1 k)
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hη1.le))
                (sub_pos.mpr hη1).le) hdk_rpow_nn
        _ = (2 : ℝ) ^ (1 - η) / (1 - η) := by
            rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr (hd_pos k).le),
              Real.inv_rpow (hd_pos k).le]
            have : d k ^ (1 - η) ≠ 0 := (Real.rpow_pos_of_pos (hd_pos k) _).ne'
            field_simp
        _ ≤ 2 / (1 - η) := by
            refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hη1).le
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - η ≤ 1)
    have htail : ∑' m : ℕ, ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) * d k ^ (1 - η) *
        (R k)⁻¹ ^ (m + (N + 1)) ≤ 8 / ε := by
      have hterm : ∀ m : ℕ, ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) * d k ^ (1 - η) *
          (R k)⁻¹ ^ (m + (N + 1)) ≤ d k * (R k)⁻¹ ^ m := fun m ↦ by
        have hbase_ge : (d k)⁻¹ ≤ ((m + (N + 1) : ℕ) + 1 : ℝ) := by
          push_cast; linarith [show (0 : ℝ) ≤ m by positivity]
        have hpow_le : ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) ≤ d k ^ η := by
          rw [Real.rpow_neg (by positivity)]
          calc (((m + (N + 1) : ℕ) + 1 : ℝ) ^ η)⁻¹
              ≤ (((d k)⁻¹) ^ η)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr (hd_pos k)) _)
                (Real.rpow_le_rpow (inv_nonneg.mpr (hd_pos k).le) hbase_ge hη0.le)
            _ = d k ^ η := by rw [Real.inv_rpow (hd_pos k).le, inv_inv]
        have hpow_R : (R k)⁻¹ ^ (m + (N + 1)) ≤ (R k)⁻¹ ^ m := by
          rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg (hRinv_nn k) m)
            (pow_le_one₀ (hRinv_nn k) (hRinv_lt k).le)
        calc ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ (m + (N + 1))
            ≤ d k ^ η * d k ^ (1 - η) * (R k)⁻¹ ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow_le hdk_rpow_nn) hpow_R
                (pow_nonneg (hRinv_nn k) _)
                (mul_nonneg (Real.rpow_nonneg (hd_pos k).le _) hdk_rpow_nn)
          _ = d k * (R k)⁻¹ ^ m := by
              rw [← Real.rpow_add (hd_pos k), add_sub_cancel, Real.rpow_one]
      have hsum_shift : Summable (fun m : ℕ ↦ ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) *
          d k ^ (1 - η) * (R k)⁻¹ ^ (m + (N + 1))) :=
        (_root_.summable_nat_add_iff (N + 1)).mpr hsum
      have hgeom := (summable_geometric_of_lt_one (hRinv_nn k) (hRinv_lt k)).mul_left (d k)
      calc ∑' m : ℕ, ((m + (N + 1) : ℕ) + 1 : ℝ) ^ (-η) * d k ^ (1 - η) *
              (R k)⁻¹ ^ (m + (N + 1))
          ≤ ∑' m : ℕ, d k * (R k)⁻¹ ^ m := hsum_shift.tsum_le_tsum hterm hgeom
        _ = d k * (1 - (R k)⁻¹)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (hRinv_nn k) (hRinv_lt k)]
        _ ≤ d k * (4 / ((ε / 2) * d k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hd_pos k).le
            have hRk_ne : R k ≠ 0 := (hR_pos k).ne'
            have h1R : 1 - (R k)⁻¹ = ((ε / 2) * d k) / R k := by
              calc 1 - (R k)⁻¹ = (R k - 1) / R k := by field_simp [hRk_ne]
                _ = ((ε / 2) * d k) / R k := by dsimp [R]; ring
            have h1R_pos : 0 < 1 - (R k)⁻¹ := sub_pos.mpr (hRinv_lt k)
            rw [h1R, inv_div, div_le_div_iff₀ (mul_pos (half_pos hε0) (hd_pos k))
              (mul_pos (half_pos hε0) (hd_pos k))]
            have hRk_le2 : R k ≤ 2 := by dsimp [R]; nlinarith [hd_le1 k, hε1]
            nlinarith [mul_pos hε0 (hd_pos k)]
        _ = 8 / ε := by field_simp [(hd_pos k).ne', hε0.ne']; ring
    rw [← hsum.sum_add_tsum_nat_add (N + 1)]; dsimp [C₂]; linarith
  let u_fn : ℕ → ℂ := fun k ↦ u k
  set C_S : ℝ := C_coeff ^ p * C₁ ^ (p / q) * C₂
  have hCS_pos : 0 < C_S := by positivity
  have hfin_norm : ∀ J : Finset ℕ,
      ‖∑ k ∈ J, u_fn k • h k‖ ^ p ≤ C_S * ∑ k ∈ J, ‖u_fn k‖ ^ p := fun J ↦ by
    let F_J : LpAnalytic p := ∑ k ∈ J, u_fn k • h k
    have hcoeff_FJ : ∀ n : ℕ, F_J.coeff n = ∑ k ∈ J, u_fn k * (h k).coeff n := fun n ↦ by
      dsimp [F_J]; induction J using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, LpAnalytic.coeff_add,
          LpAnalytic.coeff_smul, ih]
    have hterm_n : ∀ n : ℕ, ‖F_J.coeff n‖ ^ p ≤
        (C_coeff ^ p * C₁ ^ (p / q)) *
          ∑ k ∈ J, ‖u_fn k‖ ^ p * (((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) := fun n ↦ by
      have h1 : ‖F_J.coeff n‖ ≤ C_coeff * ∑ k ∈ J, ‖u_fn k‖ * d k ^ (1 / p) * (R k)⁻¹ ^ n := by
        rw [hcoeff_FJ n, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        calc ‖u_fn k * (h k).coeff n‖ = ‖u_fn k‖ * ‖(h k).coeff n‖ := norm_mul _ _
          _ ≤ ‖u_fn k‖ * (C_coeff * d k ^ (1 / p) * (R k)⁻¹ ^ n) :=
              mul_le_mul_of_nonneg_left (hh_coeff k n) (norm_nonneg _)
          _ = C_coeff * (‖u_fn k‖ * d k ^ (1 / p) * (R k)⁻¹ ^ n) := by ring
      let f : ℕ → ℝ := fun k ↦ ‖u_fn k‖ * d k ^ ((1 - η) / p) * ((R k)⁻¹ ^ n) ^ (1 / p)
      let g : ℕ → ℝ := fun k ↦ d k ^ (α / q) * ((R k)⁻¹ ^ n) ^ (1 / q)
      have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hd_pos k).le _))
          (Real.rpow_nonneg (pow_nonneg (hRinv_nn k) n) _)
      have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦
        mul_nonneg (Real.rpow_nonneg (hd_pos k).le _)
          (Real.rpow_nonneg (pow_nonneg (hRinv_nn k) n) _)
      have hfg_eq : ∀ k : ℕ, ‖u_fn k‖ * d k ^ (1 / p) * (R k)⁻¹ ^ n = f k * g k := fun k ↦ by
        dsimp [f, g]
        have hdk_exp : d k ^ ((1 - η) / p) * d k ^ (α / q) = d k ^ (1 / p) := by
          rw [← Real.rpow_add (hd_pos k)]; congr 1
          dsimp [η, α]; field_simp [hp0.ne', hq0.ne']; ring
        have hR_exp : ((R k)⁻¹ ^ n) ^ (1 / p) * ((R k)⁻¹ ^ n) ^ (1 / q) = (R k)⁻¹ ^ n := by
          rw [← Real.rpow_add (pow_pos (hRinv_pos k) n), one_div, one_div,
            hpq.inv_add_inv_eq_one, Real.rpow_one]
        calc ‖u_fn k‖ * d k ^ (1 / p) * (R k)⁻¹ ^ n
            = ‖u_fn k‖ * (d k ^ ((1 - η) / p) * d k ^ (α / q)) *
                (((R k)⁻¹ ^ n) ^ (1 / p) * ((R k)⁻¹ ^ n) ^ (1 / q)) := by rw [hdk_exp, hR_exp]
          _ = (‖u_fn k‖ * d k ^ ((1 - η) / p) * ((R k)⁻¹ ^ n) ^ (1 / p)) *
                (d k ^ (α / q) * ((R k)⁻¹ ^ n) ^ (1 / q)) := by ring
      have hhold := Real.inner_le_Lp_mul_Lq J f g hpq
      have hf_pow : ∀ k : ℕ, |f k| ^ p = ‖u_fn k‖ ^ p * d k ^ (1 - η) * (R k)⁻¹ ^ n := fun k ↦ by
        rw [abs_of_nonneg (hf_nn k)]
        dsimp [f]; rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hd_pos k).le _))
          (Real.rpow_nonneg (pow_nonneg (hRinv_nn k) n) _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (hd_pos k).le _),
          ← Real.rpow_mul (hd_pos k).le, div_mul_cancel₀ _ hp0.ne',
          ← Real.rpow_mul (pow_nonneg (hRinv_nn k) n), one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hg_pow : ∀ k : ℕ, |g k| ^ q = d k ^ α * (R k)⁻¹ ^ n := fun k ↦ by
        rw [abs_of_nonneg (hg_nn k)]
        dsimp [g]; rw [Real.mul_rpow (Real.rpow_nonneg (hd_pos k).le _)
          (Real.rpow_nonneg (pow_nonneg (hRinv_nn k) n) _),
          ← Real.rpow_mul (hd_pos k).le, div_mul_cancel₀ _ hq0.ne',
          ← Real.rpow_mul (pow_nonneg (hRinv_nn k) n), one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp_rw [hf_pow, hg_pow] at hhold
      let S_f : ℝ := ∑ k ∈ J, ‖u_fn k‖ ^ p * d k ^ (1 - η) * (R k)⁻¹ ^ n
      have hSf_nn : 0 ≤ S_f := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (hd_pos k).le _)) (pow_nonneg (hRinv_nn k) n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1_rpow_nn : 0 ≤ ((n : ℝ) + 1) ^ (-α) := Real.rpow_nonneg hn1_pos.le _
      have hcomb : ‖F_J.coeff n‖ ≤
          C_coeff * S_f ^ (1 / p) * (C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q) := by
        calc ‖F_J.coeff n‖ ≤ C_coeff * ∑ k ∈ J, f k * g k := by simpa only [hfg_eq] using h1
          _ ≤ C_coeff * (S_f ^ (1 / p) * (∑ k ∈ J, d k ^ α * (R k)⁻¹ ^ n) ^ (1 / q)) :=
              mul_le_mul_of_nonneg_left hhold hC.le
          _ ≤ C_coeff * (S_f ^ (1 / p) * (C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg hSf_nn _)) hC.le
              exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg (hd_pos _).le _) (pow_nonneg (hRinv_nn _) n))
                (hinner_bound J n) (by positivity)
          _ = C_coeff * S_f ^ (1 / p) * (C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q) := by ring
      have hC1n_eq : ((C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q)) ^ p =
          C₁ ^ (p / q) * ((n : ℝ) + 1) ^ (-η) := by
        rw [Real.mul_rpow hC₁_pos.le hn1_rpow_nn, Real.mul_rpow (Real.rpow_nonneg hC₁_pos.le _)
          (Real.rpow_nonneg hn1_rpow_nn _), ← Real.rpow_mul hC₁_pos.le, one_div_mul_eq_div,
          ← Real.rpow_mul hn1_rpow_nn, ← Real.rpow_mul hn1_pos.le]
        have hexp : -α * (1 / q * p) = -η := by
          dsimp [α, η]; field_simp [hp0.ne', hq0.ne']
        rw [hexp]
      calc ‖F_J.coeff n‖ ^ p
          ≤ (C_coeff * S_f ^ (1 / p) * (C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hcomb hp0.le
        _ = C_coeff ^ p * (S_f ^ (1 / p)) ^ p *
              ((C₁ * ((n : ℝ) + 1) ^ (-α)) ^ (1 / q)) ^ p := by
            rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hSf_nn _))
              (Real.rpow_nonneg (mul_nonneg hC₁_pos.le hn1_rpow_nn) _),
              Real.mul_rpow hC.le (Real.rpow_nonneg hSf_nn _)]
        _ = C_coeff ^ p * S_f * (C₁ ^ (p / q) * ((n : ℝ) + 1) ^ (-η)) := by
            rw [← Real.rpow_mul hSf_nn, one_div_mul_cancel hp0.ne', Real.rpow_one, hC1n_eq]
        _ = (C_coeff ^ p * C₁ ^ (p / q)) *
              ∑ k ∈ J, ‖u_fn k‖ ^ p * (((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) := by
            dsimp [S_f]; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_n : Summable (fun n : ℕ ↦ ∑ k ∈ J, ‖u_fn k‖ ^ p *
        (((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n)) :=
      summable_sum fun k _ ↦ (houter_bound k).1.mul_left _
    rw [F_J.norm_rpow_eq_tsum]
    calc ∑' n : ℕ, ‖F_J.coeff n‖ ^ p
        ≤ ∑' n : ℕ, (C_coeff ^ p * C₁ ^ (p / q)) *
            ∑ k ∈ J, ‖u_fn k‖ ^ p * (((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n) :=
          F_J.summable_norm_coeff_rpow.tsum_le_tsum hterm_n (hsum_n.mul_left _)
      _ = (C_coeff ^ p * C₁ ^ (p / q)) *
            ∑ k ∈ J, ‖u_fn k‖ ^ p *
              ∑' n : ℕ, ((n : ℝ) + 1) ^ (-η) * d k ^ (1 - η) * (R k)⁻¹ ^ n := by
          rw [tsum_mul_left, Summable.tsum_finsetSum fun k _ ↦ (houter_bound k).1.mul_left _]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ tsum_mul_left
      _ ≤ (C_coeff ^ p * C₁ ^ (p / q)) * ∑ k ∈ J, ‖u_fn k‖ ^ p * C₂ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (houter_bound k).2 (by positivity)) (by positivity)
      _ = C_S * ∑ k ∈ J, ‖u_fn k‖ ^ p := by
          dsimp [C_S]; rw [← Finset.sum_mul]; ring
  have hu_sum : Summable (fun k : ℕ ↦ ‖u_fn k‖ ^ p) := by
    have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have h := (lp.memℓp u).summable (ht.symm ▸ hp0); rwa [ht] at h
  have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u_fn k • h k) := by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    have hdiff_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖u_fn k‖ ^ p)
        atTop (𝓝 (∑' k : ℕ, ‖u_fn k‖ ^ p)) := hu_sum.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hdiff_tendsto.cauchySeq
      ((δ / 2) ^ p / C_S) (by positivity)
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    wlog hMN : M ≤ N generalizing M N
    · rw [dist_comm]; exact this N hN M hM (le_of_not_ge hMN)
    rw [dist_eq_norm, norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hMN]
    have h1 := hfin_norm (Finset.Ico M N)
    have h2 : ∑ k ∈ Finset.Ico M N, ‖u_fn k‖ ^ p < (δ / 2) ^ p / C_S := by
      have hdist := hN₀ N hN M hM
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ by positivity)),
        ← Finset.sum_Ico_eq_sub _ hMN] at hdist
      exact hdist
    have hpow_lt : ‖∑ k ∈ Finset.Ico M N, u_fn k • h k‖ ^ p < (δ / 2) ^ p :=
      h1.trans_lt ((lt_div_iff₀' hCS_pos).mp h2)
    have hlt_half : ‖∑ k ∈ Finset.Ico M N, (u k : ℂ) • h k‖ < δ / 2 := by
      by_contra! hge
      linarith [Real.rpow_le_rpow (by positivity) hge hp0.le]
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **Schur--Neumann Universal Interpolation Criterion**: every pseudohyperbolically separated
sequence $z : \mathbb{N} \to B(0, 1)$ satisfying a dyadic band bound on $1 - \|z_k\|$ is a
universal interpolation sequence for $\ell^p_A$ ($1 < p < \infty$, $1 / p + 1 / q = 1$). -/
theorem isUniversalInterpSeq_of_dyadicBandBound_and_sep {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hband : HasDyadicBandBound (fun k ↦ 1 - ‖z k‖) K)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    LpAnalytic.IsUniversalInterpSeq p q z := by
  classical
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpq_mul : q + p = q * p := by
    have h := hpq.inv_add_inv_eq_one; field_simp [hp0.ne', hq0.ne'] at h; linarith
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  let d : ℕ → ℝ := fun k ↦ 1 - ‖z k‖
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
  have hd_le1 : ∀ k, d k ≤ 1 := fun k ↦ by linarith [norm_nonneg (z k)]
  have hd_div_pos : ∀ a b : ℕ, 0 < d a / d b := fun a b ↦ div_pos (hd_pos a) (hd_pos b)
  have hd_div_nn : ∀ a b : ℕ, 0 ≤ d a / d b := fun a b ↦ (hd_div_pos a b).le
  have hinj : Function.Injective z := fun j k hjk ↦ by
    by_contra hne
    have h0 := hsep j k hne; rw [hjk, TauCeti.pseudoHyperbolicExpr_self] at h0; linarith
  obtain ⟨C_err, hC_err, hC_peaked⟩ := exists_peaked_system hpq hz hK hγ hband hsep
  set β₁ : ℝ := 1 - 1 / (2 * p)
  have hβ₁_pos : 0 < β₁ := by
    have : 1 / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
    dsimp [β₁]; linarith
  set θ : ℝ := 1 / (2 * q)
  have hθ_pos : 0 < θ := by positivity
  set C_E₁ : ℝ := (2 : ℝ) ^ β₁ * K / (1 - (2 : ℝ) ^ (-β₁))
  set C_E₂ : ℝ := K / (1 - (2 : ℝ) ^ (-θ))
  have hCE₁_pos : 0 < C_E₁ := by
    have : (2 : ℝ) ^ (-β₁) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ₁_pos)
    dsimp [C_E₁]; positivity
  have hCE₂_pos : 0 < C_E₂ := by
    have : (2 : ℝ) ^ (-θ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ_pos)
    dsimp [C_E₂]; positivity
  set M_E : ℝ := C_err * C_E₁ ^ (1 / q) * C_E₂ ^ (1 / p)
  have hME_pos : 0 < M_E := by positivity
  set ε : ℝ := min (1 / 2) ((2 * M_E) ^ (-(p / θ)))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : M_E * ε ^ (θ / p) ≤ 1 / 2 := by
    have h1 : ε ^ (θ / p) ≤ ((2 * M_E) ^ (-(p / θ))) ^ (θ / p) :=
      Real.rpow_le_rpow hε0.le (min_le_right _ _) (by positivity)
    rw [← Real.rpow_mul (by positivity), neg_mul, div_mul_div_cancel₀ hθ_pos.ne',
      div_self hp0.ne', Real.rpow_neg_one] at h1
    calc M_E * ε ^ (θ / p) ≤ M_E * (2 * M_E)⁻¹ := mul_le_mul_of_nonneg_left h1 hME_pos.le
      _ = 1 / 2 := by field_simp [hME_pos.ne']
  obtain ⟨h, C_c, hCc_pos, hh_coeff, hh_diag, hh_zero, hh_off⟩ := hC_peaked hε0 hε1
  have hblasch := (prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound
    hz hK hγ hband hsep).2.isBlaschkeSeq
  let wt : ℕ → ℂ := fun j ↦ (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
  let E_mat : ℕ → ℕ → ℂ := fun j k ↦ if j = k then 0 else h k (z j) * wt j
  have hE_supp : ∀ j : ℕ, ∃ T_j : Finset ℕ, ∀ k : ℕ, k ∉ T_j → E_mat j k = 0 := fun j ↦ by
    have hfin : {k : ℕ | d j / ε < d k}.Finite := by
      have hev := hblasch.2.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (div_pos (hd_pos j) hε0))
      exact (Filter.eventually_cofinite.mp hev).subset fun k hk hlt ↦ not_lt.mpr hk.le hlt
    refine ⟨hfin.toFinset, fun k hk ↦ ?_⟩
    have hle : d k ≤ d j / ε := not_lt.mp (fun hgt ↦ hk (hfin.mem_toFinset.mpr hgt))
    dsimp [E_mat]; split_ifs with hjk
    · rfl
    · rw [hh_zero j k hjk hle, zero_mul]
  have hE_entry : ∀ j k : ℕ,
      ‖E_mat j k‖ ≤ if d j / ε < d k then C_err * (d j / d k) ^ (1 / q) else 0 := fun j k ↦ by
    dsimp [E_mat]
    by_cases hjk : j = k
    · subst hjk
      have hnot : ¬ d j / ε < d j := not_lt.mpr
        ((le_div_iff₀ hε0).mpr (by nlinarith [hd_pos j]))
      simp [hnot]
    · simp only [hjk, ite_false]
      split_ifs with hgt
      · exact hh_off j k hjk hgt
      · rw [hh_zero j k hjk (not_lt.mp hgt), zero_mul, norm_zero]
  have hE_bound : ∀ (u : seqLp p) (N : ℕ),
      (∑ j ∈ Finset.range N, ‖∑' k : ℕ, E_mat j k * u k‖ ^ p) ≤
        (1 / 2 : ℝ) ^ p * ∑' k : ℕ, ‖u k‖ ^ p := fun u N ↦ by
    let T_all : Finset ℕ := (Finset.range N).biUnion fun j ↦ Classical.choose (hE_supp j)
    have htsum_eq : ∀ j ∈ Finset.range N,
        (∑' k : ℕ, E_mat j k * u k) = ∑ k ∈ T_all, E_mat j k * u k := fun j hj ↦ by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hk_Tj : k ∉ Classical.choose (hE_supp j) := fun hmem ↦
        hk (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)
      rw [Classical.choose_spec (hE_supp j) k hk_Tj, zero_mul]
    have hrow : ∀ j ∈ Finset.range N, ‖∑' k : ℕ, E_mat j k * u k‖ ^ p ≤
        (C_err ^ p * C_E₁ ^ (p / q)) *
          ∑ k ∈ T_all, ‖u k‖ ^ p * (if d j / ε < d k then (d j / d k) ^ θ else 0) := fun j hj ↦ by
      rw [htsum_eq j hj]
      let f : ℕ → ℝ := fun k ↦ if d j / ε < d k then ‖u k‖ * (d j / d k) ^ (θ / p) else 0
      let g : ℕ → ℝ := fun k ↦ if d j / ε < d k then (d j / d k) ^ (β₁ / q) else 0
      have h1 : ‖∑ k ∈ T_all, E_mat j k * u k‖ ≤ C_err * ∑ k ∈ T_all, f k * g k := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul]
        have he := hE_entry j k
        dsimp [f, g]; split_ifs with hgt
        · simp only [hgt, ite_true] at he
          have hexp : (d j / d k) ^ (1 / q) = (d j / d k) ^ (θ / p) * (d j / d k) ^ (β₁ / q) := by
            rw [← Real.rpow_add (hd_div_pos j k)]; congr 1
            dsimp [θ, β₁]; field_simp [hp0.ne', hq0.ne']; ring
          calc ‖E_mat j k‖ * ‖u k‖ ≤ (C_err * (d j / d k) ^ (1 / q)) * ‖u k‖ :=
                mul_le_mul_of_nonneg_right he (norm_nonneg _)
            _ = C_err * (‖u k‖ * (d j / d k) ^ (θ / p) * (d j / d k) ^ (β₁ / q)) := by
                rw [hexp]; ring
        · simp only [hgt, ite_false] at he
          have he0 : ‖E_mat j k‖ = 0 := le_antisymm he (norm_nonneg _)
          rw [he0]; ring_nf; exact le_rfl
      have hhold := Real.inner_le_Lp_mul_Lq T_all f g hpq
      have hf_pow : ∀ k : ℕ,
          |f k| ^ p = ‖u k‖ ^ p * (if d j / ε < d k then (d j / d k) ^ θ else 0) := fun k ↦ by
        have hnn_rpow : 0 ≤ (d j / d k) ^ (θ / p) := Real.rpow_nonneg (hd_div_nn j k) _
        dsimp [f]; split_ifs with hgt
        · rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hnn_rpow),
            Real.mul_rpow (norm_nonneg _) hnn_rpow,
            ← Real.rpow_mul (hd_div_nn j k), div_mul_cancel₀ _ hp0.ne']
        · simp [Real.zero_rpow hp0.ne']
      have hg_pow : ∀ k : ℕ,
          |g k| ^ q ≤ (if d j / ε < d k then (d j / d k) ^ β₁ else 0) := fun k ↦ by
        have hnn_rpow : 0 ≤ (d j / d k) ^ (β₁ / q) := Real.rpow_nonneg (hd_div_nn j k) _
        dsimp [g]; split_ifs with hgt
        · rw [abs_of_nonneg hnn_rpow, ← Real.rpow_mul (hd_div_nn j k), div_mul_cancel₀ _ hq0.ne']
        · simp [Real.zero_rpow hq0.ne']
      have hg_sum : ∑ k ∈ T_all, |g k| ^ q ≤ C_E₁ := by
        calc ∑ k ∈ T_all, |g k| ^ q
            ≤ ∑ k ∈ T_all, (if d j / ε < d k then (d j / d k) ^ β₁ else 0) :=
              Finset.sum_le_sum fun k _ ↦ hg_pow k
          _ ≤ ∑ k ∈ T_all.filter (fun k ↦ d j / ε < d k), ((d j / ε) / d k) ^ β₁ := by
              rw [Finset.sum_filter]; refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs with hgt
              · have h1 : d j / d k ≤ (d j / ε) / d k := by
                  rw [div_le_div_iff₀ (hd_pos k) (hd_pos k)]
                  have : d j ≤ d j / ε := (le_div_iff₀ hε0).mpr (by nlinarith [hd_pos j])
                  nlinarith [hd_pos k]
                exact Real.rpow_le_rpow (hd_div_nn j k) h1 hβ₁_pos.le
              · rfl
          _ ≤ C_E₁ := sum_div_rpow_le_of_dyadicBandBound hd_pos hK.le hband hβ₁_pos
              (div_pos (hd_pos j) hε0) _ fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      have hsum_f_nn : 0 ≤ ∑ k ∈ T_all, ‖u k‖ ^ p *
          (if d j / ε < d k then (d j / d k) ^ θ else 0) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (by split_ifs <;> [exact Real.rpow_nonneg (hd_div_nn j k) _; exact le_rfl])
      have hsum_g_nn : 0 ≤ ∑ k ∈ T_all, |g k| ^ q :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hcomb : ‖∑ k ∈ T_all, E_mat j k * u k‖ ≤
          C_err * (∑ k ∈ T_all, ‖u k‖ ^ p *
            (if d j / ε < d k then (d j / d k) ^ θ else 0)) ^ (1 / p) * C_E₁ ^ (1 / q) := by
        simp_rw [hf_pow] at hhold
        calc ‖∑ k ∈ T_all, E_mat j k * u k‖ ≤ C_err * ∑ k ∈ T_all, f k * g k := h1
          _ ≤ C_err * ((∑ k ∈ T_all, ‖u k‖ ^ p *
                (if d j / ε < d k then (d j / d k) ^ θ else 0)) ^ (1 / p) *
                (∑ k ∈ T_all, |g k| ^ q) ^ (1 / q)) :=
              mul_le_mul_of_nonneg_left hhold hC_err.le
          _ ≤ C_err * ((∑ k ∈ T_all, ‖u k‖ ^ p *
                (if d j / ε < d k then (d j / d k) ^ θ else 0)) ^ (1 / p) * C_E₁ ^ (1 / q)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg hsum_f_nn _)) hC_err.le
              exact Real.rpow_le_rpow hsum_g_nn hg_sum (by positivity)
          _ = C_err * (∑ k ∈ T_all, ‖u k‖ ^ p *
                (if d j / ε < d k then (d j / d k) ^ θ else 0)) ^ (1 / p) * C_E₁ ^ (1 / q) :=
              by ring
      calc ‖∑ k ∈ T_all, E_mat j k * u k‖ ^ p
          ≤ (C_err * (∑ k ∈ T_all, ‖u k‖ ^ p *
              (if d j / ε < d k then (d j / d k) ^ θ else 0)) ^ (1 / p) * C_E₁ ^ (1 / q)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hcomb hp0.le
        _ = (C_err ^ p * C_E₁ ^ (p / q)) *
              ∑ k ∈ T_all, ‖u k‖ ^ p * (if d j / ε < d k then (d j / d k) ^ θ else 0) := by
            rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hsum_f_nn _))
                (Real.rpow_nonneg hCE₁_pos.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hsum_f_nn _),
              ← Real.rpow_mul hsum_f_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul hCE₁_pos.le, one_div_mul_eq_div]; ring
    have hcol : ∀ k ∈ T_all,
        ∑ j ∈ Finset.range N, (if d j / ε < d k then (d j / d k) ^ θ else 0) ≤
          ε ^ θ * C_E₂ := fun k _ ↦ by
      calc ∑ j ∈ Finset.range N, (if d j / ε < d k then (d j / d k) ^ θ else 0)
          = ∑ j ∈ (Finset.range N).filter (fun j ↦ d j / ε < d k),
              ε ^ θ * (d j / (ε * d k)) ^ θ := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hgt
            · rw [Real.div_rpow (hd_pos j).le (mul_pos hε0 (hd_pos k)).le,
                Real.mul_rpow hε0.le (hd_pos k).le, Real.div_rpow (hd_pos j).le (hd_pos k).le]
              have : ε ^ θ ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
              field_simp
            · rfl
        _ = ε ^ θ * ∑ j ∈ (Finset.range N).filter (fun j ↦ d j / ε < d k),
              (d j / (ε * d k)) ^ θ := (Finset.mul_sum _ _ _).symm
        _ ≤ ε ^ θ * C_E₂ := mul_le_mul_of_nonneg_left
            (sum_rpow_div_le_of_dyadicBandBound hd_pos hK.le hband hθ_pos
              (mul_pos hε0 (hd_pos k)) _ fun j hj ↦
              ((div_lt_iff₀ hε0).mp (Finset.mem_filter.mp hj).2).le.trans_eq (mul_comm _ _))
            (by positivity)
    have hu_sum : Summable (fun k : ℕ ↦ ‖u k‖ ^ p) := by
      have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
      have h := (lp.memℓp u).summable (ht.symm ▸ hp0); rwa [ht] at h
    have hME_pow : C_err ^ p * C_E₁ ^ (p / q) * (ε ^ θ * C_E₂) = (M_E * ε ^ (θ / p)) ^ p := by
      dsimp [M_E]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hCE₁_pos.le, one_div_mul_eq_div,
        ← Real.rpow_mul hCE₂_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hε0.le, div_mul_cancel₀ _ hp0.ne']
      ring
    calc ∑ j ∈ Finset.range N, ‖∑' k : ℕ, E_mat j k * u k‖ ^ p
        ≤ ∑ j ∈ Finset.range N, (C_err ^ p * C_E₁ ^ (p / q)) *
            ∑ k ∈ T_all, ‖u k‖ ^ p * (if d j / ε < d k then (d j / d k) ^ θ else 0) :=
          Finset.sum_le_sum hrow
      _ = (C_err ^ p * C_E₁ ^ (p / q)) *
            ∑ k ∈ T_all, ‖u k‖ ^ p *
              ∑ j ∈ Finset.range N, (if d j / ε < d k then (d j / d k) ^ θ else 0) := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (C_err ^ p * C_E₁ ^ (p / q)) * ∑ k ∈ T_all, ‖u k‖ ^ p * (ε ^ θ * C_E₂) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hcol k hk) (by positivity)) (by positivity)
      _ = (C_err ^ p * C_E₁ ^ (p / q) * (ε ^ θ * C_E₂)) * ∑ k ∈ T_all, ‖u k‖ ^ p := by
          simp_rw [mul_comm (‖u _‖ ^ p) (ε ^ θ * C_E₂), ← Finset.mul_sum]; ring
      _ = (M_E * ε ^ (θ / p)) ^ p * ∑ k ∈ T_all, ‖u k‖ ^ p := by rw [hME_pow]
      _ ≤ (1 / 2 : ℝ) ^ p * ∑' k : ℕ, ‖u k‖ ^ p :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) hε_small hp0.le)
            (hu_sum.sum_le_tsum T_all fun _ _ ↦ by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hE_summable : ∀ u : seqLp p, Summable (fun j : ℕ ↦ ‖∑' k : ℕ, E_mat j k * u k‖ ^ p) :=
    fun u ↦ summable_of_sum_le (fun _ ↦ by positivity)
      (c := (1 / 2 : ℝ) ^ p * ∑' k : ℕ, ‖u k‖ ^ p) fun s ↦ by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.sum_empty]; positivity
      · exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
          fun _ _ _ ↦ by positivity).trans (hE_bound u (s.sup id + 1))
  have hE_mem : ∀ u : seqLp p, Memℓp (fun j : ℕ ↦ ∑' k : ℕ, E_mat j k * u k) (ENNReal.ofReal p) :=
    fun u ↦ by
      rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
        ENNReal.toReal_ofReal hp0.le]
      exact hE_summable u
  let E_op : seqLp p →ₗ[ℂ] seqLp p :=
    { toFun := fun u ↦ ⟨fun j ↦ ∑' k : ℕ, E_mat j k * u k, hE_mem u⟩
      map_add' := fun u v ↦ by
        ext j; change (∑' k : ℕ, E_mat j k * (u k + v k)) =
          (∑' k : ℕ, E_mat j k * u k) + ∑' k : ℕ, E_mat j k * v k
        obtain ⟨T_j, hTj⟩ := hE_supp j
        rw [tsum_eq_sum (s := T_j) fun k hk ↦ by rw [hTj k hk, zero_mul],
          tsum_eq_sum (s := T_j) fun k hk ↦ by rw [hTj k hk, zero_mul],
          tsum_eq_sum (s := T_j) fun k hk ↦ by rw [hTj k hk, zero_mul], ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _
      map_smul' := fun c u ↦ by
        ext j; change (∑' k : ℕ, E_mat j k * (c * u k)) = c * ∑' k : ℕ, E_mat j k * u k
        have hterm : ∀ k : ℕ, E_mat j k * (c * u k) = c * (E_mat j k * u k) := fun k ↦ by ring
        simp_rw [hterm]; exact tsum_mul_left }
  let E_clm : seqLp p →L[ℂ] seqLp p := LinearMap.mkContinuous E_op (1 / 2) fun u ↦ by
    have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hnorm_E : ‖E_op u‖ ^ p = ∑' j : ℕ, ‖E_op u j‖ ^ p := by
      have h := lp.norm_rpow_eq_tsum (ht.symm ▸ hp0) (E_op u); rwa [ht] at h
    have hnorm_u : ‖u‖ ^ p = ∑' k : ℕ, ‖u k‖ ^ p := by
      have h := lp.norm_rpow_eq_tsum (ht.symm ▸ hp0) u; rwa [ht] at h
    have htsum_le : ‖E_op u‖ ^ p ≤ ((1 / 2 : ℝ) * ‖u‖) ^ p := by
      rw [hnorm_E, Real.mul_rpow (by norm_num) (norm_nonneg u), hnorm_u]
      exact (hE_summable u).tsum_le_of_sum_le fun s ↦ by
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp only [Finset.sum_empty]; positivity
        · exact (Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
            fun _ _ _ ↦ by positivity).trans (hE_bound u (s.sup id + 1))
    by_contra! hgt
    linarith [Real.rpow_lt_rpow (by positivity) hgt hp0]
  have hE_norm_lt : ‖-E_clm‖ < 1 := by
    rw [norm_neg]; exact (LinearMap.mkContinuous_norm_le _ (by norm_num) _).trans_lt (by norm_num)
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hE_norm_lt
  rw [sub_neg_eq_add] at hU
  rw [LpAnalytic.isUniversalInterpSeq_iff]
  refine ⟨hz, hinj, fun w ↦ ?_⟩
  let u : seqLp p := (U⁻¹ : (seqLp p →L[ℂ] seqLp p)ˣ).val w
  have hu_eq : ∀ j : ℕ, u j + (∑' k : ℕ, E_mat j k * u k) = w j := fun j ↦ by
    have h1 : (1 + E_clm) u = w := by
      rw [← hU]; change (U.val * U⁻¹.val) w = w; simp
    exact congrArg (fun x : seqLp p ↦ x j) h1
  obtain ⟨f, hf_tendsto⟩ :=
    exists_tendsto_sum_range_of_coeff_bound hpq hd_pos hd_le1 hK hband hε0 hε1 hCc_pos hh_coeff u
  refine ⟨f, fun j ↦ ?_⟩
  have hev_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k * h k (z j))
      atTop (𝓝 (f (z j))) := by
    have h1 := ((LpAnalytic.evalCLM p (z j) (hz j)).continuous.tendsto f).comp hf_tendsto
    rw [LpAnalytic.evalCLM_apply] at h1
    refine h1.congr fun N ↦ ?_; dsimp only [Function.comp_apply]; rw [LpAnalytic.evalCLM_apply]
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, LpAnalytic.add_apply,
        LpAnalytic.smul_apply, ih]
  have hmul_tendsto : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, u k * h k (z j)) * wt j)
      atTop (𝓝 (f (z j) * wt j)) := hev_tendsto.mul_const (wt j)
  obtain ⟨T_j, hTj⟩ := hE_supp j
  have hev_const : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.range N, u k * h k (z j)) * wt j = w j := by
    filter_upwards [eventually_ge_atTop (max (j + 1) (T_j.sup id + 1))] with N hN
    have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j)
      ((le_max_left _ _).trans hN))
    have hTj_sub : T_j ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        ((le_max_right _ _).trans hN))
    have hsplit : (∑ k ∈ Finset.range N, u k * h k (z j)) * wt j =
        u j + ∑ k ∈ Finset.range N, E_mat j k * u k := by
      rw [Finset.sum_mul]
      have hterm : ∀ k ∈ Finset.range N,
          u k * h k (z j) * wt j = (if k = j then u j else 0) + E_mat j k * u k := fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj
          simp only [E_mat, ↓reduceIte, zero_mul, add_zero]
          dsimp only [wt]
          rw [mul_assoc, hh_diag k, mul_one]
        · simp [E_mat, hkj, Ne.symm hkj, mul_comm (u k), mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hjN]
    have hsum_Tj : ∑ k ∈ Finset.range N, E_mat j k * u k = ∑ k ∈ T_j, E_mat j k * u k :=
      (Finset.sum_subset hTj_sub fun k _ hk ↦ by rw [hTj k hk, zero_mul]).symm
    have htsum : ∑' k : ℕ, E_mat j k * u k = ∑ k ∈ T_j, E_mat j k * u k :=
      tsum_eq_sum fun k hk ↦ by rw [hTj k hk, zero_mul]
    rw [hsplit, hsum_Tj, ← htsum, hu_eq j]
  exact tendsto_nhds_unique hmul_tendsto
    (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm))

end SynthesisAndNeumann

end Papers.arxiv_2210_05823

end
