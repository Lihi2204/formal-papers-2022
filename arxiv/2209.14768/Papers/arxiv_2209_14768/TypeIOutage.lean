module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_14768.ChannelModel

import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Outage Probability of Type I HARQ over Time-Correlated Nakagami-m Fading Channels

This module formalizes Section 2.1 of `arXiv:2209.14768v1`
(`power_allocation.tex`), deriving the exact and asymptotic outage
probabilities of Type I HARQ over time-correlated Nakagami-$m$ block-fading channels:

1. **Outage probability formulation (Eq. (3))**: Defines per-round mutual information
   $I_\iota = \log_2(1 + P_\iota |h_\iota|^2)$ (`mutualInfo`), the multivariate channel amplitude
   joint CDF $F_{|{\bf h}_l|}(y_1, \dots, y_l)$ (`NakagamiChannel.jointCDF`), and the Type I HARQ
   outage probability $p_{out,l}^{\mathrm{I}} = \Pr(I_1 < R, \dots, I_l < R)$
   (`NakagamiChannel.typeIOutage`), proving
   $$p_{out,l}^{\mathrm{I}} = F_{|{\bf h}_l|}\!\left(\sqrt{\frac{2^R - 1}{P_1}}, \dots,
     \sqrt{\frac{2^R - 1}{P_l}}\right).$$
2. **Exact infinite-series expansion (Lemma 1, Eq. (4)–(7))**: Defines the multinomial--Gamma
   mixture weights $W_{\bf n}$ (`NakagamiChannel.typeIWeight`, Eq. (5)) and independent-Nakagami
   joint CDF factors $F_{{\bf A}_{\bf n}}$ (`NakagamiChannel.indepNakagamiJointCDF`, Eq. (6)),
   proves normalization $\sum_{\bf n} W_{\bf n} = 1$, and establishes the convergent mixture series
   for `jointCDF` (Eq. (4)) and `typeIOutage` (Eq. (7)), together with exponential truncation error
   decay for `NakagamiChannel.typeIOutageTrunc` (Eq. (8)).
3. **High-SNR asymptotic analysis (Theorem 1, Eq. (9))**: Defines the
   asymptotic outage expression `NakagamiChannel.typeIOutageAsym` and proves both ratio convergence
   `p_{out,l}^{\mathrm{I}} / p_{out,l,\mathrm{asym}}^{\mathrm{I}} \to 1` and the little-$o$
   error bound
   `p_{out,l}^{\mathrm{I}} - p_{out,l,\mathrm{asym}}^{\mathrm{I}} = o(\prod_\iota P_\iota^{-m})`.

## Main declarations

* `Papers.«arxiv-2209.14768».mutualInfo`: Per-round Gaussian mutual information
  $\log_2(1 + P z^2)$.
* `Papers.«arxiv-2209.14768».NakagamiChannel.jointCDF`: Joint CDF of $(|h_1|, \dots, |h_l|)$.
* `Papers.«arxiv-2209.14768».NakagamiChannel.typeIOutage`: Exact Type I HARQ outage
  probability.
* `Papers.«arxiv-2209.14768».NakagamiChannel.typeIWeight`: Multinomial--Gamma mixture weight
  $W_{\bf n}$.
* `Papers.«arxiv-2209.14768».NakagamiChannel.indepNakagamiJointCDF`: Product of regularized
  lower incomplete Gamma factors $F_{{\bf A}_{\bf n}}$.
* `Papers.«arxiv-2209.14768».NakagamiChannel.jointCDF_eq_tsum`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.typeIOutage_eq_tsum`: Exact infinite-series
  expansions (Eq. (4), Eq. (7)).
* `Papers.«arxiv-2209.14768».NakagamiChannel.typeIOutageTrunc`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.exists_exp_decay_typeIOutageTrunc`: Finite-order
  series truncation and exponential error bound (Eq. (8)).
* `Papers.«arxiv-2209.14768».NakagamiChannel.typeIOutageAsym`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.tendsto_typeIOutage_div_typeIOutageAsym`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.isLittleO_typeIOutage_sub_typeIOutageAsym`:
  High-SNR asymptotic outage formula and convergence (Theorem 1, Eq. (9)).

## Source correspondence

* Section 2.1, Lemma 1, Theorem 1, and Eq. (3)–(9) in `power_allocation.tex`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2209_14768

/-- Per-round mutual information $I(P, z) = \log_2(1 + P z^2)$ for transmit power `P` and
channel amplitude `z`. -/
def mutualInfo (P z : ℝ) : ℝ :=
  Real.log (1 + P * z ^ 2) / Real.log 2

/-- Definitional equality for `mutualInfo`. -/
lemma mutualInfo_def (P z : ℝ) :
    mutualInfo P z = Real.log (1 + P * z ^ 2) / Real.log 2 := rfl

/-- Equivalence between the mutual-information outage condition `mutualInfo P z < R` and the
amplitude threshold `z < √((2 ^ R - 1) / P)` for `0 < P`, `0 ≤ z`, and `0 ≤ R`. -/
lemma mutualInfo_lt_iff {P z R : ℝ} (hP : 0 < P) (hz : 0 ≤ z) (hR : 0 ≤ R) :
    mutualInfo P z < R ↔ z < Real.sqrt ((2 ^ R - 1) / P) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < 1 + P * z ^ 2 := by positivity
  have h2R1 : 0 ≤ (2 : ℝ) ^ R - 1 := by
    have hle : (1 : ℝ) ≤ (2 : ℝ) ^ R := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
    linarith
  rw [mutualInfo_def, div_lt_iff₀ hlog2, ← Real.log_rpow zero_lt_two R,
    Real.log_lt_log_iff hpos (Real.rpow_pos_of_pos zero_lt_two R)]
  have hsq_iff : 1 + P * z ^ 2 < (2 : ℝ) ^ R ↔ z ^ 2 < (2 ^ R - 1) / P := by
    rw [lt_div_iff₀ hP]
    constructor <;> intro h <;> linarith
  rw [hsq_iff]
  constructor
  · intro h
    exact Real.lt_sqrt_of_sq_lt h
  · intro h
    have hlt := pow_lt_pow_left₀ h hz two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg h2R1 hP.le)] at hlt

/-- The finite set of $l$-tuples `n : Fin l → ℕ` whose entries sum to `t`. -/
def natFunSumEq (l t : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.range (t + 1)).filter
    (fun n ↦ ∑ ι : Fin l, n ι = t)

/-- Definitional equality for `natFunSumEq`. -/
lemma natFunSumEq_def (l t : ℕ) :
    natFunSumEq l t =
      (Fintype.piFinset fun _ : Fin l ↦ Finset.range (t + 1)).filter
        (fun n ↦ ∑ ι : Fin l, n ι = t) :=
  rfl

/-- Membership characterization for `natFunSumEq`. -/
@[simp]
lemma mem_natFun_sum_eq {l t : ℕ} {n : Fin l → ℕ} :
    n ∈ natFunSumEq l t ↔ ∑ ι : Fin l, n ι = t := by
  rw [natFunSumEq_def, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro hsum ι
  rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ι)

/-! ### Private infinite-sum, Gamma-integral, and incomplete-Gamma helpers -/

private lemma ennreal_tsum_pi_prod :
    ∀ (l : ℕ) (f : Fin l → ℕ → ℝ≥0∞),
      (∑' n : Fin l → ℕ, ∏ ι : Fin l, f ι (n ι)) = ∏ ι : Fin l, ∑' k : ℕ, f ι k
  | 0, f => by
    let _ : Unique (Fin 0 → ℕ) := ⟨⟨Fin.elim0⟩, fun n ↦ funext fun i ↦ Fin.elim0 i⟩
    simp
  | l + 1, f => by
    let e : ℕ × (Fin l → ℕ) ≃ (Fin (l + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (l + 1) ↦ ℕ)
    rw [← e.tsum_eq]
    have hcons : ∀ p : ℕ × (Fin l → ℕ),
        (∏ ι : Fin (l + 1), f ι (e p ι)) =
          f 0 p.1 * ∏ ι : Fin l, f ι.succ (p.2 ι) := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hcons, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ennreal_tsum_pi_prod l (fun ι ↦ f ι.succ), Fin.prod_univ_succ]

private lemma sigma_natFunSumEq_tsum (l : ℕ) (f : (Fin l → ℕ) → ℝ) (hf : Summable f) :
    (Summable fun t : ℕ ↦ ∑ n ∈ natFunSumEq l t, f n) ∧
      (∑' n : Fin l → ℕ, f n) = ∑' t : ℕ, ∑ n ∈ natFunSumEq l t, f n := by
  let e : (Σ t : ℕ, natFunSumEq l t) ≃ (Fin l → ℕ) :=
    { toFun := fun x ↦ x.2.1
      invFun := fun n ↦ ⟨∑ ι : Fin l, n ι, ⟨n, mem_natFun_sum_eq.mpr rfl⟩⟩
      left_inv := fun ⟨t, ⟨n, hn⟩⟩ ↦ by
        obtain rfl : ∑ ι : Fin l, n ι = t := mem_natFun_sum_eq.mp hn
        rfl
      right_inv := fun _ ↦ rfl }
  have hsig : Summable (fun x : Σ t : ℕ, natFunSumEq l t ↦ f x.2.1) :=
    e.summable_iff.mpr hf
  have hsum_t : Summable (fun t : ℕ ↦ ∑ n ∈ natFunSumEq l t, f n) := by
    have hs := hsig.sigma
    refine hs.congr fun t ↦ ?_
    rw [tsum_fintype, Finset.sum_coe_sort (natFunSumEq l t)]
  refine ⟨hsum_t, ?_⟩
  rw [← e.tsum_eq]
  change (∑' x : Σ t : ℕ, natFunSumEq l t, f x.2.1) = ∑' t : ℕ, ∑ n ∈ natFunSumEq l t, f n
  rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, Finset.sum_coe_sort (natFunSumEq l t)]

private lemma multinomial_sum_eq {l : ℕ} (f : Fin l → ℝ) (t : ℕ) :
    (∑ n ∈ natFunSumEq l t,
      ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) * f ι ^ n ι) =
      (∑ ι : Fin l, f ι) ^ t / (t.factorial : ℝ) := by
  have hfin : natFunSumEq l t = Finset.piAntidiag Finset.univ t := by
    ext n
    simp [mem_natFun_sum_eq, Finset.mem_piAntidiag]
  rw [hfin, Finset.sum_pow_eq_sum_piAntidiag Finset.univ f t, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_piAntidiag] at hn
  have hspec : (∏ ι : Fin l, (n ι).factorial) * Nat.multinomial Finset.univ n = t.factorial := by
    simpa [hn.1] using Nat.multinomial_spec Finset.univ n
  have hspecR : (∏ ι : Fin l, ((n ι).factorial : ℝ)) *
      (Nat.multinomial Finset.univ n : ℝ) = (t.factorial : ℝ) := by
    exact_mod_cast hspec
  have hprod_ne : (∏ ι : Fin l, ((n ι).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ι _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n ι))
  have ht_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hmult_ne : (Nat.multinomial Finset.univ n : ℝ) ≠ 0 :=
    right_ne_zero_of_mul (hspecR.symm ▸ ht_ne)
  simp only [one_div, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← hspecR]
  field_simp [hprod_ne, hmult_ne]

private lemma regularizedGamma_le_rpow_div_Gamma_add_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma s x ≤ x ^ s / Real.Gamma (s + 1) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hs.ne']
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hmono : (∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t)) ≤
      ∫ t in (0 : ℝ)..x, t ^ (s - 1) := by
    refine intervalIntegral.integral_mono_on hx hint2 hint1 fun t ht ↦ ?_
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    calc t ^ (s - 1) * Real.exp (-t)
        ≤ t ^ (s - 1) * 1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.1 _)
      _ = t ^ (s - 1) := mul_one _
  have hi1 : (∫ t in (0 : ℝ)..x, t ^ (s - 1)) = x ^ s / s := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hs1 : s - 1 + 1 = s := by ring
    rw [hs1, Real.zero_rpow hs.ne', sub_zero]
  rw [hi1] at hmono
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  calc (∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t)) / Real.Gamma s
      ≤ (x ^ s / s) / Real.Gamma s := div_le_div_of_nonneg_right hmono hG.le
    _ = x ^ s / Real.Gamma (s + 1) := by rw [Real.Gamma_add_one hs.ne', div_div, mul_comm]

private lemma rpow_div_Gamma_add_one_sub_le_regularizedGamma {s x : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ s / Real.Gamma (s + 1) - x ^ (s + 1) / ((s + 1) * Real.Gamma s) ≤
      TauCeti.regularizedGamma s x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hs.ne', (by positivity : s + 1 ≠ 0)]
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ s) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hmono : (∫ t in (0 : ℝ)..x, t ^ (s - 1) - t ^ s) ≤
      ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hx (hint1.sub hint2) hint3 fun t ht ↦ ?_
    have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hpow : t ^ (s - 1) * t = t ^ s := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [hs.ne']
      · rw [← Real.rpow_add_one ht0]
        ring_nf
    calc t ^ (s - 1) - t ^ s
        = t ^ (s - 1) * (1 - t) := by rw [← hpow]; ring
      _ ≤ t ^ (s - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.1 _)
  have hi1 : (∫ t in (0 : ℝ)..x, t ^ (s - 1)) = x ^ s / s := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hs1 : s - 1 + 1 = s := by ring
    rw [hs1, Real.zero_rpow hs.ne', sub_zero]
  have hi2 : (∫ t in (0 : ℝ)..x, t ^ s) = x ^ (s + 1) / (s + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by positivity), sub_zero]
  rw [intervalIntegral.integral_sub hint1 hint2, hi1, hi2] at hmono
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  calc x ^ s / Real.Gamma (s + 1) - x ^ (s + 1) / ((s + 1) * Real.Gamma s)
      = (x ^ s / s - x ^ (s + 1) / (s + 1)) / Real.Gamma s := by
        rw [Real.Gamma_add_one hs.ne']
        field_simp [hs.ne', hG.ne']
    _ ≤ (∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t)) / Real.Gamma s :=
        div_le_div_of_nonneg_right hmono hG.le

namespace NakagamiChannel

/-! ### Joint CDF, Type I HARQ outage probability, and mixture expansion -/

section TypeIOutage

variable (ch : NakagamiChannel)

/-- Joint cumulative distribution function $F_{|{\bf h}_l|}(y_1, \dots, y_l) =
\Pr(|h_1| \le y_1, \dots, |h_l| \le y_l)$ of the channel amplitudes over $l$ HARQ rounds. -/
def jointCDF (l : ℕ) (y : Fin l → ℝ) : ℝ :=
  (ch.jointMeasure l).real {z | ∀ ι : Fin l, z ι ≤ y ι}

/-- Definitional equality for `NakagamiChannel.jointCDF`. -/
lemma jointCDF_def (l : ℕ) (y : Fin l → ℝ) :
    ch.jointCDF l y = (ch.jointMeasure l).real {z | ∀ ι : Fin l, z ι ≤ y ι} := rfl

/-- Nonnegativity of `NakagamiChannel.jointCDF`. -/
lemma jointCDF_nonneg (l : ℕ) (y : Fin l → ℝ) :
    0 ≤ ch.jointCDF l y :=
  measureReal_nonneg

/-- Upper bound `ch.jointCDF l y ≤ 1`. -/
lemma jointCDF_le_one (l : ℕ) (y : Fin l → ℝ) :
    ch.jointCDF l y ≤ 1 := by
  have _ : IsProbabilityMeasure (ch.jointMeasure l) := ch.instIsProbabilityMeasureJointMeasure l
  rw [jointCDF_def]
  exact measureReal_le_one

/-- Equivalence of `jointCDF` with strict coordinatewise inequalities. -/
lemma jointCDF_eq_measureReal_lt (l : ℕ) (y : Fin l → ℝ) :
    ch.jointCDF l y = (ch.jointMeasure l).real {z | ∀ ι : Fin l, z ι < y ι} := by
  rw [jointCDF_def]
  refine measureReal_congr ?_
  have hne : ∀ᵐ z ∂ch.jointMeasure l, ∀ ι : Fin l, z ι ≠ y ι := by
    rw [ae_all_iff]
    intro ι
    rw [ae_iff]
    simp only [not_not]
    change (ch.jointMeasure l) ((fun z : Fin l → ℝ ↦ z ι) ⁻¹' {y ι}) = 0
    rw [← Measure.map_apply (measurable_pi_apply ι) (measurableSet_singleton (y ι)),
      ch.map_eval_jointMeasure l ι]
    have hnull : NullSingletonClass (TauCeti.Probability.nakagamiMeasure ch.m (ch.omega ι)) := by
      rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity]
      infer_instance
    exact measure_singleton (y ι)
  filter_upwards [hne] with z hz
  exact forall_congr' fun ι ↦ ⟨fun h ↦ lt_of_le_of_ne h (hz ι), fun h ↦ h.le⟩

/-- Type I HARQ outage probability $p_{out,l}^{\mathrm{I}} = \Pr(I_1 < R, \dots, I_l < R)$
after $l$ transmissions with transmit powers `P` and target rate `R`. -/
def typeIOutage (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  (ch.jointMeasure l).real {z | ∀ ι : Fin l, mutualInfo (P ι) (z ι) < R}

/-- Definitional equality for `NakagamiChannel.typeIOutage`. -/
lemma typeIOutage_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.typeIOutage l P R =
      (ch.jointMeasure l).real {z | ∀ ι : Fin l, mutualInfo (P ι) (z ι) < R} := rfl

/-- Type I HARQ outage probability expressed in terms of `jointCDF` (Eq. (3)). -/
lemma typeIOutage_eq_jointCDF (l : ℕ) (P : Fin l → ℝ) (R : ℝ) (hP : ∀ ι : Fin l, 0 < P ι) :
    ch.typeIOutage l P R = ch.jointCDF l (fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι)) := by
  rw [typeIOutage_def, ch.jointCDF_eq_measureReal_lt]
  refine measureReal_congr ?_
  filter_upwards [ch.ae_pos_jointMeasure l] with z hz
  refine forall_congr' fun ι ↦ ?_
  rcases le_or_gt 0 R with hR | hR
  · exact mutualInfo_lt_iff (hP ι) (hz ι).le hR
  · have hpos_mi : 0 < mutualInfo (P ι) (z ι) := by
      rw [mutualInfo_def]
      refine div_pos (Real.log_pos ?_) (Real.log_pos one_lt_two)
      nlinarith [hP ι, sq_pos_of_pos (hz ι)]
    have hsqrt0 : Real.sqrt ((2 ^ R - 1) / P ι) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (hP ι).le)
      have h2lt : (2 : ℝ) ^ R < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
      linarith
    rw [hsqrt0]
    exact iff_of_false (not_lt.mpr (hR.le.trans hpos_mi.le)) (not_lt.mpr (hz ι).le)

/-- Multinomial--Gamma mixture weight $W_{\bf n}$ in the series expansion of the multivariate
Nakagami-$m$ joint CDF (Eq. (5)). -/
def typeIWeight (l : ℕ) (n : Fin l → ℕ) : ℝ :=
  Real.Gamma (ch.m + ∑ ι : Fin l, (n ι : ℝ)) /
      (Real.Gamma ch.m * (1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m) *
    ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) *
      (ch.omegaWeight ι / (1 + ∑ j : Fin l, ch.omegaWeight j)) ^ n ι

/-- Definitional equality for `NakagamiChannel.typeIWeight`. -/
lemma typeIWeight_def (l : ℕ) (n : Fin l → ℕ) :
    ch.typeIWeight l n =
      Real.Gamma (ch.m + ∑ ι : Fin l, (n ι : ℝ)) /
          (Real.Gamma ch.m * (1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m) *
        ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) *
          (ch.omegaWeight ι / (1 + ∑ j : Fin l, ch.omegaWeight j)) ^ n ι := rfl

/-- Nonnegativity of `NakagamiChannel.typeIWeight`. -/
lemma typeIWeight_nonneg (l : ℕ) (n : Fin l → ℕ) :
    0 ≤ ch.typeIWeight l n := by
  rw [typeIWeight_def]
  have hS : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
    Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have h1S : 0 < 1 + ∑ ι : Fin l, ch.omegaWeight ι := by linarith
  refine mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity [ch.m_pos])).le
    (mul_nonneg (Real.Gamma_pos_of_pos ch.m_pos).le (Real.rpow_nonneg h1S.le _))) ?_
  exact Finset.prod_nonneg fun ι _ ↦
    mul_nonneg (by positivity) (pow_nonneg (div_nonneg (ch.omegaWeight_nonneg ι) h1S.le) _)

private def poissonProdTerm (l : ℕ) (n : Fin l → ℕ) (t : ℝ) : ℝ :=
  ∏ ι : Fin l, Real.exp (-(ch.omegaWeight ι * t)) *
    (ch.omegaWeight ι * t) ^ n ι / ((n ι).factorial : ℝ)

private lemma poissonProdTerm_nonneg (l : ℕ) (n : Fin l → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ch.poissonProdTerm l n t :=
  Finset.prod_nonneg fun ι _ ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht) _)) (Nat.cast_nonneg _)

private lemma measurable_poissonProdTerm (l : ℕ) (n : Fin l → ℕ) :
    Measurable (ch.poissonProdTerm l n) := by
  change Measurable fun t : ℝ ↦ ∏ ι : Fin l, Real.exp (-(ch.omegaWeight ι * t)) *
    (ch.omegaWeight ι * t) ^ n ι / ((n ι).factorial : ℝ)
  fun_prop

private lemma integrable_poissonProdTerm (l : ℕ) (n : Fin l → ℕ) :
    Integrable (ch.poissonProdTerm l n) (gammaMeasure ch.m 1) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ch.m_pos zero_lt_one]
  simp only [smul_eq_mul]
  set S : ℝ := ∑ ι : Fin l, ch.omegaWeight ι
  have hS : 0 ≤ S := Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have hs : 0 < ch.m + ∑ ι : Fin l, (n ι : ℝ) := by positivity [ch.m_pos]
  have h1S : 0 < 1 + S := by linarith
  have hker : IntegrableOn
      (fun t : ℝ ↦ t ^ (ch.m + ∑ ι : Fin l, (n ι : ℝ) - 1) * Real.exp (-((1 + S) * t)))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
        (s := ch.m + ∑ ι : Fin l, (n ι : ℝ) - 1) (b := 1 + S) (by linarith) one_pos h1S
  refine IntegrableOn.congr_fun (hker.const_mul ((1 : ℝ) ^ ch.m / Real.Gamma ch.m *
    (∏ ι : Fin l, ch.omegaWeight ι ^ n ι) /
    (∏ ι : Fin l, ((n ι).factorial : ℝ)))) (fun t _ ↦ ?_) measurableSet_Ioi
  exact (Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial
    1 ch.m (fun ι : Fin l ↦ ch.omegaWeight ι) n t).symm

private lemma integral_poissonProdTerm (l : ℕ) (n : Fin l → ℕ) :
    ∫ t : ℝ, ch.poissonProdTerm l n t ∂gammaMeasure ch.m 1 = ch.typeIWeight l n := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ch.m_pos zero_lt_one]
  simp only [smul_eq_mul]
  set S : ℝ := ∑ ι : Fin l, ch.omegaWeight ι
  have hS : 0 ≤ S := Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have hs : 0 < ch.m + ∑ ι : Fin l, (n ι : ℝ) := by positivity [ch.m_pos]
  have h1S : 0 < 1 + S := by linarith
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 : ℝ) ^ ch.m / Real.Gamma ch.m * t ^ (ch.m - 1) * Real.exp (-(1 * t)) *
          ch.poissonProdTerm l n t =
        ((1 : ℝ) ^ ch.m / Real.Gamma ch.m * (∏ ι : Fin l, ch.omegaWeight ι ^ n ι) /
            (∏ ι : Fin l, ((n ι).factorial : ℝ))) *
          (t ^ (ch.m + ∑ ι : Fin l, (n ι : ℝ) - 1) * Real.exp (-((1 + S) * t))) :=
    fun t _ ↦ Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial
      1 ch.m (fun ι : Fin l ↦ ch.omegaWeight ι) n t
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs h1S, Real.one_rpow, typeIWeight_def]
  have hinv_prod : (∏ i : Fin l, (1 + S) ^ n i)⁻¹ = ∏ ι : Fin l, ((1 + S)⁻¹) ^ n ι := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun ι _ ↦ (inv_pow _ _).symm
  have hbpow : (1 / (1 + S)) ^ (ch.m + ∑ ι : Fin l, (n ι : ℝ)) =
      ((1 + S) ^ ch.m)⁻¹ * ∏ ι : Fin l, ((1 + S)⁻¹) ^ n ι := by
    rw [one_div, Real.inv_rpow h1S.le, ← Real.rpow_neg h1S.le,
      Real.rpow_neg h1S.le, Real.rpow_add h1S, ← Nat.cast_sum, Real.rpow_natCast,
      ← Finset.prod_pow_eq_pow_sum, mul_inv, hinv_prod]
  rw [hbpow]
  have hprod : (∏ ι : Fin l, ch.omegaWeight ι ^ n ι) /
        (∏ ι : Fin l, ((n ι).factorial : ℝ)) * (∏ ι : Fin l, ((1 + S)⁻¹) ^ n ι) =
      ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) * (ch.omegaWeight ι / (1 + S)) ^ n ι := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ι _ ↦ ?_
    rw [div_pow, inv_pow]
    ring
  calc 1 / Real.Gamma ch.m * (∏ ι : Fin l, ch.omegaWeight ι ^ n ι) /
        (∏ ι : Fin l, ((n ι).factorial : ℝ)) *
        (((1 + S) ^ ch.m)⁻¹ * (∏ ι : Fin l, ((1 + S)⁻¹) ^ n ι) *
          Real.Gamma (ch.m + ∑ ι : Fin l, (n ι : ℝ)))
      = Real.Gamma (ch.m + ∑ ι : Fin l, (n ι : ℝ)) /
          (Real.Gamma ch.m * (1 + S) ^ ch.m) *
          ((∏ ι : Fin l, ch.omegaWeight ι ^ n ι) /
            (∏ ι : Fin l, ((n ι).factorial : ℝ)) *
            (∏ ι : Fin l, ((1 + S)⁻¹) ^ n ι)) := by ring
    _ = Real.Gamma (ch.m + ∑ ι : Fin l, (n ι : ℝ)) /
          (Real.Gamma ch.m * (1 + S) ^ ch.m) *
          ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) * (ch.omegaWeight ι / (1 + S)) ^ n ι := by
        rw [hprod]

private lemma lintegral_poissonProdTerm (l : ℕ) (n : Fin l → ℕ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (ch.poissonProdTerm l n t) ∂gammaMeasure ch.m 1 =
      ENNReal.ofReal (ch.typeIWeight l n) := by
  rw [← ch.integral_poissonProdTerm l n]
  refine (ofReal_integral_eq_lintegral_ofReal (ch.integrable_poissonProdTerm l n) ?_).symm
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t ht
  exact ch.poissonProdTerm_nonneg l n ht.le

private lemma hasSum_typeIWeight (l : ℕ) :
    HasSum (ch.typeIWeight l) 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  have htsum_t : ∀ t : ℝ, 0 < t →
      (∑' n : Fin l → ℕ, ENNReal.ofReal (ch.poissonProdTerm l n t)) = 1 := by
    intro t ht
    have hprod : ∀ n : Fin l → ℕ,
        ENNReal.ofReal (ch.poissonProdTerm l n t) =
          ∏ ι : Fin l, ENNReal.ofReal (Real.exp (-(ch.omegaWeight ι * t)) *
            (ch.omegaWeight ι * t) ^ n ι / ((n ι).factorial : ℝ)) := fun n ↦
      ENNReal.ofReal_prod_of_nonneg fun ι _ ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht.le) _)) (Nat.cast_nonneg _)
    simp_rw [hprod]
    rw [ennreal_tsum_pi_prod l (fun ι k ↦ ENNReal.ofReal (Real.exp (-(ch.omegaWeight ι * t)) *
      (ch.omegaWeight ι * t) ^ k / (k.factorial : ℝ)))]
    refine Finset.prod_eq_one fun ι _ ↦ ?_
    let lam : ℝ≥0 := ⟨ch.omegaWeight ι * t, mul_nonneg (ch.omegaWeight_nonneg ι) ht.le⟩
    have hpois : HasSum (fun k : ℕ ↦ Real.exp (-(ch.omegaWeight ι * t)) *
        (ch.omegaWeight ι * t) ^ k / (k.factorial : ℝ)) 1 := by
      refine (hasSum_one_poissonMeasure lam).congr_fun fun k ↦ ?_
      have hlam : (lam : ℝ) = ch.omegaWeight ι * t := rfl
      rw [hlam]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht.le) _)) (Nat.cast_nonneg _))
      hpois.summable, hpois.tsum_eq, ENNReal.ofReal_one]
  have htsum_w : (∑' n : Fin l → ℕ, ENNReal.ofReal (ch.typeIWeight l n)) = 1 := by
    simp_rw [← ch.lintegral_poissonProdTerm l]
    rw [← lintegral_tsum fun n ↦ (ch.measurable_poissonProdTerm l n).ennreal_ofReal.aemeasurable]
    have hae : (fun t : ℝ ↦ ∑' n : Fin l → ℕ, ENNReal.ofReal (ch.poissonProdTerm l n t))
        =ᵐ[gammaMeasure ch.m 1] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t ht
      exact htsum_t t ht
    rw [lintegral_congr_ae hae, lintegral_one, measure_univ]
  have hhas : HasSum (fun n : Fin l → ℕ ↦ ENNReal.ofReal (ch.typeIWeight l n)) 1 := by
    rw [← htsum_w]
    exact CompleteLattice.summable.hasSum
  have hreal := hhas.toReal ENNReal.one_ne_top
  simp only [ENNReal.toReal_one] at hreal
  refine hreal.congr_fun fun n ↦ ?_
  exact (ENNReal.toReal_ofReal (ch.typeIWeight_nonneg l n)).symm

/-- Summability of `NakagamiChannel.typeIWeight`. -/
lemma summable_typeIWeight (l : ℕ) : Summable (ch.typeIWeight l) :=
  (ch.hasSum_typeIWeight l).summable

/-- Normalization of `NakagamiChannel.typeIWeight`: `(∑' n : Fin l → ℕ, ch.typeIWeight l n) = 1`. -/
lemma tsum_typeIWeight (l : ℕ) : (∑' n : Fin l → ℕ, ch.typeIWeight l n) = 1 :=
  (ch.hasSum_typeIWeight l).tsum_eq

/-- Joint CDF $F_{{\bf A}_{\bf n}}(y_1, \dots, y_l)$ of $l$ independent Nakagami random variables
with shape $m + n_\iota$ and spread $\Omega_\iota(1 - \rho^{2(\iota + \delta)})(m + n_\iota)/m$
(Eq. (6)). -/
def indepNakagamiJointCDF (l : ℕ) (n : Fin l → ℕ) (y : Fin l → ℝ) : ℝ :=
  ∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι)
    (if 0 ≤ y ι then ch.m * y ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)) else 0)

/-- Definitional equality for `NakagamiChannel.indepNakagamiJointCDF`. -/
lemma indepNakagamiJointCDF_def (l : ℕ) (n : Fin l → ℕ) (y : Fin l → ℝ) :
    ch.indepNakagamiJointCDF l n y =
      ∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι)
        (if 0 ≤ y ι then ch.m * y ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)) else 0) := rfl

/-- Explicit lower incomplete Gamma ratio formula for `indepNakagamiJointCDF` on nonnegative
arguments (Eq. (6)). -/
lemma indepNakagamiJointCDF_of_nonneg (l : ℕ) (n : Fin l → ℕ) {y : Fin l → ℝ}
    (hy : ∀ ι : Fin l, 0 ≤ y ι) :
    ch.indepNakagamiJointCDF l n y =
      ∏ ι : Fin l, TauCeti.lowerIncompleteGamma (ch.m + n ι)
        (ch.m * y ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι))) / Real.Gamma (ch.m + n ι) := by
  rw [indepNakagamiJointCDF_def]
  refine Finset.prod_congr rfl fun ι _ ↦ ?_
  rw [ite_eq_left (hy ι), TauCeti.regularizedGamma_eq_div]

/-- Characterization of `indepNakagamiJointCDF` as the joint CDF of $l$ independent
Nakagami-$(m + n_\iota, \Omega_\iota (1 - \rho^{2(\iota + \delta)})(m + n_\iota)/m)$ random
variables (Lemma 1). -/
lemma indepNakagamiJointCDF_eq_pi_nakagamiMeasure (l : ℕ) (n : Fin l → ℕ) (y : Fin l → ℝ) :
    ch.indepNakagamiJointCDF l n y =
      (Measure.pi fun ι : Fin l ↦
        TauCeti.Probability.nakagamiMeasure (ch.m + n ι)
          (ch.omega ι * (1 - ch.rhoSq ι) * (ch.m + n ι) / ch.m)).real
        {z | ∀ ι : Fin l, z ι ≤ y ι} := by
  have hset : {z : Fin l → ℝ | ∀ ι : Fin l, z ι ≤ y ι} =
      Set.univ.pi fun ι : Fin l ↦ Set.Iic (y ι) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  have hprob : ∀ ι : Fin l, IsProbabilityMeasure
      (TauCeti.Probability.nakagamiMeasure (ch.m + n ι)
        (ch.omega ι * (1 - ch.rhoSq ι) * (ch.m + n ι) / ch.m)) := fun ι ↦
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (by positivity [ch.m_pos])
      (div_pos (mul_pos (mul_pos (ch.omega_pos ι) (ch.one_sub_rhoSq_pos ι))
        (by positivity [ch.m_pos])) ch.m_pos)
  rw [hset, indepNakagamiJointCDF_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun ι _ ↦ ?_
  have hmι : 0 < ch.m + n ι := by positivity [ch.m_pos]
  have hΩι : 0 < ch.omega ι * (1 - ch.rhoSq ι) * (ch.m + n ι) / ch.m :=
    div_pos (mul_pos (mul_pos (ch.omega_pos ι) (ch.one_sub_rhoSq_pos ι)) hmι) ch.m_pos
  rw [← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_nakagamiMeasure_eq hmι hΩι (y ι)]
  by_cases hy : y ι < 0
  · rw [ite_eq_left hy, ite_eq_right (not_le.mpr hy),
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
    exact le_rfl
  · rw [ite_eq_right hy, ite_eq_left (not_lt.mp hy)]
    congr 1
    field_simp [ch.m_pos.ne', (ch.omega_pos ι).ne', ch.one_sub_rhoSq_ne_zero ι, hmι.ne']

/-- Nonnegativity of `NakagamiChannel.indepNakagamiJointCDF`. -/
lemma indepNakagamiJointCDF_nonneg (l : ℕ) (n : Fin l → ℕ) (y : Fin l → ℝ) :
    0 ≤ ch.indepNakagamiJointCDF l n y :=
  Finset.prod_nonneg fun _ _ ↦ TauCeti.regularizedGamma_nonneg _ _

private lemma prod_le_one_of_nonneg {l : ℕ} {f : Fin l → ℝ}
    (hf0 : ∀ ι, 0 ≤ f ι) (hf1 : ∀ ι, f ι ≤ 1) : (∏ ι : Fin l, f ι) ≤ 1 := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    calc f 0 * ∏ i : Fin k, f i.succ
        ≤ 1 * 1 := mul_le_mul (hf1 0) (ih (fun i ↦ hf0 i.succ) (fun i ↦ hf1 i.succ))
          (Finset.prod_nonneg fun i _ ↦ hf0 i.succ) zero_le_one
      _ = 1 := one_mul 1

/-- Upper bound `ch.indepNakagamiJointCDF l n y ≤ 1`. -/
lemma indepNakagamiJointCDF_le_one (l : ℕ) (n : Fin l → ℕ) (y : Fin l → ℝ) :
    ch.indepNakagamiJointCDF l n y ≤ 1 :=
  prod_le_one_of_nonneg (fun _ ↦ TauCeti.regularizedGamma_nonneg _ _)
    (fun _ ↦ TauCeti.regularizedGamma_le_one _ _)

private lemma jointMeasure_apply_pi_Iic (l : ℕ) (y : Fin l → ℝ) :
    (ch.jointMeasure l) (Set.univ.pi fun ι : Fin l ↦ Set.Iic (y ι)) =
      ∫⁻ t : ℝ, ∏ ι : Fin l,
        TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
          (ch.condNoncentrality ι t) (ch.condScale ι) (Set.Iic (y ι))
        ∂gammaMeasure ch.m 1 := by
  have hjm : ch.jointMeasure l = (gammaMeasure ch.m 1).bind fun t ↦
      (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure := rfl
  have hcf : ∀ ι : Fin l, ∀ t : ℝ, (ch.condFactorProbMeasure ι t : Measure ℝ) =
      TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) := fun _ _ ↦ rfl
  rw [hjm, Measure.bind_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun ι : Fin l ↦ ch.condFactorProbMeasure ι)
      (fun ι ↦ ch.measurable_condFactorProbMeasure ι)).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun ι _ ↦ by rw [hcf ι t]

private lemma noncentralChi_Iic_eq_tsum (ι : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) (Set.Iic y) =
      ∑' k : ℕ, ENNReal.ofReal ((Real.exp (-(ch.omegaWeight ι * t)) *
        (ch.omegaWeight ι * t) ^ k / (k.factorial : ℝ)) *
        TauCeti.regularizedGamma (ch.m + k)
          (if 0 ≤ y then ch.m * y ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)) else 0)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
      (ch.condNoncentrality ι t) (ch.condScale ι)) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure
      (mul_pos zero_lt_two ch.m_pos).le (ch.condScale_pos ι)
  let arg : ℝ := if 0 ≤ y then ch.m * y ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)) else 0
  let g : ℕ → ℝ := fun k ↦ (Real.exp (-(ch.omegaWeight ι * t)) *
    (ch.omegaWeight ι * t) ^ k / (k.factorial : ℝ)) *
    TauCeti.regularizedGamma (ch.m + k) arg
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ mul_nonneg
    (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht) _)) (Nat.cast_nonneg _))
    (TauCeti.regularizedGamma_nonneg _ _)
  let lam : ℝ≥0 := ⟨ch.omegaWeight ι * t, mul_nonneg (ch.omegaWeight_nonneg ι) ht⟩
  have hpois : HasSum (fun k : ℕ ↦ Real.exp (-(ch.omegaWeight ι * t)) *
      (ch.omegaWeight ι * t) ^ k / (k.factorial : ℝ)) 1 := by
    refine (hasSum_one_poissonMeasure lam).congr_fun fun k ↦ ?_
    have hlam : (lam : ℝ) = ch.omegaWeight ι * t := rfl
    rw [hlam]
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nonneg (fun k ↦ ?_) hpois.summable
    exact mul_le_of_le_one_right (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht) _)) (Nat.cast_nonneg _))
      (TauCeti.regularizedGamma_le_one _ _)
  have hcdf_eq : cdf (TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
      (ch.condNoncentrality ι t) (ch.condScale ι)) y = ∑' k : ℕ, g k := by
    by_cases hy : 0 ≤ y
    · have harg_eq : arg = (y / ch.condScale ι) ^ 2 / 2 := by
        simp only [arg, ite_eq_left hy, div_pow, ch.sq_condScale ι]
        field_simp [ch.m_pos.ne', (ch.omega_pos ι).ne', ch.one_sub_rhoSq_ne_zero ι]
      rw [TauCeti.Probability.cdf_noncentralChiMeasure_eq_tsum
        (mul_pos zero_lt_two ch.m_pos) (ch.condScale_pos ι) hy]
      refine tsum_congr fun k ↦ ?_
      have hdeg : (2 * ch.m + 2 * (k : ℝ)) / 2 = ch.m + k := by ring
      have hnc : ((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 / 2 = ch.omegaWeight ι * t := by
        rw [ch.sq_condNoncentrality ι ht]
        ring
      have hnc_neg : -((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 / 2 = -(ch.omegaWeight ι * t) := by
        rw [ch.sq_condNoncentrality ι ht]
        ring
      dsimp only [g]
      rw [hdeg, hnc, hnc_neg, ← harg_eq]
    · have harg0 : arg = 0 := ite_eq_right hy
      have htsum0 : (∑' k : ℕ, g k) = 0 := by
        simp [g, harg0]
      rw [htsum0, TauCeti.Probability.cdf_noncentralChiMeasure_eq (ch.condScale_pos ι) y,
        ite_eq_left (not_le.mp hy)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Set.Iic y)), ← measureReal_def,
    ← cdf_eq_real, hcdf_eq, ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]

private lemma hasSum_jointCDF (l : ℕ) (y : Fin l → ℝ) :
    HasSum (fun n : Fin l → ℕ ↦ ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y)
      (ch.jointCDF l y) := by
  have _ : IsProbabilityMeasure (ch.jointMeasure l) := ch.instIsProbabilityMeasureJointMeasure l
  have hset : {z : Fin l → ℝ | ∀ ι : Fin l, z ι ≤ y ι} =
      Set.univ.pi fun ι : Fin l ↦ Set.Iic (y ι) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  have hmeas_eq : (ch.jointMeasure l) {z : Fin l → ℝ | ∀ ι : Fin l, z ι ≤ y ι} =
      ∑' n : Fin l → ℕ, ENNReal.ofReal (ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y) := by
    rw [hset, ch.jointMeasure_apply_pi_Iic l y]
    have hae : (fun t : ℝ ↦ ∏ ι : Fin l,
          TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
            (ch.condNoncentrality ι t) (ch.condScale ι) (Set.Iic (y ι)))
        =ᵐ[gammaMeasure ch.m 1] fun t : ℝ ↦ ∑' n : Fin l → ℕ,
          ENNReal.ofReal (ch.poissonProdTerm l n t * ch.indepNakagamiJointCDF l n y) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t ht
      simp_rw [ch.noncentralChi_Iic_eq_tsum _ ht.le _]
      rw [← ennreal_tsum_pi_prod]
      refine tsum_congr fun n ↦ ?_
      have hprod_nonneg : ∀ ι : Fin l, 0 ≤ Real.exp (-(ch.omegaWeight ι * t)) *
          (ch.omegaWeight ι * t) ^ n ι / ((n ι).factorial : ℝ) *
          TauCeti.regularizedGamma (ch.m + n ι)
            (if 0 ≤ y ι then ch.m * y ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)) else 0) :=
        fun ι ↦ mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (mul_nonneg (ch.omegaWeight_nonneg ι) ht.le) _)) (Nat.cast_nonneg _))
          (TauCeti.regularizedGamma_nonneg _ _)
      rw [← ENNReal.ofReal_prod_of_nonneg fun ι _ ↦ hprod_nonneg ι]
      congr 1
      rw [poissonProdTerm, indepNakagamiJointCDF_def, ← Finset.prod_mul_distrib]
    rw [lintegral_congr_ae hae]
    have hmeas_term : ∀ n : Fin l → ℕ, AEMeasurable (fun t : ℝ ↦
        ENNReal.ofReal (ch.poissonProdTerm l n t * ch.indepNakagamiJointCDF l n y))
        (gammaMeasure ch.m 1) := fun n ↦
      ((ch.measurable_poissonProdTerm l n).mul_const _).ennreal_ofReal.aemeasurable
    rw [lintegral_tsum hmeas_term]
    refine tsum_congr fun n ↦ ?_
    have hae_mul : (fun t : ℝ ↦
          ENNReal.ofReal (ch.poissonProdTerm l n t * ch.indepNakagamiJointCDF l n y))
        =ᵐ[gammaMeasure ch.m 1] fun t : ℝ ↦
          ENNReal.ofReal (ch.poissonProdTerm l n t) *
            ENNReal.ofReal (ch.indepNakagamiJointCDF l n y) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t ht
      rw [ENNReal.ofReal_mul (ch.poissonProdTerm_nonneg l n ht.le)]
    rw [lintegral_congr_ae hae_mul,
      lintegral_mul_const _ (ch.measurable_poissonProdTerm l n).ennreal_ofReal,
      ch.lintegral_poissonProdTerm l n,
      ENNReal.ofReal_mul (ch.typeIWeight_nonneg l n)]
  have hhas_enn : HasSum
      (fun n : Fin l → ℕ ↦ ENNReal.ofReal (ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y))
      ((ch.jointMeasure l) {z : Fin l → ℝ | ∀ ι : Fin l, z ι ≤ y ι}) := by
    rw [hmeas_eq]
    exact CompleteLattice.summable.hasSum
  have hreal := hhas_enn.toReal (measure_ne_top _ _)
  rw [← measureReal_def, ← jointCDF_def] at hreal
  refine hreal.congr_fun fun n ↦ (ENNReal.toReal_ofReal ?_).symm
  exact mul_nonneg (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_nonneg l n y)

/-- Series expansion of the joint channel amplitude CDF (Eq. (4)). -/
lemma jointCDF_eq_tsum (l : ℕ) (y : Fin l → ℝ) :
    ch.jointCDF l y =
      ∑' n : Fin l → ℕ, ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y :=
  (ch.hasSum_jointCDF l y).tsum_eq.symm

/-- Series expansion of the Type I HARQ outage probability (Eq. (7)). -/
lemma typeIOutage_eq_tsum (l : ℕ) (P : Fin l → ℝ) (R : ℝ) (hP : ∀ ι : Fin l, 0 < P ι) :
    ch.typeIOutage l P R =
      ∑' n : Fin l → ℕ, ch.typeIWeight l n *
        ch.indepNakagamiJointCDF l n (fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι)) := by
  rw [ch.typeIOutage_eq_jointCDF l P R hP, ch.jointCDF_eq_tsum]

/-- Finite-order truncation of the Type I HARQ outage probability series summing over
multi-indices `n : Fin l → ℕ` with `∑ ι, n ι ≤ N`. -/
def typeIOutageTrunc (l : ℕ) (P : Fin l → ℝ) (R : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (N + 1), ∑ n ∈ natFunSumEq l t,
    ch.typeIWeight l n *
      ch.indepNakagamiJointCDF l n (fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι))

/-- Definitional equality for `NakagamiChannel.typeIOutageTrunc`. -/
lemma typeIOutageTrunc_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) (N : ℕ) :
    ch.typeIOutageTrunc l P R N =
      ∑ t ∈ Finset.range (N + 1), ∑ n ∈ natFunSumEq l t,
        ch.typeIWeight l n *
          ch.indepNakagamiJointCDF l n (fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι)) := rfl

private lemma sum_natFunSumEq_typeIWeight (l t : ℕ) :
    (∑ n ∈ natFunSumEq l t, ch.typeIWeight l n) =
      Real.Gamma (ch.m + t) /
          (Real.Gamma ch.m * (t.factorial : ℝ) * (1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m) *
        ((∑ ι : Fin l, ch.omegaWeight ι) / (1 + ∑ ι : Fin l, ch.omegaWeight ι)) ^ t := by
  set S : ℝ := ∑ ι : Fin l, ch.omegaWeight ι
  have hS : 0 ≤ S := Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have h1S : 0 < 1 + S := by linarith
  have hcongr : ∀ n ∈ natFunSumEq l t, ch.typeIWeight l n =
      (Real.Gamma (ch.m + t) / (Real.Gamma ch.m * (1 + S) ^ ch.m)) *
        ∏ ι : Fin l, (1 / ((n ι).factorial : ℝ)) * (ch.omegaWeight ι / (1 + S)) ^ n ι := by
    intro n hn
    rw [mem_natFun_sum_eq] at hn
    rw [typeIWeight_def, ← Nat.cast_sum, hn]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    multinomial_sum_eq (fun ι : Fin l ↦ ch.omegaWeight ι / (1 + S)) t, ← Finset.sum_div]
  ring

private def truncLayer (l : ℕ) (y : Fin l → ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ natFunSumEq l t, ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y

private def weightLayer (l t : ℕ) : ℝ :=
  ∑ n ∈ natFunSumEq l t, ch.typeIWeight l n

private lemma sigma_truncLayer (l : ℕ) (y : Fin l → ℝ) :
    Summable (ch.truncLayer l y) ∧ ch.jointCDF l y = ∑' t : ℕ, ch.truncLayer l y t := by
  have h := sigma_natFunSumEq_tsum l
    (fun n ↦ ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y)
    (ch.hasSum_jointCDF l y).summable
  rw [← ch.jointCDF_eq_tsum l y] at h
  exact h

private lemma sigma_weightLayer (l : ℕ) :
    Summable (ch.weightLayer l) ∧ (∑' t : ℕ, ch.weightLayer l t) = 1 := by
  have h := sigma_natFunSumEq_tsum l (ch.typeIWeight l) (ch.summable_typeIWeight l)
  rw [ch.tsum_typeIWeight l] at h
  exact ⟨h.1, h.2.symm⟩

private lemma truncLayer_nonneg (l : ℕ) (y : Fin l → ℝ) (t : ℕ) :
    0 ≤ ch.truncLayer l y t :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_nonneg l n y)

private lemma truncLayer_le_weightLayer (l : ℕ) (y : Fin l → ℝ) (t : ℕ) :
    ch.truncLayer l y t ≤ ch.weightLayer l t :=
  Finset.sum_le_sum fun n _ ↦
    mul_le_of_le_one_right (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_le_one l n y)

private lemma weightLayer_rec (l t : ℕ) :
    ch.weightLayer l (t + 1) =
      ((ch.m + t) / ((t : ℝ) + 1)) *
        ((∑ ι : Fin l, ch.omegaWeight ι) / (1 + ∑ ι : Fin l, ch.omegaWeight ι)) *
        ch.weightLayer l t := by
  have hb1 := ch.sum_natFunSumEq_typeIWeight l (t + 1)
  have hb0 := ch.sum_natFunSumEq_typeIWeight l t
  change ch.weightLayer l (t + 1) = _ at hb1
  change ch.weightLayer l t = _ at hb0
  rw [hb1, hb0]
  have hmt : 0 < ch.m + (t : ℝ) := by positivity [ch.m_pos]
  have hadd : ch.m + ((t + 1 : ℕ) : ℝ) = (ch.m + (t : ℝ)) + 1 := by
    push_cast
    ring
  have hfac : (((t + 1).factorial : ℕ) : ℝ) = ((t : ℝ) + 1) * (t.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hadd, Real.Gamma_add_one hmt.ne', hfac, pow_succ]
  have hGm : Real.Gamma ch.m ≠ 0 := (Real.Gamma_pos_of_pos ch.m_pos).ne'
  have htf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hS : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
    Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have h1S : 1 + ∑ ι : Fin l, ch.omegaWeight ι ≠ 0 := by linarith
  field_simp [hGm, htf, ht1, h1S]

private lemma geom_tail_bound_of_rec {m r₀ : ℝ} (hr₀_nonneg : 0 ≤ r₀)
    (hr₀_lt : r₀ < 1) {b : ℕ → ℝ} (hb_nonneg : ∀ t : ℕ, 0 ≤ b t)
    (hb_sum : Summable b) (hb_tsum : (∑' t : ℕ, b t) = 1)
    (hb_rec : ∀ t : ℕ, b (t + 1) = ((m + t) / ((t : ℝ) + 1)) * r₀ * b t) :
    ∃ C > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ N : ℕ, (∑' k : ℕ, b (N + 1 + k)) ≤ C * r ^ N := by
  let r : ℝ := (r₀ + 1) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    linarith
  have hr_lt : r < 1 := by
    dsimp [r]
    linarith
  have hr₀r : r₀ < r := by
    dsimp [r]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((m * r₀ - r) / (r - r₀))
  have hb_step : ∀ t : ℕ, T ≤ t → b (t + 1) ≤ r * b t := by
    intro t ht
    have hratio : ((m + t) / ((t : ℝ) + 1)) * r₀ ≤ r := by
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [mul_comm, ← mul_div_assoc, div_le_iff₀ ht1]
      have hTt : ((m * r₀ - r) / (r - r₀)) < (t : ℝ) := hT.trans_le (Nat.cast_le.mpr ht)
      have hmul : m * r₀ - r < (r - r₀) * (t : ℝ) := (div_lt_iff₀' (sub_pos.mpr hr₀r)).mp hTt
      linarith
    rw [hb_rec t]
    exact mul_le_mul_of_nonneg_right hratio (hb_nonneg t)
  have hb_tail : ∀ k : ℕ, b (T + k) ≤ b T * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, pow_succ']
      calc b (T + k + 1)
          ≤ r * b (T + k) := hb_step (T + k) (Nat.le_add_right T k)
        _ ≤ r * (b T * r ^ k) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = b T * (r * r ^ k) := by ring
  let C : ℝ := max (b T * r / (r ^ T * (1 - r))) (1 / r ^ T)
  have hrT_pos : 0 < r ^ T := pow_pos hr_pos T
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos one_pos hrT_pos) (le_max_right _ _)
  refine ⟨C, hC_pos, r, hr_pos, hr_lt, fun N ↦ ?_⟩
  have hb_shift_sum : Summable (fun k : ℕ ↦ b (N + 1 + k)) := by
    simpa only [Nat.add_comm (N + 1)] using (summable_nat_add_iff (N + 1)).mpr hb_sum
  rcases le_or_gt T N with hTN | hNT
  · have hterm : ∀ k : ℕ, b (N + 1 + k) ≤ (b T * r / r ^ T) * r ^ (N + k) := by
      intro k
      have hidx : N + 1 + k = T + (N + 1 - T + k) := by omega
      rw [hidx]
      refine (hb_tail (N + 1 - T + k)).trans_eq ?_
      have hpow_eq' : r ^ (N + 1 - T + k) = r ^ (N + 1 + k) / r ^ T := by
        rw [eq_div_iff hrT_pos.ne', mul_comm, ← pow_add, hidx]
      rw [hpow_eq', show N + 1 + k = (N + k) + 1 by ring, pow_succ]
      ring
    have hrpow_sum : Summable (fun k : ℕ ↦ (b T * r / r ^ T) * r ^ (N + k)) :=
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective
        (fun _ _ h ↦ Nat.add_left_cancel h)).mul_left _
    refine (Summable.tsum_le_tsum hterm hb_shift_sum hrpow_sum).trans ?_
    have hgeom : (∑' k : ℕ, (b T * r / r ^ T) * r ^ (N + k)) =
        (b T * r / (r ^ T * (1 - r))) * r ^ N := by
      simp_rw [pow_add, ← mul_assoc, tsum_mul_left,
        tsum_geometric_of_lt_one hr_pos.le hr_lt]
      field_simp [hrT_pos.ne', h1r_pos.ne']
    rw [hgeom]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le N)
  · have hsum_le_one : (∑' k : ℕ, b (N + 1 + k)) ≤ 1 := by
      have hsplit := Summable.sum_add_tsum_nat_add (N + 1) hb_sum
      simp_rw [Nat.add_comm _ (N + 1)] at hsplit
      have hpref : 0 ≤ ∑ t ∈ Finset.range (N + 1), b t :=
        Finset.sum_nonneg fun t _ ↦ hb_nonneg t
      linarith only [hsplit, hpref, hb_tsum]
    have hr_le : r ^ T ≤ r ^ N := pow_le_pow_of_le_one hr_pos.le hr_lt.le hNT.le
    calc (∑' k : ℕ, b (N + 1 + k))
        ≤ 1 := hsum_le_one
      _ = (1 / r ^ T) * r ^ T := by field_simp [hrT_pos.ne']
      _ ≤ (1 / r ^ T) * r ^ N := mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ ≤ C * r ^ N := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le N)

/-- The truncation error `|ch.typeIOutage l P R - ch.typeIOutageTrunc l P R N|` decays at least
exponentially in the truncation order `N`. -/
theorem exists_exp_decay_typeIOutageTrunc (l : ℕ) (P : Fin l → ℝ) (R : ℝ)
    (hP : ∀ ι : Fin l, 0 < P ι) :
    ∃ C > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ N : ℕ, |ch.typeIOutage l P R - ch.typeIOutageTrunc l P R N| ≤ C * r ^ N := by
  let y : Fin l → ℝ := fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι)
  obtain ⟨hg_sum, hcdf_tsum⟩ := ch.sigma_truncLayer l y
  obtain ⟨hb_sum, hb_tsum⟩ := ch.sigma_weightLayer l
  have hb_nonneg : ∀ t : ℕ, 0 ≤ ch.weightLayer l t := fun t ↦
    Finset.sum_nonneg fun n _ ↦ ch.typeIWeight_nonneg l n
  have hS : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
    Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have h1S : 0 < 1 + ∑ ι : Fin l, ch.omegaWeight ι := by linarith
  have hr₀_nonneg : 0 ≤ (∑ ι : Fin l, ch.omegaWeight ι) / (1 + ∑ ι : Fin l, ch.omegaWeight ι) :=
    div_nonneg hS h1S.le
  have hr₀_lt : (∑ ι : Fin l, ch.omegaWeight ι) / (1 + ∑ ι : Fin l, ch.omegaWeight ι) < 1 :=
    (div_lt_one h1S).mpr (lt_one_add _)
  obtain ⟨C, hC_pos, r, hr_pos, hr_lt, htail⟩ :=
    geom_tail_bound_of_rec hr₀_nonneg hr₀_lt hb_nonneg hb_sum hb_tsum (ch.weightLayer_rec l)
  refine ⟨C, hC_pos, r, hr_pos, hr_lt, fun N ↦ ?_⟩
  have herr_eq : ch.typeIOutage l P R - ch.typeIOutageTrunc l P R N =
      ∑' k : ℕ, ch.truncLayer l y (N + 1 + k) := by
    have h1 : ch.typeIOutage l P R = ∑' t : ℕ, ch.truncLayer l y t := by
      rw [ch.typeIOutage_eq_jointCDF l P R hP, hcdf_tsum]
    have h2 := Summable.sum_add_tsum_nat_add (N + 1) hg_sum
    simp_rw [Nat.add_comm _ (N + 1)] at h2
    have htrunc : ch.typeIOutageTrunc l P R N = ∑ t ∈ Finset.range (N + 1), ch.truncLayer l y t :=
      rfl
    linarith only [h1, h2, htrunc]
  have herr_nonneg : 0 ≤ ∑' k : ℕ, ch.truncLayer l y (N + 1 + k) :=
    tsum_nonneg fun k ↦ ch.truncLayer_nonneg l y (N + 1 + k)
  rw [herr_eq, abs_of_nonneg herr_nonneg]
  have hg_shift_sum : Summable (fun k : ℕ ↦ ch.truncLayer l y (N + 1 + k)) := by
    simpa only [Nat.add_comm (N + 1)] using (summable_nat_add_iff (N + 1)).mpr hg_sum
  have hb_shift_sum : Summable (fun k : ℕ ↦ ch.weightLayer l (N + 1 + k)) := by
    simpa only [Nat.add_comm (N + 1)] using (summable_nat_add_iff (N + 1)).mpr hb_sum
  exact (Summable.tsum_le_tsum (fun k ↦ ch.truncLayer_le_weightLayer l y (N + 1 + k))
    hg_shift_sum hb_shift_sum).trans (htail N)

/-! ### High-SNR asymptotic outage analysis (Theorem 1) -/

/-- High-SNR asymptotic outage probability of Type I HARQ (Eq. (9)):
$$\frac{m^{ml} \ell(l, \rho) (2^R - 1)^{ml}}{\Gamma(m + 1)^l
\prod_\iota \Omega_\iota^m P_\iota^m}.$$ -/
def typeIOutageAsym (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
    (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)

/-- Definitional equality for `NakagamiChannel.typeIOutageAsym`. -/
lemma typeIOutageAsym_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.typeIOutageAsym l P R =
      ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
        (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := rfl

private lemma regularizedGamma_add_nat_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.regularizedGamma (ch.m + k) x ≤ (x ^ ch.m / Real.Gamma (ch.m + 1)) * x ^ k := by
  have hG_le : Real.Gamma (ch.m + 1) ≤ Real.Gamma (ch.m + (k : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmk1 : 0 < ch.m + (k : ℝ) + 1 := by positivity [ch.m_pos]
      have h1le : (1 : ℝ) ≤ ch.m + (k : ℝ) + 1 := by linarith [ch.m_pos]
      have hcast : ch.m + ((k + 1 : ℕ) : ℝ) + 1 = (ch.m + (k : ℝ) + 1) + 1 := by
        push_cast
        ring
      rw [hcast, Real.Gamma_add_one hmk1.ne']
      calc Real.Gamma (ch.m + 1)
          ≤ Real.Gamma (ch.m + (k : ℝ) + 1) := ih
        _ = 1 * Real.Gamma (ch.m + (k : ℝ) + 1) := (one_mul _).symm
        _ ≤ (ch.m + (k : ℝ) + 1) * Real.Gamma (ch.m + (k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h1le (Real.Gamma_pos_of_pos hmk1).le
  have hmk : 0 < ch.m + (k : ℝ) := by positivity [ch.m_pos]
  have h1 := regularizedGamma_le_rpow_div_Gamma_add_one hmk hx
  have hG1 : 0 < Real.Gamma (ch.m + 1) := Real.Gamma_pos_of_pos (by positivity [ch.m_pos])
  have hpow : x ^ (ch.m + (k : ℝ)) = x ^ ch.m * x ^ k := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [ch.m_pos.ne', hmk.ne']
    · rw [Real.rpow_add hx_pos, Real.rpow_natCast]
  calc TauCeti.regularizedGamma (ch.m + k) x
      ≤ x ^ (ch.m + (k : ℝ)) / Real.Gamma (ch.m + (k : ℝ) + 1) := h1
    _ ≤ x ^ (ch.m + (k : ℝ)) / Real.Gamma (ch.m + 1) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hx _) hG1 hG_le
    _ = (x ^ ch.m / Real.Gamma (ch.m + 1)) * x ^ k := by rw [hpow]; ring

private lemma prod_rpow_eq_rpow_prod (m : ℝ) :
    ∀ (l : ℕ) (f : Fin l → ℝ), (∀ ι, 0 ≤ f ι) →
      (∏ ι : Fin l, f ι ^ m) = (∏ ι : Fin l, f ι) ^ m
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      prod_rpow_eq_rpow_prod m k (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    exact (Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ)).symm

private lemma typeIWeight_zero_mul_prod_eq_asym (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι : Fin l, 0 < P ι)
    {R : ℝ} (hR : 0 < R) :
    ch.typeIWeight l 0 *
        (∏ ι : Fin l, (ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) ^ ch.m /
          Real.Gamma (ch.m + 1)) =
      ch.typeIOutageAsym l P R := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have hlt : (1 : ℝ) < (2 : ℝ) ^ R := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  have hGm : Real.Gamma ch.m ≠ 0 := (Real.Gamma_pos_of_pos ch.m_pos).ne'
  have hS : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
    Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  have h1S : 0 < 1 + ∑ ι : Fin l, ch.omegaWeight ι := by linarith
  have hw0 : ch.typeIWeight l 0 = ((1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m)⁻¹ := by
    simp only [typeIWeight_def, Pi.zero_apply, CharP.cast_eq_zero, Finset.sum_const_zero, add_zero,
      Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_zero,
      mul_one, Finset.prod_const_one]
    rw [div_mul_eq_div_div, div_self hGm, one_div]
  have hprod_x : (∏ ι : Fin l,
        (ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) ^ ch.m /
          Real.Gamma (ch.m + 1)) =
      ch.m ^ (ch.m * l) * (2 ^ R - 1) ^ (ch.m * l) /
        (Real.Gamma (ch.m + 1) ^ l * (∏ ι : Fin l, (1 - ch.rhoSq ι) ^ ch.m) *
          (∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    have hnum : (∏ ι : Fin l,
          (ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) ^ ch.m) =
        ch.m ^ (ch.m * l) * (2 ^ R - 1) ^ (ch.m * l) /
          ((∏ ι : Fin l, (1 - ch.rhoSq ι) ^ ch.m) *
            (∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)) := by
      have hfac : ∀ ι : Fin l,
          (ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) ^ ch.m =
            (ch.m ^ ch.m * (2 ^ R - 1) ^ ch.m) /
              ((1 - ch.rhoSq ι) ^ ch.m * (ch.omega ι ^ ch.m * P ι ^ ch.m)) := fun ι ↦ by
        have h1 : ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι)) =
            (ch.m * (2 ^ R - 1)) / ((1 - ch.rhoSq ι) * (ch.omega ι * P ι)) := by
          field_simp
        rw [h1, Real.div_rpow (mul_pos ch.m_pos h2R).le
          (mul_pos (ch.one_sub_rhoSq_pos ι) (mul_pos (ch.omega_pos ι) (hP ι))).le,
          Real.mul_rpow ch.m_pos.le h2R.le,
          Real.mul_rpow (ch.one_sub_rhoSq_pos ι).le (mul_pos (ch.omega_pos ι) (hP ι)).le,
          Real.mul_rpow (ch.omega_pos ι).le (hP ι).le]
      simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul ch.m_pos.le,
        ← Real.rpow_mul h2R.le]
    rw [hnum]
    ring
  have hcorr : ((1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m)⁻¹ *
      (∏ ι : Fin l, (1 - ch.rhoSq ι) ^ ch.m)⁻¹ = ch.corrFactor l := by
    have hprod_nonneg : 0 ≤ ∏ ι : Fin l, (1 - ch.rhoSq ι) :=
      Finset.prod_nonneg fun ι _ ↦ (ch.one_sub_rhoSq_pos ι).le
    have hmul_rpow : (1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m *
          (∏ ι : Fin l, (1 - ch.rhoSq ι)) ^ ch.m =
        ((1 + ∑ ι : Fin l, ch.omegaWeight ι) * ∏ ι : Fin l, (1 - ch.rhoSq ι)) ^ ch.m :=
      (@Real.mul_rpow _ _ ch.m h1S.le hprod_nonneg).symm
    rw [prod_rpow_eq_rpow_prod ch.m l (fun ι ↦ 1 - ch.rhoSq ι)
      (fun ι ↦ (ch.one_sub_rhoSq_pos ι).le), ← mul_inv, hmul_rpow, ← ch.corrDet_def l,
      ← Real.rpow_neg (ch.corrDet_pos l).le, ← ch.corrFactor_def l]
  rw [hw0, hprod_x, typeIOutageAsym_def]
  calc ((1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m)⁻¹ *
        (ch.m ^ (ch.m * l) * (2 ^ R - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m + 1) ^ l * (∏ ι : Fin l, (1 - ch.rhoSq ι) ^ ch.m) *
            (∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)))
      = ch.m ^ (ch.m * l) * (((1 + ∑ ι : Fin l, ch.omegaWeight ι) ^ ch.m)⁻¹ *
          (∏ ι : Fin l, (1 - ch.rhoSq ι) ^ ch.m)⁻¹) * (2 ^ R - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by ring
    _ = ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by
        rw [hcorr]

private lemma typeIOutage_bounds_of_pos (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι : Fin l, 0 < P ι)
    {R : ℝ} (hR : 0 < R)
    (hx_sum : (∑ ι : Fin l, ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) ≤ 1) :
    ch.typeIOutageAsym l P R *
        (∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) *
          (ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))))) ≤
      ch.typeIOutage l P R ∧
    ch.typeIOutage l P R ≤
      ch.typeIOutageAsym l P R *
        (1 + (∑ ι : Fin l, ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))) /
          ch.typeIWeight l 0) := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have hlt : (1 : ℝ) < (2 : ℝ) ^ R := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  let y : Fin l → ℝ := fun ι ↦ Real.sqrt ((2 ^ R - 1) / P ι)
  let x : Fin l → ℝ := fun ι ↦ ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))
  have hy_nonneg : ∀ ι : Fin l, 0 ≤ y ι := fun ι ↦ Real.sqrt_nonneg _
  have hx_pos : ∀ ι : Fin l, 0 < x ι := fun ι ↦
    div_pos (mul_pos ch.m_pos (div_pos h2R (hP ι)))
      (mul_pos (ch.omega_pos ι) (ch.one_sub_rhoSq_pos ι))
  have hx_le_sum : ∀ ι : Fin l, x ι ≤ ∑ j : Fin l, x j := fun ι ↦
    Finset.single_le_sum (fun j _ ↦ (hx_pos j).le) (Finset.mem_univ ι)
  have hx_le_one : ∀ ι : Fin l, x ι ≤ 1 := fun ι ↦ (hx_le_sum ι).trans hx_sum
  have hcdf_eq : ∀ n : Fin l → ℕ,
      ch.indepNakagamiJointCDF l n y = ∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι) (x ι) :=
    fun n ↦ Finset.prod_congr rfl fun ι _ ↦ by
      rw [ite_eq_left (hy_nonneg ι), Real.sq_sqrt (div_nonneg h2R.le (hP ι).le)]
  have hhas := ch.hasSum_jointCDF l y
  have hsplit := hhas.summable.tsum_eq_add_tsum_ite 0
  have hout : ch.typeIOutage l P R =
      ch.typeIWeight l 0 * ch.indepNakagamiJointCDF l 0 y +
        ∑' n : Fin l → ℕ, if n = 0 then 0 else
          ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y := by
    rw [ch.typeIOutage_eq_tsum l P R hP]
    exact hsplit
  let u : Fin l → ℝ := fun ι ↦ x ι ^ ch.m / Real.Gamma (ch.m + 1)
  have hu_pos : ∀ ι : Fin l, 0 < u ι := fun ι ↦
    div_pos (Real.rpow_pos_of_pos (hx_pos ι) ch.m)
      (Real.Gamma_pos_of_pos (by positivity [ch.m_pos]))
  have hasym_eq : ch.typeIWeight l 0 * (∏ ι : Fin l, u ι) = ch.typeIOutageAsym l P R :=
    ch.typeIWeight_zero_mul_prod_eq_asym l hP hR
  have hterm0_lower : ch.typeIOutageAsym l P R *
      (∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x ι)) ≤
      ch.typeIWeight l 0 * ch.indepNakagamiJointCDF l 0 y := by
    rw [← hasym_eq, mul_assoc, hcdf_eq 0]
    refine mul_le_mul_of_nonneg_left ?_ (ch.typeIWeight_nonneg l 0)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun ι _ ↦ mul_nonneg (hu_pos ι).le ?_) (fun ι _ ↦ ?_)
    · have hfrac : ch.m / (ch.m + 1) ≤ 1 :=
        (div_le_one (by positivity [ch.m_pos])).mpr (by linarith)
      nlinarith [hx_pos ι, hx_le_one ι]
    · simp only [Pi.zero_apply, CharP.cast_eq_zero, add_zero]
      have hlow := rpow_div_Gamma_add_one_sub_le_regularizedGamma ch.m_pos (hx_pos ι).le
      have hrew : u ι * (1 - (ch.m / (ch.m + 1)) * x ι) =
          x ι ^ ch.m / Real.Gamma (ch.m + 1) -
            x ι ^ (ch.m + 1) / ((ch.m + 1) * Real.Gamma ch.m) := by
        have hGm : Real.Gamma ch.m ≠ 0 := (Real.Gamma_pos_of_pos ch.m_pos).ne'
        have hm1 : ch.m + 1 ≠ 0 := by linarith [ch.m_pos]
        simp only [u]
        rw [Real.rpow_add_one (hx_pos ι).ne', Real.Gamma_add_one ch.m_pos.ne']
        field_simp [ch.m_pos.ne', hGm, hm1]
      rw [hrew]
      exact hlow
  have hterm0_upper : ch.typeIWeight l 0 * ch.indepNakagamiJointCDF l 0 y ≤
      ch.typeIOutageAsym l P R := by
    rw [← hasym_eq, hcdf_eq 0]
    refine mul_le_mul_of_nonneg_left ?_ (ch.typeIWeight_nonneg l 0)
    refine Finset.prod_le_prod₀ (fun ι _ ↦ TauCeti.regularizedGamma_nonneg _ _) (fun ι _ ↦ ?_)
    simp only [Pi.zero_apply, CharP.cast_eq_zero, add_zero]
    exact regularizedGamma_le_rpow_div_Gamma_add_one ch.m_pos (hx_pos ι).le
  have htail_nonneg : 0 ≤ ∑' n : Fin l → ℕ, if n = 0 then 0 else
      ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y := by
    refine tsum_nonneg fun n ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_nonneg l n y)
  have htail_upper : (∑' n : Fin l → ℕ, if n = 0 then 0 else
        ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y) ≤
      ch.typeIOutageAsym l P R * ((∑ ι : Fin l, x ι) / ch.typeIWeight l 0) := by
    have hterm_le : ∀ n : Fin l → ℕ,
        (if n = 0 then 0 else ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y) ≤
          ((∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι)) * ch.typeIWeight l n := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun ι _ ↦ (hu_pos ι).le)
          (Finset.sum_nonneg fun ι _ ↦ (hx_pos ι).le)) (ch.typeIWeight_nonneg l 0)
      · rw [ite_eq_right hn, hcdf_eq n]
        have hprod_le : (∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι) (x ι)) ≤
            (∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι) := by
          have h1 : (∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι) (x ι)) ≤
              (∏ ι : Fin l, u ι) * (∏ ι : Fin l, x ι ^ n ι) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_le_prod₀ (fun ι _ ↦ TauCeti.regularizedGamma_nonneg _ _)
              (fun ι _ ↦ ch.regularizedGamma_add_nat_le (n ι) (hx_pos ι).le)
          have h2 : (∏ ι : Fin l, x ι ^ n ι) ≤ ∑ ι : Fin l, x ι := by
            have hsum_pos : 1 ≤ ∑ ι : Fin l, n ι := by
              obtain ⟨ι₀, hι₀⟩ := Function.ne_iff.mp hn
              exact Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hι₀ (Nat.eq_zero_of_le_zero
                (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ι₀))))
            calc (∏ ι : Fin l, x ι ^ n ι)
                ≤ ∏ ι : Fin l, (∑ j : Fin l, x j) ^ n ι :=
                  Finset.prod_le_prod₀ (fun ι _ ↦ pow_nonneg (hx_pos ι).le _)
                    (fun ι _ ↦ pow_le_pow_left₀ (hx_pos ι).le (hx_le_sum ι) _)
              _ = (∑ j : Fin l, x j) ^ (∑ ι : Fin l, n ι) :=
                  Finset.prod_pow_eq_pow_sum Finset.univ n (∑ j : Fin l, x j)
              _ ≤ (∑ j : Fin l, x j) ^ 1 :=
                  pow_le_pow_of_le_one (Finset.sum_nonneg fun ι _ ↦ (hx_pos ι).le) hx_sum hsum_pos
              _ = ∑ ι : Fin l, x ι := pow_one _
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun ι _ ↦ (hu_pos ι).le))
        calc ch.typeIWeight l n * (∏ ι : Fin l, TauCeti.regularizedGamma (ch.m + n ι) (x ι))
            ≤ ch.typeIWeight l n * ((∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι)) :=
              mul_le_mul_of_nonneg_left hprod_le (ch.typeIWeight_nonneg l n)
          _ = ((∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι)) * ch.typeIWeight l n := by ring
    have hite_sum : Summable (fun n : Fin l → ℕ ↦
        if n = 0 then 0 else ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hhas.summable
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_nonneg l n y)
      · split_ifs
        · exact mul_nonneg (ch.typeIWeight_nonneg l n) (ch.indepNakagamiJointCDF_nonneg l n y)
        · exact le_rfl
    have hw0_pos : 0 < ch.typeIWeight l 0 := by
      have hS : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
        Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
      have h1S : 0 < 1 + ∑ ι : Fin l, ch.omegaWeight ι := by linarith
      simp only [typeIWeight_def, Pi.zero_apply, CharP.cast_eq_zero, Finset.sum_const_zero,
        add_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
        div_self, pow_zero, mul_one, Finset.prod_const_one]
      exact div_pos (Real.Gamma_pos_of_pos ch.m_pos)
        (mul_pos (Real.Gamma_pos_of_pos ch.m_pos) (Real.rpow_pos_of_pos h1S _))
    calc (∑' n : Fin l → ℕ, if n = 0 then 0 else
            ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y)
        ≤ ∑' n : Fin l → ℕ, ((∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι)) * ch.typeIWeight l n :=
          Summable.tsum_le_tsum hterm_le hite_sum ((ch.summable_typeIWeight l).mul_left _)
      _ = ((∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι)) * ∑' n : Fin l → ℕ, ch.typeIWeight l n :=
          tsum_mul_left
      _ = (∏ ι : Fin l, u ι) * (∑ ι : Fin l, x ι) := by rw [ch.tsum_typeIWeight l, mul_one]
      _ = (ch.typeIWeight l 0 * (∏ ι : Fin l, u ι)) *
            ((∑ ι : Fin l, x ι) / ch.typeIWeight l 0) := by
          field_simp [hw0_pos.ne']
      _ = ch.typeIOutageAsym l P R * ((∑ ι : Fin l, x ι) / ch.typeIWeight l 0) := by rw [hasym_eq]
  rw [hout]
  refine ⟨by linarith, ?_⟩
  calc ch.typeIWeight l 0 * ch.indepNakagamiJointCDF l 0 y +
        ∑' n : Fin l → ℕ, (if n = 0 then 0 else
          ch.typeIWeight l n * ch.indepNakagamiJointCDF l n y)
      ≤ ch.typeIOutageAsym l P R +
          ch.typeIOutageAsym l P R * ((∑ ι : Fin l, x ι) / ch.typeIWeight l 0) :=
        add_le_add hterm0_upper htail_upper
    _ = ch.typeIOutageAsym l P R *
          (1 + (∑ ι : Fin l, x ι) / ch.typeIWeight l 0) := by ring

/-- High-SNR ratio convergence of the Type I HARQ outage probability to `typeIOutageAsym`
(Theorem 1, Eq. (9)). -/
theorem tendsto_typeIOutage_div_typeIOutageAsym (l : ℕ) (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun P : Fin l → ℝ ↦ ch.typeIOutage l P R / ch.typeIOutageAsym l P R)
      (Filter.pi fun _ ↦ Filter.atTop) (nhds 1) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  let x : (Fin l → ℝ) → Fin l → ℝ :=
    fun P ι ↦ ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))
  have hx_tendsto : ∀ ι : Fin l, Filter.Tendsto (fun P ↦ x P ι) F (nhds 0) := by
    intro ι
    have hP_top : Filter.Tendsto (fun P : Fin l → ℝ ↦ P ι) F Filter.atTop :=
      Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι
    have hinv : Filter.Tendsto (fun P : Fin l → ℝ ↦ (2 ^ R - 1) / P ι) F (nhds 0) :=
      tendsto_const_nhds.div_atTop hP_top
    simpa [x] using (hinv.const_mul ch.m).div_const (ch.omega ι * (1 - ch.rhoSq ι))
  have hSx_tendsto : Filter.Tendsto (fun P ↦ ∑ ι : Fin l, x P ι) F (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun ι _ ↦ hx_tendsto ι
  have hlower_tendsto : Filter.Tendsto
      (fun P ↦ ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι)) F (nhds 1) := by
    have hfac : ∀ ι : Fin l,
        Filter.Tendsto (fun P ↦ 1 - (ch.m / (ch.m + 1)) * x P ι) F (nhds 1) := by
      intro ι
      simpa using tendsto_const_nhds.sub ((hx_tendsto ι).const_mul (ch.m / (ch.m + 1)))
    simpa using tendsto_finsetProd Finset.univ fun ι _ ↦ hfac ι
  have hupper_tendsto : Filter.Tendsto
      (fun P ↦ 1 + (∑ ι : Fin l, x P ι) / ch.typeIWeight l 0) F (nhds 1) := by
    simpa using tendsto_const_nhds.add (hSx_tendsto.div_const (ch.typeIWeight l 0))
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  have hSx_le : ∀ᶠ P in F, (∑ ι : Fin l, x P ι) ≤ 1 :=
    hSx_tendsto.eventually (Iic_mem_nhds zero_lt_one)
  have hasym_pos : ∀ P : Fin l → ℝ, (∀ ι : Fin l, 0 < P ι) → 0 < ch.typeIOutageAsym l P R := by
    intro P hP
    have h2R : 0 < (2 : ℝ) ^ R - 1 := by
      have hlt : (1 : ℝ) < (2 : ℝ) ^ R := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
      linarith
    rw [typeIOutageAsym_def]
    refine div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ch.m_pos _) (ch.corrFactor_pos l))
      (Real.rpow_pos_of_pos h2R _)) (mul_pos (pow_pos (Real.Gamma_pos_of_pos
      (by positivity [ch.m_pos])) l) (Finset.prod_pos fun ι _ ↦
        mul_pos (Real.rpow_pos_of_pos (ch.omega_pos ι) _) (Real.rpow_pos_of_pos (hP ι) _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [hP_pos, hSx_le] with P hP hSx
    exact (le_div_iff₀' (hasym_pos P hP)).mpr (ch.typeIOutage_bounds_of_pos l hP hR hSx).1
  · filter_upwards [hP_pos, hSx_le] with P hP hSx
    exact (div_le_iff₀' (hasym_pos P hP)).mpr (ch.typeIOutage_bounds_of_pos l hP hR hSx).2

/-- High-SNR little-$o$ error estimate between `typeIOutage` and `typeIOutageAsym`
(Theorem 1, Eq. (9)). -/
theorem isLittleO_typeIOutage_sub_typeIOutageAsym (l : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (fun P : Fin l → ℝ ↦ ch.typeIOutage l P R - ch.typeIOutageAsym l P R)
      =o[Filter.pi fun _ ↦ Filter.atTop] fun P ↦ ∏ ι : Fin l, P ι ^ (-ch.m) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hzero : ∀ᶠ P in F, ch.typeIOutage l P 0 - ch.typeIOutageAsym l P 0 = 0 := by
      filter_upwards [hP_pos] with P hP
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · have hout1 : ch.typeIOutage 0 P 0 = 1 := by
          rw [typeIOutage_def]
          have huniv : {z : Fin 0 → ℝ | ∀ ι : Fin 0, mutualInfo (P ι) (z ι) < 0} = Set.univ := by
            ext z
            simp
          rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
        have hasym1 : ch.typeIOutageAsym 0 P 0 = 1 := by
          simp [typeIOutageAsym_def]
        rw [hout1, hasym1, sub_self]
      · have hout0 : ch.typeIOutage l P 0 = 0 := by
          rw [ch.typeIOutage_eq_jointCDF l P 0 hP, ch.jointCDF_eq_measureReal_lt]
          have hnull : (ch.jointMeasure l) {z : Fin l → ℝ |
              ∀ ι : Fin l, z ι < Real.sqrt ((2 ^ (0 : ℝ) - 1) / P ι)} = 0 := by
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [ch.ae_pos_jointMeasure l] with z hz hmem
            have h0 := hmem ⟨0, hl⟩
            simp only [Real.rpow_zero, sub_self, zero_div, Real.sqrt_zero] at h0
            linarith [hz ⟨0, hl⟩]
          rw [measureReal_def, hnull, ENNReal.toReal_zero]
        have hasym0 : ch.typeIOutageAsym l P 0 = 0 := by
          have hml : ch.m * (l : ℝ) ≠ 0 := by positivity [ch.m_pos]
          simp [typeIOutageAsym_def, Real.zero_rpow hml]
        rw [hout0, hasym0, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hzero] with P hP0
    rw [hP0, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  · let K : ℝ := ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
      (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m)
    have h2R : 0 < (2 : ℝ) ^ R - 1 := by
      have hlt : (1 : ℝ) < (2 : ℝ) ^ R := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR_pos
      linarith
    have hK_pos : 0 < K :=
      div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ch.m_pos _) (ch.corrFactor_pos l))
        (Real.rpow_pos_of_pos h2R _)) (mul_pos (pow_pos (Real.Gamma_pos_of_pos
        (by positivity [ch.m_pos])) l) (Finset.prod_pos fun ι _ ↦
          Real.rpow_pos_of_pos (ch.omega_pos ι) _))
    let x : (Fin l → ℝ) → Fin l → ℝ :=
      fun P ι ↦ ch.m * ((2 ^ R - 1) / P ι) / (ch.omega ι * (1 - ch.rhoSq ι))
    have hx_tendsto : ∀ ι : Fin l, Filter.Tendsto (fun P ↦ x P ι) F (nhds 0) := fun ι ↦ by
      have hP_top : Filter.Tendsto (fun P : Fin l → ℝ ↦ P ι) F Filter.atTop :=
        Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι
      simpa [x] using ((tendsto_const_nhds.div_atTop hP_top).const_mul ch.m).div_const
        (ch.omega ι * (1 - ch.rhoSq ι))
    have hSx_tendsto : Filter.Tendsto (fun P ↦ ∑ ι : Fin l, x P ι) F (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun ι _ ↦ hx_tendsto ι
    let eps : (Fin l → ℝ) → ℝ := fun P ↦
      K * max (1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι))
        ((∑ ι : Fin l, x P ι) / ch.typeIWeight l 0)
    have heps_tendsto : Filter.Tendsto eps F (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun P ↦ 1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι)) F (nhds 0) := by
        have hfac : ∀ ι : Fin l,
            Filter.Tendsto (fun P ↦ 1 - (ch.m / (ch.m + 1)) * x P ι) F (nhds 1) := fun ι ↦ by
          simpa using tendsto_const_nhds.sub ((hx_tendsto ι).const_mul (ch.m / (ch.m + 1)))
        have hprod : Filter.Tendsto
            (fun P ↦ ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι)) F (nhds 1) := by
          simpa using tendsto_finsetProd Finset.univ fun ι _ ↦ hfac ι
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
      have h2 : Filter.Tendsto
          (fun P ↦ (∑ ι : Fin l, x P ι) / ch.typeIWeight l 0) F (nhds 0) := by
        simpa using hSx_tendsto.div_const (ch.typeIWeight l 0)
      simpa [eps] using (h1.max h2).const_mul K
    have hSx_le : ∀ᶠ P in F, (∑ ι : Fin l, x P ι) ≤ 1 :=
      hSx_tendsto.eventually (Iic_mem_nhds zero_lt_one)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have heps_le : ∀ᶠ P in F, eps P ≤ c := heps_tendsto.eventually (Iic_mem_nhds hc)
    filter_upwards [hP_pos, hSx_le, heps_le] with P hP hSx heps
    have hasym_fac : ch.typeIOutageAsym l P R = K * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
      rw [typeIOutageAsym_def]
      have hprod_eq : (∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) =
          (∏ ι : Fin l, ch.omega ι ^ ch.m) * (∏ ι : Fin l, P ι ^ (-ch.m))⁻¹ := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        congr 1
        refine Finset.prod_congr rfl fun ι _ ↦ ?_
        rw [Real.rpow_neg (hP ι).le, inv_inv]
      rw [hprod_eq]
      have hPneg_ne : (∏ ι : Fin l, P ι ^ (-ch.m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).ne'
      simp only [K]
      field_simp [hPneg_ne]
    have hasym_pos : 0 < ch.typeIOutageAsym l P R := by
      rw [hasym_fac]
      exact mul_pos hK_pos (Finset.prod_pos fun ι _ ↦ Real.rpow_pos_of_pos (hP ι) _)
    obtain ⟨hlow, hupp⟩ := ch.typeIOutage_bounds_of_pos l hP hR_pos hSx
    have habs : |ch.typeIOutage l P R - ch.typeIOutageAsym l P R| ≤
        eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
      have h1 : -(ch.typeIOutageAsym l P R *
          (1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι))) ≤
          ch.typeIOutage l P R - ch.typeIOutageAsym l P R := by
        linarith
      have h2 : ch.typeIOutage l P R - ch.typeIOutageAsym l P R ≤
          ch.typeIOutageAsym l P R * ((∑ ι : Fin l, x P ι) / ch.typeIWeight l 0) := by
        linarith
      have hmax1 : ch.typeIOutageAsym l P R *
          (1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι)) ≤
          eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
        rw [hasym_fac]
        calc K * (∏ ι : Fin l, P ι ^ (-ch.m)) *
              (1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι))
            = (K * (1 - ∏ ι : Fin l, (1 - (ch.m / (ch.m + 1)) * x P ι))) *
                (∏ ι : Fin l, P ι ^ (-ch.m)) := by ring
          _ ≤ eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le)
                (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le)
      have hmax2 : ch.typeIOutageAsym l P R * ((∑ ι : Fin l, x P ι) / ch.typeIWeight l 0) ≤
          eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
        rw [hasym_fac]
        calc K * (∏ ι : Fin l, P ι ^ (-ch.m)) * ((∑ ι : Fin l, x P ι) / ch.typeIWeight l 0)
            = (K * ((∑ ι : Fin l, x P ι) / ch.typeIWeight l 0)) *
                (∏ ι : Fin l, P ι ^ (-ch.m)) := by ring
          _ ≤ eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hK_pos.le)
                (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le)]
    exact habs.trans (mul_le_mul_of_nonneg_right heps
      (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le))

end TypeIOutage

end NakagamiChannel

end Papers.arxiv_2209_14768

end
