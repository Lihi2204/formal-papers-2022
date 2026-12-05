module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2208_10578.Dartboard
public import Papers.arxiv_2208_10578.Integrals
public import Papers.arxiv_2208_10578.PCSA
public import Papers.arxiv_2208_10578.PCSAMoments
public import Papers.arxiv_2208_10578.ScaleInvariance

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Scale-Invariance Counterexample and Shifted-Offset Repair for PCSA (`arXiv:2208.10578`, §5)

This module complements `Papers.arxiv_2208_10578.PCSA` on Theorem 4 (`thm:pcsa-tGRA`,
`main.tex:996-1008`) of Seth Pettie and Dingyu Wang, *Simpler and Better Cardinality Estimators
for HyperLogLog and PCSA* (`arXiv:2208.10578`):

- `pcsa_fixed_offset_not_scaleInvariant`: proves that for every `m > 0`, the deterministic
  uniform-offset PCSA estimator `pcsaFixedEstimator m (2 * m)` is NOT strictly scale-invariant over
  all `λ > 0` (at `λ = 2^{1/(2m)}`, `A[1]` avoids the base-4 Cantor gap `(1/3, 1)` while
  `2 * A[λ]` hits `(1/2, 2/3)` with strictly positive probability).
- `thm_pcsa_shifted_tGRA`: proves that adding a single shared random shift `U ~ Unif[0, 1 / m)`
  (`R_i = U + i / m`) restores strict continuous scale-invariance for ALL `m > 0`, `λ > 0`, and
  `τ > 0`, while preserving asymptotic unbiasedness and limiting normalized relative variance
  `pcsaLimVar τ`.

## Main results

- `pcsa_fixed_offset_not_scaleInvariant`: counterexample showing deterministic uniform offsets
  break continuous scale-invariance for every `m > 0`.
- `thm_pcsa_shifted_tGRA`: repaired Theorem 4 with shared random shift `U ~ Unif[0, 1 / m)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Randomly-shifted uniform-offset PCSA definitions -/

/-- Pushing forward a measure along a fixed measurable map `f` is measurable on `Measure α`. -/
private lemma measurable_measure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) :
    Measurable (fun N : Measure α ↦ N.map f) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Measure.map_apply hf hs] using Measure.measurable_coe (hf hs)

/-- Joint probability space for randomly-shifted uniform offsets `R_i = U + i / m` with shared
shift `U ~ Unif[0, 1 / m)` independent of the Poisson dartboard `N ~ dartboardLaw λ`. -/
@[expose] noncomputable def pcsaShiftedMeasure (m : ℕ) (lam : ℝ) :
    Measure (ℝ × Measure (ℝ × ℝ)) :=
  (ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)).prod (dartboardLaw lam)

/-- `pcsaShiftedMeasure m lam` is a probability measure whenever `0 < m`. -/
theorem isProbabilityMeasure_pcsaShiftedMeasure {m : ℕ} (hm : 0 < m) (lam : ℝ) :
    IsProbabilityMeasure (pcsaShiftedMeasure m lam) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : IsProbabilityMeasure (ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)) :=
    ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩
  unfold pcsaShiftedMeasure
  infer_instance

/-- Total PCSA `τ`-GRA under randomly-shifted uniform offsets `R_i = U + i / m`. -/
@[expose] noncomputable def pcsaShiftedTotalGRA (m : ℕ) (τ : ℝ)
    (ω : ℝ × Measure (ℝ × ℝ)) : ℝ :=
  ∑ i : Fin m, pcsaSubsketchGRA m i (ω.1 + (i : ℝ) / m) τ ω.2

/-- PCSA `τ`-GRA estimator under randomly-shifted uniform offsets `R_i = U + i / m`. -/
@[expose] noncomputable def pcsaShiftedEstimator (m : ℕ) (τ : ℝ)
    (ω : ℝ × Measure (ℝ × ℝ)) : ℝ :=
  (m : ℝ) * pcsaBiasConst τ * ((m : ℝ)⁻¹ * pcsaShiftedTotalGRA m τ ω) ^ (-τ⁻¹)

/-! ### Public counterexample: deterministic uniform offsets fail continuous scale-invariance -/

/-- Counterexample for `thm:pcsa-tGRA` (`main.tex:996-1008`): for every `m > 0`, the deterministic
uniform-offset PCSA estimator `pcsaFixedEstimator m (2 * m)` is NOT strictly scale-invariant over
all `λ > 0` (the base-4 Cantor gap `(1/3, 1)` separates `A[1]` from `2 * A[2^{1/(2m)}]`). -/
theorem pcsa_fixed_offset_not_scaleInvariant {m : ℕ} (hm : 0 < m) :
    ¬ IsScaleInvariant dartboardLaw (fun _ ↦ pcsaFixedEstimator m (2 * (m : ℝ))) := by
  intro hinv
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let τ : ℝ := 2 * (m : ℝ)
  have hτ : 0 < τ := by positivity
  let lam : ℝ := (2 : ℝ) ^ ((2 * (m : ℝ))⁻¹)
  have hlam : 0 < lam := Real.rpow_pos_of_pos two_pos _
  have hlamτ : lam ^ τ = 2 := by
    simp only [lam, τ]
    rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  let cell : ℤ → Set (ℝ × ℝ) := fun n ↦
    dartboardCell m ((finProdIntEquiv hm).symm n).1
      ((((finProdIntEquiv hm).symm n).1 : ℝ) / m) ((finProdIntEquiv hm).symm n).2
  have hcell_meas : ∀ n : ℤ, MeasurableSet (cell n) := fun n ↦
    measurableSet_dartboardCell _ _ _ _
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := fun n₁ n₂ hne ↦ by
    have hne' : (finProdIntEquiv hm).symm n₁ ≠ (finProdIntEquiv hm).symm n₂ :=
      fun h ↦ hne ((finProdIntEquiv hm).symm.injective h)
    exact pairwise_disjoint_dartboardCell m (fun i ↦ (i : ℝ) / m) hne'
  have hcell_free : ∀ (lam' : ℝ), 0 < lam' → ∀ n : ℤ,
      (dartboardLaw lam').real {N : Measure (ℝ × ℝ) | N (cell n) = 0} =
        Real.exp (-(lam' * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / m)))) := by
    intro lam' hlam' n
    simp only [cell]
    rw [dartboardLaw_cell_free_prob hlam']
    have hdiv := finProdIntEquiv_div hm ((finProdIntEquiv hm).symm n)
    rw [Equiv.apply_symm_apply] at hdiv
    congr 2; congr 1; congr 1; linarith
  -- Cell-weight rewrite: `2 ^ (-(j + i / m) * (2m)) = 4 ^ (-(j * m + i))`
  have hweight_eq : ∀ (p : Fin m × ℤ),
      (2 : ℝ) ^ (-((p.2 : ℝ) + (p.1 : ℝ) / m) * τ) =
        (4 : ℝ) ^ (-((finProdIntEquiv hm p : ℤ) : ℝ)) := by
    intro ⟨i, j⟩
    have hdiv := finProdIntEquiv_div hm (i, j)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul zero_le_two]
    congr 1; simp only [τ]
    have := congrArg (· * (2 * (m : ℝ))) hdiv
    field_simp [hmR.ne'] at this ⊢; linarith
  -- Rewrite `pcsaFixedTotalGRA m τ N` as `∑' n : ℤ, 1{N(cell n) = 0} * 4 ^ (-n)` when summable
  have htot_eq : ∀ N : Measure (ℝ × ℝ),
      (∀ i : Fin m, Summable fun j : ℤ ↦
        if N (dartboardCell m i ((i : ℝ) / m) j) = 0
        then (2 : ℝ) ^ (-((j : ℝ) + (i : ℝ) / m) * τ) else 0) →
      Summable (fun n : ℤ ↦ if N (cell n) = 0 then (4 : ℝ) ^ (-(n : ℝ)) else 0) ∧
      pcsaFixedTotalGRA m τ N =
        ∑' n : ℤ, if N (cell n) = 0 then (4 : ℝ) ^ (-(n : ℝ)) else 0 := by
    intro N hsum_i
    let g : ℤ → ℝ := fun n ↦ if N (cell n) = 0 then (4 : ℝ) ^ (-(n : ℝ)) else 0
    have hterm_eq : ∀ p : Fin m × ℤ,
        (if N (dartboardCell m p.1 ((p.1 : ℝ) / m) p.2) = 0
          then (2 : ℝ) ^ (-((p.2 : ℝ) + (p.1 : ℝ) / m) * τ) else 0) =
        g (finProdIntEquiv hm p) := by
      intro ⟨i, j⟩
      simp only [g, cell, Equiv.symm_apply_apply]
      split_ifs
      · exact hweight_eq (i, j)
      · rfl
    have hcol_sum : ∀ i : Fin m, Summable (fun j : ℤ ↦ g (finProdIntEquiv hm (i, j))) := fun i ↦
      (hsum_i i).congr fun j ↦ hterm_eq (i, j)
    have hprod_sum : Summable (fun p : Fin m × ℤ ↦ g (finProdIntEquiv hm p)) := by
      rw [summable_prod_of_nonneg (fun p ↦ by
        simp only [g]; split_ifs
        · exact (Real.rpow_pos_of_pos (by norm_num) _).le
        · exact le_rfl)]
      exact ⟨hcol_sum, (hasSum_fintype _).summable⟩
    have hg_sum : Summable g := (finProdIntEquiv hm).summable_iff.mp hprod_sum
    refine ⟨hg_sum, ?_⟩
    rw [← (finProdIntEquiv hm).tsum_eq g, hprod_sum.tsum_prod' hcol_sum, tsum_fintype,
      pcsaFixedTotalGRA_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pcsaSubsketchGRA_eq_tsum]
    exact tsum_congr fun j ↦ hterm_eq (i, j)
  -- Base-4 geometric tail sums: `∑_{n ≥ 1} 4 ^ (-n) = 1 / 3` and `∑_{n ≥ 4} 4 ^ (-n) = 1 / 192`
  have h4pow_nat : ∀ k : ℕ, (4 : ℝ) ^ (-(k : ℝ)) = ((4⁻¹ : ℝ)) ^ k := fun k ↦ by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hgeom4 : Summable (fun k : ℕ ↦ (4 : ℝ) ^ (-(k : ℝ))) := by
    simp_rw [h4pow_nat]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail1 : ∑' k : ℕ, (4 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = 1 / 3 := by
    have h : (fun k : ℕ ↦ (4 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) = fun k ↦ 4⁻¹ * ((4⁻¹ : ℝ)) ^ k := by
      ext k; rw [h4pow_nat, pow_succ']
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htail4 : ∑' k : ℕ, (4 : ℝ) ^ (-((k + 4 : ℕ) : ℝ)) = 1 / 192 := by
    have h : (fun k : ℕ ↦ (4 : ℝ) ^ (-((k + 4 : ℕ) : ℝ))) =
        fun k ↦ (4⁻¹ : ℝ) ^ 4 * ((4⁻¹ : ℝ)) ^ k := by
      ext k; rw [h4pow_nat, pow_add, mul_comm]
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let cEst : ℝ := (m : ℝ) * pcsaBiasConst τ * ((m : ℝ)⁻¹) ^ (-τ⁻¹)
  have hcEst_pos : 0 < cEst :=
    mul_pos (mul_pos hmR (pcsaBiasConst_pos hτ)) (Real.rpow_pos_of_pos (inv_pos.mpr hmR) _)
  have hest_formula : ∀ N : Measure (ℝ × ℝ),
      pcsaFixedEstimator m τ N = cEst * (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) :=
    fun N ↦ pcsaFixedEstimator_eq_const_mul hm τ N
  let I : Set ℝ := Ioo (cEst * (2 / 3 : ℝ) ^ (-τ⁻¹)) (cEst * (1 / 2 : ℝ) ^ (-τ⁻¹))
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  -- Step 1: Under `dartboardLaw 1`, `pcsaFixedEstimator m τ N ∉ I` a.s., so prob = 0
  have hprob1_zero : dartboardLaw 1 (pcsaFixedEstimator m τ ⁻¹' I) = 0 := by
    have hae_sum1 : ∀ᵐ N ∂(dartboardLaw 1), ∀ i : Fin m,
        Summable fun j : ℤ ↦ if N (dartboardCell m i ((i : ℝ) / m) j) = 0
          then (2 : ℝ) ^ (-((j : ℝ) + (i : ℝ) / m) * τ) else 0 :=
      ae_all_iff.mpr fun i ↦ (ae_summable_and_integral_pcsaSubsketchGRA i _ one_pos hτ).1
    have hae_not : ∀ᵐ N ∂(dartboardLaw 1), pcsaFixedEstimator m τ N ∉ I := by
      filter_upwards [hae_sum1] with N hsum_i hmem
      obtain ⟨hsum_g, hA_eq⟩ := htot_eq N hsum_i
      have hA_pos : 0 < pcsaFixedTotalGRA m τ N := by
        by_contra hle
        have h0 : pcsaFixedTotalGRA m τ N = 0 :=
          le_antisymm (not_lt.mp hle)
            (Finset.sum_nonneg fun i _ ↦ pcsaSubsketchGRA_nonneg m i _ τ N)
        rw [hest_formula, h0, Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hτ.ne')), mul_zero]
          at hmem
        have hlo : 0 < cEst * (2 / 3 : ℝ) ^ (-τ⁻¹) :=
          mul_pos hcEst_pos (Real.rpow_pos_of_pos (by norm_num) _)
        linarith [hmem.1]
      rw [hest_formula] at hmem
      have hlt_hi : (1 / 2 : ℝ) < pcsaFixedTotalGRA m τ N := by
        have h1 : (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) < (1 / 2 : ℝ) ^ (-τ⁻¹) :=
          lt_of_mul_lt_mul_left hmem.2 hcEst_pos.le
        by_contra hle
        have hge : (1 / 2 : ℝ) ^ (-τ⁻¹) ≤ (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) :=
          Real.rpow_le_rpow_of_nonpos hA_pos (not_lt.mp hle) (neg_nonpos.mpr (inv_nonneg.mpr hτ.le))
        linarith
      have hlt_lo : pcsaFixedTotalGRA m τ N < 2 / 3 := by
        have h1 : (2 / 3 : ℝ) ^ (-τ⁻¹) < (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) :=
          lt_of_mul_lt_mul_left hmem.1 hcEst_pos.le
        by_contra hge
        have hle : (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) ≤ (2 / 3 : ℝ) ^ (-τ⁻¹) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (not_lt.mp hge)
            (neg_nonpos.mpr (inv_nonneg.mpr hτ.le))
        linarith
      by_cases hex : ∃ n : ℤ, n ≤ 0 ∧ N (cell n) = 0
      · obtain ⟨n0, hn0, h0⟩ := hex
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (-(n0 : ℝ)) := by
          calc (1 : ℝ) = (4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 4).symm
            _ ≤ (4 : ℝ) ^ (-(n0 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by exact_mod_cast (neg_nonneg.mpr hn0))
        have hle := hsum_g.le_tsum n0 fun n _ ↦ by
          split_ifs
          · exact (Real.rpow_pos_of_pos (by norm_num) _).le
          · exact le_rfl
        simp only [h0, ↓reduceIte] at hle
        rw [← hA_eq] at hle
        linarith
      · push Not at hex
        have hle_tail : pcsaFixedTotalGRA m τ N ≤ 1 / 3 := by
          rw [hA_eq, ← htail1]
          let hpos : ℤ → ℝ := fun n ↦ if 1 ≤ n then (4 : ℝ) ^ (-(n : ℝ)) else 0
          have hhpos_sum : Summable hpos := by
            rw [summable_int_iff_summable_nat_and_neg]
            constructor
            · refine Summable.of_nonneg_of_le (fun k ↦ by
                simp only [hpos]; split_ifs
                · exact (Real.rpow_pos_of_pos (by norm_num) _).le
                · exact le_rfl) (fun k ↦ by
                simp only [hpos, Int.cast_natCast]; split_ifs
                · exact le_rfl
                · exact (Real.rpow_pos_of_pos (by norm_num) _).le) hgeom4
            · refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
              have hnot : ¬ (1 : ℤ) ≤ -(k : ℤ) := by omega
              simp [hpos, hnot]
          have htsum_eq : ∑' n : ℤ, hpos n = ∑' k : ℕ, (4 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
            refine tsum_eq_tsum_of_ne_zero_bij
              (fun k : Function.support (fun k : ℕ ↦ (4 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ↦
                ((k.1 + 1 : ℕ) : ℤ))
              (fun a b hab ↦ Subtype.ext (by dsimp only at hab; omega)) ?_ ?_
            · intro n hn
              simp only [Function.mem_support, hpos] at hn
              have hn1 : 1 ≤ n := by by_contra h; simp [h] at hn
              refine ⟨⟨Int.toNat (n - 1), ?_⟩, by dsimp only; omega⟩
              simp only [Function.mem_support]
              exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
            · intro k
              simp [hpos]
          rw [← htsum_eq]
          refine hsum_g.tsum_le_tsum (fun n ↦ ?_) hhpos_sum
          by_cases hn1 : 1 ≤ n
          · simp only [hpos, hn1, ↓reduceIte]; split_ifs
            · exact le_rfl
            · exact (Real.rpow_pos_of_pos (by norm_num) _).le
          · have hle0 : n ≤ 0 := by omega
            simp [hpos, hn1, hex n hle0]
        linarith
    have h0 := ae_iff.mp hae_not
    convert h0 using 2
    ext N; simp
  -- Step 2: Under `dartboardLaw lam`, `pcsaFixedEstimator m τ N / lam ∈ I` has positive probability
  have hprob_lam_pos : 0 < dartboardLaw lam ((fun N ↦ pcsaFixedEstimator m τ N / lam) ⁻¹' I) := by
    let p : ℕ → ℝ := fun k ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / m)))
    have hp_sum : Summable p := by
      let c_exp : ℝ := lam * (m : ℝ)⁻¹ * (Real.log 2 / m)
      have hc_pos : 0 < c_exp := by positivity
      have hr_lt : Real.exp (-c_exp) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)
      refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
        (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h2ge : (k : ℝ) * (Real.log 2 / m) ≤ (2 : ℝ) ^ ((k : ℝ) / m) := by
        rw [Real.rpow_def_of_pos two_pos]
        have h1 := Real.add_one_le_exp (Real.log 2 * ((k : ℝ) / m))
        linarith [show Real.log 2 * ((k : ℝ) / m) = (k : ℝ) * (Real.log 2 / m) by ring]
      have hmul := mul_le_mul_of_nonneg_left h2ge (by positivity : 0 ≤ lam * (m : ℝ)⁻¹)
      simp only [c_exp]; linarith
    have htail_zero : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, p (k + K)) atTop (𝓝 0) := by
      have h1 := hp_sum.hasSum.tendsto_sum_nat
      have hsub := h1.const_sub (∑' k : ℕ, p k)
      rw [sub_self] at hsub
      refine hsub.congr fun K ↦ ?_
      have hsplit := hp_sum.sum_add_tsum_nat_add K
      linarith
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_zero (1 / 2) (by norm_num)
    have hK_lt : ∑' k : ℕ, p (k + K) < 1 / 2 := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)] at h
      exact h
    let F : Finset ℤ := Finset.Icc (-(K : ℤ) + 1) 3
    let req : ℤ → Set ℝ≥0∞ := fun n ↦ if n = 1 ∨ n = 2 then {0} else ({0} : Set ℝ≥0∞)ᶜ
    have hreq_meas : ∀ n : ℤ, MeasurableSet (req n) := fun n ↦ by
      simp only [req]; split_ifs
      · exact measurableSet_singleton 0
      · exact (measurableSet_singleton 0).compl
    let E_fin : Set (Measure (ℝ × ℝ)) :=
      ⋂ n ∈ F, (fun N : Measure (ℝ × ℝ) ↦ N (cell n)) ⁻¹' req n
    let E_tail : Set (Measure (ℝ × ℝ)) :=
      ⋂ k : ℕ, {N : Measure (ℝ × ℝ) | N (cell (-((k + K : ℕ) : ℤ))) ≠ 0}
    -- Show `E_fin ∩ E_tail ⊆ preimage I`
    have hsub_I : E_fin ∩ E_tail ⊆ (fun N ↦ pcsaFixedEstimator m τ N / lam) ⁻¹' I := by
      intro N ⟨hfin, htail⟩
      have hneg_occ : ∀ n : ℤ, n ≤ 0 → N (cell n) ≠ 0 := by
        intro n hn
        by_cases hge : -(K : ℤ) + 1 ≤ n
        · have hnF : n ∈ F := Finset.mem_Icc.mpr ⟨hge, by omega⟩
          have hmem := mem_iInter₂.mp hfin n hnF
          have hnot : ¬ (n = 1 ∨ n = 2) := by omega
          simpa [req, hnot] using hmem
        · let k : ℕ := Int.toNat (-n - (K : ℤ))
          have hk_eq : -((k + K : ℕ) : ℤ) = n := by omega
          have hmem : N (cell (-((k + K : ℕ) : ℤ))) ≠ 0 := mem_iInter.mp htail k
          rwa [hk_eq] at hmem
      have h1_free : N (cell 1) = 0 := by
        have hmem := mem_iInter₂.mp hfin 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simpa [req] using hmem
      have h2_free : N (cell 2) = 0 := by
        have hmem := mem_iInter₂.mp hfin 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simpa [req] using hmem
      have h3_occ : N (cell 3) ≠ 0 := by
        have hmem := mem_iInter₂.mp hfin 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simpa [req] using hmem
      have hsum_i : ∀ i : Fin m, Summable fun j : ℤ ↦
          if N (dartboardCell m i ((i : ℝ) / m) j) = 0
          then (2 : ℝ) ^ (-((j : ℝ) + (i : ℝ) / m) * τ) else 0 := by
        intro i
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · have hlt : (2 : ℝ) ^ (-τ) < 1 := by
            rw [Real.rpow_neg zero_le_two]
            exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hτ)
          refine Summable.of_nonneg_of_le (fun n ↦ by
            split_ifs
            · exact (Real.rpow_pos_of_pos two_pos _).le
            · exact le_rfl)
            (fun n ↦ ?_) ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le hlt
              ).mul_left ((2 : ℝ) ^ (-((i : ℝ) / m) * τ)))
          split_ifs
          · have heq : (2 : ℝ) ^ (-(((n : ℤ) : ℝ) + (i : ℝ) / m) * τ) =
                (2 : ℝ) ^ (-((i : ℝ) / m) * τ) * ((2 : ℝ) ^ (-τ)) ^ n := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
            exact heq.le
          · positivity
        · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_singleton.not.mp hk)
          let n : ℤ := finProdIntEquiv hm (i, -(k : ℤ))
          have hn0 : n ≤ 0 := by
            simp only [n, finProdIntEquiv_eq]
            have hi : (i : ℤ) < m := Int.ofNat_lt.mpr i.isLt
            nlinarith [show (1 : ℤ) ≤ k by exact_mod_cast hk1]
          have hocc : N (dartboardCell m i ((i : ℝ) / m) (-(k : ℤ))) ≠ 0 := by
            have h := hneg_occ n hn0
            simpa [cell, n, Equiv.symm_apply_apply] using h
          simp [hocc]
      obtain ⟨hsum_g, hA_eq⟩ := htot_eq N hsum_i
      -- Lower bound `5 / 16 ≤ A`
      have hA_lo : (5 / 16 : ℝ) ≤ pcsaFixedTotalGRA m τ N := by
        rw [hA_eq]
        have hle := hsum_g.sum_le_tsum ({1, 2} : Finset ℤ) fun n _ ↦ by
          split_ifs
          · exact (Real.rpow_pos_of_pos (by norm_num) _).le
          · exact le_rfl
        have h12 : (∑ n ∈ ({1, 2} : Finset ℤ),
            if N (cell n) = 0 then (4 : ℝ) ^ (-(n : ℝ)) else 0) = 5 / 16 := by
          rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
          simp only [h1_free, h2_free, ↓reduceIte, Int.cast_one, Int.cast_ofNat,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        linarith
      -- Upper bound `A ≤ 61 / 192`
      have hA_hi : pcsaFixedTotalGRA m τ N ≤ 61 / 192 := by
        rw [hA_eq]
        let u : ℤ → ℝ := fun n ↦ if n = 1 ∨ n = 2 ∨ 4 ≤ n then (4 : ℝ) ^ (-(n : ℝ)) else 0
        have hu_sum : Summable u := by
          rw [summable_int_iff_summable_nat_and_neg]
          constructor
          · refine Summable.of_nonneg_of_le (fun k ↦ by
              simp only [u]; split_ifs
              · exact (Real.rpow_pos_of_pos (by norm_num) _).le
              · exact le_rfl) (fun k ↦ by
              simp only [u, Int.cast_natCast]; split_ifs
              · exact le_rfl
              · exact (Real.rpow_pos_of_pos (by norm_num) _).le) hgeom4
          · refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
            have hnot : ¬ (-(k : ℤ) = 1 ∨ -(k : ℤ) = 2 ∨ 4 ≤ -(k : ℤ)) := by omega
            simp [u, hnot]
        have hu_le : ∑' n : ℤ, (if N (cell n) = 0 then (4 : ℝ) ^ (-(n : ℝ)) else 0) ≤
            ∑' n : ℤ, u n := by
          refine hsum_g.tsum_le_tsum (fun n ↦ ?_) hu_sum
          by_cases h1 : n = 1 ∨ n = 2 ∨ 4 ≤ n
          · simp only [u, h1, ↓reduceIte]; split_ifs
            · exact le_rfl
            · exact (Real.rpow_pos_of_pos (by norm_num) _).le
          · have hocc : N (cell n) ≠ 0 := by
              by_cases h3 : n = 3
              · subst h3; exact h3_occ
              · exact hneg_occ n (by omega)
            simp [u, h1, hocc]
        have hu_val : ∑' n : ℤ, u n = 61 / 192 := by
          let u1 : ℤ → ℝ := fun n ↦ if n = 1 ∨ n = 2 then (4 : ℝ) ^ (-(n : ℝ)) else 0
          let u2 : ℤ → ℝ := fun n ↦ if 4 ≤ n then (4 : ℝ) ^ (-(n : ℝ)) else 0
          have hu1_sum : Summable u1 :=
            summable_of_ne_finset_zero (s := {1, 2}) fun n hn ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
              simp [u1, hn.1, hn.2]
          have hu2_sum : Summable u2 := by
            rw [summable_int_iff_summable_nat_and_neg]
            constructor
            · refine Summable.of_nonneg_of_le (fun k ↦ by
                simp only [u2]; split_ifs
                · exact (Real.rpow_pos_of_pos (by norm_num) _).le
                · exact le_rfl) (fun k ↦ by
                simp only [u2, Int.cast_natCast]; split_ifs
                · exact le_rfl
                · exact (Real.rpow_pos_of_pos (by norm_num) _).le) hgeom4
            · refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
              have hnot : ¬ (4 : ℤ) ≤ -(k : ℤ) := by omega
              simp [u2, hnot]
          have hu_eq : u = fun n ↦ u1 n + u2 n := by
            ext n; simp only [u, u1, u2]
            by_cases h12 : n = 1 ∨ n = 2
            · have h4 : ¬ (4 : ℤ) ≤ n := by omega
              simp [h12, h4]
            · by_cases h4 : (4 : ℤ) ≤ n <;> simp [h12, h4]
          rw [hu_eq, hu1_sum.tsum_add hu2_sum]
          have hv1 : ∑' n : ℤ, u1 n = 5 / 16 := by
            rw [tsum_eq_sum (s := ({1, 2} : Finset ℤ)) fun n hn ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
              simp [u1, hn.1, hn.2]]
            rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
            simp only [u1, true_or, or_true, ↓reduceIte, Int.cast_one, Int.cast_ofNat,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          have hv2 : ∑' n : ℤ, u2 n = 1 / 192 := by
            rw [← htail4]
            refine tsum_eq_tsum_of_ne_zero_bij
              (fun k : Function.support (fun k : ℕ ↦ (4 : ℝ) ^ (-((k + 4 : ℕ) : ℝ))) ↦
                ((k.1 + 4 : ℕ) : ℤ))
              (fun a b hab ↦ Subtype.ext (by dsimp only at hab; omega)) ?_ ?_
            · intro n hn
              simp only [Function.mem_support, u2] at hn
              have hn4 : 4 ≤ n := by by_contra h; simp [h] at hn
              refine ⟨⟨Int.toNat (n - 4), ?_⟩, by dsimp only; omega⟩
              simp only [Function.mem_support]
              exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
            · intro k
              simp [u2]
          rw [hv1, hv2]; norm_num
        linarith
      -- Convert `5 / 16 ≤ A ≤ 61 / 192` to `pcsaFixedEstimator / lam ∈ I`
      have hdiv_eq : pcsaFixedEstimator m τ N / lam =
          cEst * (2 * pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) := by
        rw [hest_formula, Real.mul_rpow zero_le_two (by linarith)]
        have h2pow : (2 : ℝ) ^ (-τ⁻¹) = lam⁻¹ := by
          rw [← hlamτ, ← Real.rpow_mul hlam.le]
          have : τ * -τ⁻¹ = -1 := by field_simp [hτ.ne']
          rw [this, Real.rpow_neg_one]
        rw [h2pow]; ring
      rw [mem_preimage, hdiv_eq]
      refine ⟨?_, ?_⟩
      · exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_neg (by linarith)
            (by linarith : 2 * pcsaFixedTotalGRA m τ N < 2 / 3)
            (neg_lt_zero.mpr (inv_pos.mpr hτ))) hcEst_pos
      · exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_neg (by norm_num)
            (by linarith : 1 / 2 < 2 * pcsaFixedTotalGRA m τ N)
            (neg_lt_zero.mpr (inv_pos.mpr hτ))) hcEst_pos
    -- Prove `0 < dartboardLaw lam (E_fin ∩ E_tail)` via disjoint restriction independence
    let U_fin : Set (ℝ × ℝ) := ⋃ n ∈ F, cell n
    let U_tail : Set (ℝ × ℝ) := ⋃ k : ℕ, cell (-((k + K : ℕ) : ℤ))
    have hU_fin_m : MeasurableSet U_fin :=
      MeasurableSet.biUnion F.countable_toSet fun n _ ↦ hcell_meas n
    have hU_tail_m : MeasurableSet U_tail := MeasurableSet.iUnion fun k ↦ hcell_meas _
    have hU_disj : Disjoint U_fin U_tail := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [U_fin, U_tail, mem_iUnion] at hx1 hx2
      obtain ⟨n, hnF, hxn⟩ := hx1
      obtain ⟨k, hxk⟩ := hx2
      have hne : n ≠ -((k + K : ℕ) : ℤ) := by
        have := Finset.mem_Icc.mp hnF; omega
      exact Set.disjoint_left.mp (hcell_disj hne) hxn hxk
    have hind_U : IndepFun (fun N : Measure (ℝ × ℝ) ↦ N.restrict U_fin)
        (fun N : Measure (ℝ × ℝ) ↦ N.restrict U_tail) (dartboardLaw lam) := by
      let sets2 : Fin 2 → Set (ℝ × ℝ) := ![U_fin, U_tail]
      have h2 : iIndepFun (fun (j : Fin 2) (N : Measure (ℝ × ℝ)) ↦ N.restrict (sets2 j))
          (dartboardLaw lam) :=
        (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_restrict
          (fun j ↦ by
            fin_cases j
            · exact hU_fin_m
            · exact hU_tail_m)
          (fun a b hab ↦ by
            fin_cases a <;> fin_cases b
            · exact absurd rfl hab
            · exact hU_disj
            · exact hU_disj.symm
            · exact absurd rfl hab)
      exact h2.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hE_fin_m : MeasurableSet E_fin :=
      MeasurableSet.biInter F.countable_toSet fun n _ ↦
        (Measure.measurable_coe (hcell_meas n)) (hreq_meas n)
    have hE_tail_m : MeasurableSet E_tail :=
      MeasurableSet.iInter fun k ↦
        (measurableSet_eq_fun (Measure.measurable_coe (hcell_meas _)) measurable_const).compl
    have hE_fin_pre : E_fin = (fun N : Measure (ℝ × ℝ) ↦ N.restrict U_fin) ⁻¹' E_fin := by
      ext N; simp only [mem_preimage, E_fin, mem_iInter]
      refine forall₂_congr fun n hnF ↦ ?_
      have hsub : cell n ⊆ U_fin := subset_biUnion_of_mem hnF
      rw [Measure.restrict_apply (hcell_meas n), inter_eq_self_of_subset_left hsub]
    have hE_tail_pre : E_tail = (fun N : Measure (ℝ × ℝ) ↦ N.restrict U_tail) ⁻¹' E_tail := by
      ext N; simp only [mem_preimage, E_tail, mem_iInter, mem_ofPred_eq]
      refine forall_congr' fun k ↦ ?_
      have hsub : cell (-((k + K : ℕ) : ℤ)) ⊆ U_tail :=
        subset_iUnion (fun k' : ℕ ↦ cell (-((k' + K : ℕ) : ℤ))) k
      rw [Measure.restrict_apply (hcell_meas _), inter_eq_self_of_subset_left hsub]
    have hprod_prob : dartboardLaw lam (E_fin ∩ E_tail) =
        dartboardLaw lam E_fin * dartboardLaw lam E_tail := by
      conv_lhs => rw [hE_fin_pre, hE_tail_pre]
      rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hind_U E_fin E_tail hE_fin_m hE_tail_m,
        ← hE_fin_pre, ← hE_tail_pre]
    have hE_fin_pos : 0 < dartboardLaw lam E_fin := by
      have hcell_indep : iIndepFun (fun (n : ℤ) (N : Measure (ℝ × ℝ)) ↦ N (cell n))
          (dartboardLaw lam) :=
        (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_eval hcell_meas hcell_disj
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcell_indep F fun n _ ↦ hreq_meas n]
      rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro n _
      rw [← pos_iff_ne_zero]
      have hpf := hcell_free lam hlam n
      rw [Measure.real] at hpf
      have hexp_pos : 0 < Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / m)))) :=
        Real.exp_pos _
      have hexp_lt1 : Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / m)))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      simp only [req]
      split_ifs
      · have hpre : ((fun N : Measure (ℝ × ℝ) ↦ N (cell n)) ⁻¹' {0}) = {N | N (cell n) = 0} := rfl
        rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _), hpf]
        exact ENNReal.ofReal_pos.mpr hexp_pos
      · have hpre : ((fun N : Measure (ℝ × ℝ) ↦ N (cell n)) ⁻¹' ({0} : Set ℝ≥0∞)ᶜ) =
            {N | N (cell n) = 0}ᶜ := rfl
        have hm0 : MeasurableSet {N : Measure (ℝ × ℝ) | N (cell n) = 0} :=
          measurableSet_eq_fun (Measure.measurable_coe (hcell_meas n)) measurable_const
        rw [hpre, prob_compl_eq_one_sub hm0, ← ENNReal.ofReal_toReal (measure_ne_top _ _), hpf,
          tsub_pos_iff_lt]
        exact ENNReal.ofReal_lt_one.mpr hexp_lt1
    have hE_tail_pos : 0 < dartboardLaw lam E_tail := by
      have hcompl_eq : E_tailᶜ =
          ⋃ k : ℕ, {N : Measure (ℝ × ℝ) | N (cell (-((k + K : ℕ) : ℤ))) = 0} := by
        ext N; simp [E_tail]
      have hle : dartboardLaw lam E_tailᶜ ≤ ENNReal.ofReal (∑' k : ℕ, p (k + K)) := by
        rw [hcompl_eq]
        refine (measure_iUnion_le _).trans ?_
        have hterm : ∀ k : ℕ,
            dartboardLaw lam {N : Measure (ℝ × ℝ) | N (cell (-((k + K : ℕ) : ℤ))) = 0} =
              ENNReal.ofReal (p (k + K)) := fun k ↦ by
          have h := hcell_free lam hlam (-((k + K : ℕ) : ℤ))
          rw [Measure.real] at h
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h]
          simp only [p, Int.cast_neg, Int.cast_natCast, neg_div, neg_neg]
        simp_rw [hterm]
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
          (hp_sum.comp_injective (add_left_injective K))]
      have hcompl_lt : dartboardLaw lam E_tailᶜ < 1 :=
        lt_of_le_of_lt hle (ENNReal.ofReal_lt_one.mpr (by linarith))
      rw [prob_compl_eq_one_sub hE_tail_m] at hcompl_lt
      by_contra h0
      have heq0 : dartboardLaw lam E_tail = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [heq0, tsub_zero] at hcompl_lt
      exact lt_irrefl _ hcompl_lt
    have hpos_inter : 0 < dartboardLaw lam (E_fin ∩ E_tail) := by
      rw [hprod_prob]; exact ENNReal.mul_pos hE_fin_pos.ne' hE_tail_pos.ne'
    exact lt_of_lt_of_le hpos_inter (measure_mono hsub_I)
  have heq : dartboardLaw lam ((fun N ↦ pcsaFixedEstimator m τ N / lam) ⁻¹' I) =
      dartboardLaw 1 (pcsaFixedEstimator m τ ⁻¹' I) := (hinv lam hlam).measure_mem_eq hI_meas
  rw [hprob1_zero] at heq
  exact hprob_lam_pos.ne' heq

/-! ### Repaired Theorem 4: Randomly-shifted uniform offsets (`U ~ Unif[0, 1/m)`) -/

/-- Real power distributes over a finite product of nonnegative reals. -/
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Monotonicity of finite products of nonnegative reals. -/
private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- AM-GM finite `L²` bound on every deterministic slice `u : ℝ` of `pcsaOffsetEstimator m u τ`
for all `m ≥ 4`. -/
private lemma memLp2_pcsaOffsetEstimator {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {m : ℕ} (hm4 : 4 ≤ m) (u : ℝ) :
    MemLp (pcsaOffsetEstimator m u τ) 2 (dartboardLaw lam) := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let X : Fin m → Measure (ℝ × ℝ) → ℝ :=
    fun i N ↦ (m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i (u + (i : ℝ) / m) τ N
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun i ↦
    (measurable_const_mul _).comp (measurable_pcsaSubsketchGRA m i _ hτ)
  have hX_pos : ∀ᵐ N ∂(dartboardLaw lam), ∀ i : Fin m, 0 < X i N :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [ae_pos_pcsaSubsketchGRA i (u + (i : ℝ) / m) hlam hτ] with N hN
      exact mul_pos (Real.rpow_pos_of_pos hmR _) hN
  have hX_indep : iIndepFun X (dartboardLaw lam) :=
    (iIndepFun_pcsaSubsketchGRA m (fun i ↦ u + (i : ℝ) / m) hτ).comp
      (fun _ x ↦ (m : ℝ) ^ (-τ) * x) (fun _ ↦ measurable_const_mul _)
  obtain ⟨Cneg, _, hCneg⟩ := pcsaSubsketchGRA_neg_moment_bound hlam hτ
  let α : ℝ := (2 * τ)⁻¹
  let G : Fin m → Measure (ℝ × ℝ) → ℝ := fun i N ↦ 1 + (X i N) ^ (-α)
  have hG_indep : iIndepFun G (dartboardLaw lam) :=
    hX_indep.comp (fun _ x ↦ 1 + x ^ (-α))
      (fun _ ↦ measurable_const.add (measurable_id.pow_const _))
  have hG_int : ∀ i : Fin m, Integrable (G i) (dartboardLaw lam) := fun i ↦
    (integrable_const 1).add (hCneg i (u + (i : ℝ) / m)).1
  have hprod_int : Integrable (fun N ↦ ∏ i : Fin m, G i N) (dartboardLaw lam) :=
    hG_indep.integrable_fun_prod hG_int
  have hmeas_E : Measurable (pcsaOffsetEstimator m u τ) := by
    have heq : pcsaOffsetEstimator m u τ = fun N ↦ pcsaBiasConst τ * tGRAEstimatorStar m τ X N :=
      funext fun N ↦ pcsaOffsetEstimator_eq hm u hτ N
    rw [heq]
    exact measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i)).pow_const (-τ⁻¹))
  refine (memLp_two_iff_integrable_sq hmeas_E.aestronglyMeasurable).mpr ?_
  refine (hprod_int.const_mul ((pcsaBiasConst τ) ^ 2)).mono'
    (hmeas_E.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hX_pos] with N hN
  rw [Real.norm_of_nonneg (sq_nonneg _), pcsaOffsetEstimator_eq hm u hτ N, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  change (((m : ℝ)⁻¹ * ∑ i : Fin m, X i N) ^ (-τ⁻¹)) ^ 2 ≤ ∏ i : Fin m, G i N
  have havg_pos : 0 < (m : ℝ)⁻¹ * ∑ i : Fin m, X i N :=
    mul_pos (inv_pos.mpr hmR)
      (Finset.sum_pos (fun i _ ↦ hN i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)))
  have hamgm : ∏ i : Fin m, (X i N) ^ (m : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X i N := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (fun i ↦ X i N) (fun _ _ ↦ inv_nonneg.mpr hmR.le) (by simp [hmR.ne'])
      (fun i _ ↦ (hN i).le)
    simpa [← Finset.mul_sum] using h
  have hgeom_pos : 0 < ∏ i : Fin m, (X i N) ^ (m : ℝ)⁻¹ :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hN i) _
  have hpow2 : (((m : ℝ)⁻¹ * ∑ i : Fin m, X i N) ^ (-τ⁻¹)) ^ 2 =
      ((m : ℝ)⁻¹ * ∑ i : Fin m, X i N) ^ (-(2 * τ⁻¹)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul havg_pos.le]; congr 1; push_cast; ring
  rw [hpow2]
  have hle1 : ((m : ℝ)⁻¹ * ∑ i : Fin m, X i N) ^ (-(2 * τ⁻¹)) ≤
      (∏ i : Fin m, (X i N) ^ (m : ℝ)⁻¹) ^ (-(2 * τ⁻¹)) :=
    Real.rpow_le_rpow_of_nonpos hgeom_pos hamgm (neg_nonpos.mpr (by positivity))
  have hprod_pow : (∏ i : Fin m, (X i N) ^ (m : ℝ)⁻¹) ^ (-(2 * τ⁻¹)) =
      ∏ i : Fin m, (X i N) ^ (-((2 : ℝ) / ((m : ℝ) * τ))) := by
    rw [finset_prod_rpow Finset.univ _ _ fun i _ ↦ (Real.rpow_pos_of_pos (hN i) _).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hN i).le]; congr 1; field_simp [hmR.ne', hτ.ne']
  rw [hprod_pow] at hle1
  refine hle1.trans (finset_prod_le_prod_of_nonneg Finset.univ
    (fun i _ ↦ (Real.rpow_pos_of_pos (hN i) _).le) fun i _ ↦ ?_)
  have hq_le : (2 : ℝ) / ((m : ℝ) * τ) ≤ α := by
    simp only [α]
    rw [div_le_iff₀ (mul_pos hmR hτ)]
    have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have h1 : (2 * τ)⁻¹ * ((m : ℝ) * τ) = (m : ℝ) / 2 := by field_simp [hτ.ne']
    linarith
  by_cases hx1 : 1 ≤ X i N
  · have hle : (X i N) ^ (-((2 : ℝ) / ((m : ℝ) * τ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (by positivity))
    linarith [Real.rpow_pos_of_pos (hN i) (-α)]
  · have hle : (X i N) ^ (-((2 : ℝ) / ((m : ℝ) * τ))) ≤ (X i N) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_ge (hN i) (le_of_not_ge hx1) (neg_le_neg hq_le)
    linarith

/-- Repaired Theorem 4 (`thm:pcsa-tGRA`, `main.tex:996-1008`): adding a single shared random shift
`U ~ Unif[0, 1 / m)` (`R_i = U + i / m`) restores strict continuous scale-invariance for ALL
`m > 0`, `λ > 0`, and `τ > 0`, while preserving asymptotic unbiasedness and limiting normalized
relative variance `pcsaLimVar τ`. -/
theorem thm_pcsa_shifted_tGRA {τ : ℝ} (hτ : 0 < τ) :
    (∀ m : ℕ, 0 < m →
      IsScaleInvariant (pcsaShiftedMeasure m) (fun _ ↦ pcsaShiftedEstimator m τ)) ∧
    (∀ lam : ℝ, 0 < lam →
      Tendsto (fun m : ℕ ↦ ∫ ω, pcsaShiftedEstimator m τ ω ∂(pcsaShiftedMeasure m lam))
        atTop (𝓝 lam) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
          variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m lam))
        atTop (𝓝 (pcsaLimVar τ))) := by
  -- Part 1: Strict scale-invariance for every `m > 0`
  have hscale : ∀ m : ℕ, 0 < m →
      IsScaleInvariant (pcsaShiftedMeasure m) (fun _ ↦ pcsaShiftedEstimator m τ) := by
    intro m hm lam hlam
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let μu : Measure ℝ := ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)
    have : IsProbabilityMeasure μu := ⟨by
      simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
        sub_zero, ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩
    have : IsProbabilityMeasure (pcsaShiftedMeasure m lam) :=
      isProbabilityMeasure_pcsaShiftedMeasure hm lam
    have : IsProbabilityMeasure (pcsaShiftedMeasure m 1) :=
      isProbabilityMeasure_pcsaShiftedMeasure hm 1
    let c : ℝ := Real.logb 2 lam
    let s : ℝ := Int.fract (c * (m : ℝ))
    let q0 : ℤ := ⌊c * (m : ℝ)⌋
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hs1 : s < 1 := Int.fract_lt_one _
    have hcm_eq : c * (m : ℝ) = (q0 : ℝ) + s := (Int.floor_add_fract _).symm
    let u'Of : ℝ → ℝ := fun u ↦ Int.fract (u * (m : ℝ) - c * (m : ℝ)) / (m : ℝ)
    let kOf : ℝ → ℤ := fun u ↦ if u < s / (m : ℝ) then -q0 - 1 else -q0
    let T : ℝ × Measure (ℝ × ℝ) → ℝ × Measure (ℝ × ℝ) :=
      fun ω ↦ (u'Of ω.1, ω.2.map (shiftColScaleY m (kOf ω.1) lam))
    have hu'_meas : Measurable u'Of :=
      (((measurable_id.mul measurable_const).sub measurable_const).fract).div_const (m : ℝ)
    have hT_meas : Measurable T := by
      have h1 : Measurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦
          (u'Of ω.1, ω.2.map (shiftColScaleY m (-q0 - 1) lam))) :=
        (hu'_meas.comp measurable_fst).prodMk
          ((measurable_measure_map (measurable_shiftColScaleY m (-q0 - 1) lam)).comp measurable_snd)
      have h2 : Measurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦
          (u'Of ω.1, ω.2.map (shiftColScaleY m (-q0) lam))) :=
        (hu'_meas.comp measurable_fst).prodMk
          ((measurable_measure_map (measurable_shiftColScaleY m (-q0) lam)).comp measurable_snd)
      have heq : T = fun ω ↦ if ω.1 < s / (m : ℝ)
          then (u'Of ω.1, ω.2.map (shiftColScaleY m (-q0 - 1) lam))
          else (u'Of ω.1, ω.2.map (shiftColScaleY m (-q0) lam)) := by
        ext ⟨u, N⟩ <;> simp only [T, kOf] <;> split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 h2
    have hT_map : (pcsaShiftedMeasure m lam).map T = pcsaShiftedMeasure m 1 := by
      ext S hS
      rw [Measure.map_apply hT_meas hS]
      unfold pcsaShiftedMeasure
      rw [Measure.prod_apply (hT_meas hS), Measure.prod_apply hS]
      have hsec : ∀ u : ℝ,
          dartboardLaw lam (Prod.mk u ⁻¹' (T ⁻¹' S)) =
            dartboardLaw 1 (Prod.mk (u'Of u) ⁻¹' S) := by
        intro u
        have hpre : Prod.mk u ⁻¹' (T ⁻¹' S) =
            (fun N : Measure (ℝ × ℝ) ↦ N.map (shiftColScaleY m (kOf u) lam)) ⁻¹'
              (Prod.mk (u'Of u) ⁻¹' S) := rfl
        rw [hpre, ← Measure.map_apply
          (measurable_measure_map (measurable_shiftColScaleY m (kOf u) lam))
          (measurable_prodMk_left hS)]
        have hid := (identDistrib_map_shiftColScaleY_dartboardLaw hm (kOf u) hlam).map_eq
        rw [Measure.map_id] at hid
        rw [hid]
      simp_rw [hsec]
      have hmap_u : μu.map u'Of = μu := map_fract_sub_shifted_measure hm c
      have hlint := lintegral_map (measurable_measure_prodMk_left (ν := dartboardLaw 1) hS)
        hu'_meas (μ := μu)
      rw [hmap_u] at hlint
      exact hlint.symm
    have halg_ae : ∀ᵐ ω ∂(pcsaShiftedMeasure m lam),
        pcsaShiftedEstimator m τ ω / lam = pcsaShiftedEstimator m τ (T ω) := by
      have hu_ae : ∀ᵐ ω ∂(pcsaShiftedMeasure m lam), ω.1 ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
        have h1 : ∀ᵐ u ∂μu, u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
          rw [ae_iff]
          simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
          have : {u : ℝ | ¬ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹} ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ = ∅ := by
            ext u; simp
          rw [this, measure_empty, mul_zero]
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
      filter_upwards [hu_ae] with ⟨u, N⟩ hu
      have hu_shift : u - c = u'Of u + (kOf u : ℝ) / m := by
        have hum0 : 0 ≤ u * (m : ℝ) := mul_nonneg hu.1 hmR.le
        have hum1 : u * (m : ℝ) < 1 := by
          have := mul_lt_mul_of_pos_right hu.2 hmR
          rwa [inv_mul_cancel₀ hmR.ne'] at this
        by_cases hlt : u < s / (m : ℝ)
        · have hums : u * (m : ℝ) < s := (lt_div_iff₀ hmR).mp hlt
          have hfl : ⌊u * (m : ℝ) - c * (m : ℝ)⌋ = -q0 - 1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hcm_eq]
          simp only [u'Of, kOf, hlt, ↓reduceIte, Int.fract, hfl]
          push_cast; field_simp [hmR.ne']; ring
        · have hums : s ≤ u * (m : ℝ) := (div_le_iff₀ hmR).mp (not_lt.mp hlt)
          have hfl : ⌊u * (m : ℝ) - c * (m : ℝ)⌋ = -q0 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hcm_eq]
          simp only [u'Of, kOf, hlt, ↓reduceIte, Int.fract, hfl]
          push_cast; field_simp [hmR.ne']; ring
      have htot := pcsaOffsetTotalGRA_map_shiftColScaleY hm (kOf u) τ hlam hu_shift N
      have hnn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
          pcsaSubsketchGRA m i (u'Of u + (i : ℝ) / m) τ
            (N.map (shiftColScaleY m (kOf u) lam)) :=
        mul_nonneg (inv_nonneg.mpr hmR.le)
          (Finset.sum_nonneg fun i _ ↦ pcsaSubsketchGRA_nonneg m i _ τ _)
      unfold pcsaShiftedEstimator pcsaShiftedTotalGRA
      dsimp only [T]
      rw [htot, mul_left_comm ((m : ℝ)⁻¹) (lam ^ (-τ)),
        Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hnn, ← Real.rpow_mul hlam.le]
      have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
      rw [hexp, Real.rpow_one]
      field_simp [hlam.ne']
    have hae_est : ∀ lam' : ℝ, 0 < lam' →
        AEMeasurable (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m lam') := by
      intro lam' hlam'
      have hae_i : ∀ i : Fin m,
          AEMeasurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦
            pcsaSubsketchGRA m i (ω.1 + (i : ℝ) / m) τ ω.2) (pcsaShiftedMeasure m lam') := by
        intro i
        have hsupp : ∀ᵐ u ∂μu, 0 ≤ u + (i : ℝ) / m := by
          have h1 : ∀ᵐ u ∂μu, u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
            rw [ae_iff]
            simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
            have : {u : ℝ | ¬ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹} ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ = ∅ := by
              ext u; simp
            rw [this, measure_empty, mul_zero]
          filter_upwards [h1] with u hu
          exact add_nonneg hu.1 (div_nonneg (Nat.cast_nonneg _) hmR.le)
        exact aemeasurable_pcsaSubsketchGRA_prod i ((i : ℝ) / m) hlam' hτ hsupp
      unfold pcsaShiftedEstimator pcsaShiftedTotalGRA
      exact (measurable_const_mul _).comp_aemeasurable
        ((measurable_id.pow_const (-τ⁻¹)).comp_aemeasurable
          ((measurable_const_mul _).comp_aemeasurable
            (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hae_i i)))
    have hm1 := (measurable_id.div_const lam).comp_aemeasurable (hae_est lam hlam)
    have hm2 := hae_est 1 one_pos
    refine ⟨hm1, hm2, ?_⟩
    have hcomp_ae : (fun ω ↦ pcsaShiftedEstimator m τ ω / lam) =ᵐ[pcsaShiftedMeasure m lam]
        (pcsaShiftedEstimator m τ) ∘ T := halg_ae
    rw [Measure.map_congr hcomp_ae,
      ← AEMeasurable.map_map_of_aemeasurable (by rwa [hT_map]) hT_meas.aemeasurable, hT_map]
  -- Part 2: Asymptotic unbiasedness and limiting normalized relative variance
  refine ⟨hscale, ?_⟩
  have hlim1 :
      Tendsto (fun m : ℕ ↦ ∫ ω, pcsaShiftedEstimator m τ ω ∂(pcsaShiftedMeasure m 1))
        atTop (𝓝 1) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) *
          variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1))
        atTop (𝓝 (pcsaLimVar τ)) := by
    let μSlice : ℕ → ℝ → ℝ := fun m u ↦ ∫ N, pcsaOffsetEstimator m u τ N ∂(dartboardLaw 1)
    let vSlice : ℕ → ℝ → ℝ := fun m u ↦ variance (pcsaOffsetEstimator m u τ) (dartboardLaw 1)
    have hunif : ∀ ε > 0, ∃ M0 : ℕ, ∀ m ≥ M0, ∀ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹,
        |μSlice m u - 1| ≤ ε ∧ |(m : ℝ) * vSlice m u - pcsaLimVar τ| ≤ ε ∧
          (m : ℝ) * (μSlice m u - 1) ^ 2 ≤ ε := by
      intro ε hε
      by_contra hnot
      push Not at hnot
      have hbad : ∀ k : ℕ, ∃ m ≥ k, ∃ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹,
          ε < |μSlice m u - 1| ∨ ε < |(m : ℝ) * vSlice m u - pcsaLimVar τ| ∨
            ε < (m : ℝ) * (μSlice m u - 1) ^ 2 := fun k ↦ by
        obtain ⟨m, hmk, u, hu, hfail⟩ := hnot k
        refine ⟨m, hmk, u, hu, ?_⟩
        by_contra h
        push Not at h
        exact absurd (hfail h.1 h.2.1) (not_lt.mpr h.2.2)
      classical
      let uSeq : ℕ → ℝ := fun m ↦
        if h : ∃ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹,
            ε < |μSlice m u - 1| ∨ ε < |(m : ℝ) * vSlice m u - pcsaLimVar τ| ∨
              ε < (m : ℝ) * (μSlice m u - 1) ^ 2
        then h.choose else 0
      have hasymp := pcsa_seq_asymp one_pos hτ uSeq
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hasymp.1 ε hε
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hasymp.2.1 ε hε
      obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hasymp.2.2 ε hε
      obtain ⟨m, hm, u0, hu0, hfail0⟩ := hbad (max (max N1 N2) N3)
      have hex : ∃ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹,
          ε < |μSlice m u - 1| ∨ ε < |(m : ℝ) * vSlice m u - pcsaLimVar τ| ∨
            ε < (m : ℝ) * (μSlice m u - 1) ^ 2 := ⟨u0, hu0, hfail0⟩
      have hu_spec : ε < |μSlice m (uSeq m) - 1| ∨
          ε < |(m : ℝ) * vSlice m (uSeq m) - pcsaLimVar τ| ∨
          ε < (m : ℝ) * (μSlice m (uSeq m) - 1) ^ 2 := by
        have huseq : uSeq m = hex.choose := by
          dsimp only [uSeq]
          split_ifs
          rfl
        rw [huseq]; exact hex.choose_spec.2
      have h1 := hN1 m (by omega)
      have h2 := hN2 m (by omega)
      have h3 := hN3 m (by omega)
      rw [Real.dist_eq] at h1 h2 h3
      simp only [Real.one_rpow, mul_one, sub_zero] at h2 h3
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))] at h3
      rcases hu_spec with h | h | h
      · exact not_lt.mpr h1.le h
      · exact not_lt.mpr h2.le h
      · exact not_lt.mpr h3.le h
    obtain ⟨M_bdd, hM_bdd⟩ := hunif 1 one_pos
    have hFubini : ∀ m : ℕ, max M_bdd 4 ≤ m →
        MemLp (pcsaShiftedEstimator m τ) 2 (pcsaShiftedMeasure m 1) ∧
        (∫ ω, pcsaShiftedEstimator m τ ω ∂(pcsaShiftedMeasure m 1) =
          ∫ u, μSlice m u ∂(ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹))) ∧
        (∫ ω, (pcsaShiftedEstimator m τ ω) ^ 2 ∂(pcsaShiftedMeasure m 1) =
          ∫ u, (vSlice m u + (μSlice m u) ^ 2)
            ∂(ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹))) := by
      intro m hm
      have hm_pos : 0 < m := by omega
      have hm4 : 4 ≤ m := by omega
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      let μu : Measure ℝ := ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)
      have : IsProbabilityMeasure μu := ⟨by
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
          sub_zero, ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩
      have : IsProbabilityMeasure (pcsaShiftedMeasure m 1) :=
        isProbabilityMeasure_pcsaShiftedMeasure hm_pos 1
      have hE_ae : AEMeasurable (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1) :=
        (hscale m hm_pos 1 one_pos).aemeasurable_snd
      have hu_ae : ∀ᵐ u ∂μu, u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
        rw [ae_iff]
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
        have : {u : ℝ | ¬ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹} ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ = ∅ := by ext u; simp
        rw [this, measure_empty, mul_zero]
      have hslice_sq : ∀ u : ℝ,
          ∫ N, (pcsaShiftedEstimator m τ (u, N)) ^ 2 ∂(dartboardLaw 1) =
            vSlice m u + (μSlice m u) ^ 2 := fun u ↦ by
        have hL2 := memLp2_pcsaOffsetEstimator one_pos hτ hm4 u
        have hv := variance_eq_sub hL2
        change vSlice m u = (∫ N, (pcsaOffsetEstimator m u τ N) ^ 2 ∂(dartboardLaw 1)) -
          (μSlice m u) ^ 2 at hv
        have heq : ∀ N, pcsaShiftedEstimator m τ (u, N) = pcsaOffsetEstimator m u τ N := fun _ ↦ rfl
        simp_rw [heq]; linarith
      have hlint_sq_lt : ∫⁻ ω, ENNReal.ofReal ((pcsaShiftedEstimator m τ ω) ^ 2)
          ∂(pcsaShiftedMeasure m 1) < ∞ := by
        unfold pcsaShiftedMeasure
        rw [lintegral_prod _ (hE_ae.pow_const 2).ennreal_ofReal]
        have hbound_u : ∀ᵐ u ∂μu,
            ∫⁻ N, ENNReal.ofReal ((pcsaShiftedEstimator m τ (u, N)) ^ 2) ∂(dartboardLaw 1) ≤
              ENNReal.ofReal (pcsaLimVar τ + 5) := by
          filter_upwards [hu_ae] with u hu
          have hL2 := memLp2_pcsaOffsetEstimator one_pos hτ hm4 u
          have hslice_eq : ∀ N, pcsaShiftedEstimator m τ (u, N) = pcsaOffsetEstimator m u τ N :=
            fun _ ↦ rfl
          simp_rw [hslice_eq]
          rw [← ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          simp_rw [← hslice_eq]
          rw [hslice_sq u]
          have hb := hM_bdd m (by omega) u hu
          have hμ_le : μSlice m u ≤ 2 := by linarith [(abs_le.mp hb.1).2]
          have hμ_nn : 0 ≤ μSlice m u :=
            integral_nonneg fun N ↦ pcsaOffsetEstimator_nonneg m u hτ N
          have hv_le : vSlice m u ≤ pcsaLimVar τ + 1 := by
            have h1 : (m : ℝ) * vSlice m u ≤ pcsaLimVar τ + 1 := by linarith [(abs_le.mp hb.2.1).2]
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
            nlinarith [variance_nonneg (pcsaOffsetEstimator m u τ) (dartboardLaw 1)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        calc
          ∫⁻ u, ∫⁻ N, ENNReal.ofReal ((pcsaShiftedEstimator m τ (u, N)) ^ 2)
              ∂(dartboardLaw 1) ∂μu
              ≤ ∫⁻ _u, ENNReal.ofReal (pcsaLimVar τ + 5) ∂μu := lintegral_mono_ae hbound_u
          _ = ENNReal.ofReal (pcsaLimVar τ + 5) := by simp
          _ < ∞ := ENNReal.ofReal_lt_top
      have hE_L2 : MemLp (pcsaShiftedEstimator m τ) 2 (pcsaShiftedMeasure m 1) := by
        refine (memLp_two_iff_integrable_sq hE_ae.aestronglyMeasurable).mpr
          ⟨(hE_ae.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
        exact hlint_sq_lt
      refine ⟨hE_L2, ?_, ?_⟩
      · exact integral_prod _ (hE_L2.integrable one_le_two)
      · unfold pcsaShiftedMeasure
        rw [integral_prod _ hE_L2.integrable_sq]
        exact integral_congr_ae (Eventually.of_forall hslice_sq)
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M1, hM1⟩ := hunif (ε / 2) (by positivity)
      refine ⟨max (max M1 M_bdd) 4, fun m hm ↦ ?_⟩
      have hm_pos : 0 < m := by omega
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      let μu : Measure ℝ := ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)
      have : IsProbabilityMeasure μu := ⟨by
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
          sub_zero, ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩
      have : IsProbabilityMeasure (pcsaShiftedMeasure m 1) :=
        isProbabilityMeasure_pcsaShiftedMeasure hm_pos 1
      obtain ⟨hL2, hint1, _⟩ := hFubini m (by omega)
      have hμ_int : Integrable (μSlice m) μu :=
        (hL2.integrable one_le_two).integral_prod_left
      have hu_ae : ∀ᵐ u ∂μu, u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
        rw [ae_iff]
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
        have : {u : ℝ | ¬ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹} ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ = ∅ := by ext u; simp
        rw [this, measure_empty, mul_zero]
      rw [Real.dist_eq, hint1]
      have hsub : ∫ u, μSlice m u ∂μu - 1 = ∫ u, (μSlice m u - 1) ∂μu := by
        rw [integral_sub hμ_int (integrable_const 1), integral_const, probReal_univ, one_smul]
      rw [hsub]
      calc
        |∫ u, (μSlice m u - 1) ∂μu| ≤ ∫ u, |μSlice m u - 1| ∂μu := abs_integral_le_integral_abs
        _ ≤ ∫ _u, (ε / 2) ∂μu := by
              refine integral_mono_ae (hμ_int.sub (integrable_const 1)).abs (integrable_const _) ?_
              filter_upwards [hu_ae] with u hu
              exact (hM1 m (by omega) u hu).1
        _ = ε / 2 := by simp
        _ < ε := by linarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M1, hM1⟩ := hunif (ε / 3) (by positivity)
      refine ⟨max (max M1 M_bdd) 4, fun m hm ↦ ?_⟩
      have hm_pos : 0 < m := by omega
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      let μu : Measure ℝ := ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)
      have : IsProbabilityMeasure μu := ⟨by
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
          sub_zero, ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩
      have : IsProbabilityMeasure (pcsaShiftedMeasure m 1) :=
        isProbabilityMeasure_pcsaShiftedMeasure hm_pos 1
      obtain ⟨hL2, hint1, hint2⟩ := hFubini m (by omega)
      have hμ_int : Integrable (μSlice m) μu := (hL2.integrable one_le_two).integral_prod_left
      have h2_int : Integrable (fun u ↦ vSlice m u + (μSlice m u) ^ 2) μu := by
        have h := hL2.integrable_sq.integral_prod_left
        refine h.congr (Eventually.of_forall fun u ↦ ?_)
        have hL2u := memLp2_pcsaOffsetEstimator one_pos hτ (by omega : 4 ≤ m) u
        have hv := variance_eq_sub hL2u
        change vSlice m u = (∫ N, (pcsaOffsetEstimator m u τ N) ^ 2 ∂(dartboardLaw 1)) -
          (μSlice m u) ^ 2 at hv
        change ∫ N, (pcsaOffsetEstimator m u τ N) ^ 2 ∂(dartboardLaw 1) =
          vSlice m u + (μSlice m u) ^ 2
        linarith
      have hu_ae : ∀ᵐ u ∂μu, u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹ := by
        rw [ae_iff]
        simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
        have : {u : ℝ | ¬ u ∈ Ico (0 : ℝ) (m : ℝ)⁻¹} ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ = ∅ := by ext u; simp
        rw [this, measure_empty, mul_zero]
      have hμ2_int : Integrable (fun u ↦ (μSlice m u) ^ 2) μu := by
        refine (integrable_const (4 : ℝ)).mono' (hμ_int.aestronglyMeasurable.pow 2) ?_
        filter_upwards [hu_ae] with u hu
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := hM_bdd m (by omega) u hu
        have hle2 : |μSlice m u| ≤ 2 := by
          have := abs_sub_abs_le_abs_sub (μSlice m u) 1
          simp only [abs_one] at this; linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hle2 2
        rw [sq_abs] at hsq; linarith
      have hv_int : Integrable (vSlice m) μu :=
        (h2_int.sub hμ2_int).congr (Eventually.of_forall fun u ↦ by simp)
      have hvar_split : variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1) =
          (∫ u, vSlice m u ∂μu) + ((∫ u, (μSlice m u) ^ 2 ∂μu) - (∫ u, μSlice m u ∂μu) ^ 2) := by
        rw [variance_eq_sub hL2]
        change (∫ ω, (pcsaShiftedEstimator m τ ω) ^ 2 ∂(pcsaShiftedMeasure m 1)) -
          (∫ ω, pcsaShiftedEstimator m τ ω ∂(pcsaShiftedMeasure m 1)) ^ 2 = _
        rw [hint1, hint2, integral_add hv_int hμ2_int]; ring
      set c_bar := ∫ u, μSlice m u ∂μu
      have hvar_u_nn : 0 ≤ (∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2 := by
        have h1 : 0 ≤ ∫ u, (μSlice m u - c_bar) ^ 2 ∂μu := integral_nonneg fun _ ↦ sq_nonneg _
        have hsub_i : Integrable (fun u ↦ (μSlice m u) ^ 2 - (2 * c_bar) * μSlice m u) μu :=
          hμ2_int.sub (hμ_int.const_mul _)
        have hsq_exp : (fun u ↦ (μSlice m u - c_bar) ^ 2) =
            fun u ↦ ((μSlice m u) ^ 2 - (2 * c_bar) * μSlice m u) + c_bar ^ 2 := by ext u; ring
        rw [hsq_exp, integral_add hsub_i (integrable_const _),
          integral_sub hμ2_int (hμ_int.const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul] at h1
        linarith
      have hvar_u_le : (∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2 ≤
          ∫ u, (μSlice m u - 1) ^ 2 ∂μu := by
        have hsub_i : Integrable (fun u ↦ (μSlice m u) ^ 2 - 2 * μSlice m u) μu :=
          hμ2_int.sub (hμ_int.const_mul 2)
        have hsq_exp : (fun u ↦ (μSlice m u - 1) ^ 2) =
            fun u ↦ ((μSlice m u) ^ 2 - 2 * μSlice m u) + 1 := by ext u; ring
        rw [hsq_exp, integral_add hsub_i (integrable_const 1),
          integral_sub hμ2_int (hμ_int.const_mul 2), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        nlinarith [sq_nonneg (c_bar - 1)]
      have hm_var_u : (m : ℝ) * ((∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2) ≤ ε / 3 := by
        have h1 := mul_le_mul_of_nonneg_left hvar_u_le hmR.le
        rw [← integral_const_mul] at h1
        refine h1.trans ?_
        calc
          ∫ u, (m : ℝ) * (μSlice m u - 1) ^ 2 ∂μu ≤ ∫ _u, (ε / 3) ∂μu := by
            have hbase : Integrable (fun u ↦ (μSlice m u - 1) ^ 2) μu := by
              have hsub_i : Integrable (fun u ↦ (μSlice m u) ^ 2 - 2 * μSlice m u) μu :=
                hμ2_int.sub (hμ_int.const_mul 2)
              have hsq_exp : (fun u ↦ (μSlice m u - 1) ^ 2) =
                  fun u ↦ ((μSlice m u) ^ 2 - 2 * μSlice m u) + 1 := by ext u; ring
              rw [hsq_exp]; exact hsub_i.add (integrable_const 1)
            refine integral_mono_ae (hbase.const_mul (m : ℝ)) (integrable_const _) ?_
            filter_upwards [hu_ae] with u hu
            exact (hM1 m (by omega) u hu).2.2
          _ = ε / 3 := by simp
      have hm_v_diff : |(m : ℝ) * (∫ u, vSlice m u ∂μu) - pcsaLimVar τ| ≤ ε / 3 := by
        rw [← integral_const_mul]
        have hsub : ∫ u, (m : ℝ) * vSlice m u ∂μu - pcsaLimVar τ =
            ∫ u, ((m : ℝ) * vSlice m u - pcsaLimVar τ) ∂μu := by
          rw [integral_sub (hv_int.const_mul _) (integrable_const _), integral_const,
            probReal_univ, one_smul]
        rw [hsub]
        calc
          |∫ u, ((m : ℝ) * vSlice m u - pcsaLimVar τ) ∂μu|
              ≤ ∫ u, |(m : ℝ) * vSlice m u - pcsaLimVar τ| ∂μu := abs_integral_le_integral_abs
          _ ≤ ∫ _u, (ε / 3) ∂μu := by
                refine integral_mono_ae ((hv_int.const_mul _).sub (integrable_const _)).abs
                  (integrable_const _) ?_
                filter_upwards [hu_ae] with u hu
                exact (hM1 m (by omega) u hu).2.1
          _ = ε / 3 := by simp
      rw [Real.dist_eq, hvar_split, mul_add]
      have htri : |(m : ℝ) * ∫ u, vSlice m u ∂μu +
          (m : ℝ) * ((∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2) - pcsaLimVar τ| ≤
          |(m : ℝ) * ∫ u, vSlice m u ∂μu - pcsaLimVar τ| +
            |(m : ℝ) * ((∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2)| := by
        rw [show (m : ℝ) * ∫ u, vSlice m u ∂μu +
            (m : ℝ) * ((∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2) - pcsaLimVar τ =
            ((m : ℝ) * ∫ u, vSlice m u ∂μu - pcsaLimVar τ) +
              (m : ℝ) * ((∫ u, (μSlice m u) ^ 2 ∂μu) - c_bar ^ 2) by ring]
        exact abs_add_le _ _
      rw [abs_of_nonneg (mul_nonneg hmR.le hvar_u_nn)] at htri
      linarith
  -- Scale from `lam = 1` to arbitrary `lam > 0` via strict scale-invariance
  intro lam hlam
  constructor
  · refine (hlim1.1.const_mul lam).congr' ?_ |> fun h ↦ by simpa using h
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact ((hscale m (by omega)).integral_eq hlam).symm
  · refine hlim1.2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [(hscale m (by omega)).variance_eq hlam]
    have hlam_inv : lam ^ (-2 : ℝ) * lam ^ 2 = 1 := by
      rw [Real.rpow_neg hlam.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hlam.ne')
    calc
      (m : ℝ) * variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1)
          = (m : ℝ) * (lam ^ (-2 : ℝ) * lam ^ 2) *
              variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1) := by
            rw [hlam_inv, mul_one]
      _ = (m : ℝ) * lam ^ (-2 : ℝ) *
            (lam ^ 2 * variance (pcsaShiftedEstimator m τ) (pcsaShiftedMeasure m 1)) := by ring

end Papers.arxiv_2208_10578
