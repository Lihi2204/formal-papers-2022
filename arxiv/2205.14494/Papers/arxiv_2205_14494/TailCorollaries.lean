module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2205_14494.LowerBound
public import Papers.arxiv_2205_14494.UpperBound

import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Concentration Bounds and Tail Corollaries for Balls and Bins

This module formalizes the main concentration inequalities, phase-transition corollaries,
low-$\rho$ tightness chain, and uniform-distribution applications for throwing independent balls
into finite bins according to a categorical distribution `p`:

- **Two-sided binomial/collision sandwich**: `Papers.«arxiv-2205.14494».thm_main` and
  `Papers.«arxiv-2205.14494».thm_main_canonicalBallsMeasure` combine the binomial lower bound and
  collision upper bound for `maxLoad`.
- **Exponential tail bounds in $\rho_{m, k}$**: `Papers.«arxiv-2205.14494».cor_rho_tail_upper`,
  `Papers.«arxiv-2205.14494».binomial_lt_chernoff_rho`,
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_nat`, and
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_ceil`, together with the non-integer threshold
  counterexample `Papers.«arxiv-2205.14494».erratum_rho_tail_lower_noninteger_counterexample`.
- **Phase-transition bounds in $\rho_{m, k}$**: `Papers.«arxiv-2205.14494».cor_rho_phase_upper`,
  `Papers.«arxiv-2205.14494».cor_rho_phase_lower_nat`, and the non-integer threshold counterexample
  `Papers.«arxiv-2205.14494».erratum_rho_phase_lower_noninteger_counterexample`.
- **Unconditional concentration around $k^*$ and $m^*$**:
  `Papers.«arxiv-2205.14494».cor_tail_bounds_upper`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_lower`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_upper`, and
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_lower`.
- **Low-$\rho$ tightness and uniform-bin applications**:
  `Papers.«arxiv-2205.14494».maxLoad_low_rho_tightness`,
  `Papers.«arxiv-2205.14494».birthday_paradox_tail_bounds`,
  `Papers.«arxiv-2205.14494».ballsBinsRho_self_eq_one_iff`,
  `Papers.«arxiv-2205.14494».criticalLoad_uniformSimplex_le_of_mul_log_le`, and
  `Papers.«arxiv-2205.14494».erratum_uniform_log_rho_ne_one`.

## Main declarations

* `Papers.«arxiv-2205.14494».thm_main`, `Papers.«arxiv-2205.14494».thm_main_canonicalBallsMeasure`
* `Papers.«arxiv-2205.14494».cor_rho_tail_upper`,
  `Papers.«arxiv-2205.14494».binomial_lt_chernoff_rho`,
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_nat`,
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_ceil`,
  `Papers.«arxiv-2205.14494».erratum_rho_tail_lower_noninteger_counterexample`
* `Papers.«arxiv-2205.14494».cor_rho_phase_upper`,
  `Papers.«arxiv-2205.14494».cor_rho_phase_lower_nat`,
  `Papers.«arxiv-2205.14494».erratum_rho_phase_lower_noninteger_counterexample`
* `Papers.«arxiv-2205.14494».cor_tail_bounds_upper`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_lower`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_upper`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_lower`
* `Papers.«arxiv-2205.14494».maxLoad_low_rho_tightness`,
  `Papers.«arxiv-2205.14494».birthday_paradox_tail_bounds`,
  `Papers.«arxiv-2205.14494».ballsBinsRho_self_eq_one_iff`,
  `Papers.«arxiv-2205.14494».criticalLoad_uniformSimplex_le_of_mul_log_le`,
  `Papers.«arxiv-2205.14494».erratum_uniform_log_rho_ne_one`

## Source correspondence

Formalizes Section 1.1 (lines 91–147, 175–208) and Section 5 (Proofs of Corollaries,
lines 450–518) of `arXiv:2205.14494`
(`max-loaded-bin_fin.tex`):

* Theorem 1 (lines 91–97): `Papers.«arxiv-2205.14494».thm_main`,
  `Papers.«arxiv-2205.14494».thm_main_canonicalBallsMeasure`.
* Corollary 1 and Equation (8) (lines 105–113, 454–481):
  `Papers.«arxiv-2205.14494».cor_rho_tail_upper`,
  `Papers.«arxiv-2205.14494».binomial_lt_chernoff_rho`,
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_nat`,
  `Papers.«arxiv-2205.14494».cor_rho_tail_lower_ceil`,
  `Papers.«arxiv-2205.14494».erratum_rho_tail_lower_noninteger_counterexample`.
* Corollary 2 (lines 115–123, 483–491):
  `Papers.«arxiv-2205.14494».cor_rho_phase_upper`,
  `Papers.«arxiv-2205.14494».cor_rho_phase_lower_nat`,
  `Papers.«arxiv-2205.14494».erratum_rho_phase_lower_noninteger_counterexample`.
* Corollary 3 (lines 126–136, 493–514):
  `Papers.«arxiv-2205.14494».cor_tail_bounds_upper`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_lower`.
* Corollary 4 (lines 138–147, 516–518):
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_upper`,
  `Papers.«arxiv-2205.14494».cor_tail_bounds_waiting_lower`.
* Low-$\rho$ tightness and uniform-distribution examples (lines 179–188, 195–208):
  `Papers.«arxiv-2205.14494».maxLoad_low_rho_tightness`,
  `Papers.«arxiv-2205.14494».birthday_paradox_tail_bounds`,
  `Papers.«arxiv-2205.14494».ballsBinsRho_self_eq_one_iff`,
  `Papers.«arxiv-2205.14494».criticalLoad_uniformSimplex_le_of_mul_log_le`,
  `Papers.«arxiv-2205.14494».erratum_uniform_log_rho_ne_one`.

-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2205_14494

/-! ### Main two-sided sandwich bound -/

section MainTheorem

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

/-- Two-sided sandwich for the maximum bin load after `m` independent throws from a categorical
distribution `p`: the upper tail probability `P.real {ω | k ≤ maxLoad X m ω}` (`1 ≤ k`) lies
between the binomial tail `Bin(m, ‖p‖_k).real {j | k ≤ j}` and the expected `k`-way collision
bound `m.choose k * ‖p‖_k ^ k`. -/
theorem thm_main {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
        P.real {ω | k ≤ maxLoad X m ω} ∧
      P.real {ω | k ≤ maxLoad X m ω} ≤ (m.choose k : ℝ) * loadNorm p k ^ k :=
  ⟨prop_lower_bound hind hX m hk, prop_collision_upper hind hX m hk⟩

/-- Canonical product-space specialization of `thm_main` under `canonicalBallsMeasure p`. -/
theorem thm_main_canonicalBallsMeasure (p : Convexity.StdSimplex ℝ≥0 ι) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
        (canonicalBallsMeasure p).real {ω : ℕ → ι | k ≤ maxLoad (fun j x ↦ x j) m ω} ∧
      (canonicalBallsMeasure p).real {ω : ℕ → ι | k ≤ maxLoad (fun j x ↦ x j) m ω} ≤
        (m.choose k : ℝ) * loadNorm p k ^ k :=
  thm_main (iIndepFun_eval_canonicalBallsMeasure p) (hasLaw_eval_canonicalBallsMeasure p) m hk

end MainTheorem

/-! ### Exponential tail bounds in `ballsBinsRho` -/

section RhoTail

private lemma nat_choose_le_exp_mul_div_pow (m : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    (m.choose c : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (c : ℝ)) ^ c := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hfact_pos : (0 : ℝ) < c.factorial := Nat.cast_pos.mpr (Nat.factorial_pos c)
  have hterm_le : (c : ℝ) ^ c / (c.factorial : ℝ) ≤ Real.exp (c : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg c) (c + 1)
    have hmem : c ∈ Finset.range (c + 1) := Finset.mem_range.mpr (Nat.lt_succ_self c)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (c : ℝ) = Real.exp 1 ^ c := by
    rw [← Real.exp_nat_mul, mul_one]
  have hc_pow_le : (c : ℝ) ^ c ≤ Real.exp 1 ^ c * (c.factorial : ℝ) := by
    rw [hexp_pow] at hterm_le
    exact (div_le_iff₀ hfact_pos).mp hterm_le
  have hdesc_nat : m.choose c * c.factorial ≤ m ^ c := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m c
  have hdesc : (m.choose c : ℝ) * (c.factorial : ℝ) ≤ (m : ℝ) ^ c := by
    exact_mod_cast hdesc_nat
  have hmul : (m.choose c : ℝ) * (c : ℝ) ^ c ≤ (Real.exp 1 * (m : ℝ)) ^ c := calc
    (m.choose c : ℝ) * (c : ℝ) ^ c
        ≤ (m.choose c : ℝ) * (Real.exp 1 ^ c * (c.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_pow_le (Nat.cast_nonneg _)
    _ = Real.exp 1 ^ c * ((m.choose c : ℝ) * (c.factorial : ℝ)) := by ring
    _ ≤ Real.exp 1 ^ c * (m : ℝ) ^ c :=
          mul_le_mul_of_nonneg_left hdesc (by positivity)
    _ = (Real.exp 1 * (m : ℝ)) ^ c := (mul_pow _ _ _).symm
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hc_pos c)).mpr hmul

/-- Upper tail bound on `maxLoad` in terms of `ballsBinsRho`: for `1 ≤ m`, real `1 ≤ k`, and
`ballsBinsRho m p k < 1 / Real.exp 1`,
`P.real {ω | k ≤ (maxLoad X m ω : ℝ)} ≤ Real.exp (-k * Real.log (1 / (e * ballsBinsRho m p k)))`.
-/
theorem cor_rho_tail_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ k)
    (hrho : ballsBinsRho m p k < 1 / Real.exp 1) :
    P.real {ω | k ≤ (maxLoad X m ω : ℝ)} ≤
      Real.exp (-k * Real.log (1 / (Real.exp 1 * ballsBinsRho m p k))) := by
  let c : ℕ := Nat.ceil k
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hc_le : k ≤ (c : ℝ) := Nat.le_ceil k
  have hc1 : 1 ≤ c := by exact_mod_cast hk.trans hc_le
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  have hset : {ω | k ≤ (maxLoad X m ω : ℝ)} = {ω | c ≤ maxLoad X m ω} := by
    ext ω
    simp [c, Nat.ceil_le]
  have hub := prop_collision_upper hind hX m hc1
  have hchoose := nat_choose_le_exp_mul_div_pow m hc1
  have hprod_le : (m.choose c : ℝ) * loadNorm p c ^ c ≤
      (Real.exp 1 * ballsBinsRho m p c) ^ c := by
    calc
      (m.choose c : ℝ) * loadNorm p c ^ c
          ≤ (Real.exp 1 * (m : ℝ) / (c : ℝ)) ^ c * loadNorm p c ^ c :=
            mul_le_mul_of_nonneg_right hchoose (pow_nonneg (loadNorm_nonneg p c) c)
      _ = (Real.exp 1 * (m : ℝ) / (c : ℝ) * loadNorm p c) ^ c := (mul_pow _ _ _).symm
      _ = (Real.exp 1 * ballsBinsRho m p c) ^ c := by
            congr 1
            rw [ballsBinsRho_def]
            ring
  set u : ℝ := Real.exp 1 * ballsBinsRho m p c
  set v : ℝ := Real.exp 1 * ballsBinsRho m p k
  have hu_pos : 0 < u := mul_pos (Real.exp_pos 1) (ballsBinsRho_pos hm p hc_pos)
  have huv : u ≤ v :=
    mul_le_mul_of_nonneg_left (ballsBinsRho_antitone m p hk_pos hc_le) (Real.exp_pos 1).le
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hv_lt1 : v < 1 := by
    have hmul := mul_lt_mul_of_pos_left hrho (Real.exp_pos 1)
    rwa [mul_one_div_cancel (Real.exp_pos 1).ne'] at hmul
  have hv_exp : v ^ k = Real.exp (-k * Real.log (1 / v)) := by
    rw [Real.rpow_def_of_pos hv_pos, one_div, Real.log_inv]
    congr 1
    ring
  rw [hset]
  calc
    P.real {ω | c ≤ maxLoad X m ω} ≤ (m.choose c : ℝ) * loadNorm p c ^ c := hub
    _ ≤ u ^ c := hprod_le
    _ ≤ v ^ c := pow_le_pow_left₀ hu_pos.le huv c
    _ = v ^ (c : ℝ) := (Real.rpow_natCast v c).symm
    _ ≤ v ^ k := Real.rpow_le_rpow_of_exponent_ge hv_pos hv_lt1.le hc_le
    _ = Real.exp (-k * Real.log (1 / v)) := hv_exp

/-- Lower-tail Chernoff bound for `Bin(m, ‖p‖_k)` in terms of `ballsBinsRho`: for `1 ≤ m`, real
`1 ≤ k`, and `1 < ballsBinsRho m p k`,
`Bin(m, ‖p‖_k).real {j | (j : ℝ) < k} ≤ exp (-k * (ballsBinsRho m p k - log (e * ρ)))`. -/
theorem binomial_lt_chernoff_rho {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ k)
    (hrho : 1 < ballsBinsRho m p k) :
    Bin(m, loadNormToUnitInterval p k hk).real {j : ℕ | (j : ℝ) < k} ≤
      Real.exp (-k * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let α : unitInterval := loadNormToUnitInterval p k hk
  set p_b : ℝ := loadNorm p k
  have hp_pos : 0 < p_b := loadNorm_pos p hk_pos
  have hp_le1 : p_b ≤ 1 := loadNorm_le_one p hk
  have hkm : k < (m : ℝ) * p_b := by
    have h := hrho
    rwa [ballsBinsRho_def, one_lt_div hk_pos] at h
  rcases hp_le1.eq_or_lt with hp_eq1 | hp_lt1
  · have hα1 : α = 1 := Subtype.ext (by simp [α, p_b, hp_eq1])
    have hk_lt_m : k < (m : ℝ) := by simpa [hp_eq1] using hkm
    have hdisj : Disjoint ({j : ℕ | (j : ℝ) < k} : Set ℕ) ({m} : Set ℕ) := by
      rw [Set.disjoint_singleton_right]
      simp only [Set.mem_ofPred_eq, not_lt]
      exact hk_lt_m.le
    have hsing : Bin(m, α).real ({m} : Set ℕ) = 1 := by
      rw [binomial_real_self, hα1]
      simp
    have hle_compl : Bin(m, α).real {j : ℕ | (j : ℝ) < k} ≤ Bin(m, α).real ({m} : Set ℕ)ᶜ :=
      measureReal_mono (Disjoint.subset_compl_right hdisj)
    have hcompl0 : Bin(m, α).real ({m} : Set ℕ)ᶜ = 0 := by
      have hadd := measureReal_add_measureReal_compl (measurableSet_singleton m) (μ := Bin(m, α))
      rw [probReal_univ, hsing] at hadd
      linarith
    exact (hle_compl.trans_eq hcompl0).trans (Real.exp_pos _).le
  · let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, α)
    let Y : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    have hindY : iIndepFun Y μ :=
      iIndepFun_pi (X := fun (_ : Fin m) (x : ℕ) ↦ (x : ℝ))
        (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hmeasY : ∀ i ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (Y i) μ := fun i _ ↦
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ α) i).aemeasurable
    have hbddY : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun i _ ↦ by
        have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ α) i
        have hm_pred : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
          measurableSet_setOfPred.mp isClosed_Icc.measurableSet
        rw [hlaw.ae_iff hm_pred, ae_iff]
        exact bernoulliMeasure_apply_of_notMem_of_notMem α isClosed_Icc.measurableSet.compl
          (by simp) (by simp)
    have hmeanY : ((Finset.univ : Finset (Fin m)).card : ℝ) * p_b ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Y i ω ∂μ := by
      have hcoord : ∀ i : Fin m, ∫ ω, Y i ω ∂μ = p_b := fun i ↦ by
        simpa [α, p_b] using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
          (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ α) i)
      simp [hcoord]
    set q_b : ℝ := k / (m : ℝ)
    have hq_pos : 0 < q_b := div_pos hk_pos hm_pos
    have hqp : q_b ≤ p_b := (div_le_iff₀ hm_pos).mpr (by linarith)
    have hsum_law : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, α) μ := by
      have hindN : iIndepFun (fun i (ω : Fin m → ℕ) ↦ ω i) μ :=
        iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
      have hcoordN : ∀ i : Fin m, HasLaw (fun ω : Fin m → ℕ ↦ ω i) Ber((1 : ℕ), 0, α) μ :=
        fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ Ber((1 : ℕ), 0, α)) i).hasLaw
      simpa [Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindN hcoordN
    have hlt_le : Bin(m, α).real {j : ℕ | (j : ℝ) < k} ≤
        Bin(m, α).real {j : ℕ | (j : ℝ) ≤ k} :=
      measureReal_mono fun _ (hj : (_ : ℝ) < k) ↦ hj.le
    have hlaw_eq : Bin(m, α).real {j : ℕ | (j : ℝ) ≤ k} =
        μ.real {ω | ∑ i ∈ (Finset.univ : Finset (Fin m)), Y i ω ≤ q_b * (m : ℝ)} := by
      rw [← hsum_law.measureReal_eq (p := fun j : ℕ ↦ (j : ℝ) ≤ k) (.of_discrete)]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Y, Nat.cast_sum, q_b, div_mul_cancel₀ k hm_pos.ne']
    have hkl_tail :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
        hindY (s := Finset.univ) hmeasY hbddY hp_pos hp_lt1 hmeanY hq_pos.le hqp
    simp only [Finset.card_univ, Fintype.card_fin] at hkl_tail
    have hkl_lb := PaperLib.InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub
      hq_pos.le (hqp.trans hp_lt1.le) hp_pos hp_lt1
    have hrho_pos : 0 < ballsBinsRho m p k := zero_lt_one.trans hrho
    have hqp_div : q_b / p_b = (ballsBinsRho m p k)⁻¹ := by
      rw [ballsBinsRho_def]
      dsimp only [q_b, p_b]
      field_simp [hm_pos.ne', hp_pos.ne', hk_pos.ne']
    have hexp_rate :
        k * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k)) ≤
          (m : ℝ) * InformationTheory.binaryKLDiv q_b p_b := by
      have hmul_lb := mul_le_mul_of_nonneg_left hkl_lb hm_pos.le
      have halg : (m : ℝ) * (q_b * Real.log (q_b / p_b) + (p_b - q_b)) =
          k * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k)) := by
        have hmq : (m : ℝ) * q_b = k := mul_div_cancel₀ k hm_pos.ne'
        have hmp : (m : ℝ) * p_b = k * ballsBinsRho m p k := by
          rw [ballsBinsRho_def]
          dsimp only [p_b]
          field_simp [hk_pos.ne']
        rw [hqp_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hrho_pos.ne', Real.log_exp]
        calc
          (m : ℝ) * (q_b * -Real.log (ballsBinsRho m p k) + (p_b - q_b))
              = ((m : ℝ) * q_b) * -Real.log (ballsBinsRho m p k) +
                  ((m : ℝ) * p_b - (m : ℝ) * q_b) := by ring
          _ = k * -Real.log (ballsBinsRho m p k) + (k * ballsBinsRho m p k - k) := by
                rw [hmq, hmp]
          _ = k * (ballsBinsRho m p k - (1 + Real.log (ballsBinsRho m p k))) := by ring
      linarith
    calc
      Bin(m, α).real {j : ℕ | (j : ℝ) < k}
          ≤ Bin(m, α).real {j : ℕ | (j : ℝ) ≤ k} := hlt_le
      _ ≤ Real.exp (-(m : ℝ) * InformationTheory.binaryKLDiv q_b p_b) :=
            hlaw_eq.trans_le hkl_tail
      _ ≤ Real.exp (-k * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k))) := by
            apply Real.exp_le_exp.mpr
            linarith

/-- Lower tail bound on `maxLoad` for integer `k ≥ 1`: when `1 ≤ m` and
`1 < ballsBinsRho m p k`,
`1 - exp (-k * (ballsBinsRho m p k - log (e * ballsBinsRho m p k))) ≤ P.real {k ≤ maxLoad X m}`.
-/
theorem cor_rho_tail_lower_nat {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (hrho : 1 < ballsBinsRho m p k) :
    1 - Real.exp (-(k : ℝ) * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k))) ≤
      P.real {ω | k ≤ maxLoad X m ω} := by
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let α : unitInterval := loadNormToUnitInterval p k hkR
  have hlb := prop_lower_bound hind hX m hk
  have hchern := binomial_lt_chernoff_rho p hm hkR hrho
  have hcompl_eq : ({j : ℕ | (j : ℝ) < (k : ℝ)} : Set ℕ) = ({j : ℕ | k ≤ j} : Set ℕ)ᶜ := by
    ext j
    simp
  have hadd := measureReal_add_measureReal_compl (s := {j : ℕ | k ≤ j}) measurableSet_Ici
    (μ := Bin(m, α))
  rw [probReal_univ, ← hcompl_eq] at hadd
  linarith

/-- Ceiling-adjusted lower tail bound on `maxLoad` for arbitrary real `1 ≤ k` whenever
`1 < ballsBinsRho m p (Nat.ceil k)`. -/
theorem cor_rho_tail_lower_ceil {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ k)
    (hrho : 1 < ballsBinsRho m p (Nat.ceil k)) :
    1 - Real.exp (-(Nat.ceil k : ℝ) *
        (ballsBinsRho m p (Nat.ceil k) -
          Real.log (Real.exp 1 * ballsBinsRho m p (Nat.ceil k)))) ≤
      P.real {ω | k ≤ (maxLoad X m ω : ℝ)} := by
  have hc1 : 1 ≤ Nat.ceil k := by exact_mod_cast hk.trans (Nat.le_ceil k)
  have hset : {ω | k ≤ (maxLoad X m ω : ℝ)} = {ω | Nat.ceil k ≤ maxLoad X m ω} := by
    ext ω
    simp [Nat.ceil_le]
  rw [hset]
  exact cor_rho_tail_lower_nat hind hX hm hc1 hrho

/-- Counterexample showing that the exponential lower bound on `P.real {ω | k ≤ maxLoad X m ω}` in
terms of `ballsBinsRho m p k` can fail for non-integer real `k ≥ 1`: on `uniformSimplex 16` with
`m = 4` balls and `k = 11 / 10`, all standard hypotheses (`2 ≤ 16`, `1 ≤ 4`, `1 ≤ k`, and
`1 < ballsBinsRho 4 p k`) hold, yet
`P.real {ω | k ≤ (maxLoad X 4 ω : ℝ)} < 1 - exp (-k * (ρ - log (e * ρ)))`. -/
theorem erratum_rho_tail_lower_noninteger_counterexample :
    let p := uniformSimplex 16
    let P := canonicalBallsMeasure p
    let k : ℝ := 11 / 10
    let rho : ℝ := ballsBinsRho 4 p k
    2 ≤ Fintype.card (Fin 16) ∧
      1 ≤ (4 : ℕ) ∧
      (1 : ℝ) ≤ k ∧
      1 < rho ∧
      P.real {ω : ℕ → Fin 16 | k ≤ (maxLoad (fun j x ↦ x j) 4 ω : ℝ)} <
        1 - Real.exp (-k * (rho - Real.log (Real.exp 1 * rho))) := by
  let p := uniformSimplex 16
  let P := canonicalBallsMeasure p
  let k : ℝ := 11 / 10
  let rho : ℝ := ballsBinsRho 4 p k
  have hk1 : (1 : ℝ) ≤ k := by norm_num [k]
  have hk_pos : 0 < k := by norm_num [k]
  have hrho_gt : (5 / 2 : ℝ) < rho := by
    have hpow_lt : (11 / 16 : ℝ) ^ (11 : ℕ) < (1 / 16 : ℝ) := by norm_num
    have h11_rpow : (11 / 16 : ℝ) < (16 : ℝ) ^ (1 / k - 1) := by
      have hexp_eq : 1 / k - 1 = -(1 / 11 : ℝ) := by norm_num [k]
      have hinv_eq : (16 : ℝ) ^ (-(1 / 11 : ℝ)) = (1 / 16 : ℝ) ^ (1 / 11 : ℝ) := by
        rw [one_div (16 : ℝ), Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
      rw [hexp_eq, hinv_eq]
      have h1 : ((11 / 16 : ℝ) ^ (11 : ℕ)) ^ (1 / 11 : ℝ) < (1 / 16 : ℝ) ^ (1 / 11 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) hpow_lt (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hrho_eq : rho = (40 / 11 : ℝ) * (16 : ℝ) ^ (1 / k - 1) := by
      dsimp only [rho]
      rw [ballsBinsRho_def, loadNorm_uniformSimplex_rpow_sub 16 hk_pos]
      norm_num [k]
      ring
    rw [hrho_eq]
    linarith
  have hrho1 : 1 < rho := by linarith
  have hrho_pos : 0 < rho := by linarith
  have hub_prob : P.real {ω : ℕ → Fin 16 | k ≤ (maxLoad (fun j x ↦ x j) 4 ω : ℝ)} ≤ 3 / 8 := by
    have hset : {ω : ℕ → Fin 16 | k ≤ (maxLoad (fun j x ↦ x j) 4 ω : ℝ)} =
        {ω : ℕ → Fin 16 | 2 ≤ maxLoad (fun j x ↦ x j) 4 ω} := by
      have hceil2 : Nat.ceil k = 2 :=
        (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num [k], by norm_num [k]⟩
      ext ω; simp [← Nat.ceil_le, hceil2]
    rw [hset]
    have hcol := prop_collision_upper_canonicalBallsMeasure p 4 (by decide : 1 ≤ 2)
    have hnorm2 : ((4 : ℕ).choose 2 : ℝ) * loadNorm p (2 : ℕ) ^ 2 = 3 / 8 := by
      have hpow : loadNorm p (2 : ℕ) ^ 2 = 1 / 16 := by
        rw [Nat.cast_ofNat, ← Real.rpow_two, loadNorm_uniformSimplex 16 zero_lt_two,
          Real.div_rpow (by norm_num) (by norm_num),
          ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
        norm_num
      have hc42 : (4 : ℕ).choose 2 = 6 := by decide
      rw [hc42, hpow]
      norm_num
    exact hcol.trans_eq hnorm2
  have hrate_gt : (1 / 2 : ℝ) < rho - Real.log (Real.exp 1 * rho) := by
    have hexp_gt : (5 / 2 : ℝ) < Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum; linarith
    have hlog52 : Real.log (5 / 2 : ℝ) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
    have hlog_diff : Real.log rho - Real.log (5 / 2 : ℝ) ≤ rho - 5 / 2 := by
      rw [← Real.log_div hrho_pos.ne' (by norm_num)]
      have hsub := Real.log_le_sub_one_of_pos (div_pos hrho_pos (by norm_num : (0 : ℝ) < 5 / 2))
      linarith
    rw [Real.log_mul (Real.exp_pos 1).ne' hrho_pos.ne', Real.log_exp]; linarith
  have hexp_lt : Real.exp (-k * (rho - Real.log (Real.exp 1 * rho))) < 5 / 8 := by
    have hkx : (11 / 20 : ℝ) < k * (rho - Real.log (Real.exp 1 * rho)) := by
      dsimp only [k]; linarith
    have hexp_11_20 : (8 / 5 : ℝ) < Real.exp (11 / 20 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 20) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum; linarith
    have hexp_neg : Real.exp (-(11 / 20 : ℝ)) < 5 / 8 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact hexp_11_20)
    exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp_neg
  exact ⟨by simp, by decide, hk1, hrho1, by linarith⟩

end RhoTail

/-! ### Phase-transition bounds in `ballsBinsRho` -/

section RhoPhase

private lemma exp_two_gt_729_div_100 : (729 / 100 : ℝ) < Real.exp 2 := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hsq : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith

private lemma sub_log_exp_mul_ge_of_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r * (1 - 1 / a) - Real.log a ≤ r - Real.log (Real.exp 1 * r) := by
  have hr_eq : r = a * (r / a) := (mul_div_cancel₀ r ha.ne').symm
  have hsub := Real.log_le_sub_one_of_pos (div_pos hr ha)
  have hlog_r : Real.log r ≤ Real.log a + r / a - 1 := by
    conv_lhs => rw [hr_eq]
    rw [Real.log_mul ha.ne' (div_pos hr ha).ne']
    linarith
  rw [Real.log_mul (Real.exp_pos 1).ne' hr.ne', Real.log_exp, mul_sub, mul_one, mul_one_div]
  linarith

private lemma half_le_sub_log_exp_mul {x : ℝ} (hx : Real.exp 2 ≤ x) :
    x / 2 ≤ x - Real.log (Real.exp 1 * x) := by
  have he2_gt6 : (6 : ℝ) < Real.exp 2 := by linarith [exp_two_gt_729_div_100]
  have hx_pos : 0 < x := by linarith
  have h := sub_log_exp_mul_ge_of_pos (Real.exp_pos 2) hx_pos
  rw [Real.log_exp] at h
  have hinv : 1 / Real.exp 2 ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) he2_gt6.le
  nlinarith

/-- Upper phase-transition bound: for `1 ≤ m`, real `1 ≤ k`, `δ ∈ (0, 1)`, and
`ballsBinsRho m p k ≤ δ ^ (1 / k) / e`, `P.real {ω | k ≤ (maxLoad X m ω : ℝ)} ≤ δ`. -/
theorem cor_rho_phase_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hrho : ballsBinsRho m p k ≤ δ ^ (1 / k) / Real.exp 1) :
    P.real {ω | k ≤ (maxLoad X m ω : ℝ)} ≤ δ := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hδk_lt1 : δ ^ (1 / k) < 1 := Real.rpow_lt_one hδ.1.le hδ.2 (one_div_pos.mpr hk_pos)
  have hrho_lt : ballsBinsRho m p k < 1 / Real.exp 1 :=
    hrho.trans_lt ((div_lt_div_iff_of_pos_right (Real.exp_pos 1)).mpr hδk_lt1)
  have htail := cor_rho_tail_upper hind hX hm hk hrho_lt
  set v : ℝ := Real.exp 1 * ballsBinsRho m p k
  have hv_pos : 0 < v := mul_pos (Real.exp_pos 1) (ballsBinsRho_pos hm p hk_pos)
  have hv_le : v ≤ δ ^ (1 / k) := by
    have hmul := mul_le_mul_of_nonneg_left hrho (Real.exp_pos 1).le
    rwa [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
  have hv_exp : Real.exp (-k * Real.log (1 / v)) = v ^ k := by
    rw [Real.rpow_def_of_pos hv_pos, one_div, Real.log_inv]
    congr 1
    ring
  calc
    P.real {ω | k ≤ (maxLoad X m ω : ℝ)}
        ≤ Real.exp (-k * Real.log (1 / v)) := htail
    _ = v ^ k := hv_exp
    _ ≤ (δ ^ (1 / k)) ^ k := Real.rpow_le_rpow hv_pos.le hv_le hk_pos.le
    _ = δ := by rw [← Real.rpow_mul hδ.1.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]

/-- Lower phase-transition bound for integer `k ≥ 1`: when `1 ≤ m`, `δ ∈ (0, 1)`, and
`max (e ^ 2) (2 * log (1 / δ ^ (1 / k))) ≤ ballsBinsRho m p k`,
`1 - δ ≤ P.real {ω | k ≤ maxLoad X m ω}`. -/
theorem cor_rho_phase_lower_nat {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hrho : max (Real.exp 2) (2 * Real.log (1 / δ ^ (1 / (k : ℝ)))) ≤ ballsBinsRho m p k) :
    1 - δ ≤ P.real {ω | k ≤ maxLoad X m ω} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he2_le : Real.exp 2 ≤ ballsBinsRho m p k := (le_max_left _ _).trans hrho
  have hlog_le : 2 * Real.log (1 / δ ^ (1 / (k : ℝ))) ≤ ballsBinsRho m p k :=
    (le_max_right _ _).trans hrho
  have hrho1 : 1 < ballsBinsRho m p k := by
    linarith [exp_two_gt_729_div_100]
  have htail := cor_rho_tail_lower_nat hind hX hm hk hrho1
  have hhalf := half_le_sub_log_exp_mul he2_le
  have hrate : Real.log (1 / δ ^ (1 / (k : ℝ))) ≤
      ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k) := by linarith
  have hexp_le :
      Real.exp (-(k : ℝ) *
          (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k))) ≤ δ := by
    have hmul : -(k : ℝ) * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k)) ≤
        Real.log δ := by
      have h1 : -(k : ℝ) * (ballsBinsRho m p k - Real.log (Real.exp 1 * ballsBinsRho m p k)) ≤
          -(k : ℝ) * Real.log (1 / δ ^ (1 / (k : ℝ))) := by nlinarith
      have h2 : -(k : ℝ) * Real.log (1 / δ ^ (1 / (k : ℝ))) = Real.log δ := by
        rw [one_div, Real.log_inv, Real.log_rpow hδ.1]
        field_simp [hk_pos.ne']
      exact h1.trans_eq h2
    exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hδ.1)
  linarith

/-- Counterexample showing that the phase-transition lower bound on
`P.real {ω | k ≤ maxLoad X m ω}` can fail for non-integer real `k ≥ 1`: on `uniformSimplex 256`
with `m = 12` balls, `k = 101 / 100`, and `δ = 1 / 2`, all standard hypotheses (`2 ≤ 256`, `1 ≤ 12`,
`1 ≤ k`, `δ ∈ (0, 1)`, and `max (e ^ 2) (2 * log (1 / δ ^ (1 / k))) ≤ ballsBinsRho 12 p k`) hold,
yet `P.real {ω | k ≤ (maxLoad X 12 ω : ℝ)} < 1 - δ`. -/
theorem erratum_rho_phase_lower_noninteger_counterexample :
    let p := uniformSimplex 256
    let P := canonicalBallsMeasure p
    let k : ℝ := 101 / 100
    let δ : ℝ := 1 / 2
    let rho : ℝ := ballsBinsRho 12 p k
    2 ≤ Fintype.card (Fin 256) ∧
      1 ≤ (12 : ℕ) ∧
      (1 : ℝ) ≤ k ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      max (Real.exp 2) (2 * Real.log (1 / δ ^ (1 / k))) ≤ rho ∧
      P.real {ω : ℕ → Fin 256 | k ≤ (maxLoad (fun j x ↦ x j) 12 ω : ℝ)} < 1 - δ := by
  let p := uniformSimplex 256
  let P := canonicalBallsMeasure p
  let k : ℝ := 101 / 100
  let δ : ℝ := 1 / 2
  let rho : ℝ := ballsBinsRho 12 p k
  have hk1 : (1 : ℝ) ≤ k := by norm_num [k]
  have hk_pos : 0 < k := by norm_num [k]
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by simp [δ]; norm_num
  have hrho_gt10 : (10 : ℝ) < rho := by
    have h9_12 : (9 / 10 : ℝ) ^ (12 : ℕ) < (1 / 2 : ℝ) := by norm_num
    have h9_rpow : (9 / 10 : ℝ) < (1 / 2 : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 : ((9 / 10 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) < (1 / 2 : ℝ) ^ (1 / 12 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) h9_12 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have h_exp_mono : (1 / 2 : ℝ) ^ (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) ^ (8 / 101 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h256_eq : (256 : ℝ) ^ (1 / k - 1) = (1 / 2 : ℝ) ^ (8 / 101 : ℝ) := by
      have hexp_k : 1 / k - 1 = -(1 / 101 : ℝ) := by norm_num [k]
      have h256_pow : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
      rw [hexp_k, h256_pow, ← Real.rpow_mul (by norm_num),
        show (8 : ℝ) * -(1 / 101 : ℝ) = -(8 / 101 : ℝ) by ring,
        Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div]
    have hrho_eq : rho = (1200 / 101 : ℝ) * (256 : ℝ) ^ (1 / k - 1) := by
      dsimp only [rho]
      rw [ballsBinsRho_def, loadNorm_uniformSimplex_rpow_sub 256 hk_pos]
      norm_num [k]
      ring
    rw [hrho_eq, h256_eq]
    linarith
  have hmax_le : max (Real.exp 2) (2 * Real.log (1 / δ ^ (1 / k))) ≤ rho := by
    refine max_le ?_ ?_
    · have he1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he2_eq : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      have he2_lt9 : Real.exp 2 < 9 := by
        rw [he2_eq]
        nlinarith [Real.exp_pos 1]
      linarith
    · have hδk_ge : (1 / 2 : ℝ) ≤ δ ^ (1 / k) := by
        have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / k) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [k])
        simpa [δ] using h1
      have hδk_pos : 0 < δ ^ (1 / k) := Real.rpow_pos_of_pos (by norm_num [δ]) _
      have hinv_le2 : 1 / δ ^ (1 / k) ≤ 2 := by
        rw [div_le_iff₀ hδk_pos]
        linarith
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hlog_lt1 : Real.log (1 / δ ^ (1 / k)) < 1 :=
        (Real.log_lt_iff_lt_exp (div_pos one_pos hδk_pos)).mpr (hinv_le2.trans_lt h2_lt_e)
      linarith
  have hub_prob : P.real {ω : ℕ → Fin 256 | k ≤ (maxLoad (fun j x ↦ x j) 12 ω : ℝ)} ≤
      33 / 128 := by
    have hset : {ω : ℕ → Fin 256 | k ≤ (maxLoad (fun j x ↦ x j) 12 ω : ℝ)} =
        {ω : ℕ → Fin 256 | 2 ≤ maxLoad (fun j x ↦ x j) 12 ω} := by
      have hceil2 : Nat.ceil k = 2 :=
        (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num [k], by norm_num [k]⟩
      ext ω; simp [← Nat.ceil_le, hceil2]
    rw [hset]
    have hcol := prop_collision_upper_canonicalBallsMeasure p 12 (by decide : 1 ≤ 2)
    have hnorm2 : ((12 : ℕ).choose 2 : ℝ) * loadNorm p (2 : ℕ) ^ 2 = 33 / 128 := by
      have hpow : loadNorm p (2 : ℕ) ^ 2 = 1 / 256 := by
        rw [Nat.cast_ofNat, ← Real.rpow_two, loadNorm_uniformSimplex 256 zero_lt_two,
          Real.div_rpow (by norm_num) (by norm_num),
          ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
        norm_num
      have hc12 : (12 : ℕ).choose 2 = 66 := by decide
      rw [hc12, hpow]
      norm_num
    exact hcol.trans_eq hnorm2
  have h1_sub : (1 : ℝ) - δ = 1 / 2 := by norm_num [δ]
  exact ⟨by simp, by decide, hk1, hδ, hmax_le, by linarith⟩

end RhoPhase

/-! ### Concentration bounds around `criticalLoad` and `criticalBalls` -/

section ConcentrationBounds

/-- Upper concentration bound for `maxLoad` around `criticalLoad m p`: for `1 ≤ m` and
`δ ∈ (0, 1)`, `P.real {ω | (e / δ) * criticalLoad m p ≤ (maxLoad X m ω : ℝ)} ≤ δ`. -/
theorem cor_tail_bounds_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | (Real.exp 1 / δ) * criticalLoad m p ≤ (maxLoad X m ω : ℝ)} ≤ δ := by
  set k_star : ℝ := criticalLoad m p
  set k : ℝ := (Real.exp 1 / δ) * k_star
  have hk_star1 : 1 ≤ k_star := one_le_criticalLoad m p
  have hk_star_pos : 0 < k_star := zero_lt_one.trans_le hk_star1
  have he_gt1 : 1 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hfac_gt1 : 1 < Real.exp 1 / δ := (one_lt_div hδ.1).mpr (hδ.2.trans he_gt1)
  have hk_ge_star : k_star ≤ k := le_mul_of_one_le_left hk_star_pos.le hfac_gt1.le
  have hk1 : 1 ≤ k := hk_star1.trans hk_ge_star
  have hm_norm : (m : ℝ) * loadNorm p k_star = k_star := by
    have hdiv := criticalLoad_div_loadNorm_eq hm p
    have hpos := loadNorm_pos p hk_star_pos
    exact ((div_eq_iff hpos.ne').mp hdiv).symm
  have hrho_le_delta_e : ballsBinsRho m p k ≤ δ / Real.exp 1 := by
    rw [ballsBinsRho_def]
    calc
      (m : ℝ) * loadNorm p k / k
          ≤ (m : ℝ) * loadNorm p k_star / k :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (loadNorm_antitone p hk_star_pos hk_ge_star)
                (Nat.cast_nonneg m)) (zero_lt_one.trans_le hk1).le
      _ = k_star / ((Real.exp 1 / δ) * k_star) := by rw [hm_norm]
      _ = δ / Real.exp 1 := by
            field_simp [hk_star_pos.ne', hδ.1.ne', (Real.exp_pos 1).ne']
  have hdelta_pow : δ ≤ δ ^ (1 / k) := by
    have h1k_le1 : 1 / k ≤ 1 := div_le_one_of_le₀ hk1 (zero_le_one.trans hk1)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le h1k_le1
  have hrho : ballsBinsRho m p k ≤ δ ^ (1 / k) / Real.exp 1 :=
    hrho_le_delta_e.trans ((div_le_div_iff_of_pos_right (Real.exp_pos 1)).mpr hdelta_pow)
  exact cor_rho_phase_upper hind hX hm hk1 hδ hrho

private lemma binomial_lt_two_le_delta {m : ℕ} (hm : 1 ≤ m) (α : unitInterval) {M δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (he2 : Real.exp 2 ≤ M)
    (hlog : 2 * Real.log (1 / δ) ≤ M) (hmean : M < (m : ℝ) * (α : ℝ)) :
    Bin(m, α).real {j : ℕ | j < 2} ≤ δ := by
  set q : ℝ := (α : ℝ)
  have hq_nn : 0 ≤ q := α.2.1
  have hq_le1 : q ≤ 1 := α.2.2
  have hM_gt7 : (7 : ℝ) < M := by linarith [exp_two_gt_729_div_100]
  have hm_gt7 : (7 : ℝ) < m := by
    have hmq_le_m : (m : ℝ) * q ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) hq_le1
    linarith
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    linarith
  have hset : ({j : ℕ | j < 2} : Set ℕ) = ((Finset.range 2 : Finset ℕ) : Set ℕ) := by
    ext j; simp
  have hsum2 : Bin(m, α).real {j : ℕ | j < 2} =
      (1 - q) ^ m + (m : ℝ) * q * (1 - q) ^ (m - 1) := by
    rw [hset, ← sum_measureReal_singleton (Finset.range 2), Finset.sum_range_succ,
      Finset.sum_range_one, binomial_real_singleton, binomial_real_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_one_right, pow_one, q]
  rw [hsum2]
  rcases hq_le1.eq_or_lt with hq1 | hq_lt1
  · have hm_pos : m ≠ 0 := by omega
    have hm1_pos : m - 1 ≠ 0 := by omega
    rw [hq1, sub_self, zero_pow hm_pos, zero_pow hm1_pos]
    linarith [hδ.1]
  · set μ_m : ℝ := (m : ℝ) * q
    have hμ_gt7 : 7 < μ_m := hM_gt7.trans hmean
    have h1q_le : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_lt1.le
    have hpow_le : (1 - q) ^ (m - 1) ≤ Real.exp (1 - μ_m) := by
      have hp1 : (1 - q) ^ (m - 1) ≤ Real.exp (-q) ^ (m - 1) :=
        pow_le_pow_left₀ h1q_nn h1q_le (m - 1)
      have hp2 : Real.exp (-q) ^ (m - 1) = Real.exp (-(((m - 1 : ℕ) : ℝ) * q)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hexp_le : -(((m - 1 : ℕ) : ℝ) * q) ≤ 1 - μ_m := by
        rw [Nat.cast_sub hm, Nat.cast_one]
        dsimp only [μ_m]
        linarith
      exact (hp1.trans_eq hp2).trans (Real.exp_le_exp.mpr hexp_le)
    have hfac_le : (1 - q) ^ m + (m : ℝ) * q * (1 - q) ^ (m - 1) ≤
        (1 + μ_m) * Real.exp (1 - μ_m) := by
      have hm_split : m = (m - 1) + 1 := by omega
      have hrew : (1 - q) ^ m + (m : ℝ) * q * (1 - q) ^ (m - 1) =
          (1 - q + μ_m) * (1 - q) ^ (m - 1) := by
        conv_lhs =>
          lhs
          rw [hm_split, pow_succ]
        dsimp only [μ_m]
        ring
      rw [hrew]
      have h1 : 1 - q + μ_m ≤ 1 + μ_m := by linarith
      calc
        (1 - q + μ_m) * (1 - q) ^ (m - 1)
            ≤ (1 + μ_m) * (1 - q) ^ (m - 1) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg h1q_nn _)
        _ ≤ (1 + μ_m) * Real.exp (1 - μ_m) :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
    set t : ℝ := μ_m / 2 - 1
    have ht_gt : (5 / 2 : ℝ) < t := by dsimp only [t]; linarith
    have h1μ_le_expt : 1 + μ_m ≤ Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum
      have h1μ_eq : 1 + μ_m = 2 * t + 3 := by dsimp only [t]; ring
      have hpoly : 0 ≤ (t - 5 / 2) * (t ^ 2 + 11 / 2 * t + 31 / 4) := by positivity
      nlinarith
    have hexp_prod : (1 + μ_m) * Real.exp (1 - μ_m) ≤ Real.exp (-μ_m / 2) := by
      calc
        (1 + μ_m) * Real.exp (1 - μ_m)
            ≤ Real.exp t * Real.exp (1 - μ_m) :=
              mul_le_mul_of_nonneg_right h1μ_le_expt (Real.exp_pos _).le
        _ = Real.exp (-μ_m / 2) := by
              rw [← Real.exp_add]
              congr 1
              dsimp only [t]
              ring
    have hexp_delta : Real.exp (-μ_m / 2) ≤ δ := by
      have hlog_inv : -M / 2 ≤ Real.log δ := by
        rw [one_div, Real.log_inv] at hlog
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hδ.1).le
    exact hfac_le.trans (hexp_prod.trans hexp_delta)

/-- Lower concentration bound for `maxLoad` around `criticalLoad m p`: for `1 ≤ m` and
`δ ∈ (0, 1)`,
`1 - δ ≤ P.real {ω | criticalLoad m p / max (e ^ 2) (2 * log (1 / δ)) ≤ (maxLoad X m ω : ℝ)}`. -/
theorem cor_tail_bounds_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤
      P.real {ω | criticalLoad m p / max (Real.exp 2) (2 * Real.log (1 / δ)) ≤
        (maxLoad X m ω : ℝ)} := by
  have := hind.isProbabilityMeasure
  set k_star : ℝ := criticalLoad m p
  set M : ℝ := max (Real.exp 2) (2 * Real.log (1 / δ))
  set k_low : ℝ := k_star / M
  have he2_le_M : Real.exp 2 ≤ M := le_max_left _ _
  have hlog_le_M : 2 * Real.log (1 / δ) ≤ M := le_max_right _ _
  have hM_gt7 : (7 : ℝ) < M := by linarith [exp_two_gt_729_div_100]
  have hM_pos : 0 < M := by linarith
  have hk_star1 : 1 ≤ k_star := one_le_criticalLoad m p
  have hk_star_pos : 0 < k_star := zero_lt_one.trans_le hk_star1
  have hm_norm : (m : ℝ) * loadNorm p k_star = k_star := by
    have hdiv := criticalLoad_div_loadNorm_eq hm p
    exact ((div_eq_iff (loadNorm_pos p hk_star_pos).ne').mp hdiv).symm
  by_cases hk1 : k_low ≤ 1
  · have huniv : {ω | k_low ≤ (maxLoad X m ω : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1 : 1 ≤ maxLoad X 1 ω := by
        simpa using exists_le_maxLoad_pigeonhole X 1 ω
      have hm_le : 1 ≤ maxLoad X m ω := h1.trans (maxLoad_mono X hm ω)
      have hm_cast : (1 : ℝ) ≤ (maxLoad X m ω : ℝ) := by exact_mod_cast hm_le
      exact hk1.trans hm_cast
    rw [huniv, probReal_univ]
    linarith [hδ.1]
  push Not at hk1
  have hk_star_eq : k_star = M * k_low := by
    dsimp only [k_low]
    exact (mul_div_cancel₀ k_star hM_pos.ne').symm
  by_cases hk2 : k_low ≤ 2
  · have hceil2 : Nat.ceil k_low = 2 :=
      (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num; exact hk1, hk2⟩
    have hset : {ω | k_low ≤ (maxLoad X m ω : ℝ)} = {ω | 2 ≤ maxLoad X m ω} := by
      ext ω
      simp [← Nat.ceil_le, hceil2]
    rw [hset]
    let α : unitInterval := loadNormToUnitInterval p 2 (by norm_num)
    have hlb := prop_lower_bound hind hX m (by decide : 1 ≤ 2)
    have hk_star_gt7 : 7 < k_star := by nlinarith
    have hmean : M < (m : ℝ) * (α : ℝ) := by
      have hanti : loadNorm p k_star ≤ loadNorm p 2 :=
        loadNorm_antitone p zero_lt_two (by linarith)
      have hmul : k_star ≤ (m : ℝ) * loadNorm p 2 := by
        rw [← hm_norm]
        exact mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg m)
      have hgt : M < k_star := by nlinarith
      exact hgt.trans_le (by simpa [α] using hmul)
    have hlt2 := binomial_lt_two_le_delta hm α hδ he2_le_M hlog_le_M hmean
    have hcompl : ({j : ℕ | j < 2} : Set ℕ) = ({j : ℕ | 2 ≤ j} : Set ℕ)ᶜ := by ext j; simp
    have hadd := measureReal_add_measureReal_compl (s := {j : ℕ | 2 ≤ j}) measurableSet_Ici
      (μ := Bin(m, α))
    rw [probReal_univ, ← hcompl] at hadd
    have hlb' : Bin(m, α).real {j : ℕ | 2 ≤ j} ≤ P.real {ω | 2 ≤ maxLoad X m ω} := by
      simpa [α] using hlb
    linarith
  · push Not at hk2
    let c : ℕ := Nat.ceil k_low
    have hc_ge3 : 3 ≤ c := by
      by_contra hlt
      have hle2 : (c : ℝ) ≤ 2 := by exact_mod_cast (show c ≤ 2 by omega)
      linarith [Nat.le_ceil k_low]
    have hc1 : 1 ≤ c := by omega
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
    have hc_lt : (c : ℝ) < k_low + 1 := Nat.ceil_lt_add_one (by linarith)
    have hc_le_star : (c : ℝ) ≤ k_star := by nlinarith
    have hset : {ω | k_low ≤ (maxLoad X m ω : ℝ)} = {ω | c ≤ maxLoad X m ω} := by
      ext ω
      simp [c, Nat.ceil_le]
    rw [hset]
    set r : ℝ := ballsBinsRho m p c
    have hr_ge : M * k_low / (c : ℝ) ≤ r := by
      dsimp only [r]
      rw [← hk_star_eq, ← hm_norm, ballsBinsRho_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (loadNorm_antitone p hc_pos hc_le_star) (Nat.cast_nonneg m))
        hc_pos.le
    have hk_div_c : (2 / 3 : ℝ) < k_low / (c : ℝ) := by
      rw [lt_div_iff₀ hc_pos]
      have hc3 : (3 : ℝ) ≤ c := by exact_mod_cast hc_ge3
      linarith
    have hr_gt4 : 4 < r := by
      have h1 : (2 / 3 : ℝ) * M < M * (k_low / (c : ℝ)) := by nlinarith
      rw [← mul_div_assoc] at h1
      linarith
    have hr_gt1 : 1 < r := by linarith
    have htail := cor_rho_tail_lower_nat hind hX hm hc1 hr_gt1
    have hlog4_lt2 : Real.log 4 < 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_two_gt_729_div_100])
    have hr_pos : 0 < r := by linarith
    have hrate_r : r / 4 ≤ r - Real.log (Real.exp 1 * r) := by
      have h := sub_log_exp_mul_ge_of_pos (by norm_num : (0 : ℝ) < 4) hr_pos
      linarith
    have hc_rate : M / 2 ≤ (c : ℝ) * (r - Real.log (Real.exp 1 * r)) := by
      have h1 : (c : ℝ) * (r / 4) ≤ (c : ℝ) * (r - Real.log (Real.exp 1 * r)) :=
        mul_le_mul_of_nonneg_left hrate_r hc_pos.le
      have h2 : M * k_low / 4 ≤ (c : ℝ) * (r / 4) := by
        have hmul := mul_le_mul_of_nonneg_left hr_ge hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
        linarith
      have h3 : M / 2 ≤ M * k_low / 4 := by nlinarith
      exact h3.trans (h2.trans h1)
    have hexp_delta : Real.exp (-(c : ℝ) * (r - Real.log (Real.exp 1 * r))) ≤ δ := by
      have hlog_inv : -M / 2 ≤ Real.log δ := by
        rw [one_div, Real.log_inv] at hlog_le_M
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hδ.1).le
    linarith

/-- Upper bound on the lower tail of the waiting time `waitTime X k` (`1 ≤ k`): for any
`δ ∈ (0, 1)`, `P.real {ω | (waitTime X k ω : ℝ) ≤ (δ / e) * criticalBalls p k} ≤ δ`. -/
theorem cor_tail_bounds_waiting_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | (waitTime X k ω : ℝ) ≤ (δ / Real.exp 1) * criticalBalls p k} ≤ δ := by
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hm_star_pos : 0 < criticalBalls p k := zero_lt_one.trans_le (one_le_criticalBalls p hkR)
  set x : ℝ := (δ / Real.exp 1) * criticalBalls p k
  have hx_pos : 0 < x := mul_pos (div_pos hδ.1 (Real.exp_pos 1)) hm_star_pos
  let m : ℕ := Nat.floor x
  have hset : {ω | (waitTime X k ω : ℝ) ≤ x} = {ω | waitTime X k ω ≤ m} := by
    ext ω
    simp [m, Nat.le_floor_iff hx_pos.le]
  rw [hset]
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · have hempty : {ω | waitTime X k ω ≤ m} = ∅ := by
      ext ω
      simp only [hm0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hk.trans (le_waitTime X k ω)
    rw [hempty, measureReal_empty]
    exact hδ.1.le
  · rw [measureReal_waitTime_le_eq_maxLoad]
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hrho_le : ballsBinsRho m p k ≤ δ / Real.exp 1 := by
      rw [ballsBinsRho_eq_div_criticalBalls]
      exact (div_le_iff₀ hm_star_pos).mpr (by simpa [x, mul_comm] using hm_le)
    have hdelta_pow : δ ≤ δ ^ (1 / (k : ℝ)) := by
      have h1k_le1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hkR (zero_le_one.trans hkR)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le h1k_le1
    have hrho : ballsBinsRho m p k ≤ δ ^ (1 / (k : ℝ)) / Real.exp 1 :=
      hrho_le.trans ((div_le_div_iff_of_pos_right (Real.exp_pos 1)).mpr hdelta_pow)
    simpa only [Nat.cast_le] using cor_rho_phase_upper hind hX hm1 hkR hδ hrho

/-- Lower bound on the cumulative distribution of `waitTime X k` (`1 ≤ k`): for any `δ ∈ (0, 1)`,
`1 - δ ≤ P.real {ω | (waitTime X k ω : ℝ) ≤ max (e ^ 2) (2 * log (1 / δ)) * criticalBalls p k}`. -/
theorem cor_tail_bounds_waiting_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤
      P.real {ω | (waitTime X k ω : ℝ) ≤
        max (Real.exp 2) (2 * Real.log (1 / δ)) * criticalBalls p k} := by
  have := hind.isProbabilityMeasure
  set M : ℝ := max (Real.exp 2) (2 * Real.log (1 / δ))
  have he2_le_M : Real.exp 2 ≤ M := le_max_left _ _
  have hlog_le_M : 2 * Real.log (1 / δ) ≤ M := le_max_right _ _
  have hM_gt : (729 / 100 : ℝ) < M := exp_two_gt_729_div_100.trans_le he2_le_M
  rcases hk.eq_or_lt with rfl | hk2
  · have huniv : {ω | (waitTime X 1 ω : ℝ) ≤ M * criticalBalls p (1 : ℕ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, waitTime_one, Nat.cast_one,
        criticalBalls_one, mul_one]
      linarith
    rw [huniv, probReal_univ]
    linarith [hδ.1]
  · have hk2_nat : 2 ≤ k := hk2
    have hkR2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2_nat
    have hkR1 : (1 : ℝ) ≤ k := by linarith
    set m_star : ℝ := criticalBalls p k
    have hm_star2 : 2 ≤ m_star := hkR2.trans (le_criticalBalls p hkR1)
    have hm_star_pos : 0 < m_star := by linarith
    set x : ℝ := M * m_star
    have hx_gt14 : 14 < x := by dsimp only [x]; nlinarith
    let m : ℕ := Nat.floor x
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm_eq0 : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
      linarith
    have hset : {ω | (waitTime X k ω : ℝ) ≤ x} = {ω | waitTime X k ω ≤ m} := by
      ext ω
      simp [m, Nat.le_floor_iff (by linarith : 0 ≤ x)]
    rw [hset, measureReal_waitTime_le_eq_maxLoad]
    set r : ℝ := ballsBinsRho m p k
    have hr_gt_M : M - 1 / 2 < r := by
      have hr_eq : r = (m : ℝ) / m_star := ballsBinsRho_eq_div_criticalBalls m p k
      have hdiv_gt : M - 1 / m_star < (m : ℝ) / m_star := by
        rw [sub_div' hm_star_pos.ne']
        exact (div_lt_div_iff_of_pos_right hm_star_pos).mpr hm_gt
      have hinv_le : 1 / m_star ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hm_star2
      rw [hr_eq]
      linarith
    have hr_gt6 : 6 < r := by linarith
    have hr_gt1 : 1 < r := by linarith
    have htail := cor_rho_tail_lower_nat hind hX hm1 hk hr_gt1
    have hlog6_lt2 : Real.log 6 < 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_two_gt_729_div_100])
    have hr_pos : 0 < r := by linarith
    have hrate_M : M / 4 ≤ r - Real.log (Real.exp 1 * r) := by
      have h := sub_log_exp_mul_ge_of_pos (by norm_num : (0 : ℝ) < 6) hr_pos
      linarith
    have hk_rate : M / 2 ≤ (k : ℝ) * (r - Real.log (Real.exp 1 * r)) := by nlinarith
    have hexp_delta : Real.exp (-(k : ℝ) * (r - Real.log (Real.exp 1 * r))) ≤ δ := by
      have hlog_inv : -M / 2 ≤ Real.log δ := by
        rw [one_div, Real.log_inv] at hlog_le_M
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hδ.1).le
    linarith

end ConcentrationBounds

/-! ### Low-`ρ` tightness and uniform-distribution applications -/

section TightnessAndUniform

private lemma exp_neg_two_mul_le_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.exp (-2 * q) ≤ 1 - q := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * q) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  have hprod : 1 ≤ (1 - q) * Real.exp (2 * q) := by
    have hpoly : 1 ≤ (1 - q) * (1 + 2 * q + (2 * q) ^ 2 / 2) := by
      have h1 : (1 - q) * (1 + 2 * q + (2 * q) ^ 2 / 2) = 1 + q * (1 - 2 * q ^ 2) := by ring
      have h2 : 0 ≤ 1 - 2 * q ^ 2 := by nlinarith
      rw [h1]
      linarith [mul_nonneg hq0 h2]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hexp_inv : Real.exp (-2 * q) = (Real.exp (2 * q))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp_inv]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)

/-- Full five-inequality tightness chain in the low-`ρ` regime (`ballsBinsRho m p k ≤ 1 / 2` and
`loadNorm p k ≤ 1 / 2`, integer `1 ≤ k`):
`e ^ (-k) * C(m, k) * ‖p‖_k ^ k ≤ e ^ (-2 m ‖p‖_k) * C(m, k) * ‖p‖_k ^ k ≤
(1 - ‖p‖_k) ^ m * C(m, k) * ‖p‖_k ^ k ≤ Bin(m, ‖p‖_k).real {k} ≤
P.real {k ≤ maxLoad X m} ≤ C(m, k) * ‖p‖_k ^ k`. -/
theorem maxLoad_low_rho_tightness {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hrho : ballsBinsRho m p k ≤ 1 / 2) (hnorm : loadNorm p k ≤ 1 / 2) :
    let α := loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)
    let C := (m.choose k : ℝ) * loadNorm p k ^ k
    Real.exp (-(k : ℝ)) * C ≤ Real.exp (-2 * (m : ℝ) * loadNorm p k) * C ∧
      Real.exp (-2 * (m : ℝ) * loadNorm p k) * C ≤ (1 - loadNorm p k) ^ m * C ∧
      (1 - loadNorm p k) ^ m * C ≤ Bin(m, α).real {k} ∧
      Bin(m, α).real {k} ≤ P.real {ω | k ≤ maxLoad X m ω} ∧
      P.real {ω | k ≤ maxLoad X m ω} ≤ C := by
  let α : unitInterval := loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)
  set q : ℝ := loadNorm p k
  set C : ℝ := (m.choose k : ℝ) * q ^ k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq0 : 0 ≤ q := loadNorm_nonneg p k
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 k)
  have hmq_le : 2 * (m : ℝ) * q ≤ k := by
    rw [ballsBinsRho_def] at hrho
    have h := (div_le_iff₀ hk_pos).mp hrho
    dsimp only [q]
    linarith
  have hineq1 : Real.exp (-(k : ℝ)) * C ≤ Real.exp (-2 * (m : ℝ) * q) * C :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hC0
  have hineq2 : Real.exp (-2 * (m : ℝ) * q) * C ≤ (1 - q) ^ m * C := by
    have hpow_eq : Real.exp (-2 * (m : ℝ) * q) = Real.exp (-2 * q) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hq0 hnorm) m) hC0
  have hineq3 : (1 - q) ^ m * C ≤ Bin(m, α).real {k} := by
    by_cases hmk : m < k
    · have hchoose0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt hmk
      have hC_eq0 : C = 0 := by simp [C, hchoose0]
      rw [hC_eq0, mul_zero]
      exact measureReal_nonneg
    · have hkm : k ≤ m := Nat.le_of_not_lt hmk
      rw [binomial_real_singleton]
      have hpow_mono : (1 - q) ^ m ≤ (1 - q) ^ (m - k) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le m k)
      have hmul := mul_le_mul_of_nonneg_left hpow_mono hC0
      simpa only [α, coe_loadNormToUnitInterval, q, C, mul_comm ((1 - loadNorm p k) ^ m)]
        using hmul
  have hineq4 : Bin(m, α).real {k} ≤ P.real {ω | k ≤ maxLoad X m ω} := by
    have hsub : ({k} : Set ℕ) ⊆ {j : ℕ | k ≤ j} := by
      intro j hj
      rw [Set.mem_singleton_iff.mp hj]
      simp
    exact (measureReal_mono hsub).trans (prop_lower_bound hind hX m hk)
  exact ⟨hineq1, hineq2, hineq3, hineq4, prop_collision_upper hind hX m hk⟩

/-- Birthday-paradox (`k = 2`) formulas and two-sided waiting-time tail bound on `n ≥ 1` uniform
bins: `ballsBinsRho m (uniformSimplex n) 2 = m / (2 * √n)`,
`criticalBalls (uniformSimplex n) 2 = 2 * √n`, and for `δ ∈ (0, 1)`, `waitTime X 2` lies in
`[(2 * δ / e) * √n, max (2 * e ^ 2) (4 * log (1 / δ)) * √n]` with probability `≥ 1 - 2 * δ`. -/
theorem birthday_paradox_tail_bounds {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {P : Measure Ω} {X : ℕ → Ω → Fin n}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure (uniformSimplex n)) P)
    (m : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ballsBinsRho m (uniformSimplex n) 2 = (m : ℝ) / (2 * Real.sqrt n) ∧
      criticalBalls (uniformSimplex n) 2 = 2 * Real.sqrt n ∧
      1 - 2 * δ ≤
        P.real {ω | 2 * δ / Real.exp 1 * Real.sqrt n ≤ (waitTime X 2 ω : ℝ) ∧
          (waitTime X 2 ω : ℝ) ≤ max (2 * Real.exp 2) (4 * Real.log (1 / δ)) * Real.sqrt n} := by
  have := hind.isProbabilityMeasure
  let p := uniformSimplex n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hnorm2 : loadNorm p 2 = 1 / Real.sqrt n := by
    rw [loadNorm_uniformSimplex n zero_lt_two, ← Real.sqrt_eq_rpow]
    have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    conv_lhs =>
      rhs
      rw [hsq]
    field_simp [hsqrt_pos.ne']
  have hrho2 : ballsBinsRho m p 2 = (m : ℝ) / (2 * Real.sqrt n) := by
    rw [ballsBinsRho_def, hnorm2]
    field_simp [hsqrt_pos.ne']
  have hm_star : criticalBalls p 2 = 2 * Real.sqrt n := by
    rw [criticalBalls_def, hnorm2]
    field_simp [hsqrt_pos.ne']
  have hm_star_nat : criticalBalls p (2 : ℕ) = 2 * Real.sqrt n := by
    simpa using hm_star
  set L : ℝ := 2 * δ / Real.exp 1 * Real.sqrt n
  set U : ℝ := max (2 * Real.exp 2) (4 * Real.log (1 / δ)) * Real.sqrt n
  have hub := cor_tail_bounds_waiting_upper hind hX (by decide : 1 ≤ 2) hδ
  have hlb := cor_tail_bounds_waiting_lower hind hX (by decide : 1 ≤ 2) hδ
  have hL_eq : (δ / Real.exp 1) * criticalBalls p (2 : ℕ) = L := by
    rw [hm_star_nat]
    dsimp only [L]
    ring
  have hU_eq : max (Real.exp 2) (2 * Real.log (1 / δ)) * criticalBalls p (2 : ℕ) = U := by
    rw [hm_star_nat, ← mul_assoc, max_mul_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
    dsimp only [U]
    congr 2 <;> ring
  rw [hL_eq] at hub
  rw [hU_eq] at hlb
  let A : Set Ω := {ω | (waitTime X 2 ω : ℝ) < L}
  let B : Set Ω := {ω | U < (waitTime X 2 ω : ℝ)}
  have hA_sub : A ⊆ {ω | (waitTime X 2 ω : ℝ) ≤ L} :=
    fun _ (h : (_ : ℝ) < L) ↦ h.le
  have hA_le : P.real A ≤ δ := (measureReal_mono hA_sub).trans hub
  have hWT_meas : AEMeasurable (fun ω ↦ (waitTime X 2 ω : ℝ)) P :=
    (measurable_from_nat (α := ℝ)).comp_aemeasurable
      (aemeasurable_waitTime (fun j ↦ (hX j).aemeasurable) 2)
  have hU_null : NullMeasurableSet {ω | (waitTime X 2 ω : ℝ) ≤ U} P :=
    hWT_meas.nullMeasurableSet_preimage measurableSet_Iic
  have hB_le : P.real B ≤ δ := by
    have hB_compl : B = ({ω | (waitTime X 2 ω : ℝ) ≤ U})ᶜ := by ext ω; simp [B]
    have hadd := measureReal_add_measureReal_compl₀ hU_null
    rw [probReal_univ, ← hB_compl] at hadd
    linarith
  have hAB_null : NullMeasurableSet (A ∪ B) P :=
    (hWT_meas.nullMeasurableSet_preimage measurableSet_Iio).union
      (hWT_meas.nullMeasurableSet_preimage measurableSet_Ioi)
  have hAB_le : P.real (A ∪ B) ≤ 2 * δ := by
    have hunion := measureReal_union_le A B (μ := P)
    linarith
  have hcompl_AB : (A ∪ B)ᶜ = {ω | L ≤ (waitTime X 2 ω : ℝ) ∧ (waitTime X 2 ω : ℝ) ≤ U} := by
    ext ω
    simp [A, B, not_lt]
  have hadd_AB := measureReal_add_measureReal_compl₀ hAB_null
  rw [probReal_univ, hcompl_AB] at hadd_AB
  exact ⟨hrho2, hm_star, by linarith⟩

/-- In the classic `m = n` uniform balls-and-bins regime (`1 ≤ k`),
`ballsBinsRho n (uniformSimplex n) k = 1 ↔ k ^ k = n`. -/
theorem ballsBinsRho_self_eq_one_iff {n : ℕ} [NeZero n] {k : ℝ} (hk : 1 ≤ k) :
    ballsBinsRho n (uniformSimplex n) k = 1 ↔ k ^ k = (n : ℝ) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [ballsBinsRho_uniformSimplex n n hk_pos, mul_div_mul_left _ _ hn_pos.ne',
    div_eq_iff hk_pos.ne', one_mul]
  constructor
  · intro h
    have hp := congrArg (fun x : ℝ ↦ x ^ k) h
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hp
    exact hp.symm
  · intro h
    have hp := congrArg (fun x : ℝ ↦ x ^ (1 / k)) h
    rw [← Real.rpow_mul hk_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hp
    exact hp.symm

/-- For `2 ≤ n` uniform bins and any integer `m` with `n * log n ≤ m`, the critical load satisfies
`criticalLoad m (uniformSimplex n) ≤ e * m / n`. -/
theorem criticalLoad_uniformSimplex_le_of_mul_log_le {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hm : (n : ℝ) * Real.log n ≤ m) :
    criticalLoad m (uniformSimplex n) ≤ Real.exp 1 * (m : ℝ) / (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
  have hlogn_pos : 0 < Real.log n := hlog2_pos.trans_le hlogn_ge
  have hnlogn_gt1 : 1 < (n : ℝ) * Real.log n := by
    have hlog4_gt1 : 1 < 2 * Real.log 2 := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      rw [h4, ← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm_eq0 : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
    linarith
  set k : ℝ := Real.exp 1 * (m : ℝ) / (n : ℝ)
  have hm_div_ge : Real.log n ≤ (m : ℝ) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (by linarith)
  have he_gt1 : 1 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hk_ge_log : Real.log n ≤ k := by
    have h1 : 1 * Real.log n ≤ Real.exp 1 * ((m : ℝ) / (n : ℝ)) :=
      mul_le_mul he_gt1.le hm_div_ge hlogn_pos.le (Real.exp_pos 1).le
    simpa only [one_mul, k, mul_div_assoc] using h1
  have hk_pos : 0 < k := hlogn_pos.trans_le hk_ge_log
  rw [criticalLoad_le_iff hm1 (uniformSimplex n) k, loadNorm_uniformSimplex n hk_pos]
  have hn_rpow_le : (n : ℝ) ^ (1 / k) ≤ Real.exp 1 := by
    have h1 : (n : ℝ) ^ (1 / k) ≤ (n : ℝ) ^ (1 / Real.log n) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (one_div_le_one_div_of_le hlogn_pos hk_ge_log)
    have h2 : (n : ℝ) ^ (1 / Real.log n) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hn_pos, mul_one_div_cancel hlogn_pos.ne']
    exact h1.trans_eq h2
  have hn_rpow_pos : 0 < (n : ℝ) ^ (1 / k) := Real.rpow_pos_of_pos hn_pos _
  have hdiv_ge : Real.exp 1 * (m : ℝ) / Real.exp 1 ≤
      k / ((n : ℝ) ^ (1 / k) / (n : ℝ)) := by
    have hrew : k / ((n : ℝ) ^ (1 / k) / (n : ℝ)) =
        Real.exp 1 * (m : ℝ) / (n : ℝ) ^ (1 / k) := by
      dsimp only [k]
      field_simp [hn_pos.ne', hn_rpow_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) hn_rpow_pos hn_rpow_le
  rwa [mul_div_cancel_left₀ (m : ℝ) (Real.exp_pos 1).ne'] at hdiv_ge

/-- Evaluation of `ρ` under the uniform distribution at `m = n * log n` and `k = log n`:
for every `2 ≤ n`, `((n : ℝ) * log n) * loadNorm (uniformSimplex n) (log n) / log n = e ≠ 1`,
and at `n = 8, m = 16`, `ballsBinsRho 16 (uniformSimplex 8) (Real.log 8) ≠ 1`. -/
theorem erratum_uniform_log_rho_ne_one :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ((n : ℝ) * Real.log n) * loadNorm (uniformSimplex n) (Real.log n) / Real.log n =
          Real.exp 1 ∧
        ((n : ℝ) * Real.log n) * loadNorm (uniformSimplex n) (Real.log n) / Real.log n ≠ 1) ∧
      ballsBinsRho 16 (uniformSimplex 8) (Real.log 8) ≠ 1 := by
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨fun n _ hn ↦ ?_, ?_⟩
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hval :
        ((n : ℝ) * Real.log n) * loadNorm (uniformSimplex n) (Real.log n) / Real.log n =
          Real.exp 1 := by
      rw [loadNorm_uniformSimplex n hlogn_pos, Real.rpow_def_of_pos hn_pos,
        mul_one_div_cancel hlogn_pos.ne']
      field_simp [hn_pos.ne', hlogn_pos.ne']
    exact ⟨hval, hval.trans_ne (by linarith)⟩
  · have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hlog8_lt4 : Real.log 8 < 4 := by
      have hpow : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he_ge2 4
      norm_num at h16
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    have hrho8 : ballsBinsRho 16 (uniformSimplex 8) (Real.log 8) =
        2 * Real.exp 1 / Real.log 8 := by
      rw [ballsBinsRho_def, loadNorm_uniformSimplex 8 hlog8_pos, Nat.cast_ofNat, Nat.cast_ofNat,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8), mul_one_div_cancel hlog8_pos.ne']
      ring
    rw [hrho8]
    exact ne_of_gt ((one_lt_div hlog8_pos).mpr (by linarith))

end TightnessAndUniform

end Papers.arxiv_2205_14494
