module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Defs
public import Mathlib.Probability.StrongLaw

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Kernel.Invariance

/-!
# Section 4.3: Lemma 4 and Theorem 3 (Positive Recurrence Criterion)

Formalizes Section 4.3 and Theorem 3 of Fontes, Machado, and Schinazi (`arXiv:2211.14193v1`),
proving that the binomial catastrophe Markov chain `catastropheKernel ν` is positive recurrent
if and only if `E(ln Z) < +∞` (`HasFiniteLogInfluxMoment P (Z 1)`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2211_14193.lem_logmoment_iff`: series convergence criterion `E(ln Z_1) < +∞`.
* `Papers.arxiv_2211_14193.stationaryCatastropheMeasure`, `stationaryPGF`: stationary law `π`.
* `Papers.arxiv_2211_14193.thm3_isPositiveRecurrent_iff`: pos. recurrence iff `E(ln Z_1) < +∞`.
-/
public section
namespace Papers.arxiv_2211_14193
open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology unitInterval Function
private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
private lemma natCast_le_exp_log (n : ℕ) : (n : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn)]
private lemma measurable_log_natCast : Measurable (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    Measurable.of_discrete
/-- Tail-sum bound: if `E(ln Z_1) < +∞`, then `∑_{i=1}^∞ P(ln Z_i > c i) < ∞` for `c > 0`. -/
theorem tsum_prob_log_gt_lt_top_of_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω] {P :
    Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hident : ∀ i : ℕ, IdentDistrib (Z (i +
    1)) (Z 1) P P) (hZ : HasFiniteLogInfluxMoment P (Z 1)) {c : ℝ} (hc : 0 < c) : (∑' i : ℕ, P {ω
    | c * ((i + 1 : ℕ) : ℝ) < Real.log (Z (i + 1) ω : ℝ)}) < ∞ := by
  rw [hasFiniteLogInfluxMoment_iff] at hZ; let mΩ : MeasureSpace Ω := ⟨P⟩
  let X : Ω → ℝ := fun ω ↦ Real.log (Z 1 ω : ℝ) / c
  have hX_int : Integrable X P := hZ.div_const c
  have hX_nonneg : 0 ≤ X := fun _ ↦ div_nonneg (log_natCast_nonneg _) hc.le
  have htsum : (∑' j : ℕ, P {ω | X ω ∈ Set.Ioi (j : ℝ)}) < ∞ :=
    ProbabilityTheory.tsum_prob_mem_Ioi_lt_top (Ω := Ω) hX_int hX_nonneg
  have hshift : (∑' i : ℕ, P {ω | X ω ∈ Set.Ioi ((i + 1 : ℕ) : ℝ)}) ≤ ∑' j : ℕ, P {ω | X ω ∈
    Set.Ioi (j : ℝ)} := tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun j : ℕ ↦ P {ω |
    X ω ∈ Set.Ioi (j : ℝ)})
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun i ↦ ?_)) (lt_of_le_of_lt hshift htsum)
  have hlog : IdentDistrib (fun ω ↦ Real.log (Z (i + 1) ω : ℝ)) (fun ω ↦ Real.log (Z 1 ω : ℝ)) P P
    := (hident i).comp measurable_log_natCast
  have heq : P {ω | c * ((i + 1 : ℕ) : ℝ) < Real.log (Z (i + 1) ω : ℝ)} = P {ω | c * ((i + 1 : ℕ)
    : ℝ) < Real.log (Z 1 ω : ℝ)} := hlog.measure_mem_eq measurableSet_Ioi
  rw [heq]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, X]; exact (lt_div_iff₀'
    hc).symm
/-- First Borel-Cantelli step: when `E(ln Z_1) < +∞`, `P(ln Z_i > c i i.o.) = 0` for `c > 0`. -/
theorem measure_limsup_log_gt_eq_zero_of_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hident : ∀ i : ℕ, IdentDistrib (Z (i
    + 1)) (Z 1) P P) (hZ : HasFiniteLogInfluxMoment P (Z 1)) {c : ℝ} (hc : 0 < c) : P (limsup (fun
    i : ℕ ↦ {ω | c * ((i + 1 : ℕ) : ℝ) < Real.log (Z (i + 1) ω : ℝ)}) atTop) = 0 :=
    measure_limsup_atTop_eq_zero (tsum_prob_log_gt_lt_top_of_hasFiniteLogInfluxMoment hident hZ
    hc).ne
/-- If `E(ln Z_1) < +∞`, then for every `b ∈ (0, 1)`, almost surely `∑_{i ≥ 1} Z_i b^i < +∞`. -/
theorem ae_summable_mul_pow_of_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω] {P :
    Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hident : ∀ i : ℕ, IdentDistrib (Z (i +
    1)) (Z 1) P P) (hZ : HasFiniteLogInfluxMoment P (Z 1)) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ) * b ^ (i + 1)) := by
  have hlogb : Real.log b < 0 := Real.log_neg hb.1 hb.2
  set c : ℝ := -Real.log b / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hbc : (∑' i : ℕ, P {ω | c * ((i + 1 : ℕ) : ℝ) < Real.log (Z (i + 1) ω : ℝ)}) ≠ ∞ :=
    (tsum_prob_log_gt_lt_top_of_hasFiniteLogInfluxMoment hident hZ hc).ne
  filter_upwards [ae_eventually_notMem hbc] with ω hω
  have hgeom : Summable (fun i : ℕ ↦ (Real.exp (-c)) ^ (i + 1)) := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_; filter_upwards [hω] with i hi
  have hi' : Real.log (Z (i + 1) ω : ℝ) ≤ c * ((i + 1 : ℕ) : ℝ) := not_lt.mp hi
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.1.le _))]
  have hpow : b ^ (i + 1) = Real.exp (((i + 1 : ℕ) : ℝ) * Real.log b) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb.1, mul_comm]
  calc (Z (i + 1) ω : ℝ) * b ^ (i + 1)
      ≤ Real.exp (Real.log (Z (i + 1) ω : ℝ)) * Real.exp (((i + 1 : ℕ) : ℝ) * Real.log b) := by
        rw [hpow]; exact mul_le_mul_of_nonneg_right (natCast_le_exp_log _) (Real.exp_pos _).le
    _ = Real.exp (Real.log (Z (i + 1) ω : ℝ) + ((i + 1 : ℕ) : ℝ) * Real.log b) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp ((-c) * ((i + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcb : c + Real.log b = -c := by dsimp [c]; ring
        nlinarith
    _ = (Real.exp (-c)) ^ (i + 1) := by rw [← Real.exp_nat_mul, mul_comm]
private lemma ofReal_le_one_add_tsum_indicator {y : ℝ} (hy : 0 ≤ y) : ENNReal.ofReal y ≤ 1 + ∑' i
    : ℕ, if ((i + 1 : ℕ) : ℝ) ≤ y then (1 : ℝ≥0∞) else 0 := by
  set N := ⌊y⌋₊
  have hsum : (N : ℝ≥0∞) ≤ ∑' i : ℕ, if ((i + 1 : ℕ) : ℝ) ≤ y then (1 : ℝ≥0∞) else 0 := by
    calc (N : ℝ≥0∞) = ∑ i ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ i ∈ Finset.range N, if ((i + 1 : ℕ) : ℝ) ≤ y then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_le_sum fun i hi ↦ by
            have hiy : ((i + 1 : ℕ) : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_range.mp hi)).trans
              (Nat.floor_le hy)
            rw [ite_eq_left_iff.mpr fun h ↦ (h hiy).elim]
      _ ≤ ∑' i : ℕ, if ((i + 1 : ℕ) : ℝ) ≤ y then (1 : ℝ≥0∞) else 0 := sum_le_tsum (Finset.range N)
  calc ENNReal.ofReal y ≤ ENNReal.ofReal ((N : ℝ) + 1) :=
        ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one y).le
    _ = 1 + (N : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one, add_comm]
    _ ≤ 1 + ∑' i : ℕ, if ((i + 1 : ℕ) : ℝ) ≤ y then (1 : ℝ≥0∞) else 0 := add_le_add_right hsum 1
/-- If `E(ln Z_1) = +∞`, then for every `b ∈ (0, 1)`, `∑_{i ≥ 1} P(ln Z_i ≥ -i ln b) = +∞`. -/
theorem tsum_prob_log_ge_eq_top_of_not_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω] {P
    : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ1_meas : Measurable (Z 1)) (hident :
    ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P P) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : (∑' i : ℕ, P {ω | -((i + 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z
    (i + 1) ω : ℝ)}) = ∞ := by
  by_contra hne; apply hZ; rw [hasFiniteLogInfluxMoment_iff]; set c : ℝ := -Real.log b
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  let Y : Ω → ℝ := fun ω ↦ Real.log (Z 1 ω : ℝ) / c
  have hY_meas : Measurable Y := (measurable_log_natCast.comp hZ1_meas).div_const c
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun _ ↦ div_nonneg (log_natCast_nonneg _) hc.le
  have hset_eq (i : ℕ) : P {ω | ((i + 1 : ℕ) : ℝ) ≤ Y ω} = P {ω | -((i + 1 : ℕ) : ℝ) * Real.log b
    ≤ Real.log (Z (i + 1) ω : ℝ)} := by
    have hlog : IdentDistrib (fun ω ↦ Real.log (Z (i + 1) ω : ℝ)) (fun ω ↦ Real.log (Z 1 ω : ℝ)) P
      P := (hident i).comp measurable_log_natCast
    have h1 : P {ω | -((i + 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z (i + 1) ω : ℝ)} = P {ω | -((i +
      1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z 1 ω : ℝ)} := hlog.measure_mem_eq measurableSet_Ici
    rw [h1]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Y, c, le_div_iff₀ hc]; ring_nf
  have hlint : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ∞ := by
    have hbound (ω : Ω) : ENNReal.ofReal (Y ω) ≤ 1 + ∑' i : ℕ, {ω' | ((i + 1 : ℕ) : ℝ) ≤ Y
      ω'}.indicator (1 : Ω → ℝ≥0∞) ω := by
      have hind : (∑' i : ℕ, if ((i + 1 : ℕ) : ℝ) ≤ Y ω then (1 : ℝ≥0∞) else 0) = ∑' i : ℕ, {ω' |
        ((i + 1 : ℕ) : ℝ) ≤ Y ω'}.indicator (1 : Ω → ℝ≥0∞) ω := by
        refine tsum_congr fun i ↦ ?_; by_cases h : ((i + 1 : ℕ) : ℝ) ≤ Y ω
        · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, Set.indicator_of_mem h, Pi.one_apply]
        · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, Set.indicator_of_notMem h]
      rw [← hind]; exact ofReal_le_one_add_tsum_indicator (hY_nonneg ω)
    have hmeas_ind (i : ℕ) : Measurable ({ω' | ((i + 1 : ℕ) : ℝ) ≤ Y ω'}.indicator (1 : Ω → ℝ≥0∞))
      := measurable_const.indicator (measurableSet_Ici.preimage hY_meas)
    calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ∫⁻ ω, (1 + ∑' i : ℕ,
            {ω' | ((i + 1 : ℕ) : ℝ) ≤ Y ω'}.indicator (1 : Ω → ℝ≥0∞) ω) ∂P := lintegral_mono hbound
      _ = P Set.univ + ∑' i : ℕ, P {ω | ((i + 1 : ℕ) : ℝ) ≤ Y ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, lintegral_tsum fun i
            ↦ (hmeas_ind i).aemeasurable]; congr 1; exact tsum_congr fun i ↦
            lintegral_indicator_one (measurableSet_Ici.preimage hY_meas)
      _ < ∞ := by
          simp_rw [hset_eq]
          exact ENNReal.add_lt_top.mpr ⟨measure_lt_top P Set.univ, lt_top_iff_ne_top.mpr hne⟩
  have hY_int : Integrable Y P := ⟨hY_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt (lintegral_mono fun ω ↦ by rw [Real.norm_of_nonneg (hY_nonneg ω)]) hlint⟩
  refine (hY_int.const_mul c).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp [Y]; exact mul_div_cancel₀ _ hc.ne'
/-- Second Borel-Cantelli step in the proof of Lemma 4: when `(Z_{i+1})_{i ≥ 0}` are i.i.d. and
`E(ln Z_1) = +∞`, `P(ln Z_i ≥ -i ln b i.o.) = 1` for every `b ∈ (0, 1)`. -/
theorem measure_limsup_log_ge_eq_one_of_not_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace
    Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i : ℕ, Measurable (Z
    (i + 1))) (hindep : iIndepFun (fun i : ℕ ↦ Z (i + 1)) P) (hident : ∀ i : ℕ, IdentDistrib (Z (i
    + 1)) (Z 1) P P) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ)
    1) : P (limsup (fun i : ℕ ↦ {ω | -((i + 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z (i + 1) ω :
    ℝ)}) atTop) = 1 := by
  let s : ℕ → Set Ω := fun i ↦ {ω | -((i + 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z (i + 1) ω : ℝ)}
  have hsm (i : ℕ) : MeasurableSet (s i) := measurableSet_Ici.preimage
    (measurable_log_natCast.comp (hZ_meas i))
  have hs_indep : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hsm]; intro S
    have hpre (i : ℕ) : s i = (Z (i + 1)) ⁻¹' ((fun n : ℕ ↦ Real.log (n : ℝ)) ⁻¹' Set.Ici (-((i +
      1 : ℕ) : ℝ) * Real.log b)) := rfl
    simp_rw [hpre]; exact hindep.measure_inter_preimage_eq_mul S fun i _ ↦
      measurableSet_Ici.preimage measurable_log_natCast
  exact ProbabilityTheory.measure_limsup_eq_one hsm hs_indep
    (tsum_prob_log_ge_eq_top_of_not_hasFiniteLogInfluxMoment (hZ_meas 0) hident hZ hb)
/-- If `E(ln Z_1) = +∞`, then for every `b ∈ (0, 1)`, almost surely `∑_{i ≥ 1} Z_i b^i = +∞`. -/
theorem ae_not_summable_mul_pow_of_not_hasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω] {P
    : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i : ℕ, Measurable (Z (i +
    1))) (hindep : iIndepFun (fun i : ℕ ↦ Z (i + 1)) P) (hident : ∀ i : ℕ, IdentDistrib (Z (i +
    1)) (Z 1) P P) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    : ∀ᵐ ω ∂P, ¬ Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ) * b ^ (i + 1)) := by
  let s : ℕ → Set Ω := fun i ↦ {ω | -((i + 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (Z (i + 1) ω : ℝ)}
  have hsm (i : ℕ) : MeasurableSet (s i) := measurableSet_Ici.preimage
    (measurable_log_natCast.comp (hZ_meas i))
  have hmeas_limsup : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hsm i
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_limsup).mpr
    (measure_limsup_log_ge_eq_one_of_not_hasFiniteLogInfluxMoment hZ_meas hindep hident hZ hb))
  filter_upwards [hae] with ω hω hsum; rw [mem_limsup_iff_frequently_mem] at hω
  have hlogb : Real.log b < 0 := Real.log_neg hb.1 hb.2
  have hfreq : ∃ᶠ i : ℕ in atTop, 1 ≤ (Z (i + 1) ω : ℝ) * b ^ (i + 1) := by
    refine hω.mp (Eventually.of_forall fun i hi ↦ ?_); simp only [s, Set.mem_ofPred_eq] at hi
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hpos_rhs : 0 < -((i + 1 : ℕ) : ℝ) * Real.log b := by nlinarith
    have hZ_pos : 0 < (Z (i + 1) ω : ℝ) := by
      rcases eq_or_ne (Z (i + 1) ω) 0 with h0 | hne
      · exfalso; rw [h0, Nat.cast_zero, Real.log_zero] at hi; linarith
      · exact_mod_cast Nat.pos_of_ne_zero hne
    have hpow : b ^ (i + 1) = Real.exp (((i + 1 : ℕ) : ℝ) * Real.log b) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb.1, mul_comm]
    rw [← Real.exp_log hZ_pos, hpow, ← Real.exp_add, Real.one_le_exp_iff]; linarith
  have hev : ∀ᶠ i : ℕ in atTop, (Z (i + 1) ω : ℝ) * b ^ (i + 1) < 1 :=
    (tendsto_order.mp hsum.tendsto_atTop_zero).2 1 zero_lt_one
  exact hfreq (hev.mono fun _ hi ↦ not_le.mpr hi)
/-- For i.i.d. `(Z_i)_{i ≥ 1}`, `∑ Z_i b^i < ∞` a.s. on `(0, 1)` iff `E(ln Z_1) < +∞`. -/
theorem lem_logmoment_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hindep : iIndepFun (fun i : ℕ ↦ Z
    (i + 1)) P) (hident : ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P P) : (∀ b ∈ Set.Ioo (0 : ℝ) 1,
    ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ) * b ^ (i + 1))) ↔ HasFiniteLogInfluxMoment P
    (Z 1) := by
  refine ⟨fun hall ↦ ?_, fun hZ b hb ↦ ae_summable_mul_pow_of_hasFiniteLogInfluxMoment hident hZ hb⟩
  by_contra hnot
  have hb : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfalse : ∀ᵐ _ : Ω ∂P, False := by
    filter_upwards [hall (1 / 2) hb, ae_not_summable_mul_pow_of_not_hasFiniteLogInfluxMoment
      hZ_meas hindep hident hnot hb] with _ h1 h2; exact h2 h1
  rw [ae_iff] at hfalse
  have huniv : {a : Ω | ¬False} = Set.univ := by ext; simp
  rw [huniv] at hfalse
  exact IsProbabilityMeasure.ne_zero P (Measure.measure_univ_eq_zero.mp hfalse)
private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) : ∑ i ∈
    Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]
/-- The cumulative log-survival sum `W_i = ∑_{j=1}^i -ln β_j`. -/
noncomputable def cumLogSurvival {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := ∑ j ∈
    Finset.Icc 1 i, logSurvival β j ω
/-- Definitional unfolding of `cumLogSurvival`. -/
theorem cumLogSurvival_def {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : cumLogSurvival β i ω = ∑
    j ∈ Finset.Icc 1 i, logSurvival β j ω := by rfl
/-- At `i = 0`, `cumLogSurvival β 0 ω = 0`. -/
@[simp] theorem cumLogSurvival_zero {Ω : Type*} (β : ℕ → Ω → ℝ) (ω : Ω) : cumLogSurvival β 0 ω = 0
    := by simp [cumLogSurvival_def]
/-- Relation `meanLogSurvival β i ω = (i : ℝ)⁻¹ * cumLogSurvival β i ω`. -/
theorem meanLogSurvival_eq_inv_mul_cumLogSurvival {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    meanLogSurvival β i ω = (i : ℝ)⁻¹ * cumLogSurvival β i ω := by
  rw [meanLogSurvival_def, cumLogSurvival_def]
/-- When `β_j(ω) > 0` for `1 ≤ j ≤ i`, `forwardSurvivalProd β i ω = exp(-W_i)`. -/
theorem forwardSurvivalProd_eq_exp_neg_cumLogSurvival {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) {ω : Ω}
    (hpos : ∀ j ∈ Finset.Icc 1 i, 0 < β j ω) : forwardSurvivalProd β i ω = Real.exp
    (-cumLogSurvival β i ω) := by
  rw [cumLogSurvival_def]; simp only [logSurvival_apply, Finset.sum_neg_distrib, neg_neg]
  rw [Real.exp_sum, forwardSurvivalProd_def]
  exact Finset.prod_congr rfl fun j hj ↦ (Real.exp_log (hpos j hj)).symm
/-- The linear growth event `B_N = {W_i ≤ i(μ + 1) ∀ i ≥ N}`. -/
def linearGrowthEvent {Ω : Type*} (β : ℕ → Ω → ℝ) (μ : ℝ) (N : ℕ) : Set Ω := {ω | ∀ i ≥ N,
    cumLogSurvival β i ω ≤ (i : ℝ) * (μ + 1)}
/-- Definitional unfolding of `linearGrowthEvent`. -/
theorem linearGrowthEvent_def {Ω : Type*} (β : ℕ → Ω → ℝ) (μ : ℝ) (N : ℕ) : linearGrowthEvent β μ
    N = {ω | ∀ i ≥ N, cumLogSurvival β i ω ≤ (i : ℝ) * (μ + 1)} := by rfl
/-- Membership characterization for `linearGrowthEvent`. -/
@[simp] theorem mem_linearGrowthEvent_iff {Ω : Type*} (β : ℕ → Ω → ℝ) (μ : ℝ) (N : ℕ) (ω : Ω) : ω
    ∈ linearGrowthEvent β μ N ↔ ∀ i ≥ N, cumLogSurvival β i ω ≤ (i : ℝ) * (μ + 1) := by rfl
/-- Lower bound `1_{B_N} ∑_{i=N}^n Z_i exp(-i(μ + 1)) ≤ ∑_{i=1}^n Z_i β_{1,i}` for `1 ≤ N ≤ n`. -/
theorem indicator_linearGrowthEvent_mul_sum_le {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (μ : ℝ)
    {N n : ℕ} (hN : 1 ≤ N) {ω : Ω} (hpos : ∀ j ∈ Finset.Icc 1 n, 0 < β j ω) : (linearGrowthEvent β
    μ N).indicator (1 : Ω → ℝ) ω * ∑ i ∈ Finset.Icc N n, (Z i ω : ℝ) * Real.exp (-(i : ℝ) * (μ +
    1)) ≤ ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * forwardSurvivalProd β i ω := by
  have hsub : Finset.Icc N n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc hN le_rfl
  have hterm_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ (Z i ω : ℝ) * forwardSurvivalProd β i ω := by
    intro i hi; rw [forwardSurvivalProd_eq_exp_neg_cumLogSurvival β i (fun j hj ↦ hpos j
      (Finset.Icc_subset_Icc le_rfl (Finset.mem_Icc.mp hi).2 hj))]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hterm_nonneg i hi)
  by_cases hω : ω ∈ linearGrowthEvent β μ N
  · rw [Set.indicator_of_mem hω, Pi.one_apply, one_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [forwardSurvivalProd_eq_exp_neg_cumLogSurvival β i (fun j hj ↦ hpos j
      (Finset.Icc_subset_Icc le_rfl (Finset.mem_Icc.mp hi).2 hj))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    linarith [(mem_linearGrowthEvent_iff β μ N ω).mp hω i (Finset.mem_Icc.mp hi).1]
  · rw [Set.indicator_of_notMem hω, zero_mul]
    exact Finset.sum_nonneg fun i hi ↦ hterm_nonneg i (hsub hi)
private lemma cumLogSurvival_eq_sum_range {Ω : Type*} (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cumLogSurvival β n ω = ∑ k ∈ Finset.range n, -Real.log (β (k + 1) ω) := by
  rw [cumLogSurvival_def]; simp_rw [logSurvival_apply]
  exact sum_Icc_one_eq_sum_range (fun j ↦ -Real.log (β j ω)) n
/-- Strong Law of Large Numbers for `W̄_n = W_n / n`: under `HasFiniteLogEnvironmentMoment P (β 1)
μ` for an i.i.d. environment sequence `(β_j)_{j ≥ 1}`, `meanLogSurvival β n ω → μ` almost surely.
-/
theorem ae_tendsto_meanLogSurvival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → Ω → ℝ} {μ : ℝ} (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P)
    (hβ_ident : ∀ j : ℕ, IdentDistrib (β (j + 1)) (β 1) P P)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
    meanLogSurvival β n ω) atTop (𝓝 μ) := by
  rw [hasFiniteLogEnvironmentMoment_iff] at hμ
  let X : ℕ → Ω → ℝ := fun j ω ↦ -Real.log (β (j + 1) ω)
  have hX_indep : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦
    (hβ_indep.comp (fun _ x ↦ -Real.log x) (fun _ ↦ Real.measurable_log.neg)).indepFun hij
  have hX_ident (j : ℕ) : IdentDistrib (X j) (X 0) P P := (hβ_ident j).comp
    Real.measurable_log.neg
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hμ.1 hX_indep hX_ident] with ω hω
  have hμ_eq : ∫ x, X 0 x ∂P = μ := hμ.2.1.symm
  rw [hμ_eq] at hω; refine hω.congr fun n ↦ ?_
  dsimp [X]
  rw [meanLogSurvival_eq_inv_mul_cumLogSurvival, cumLogSurvival_eq_sum_range, div_eq_inv_mul]
/-- Almost-sure convergence of `1_{B_N} → 1` as `N → ∞`. -/
theorem ae_tendsto_indicator_linearGrowthEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → Ω → ℝ} {μ : ℝ} (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P)
    (hβ_ident : ∀ j : ℕ, IdentDistrib (β (j + 1)) (β 1) P P)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
    (linearGrowthEvent β μ N).indicator (1 : Ω → ℝ) ω) atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_meanLogSurvival hβ_indep hβ_ident hμ] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hω).2 (μ + 1) (by linarith))
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Ici_mem_atTop (max 1 N₀)] with N hN
  have hωN : ω ∈ linearGrowthEvent β μ N := by
    rw [mem_linearGrowthEvent_iff]; intro i hi
    have hi1 : 1 ≤ i := le_trans (le_max_left 1 N₀) (le_trans hN hi)
    have hlt := hN₀ i (le_trans (le_max_right 1 N₀) (le_trans hN hi))
    rw [meanLogSurvival_eq_inv_mul_cumLogSurvival] at hlt
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    have hmul := mul_lt_mul_of_pos_left hlt hi_pos
    rw [mul_inv_cancel_left₀ hi_pos.ne'] at hmul; exact hmul.le
  simp [hωN]
/-- When `E(ln Z_1) = +∞`, almost surely `∑_{i=0}^∞ Z_{i+1} ∏_{j=1}^i β_j = +∞`. -/
theorem ae_not_summable_influx_mul_forwardSurvivalProd_of_not_hasFiniteLogInfluxMoment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ}
    {μ : ℝ} (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P)
    (hβ_ident : ∀ j : ℕ, IdentDistrib (β (j + 1)) (β 1) P P)
    (hβ_Ioo : ∀ j ω, β (j + 1) ω ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1)))
    (hZ_indep : iIndepFun (fun i : ℕ ↦ Z (i + 1)) P) (hZ_ident : ∀ i : ℕ, IdentDistrib (Z (i + 1))
    (Z 1) P P) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) : ∀ᵐ ω ∂P, ¬ Summable (fun i : ℕ ↦ (Z (i
    + 1) ω : ℝ) * forwardSurvivalProd β i ω) := by
  have hμ_pos : 0 < μ := (hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ |>.2.2
  set b : ℝ := Real.exp (-(μ + 1))
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  filter_upwards [ae_tendsto_meanLogSurvival hβ_indep hβ_ident hμ,
    ae_not_summable_mul_pow_of_not_hasFiniteLogInfluxMoment hZ_meas hZ_indep hZ_ident hZ hb] with
    ω hω_slln hω_div hsum; apply hω_div
  have hev : ∀ᶠ i : ℕ in atTop, meanLogSurvival β (i + 1) ω < μ + 1 :=
    (tendsto_order.mp (hω_slln.comp (tendsto_add_atTop_nat 1))).2 (μ + 1) (by linarith)
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [hev] with i hi; rw [Real.norm_of_nonneg (by positivity)]
  have hpos_j : ∀ j ∈ Finset.Icc 1 (i + 1), 0 < β j ω := fun j hj ↦ by
    have hjk : (j - 1) + 1 = j := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1
    rw [← hjk]; exact (hβ_Ioo (j - 1) ω).1
  have hprod_le : forwardSurvivalProd β (i + 1) ω ≤ forwardSurvivalProd β i ω := by
    rw [forwardSurvivalProd_succ]; refine mul_le_of_le_one_right ?_ (hβ_Ioo i ω).2.le
    rw [forwardSurvivalProd_def]; exact Finset.prod_nonneg fun j hj ↦ (hpos_j j
      (Finset.Icc_subset_Icc le_rfl (Nat.le_succ i) hj)).le
  have hpow_le : b ^ (i + 1) ≤ forwardSurvivalProd β (i + 1) ω := by
    rw [forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β (Nat.le_add_left 1 i) hpos_j]
    dsimp [b]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left (hpow_le.trans hprod_le) (Nat.cast_nonneg _)
private lemma log_one_sub_le_neg {x : ℝ} (hx1 : x < 1) : Real.log (1 - x) ≤ -x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  exact (Real.log_le_log (by linarith) h1).trans (le_of_eq (Real.log_exp (-x)))
private lemma neg_div_le_log_one_sub {s x : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hx0 : 0 ≤ x) (hxs : x
    ≤ 1 - s) : -(x / s) ≤ Real.log (1 - x) := by
  have hs_pos : 0 < s := hs.1
  have hprod : 1 ≤ (1 - x) * Real.exp (x / s) := by
    have hexp : 1 + x / s ≤ Real.exp (x / s) := by linarith [Real.add_one_le_exp (x / s)]
    have h1x : 0 < 1 - x := by linarith [hs.1]
    have hxs_div : 0 ≤ (x / s) * (1 - s - x) := mul_nonneg (div_nonneg hx0 hs_pos.le) (by linarith)
    have hid : (1 - x) * (1 + x / s) = 1 + (x / s) * (1 - s - x) := by
      field_simp [hs_pos.ne']; ring
    exact (by linarith : 1 ≤ (1 - x) * (1 + x / s)).trans (mul_le_mul_of_nonneg_left hexp h1x.le)
  have hle : Real.exp (-(x / s)) ≤ 1 - x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
  calc -(x / s) = Real.log (Real.exp (-(x / s))) := (Real.log_exp _).symm
    _ ≤ Real.log (1 - x) := Real.log_le_log (Real.exp_pos _) hle
private lemma forwardSurvivalProd_mem_Ioc {Ω : Type*} {β : ℕ → Ω → ℝ} (hβ : ∀ j ω, β (j + 1) ω ∈
    Set.Ioo (0 : ℝ) 1) (i : ℕ) (ω : Ω) : forwardSurvivalProd β i ω ∈ Set.Ioc (0 : ℝ) 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [forwardSurvivalProd_succ]
    exact ⟨mul_pos ih.1 (hβ i ω).1, by nlinarith [ih.1, ih.2, (hβ i ω).1, (hβ i ω).2]⟩
private lemma measurable_forwardSurvivalProd {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Ω → ℝ}
    (hβ_meas : ∀ j : ℕ, Measurable (β (j + 1))) (k : ℕ) : Measurable (forwardSurvivalProd β k) :=
    by
  induction k with
  | zero =>
    have h0 : forwardSurvivalProd β 0 = fun _ ↦ (1 : ℝ) := funext (forwardSurvivalProd_zero β)
    rw [h0]; exact measurable_const
  | succ k ih =>
    have hsucc : forwardSurvivalProd β (k + 1) = fun ω ↦ forwardSurvivalProd β k ω * β (k + 1) ω
      := funext (forwardSurvivalProd_succ β k)
    rw [hsucc]; exact ih.mul (hβ_meas k)
private lemma measurable_influx_mul_log_one_sub {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Ω → ℝ} {Z
    : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i
    + 1))) (s : ℝ) (i : ℕ) : Measurable (fun ω ↦ (Z (i + 1) ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β i ω * (1 - s))) := (Measurable.of_discrete.comp (hZ_meas i)).mul
    (Real.measurable_log.comp (measurable_const.sub ((measurable_forwardSurvivalProd hβ_meas
    i).mul measurable_const)))
private lemma influx_mul_log_one_sub_nonpos {Ω : Type*} {β : ℕ → Ω → ℝ} (Z : ℕ → Ω → ℕ) (hβ_Ioo :
    ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) (ω : Ω) :
    (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s)) ≤ 0 := by
  have hp := forwardSurvivalProd_mem_Ioc hβ_Ioo i ω
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos
    (by nlinarith [hp.1, hp.2, hs.1, hs.2]) (by nlinarith [hp.1, hp.2, hs.1, hs.2]))
private lemma integrable_exp_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hle : ∀ ω, f ω ≤ 0) : Integrable
    (fun ω ↦ Real.exp (f ω)) P :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; exact hle ω)
/-- When `E(ln Z_1) = +∞`, `E[exp(∑_{i=1}^n Z_i ln(1 - β_{1,i}(1 - s)))] → 0` for `s ∈ (0, 1)`. -/
theorem tendsto_exp_sum_log_forwardSurvivalProd_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure
    Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} (hβ_meas : ∀ j : ℕ,
    Measurable (β (j + 1))) (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P) (hβ_ident : ∀ j : ℕ,
    IdentDistrib (β (j + 1)) (β 1) P P) (hβ_Ioo : ∀ j ω, β (j + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hμ :
    HasFiniteLogEnvironmentMoment P (β 1) μ) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hZ_indep
    : iIndepFun (fun i : ℕ ↦ Z (i + 1)) P) (hZ_ident : ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P
    P) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : Tendsto
    (fun n : ℕ ↦ ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β (i - 1) ω * (1 - s))) ∂P) atTop (𝓝 0) := by
  have hsum_range (n : ℕ) (ω : Ω) : ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β (i - 1) ω * (1 - s)) = ∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) *
    Real.log (1 - forwardSurvivalProd β i ω * (1 - s)) := by
    simpa only [Nat.add_sub_cancel] using sum_Icc_one_eq_sum_range
      (fun i ↦ (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd β (i - 1) ω * (1 - s))) n
  have hF_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ)
    * Real.log (1 - forwardSurvivalProd β (i - 1) ω * (1 - s)))) P := by
    simp_rw [hsum_range]; exact (Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun
      i _ ↦ measurable_influx_mul_log_one_sub hβ_meas hZ_meas s i)).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β (i - 1) ω * (1 - s)))‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, hsum_range]
    exact Finset.sum_nonpos fun i _ ↦ influx_mul_log_one_sub_nonpos Z hβ_Ioo hs i ω
  have hdiv := ae_not_summable_influx_mul_forwardSurvivalProd_of_not_hasFiniteLogInfluxMoment
    hβ_indep hβ_ident hβ_Ioo hμ hZ_meas hZ_indep hZ_ident hZ
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log
    (1 - forwardSurvivalProd β (i - 1) ω * (1 - s)))) atTop (𝓝 0) := by
    filter_upwards [hdiv] with ω hω
    have hnot_bdd : ¬ BddAbove (Set.range fun n : ℕ ↦ ∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) *
      forwardSurvivalProd β i ω) := fun hbdd ↦ hω (summable_of_sum_range_le (fun i ↦ mul_nonneg
      (Nat.cast_nonneg _) (forwardSurvivalProd_mem_Ioc hβ_Ioo i ω).1.le) (fun n ↦ le_ciSup hbdd
      n))
    have hmono : Monotone (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) *
      forwardSurvivalProd β i ω) := fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hmn) fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (forwardSurvivalProd_mem_Ioc hβ_Ioo i ω).1.le
    have hatTop := tendsto_atTop_atTop_of_monotone' hmono hnot_bdd
    have hupper (n : ℕ) : Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 -
      forwardSurvivalProd β (i - 1) ω * (1 - s))) ≤ Real.exp (-((1 - s) * ∑ i ∈ Finset.range n, (Z
      (i + 1) ω : ℝ) * forwardSurvivalProd β i ω)) := by
      rw [hsum_range, ← neg_mul, Finset.mul_sum]
      refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ ?_)
      have hprod := forwardSurvivalProd_mem_Ioc hβ_Ioo i ω
      have hx1 : forwardSurvivalProd β i ω * (1 - s) < 1 := by
        nlinarith [hprod.1, hprod.2, hs.1, hs.2]
      have hmul := mul_le_mul_of_nonneg_left (log_one_sub_le_neg hx1) (Nat.cast_nonneg (Z (i + 1)
        ω))
      linarith
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((1 - s) * ∑ i ∈ Finset.range n, (Z (i + 1) ω
      : ℝ) * forwardSurvivalProd β i ω))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by linarith [hs.2]) hatTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero (fun _ ↦
      (Real.exp_pos _).le) hupper
  simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    hF_meas (integrable_const 1) hF_bound hlim
private lemma measure_real_singleton_mul_pow_le_pgf (μ : Measure ℕ) [IsFiniteMeasure μ] {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : μ.real {k} * s ^ k ≤ pgf id μ s := by
  have hhas := hasSum_pgf μ (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  exact (hhas.summable.le_tsum k fun m _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs.1
    m)).trans (le_of_eq hhas.tsum_eq)
/-- If `pgf id ((κ ^ n) x₀) s → 0` for some `s ∈ (0, 1)`, then `((κ ^ n) x₀).real {k} → 0`. -/
theorem tendsto_pow_real_singleton_zero_of_tendsto_pgf_zero (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (x₀ : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hpgf : Tendsto (fun n : ℕ ↦ pgf id ((κ ^ n) x₀)
    s) atTop (𝓝 0)) (k : ℕ) : Tendsto (fun n : ℕ ↦ ((κ ^ n) x₀).real {k}) atTop (𝓝 0) := by
  have hub (n : ℕ) : ((κ ^ n) x₀).real {k} ≤ (s ^ k)⁻¹ * pgf id ((κ ^ n) x₀) s := by
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hs.1 k)]
    exact measure_real_singleton_mul_pow_le_pgf ((κ ^ n) x₀) ⟨hs.1.le, hs.2.le⟩ k
  have htop : Tendsto (fun n : ℕ ↦ (s ^ k)⁻¹ * pgf id ((κ ^ n) x₀) s) atTop (𝓝 0) := by
    simpa using hpgf.const_mul (s ^ k)⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ ↦
    measureReal_nonneg) hub
/-- For any Markov kernel `κ : Kernel ℕ ℕ`, if the return probabilities `((κ ^ n) x₀).real {x₀}`
tend to `0`, then `x₀` is not positive recurrent. -/
theorem not_isPositiveRecurrent_of_tendsto_pow_real_singleton_zero (κ : Kernel ℕ ℕ)
    [IsMarkovKernel κ] (x₀ : ℕ) (hret : Tendsto (fun n : ℕ ↦ ((κ ^ n) x₀).real {x₀}) atTop (𝓝 0))
    : ¬ κ.IsPositiveRecurrent x₀ := by
  intro hx₀; set π := (κ.meanReturnTime x₀)⁻¹ • κ.cycleOccupation x₀
  have hπ_prob : IsProbabilityMeasure π :=
    hx₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  have hπ_inv : κ.Invariant π := hx₀.invariant_inv_meanReturnTime_smul_cycleOccupation
  have hπ_x₀_pos : 0 < π {x₀} := by
    rw [smul_apply, smul_eq_mul, Kernel.cycleOccupation_singleton_self, mul_one]
    exact ENNReal.inv_pos.mpr hx₀.meanReturnTime_ne_top
  have hπ_real_pos : 0 < π.real {x₀} := ENNReal.toReal_pos hπ_x₀_pos.ne' (measure_ne_top π {x₀})
  have hbalance (n : ℕ) : ∫ x : ℕ, ((κ ^ n) x).real {x₀} ∂π = π.real {x₀} := by
    have hbind : ((κ ^ n) ∘ₘ π) {x₀} = π {x₀} := by rw [hπ_inv.pow_comp n]
    rw [Measure.real, ← hbind, Measure.bind_apply (measurableSet_singleton x₀) (κ ^
      n).aemeasurable, ← integral_toReal ((κ ^ n).measurable_coe (measurableSet_singleton
      x₀)).aemeasurable (Eventually.of_forall fun x ↦ measure_lt_top ((κ ^ n) x) {x₀})]; rfl
  have hae_tendsto : ∀ᵐ x : ℕ ∂π, Tendsto (fun n : ℕ ↦ ((κ ^ n) x).real {x₀}) atTop (𝓝 0) := by
    rw [ae_iff, ← Set.biUnion_of_singleton {x : ℕ | ¬ Tendsto (fun n : ℕ ↦ ((κ ^ n) x).real {x₀})
      atTop (𝓝 0)}]; refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun x hx ↦ ?_
    by_contra hx_pos; apply hx; rw [smul_apply, smul_eq_mul] at hx_pos
    have hocc_ne : κ.cycleOccupation x₀ {x} ≠ 0 := right_ne_zero_of_mul hx_pos
    rw [Kernel.cycleOccupation_apply_singleton] at hocc_ne
    have hterm : ∃ m : ℕ, markovChainLaw (Measure.dirac x₀) κ
        {w | w m = x ∧ (m : WithTop ℕ) < hittingAfter (fun k w ↦ w k) {x₀} 1 w} ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hocc_ne (tsum_eq_zero_iff.mpr hnone)
    obtain ⟨m, hm_ne⟩ := hterm
    have hm_le : markovChainLaw (Measure.dirac x₀) κ
        {w | w m = x ∧ (m : WithTop ℕ) < hittingAfter (fun k w ↦ w k) {x₀} 1 w} ≤
        ((κ ^ m) x₀) {x} := by
      calc markovChainLaw (Measure.dirac x₀) κ
            {w | w m = x ∧ (m : WithTop ℕ) < hittingAfter (fun k w ↦ w k) {x₀} 1 w}
          ≤ markovChainLaw (Measure.dirac x₀) κ ((fun w : ℕ → ℕ ↦ w m) ⁻¹' {x}) :=
            measure_mono (fun _ hw ↦ hw.1)
        _ = ((κ ^ m) x₀) {x} := by
            rw [← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton x),
              Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    have hm : 0 < ((κ ^ m) x₀) {x} := lt_of_lt_of_le (pos_iff_ne_zero.mpr hm_ne) hm_le
    have hhm_real : 0 < ((κ ^ m) x₀).real {x} := ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
    have hck (n : ℕ) : ((κ ^ n) x).real {x₀} ≤ (((κ ^ m) x₀).real {x})⁻¹ * ((κ ^ (m + n)) x₀).real
      {x₀} := by
      rw [inv_mul_eq_div, le_div_iff₀ hhm_real, mul_comm]
      have hle := Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m n x₀ x (s := {x₀})
      have := ENNReal.toReal_mono (measure_ne_top _ _) hle
      rwa [ENNReal.toReal_mul] at this
    have h1 : Tendsto (fun n : ℕ ↦ ((κ ^ (n + m)) x₀).real {x₀}) atTop (𝓝 0) := hret.comp
      (tendsto_add_atTop_nat m)
    have h1' : Tendsto (fun n : ℕ ↦ ((κ ^ (m + n)) x₀).real {x₀}) atTop (𝓝 0) :=
      h1.congr fun n ↦ by rw [Nat.add_comm]
    have hshift : Tendsto (fun n : ℕ ↦ (((κ ^ m) x₀).real {x})⁻¹ * ((κ ^ (m + n)) x₀).real {x₀})
      atTop (𝓝 0) := by simpa using h1'.const_mul (((κ ^ m) x₀).real {x})⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hshift (fun _ ↦
      measureReal_nonneg) hck
  have hint_tendsto : Tendsto (fun n : ℕ ↦ ∫ x : ℕ, ((κ ^ n) x).real {x₀} ∂π) atTop (𝓝 (∫ _ : ℕ,
    (0 : ℝ) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦
      Measurable.of_discrete.aestronglyMeasurable) (integrable_const 1) ?_ hae_tendsto
    refine fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  simp only [integral_zero, hbalance] at hint_tendsto
  linarith [tendsto_nhds_unique tendsto_const_nhds hint_tendsto]
/-- If `pgf id ((κ ^ n) x₀) s → 0` for some `s ∈ (0, 1)`, then `x₀` is not positive recurrent. -/
theorem not_isPositiveRecurrent_of_tendsto_pgf_zero (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] (x₀ : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hpgf : Tendsto (fun n : ℕ ↦ pgf id ((κ ^ n) x₀) s) atTop
    (𝓝 0)) : ¬ κ.IsPositiveRecurrent x₀ :=
    not_isPositiveRecurrent_of_tendsto_pow_real_singleton_zero κ x₀
    (tendsto_pow_real_singleton_zero_of_tendsto_pgf_zero κ x₀ hs hpgf x₀)
private lemma continuousOn_pgf_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] : ContinuousOn (pgf id μ)
    (Set.Icc (0 : ℝ) 1) := by
  have hsum : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ μ.real {n} * t ^ n) (pgf id μ t) := fun
    t ht ↦ hasSum_pgf μ (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  have hcont_tsum : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, μ.real {n} * t ^ n) (Set.Icc (0 : ℝ) 1) :=
    by
    refine continuousOn_tsum (f := fun n (t : ℝ) ↦ μ.real {n} * t ^ n)
      (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      (by simpa using (hasSum_pgf μ (t := 1) (by norm_num)).summable) fun n t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg ht.1 n))]
    exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ ht.1 ht.2)
  exact hcont_tsum.congr fun t ht ↦ (hsum t ht).tsum_eq.symm
/-- One-step PGF identity `pgf id (catastropheKernel ν ∘ₘ μ) s = ∫ q, s^q.2 pgf id μ (...) ∂ν`. -/
theorem pgf_catastropheKernel_comp (ν : Measure (unitInterval × ℕ)) [IsProbabilityMeasure ν] (μ :
    Measure ℕ) [IsFiniteMeasure μ] {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgf id
    (catastropheKernel ν ∘ₘ μ) s = ∫ q : unitInterval × ℕ, s ^ q.2 * pgf id μ (1 - (q.1 : ℝ) * (1
    - s)) ∂ν := by
  have hs_arg (q : unitInterval × ℕ) : 1 - (q.1 : ℝ) * (1 - s) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [unitInterval.nonneg q.1, unitInterval.le_one q.1, hs.1, hs.2]
  have hpgf_ofReal (ρ : Measure ℕ) [IsFiniteMeasure ρ] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (pgf id ρ t) = ∫⁻ y : ℕ, ENNReal.ofReal (t ^ y) ∂ρ := by
    rw [pgf_def]; simp only [id_eq]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ pow_nonneg ht.1 y)
      Measurable.of_discrete.aestronglyMeasurable, ENNReal.ofReal_toReal]
    refine ne_top_of_le_ne_top (measure_ne_top ρ Set.univ) ?_
    calc ∫⁻ y : ℕ, ENNReal.ofReal (t ^ y) ∂ρ
        ≤ ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂ρ := lintegral_mono fun _ ↦ by
          simpa using ENNReal.ofReal_le_ofReal (pow_le_one₀ ht.1 ht.2)
      _ = ρ Set.univ := by simp
  have hstep_ofReal (x : ℕ) (q : unitInterval × ℕ) : ∫⁻ y : ℕ, ENNReal.ofReal (s ^ y)
    ∂(catastropheStepMeasure x q) = ENNReal.ofReal (s ^ q.2) * ENNReal.ofReal ((1 - (q.1 : ℝ) * (1
    - s)) ^ x) := by
    rw [← hpgf_ofReal (catastropheStepMeasure x q) hs, pgf_catastropheStepMeasure, ←
      ENNReal.ofReal_mul (pow_nonneg hs.1 q.2)]; congr 2; ring
  have h_enn : ENNReal.ofReal (pgf id (catastropheKernel ν ∘ₘ μ) s) = ∫⁻ q : unitInterval × ℕ,
    ENNReal.ofReal (s ^ q.2 * pgf id μ (1 - (q.1 : ℝ) * (1 - s))) ∂ν := by
    rw [hpgf_ofReal (catastropheKernel ν ∘ₘ μ) hs, Measure.lintegral_bind (catastropheKernel
      ν).aemeasurable Measurable.of_discrete.aemeasurable]
    have h_inner (x : ℕ) : ∫⁻ y : ℕ, ENNReal.ofReal (s ^ y) ∂(catastropheKernel ν x) = ∫⁻ q :
      unitInterval × ℕ, ENNReal.ofReal (s ^ q.2) * ENNReal.ofReal ((1 - (q.1 : ℝ) * (1 - s)) ^ x)
      ∂ν := by
      rw [catastropheKernel_def, Measure.lintegral_bind (measurable_catastropheStepMeasure
        x).aemeasurable Measurable.of_discrete.aemeasurable]
      exact lintegral_congr fun q ↦ hstep_ofReal x q
    simp_rw [h_inner]; rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun q ↦ ?_; rw [lintegral_const_mul _ Measurable.of_discrete, ←
      hpgf_ofReal μ (hs_arg q), ENNReal.ofReal_mul (pow_nonneg hs.1 q.2)]
  have hrhs_nonneg (q : unitInterval × ℕ) : 0 ≤ s ^ q.2 * pgf id μ (1 - (q.1 : ℝ) * (1 - s)) := by
    refine mul_nonneg (pow_nonneg hs.1 q.2) ?_
    rw [pgf_def]; exact integral_nonneg fun y ↦ pow_nonneg (hs_arg q).1 y
  have hmeas_rhs : Measurable (fun q : unitInterval × ℕ ↦ s ^ q.2 * pgf id μ (1 - (q.1 : ℝ) * (1 -
    s))) := Measurable.mul (by fun_prop) (((continuousOn_pgf_Icc μ).comp_continuous (by fun_prop)
    hs_arg).measurable)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hrhs_nonneg)
    hmeas_rhs.aestronglyMeasurable, ← h_enn, ENNReal.toReal_ofReal]
  rw [pgf_def]; exact integral_nonneg fun y ↦ pow_nonneg hs.1 y
/-- The sample-path backward PGF integrand `(1 - β_{1,n+1}(1 - s))^{x₀} ∏_{i=1}^n (1 - β_{1,i}(1 -
s))^{Z_i}`. -/
noncomputable def backwardPGFRand {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (x₀ n : ℕ) (s : ℝ)
    (ω : Ω) : ℝ := (1 - forwardSurvivalProd β n ω * (1 - s)) ^ x₀ * ∏ i ∈ Finset.range n, (1 -
    forwardSurvivalProd β i ω * (1 - s)) ^ (Z (i + 1) ω)
/-- Definitional unfolding of `backwardPGFRand`. -/
theorem backwardPGFRand_def {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (x₀ n : ℕ) (s : ℝ) (ω : Ω)
    : backwardPGFRand β Z x₀ n s ω = (1 - forwardSurvivalProd β n ω * (1 - s)) ^ x₀ * ∏ i ∈
    Finset.range n, (1 - forwardSurvivalProd β i ω * (1 - s)) ^ (Z (i + 1) ω) := by rfl
private lemma forwardSurvivalProd_shift_mul {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    forwardSurvivalProd (fun j ↦ β (j + 1)) i ω * β 1 ω = forwardSurvivalProd β (i + 1) ω := by
  induction i with
  | zero => simp [forwardSurvivalProd_def]
  | succ i ih => rw [forwardSurvivalProd_succ, mul_right_comm, ih, ← forwardSurvivalProd_succ]
private lemma backwardPGFRand_succ {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (x₀ n : ℕ) (s : ℝ)
    (ω : Ω) : backwardPGFRand β Z x₀ (n + 1) s ω = s ^ (Z 1 ω) * backwardPGFRand (fun j ↦ β (j +
    1)) (fun j ↦ Z (j + 1)) x₀ n (1 - β 1 ω * (1 - s)) ω := by
  dsimp [backwardPGFRand]; rw [Finset.prod_range_succ', forwardSurvivalProd_zero]
  have h1 : 1 - 1 * (1 - s) = s := by ring
  have hshift (i : ℕ) : 1 - forwardSurvivalProd (fun j ↦ β (j + 1)) i ω * (1 - (1 - β 1 ω * (1 -
    s))) = 1 - forwardSurvivalProd β (i + 1) ω * (1 - s) := by
    have : 1 - (1 - β 1 ω * (1 - s)) = β 1 ω * (1 - s) := by ring
    rw [this, ← mul_assoc, forwardSurvivalProd_shift_mul]
  rw [h1]; simp_rw [hshift]; ring
private lemma integral_indepFun_mul {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → γ} (hU :
    Measurable U) (hV : Measurable V) (hUV : IndepFun U V P) {f : α → ℝ} {g : α → γ → ℝ} (hf :
    Measurable f) (hg : Measurable (Function.uncurry g)) (hbdd_f : ∀ a, ‖f a‖ ≤ 1) (hbdd_g : ∀ a
    c, ‖g a c‖ ≤ 1) : ∫ ω, f (U ω) * g (U ω) (V ω) ∂P = ∫ a, f a * (∫ ω', g a (V ω') ∂P) ∂(P.map
    U) := by
  let Ψ : α × γ → ℝ := fun p ↦ f p.1 * g p.1 p.2
  have hΨ_meas : Measurable Ψ := (hf.comp measurable_fst).mul hg
  have hprobU : IsProbabilityMeasure (P.map U) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have hprobV : IsProbabilityMeasure (P.map V) := ⟨by rw [Measure.map_apply hV MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have hΨ_int : Integrable Ψ ((P.map U).prod (P.map V)) := by
    refine Integrable.of_bound hΨ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    change ‖f p.1 * g p.1 p.2‖ ≤ 1; rw [norm_mul]
    nlinarith [hbdd_f p.1, hbdd_g p.1 p.2, norm_nonneg (g p.1 p.2)]
  calc ∫ ω, f (U ω) * g (U ω) (V ω) ∂P = ∫ p, Ψ p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
        (integral_map (hU.prodMk hV).aemeasurable hΨ_meas.aestronglyMeasurable).symm
    _ = ∫ p, Ψ p ∂((P.map U).prod (P.map V)) := by
        rw [hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable]
    _ = ∫ a, (∫ c, f a * g a c ∂(P.map V)) ∂(P.map U) := integral_prod Ψ hΨ_int
    _ = ∫ a, f a * (∫ ω', g a (V ω') ∂P) ∂(P.map U) := by
        refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
        have hmapV : ∫ c, g a c ∂(P.map V) = ∫ ω', g a (V ω') ∂P := integral_map hV.aemeasurable
          (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        exact (integral_const_mul (f a) (fun c ↦ g a c)).trans (congrArg (f a * ·) hmapV)
private lemma prod_mem_Icc {ι : Type*} (S : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ S, f i ∈ Set.Icc (0
    : ℝ) 1) : (∏ i ∈ S, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_Icc := hf a (Finset.mem_insert_self a S)
    have hS_Icc := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg ha_Icc.1 hS_Icc.1, by nlinarith [ha_Icc.1, ha_Icc.2, hS_Icc.1, hS_Icc.2]⟩
/-- The `n`-step PGF of `catastropheKernel ν` from `x₀` equals the expected backward product. -/
theorem pgf_pow_catastropheKernel_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ,
    Measurable (Z (i + 1))) (hβ_Icc : ∀ i ω, β (i + 1) ω ∈ Set.Icc (0 : ℝ) 1) (hindep : iIndepFun
    (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i +
    1) ω)) = ν.map (Prod.map Subtype.val id)) (x₀ n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (((catastropheKernel ν) ^ n) x₀) s = ∫ ω, backwardPGFRand β Z x₀ n s ω ∂P := by
  induction n generalizing β Z s with
  | zero =>
    have h0 : ((catastropheKernel ν) ^ 0 : Kernel ℕ ℕ) = Kernel.id := rfl
    rw [h0, Kernel.id_apply, pgf_def, integral_dirac]
    have hrand : (fun ω : Ω ↦ backwardPGFRand β Z x₀ 0 s ω) = fun _ ↦ s ^ x₀ := by
      ext ω; simp [backwardPGFRand]
    rw [hrand, integral_const]; simp
  | succ n ih =>
    have hpow : ((catastropheKernel ν) ^ (n + 1)) x₀ =
        catastropheKernel ν ∘ₘ (((catastropheKernel ν) ^ n) x₀) := by rw [pow_succ']; rfl
    rw [hpow, pgf_catastropheKernel_comp ν _ hs]; simp_rw [backwardPGFRand_succ]
    let X : ℕ → Ω → ℝ × ℕ := fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)
    have hX_meas (i : ℕ) : Measurable (X i) := (hβ_meas i).prodMk (hZ_meas i)
    let U : Ω → ℝ × ℕ := X 0
    let V : Ω → (Fin n → ℝ × ℕ) := fun ω k ↦ X (k.1 + 1) ω
    have hV_meas : Measurable V := measurable_pi_iff.mpr fun k ↦ hX_meas (k.1 + 1)
    have hUV_indep : IndepFun U V P := by
      let S : Finset ℕ := {0}
      let T : Finset ℕ := (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_singleton_left, Finset.mem_map]
        rintro ⟨k, _, hk⟩; exact Nat.succ_ne_zero k hk
      let φS : (S → ℝ × ℕ) → ℝ × ℕ := fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
      let φT : (T → ℝ × ℕ) → (Fin n → ℝ × ℕ) := fun g k ↦ g ⟨k.1 + 1, Finset.mem_map.mpr ⟨k.1,
        Finset.mem_range.mpr k.2, rfl⟩⟩
      have hφS : Measurable φS := measurable_pi_apply _
      have hφT : Measurable φT := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      exact (hindep.indepFun_finset S T hdisj hX_meas).comp hφS hφT
    let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_meas : Measurable clamp := hclamp_cont.measurable
    have hclamp_Icc (x : ℝ) : clamp x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left 0 _, max_le zero_le_one
      (min_le_left 1 x)⟩
    have hclamp_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp x = x := by
      dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    let f : ℝ × ℕ → ℝ := fun u ↦ s ^ u.2
    let g : (ℝ × ℕ) → (Fin n → ℝ × ℕ) → ℝ := fun u v ↦
      let s' := 1 - clamp u.1 * (1 - s)
      (1 - (∏ k : Fin n, clamp (v k).1) * (1 - s')) ^ x₀ * ∏ i : Fin n,
          (1 - (∏ j ∈ Finset.filter (· < i) Finset.univ, clamp (v j).1) * (1 - s')) ^ (v i).2
    have hf_meas' : Measurable f := Measurable.pow measurable_const measurable_snd
    have hg_meas : Measurable (Function.uncurry g) := by
      dsimp [Function.uncurry, g]
      have hs' : Measurable (fun p : (ℝ × ℕ) × (Fin n → ℝ × ℕ) ↦ 1 - clamp p.1.1 * (1 - s)) :=
        measurable_const.sub ((hclamp_meas.comp (measurable_fst.comp measurable_fst)).mul
        measurable_const)
      refine Measurable.mul ?_ ?_
      · refine Measurable.pow_const (measurable_const.sub (Measurable.mul ?_ (measurable_const.sub
          hs'))) x₀; exact Finset.measurable_prod Finset.univ fun k _ ↦ hclamp_meas.comp
          (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
      · refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
        refine Measurable.pow (measurable_const.sub (Measurable.mul ?_ (measurable_const.sub
          hs'))) (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
        exact Finset.measurable_prod _ fun j _ ↦ hclamp_meas.comp (measurable_fst.comp
          ((measurable_pi_apply j).comp measurable_snd))
    have hbdd_f (u : ℝ × ℕ) : ‖f u‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg hs.1 u.2)]; exact pow_le_one₀ hs.1 hs.2
    have hbdd_g (u : ℝ × ℕ) (v : Fin n → ℝ × ℕ) : ‖g u v‖ ≤ 1 := by
      have hs'_Icc : 1 - clamp u.1 * (1 - s) ∈ Set.Icc (0 : ℝ) 1 := by
        have hu := hclamp_Icc u.1; constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2]
      have hfactor_Icc (S : Finset (Fin n)) : 1 - (∏ k ∈ S, clamp (v k).1) * (1 - (1 - clamp u.1 *
        (1 - s))) ∈ Set.Icc (0 : ℝ) 1 := by
        have hp := prod_mem_Icc S fun k _ ↦ hclamp_Icc (v k).1
        constructor <;> nlinarith [hp.1, hp.2, hs'_Icc.1, hs'_Icc.2]
      have hpow_Icc : (1 - (∏ k : Fin n, clamp (v k).1) * (1 - (1 - clamp u.1 * (1 - s)))) ^ x₀ ∈
        Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg (hfactor_Icc Finset.univ).1 x₀, pow_le_one₀ (hfactor_Icc
        Finset.univ).1 (hfactor_Icc Finset.univ).2⟩
      have hprod_Icc : (∏ i : Fin n,
          (1 - (∏ j ∈ Finset.filter (· < i) Finset.univ, clamp (v j).1) *
            (1 - (1 - clamp u.1 * (1 - s)))) ^ (v i).2) ∈ Set.Icc (0 : ℝ) 1 :=
        prod_mem_Icc Finset.univ fun i _ ↦ ⟨pow_nonneg (hfactor_Icc _).1 (v i).2,
            pow_le_one₀ (hfactor_Icc _).1 (hfactor_Icc _).2⟩
      have hg_Icc : g u v ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hpow_Icc.1 hprod_Icc.1,
          by nlinarith [hpow_Icc.1, hpow_Icc.2, hprod_Icc.1, hprod_Icc.2]⟩
      rw [Real.norm_of_nonneg hg_Icc.1]; exact hg_Icc.2
    have hg_eq (u : ℝ × ℕ) (ω' : Ω) : g u (V ω') = backwardPGFRand (fun j ↦ β (j + 1)) (fun j ↦ Z
      (j + 1)) x₀ n (1 - clamp u.1 * (1 - s)) ω' := by
      dsimp [g, backwardPGFRand, V, X]
      have hprod_fin (m : ℕ) (hm : m ≤ n) : (∏ k : Fin n with k.1 < m, clamp (β (k.1 + 2) ω')) =
        forwardSurvivalProd (fun j ↦ β (j + 1)) m ω' := by
        rw [forwardSurvivalProd_def]
        refine Finset.prod_bij (fun (k : Fin n) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_Icc] at hj
          refine ⟨⟨j - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩, by simp only; omega⟩
        · intro k _; exact hclamp_eq (hβ_Icc (k.1 + 1) ω')
      have h1 : (∏ k : Fin n, clamp (β (k.1 + 2) ω')) = forwardSurvivalProd (fun j ↦ β (j + 1)) n
        ω' := by
        rw [← hprod_fin n le_rfl]; refine Finset.prod_congr (by ext k; simp) (fun _ _ ↦ rfl)
      rw [h1]; congr 1; rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (1 - forwardSurvivalProd (fun j
        ↦ β (j + 1)) i ω' * (1 - (1 - clamp u.1 * (1 - s)))) ^ Z (i + 2) ω')]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hflt : Finset.filter (· < i) Finset.univ =
          Finset.filter (fun k : Fin n ↦ k.1 < i.1) Finset.univ := rfl
      rw [hflt, hprod_fin i.1 i.2.le]
    have hpoint (ω : Ω) : s ^ (Z 1 ω) * backwardPGFRand (fun j ↦ β (j + 1)) (fun j ↦ Z (j + 1)) x₀
      n (1 - β 1 ω * (1 - s)) ω = f (U ω) * g (U ω) (V ω) := by
      rw [hg_eq]; dsimp [f, U, X]; rw [hclamp_eq (hβ_Icc 0 ω)]
    simp_rw [hpoint]
    rw [integral_indepFun_mul (hX_meas 0) hV_meas hUV_indep hf_meas' hg_meas hbdd_f hbdd_g]
    have hshift_indep : iIndepFun (fun i ω ↦ (β (i + 2) ω, Z (i + 2) ω)) P := hindep.precomp
      (add_left_injective 1)
    have hs'_arg (u : ℝ × ℕ) : 1 - clamp u.1 * (1 - s) ∈ Set.Icc (0 : ℝ) 1 := by
      have hu := hclamp_Icc u.1; constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2]
    have hinner (u : ℝ × ℕ) : ∫ ω', g u (V ω') ∂P = pgf id (((catastropheKernel ν) ^ n) x₀) (1 -
      clamp u.1 * (1 - s)) := by
      simp_rw [hg_eq]; exact (ih (fun i ↦ hβ_meas (i + 1)) (fun i ↦ hZ_meas (i + 1)) (fun i ↦
        hβ_Icc (i + 1)) hshift_indep (fun i ↦ hlaw (i + 1)) (hs'_arg u)).symm
    simp_rw [hinner]
    have hmeas_pgf : Measurable (fun u : ℝ × ℕ ↦ pgf id (((catastropheKernel ν) ^ n) x₀) (1 -
      clamp u.1 * (1 - s))) := ((continuousOn_pgf_Icc (((catastropheKernel ν) ^ n)
      x₀)).comp_continuous (continuous_const.sub ((hclamp_cont.comp continuous_fst).mul
      continuous_const)) hs'_arg).measurable
    have hmap_nu : ∫ a : ℝ × ℕ, f a * pgf id (((catastropheKernel ν) ^ n) x₀) (1 - clamp a.1 * (1
      - s)) ∂(ν.map (Prod.map Subtype.val id)) = ∫ q : unitInterval × ℕ, f ((q.1 : ℝ), q.2) * pgf
      id (((catastropheKernel ν) ^ n) x₀) (1 - clamp (q.1 : ℝ) * (1 - s)) ∂ν := integral_map
      (measurable_subtype_coe.prodMap measurable_id).aemeasurable (hf_meas'.mul
      hmeas_pgf).aestronglyMeasurable
    rw [hlaw 0, hmap_nu]; refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp [f]; rw [hclamp_eq ⟨unitInterval.nonneg q.1, unitInterval.le_one q.1⟩]
/-- Logarithmic form of the `n`-step PGF of `catastropheKernel ν`. -/
theorem pgf_pow_catastropheKernel_eq_exp_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ,
    Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun
    (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i +
    1) ω)) = ν.map (Prod.map Subtype.val id)) (x₀ n : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pgf id (((catastropheKernel ν) ^ n) x₀) s = ∫ ω, (1 - forwardSurvivalProd β n ω * (1 - s)) ^
    x₀ * Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd β (i - 1)
    ω * (1 - s))) ∂P := by
  have hIcc : ∀ i ω, β (i + 1) ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦ ⟨(hβ_Ioo i ω).1.le, (hβ_Ioo i
    ω).2.le⟩
  rw [pgf_pow_catastropheKernel_eq_prod hβ_meas hZ_meas hIcc hindep hlaw x₀ n ⟨hs.1.le, hs.2.le⟩]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp [backwardPGFRand]; congr 1; symm; rw [Real.exp_sum]; symm
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; simp only [Nat.add_sub_cancel]
    have hprod := forwardSurvivalProd_mem_Ioc hβ_Ioo i ω
    have hpos : 0 < 1 - forwardSurvivalProd β i ω * (1 - s) := by
      nlinarith [hprod.1, hprod.2, hs.1, hs.2]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
private lemma identDistrib_of_joint_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν :
    Measure (unitInterval × ℕ)} {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β
    (i + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i +
    1) ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (i : ℕ) : IdentDistrib (β (i + 1)) (β
    1) P P ∧ IdentDistrib (Z (i + 1)) (Z 1) P P := by
  constructor
  · refine ⟨(hβ_meas i).aemeasurable, (hβ_meas 0).aemeasurable, ?_⟩
    have h1 := congrArg (fun m : Measure (ℝ × ℕ) ↦ m.map Prod.fst) (hlaw i)
    have h0 := congrArg (fun m : Measure (ℝ × ℕ) ↦ m.map Prod.fst) (hlaw 0)
    rw [Measure.map_map measurable_fst ((hβ_meas i).prodMk (hZ_meas i))] at h1
    rw [Measure.map_map measurable_fst ((hβ_meas 0).prodMk (hZ_meas 0))] at h0
    exact h1.trans h0.symm
  · refine ⟨(hZ_meas i).aemeasurable, (hZ_meas 0).aemeasurable, ?_⟩
    have h1 := congrArg (fun m : Measure (ℝ × ℕ) ↦ m.map Prod.snd) (hlaw i)
    have h0 := congrArg (fun m : Measure (ℝ × ℕ) ↦ m.map Prod.snd) (hlaw 0)
    rw [Measure.map_map measurable_snd ((hβ_meas i).prodMk (hZ_meas i))] at h1
    rw [Measure.map_map measurable_snd ((hβ_meas 0).prodMk (hZ_meas 0))] at h0
    exact h1.trans h0.symm
/-- If `E(ln Z_1) = +∞`, then `catastropheKernel ν` is not positive recurrent at any `x₀ : ℕ`. -/
theorem not_isPositiveRecurrent_catastropheKernel_of_not_hasFiniteLogInfluxMoment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} (hβ_meas : ∀ i : ℕ,
    Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1)
    ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀
    i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hμ :
    HasFiniteLogEnvironmentMoment P (β 1) μ) (hZ : ¬ HasFiniteLogInfluxMoment P (Z 1)) (x₀ : ℕ) :
    ¬ (catastropheKernel ν).IsPositiveRecurrent x₀ := by
  have hβ_indep : iIndepFun (fun i : ℕ ↦ β (i + 1)) P := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦
    measurable_fst)
  have hZ_indep : iIndepFun (fun i : ℕ ↦ Z (i + 1)) P := hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦
    measurable_snd)
  have hβ_ident : ∀ i : ℕ, IdentDistrib (β (i + 1)) (β 1) P P := fun i ↦
    (identDistrib_of_joint_law hβ_meas hZ_meas hlaw i).1
  have hZ_ident : ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P P := fun i ↦
    (identDistrib_of_joint_law hβ_meas hZ_meas hlaw i).2
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine not_isPositiveRecurrent_of_tendsto_pgf_zero (catastropheKernel ν) x₀ hs ?_
  have h0 := tendsto_exp_sum_log_forwardSurvivalProd_zero hβ_meas hβ_indep hβ_ident hβ_Ioo hμ
    hZ_meas hZ_indep hZ_ident hZ hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ by rw [pgf_def]; exact integral_nonneg fun _ ↦ by positivity) fun n ↦ ?_
  rw [pgf_pow_catastropheKernel_eq_exp_sum hβ_meas hZ_meas hβ_Ioo hindep hlaw x₀ n hs]
  have hsum_range (ω : Ω) : ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd
    β (i - 1) ω * (1 - (1 / 2 : ℝ))) = ∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β i ω * (1 - (1 / 2 : ℝ))) := by
    simpa only [Nat.add_sub_cancel] using sum_Icc_one_eq_sum_range
      (fun i ↦ (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd β (i - 1) ω * (1 - (1 / 2 : ℝ)))) n
  have hmeas_sum : Measurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β (i - 1) ω * (1 - (1 / 2 : ℝ)))) := by
    simp_rw [hsum_range]; exact Finset.measurable_sum _ fun i _ ↦
      measurable_influx_mul_log_one_sub hβ_meas hZ_meas (1 / 2) i
  have hsum_nonpos (ω : Ω) : ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd
    β (i - 1) ω * (1 - (1 / 2 : ℝ))) ≤ 0 := by
    rw [hsum_range]
    exact Finset.sum_nonpos fun i _ ↦ influx_mul_log_one_sub_nonpos Z hβ_Ioo hs i ω
  have hint_0 := integrable_exp_of_nonpos (P := P) hmeas_sum hsum_nonpos
  have hint_x₀ : Integrable (fun ω ↦ (1 - forwardSurvivalProd β n ω * (1 - (1 / 2 : ℝ))) ^ x₀ *
    Real.exp (∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * Real.log (1 - forwardSurvivalProd β (i - 1) ω *
    (1 - (1 / 2 : ℝ))))) P := by
    refine Integrable.of_bound (Measurable.mul ((measurable_const.sub
      ((measurable_forwardSurvivalProd hβ_meas n).mul measurable_const)).pow_const x₀)
      (Real.continuous_exp.measurable.comp hmeas_sum)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hpn := forwardSurvivalProd_mem_Ioc hβ_Ioo n ω
    have hf0 : 0 ≤ 1 - forwardSurvivalProd β n ω * (1 - (1 / 2 : ℝ)) := by nlinarith [hpn.1, hpn.2]
    have hf1 : 1 - forwardSurvivalProd β n ω * (1 - (1 / 2 : ℝ)) ≤ 1 := by nlinarith [hpn.1, hpn.2]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hf0 x₀) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ hf0 hf1)).trans
      (Real.exp_le_one_iff.mpr (hsum_nonpos ω))
  refine integral_mono hint_x₀ hint_0 fun ω ↦ ?_
  have hpn := forwardSurvivalProd_mem_Ioc hβ_Ioo n ω
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (by nlinarith [hpn.1, hpn.2])
    (by nlinarith [hpn.1, hpn.2]))
private lemma forwardSurvivalProd_eq_prod_range {Ω : Type*} (β : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    forwardSurvivalProd β m ω = ∏ j ∈ Finset.range m, β (j + 1) ω := by
  rw [forwardSurvivalProd_def]; refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
/-- For an i.i.d. environment sequence `(β_j)_{j ≥ 1}`, `E[∏_{j=1}^m β_j] = E[β_1]^m`. -/
theorem integral_forwardSurvivalProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} (hβ_meas : ∀ j : ℕ, Measurable (β (j + 1))) (hβ_indep
    : iIndepFun (fun j : ℕ ↦ β (j + 1)) P) (hβ_ident : ∀ j : ℕ, IdentDistrib (β (j + 1)) (β 1) P
    P) (m : ℕ) : ∫ ω, forwardSurvivalProd β m ω ∂P = (∫ ω, β 1 ω ∂P) ^ m := by
  induction m with
  | zero => simp [forwardSurvivalProd_zero]
  | succ m ih =>
    have hsucc : (fun ω ↦ forwardSurvivalProd β (m + 1) ω) = fun ω ↦ (∏ j ∈ Finset.range m, β (j +
      1)) ω * β (m + 1) ω := by
      ext ω; rw [forwardSurvivalProd_succ, forwardSurvivalProd_eq_prod_range, Finset.prod_apply]
    rw [hsucc]
    have hind : (∏ j ∈ Finset.range m, β (j + 1)) ⟂ᵢ[P] β (m + 1) :=
      hβ_indep.indepFun_prod_range_succ hβ_meas m
    have hprod_eq : (∏ j ∈ Finset.range m, β (j + 1)) = forwardSurvivalProd β m := by
      ext ω; rw [Finset.prod_apply, forwardSurvivalProd_eq_prod_range]
    have hmeas1 : AEStronglyMeasurable (∏ j ∈ Finset.range m, β (j + 1)) P := by
      rw [hprod_eq]; exact (measurable_forwardSurvivalProd hβ_meas m).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hmeas1 (hβ_meas m).aestronglyMeasurable, hprod_eq,
      ih, (hβ_ident m).integral_eq, pow_succ]
/-- Conditional expectation identity: `∑_{i=1}^n Z_i E[β_{1,i}] = ∑_{i=1}^n Z_i E[β_1]^{i-1}`. -/
theorem sum_influx_mul_integral_forwardSurvivalProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure
    Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} (Z : ℕ → Ω → ℕ) (hβ_meas : ∀ j : ℕ, Measurable (β
    (j + 1))) (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P) (hβ_ident : ∀ j : ℕ, IdentDistrib
    (β (j + 1)) (β 1) P P) (n : ℕ) (ω : Ω) : ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * (∫ ω',
    forwardSurvivalProd β (i - 1) ω' ∂P) = ∑ i ∈ Finset.Icc 1 n, (Z i ω : ℝ) * (∫ ω', β 1 ω' ∂P) ^
    (i - 1) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_forwardSurvivalProd hβ_meas hβ_indep hβ_ident (i - 1)]
/-- When `E(ln Z_1) < +∞`, almost surely `∑_{i=0}^∞ Z_{i+1} ∏_{j=1}^i β_j < +∞`. -/
theorem ae_summable_influx_mul_forwardSurvivalProd_of_hasFiniteLogInfluxMoment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ}
    {μ : ℝ} (hβ_indep : iIndepFun (fun j : ℕ ↦ β (j + 1)) P)
    (hβ_ident : ∀ j : ℕ, IdentDistrib (β (j + 1)) (β 1) P P)
    (hβ_Ioo : ∀ j ω, β (j + 1) ω ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ)
    (hZ_ident : ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P P)
    (hZ : HasFiniteLogInfluxMoment P (Z 1)) : ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ)
    * forwardSurvivalProd β i ω) := by
  have hμ_pos : 0 < μ := (hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ |>.2.2
  set b : ℝ := Real.exp (-μ / 2)
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  filter_upwards [ae_tendsto_meanLogSurvival hβ_indep hβ_ident hμ,
    ae_summable_mul_pow_of_hasFiniteLogInfluxMoment hZ_ident hZ hb] with ω hω_slln hω_sum
  have hev : ∀ᶠ i : ℕ in atTop, μ / 2 < meanLogSurvival β i ω :=
    (tendsto_order.mp hω_slln).1 (μ / 2) (by linarith)
  refine Summable.of_norm_bounded_eventually_nat (hω_sum.mul_left b⁻¹) ?_
  filter_upwards [hev, Ici_mem_atTop 1] with i hi hi1; rw [Real.norm_of_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (forwardSurvivalProd_mem_Ioc hβ_Ioo i ω).1.le)]
  have hpos_j : ∀ j ∈ Finset.Icc 1 i, 0 < β j ω := fun j hj ↦ by
    have hjk : (j - 1) + 1 = j := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1
    rw [← hjk]; exact (hβ_Ioo (j - 1) ω).1
  have hprod_le : forwardSurvivalProd β i ω ≤ b⁻¹ * b ^ (i + 1) := by
    rw [forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β hi1 hpos_j, pow_succ',
      inv_mul_cancel_left₀ hb.1.ne']
    dsimp [b]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    nlinarith
  calc (Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω ≤ (Z (i + 1) ω : ℝ) * (b⁻¹ * b ^ (i + 1)) :=
        mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
    _ = b⁻¹ * ((Z (i + 1) ω : ℝ) * b ^ (i + 1)) := by ring
/-- The backward binomial partial sum `X̃_n = ∑_{i=1}^n B̃_i`. -/
def backwardBinomialSum {Ω : Type*} (B : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ := ∑ i ∈ Finset.Icc 1 n, B
    i ω
/-- Definitional unfolding of `backwardBinomialSum`. -/
theorem backwardBinomialSum_def {Ω : Type*} (B : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : backwardBinomialSum
    B n ω = ∑ i ∈ Finset.Icc 1 n, B i ω := by rfl
/-- The finite `ℕ`-valued sample-path limit `X̃_∞ = ∑_{i=1}^∞ B̃_i`. -/
noncomputable def backwardBinomialLimit {Ω : Type*} (B : ℕ → Ω → ℕ) (ω : Ω) : ℕ := ∑' i : ℕ, B (i
    + 1) ω
/-- Definitional unfolding of `backwardBinomialLimit`. -/
theorem backwardBinomialLimit_def {Ω : Type*} (B : ℕ → Ω → ℕ) (ω : Ω) : backwardBinomialLimit B ω
    = ∑' i : ℕ, B (i + 1) ω := by rfl
/-- The backward binomial partial sums `n ↦ backwardBinomialSum B n ω` are monotone increasing. -/
theorem monotone_backwardBinomialSum {Ω : Type*} (B : ℕ → Ω → ℕ) (ω : Ω) : Monotone (fun n : ℕ ↦
    backwardBinomialSum B n ω) := fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc
    le_rfl hmn)
/-- When `∑ B_{i+1}(ω) < ∞`, `backwardBinomialSum` increases to `backwardBinomialLimit`. -/
theorem tendsto_backwardBinomialSum_of_summable {Ω : Type*} (B : ℕ → Ω → ℕ) {ω : Ω} (hsum :
    Summable (fun i : ℕ ↦ (B (i + 1) ω : ℝ))) : Tendsto (fun n : ℕ ↦ backwardBinomialSum B n ω)
    atTop (𝓝 (backwardBinomialLimit B ω)) := by
  have hsum_nat : Summable (fun i : ℕ ↦ B (i + 1) ω) := by
    have h0 : ∀ᶠ i : ℕ in atTop, B (i + 1) ω = 0 := by
      filter_upwards [(tendsto_order.mp hsum.tendsto_atTop_zero).2 1 zero_lt_one] with i hi
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hi)
    obtain ⟨N, hN⟩ := eventually_atTop.mp h0; exact summable_of_ne_finset_zero (s := Finset.range
      N) fun i hi ↦ hN i (not_lt.mp (by simpa using hi))
  have hrange (n : ℕ) : backwardBinomialSum B n ω = ∑ i ∈ Finset.range n, B (i + 1) ω := by
    rw [backwardBinomialSum_def]; exact sum_Icc_one_eq_sum_range (fun i ↦ B i ω) n
  simp_rw [hrange, backwardBinomialLimit_def]; exact hsum_nat.hasSum.tendsto_sum_nat
private lemma antitone_lintegral_catastropheStepMeasure (q : unitInterval × ℕ) {f : ℕ → ℝ≥0∞} (hf
    : Antitone f) : Antitone (fun x : ℕ ↦ ∫⁻ y, f y ∂(catastropheStepMeasure x q)) := by
  refine antitone_nat_of_succ_le fun x ↦ ?_
  rw [catastropheStepMeasure_def, catastropheStepMeasure_def, lintegral_map Measurable.of_discrete
    Measurable.of_discrete, lintegral_map Measurable.of_discrete Measurable.of_discrete, ←
    binomial_conv_binomial x 1 q.1, Measure.lintegral_conv Measurable.of_discrete]
  refine lintegral_mono fun a ↦ ?_
  calc ∫⁻ b : ℕ, f (a + b + q.2) ∂(binomial 1 q.1)
      ≤ ∫⁻ _ : ℕ, f (a + q.2) ∂(binomial 1 q.1) := lintegral_mono fun _ ↦ hf (by omega)
    _ = f (a + q.2) := by simp
private lemma antitone_lintegral_catastropheKernel (ν : Measure (unitInterval × ℕ)) {f : ℕ → ℝ≥0∞}
    (hf : Antitone f) : Antitone (fun x : ℕ ↦ ∫⁻ y, f y ∂(catastropheKernel ν x)) := by
  intro x₁ x₂ hx; dsimp only; rw [catastropheKernel_def, catastropheKernel_def,
    Measure.lintegral_bind (measurable_catastropheStepMeasure x₂).aemeasurable
    Measurable.of_discrete.aemeasurable, Measure.lintegral_bind (measurable_catastropheStepMeasure
    x₁).aemeasurable Measurable.of_discrete.aemeasurable]
  exact lintegral_mono fun q ↦ antitone_lintegral_catastropheStepMeasure q hf hx
private lemma antitone_pow_catastropheKernel_Iic (ν : Measure (unitInterval × ℕ)) (n K : ℕ) :
    Antitone (fun x : ℕ ↦ ((catastropheKernel ν) ^ n) x (Set.Iic K)) := by
  induction n with
  | zero =>
    intro x₁ x₂ hx; dsimp only
    have h0 : ((catastropheKernel ν) ^ 0 : Kernel ℕ ℕ) = Kernel.id := rfl
    rw [h0, Kernel.id_apply, Kernel.id_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]; by_cases h2 : x₂ ≤ K
    · simp [Set.mem_Iic, le_trans hx h2, h2]
    · simp [Set.mem_Iic, h2]
  | succ n ih =>
    have hstep (x : ℕ) : ((catastropheKernel ν) ^ (n + 1)) x (Set.Iic K) = ∫⁻ y : ℕ,
      ((catastropheKernel ν) ^ n) y (Set.Iic K) ∂(catastropheKernel ν x) := by
      rw [pow_succ]
      change (((catastropheKernel ν) ^ n) ∘ₘ (catastropheKernel ν x)) (Set.Iic K) = _
      exact Measure.bind_apply MeasurableSet.of_discrete ((catastropheKernel ν) ^ n).aemeasurable
    simp_rw [hstep]; exact antitone_lintegral_catastropheKernel ν ih
private lemma antitone_pow_zero_catastropheKernel_Iic (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] (K : ℕ) : Antitone (fun n : ℕ ↦ ((catastropheKernel ν) ^ n) 0
    (Set.Iic K)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hstep : ((catastropheKernel ν) ^ (n + 1)) 0 (Set.Iic K) = ∫⁻ y : ℕ, ((catastropheKernel ν)
    ^ n) y (Set.Iic K) ∂(catastropheKernel ν 0) := by
    rw [pow_succ]; change (((catastropheKernel ν) ^ n) ∘ₘ (catastropheKernel ν 0)) (Set.Iic K) = _
    exact Measure.bind_apply MeasurableSet.of_discrete ((catastropheKernel ν) ^ n).aemeasurable
  rw [hstep]
  calc ∫⁻ y : ℕ, ((catastropheKernel ν) ^ n) y (Set.Iic K) ∂(catastropheKernel ν 0)
      ≤ ∫⁻ _ : ℕ, ((catastropheKernel ν) ^ n) 0 (Set.Iic K) ∂(catastropheKernel ν 0) :=
        lintegral_mono fun y ↦ antitone_pow_catastropheKernel_Iic ν n K (Nat.zero_le y)
    _ = ((catastropheKernel ν) ^ n) 0 (Set.Iic K) := by simp
/-- The limiting cumulative distribution function `F_∞(K) = inf_{n ≥ 0} P_0(X_n ≤ K)`. -/
noncomputable def stationaryCDF (ν : Measure (unitInterval × ℕ)) (K : ℕ) : ℝ≥0∞ := ⨅ n : ℕ,
    ((catastropheKernel ν) ^ n) 0 (Set.Iic K)
/-- Definitional unfolding of `stationaryCDF`. -/
theorem stationaryCDF_def (ν : Measure (unitInterval × ℕ)) (K : ℕ) : stationaryCDF ν K = ⨅ n : ℕ,
    ((catastropheKernel ν) ^ n) 0 (Set.Iic K) := by rfl
/-- The limiting point masses `π_k = lim_{n → ∞} P_0(X_n = k)` of `catastropheKernel ν`. -/
noncomputable def stationaryPMF (ν : Measure (unitInterval × ℕ)) : ℕ → ℝ≥0∞
  | 0 => stationaryCDF ν 0
  | k + 1 => stationaryCDF ν (k + 1) - stationaryCDF ν k
/-- The limiting stationary measure `π` on `ℕ` of `catastropheKernel ν` started from `0`. -/
noncomputable def stationaryCatastropheMeasure (ν : Measure (unitInterval × ℕ)) : Measure ℕ :=
    Measure.sum (fun k : ℕ ↦ stationaryPMF ν k • Measure.dirac k)
/-- Definitional unfolding of `stationaryCatastropheMeasure`. -/
theorem stationaryCatastropheMeasure_def (ν : Measure (unitInterval × ℕ)) :
    stationaryCatastropheMeasure ν = Measure.sum (fun k : ℕ ↦ stationaryPMF ν k • Measure.dirac k)
    := by rfl
private lemma stationaryCDF_mono (ν : Measure (unitInterval × ℕ)) : Monotone (stationaryCDF ν) :=
    fun _ _ h ↦ iInf_mono fun _ ↦ measure_mono (Set.Iic_subset_Iic.mpr h)
private lemma stationaryCDF_le_one (ν : Measure (unitInterval × ℕ)) [IsProbabilityMeasure ν] (K :
    ℕ) : stationaryCDF ν K ≤ 1 := (iInf_le _ 0).trans prob_le_one
/-- Evaluation of `stationaryCatastropheMeasure ν` on a singleton `{k}`. -/
@[simp] theorem stationaryCatastropheMeasure_singleton (ν : Measure (unitInterval × ℕ)) (k : ℕ) :
    stationaryCatastropheMeasure ν {k} = stationaryPMF ν k := by
  rw [stationaryCatastropheMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp
  · intro m hm; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
      Set.indicator_of_notMem (by simpa using hm), mul_zero]
/-- Evaluation of `stationaryCatastropheMeasure ν` on `{0, ..., K}`. -/
theorem stationaryCatastropheMeasure_Iic (ν : Measure (unitInterval × ℕ)) (K : ℕ) :
    stationaryCatastropheMeasure ν (Set.Iic K) = stationaryCDF ν K := by
  have hsum_Iic : stationaryCatastropheMeasure ν (Set.Iic K) = ∑ k ∈ Finset.Iic K, stationaryPMF ν
    k := by
    rw [stationaryCatastropheMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete,
      tsum_eq_sum (s := Finset.Iic K)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_mem (by simpa using hk), Pi.one_apply, mul_one]
    · intro k hk; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simpa using hk), mul_zero]
  rw [hsum_Iic]; clear hsum_Iic; induction K with
  | zero =>
    have h0 : Finset.Iic 0 = {0} := by ext j; simp
    rw [h0, Finset.sum_singleton]; rfl
  | succ K ih =>
    have hIic : Finset.Iic (K + 1) = insert (K + 1) (Finset.Iic K) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), ih, stationaryPMF, tsub_add_cancel_of_le
      (stationaryCDF_mono ν (Nat.le_succ K))]
/-- Convergence of the `n`-step CDF `P_0(X_n ≤ K)` to `stationaryCDF ν K`. -/
theorem tendsto_pow_zero_catastropheKernel_Iic (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] (K : ℕ) : Tendsto (fun n : ℕ ↦ ((catastropheKernel ν) ^ n) 0 (Set.Iic
    K)) atTop (𝓝 (stationaryCDF ν K)) := tendsto_atTop_iInf
    (antitone_pow_zero_catastropheKernel_Iic ν K)
/-- Convergence of the `n`-step point masses `P_0(X_n = k)` to `stationaryCatastropheMeasure ν
{k}`. -/
theorem tendsto_pow_zero_catastropheKernel_singleton (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] (k : ℕ) : Tendsto (fun n : ℕ ↦ ((catastropheKernel ν) ^ n) 0 {k})
    atTop (𝓝 (stationaryCatastropheMeasure ν {k})) := by
  rw [stationaryCatastropheMeasure_singleton]
  cases k with
  | zero =>
    have h0 : ({0} : Set ℕ) = Set.Iic 0 := by ext x; simp
    simp_rw [h0]; exact tendsto_pow_zero_catastropheKernel_Iic ν 0
  | succ k =>
    have hdiff (n : ℕ) : ((catastropheKernel ν) ^ n) 0 {k + 1} = ((catastropheKernel ν) ^ n) 0
      (Set.Iic (k + 1)) - ((catastropheKernel ν) ^ n) 0 (Set.Iic k) := by
      have hunion : Set.Iic (k + 1) = Set.Iic k ∪ {k + 1} := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
      rw [hunion, measure_union (by simp) (measurableSet_singleton (k + 1)),
        ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    simp_rw [hdiff, stationaryPMF]; exact ENNReal.Tendsto.sub
      (tendsto_pow_zero_catastropheKernel_Iic ν (k + 1)) (tendsto_pow_zero_catastropheKernel_Iic ν
      k) (Or.inl ((stationaryCDF_le_one ν (k + 1)).trans_lt ENNReal.one_lt_top).ne)
private lemma catastropheKernel_comp_stationaryCatastropheMeasure_le (ν : Measure (unitInterval ×
    ℕ)) [IsProbabilityMeasure ν] (y : ℕ) : (catastropheKernel ν ∘ₘ stationaryCatastropheMeasure ν)
    {y} ≤ stationaryCatastropheMeasure ν {y} := by
  rw [Measure.bind_apply (measurableSet_singleton y) (catastropheKernel ν).aemeasurable,
    lintegral_countable']; refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.range N, catastropheKernel ν x {y} *
    ((catastropheKernel ν) ^ n) 0 {x}) atTop (𝓝 (∑ x ∈ Finset.range N, catastropheKernel ν x {y} *
    stationaryCatastropheMeasure ν {x})) := by
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]; exact ih.add (ENNReal.Tendsto.const_mul
        (tendsto_pow_zero_catastropheKernel_singleton ν N) (Or.inr (measure_ne_top _ _)))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ((catastropheKernel ν) ^ (n + 1)) 0 {y}) atTop (𝓝
    (stationaryCatastropheMeasure ν {y})) := (tendsto_pow_zero_catastropheKernel_singleton ν
    y).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_); dsimp only
  have hstep : ((catastropheKernel ν) ^ (n + 1)) 0 {y} = ∑' x : ℕ, catastropheKernel ν x {y} *
    ((catastropheKernel ν) ^ n) 0 {x} := by
    rw [pow_succ']; change (catastropheKernel ν ∘ₘ (((catastropheKernel ν) ^ n) 0)) {y} = _
    rw [Measure.bind_apply (measurableSet_singleton y) (catastropheKernel ν).aemeasurable,
      lintegral_countable']
  rw [hstep]; exact sum_le_tsum (Finset.range N)
/-- The limiting probability generating function `Φ_∞(s) = E[exp(∑_{i=0}^∞ Z_{i+1} ln(1 -
β_{1,i+1}(1 - s)))]`. -/
noncomputable def stationaryPGF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℕ → Ω → ℝ) (Z
    : ℕ → Ω → ℕ) (s : ℝ) : ℝ := ∫ ω, Real.exp (∑' i : ℕ, (Z (i + 1) ω : ℝ) * Real.log (1 -
    forwardSurvivalProd β i ω * (1 - s))) ∂P
/-- Definitional unfolding of `stationaryPGF`. -/
theorem stationaryPGF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℕ → Ω → ℝ) (Z : ℕ →
    Ω → ℕ) (s : ℝ) : stationaryPGF P β Z s = ∫ ω, Real.exp (∑' i : ℕ, (Z (i + 1) ω : ℝ) * Real.log
    (1 - forwardSurvivalProd β i ω * (1 - s))) ∂P := by rfl
private lemma summable_influx_mul_log_one_sub {Ω : Type*} {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_Ioo
    : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) {ω : Ω} (hω : Summable (fun i : ℕ ↦ (Z (i + 1) ω :
    ℝ) * forwardSurvivalProd β i ω)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : Summable (fun i : ℕ ↦
    (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s))) := by
  refine Summable.of_norm_bounded (hω.mul_left ((1 - s) / s)) fun i ↦ ?_
  have hp := forwardSurvivalProd_mem_Ioc hβ_Ioo i ω
  have hx0 : 0 ≤ forwardSurvivalProd β i ω * (1 - s) := mul_nonneg hp.1.le (by linarith [hs.2])
  have hxs : forwardSurvivalProd β i ω * (1 - s) ≤ 1 - s := by nlinarith [hp.1, hp.2, hs.1, hs.2]
  have hlog_ge := neg_div_le_log_one_sub hs hx0 hxs
  rw [Real.norm_of_nonpos (influx_mul_log_one_sub_nonpos Z hβ_Ioo hs i ω), ← mul_neg]
  have hneg_le : -Real.log (1 - forwardSurvivalProd β i ω * (1 - s)) ≤
      (forwardSurvivalProd β i ω * (1 - s)) / s := by linarith
  calc (Z (i + 1) ω : ℝ) * (-Real.log (1 - forwardSurvivalProd β i ω * (1 - s)))
      ≤ (Z (i + 1) ω : ℝ) * ((forwardSurvivalProd β i ω * (1 - s)) / s) :=
        mul_le_mul_of_nonneg_left hneg_le (Nat.cast_nonneg _)
    _ = ((1 - s) / s) * ((Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω) := by ring
/-- When `∑_{i=0}^∞ Z_{i+1} ∏_{j=1}^i β_j < ∞` a.s., the `n`-step PGF `pgf id ((κ ^ n) 0) s`
converges to `stationaryPGF P β Z s` for every `s ∈ (0, 1)`. -/
theorem tendsto_pgf_pow_catastropheKernel_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ,
    Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun
    (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i +
    1) ω)) = ν.map (Prod.map Subtype.val id)) (hsum : ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z (i + 1) ω
    : ℝ) * forwardSurvivalProd β i ω)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦
    pgf id (((catastropheKernel ν) ^ n) 0) s) atTop (𝓝 (stationaryPGF P β Z s)) := by
  have hpgf_eq (n : ℕ) : pgf id (((catastropheKernel ν) ^ n) 0) s = ∫ ω, Real.exp (∑ i ∈
    Finset.range n, (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s))) ∂P :=
    by
    rw [pgf_pow_catastropheKernel_eq_exp_sum hβ_meas hZ_meas hβ_Ioo hindep hlaw 0 n hs]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [pow_zero, one_mul, sum_Icc_one_eq_sum_range (fun i ↦ (Z i ω : ℝ) * Real.log (1
      - forwardSurvivalProd β (i - 1) ω * (1 - s))) n]; simp only [Nat.add_sub_cancel]
  simp_rw [hpgf_eq, stationaryPGF_def]
  have hF_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ Real.exp (∑ i ∈ Finset.range n, (Z (i + 1)
    ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s)))) P :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦
    measurable_influx_mul_log_one_sub hβ_meas hZ_meas s i)).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖Real.exp (∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) * Real.log
    (1 - forwardSurvivalProd β i ω * (1 - s)))‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun i _ ↦ influx_mul_log_one_sub_nonpos Z hβ_Ioo hs i ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.exp (∑ i ∈ Finset.range n, (Z (i + 1) ω : ℝ) *
    Real.log (1 - forwardSurvivalProd β i ω * (1 - s)))) atTop (𝓝 (Real.exp (∑' i : ℕ, (Z (i + 1)
    ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s))))) := by
    filter_upwards [hsum] with ω hω; exact (Real.continuous_exp.tendsto _).comp
      (summable_influx_mul_log_one_sub hβ_Ioo hω hs).hasSum.tendsto_sum_nat
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hF_meas (integrable_const
    1) hF_bound hlim
private lemma pgf_le_measure_real_Iic_add_pow (μ : Measure ℕ) [IsProbabilityMeasure μ] {s : ℝ} (hs
    : s ∈ Set.Ioo (0 : ℝ) 1) (K : ℕ) : pgf id μ s ≤ μ.real (Set.Iic K) + s ^ K := by
  have hhas := hasSum_pgf μ (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have h1 := hasSum_pgf μ (t := 1) (by norm_num)
  have hsum_Iic : ∑ k ∈ Finset.Iic K, μ.real {k} = μ.real (Set.Iic K) := by
    have hIic : Set.Iic K = ⋃ k ∈ Finset.Iic K, ({k} : Set ℕ) := by ext x; simp
    rw [Measure.real, hIic, measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr
      hij) (fun i _ ↦ measurableSet_singleton i), ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ
      {i})]; rfl
  rw [← hhas.tsum_eq, ← hsum_Iic]
  have hfin : Summable (fun k : ℕ ↦ if k ≤ K then μ.real {k} else 0) := summable_of_ne_finset_zero
    (s := Finset.Iic K) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk (Finset.mem_Iic.mpr h)).elim
  have htail : Summable (fun k : ℕ ↦ μ.real {k} * s ^ K) := by
    simpa using h1.summable.mul_right (s ^ K)
  refine (Summable.tsum_le_tsum (fun k ↦ ?_) hhas.summable (hfin.add htail)).trans ?_
  · split_ifs with hk
    · linarith [mul_le_of_le_one_right (a := μ.real {k}) measureReal_nonneg
        (pow_le_one₀ hs.1.le hs.2.le (n := k)),
        mul_nonneg (a := μ.real {k}) measureReal_nonneg (pow_nonneg hs.1.le K)]
    · rw [zero_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1.le hs.2.le
        (by omega)) measureReal_nonneg
  · rw [Summable.tsum_add hfin htail]
    have hleft : (∑' k : ℕ, if k ≤ K then μ.real {k} else 0) = ∑ k ∈ Finset.Iic K, μ.real {k} := by
      rw [tsum_eq_sum (s := Finset.Iic K) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk
        (Finset.mem_Iic.mpr h)).elim]; exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr
        fun h ↦ (h (Finset.mem_Iic.mp hk)).elim
    have hright : (∑' k : ℕ, μ.real {k} * s ^ K) ≤ s ^ K := by
      rw [tsum_mul_right]
      have hpgf1 := h1.tsum_eq
      rw [pgf_one, probReal_univ] at hpgf1
      have htotal : (∑' k : ℕ, μ.real {k}) = 1 := by simpa using hpgf1
      rw [htotal, one_mul]
    rw [hleft]; exact add_le_add_right hright _
private lemma stationaryCatastropheMeasure_univ_le_one (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] : stationaryCatastropheMeasure ν Set.univ ≤ 1 := by
  have hcov : (Set.univ : Set ℕ) = ⋃ M : ℕ, Set.Iic M := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]; exact ⟨x, le_rfl⟩
  rw [hcov, Monotone.measure_iUnion fun _ _ h ↦ Set.Iic_subset_Iic.mpr h]
  exact iSup_le fun M ↦ by rw [stationaryCatastropheMeasure_Iic]; exact stationaryCDF_le_one ν M
private lemma stationaryPGF_le_stationaryCatastropheMeasure_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i
    + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 :
    ℝ) 1) (hindep : iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map
    (fun ω ↦ (β (i + 1) ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hsum : ∀ᵐ ω ∂P,
    Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω)) {s : ℝ} (hs : s ∈
    Set.Ioo (0 : ℝ) 1) : stationaryPGF P β Z s ≤ (stationaryCatastropheMeasure ν Set.univ).toReal
    := by
  have hK (K : ℕ) : stationaryPGF P β Z s ≤ (stationaryCatastropheMeasure ν Set.univ).toReal + s ^
    K := by
    have hlim_pgf := tendsto_pgf_pow_catastropheKernel_zero hβ_meas hZ_meas hβ_Ioo hindep hlaw
      hsum hs
    have hlim_cdf : Tendsto (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) 0).real (Set.Iic K) + s ^ K)
      atTop (𝓝 ((stationaryCDF ν K).toReal + s ^ K)) := Tendsto.add_const (s ^ K)
      ((ENNReal.tendsto_toReal ((stationaryCDF_le_one ν K).trans_lt ENNReal.one_lt_top).ne).comp
      (tendsto_pow_zero_catastropheKernel_Iic ν K))
    have hle_cdf : stationaryPGF P β Z s ≤ (stationaryCDF ν K).toReal + s ^ K :=
      le_of_tendsto_of_tendsto hlim_pgf hlim_cdf (Eventually.of_forall fun n ↦
      pgf_le_measure_real_Iic_add_pow (((catastropheKernel ν) ^ n) 0) hs K)
    refine hle_cdf.trans (add_le_add_left ?_ _); rw [← stationaryCatastropheMeasure_Iic]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (stationaryCatastropheMeasure_univ_le_one ν)) (measure_mono (Set.subset_univ _))
  have hlim_pow : Tendsto (fun K : ℕ ↦ (stationaryCatastropheMeasure ν Set.univ).toReal + s ^ K)
    atTop (𝓝 ((stationaryCatastropheMeasure ν Set.univ).toReal + 0)) := tendsto_const_nhds.add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2)
  rw [add_zero] at hlim_pow
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_pow (Eventually.of_forall hK)
/-- As `s → 1⁻` along `s_m = 1 - 1 / (m + 2)`, `stationaryPGF P β Z s_m → 1`. -/
theorem tendsto_stationaryPGF_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i
    + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 :
    ℝ) 1) (hsum : ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω)) :
    Tendsto (fun m : ℕ ↦ stationaryPGF P β Z (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 1) := by
  let s : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hs_Ioo (m : ℕ) : s m ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [s]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith,
      by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
  have hnatCast_meas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  let S : Ω → ℝ := fun ω ↦ ∑' i : ℕ, (Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω
  have hS_meas : Measurable S := Measurable.tsum fun i ↦ (hnatCast_meas.comp (hZ_meas i)).mul
    (measurable_forwardSurvivalProd hβ_meas i)
  have hS_nonneg (ω : Ω) : 0 ≤ S ω := tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _)
    (forwardSurvivalProd_mem_Ioc hβ_Ioo i ω).1.le
  have hlow (m : ℕ) : ∫ ω, Real.exp (-(((1 - s m) / s m) * S ω)) ∂P ≤ stationaryPGF P β Z (s m) :=
    by
    rw [stationaryPGF_def]
    have h1 : 0 ≤ (1 - s m) / s m := div_nonneg (by linarith [(hs_Ioo m).2]) (hs_Ioo m).1.le
    refine integral_mono_ae (integrable_exp_of_nonpos ((measurable_const.mul hS_meas).neg)
        fun ω ↦ by nlinarith [hS_nonneg ω])
      (integrable_exp_of_nonpos
        (Measurable.tsum fun i ↦ measurable_influx_mul_log_one_sub hβ_meas hZ_meas (s m) i)
        fun ω ↦ tsum_nonpos fun i ↦ influx_mul_log_one_sub_nonpos Z hβ_Ioo (hs_Ioo m) i ω) ?_
    filter_upwards [hsum] with ω hω; refine Real.exp_le_exp.mpr ?_
    rw [← neg_mul, ← tsum_mul_left]; refine Summable.tsum_le_tsum (fun i ↦ ?_) (hω.mul_left (-((1
      - s m) / s m))) (summable_influx_mul_log_one_sub hβ_Ioo hω (hs_Ioo m))
    have hp := forwardSurvivalProd_mem_Ioc hβ_Ioo i ω
    have hx0 : 0 ≤ forwardSurvivalProd β i ω * (1 - s m) :=
      mul_nonneg hp.1.le (by linarith [(hs_Ioo m).2])
    have hxs : forwardSurvivalProd β i ω * (1 - s m) ≤ 1 - s m := by
      nlinarith [hp.1, hp.2, (hs_Ioo m).1, (hs_Ioo m).2]
    have hmul := mul_le_mul_of_nonneg_left (neg_div_le_log_one_sub (hs_Ioo m) hx0 hxs)
      (Nat.cast_nonneg (Z (i + 1) ω))
    have hid : (Z (i + 1) ω : ℝ) * (-(forwardSurvivalProd β i ω * (1 - s m) / s m)) =
        -((1 - s m) / s m) * ((Z (i + 1) ω : ℝ) * forwardSurvivalProd β i ω) := by ring
    linarith
  have hhigh (m : ℕ) : stationaryPGF P β Z (s m) ≤ 1 := by
    rw [stationaryPGF_def]
    calc ∫ ω, Real.exp (∑' i : ℕ,
          (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω * (1 - s m))) ∂P
        ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (integrable_const 1) (Eventually.of_forall fun ω ↦
              Real.exp_le_one_iff.mpr (tsum_nonpos fun i ↦
                influx_mul_log_one_sub_nonpos Z hβ_Ioo (hs_Ioo m) i ω))
      _ = 1 := by simp
  have hlim_low : Tendsto (fun m : ℕ ↦ ∫ ω, Real.exp (-(((1 - s m) / s m) * S ω)) ∂P) atTop (𝓝 1)
    := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) (F := fun m ω ↦
      Real.exp (-(((1 - s m) / s m) * S ω))) (f := fun _ : Ω ↦ (1 : ℝ)) (μ := P) (fun _ ↦
      (Real.continuous_exp.measurable.comp ((measurable_const.mul
      hS_meas).neg)).aestronglyMeasurable) (integrable_const 1) ?_ ?_
    · rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hdom; exact hdom
    · intro m; refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have h1 : 0 ≤ (1 - s m) / s m := div_nonneg (by linarith [(hs_Ioo m).2]) (hs_Ioo m).1.le
      nlinarith [hS_nonneg ω]
    · refine Eventually.of_forall fun ω ↦ ?_
      rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
      refine (Real.continuous_exp.tendsto 0).comp ?_
      have h1s_lim : Tendsto (fun m : ℕ ↦ 1 - s m) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun m ↦ by dsimp [s]; push_cast; ring
      have hs_lim : Tendsto s atTop (𝓝 1) := by
        have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h1s_lim
        rw [sub_zero] at hsub; exact hsub.congr fun m ↦ by ring
      simpa using (((h1s_lim.div hs_lim one_ne_zero).mul_const (S ω)).neg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlow hhigh
/-- When `∑ Z_{i+1} ∏ β_j < ∞` a.s., `stationaryCatastropheMeasure ν` is a probability measure. -/
theorem isProbabilityMeasure_stationaryCatastropheMeasure {Ω : Type*} [MeasurableSpace Ω] {P :
    Measure Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν]
    {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i :
    ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep :
    iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1)
    ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hsum : ∀ᵐ ω ∂P, Summable (fun i : ℕ ↦ (Z
    (i + 1) ω : ℝ) * forwardSurvivalProd β i ω)) : IsProbabilityMeasure
    (stationaryCatastropheMeasure ν) := by
  constructor
  have hle1 : stationaryCatastropheMeasure ν Set.univ ≤ 1 :=
    stationaryCatastropheMeasure_univ_le_one ν
  have h1le_real : 1 ≤ (stationaryCatastropheMeasure ν Set.univ).toReal := by
    have hlim := tendsto_stationaryPGF_one hβ_meas hZ_meas hβ_Ioo hsum
    refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall fun m ↦ ?_)
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs_Ioo : 1 - 1 / ((m : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith,
        by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
    exact stationaryPGF_le_stationaryCatastropheMeasure_univ hβ_meas hZ_meas hβ_Ioo hindep hlaw
      hsum hs_Ioo
  have h1le : (1 : ℝ≥0∞) ≤ stationaryCatastropheMeasure ν Set.univ := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_le_ofReal h1le_real).trans (le_of_eq
      (ENNReal.ofReal_toReal (hle1.trans_lt ENNReal.one_lt_top).ne))
  exact le_antisymm hle1 h1le
/-- When `stationaryCatastropheMeasure ν` is a probability measure, it is invariant under
`catastropheKernel ν`. -/
theorem invariant_stationaryCatastropheMeasure (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure (stationaryCatastropheMeasure ν)] :
    (catastropheKernel ν).Invariant (stationaryCatastropheMeasure ν) := by
  rw [Kernel.Invariant]; let μ := catastropheKernel ν ∘ₘ stationaryCatastropheMeasure ν
  let π := stationaryCatastropheMeasure ν
  have hle_set (A : Set ℕ) : μ A ≤ π A := by
    have hcount (m : Measure ℕ) : m A = ∫⁻ z, 1 ∂(m.restrict A) := by simp
    rw [hcount μ, hcount π, lintegral_countable', lintegral_countable']
    refine tsum_le_tsum fun z ↦ ?_; rw [one_mul, one_mul, Measure.restrict_apply
      (measurableSet_singleton z), Measure.restrict_apply (measurableSet_singleton z)]
    by_cases hz : z ∈ A
    · have hsing : ({z} ∩ A : Set ℕ) = {z} := Set.inter_eq_self_of_subset_left (by simpa using hz)
      rw [hsing]; exact catastropheKernel_comp_stationaryCatastropheMeasure_le ν z
    · simp [Set.singleton_inter_eq_empty.mpr hz]
  refine Measure.ext_iff_singleton.mpr fun y₀ ↦ le_antisymm
    (catastropheKernel_comp_stationaryCatastropheMeasure_le ν y₀) ?_; by_contra hnot
  have hlt : μ {y₀} < π {y₀} := lt_of_not_ge hnot
  have huniv_μ : μ {y₀} + μ ({y₀}ᶜ) = 1 := (measure_add_measure_compl (measurableSet_singleton
    y₀)).trans measure_univ
  have huniv_π : π {y₀} + π ({y₀}ᶜ) = 1 := (measure_add_measure_compl (measurableSet_singleton
    y₀)).trans measure_univ
  have hstrict : μ {y₀} + μ ({y₀}ᶜ) < π {y₀} + π ({y₀}ᶜ) := ENNReal.add_lt_add_of_lt_of_le
    (measure_ne_top μ _) hlt (hle_set ({y₀}ᶜ))
  rw [huniv_μ, huniv_π] at hstrict; exact lt_irrefl _ hstrict
/-- If `E(ln Z_1) < +∞`, then `catastropheKernel ν` is positive recurrent at every `x ≥ k₀`. -/
theorem isPositiveRecurrent_catastropheKernel_of_hasFiniteLogInfluxMoment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hν :
    0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀}) (hβ_meas : ∀ i : ℕ,
    Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1)
    ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀
    i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hμ :
    HasFiniteLogEnvironmentMoment P (β 1) μ) (hZ : HasFiniteLogInfluxMoment P (Z 1)) {x : ℕ} (hx :
    k₀ ≤ x) : (catastropheKernel ν).IsPositiveRecurrent x := by
  rw [isPositiveRecurrent_catastropheKernel_iff_base hk₀ hν hx]
  have hβ_indep : iIndepFun (fun i : ℕ ↦ β (i + 1)) P := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦
    measurable_fst)
  have hβ_ident : ∀ i : ℕ, IdentDistrib (β (i + 1)) (β 1) P P := fun i ↦
    (identDistrib_of_joint_law hβ_meas hZ_meas hlaw i).1
  have hZ_ident : ∀ i : ℕ, IdentDistrib (Z (i + 1)) (Z 1) P P := fun i ↦
    (identDistrib_of_joint_law hβ_meas hZ_meas hlaw i).2
  have hsum := ae_summable_influx_mul_forwardSurvivalProd_of_hasFiniteLogInfluxMoment
    hβ_indep hβ_ident hβ_Ioo hμ hZ_ident hZ
  let π := stationaryCatastropheMeasure ν
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_stationaryCatastropheMeasure
    hβ_meas hZ_meas hβ_Ioo hindep hlaw hsum
  have hπ_inv : (catastropheKernel ν).Invariant π := invariant_stationaryCatastropheMeasure ν
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℕ, π {y₀} ≠ 0 := by
    by_contra h
    have hone : π Set.univ = 1 := measure_univ
    have hzero : π = 0 := Measure.ext_iff_singleton.mpr fun z ↦ by simpa using not_exists.mp h z
    simp [hzero] at hone
  have hstep_pos : 0 < catastropheKernel ν y₀ {k₀} := by
    simpa using catastropheKernel_singleton_add_pos hν y₀ (Nat.zero_le y₀)
  have hπ_k₀_pos : 0 < π {k₀} := by
    rw [← hπ_inv.def, Measure.bind_apply (measurableSet_singleton k₀) (catastropheKernel
      ν).aemeasurable]; refine lt_of_lt_of_le (ENNReal.mul_pos hstep_pos.ne' hy₀) ?_
    rw [← lintegral_singleton (fun z ↦ catastropheKernel ν z {k₀}) y₀]
    exact setLIntegral_le_lintegral _ _
  have hdom : π {k₀} * (catastropheKernel ν).meanReturnTime k₀ ≤ 1 := by
    simpa [measure_univ] using hπ_inv.apply_singleton_mul_meanReturnTime_le k₀
  rw [Kernel.isPositiveRecurrent_iff, lt_top_iff_ne_top]; intro htop
  rw [htop, ENNReal.mul_top hπ_k₀_pos.ne'] at hdom; exact ENNReal.one_ne_top (top_unique hdom)
/-- For `x ≥ k₀`, `catastropheKernel ν` is positive recurrent at `x` iff `E(ln Z_1) < +∞`. -/
theorem thm3_isPositiveRecurrent_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hν : 0 < ν {q : unitInterval × ℕ | (q.1
    : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀}) (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀
    i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep :
    iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1)
    ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hμ : HasFiniteLogEnvironmentMoment P (β
    1) μ) {x : ℕ} (hx : k₀ ≤ x) : (catastropheKernel ν).IsPositiveRecurrent x ↔
    HasFiniteLogInfluxMoment P (Z 1) := by
  refine ⟨fun hpos ↦ ?_, fun hZ ↦
    isPositiveRecurrent_catastropheKernel_of_hasFiniteLogInfluxMoment hk₀ hν hβ_meas hZ_meas
    hβ_Ioo hindep hlaw hμ hZ hx⟩
  by_contra hnot; exact not_isPositiveRecurrent_catastropheKernel_of_not_hasFiniteLogInfluxMoment
    hβ_meas hZ_meas hβ_Ioo hindep hlaw hμ hnot x hpos
/-- Positive recurrence criterion at initial state `X_0 = 1` when `P(β ∈ (0, 1) ∧ Z = 1) > 0`. -/
theorem thm3_isPositiveRecurrent_one_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    ∧ q.2 = 1}) (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀ i : ℕ, Measurable (Z (i +
    1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun (fun i ω ↦ (β (i +
    1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1) ω, Z (i + 1) ω)) = ν.map
    (Prod.map Subtype.val id)) (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) : (catastropheKernel
    ν).IsPositiveRecurrent 1 ↔ HasFiniteLogInfluxMoment P (Z 1) := thm3_isPositiveRecurrent_iff
    le_rfl hν hβ_meas hZ_meas hβ_Ioo hindep hlaw hμ le_rfl
/-- Null recurrence characterization for `catastropheKernel ν` combining the recurrence dichotomy
with **Theorem 3**: for `x ≥ k₀`, `x` is null recurrent if and only if `x` is recurrent and `E(ln
Z_1) = +∞`. -/
theorem isNullRecurrent_catastropheKernel_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {β : ℕ → Ω
    → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hν : 0 < ν {q : unitInterval × ℕ | (q.1
    : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀}) (hβ_meas : ∀ i : ℕ, Measurable (β (i + 1))) (hZ_meas : ∀
    i : ℕ, Measurable (Z (i + 1))) (hβ_Ioo : ∀ i ω, β (i + 1) ω ∈ Set.Ioo (0 : ℝ) 1) (hindep :
    iIndepFun (fun i ω ↦ (β (i + 1) ω, Z (i + 1) ω)) P) (hlaw : ∀ i : ℕ, P.map (fun ω ↦ (β (i + 1)
    ω, Z (i + 1) ω)) = ν.map (Prod.map Subtype.val id)) (hμ : HasFiniteLogEnvironmentMoment P (β
    1) μ) {x : ℕ} (hx : k₀ ≤ x) : (catastropheKernel ν).IsNullRecurrent x ↔ (catastropheKernel
    ν).IsRecurrent x ∧ ¬ HasFiniteLogInfluxMoment P (Z 1) := by
  rw [← thm3_isPositiveRecurrent_iff hk₀ hν hβ_meas hZ_meas hβ_Ioo hindep hlaw hμ hx,
    Kernel.isNullRecurrent_iff_isRecurrent_and_not_isPositiveRecurrent]
end Papers.arxiv_2211_14193
