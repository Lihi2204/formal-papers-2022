module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00130.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Dyadic Reduction (Lemma 6)

This module formalizes Section 2, Lemma 6 (`lem_general`) and its
intermediate estimates (`lem_eq08`, and `lem_eq11`) of
Lê Văn Thành, *On weak laws of large numbers for maximal partial sums of pairwise independent
random variables* (`arXiv:2208.00130`), reducing convergence in probability of the normalized
maximal partial sums to the dyadic maximal truncated partial sums without any dependence
assumption.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped ENNReal NNReal

/-! ## Helper lemmas for convergence in measure and dyadic blocks -/

private theorem measureReal_mono_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s t : Set Ω} (hst : s ⊆ t) :
    P.real s ≤ P.real t :=
  measureReal_mono hst (measure_ne_top P t)

private theorem measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ℕ) (A : ℕ → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  rw [measureReal_def]
  have h1 : P (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P (A i) := measure_biUnion_finset_le s A
  have htop : (∑ i ∈ s, P (A i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P (A i)
  calc (P (⋃ i ∈ s, A i)).toReal
      ≤ (∑ i ∈ s, P (A i)).toReal := ENNReal.toReal_mono htop h1
    _ = ∑ i ∈ s, P.real (A i) :=
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (A i)

private theorem tendstoInMeasure_zero_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hfg : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ g n ω)
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hg ⊢
  intro ε hε
  refine squeeze_zero_norm' ?_ (hg ε hε)
  filter_upwards [hfg] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono_finite fun ω hω ↦ ?_
  have h1 : ε < g n ω := lt_of_lt_of_le hω (hn ω)
  exact h1.trans_le (le_abs_self (g n ω))

private theorem tendstoInMeasure_zero_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε / 2 < |f n ω|} + P.real {ω | ε / 2 < |g n ω|})
      atTop (𝓝 0) := by
    simpa using (hf (ε / 2) hε2).add (hg (ε / 2) hε2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε < |f n ω + g n ω|} ⊆
      {ω | ε / 2 < |f n ω|} ∪ {ω | ε / 2 < |g n ω|} := by
    intro ω hω
    simp only [mem_ofPred, mem_union] at hω ⊢
    by_contra! h
    have := (abs_add_le (f n ω) (g n ω)).trans (add_le_add h.1 h.2)
    linarith
  exact (measureReal_mono_finite hsub).trans (measureReal_union_le _ _)

private theorem tendstoInMeasure_zero_of_tendsto_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun n _ ↦ c n) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  have hca : Tendsto (fun n ↦ |c n|) atTop (𝓝 0) := by
    simpa using hc.abs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.mp hca).2 ε hε] with n hn
  have hemp : {ω : Ω | ε < |c n|} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_lt]
    exact hn.le
  simp [hemp]

private theorem tendstoInMeasure_zero_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} (C : ℝ)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P (fun n ω ↦ C * f n ω) atTop (fun _ ↦ (0 : ℝ)) := by
  by_cases hC : C = 0
  · subst hC
    simpa using tendstoInMeasure_zero_of_tendsto_const (P := P) tendsto_const_nhds
  · rw [tendstoInMeasure_zero_iff_measureReal_lt] at hf ⊢
    intro ε hε
    have hC_pos : 0 < |C| := abs_pos.mpr hC
    refine (hf (ε / |C|) (div_pos hε hC_pos)).congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [mem_ofPred, abs_mul]
    exact div_lt_iff₀' hC_pos

private theorem tendstoInMeasure_zero_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {φ : ℕ → ℕ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)))
    (hφ : Tendsto φ atTop atTop) :
    TendstoInMeasure P (fun n ω ↦ f (φ n) ω) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hf ⊢
  intro ε hε
  exact (hf ε hε).comp hφ

/-! ## Section 2: Lemma 6 (`lem_general`) and Intermediate Estimates (`lem_eq08`, `lem_eq11`) -/

/-- **Equation (2.5) (`lem_eq08`)**: under stochastic domination and the tail
condition `n * PY(|Y| > b_n) → 0`, the dyadic truncation remainder
`max_{1 ≤ j < 2^n} |∑_{i=1}^j (X_i - X_{i, 2^n})| / b_{2^n}` converges in probability to `0`. -/
theorem lem_eq08 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ n))
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω)) / b (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hdyadic_tail : Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|})
      atTop (𝓝 0) := htail.comp hpow
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdyadic_tail
  have hb2n : 0 < b (2 ^ n) := hb_pos (2 ^ n) Nat.one_le_two_pow
  have hsub : {ω | ε < |finsetMaxAbs (Finset.Ico 1 (2 ^ n))
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω)) / b (2 ^ n)|} ⊆
      ⋃ i ∈ Finset.Ico 1 (2 ^ n), {ω | b (2 ^ n) < |X i ω|} := by
    intro ω hω
    simp only [mem_ofPred, mem_iUnion] at hω ⊢
    by_contra! hall
    have hzero : finsetMaxAbs (Finset.Ico 1 (2 ^ n))
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω)) = 0 := by
      refine le_antisymm ((finsetMaxAbs_le_iff le_rfl).mpr fun j hj ↦ ?_)
        (finsetMaxAbs_nonneg _ _)
      have hsum_zero : ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_mem : i ∈ Finset.Ico 1 (2 ^ n) := by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj hi ⊢
          omega
        have hle := hall i hi_mem
        rw [truncInd_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h, sub_self]
      rw [hsum_zero, abs_zero]
    rw [hzero, zero_div, abs_zero] at hω
    linarith
  calc P.real {ω | ε < |finsetMaxAbs (Finset.Ico 1 (2 ^ n))
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω)) / b (2 ^ n)|}
      ≤ P.real (⋃ i ∈ Finset.Ico 1 (2 ^ n), {ω | b (2 ^ n) < |X i ω|}) :=
        measureReal_mono_finite hsub
    _ ≤ ∑ i ∈ Finset.Ico 1 (2 ^ n), P.real {ω | b (2 ^ n) < |X i ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.Ico 1 (2 ^ n), PY.real {ω' | b (2 ^ n) < |Y ω'|} :=
        Finset.sum_le_sum fun i _ ↦ isStochasticallyDominated_iff.mp hdom i (b (2 ^ n)) hb2n.le
    _ = ((2 ^ n - 1 : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|} := by
        simp [Finset.sum_const, Nat.card_Ico]
    _ ≤ ((2 ^ n : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|} := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        exact_mod_cast Nat.sub_le (2 ^ n) 1

private theorem abs_truncInd_sub_truncInd_le {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    {i n₀ n N : ℕ} (hbn₀ : b n₀ ≤ b n) (hbn : b n ≤ b N) (hbN : 0 ≤ b N) (ω : Ω) :
    |truncInd X b i N ω - truncInd X b i n ω| ≤
      {ω' | b n₀ < |X i ω'|}.indicator (fun _ ↦ b N) ω := by
  rw [truncInd_apply, truncInd_apply]
  by_cases h0 : |X i ω| ≤ b n₀
  · have h1 : |X i ω| ≤ b n := h0.trans hbn₀
    have h2 : |X i ω| ≤ b N := h1.trans hbn
    have hnot : ω ∉ {ω' | b n₀ < |X i ω'|} := not_lt.mpr h0
    simp [h1, h2, hnot]
  · have hmem : ω ∈ {ω' | b n₀ < |X i ω'|} := not_le.mp h0
    rw [indicator_of_mem hmem]
    by_cases h1 : |X i ω| ≤ b n
    · have h2 : |X i ω| ≤ b N := h1.trans hbn
      simp [h1, h2, hbN]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, sub_zero]
      split_ifs with h2
      · exact h2
      · simpa using hbN

private theorem abs_integral_truncInd_sub_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} {i n₀ n N : ℕ}
    (hXi : AEMeasurable (X i) P) (hbn₀_pos : 0 ≤ b n₀)
    (hbn₀n : b n₀ ≤ b n) (hbnN : b n ≤ b N)
    (hdom : IsStochasticallyDominated X P Y PY) :
    |∫ ω, (truncInd X b i N ω - truncInd X b i n ω) ∂P| ≤
      b N * PY.real {ω' | b n₀ < |Y ω'|} := by
  have hbN_pos : 0 ≤ b N := (hbn₀_pos.trans hbn₀n).trans hbnN
  have hintN : Integrable (truncInd X b i N) P := integrable_truncInd b hXi N
  have hintn : Integrable (truncInd X b i n) P := integrable_truncInd b hXi n
  have hmeas_set : NullMeasurableSet {ω | b n₀ < |X i ω|} P :=
    hXi.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : Integrable ({ω | b n₀ < |X i ω|}.indicator (fun _ ↦ b N)) P :=
    (integrable_const (b N)).indicator₀ hmeas_set
  calc |∫ ω, (truncInd X b i N ω - truncInd X b i n ω) ∂P|
      ≤ ∫ ω, |truncInd X b i N ω - truncInd X b i n ω| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, {ω' | b n₀ < |X i ω'|}.indicator (fun _ ↦ b N) ω ∂P :=
        integral_mono (hintN.sub hintn).abs hind_int
          (abs_truncInd_sub_truncInd_le X b hbn₀n hbnN hbN_pos)
    _ = P.real {ω | b n₀ < |X i ω|} * b N := by
        rw [integral_indicator₀ hmeas_set, setIntegral_const, smul_eq_mul]
    _ = b N * P.real {ω | b n₀ < |X i ω|} := mul_comm _ _
    _ ≤ b N * PY.real {ω' | b n₀ < |Y ω'|} :=
        mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b n₀) hbn₀_pos) hbN_pos

/-- **Equation (2.8) (`lem_eq11`)**: under monotonicity and the dyadic ratio
bound `b_{2^m} / b_{2^{m-1}} ≤ C`, the dyadic expectation shift
`K_m = max_{2^{m-1} ≤ n < 2^m} max_{1 ≤ j < 2^m} |∑_{i=1}^j E[X_{i, 2^m} - X_{i, n}]| / b_{2^{m-1}}`
converges to `0` as `m → ∞`. -/
theorem lem_eq11 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_ratio : ∀ m ≥ 1, b (2 ^ m) / b (2 ^ (m - 1)) ≤ C)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun m : ℕ ↦ finsetMaxAbs (Finset.Ico (2 ^ (m - 1)) (2 ^ m))
        (fun n ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ m))
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
            ∫ ω, (truncInd X b i (2 ^ m) ω - truncInd X b i n ω) ∂P) / b (2 ^ (m - 1))))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ 2 ^ (m - 1)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
        fun k ↦ ⟨k + 1, le_rfl⟩
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h1
  have hbound_lim : Tendsto
      (fun m : ℕ ↦ (2 * C) * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}))
      atTop (𝓝 0) := by
    simpa using (htail.comp hpow).const_mul (2 * C)
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_of_nonneg (finsetMaxAbs_nonneg _ _)]
  have hbm1_pos : 0 < b (2 ^ (m - 1)) := hb_pos (2 ^ (m - 1)) Nat.one_le_two_pow
  have hbm_pos : 0 < b (2 ^ m) := hb_pos (2 ^ m) Nat.one_le_two_pow
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (div_pos hbm_pos hbm1_pos) (hb_ratio m hm)
  have hrhs_nonneg : 0 ≤
      (2 * C) * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) := by
    positivity
  rw [finsetMaxAbs_le_iff hrhs_nonneg]
  intro n hn
  rw [abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hbm1_pos,
    div_le_iff₀ hbm1_pos, finsetMaxAbs_le_iff (mul_nonneg hrhs_nonneg hbm1_pos.le)]
  intro j hj
  rcases Finset.mem_Ico.mp hn with ⟨hnm1, hnm⟩
  rcases Finset.mem_Ico.mp hj with ⟨_, hjm⟩
  have hbn_ge : b (2 ^ (m - 1)) ≤ b n := hb_mono hnm1
  have hbn_le : b n ≤ b (2 ^ m) := hb_mono (le_of_lt hnm)
  calc |∑ i ∈ Finset.Icc 1 j, ∫ ω, (truncInd X b i (2 ^ m) ω - truncInd X b i n ω) ∂P|
      ≤ ∑ i ∈ Finset.Icc 1 j, |∫ ω, (truncInd X b i (2 ^ m) ω - truncInd X b i n ω) ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Icc 1 j, b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact abs_integral_truncInd_sub_le (hX i) hbm1_pos.le hbn_ge hbn_le hdom
    _ = (j : ℝ) * (b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) := by
        simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ ((2 ^ m : ℕ) : ℝ) * (b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hbm_pos.le measureReal_nonneg)
        exact_mod_cast le_of_lt hjm
    _ = (b (2 ^ m) / b (2 ^ (m - 1))) *
          (2 * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) *
          b (2 ^ (m - 1))) := by
        have h2m : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
          have : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
          exact_mod_cast this
        rw [h2m]
        field_simp [hbm1_pos.ne']
    _ ≤ C * (2 * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) *
          b (2 ^ (m - 1))) := by
        refine mul_le_mul_of_nonneg_right (hb_ratio m hm) ?_
        positivity
    _ = (2 * C) * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) *
          b (2 ^ (m - 1)) := by
        ring

private noncomputable def dyadicShiftBound {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  finsetMaxAbs (Finset.Ico (2 ^ (m - 1)) (2 ^ m))
    (fun n ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ m))
      (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
        ∫ ω, (truncInd X b i (2 ^ m) ω - truncInd X b i n ω) ∂P) / b (2 ^ (m - 1)))

private noncomputable def dyadicFullRatio {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  finsetMaxAbs (Finset.Ico 1 (2 ^ m))
    (fun j ↦ centeredTruncPartialSum X P b (2 ^ m) j ω) / b (2 ^ m)

private def dyadicExp (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

private theorem tendsto_dyadicExp_atTop : Tendsto dyadicExp atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 ^ B, fun n hn ↦ ?_⟩
  have hlog : B ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  dsimp [dyadicExp]
  omega

/-- **Lemma 6 (`lem_general`)**: under monotonicity and the dyadic ratio
bound on `b_n`, stochastic domination, and `n * PY(|Y| > b_n) → 0`, the full maximal weak law
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_{i,n}])| / b_n → 0` in probability is equivalent to the
dyadic maximal weak law `max_{1 ≤ j < 2^n} |∑_{i=1}^j (X_{i, 2^n} - E[X_{i, 2^n}])| / b_{2^n} → 0`
in probability. -/
theorem lem_general {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_ratio : ∃ C > 0, ∀ m ≥ 1, b (2 ^ m) / b (2 ^ (m - 1)) ≤ C)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n)
        atTop (fun _ ↦ (0 : ℝ)) ↔
      TendstoInMeasure P
        (fun n ω ↦ maximalDyadicTruncPartialSum X P b n ω / b (2 ^ n))
        atTop (fun _ ↦ (0 : ℝ)) := by
  have h08 := lem_eq08 hb_pos hdom htail
  constructor
  · intro hfull
    have hpow : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h06 := tendstoInMeasure_zero_comp
      (f := fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n) hfull hpow
    refine tendstoInMeasure_zero_of_abs_le ?_ (tendstoInMeasure_zero_add h06 h08)
    refine Eventually.of_forall fun n ω ↦ ?_
    have hb2n : 0 < b (2 ^ n) := hb_pos (2 ^ n) Nat.one_le_two_pow
    rw [maximalDyadicTruncPartialSum_apply, maximalCenteredTruncPartialSum_apply,
      abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hb2n, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hb2n.le
    have hsub_set : Finset.Ico 1 (2 ^ n) ⊆ Finset.Icc 1 (2 ^ n) := Finset.Ico_subset_Icc_self
    have hmono : finsetMaxAbs (Finset.Ico 1 (2 ^ n))
        (fun j ↦ centeredTruncPartialSum X P b (2 ^ n) j ω) ≤
        finsetMaxAbs (Finset.Icc 1 (2 ^ n))
          (fun j ↦ centeredTruncPartialSum X P b (2 ^ n) j ω) :=
      finsetMaxAbs_mono_set hsub_set _
    have hdiff : (fun j ↦ dyadicTruncPartialSum X P b n j ω) =
        fun j ↦ centeredTruncPartialSum X P b (2 ^ n) j ω -
          ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ n) ω) := by
      ext j
      rw [dyadicTruncPartialSum_apply, centeredTruncPartialSum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    exact (finsetMaxAbs_sub_le _ _ _).trans (add_le_add_left hmono _)
  · intro hdyadic
    obtain ⟨C, _, hC⟩ := hb_ratio
    have h09 : TendstoInMeasure P (dyadicFullRatio X P b) atTop (fun _ ↦ (0 : ℝ)) := by
      refine tendstoInMeasure_zero_of_abs_le ?_ (tendstoInMeasure_zero_add hdyadic h08)
      refine Eventually.of_forall fun m ω ↦ ?_
      have hb2m : 0 < b (2 ^ m) := hb_pos (2 ^ m) Nat.one_le_two_pow
      rw [dyadicFullRatio, maximalDyadicTruncPartialSum_apply, abs_div,
        abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hb2m, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hb2m.le
      have hsum_eq : (fun j ↦ centeredTruncPartialSum X P b (2 ^ m) j ω) =
          fun j ↦ dyadicTruncPartialSum X P b m j ω +
            ∑ i ∈ Finset.Icc 1 j, (X i ω - truncInd X b i (2 ^ m) ω) := by
        ext j
        rw [centeredTruncPartialSum_apply, dyadicTruncPartialSum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      exact finsetMaxAbs_add_le _ _ _
    have h11 : Tendsto (dyadicShiftBound X P b) atTop (𝓝 0) :=
      lem_eq11 hX hb_mono hb_pos hC hdom htail
    have h1 : TendstoInMeasure P
        (fun n ω ↦ C * dyadicFullRatio X P b (dyadicExp n) ω)
        atTop (fun _ ↦ (0 : ℝ)) :=
      tendstoInMeasure_zero_const_mul C
        (tendstoInMeasure_zero_comp (f := dyadicFullRatio X P b) h09 tendsto_dyadicExp_atTop)
    have h2 : TendstoInMeasure P (fun n _ ↦ dyadicShiftBound X P b (dyadicExp n))
        atTop (fun _ ↦ (0 : ℝ)) :=
      tendstoInMeasure_zero_of_tendsto_const (h11.comp tendsto_dyadicExp_atTop)
    refine tendstoInMeasure_zero_of_abs_le ?_ (tendstoInMeasure_zero_add h1 h2)
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hm_ge : 1 ≤ dyadicExp n := Nat.le_add_left 1 _
    have hnm_lo : 2 ^ (dyadicExp n - 1) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hnm_hi : n < 2 ^ dyadicExp n := Nat.lt_pow_succ_log_self one_lt_two n
    have hn_mem : n ∈ Finset.Ico (2 ^ (dyadicExp n - 1)) (2 ^ dyadicExp n) :=
      Finset.mem_Ico.mpr ⟨hnm_lo, hnm_hi⟩
    have hbn_pos : 0 < b n := hb_pos n hn
    have hbm1_pos : 0 < b (2 ^ (dyadicExp n - 1)) :=
      hb_pos (2 ^ (dyadicExp n - 1)) Nat.one_le_two_pow
    have hbm_pos : 0 < b (2 ^ dyadicExp n) := hb_pos (2 ^ dyadicExp n) Nat.one_le_two_pow
    have hbn_ge : b (2 ^ (dyadicExp n - 1)) ≤ b n := hb_mono hnm_lo
    rw [maximalCenteredTruncPartialSum_apply, abs_div,
      abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hbn_pos]
    have hsub_set : Finset.Icc 1 n ⊆ Finset.Ico 1 (2 ^ dyadicExp n) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
      omega
    have hsplit : ∀ j ∈ Finset.Icc 1 n,
        |centeredTruncPartialSum X P b n j ω| ≤
          |centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω| +
            |∑ i ∈ Finset.Icc 1 j,
              ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P| := by
      intro j _
      have heq : centeredTruncPartialSum X P b n j ω =
          centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω +
            ∑ i ∈ Finset.Icc 1 j,
              ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P := by
        rw [centeredTruncPartialSum_apply, centeredTruncPartialSum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hint_m := integrable_truncInd b (hX i) (2 ^ dyadicExp n)
        have hint_n := integrable_truncInd b (hX i) n
        rw [integral_sub hint_m hint_n]
        ring
      rw [heq]
      exact abs_add_le _ _
    have hmax_le : finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ centeredTruncPartialSum X P b n j ω) ≤
        finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
          (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) +
        finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
            ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P) := by
      rw [finsetMaxAbs_le_iff (add_nonneg (finsetMaxAbs_nonneg _ _) (finsetMaxAbs_nonneg _ _))]
      intro j hj
      have ha1 := abs_le_finsetMaxAbs
        (f := fun j' ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j' ω) (hsub_set hj)
      have ha2 := abs_le_finsetMaxAbs
        (f := fun j' ↦ ∑ i ∈ Finset.Icc 1 j',
          ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P) (hsub_set hj)
      exact (hsplit j hj).trans (add_le_add ha1 ha2)
    have hK_le : finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
            ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P) /
          b (2 ^ (dyadicExp n - 1)) ≤
        dyadicShiftBound X P b (dyadicExp n) := by
      have h1 := abs_le_finsetMaxAbs (f := fun n' ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
          ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n' ω') ∂P) /
        b (2 ^ (dyadicExp n - 1))) hn_mem
      rwa [abs_of_nonneg (div_nonneg (finsetMaxAbs_nonneg _ _) hbm1_pos.le)] at h1
    have hM_le : finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
          (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) /
          b (2 ^ (dyadicExp n - 1)) ≤
        C * dyadicFullRatio X P b (dyadicExp n) ω := by
      rw [dyadicFullRatio]
      have hratio_eq : finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
            (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) /
            b (2 ^ (dyadicExp n - 1)) =
          (b (2 ^ dyadicExp n) / b (2 ^ (dyadicExp n - 1))) *
            (finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
              (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) /
              b (2 ^ dyadicExp n)) := by
        field_simp [hbm_pos.ne', hbm1_pos.ne']
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_right (hC (dyadicExp n) hm_ge)
        (div_nonneg (finsetMaxAbs_nonneg _ _) hbm_pos.le)
    calc finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ centeredTruncPartialSum X P b n j ω) / b n
        ≤ finsetMaxAbs (Finset.Icc 1 n)
            (fun j ↦ centeredTruncPartialSum X P b n j ω) / b (2 ^ (dyadicExp n - 1)) :=
          div_le_div_of_nonneg_left (finsetMaxAbs_nonneg _ _) hbm1_pos hbn_ge
      _ ≤ (finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
            (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) +
          finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
            (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
              ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P)) /
          b (2 ^ (dyadicExp n - 1)) :=
          div_le_div_of_nonneg_right hmax_le hbm1_pos.le
      _ = finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
            (fun j ↦ centeredTruncPartialSum X P b (2 ^ dyadicExp n) j ω) /
            b (2 ^ (dyadicExp n - 1)) +
          finsetMaxAbs (Finset.Ico 1 (2 ^ dyadicExp n))
            (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
              ∫ ω', (truncInd X b i (2 ^ dyadicExp n) ω' - truncInd X b i n ω') ∂P) /
            b (2 ^ (dyadicExp n - 1)) :=
          add_div _ _ _
      _ ≤ C * dyadicFullRatio X P b (dyadicExp n) ω + dyadicShiftBound X P b (dyadicExp n) :=
          add_le_add hM_le hK_le

end Papers.arxiv_2208_00130
