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

public import Papers.arxiv_2208_00130.DyadicReduction

/-!
# Rio's Dyadic Chaining Inequality and Maximal WLLN (Theorem 2)

This module formalizes the core proof of Theorem 2 in Section 2 (lines 424–519) of Lê Văn Thành,
*On weak laws of large numbers for maximal partial sums of pairwise independent random variables*
(`arXiv:2208.00130`):

* **Rio's dyadic chaining decomposition (`dyadicDiffCentered`, `rio_dyadic_max_bound`)**:
  Equation (2.10), bounding the dyadic maximal truncated partial sum by two sums of
  dyadic block maxima and a deterministic dyadic tail bias sum.
* **Asymptotic vanishing of the dyadic tail bias (`tendsto_two_pow_mul_tail_dyadic`,
  `tendsto_dyadic_bias_sum_div`)**: Equations (2.11) and (2.13).
* **Second-moment dyadic block estimates (`rioLambda`, `sum_rioLambda_le`,
  `tendsto_rio_dyadic_diff_max_sum`, `tendsto_rio_dyadic_level_max_sum`, `thm_main_dyadic`)**:
  Equations (2.14)–(2.20) and Equation (2.9).
* **Theorem 2 (`thm_main`)**: the maximal weak law of large numbers for
  pairwise independent stochastically dominated sequences under slowly varying normalization.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped ENNReal NNReal

/-! ## Centered dyadic truncation difference and Rio's dyadic chaining inequality -/

/-- Centered absolute dyadic truncation difference
`Y_{i, m} = |X_{i, 2^m} - X_{i, 2^{m-1}}| - E[|X_{i, 2^m} - X_{i, 2^{m-1}}|]`
(Section 2, line 438). -/
noncomputable def dyadicDiffCentered {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (i m : ℕ) (ω : Ω) : ℝ :=
  |truncInd X b i (2 ^ m) ω - truncInd X b i (2 ^ (m - 1)) ω| -
    ∫ ω', |truncInd X b i (2 ^ m) ω' - truncInd X b i (2 ^ (m - 1)) ω'| ∂P

@[simp]
theorem dyadicDiffCentered_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (i m : ℕ) (ω : Ω) :
    dyadicDiffCentered X P b i m ω =
      |truncInd X b i (2 ^ m) ω - truncInd X b i (2 ^ (m - 1)) ω| -
        ∫ ω', |truncInd X b i (2 ^ m) ω' - truncInd X b i (2 ^ (m - 1)) ω'| ∂P := by
  rfl

theorem dyadicDiffCentered_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (i m : ℕ) :
    dyadicDiffCentered X P b i m =
      fun ω ↦ |truncInd X b i (2 ^ m) ω - truncInd X b i (2 ^ (m - 1)) ω| -
        ∫ ω', |truncInd X b i (2 ^ m) ω' - truncInd X b i (2 ^ (m - 1)) ω'| ∂P := by
  rfl

theorem sum_Icc_sub_sum_Icc {a j : ℕ} (haj : a ≤ j) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 j, f i) - (∑ i ∈ Finset.Icc 1 a, f i) =
      ∑ i ∈ Finset.Icc (a + 1) j, f i := by
  have hunion : Finset.Icc 1 j = Finset.Icc 1 a ∪ Finset.Icc (a + 1) j := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) j) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

theorem sum_Icc_sub_pred (D : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (D m - D (m - 1)) = D n - D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem abs_truncInd_sub_le_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    {i n N : ℕ} (hbn : b n ≤ b N) (hbN : 0 ≤ b N) (ω : Ω) :
    |truncInd X b i N ω - truncInd X b i n ω| ≤
      {ω' | b n < |X i ω'|}.indicator (fun _ ↦ b N) ω := by
  rw [truncInd_apply, truncInd_apply]
  by_cases h1 : |X i ω| ≤ b n
  · have h2 : |X i ω| ≤ b N := h1.trans hbn
    have hnot : ω ∉ {ω' | b n < |X i ω'|} := not_lt.mpr h1
    simp [h1, h2, hnot]
  · have hmem : ω ∈ {ω' | b n < |X i ω'|} := not_le.mp h1
    rw [indicator_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h h1, sub_zero]
    split_ifs with h2
    · exact h2
    · simpa using hbN

private theorem integral_abs_truncInd_sub_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} {i n N : ℕ}
    (hXi : AEMeasurable (X i) P) (hbn_pos : 0 ≤ b n) (hbnN : b n ≤ b N)
    (hdom : IsStochasticallyDominated X P Y PY) :
    ∫ ω, |truncInd X b i N ω - truncInd X b i n ω| ∂P ≤
      b N * PY.real {ω' | b n < |Y ω'|} := by
  have hbN_pos : 0 ≤ b N := hbn_pos.trans hbnN
  have hintN : Integrable (truncInd X b i N) P := integrable_truncInd b hXi N
  have hintn : Integrable (truncInd X b i n) P := integrable_truncInd b hXi n
  have hmeas_set : NullMeasurableSet {ω | b n < |X i ω|} P :=
    hXi.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : Integrable ({ω | b n < |X i ω|}.indicator (fun _ ↦ b N)) P :=
    (integrable_const (b N)).indicator₀ hmeas_set
  calc ∫ ω, |truncInd X b i N ω - truncInd X b i n ω| ∂P
      ≤ ∫ ω, {ω' | b n < |X i ω'|}.indicator (fun _ ↦ b N) ω ∂P :=
        integral_mono (hintN.sub hintn).abs hind_int
          (abs_truncInd_sub_le_indicator X b hbnN hbN_pos)
    _ = P.real {ω | b n < |X i ω|} * b N := by
        rw [integral_indicator₀ hmeas_set, setIntegral_const, smul_eq_mul]
    _ = b N * P.real {ω | b n < |X i ω|} := mul_comm _ _
    _ ≤ b N * PY.real {ω' | b n < |Y ω'|} :=
        mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b n) hbn_pos) hbN_pos

private theorem rio_step_level_diff_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) {n m j : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hj : j < 2 ^ n) (ω : Ω) :
    |dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ (m - 1)) * 2 ^ (m - 1)) ω -
        dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ m) * 2 ^ m) ω| ≤
      finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
          (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P)) := by
  let k := j / 2 ^ m
  have hk_lt : k < 2 ^ (n - m) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_of_le hmn]
    exact hj
  have hk_mem : k ∈ Finset.range (2 ^ (n - m)) := Finset.mem_range.mpr hk_lt
  have hpow_m : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
  have hdiv_k : (j / 2 ^ (m - 1)) / 2 = k := by
    dsimp [k]
    rw [hpow_m, Nat.div_div_eq_div_mul]
  have hmod : (j / 2 ^ (m - 1)) % 2 = 0 ∨ (j / 2 ^ (m - 1)) % 2 = 1 := by omega
  have hdiv_eq : j / 2 ^ (m - 1) = 2 * k + (j / 2 ^ (m - 1)) % 2 := by
    have h1 := (Nat.div_add_mod (j / 2 ^ (m - 1)) 2).symm
    rwa [hdiv_k] at h1
  rcases hmod with h0 | h1
  · have hj_eq : (j / 2 ^ (m - 1)) * 2 ^ (m - 1) = k * 2 ^ m := by
      rw [hdiv_eq, h0, add_zero, hpow_m]
      ring
    rw [hj_eq, sub_self, abs_zero]
    exact finsetMaxAbs_nonneg _ _
  · have hj_eq : (j / 2 ^ (m - 1)) * 2 ^ (m - 1) = k * 2 ^ m + 2 ^ (m - 1) := by
      rw [hdiv_eq, h1, hpow_m]
      ring
    rw [hj_eq, dyadicTruncPartialSum_apply, dyadicTruncPartialSum_apply,
      sum_Icc_sub_sum_Icc (Nat.le_add_right (k * 2 ^ m) (2 ^ (m - 1)))]
    exact abs_le_finsetMaxAbs
      (f := fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) (k' * 2 ^ m + 2 ^ (m - 1)),
        (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P))
      hk_mem

private theorem rio_step_trunc_diff_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY)
    {n m j : ℕ} (_hm1 : 1 ≤ m) (hmn : m ≤ n) (hj : j < 2 ^ n) (ω : Ω) :
    |(dyadicTruncPartialSum X P b m j ω -
        dyadicTruncPartialSum X P b m ((j / 2 ^ m) * 2 ^ m) ω) -
      (dyadicTruncPartialSum X P b (m - 1) j ω -
        dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ m) * 2 ^ m) ω)| ≤
      finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
          dyadicDiffCentered X P b i m ω) +
      (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
  let k := j / 2 ^ m
  have hk_lt : k < 2 ^ (n - m) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_of_le hmn]
    exact hj
  have hk_mem : k ∈ Finset.range (2 ^ (n - m)) := Finset.mem_range.mpr hk_lt
  have hkm_le : k * 2 ^ m ≤ j := Nat.div_mul_le_self j (2 ^ m)
  have hj_lt_succ : j < (k + 1) * 2 ^ m := by
    have hdiv_mod := Nat.div_add_mod j (2 ^ m)
    have hmod_lt : j % 2 ^ m < 2 ^ m := Nat.mod_lt j (pow_pos zero_lt_two m)
    dsimp [k]
    nlinarith
  have hsub_Icc : Finset.Icc (k * 2 ^ m + 1) j ⊆
      Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m) := by
    intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  have h1 : dyadicTruncPartialSum X P b m j ω -
        dyadicTruncPartialSum X P b m (k * 2 ^ m) ω =
      ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j,
        (truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P) := by
    rw [dyadicTruncPartialSum_apply, dyadicTruncPartialSum_apply]
    exact sum_Icc_sub_sum_Icc hkm_le _
  have h2 : dyadicTruncPartialSum X P b (m - 1) j ω -
        dyadicTruncPartialSum X P b (m - 1) (k * 2 ^ m) ω =
      ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j,
        (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P) := by
    rw [dyadicTruncPartialSum_apply, dyadicTruncPartialSum_apply]
    exact sum_Icc_sub_sum_Icc hkm_le _
  change |(dyadicTruncPartialSum X P b m j ω -
        dyadicTruncPartialSum X P b m (k * 2 ^ m) ω) -
      (dyadicTruncPartialSum X P b (m - 1) j ω -
        dyadicTruncPartialSum X P b (m - 1) (k * 2 ^ m) ω)| ≤ _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  let Δ : ℕ → Ω → ℝ := fun i ω' ↦ truncInd X b i (2 ^ m) ω' - truncInd X b i (2 ^ (m - 1)) ω'
  have hterm_le : ∀ i,
      |(truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P) -
        (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P)| ≤
      |Δ i ω| + ∫ ω', |Δ i ω'| ∂P := by
    intro i
    have hint_m := integrable_truncInd b (hX i) (2 ^ m)
    have hint_m1 := integrable_truncInd b (hX i) (2 ^ (m - 1))
    have heq : (truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P) -
        (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P) =
        Δ i ω - ∫ ω', Δ i ω' ∂P := by
      dsimp [Δ]
      rw [integral_sub hint_m hint_m1]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add_right abs_integral_le_integral_abs _)
  have hnonneg : ∀ i, 0 ≤ |Δ i ω| + ∫ ω', |Δ i ω'| ∂P := fun i ↦
    add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hsum_le1 : |∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j,
      ((truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P) -
        (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P))| ≤
      ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), (|Δ i ω| + ∫ ω', |Δ i ω'| ∂P) := by
    calc |∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j, _|
        ≤ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j, (|Δ i ω| + ∫ ω', |Δ i ω'| ∂P) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ ≤ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            (|Δ i ω| + ∫ ω', |Δ i ω'| ∂P) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun i _ _ ↦ hnonneg i
  have hsplit_sum : ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
        (|Δ i ω| + ∫ ω', |Δ i ω'| ∂P) =
      (∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), dyadicDiffCentered X P b i m ω) +
      2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', |Δ i ω'| ∂P := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [dyadicDiffCentered, Δ]
    ring
  have hfirst_le : ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
        dyadicDiffCentered X P b i m ω ≤
      finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) ((k' + 1) * 2 ^ m),
          dyadicDiffCentered X P b i m ω) :=
    (le_abs_self _).trans
      (abs_le_finsetMaxAbs
        (f := fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) ((k' + 1) * 2 ^ m),
          dyadicDiffCentered X P b i m ω)
        hk_mem)
  have hbm1_pos : 0 < b (2 ^ (m - 1)) := hb_pos (2 ^ (m - 1)) Nat.one_le_two_pow
  have hbm_mono : b (2 ^ (m - 1)) ≤ b (2 ^ m) :=
    hb_mono (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))
  have hcard : (Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m)).card = 2 ^ m := by
    rw [Nat.card_Icc, add_mul, one_mul, Nat.add_right_comm, Nat.add_sub_cancel_left]
  have hsecond_le : 2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
        ∫ ω', |Δ i ω'| ∂P ≤
      (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
    have hsum_int : ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', |Δ i ω'| ∂P ≤
        ∑ _i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
          b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} :=
      Finset.sum_le_sum fun i _ ↦
        integral_abs_truncInd_sub_le (hX i) hbm1_pos.le hbm_mono hdom
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_int
    calc 2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', |Δ i ω'| ∂P
        ≤ 2 * ((2 : ℝ) ^ m * (b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|})) :=
          mul_le_mul_of_nonneg_left hsum_int zero_le_two
      _ = (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
          rw [pow_succ']
          ring
  exact hsum_le1.trans (hsplit_sum.le.trans (add_le_add hfirst_le hsecond_le))

/-- **Rio's dyadic chaining inequality (Equation (2.10), Section 2, lines 440–447)**:
for any sequence `{X_i}` stochastically dominated by `Y` and any nondecreasing positive sequence
`{b_n}`, the maximal dyadic truncated partial sum `max_{1 ≤ j < 2^n} |S_{j, n}|` is bounded
pointwise by the sum of two dyadic block maxima and a deterministic dyadic tail bias sum. -/
theorem rio_dyadic_max_bound {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY) (n : ℕ) (ω : Ω) :
    maximalDyadicTruncPartialSum X P b n ω ≤
      (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
            (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P))) +
      (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            dyadicDiffCentered X P b i m ω)) +
      ∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
  rw [maximalDyadicTruncPartialSum_apply]
  have hrhs_nonneg : 0 ≤
      (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
            (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P))) +
      (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            dyadicDiffCentered X P b i m ω)) +
      ∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _
    · exact Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _
    · refine Finset.sum_nonneg fun m _ ↦ ?_
      have hbm : 0 < b (2 ^ m) := hb_pos (2 ^ m) Nat.one_le_two_pow
      positivity
  rw [finsetMaxAbs_le_iff hrhs_nonneg]
  intro j hj
  rcases Finset.mem_Ico.mp hj with ⟨_, hjn⟩
  let D : ℕ → ℝ := fun m ↦
    dyadicTruncPartialSum X P b m j ω -
      dyadicTruncPartialSum X P b m ((j / 2 ^ m) * 2 ^ m) ω
  have hD0 : D 0 = 0 := by simp [D]
  have hDn : D n = dyadicTruncPartialSum X P b n j ω := by
    dsimp [D]
    rw [Nat.div_eq_zero_iff.mpr (Or.inr hjn), zero_mul, dyadicTruncPartialSum_zero, sub_zero]
  have htele : dyadicTruncPartialSum X P b n j ω =
      ∑ m ∈ Finset.Icc 1 n, (D m - D (m - 1)) := by
    rw [sum_Icc_sub_pred D n, hDn, hD0, sub_zero]
  rw [htele, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  have hsplit : D m - D (m - 1) =
      (dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ (m - 1)) * 2 ^ (m - 1)) ω -
        dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ m) * 2 ^ m) ω) +
      ((dyadicTruncPartialSum X P b m j ω -
          dyadicTruncPartialSum X P b m ((j / 2 ^ m) * 2 ^ m) ω) -
        (dyadicTruncPartialSum X P b (m - 1) j ω -
          dyadicTruncPartialSum X P b (m - 1) ((j / 2 ^ m) * 2 ^ m) ω)) := by
    dsimp [D]
    ring
  rw [hsplit, add_assoc]
  exact (abs_add_le _ _).trans
    (add_le_add (rio_step_level_diff_le X P b hm1 hmn hjn ω)
      (rio_step_trunc_diff_le hX hb_mono hb_pos hdom hm1 hmn hjn ω))

/-! ## Equations (2.11) and (2.13): Vanishing of the Dyadic Tail Bias -/

/-- **Equation (2.11) (`tendsto_two_pow_mul_tail_dyadic`, Section 2, line 450)**:
if `n * PY(|Y| > b_n) → 0` as `n → ∞`, then `2^{m+1} * PY(|Y| > b_{2^{m-1}}) → 0` as `m → ∞`. -/
theorem tendsto_two_pow_mul_tail_dyadic {Ω' : Type*} [MeasurableSpace Ω']
    {PY : Measure Ω'} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|})
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ 2 ^ (m - 1)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
        fun k ↦ ⟨k + 1, le_rfl⟩
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h1
  have hlim : Tendsto
      (fun m : ℕ ↦ 4 * (((2 ^ (m - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}))
      atTop (𝓝 0) := by
    simpa using (htail.comp hpow).const_mul 4
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h2m : (2 : ℝ) ^ (m + 1) = 4 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hm_eq : m + 1 = (m - 1) + 2 := by omega
    rw [hm_eq, pow_add, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [h2m, mul_assoc]

private theorem normalizer_two_pow_eq (p : ℝ) (L : ℝ → ℝ) (m : ℕ) :
    normalizer p L (2 ^ m) = ((2 : ℝ) ^ (1 / p)) ^ m * L ((2 : ℝ) ^ m) := by
  rw [normalizer_apply, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ) (1 / p),
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- **Equation (2.13) (`tendsto_dyadic_bias_sum_div`, Section 2, lines 457–461)**:
under Karamata's geometric sum bound (2.12) and Toeplitz's lemma, the normalized
dyadic bias sum `(∑_{m=1}^n 2^{m+1} b_{2^m} PY(|Y| > b_{2^{m-1}})) / b_{2^n}` converges to `0`. -/
theorem tendsto_dyadic_bias_sum_div {Ω' : Type*} [MeasurableSpace Ω']
    {PY : Measure Ω'} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp : 0 < p) (hL : IsRegularSlowlyVarying L (1 / p))
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (∑ m ∈ Finset.Icc 1 n,
          (2 : ℝ) ^ (m + 1) * normalizer p L (2 ^ m) *
            PY.real {ω' | normalizer p L (2 ^ (m - 1)) < |Y ω'|}) /
          normalizer p L (2 ^ n))
      atTop (𝓝 0) := by
  let α : ℝ := (2 : ℝ) ^ (1 / p)
  have hα : 1 < α := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp)
  have hb_eq : ∀ m : ℕ, normalizer p L (2 ^ m) = α ^ m * L ((2 : ℝ) ^ m) :=
    normalizer_two_pow_eq p L
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_geom_sum_bound_of_isSlowlyVarying hL.isSlowlyVarying (fun _ hx ↦ hL.pos hx) hα
      (by norm_num : (1 : ℝ) ≤ 2)
  have hw_pos : ∀ m ≥ 1, 0 < normalizer p L (2 ^ m) :=
    fun m _ ↦ hL.normalizer_pos Nat.one_le_two_pow
  have hw_sum : ∀ n : ℕ,
      ∑ m ∈ Finset.Icc 1 n, normalizer p L (2 ^ m) ≤ C * normalizer p L (2 ^ n) := by
    intro n
    simp only [hb_eq]
    exact hC n
  have hw_top : Tendsto (fun n : ℕ ↦ normalizer p L (2 ^ n)) atTop atTop := by
    simp only [hb_eq]
    exact tendsto_geom_mul_atTop_of_isSlowlyVarying hL.isSlowlyVarying (fun _ hx ↦ hL.pos hx) hα
      (by norm_num : (1 : ℝ) ≤ 2)
  have hc := tendsto_two_pow_mul_tail_dyadic htail
  have htoep := tendsto_weighted_sum_div_of_tendsto_zero hC_pos hw_pos hw_sum hw_top hc
  refine htoep.congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-! ## Equations (2.14)–(2.20): Dyadic Block Thresholds and Second-Moment Estimates -/

/-- The dyadic threshold weights `\lambda_{m, n} = \varepsilon_1 2^{b m} 2^{a n} L(2^n)`
(Equation (2.14), Section 2, line 468). -/
noncomputable def rioLambda (a b_exp : ℝ) (L : ℝ → ℝ) (ε₁ : ℝ) (m n : ℕ) : ℝ :=
  ε₁ * ((2 : ℝ) ^ b_exp) ^ m * ((2 : ℝ) ^ a) ^ n * L ((2 : ℝ) ^ n)

@[simp]
theorem rioLambda_apply (a b_exp : ℝ) (L : ℝ → ℝ) (ε₁ : ℝ) (m n : ℕ) :
    rioLambda a b_exp L ε₁ m n =
      ε₁ * ((2 : ℝ) ^ b_exp) ^ m * ((2 : ℝ) ^ a) ^ n * L ((2 : ℝ) ^ n) := by rfl

theorem rioLambda_def (a b_exp : ℝ) (L : ℝ → ℝ) (ε₁ : ℝ) (m n : ℕ) :
    rioLambda a b_exp L ε₁ m n =
      ε₁ * ((2 : ℝ) ^ b_exp) ^ m * ((2 : ℝ) ^ a) ^ n * L ((2 : ℝ) ^ n) := by rfl

private theorem geom_sum_Icc_le_of_one_lt {R : ℝ} (hR : 1 < R) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, R ^ m ≤ (R / (R - 1)) * R ^ n := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR1_pos : 0 < R - 1 := sub_pos.mpr hR
  have hid : ∀ k : ℕ, (R - 1) * (∑ m ∈ Finset.Icc 1 k, R ^ m) + R = R * R ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, pow_succ']
      linear_combination ih
  rw [div_mul_eq_mul_div, le_div_iff₀ hR1_pos, mul_comm]
  linarith [hid n]

/-- **Equation (2.15) (`sum_rioLambda_le`, Section 2, line 473)**:
for `a + b_exp = 1 / p`, `b_exp > 0`, and `ε₁ ≥ 0`,
`∑_{m=1}^n \lambda_{m, n} ≤ (2^{b_exp} / (2^{b_exp} - 1)) * ε₁ * b_{2^n}`. -/
theorem sum_rioLambda_le {p a b_exp ε₁ : ℝ} {L : ℝ → ℝ}
    (hab : a + b_exp = 1 / p) (hb_exp : 0 < b_exp) (hε₁ : 0 ≤ ε₁)
    (hL_pos : ∀ x > 0, 0 < L x) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, rioLambda a b_exp L ε₁ m n ≤
      ((2 : ℝ) ^ b_exp / ((2 : ℝ) ^ b_exp - 1)) * ε₁ * normalizer p L (2 ^ n) := by
  let A : ℝ := (2 : ℝ) ^ a
  let B : ℝ := (2 : ℝ) ^ b_exp
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) hb_exp
  have hA_pos : 0 < A := Real.rpow_pos_of_pos zero_lt_two a
  have hLn_pos : 0 < L ((2 : ℝ) ^ n) := hL_pos _ (pow_pos zero_lt_two n)
  have hnorm_eq : normalizer p L (2 ^ n) = B ^ n * (A ^ n * L ((2 : ℝ) ^ n)) := by
    rw [normalizer_two_pow_eq, ← hab, Real.rpow_add zero_lt_two]
    dsimp [A, B]
    rw [mul_pow]
    ring
  have hsum_eq : ∑ m ∈ Finset.Icc 1 n, rioLambda a b_exp L ε₁ m n =
      (∑ m ∈ Finset.Icc 1 n, B ^ m) * (ε₁ * A ^ n * L ((2 : ℝ) ^ n)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [rioLambda_apply]
    dsimp [A, B]
    ring
  rw [hsum_eq, hnorm_eq]
  have hgeom := geom_sum_Icc_le_of_one_lt hB n
  calc (∑ m ∈ Finset.Icc 1 n, B ^ m) * (ε₁ * A ^ n * L ((2 : ℝ) ^ n))
      ≤ ((B / (B - 1)) * B ^ n) * (ε₁ * A ^ n * L ((2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = (B / (B - 1)) * ε₁ * (B ^ n * (A ^ n * L ((2 : ℝ) ^ n))) := by ring

private theorem geom_sum_Icc_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, r ^ m ≤ 1 / (1 - r) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∀ k : ℕ, (1 - r) * (∑ m ∈ Finset.Icc 1 k, r ^ m) + r ^ (k + 1) = r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, pow_succ' r (k + 1)]
      linear_combination ih
  rw [le_div_iff₀ h1r_pos]
  have hpow_nonneg : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 (n + 1)
  linarith [hid n]

private theorem geom_weighted_double_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, r ^ m * (∑ k ∈ Finset.Icc 1 m, u k) ≤
      (1 / (1 - r)) * ∑ k ∈ Finset.Icc 1 n, r ^ k * u k := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  let R : ℕ → ℝ := fun m ↦ r ^ m * ∑ k ∈ Finset.Icc 1 m, u k
  have hR_nonneg : ∀ m, 0 ≤ R m := fun m ↦
    mul_nonneg (pow_nonneg hr0 m) (Finset.sum_nonneg fun k _ ↦ hu k)
  have hid : ∀ K : ℕ,
      (1 - r) * (∑ m ∈ Finset.Icc 1 K, R m) + r * R K =
        ∑ k ∈ Finset.Icc 1 K, r ^ k * u k := by
    intro K
    induction K with
    | zero => simp [R]
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc]; omega
      have hRK : R (K + 1) = r ^ (K + 1) * u (K + 1) + r * R K := by
        dsimp [R]
        rw [hIcc, Finset.sum_insert hnot, pow_succ']
        ring
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
      linear_combination ih + hRK
  rw [div_mul_eq_mul_div, le_div_iff₀ h1r_pos, one_mul, mul_comm]
  have hrR : 0 ≤ r * R n := mul_nonneg hr0 (hR_nonneg n)
  linarith [hid n]

theorem tendsto_rio_variance_sum_second {Ω' : Type*} [MeasurableSpace Ω']
    {PY : Measure Ω'} {Y : Ω' → ℝ} {p a b_exp ε₁ : ℝ} {L : ℝ → ℝ}
    (ha : 1 / 2 < a) (hab : a + b_exp = 1 / p) (hε₁ : 0 < ε₁)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        ∑ m ∈ Finset.Icc 1 n,
          (2 : ℝ) ^ n * (normalizer p L (2 ^ m)) ^ 2 *
            PY.real {ω' | normalizer p L (2 ^ (m - 1)) < |Y ω'|} /
            (rioLambda a b_exp L ε₁ m n) ^ 2)
      atTop (𝓝 0) := by
  let A : ℝ := (2 : ℝ) ^ a
  let B : ℝ := (2 : ℝ) ^ b_exp
  let α₂ : ℝ := A ^ 2 / 2
  have hA_gt : (2 : ℝ) ^ (1 / 2 : ℝ) < A :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  have hsqrt_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hA_sq : 2 < A ^ 2 := by
    have hpos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    nlinarith
  have hα₂ : 1 < α₂ := by dsimp [α₂]; linarith
  have hA_pow_sq : ∀ k : ℕ, (A ^ k) ^ 2 = (2 : ℝ) ^ k * α₂ ^ k := by
    intro k
    have h2 : A ^ 2 = 2 * α₂ := by dsimp [α₂]; ring
    calc (A ^ k) ^ 2 = (A ^ 2) ^ k := by ring
      _ = (2 * α₂) ^ k := by rw [h2]
      _ = (2 : ℝ) ^ k * α₂ ^ k := mul_pow 2 α₂ k
  have hB_pos : ∀ k : ℕ, 0 < B ^ k := fun k ↦ pow_pos (Real.rpow_pos_of_pos zero_lt_two _) k
  have hnorm_eq : ∀ k : ℕ, normalizer p L (2 ^ k) = A ^ k * B ^ k * L ((2 : ℝ) ^ k) := by
    intro k
    rw [normalizer_two_pow_eq, ← hab, Real.rpow_add zero_lt_two]
    dsimp [A, B]
    rw [mul_pow]
  have hL2_sv : IsSlowlyVarying (fun x : ℝ ↦ (L x) ^ 2) := by
    simpa [sq] using hL.isSlowlyVarying.mul hL.isSlowlyVarying
  have hL2_pos : ∀ x > 0, 0 < (L x) ^ 2 := fun x hx ↦ sq_pos_of_pos (hL.pos hx)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_geom_sum_bound_of_isSlowlyVarying hL2_sv hL2_pos hα₂ (by norm_num : (1 : ℝ) ≤ 2)
  let w : ℕ → ℝ := fun k ↦ α₂ ^ k * (L ((2 : ℝ) ^ k)) ^ 2
  let c : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (k + 1) * PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|}
  have hw_pos : ∀ k ≥ 1, 0 < w k := fun k _ ↦
    mul_pos (pow_pos (zero_lt_one.trans hα₂) k) (hL2_pos _ (pow_pos zero_lt_two k))
  have hw_top : Tendsto w atTop atTop :=
    tendsto_geom_mul_atTop_of_isSlowlyVarying hL2_sv hL2_pos hα₂ (by norm_num : (1 : ℝ) ≤ 2)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_two_pow_mul_tail_dyadic htail
  have htoep := tendsto_weighted_sum_div_of_tendsto_zero hC_pos hw_pos hC hw_top hc
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 / (2 * ε₁ ^ 2)) * ((∑ m ∈ Finset.Icc 1 n, w m * c m) / w n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using htoep.const_mul (1 / (2 * ε₁ ^ 2))
  refine hlim.congr fun n ↦ ?_
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hBm_ne : B ^ m ≠ 0 := (hB_pos m).ne'
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := (pow_pos zero_lt_two n).ne'
  have hwn_ne : α₂ ^ n ≠ 0 := (pow_pos (zero_lt_one.trans hα₂) n).ne'
  have hLn_ne : L ((2 : ℝ) ^ n) ≠ 0 := (hL.pos (pow_pos zero_lt_two n)).ne'
  have hε_ne : ε₁ ≠ 0 := hε₁.ne'
  have h1 : (normalizer p L (2 ^ m)) ^ 2 =
      (2 : ℝ) ^ m * α₂ ^ m * (B ^ m) ^ 2 * (L ((2 : ℝ) ^ m)) ^ 2 := by
    rw [hnorm_eq m]
    calc (A ^ m * B ^ m * L ((2 : ℝ) ^ m)) ^ 2
        = (A ^ m) ^ 2 * (B ^ m) ^ 2 * (L ((2 : ℝ) ^ m)) ^ 2 := by ring
      _ = (2 : ℝ) ^ m * α₂ ^ m * (B ^ m) ^ 2 * (L ((2 : ℝ) ^ m)) ^ 2 := by
          rw [hA_pow_sq m]
  have h2 : (rioLambda a b_exp L ε₁ m n) ^ 2 =
      ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * (α₂ ^ n * (L ((2 : ℝ) ^ n)) ^ 2) := by
    rw [rioLambda_apply]
    change (ε₁ * B ^ m * A ^ n * L ((2 : ℝ) ^ n)) ^ 2 =
      ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * (α₂ ^ n * (L ((2 : ℝ) ^ n)) ^ 2)
    calc (ε₁ * B ^ m * A ^ n * L ((2 : ℝ) ^ n)) ^ 2
        = ε₁ ^ 2 * (B ^ m) ^ 2 * (A ^ n) ^ 2 * (L ((2 : ℝ) ^ n)) ^ 2 := by ring
      _ = ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * (α₂ ^ n * (L ((2 : ℝ) ^ n)) ^ 2) := by
          rw [hA_pow_sq n]; ring
  have hc_eq : c m = 2 * (2 : ℝ) ^ m *
      PY.real {ω' | normalizer p L (2 ^ (m - 1)) < |Y ω'|} := by
    dsimp [c]; rw [pow_succ' (2 : ℝ) m]
  have hw_eq : ∀ k, w k = α₂ ^ k * (L ((2 : ℝ) ^ k)) ^ 2 := fun _ ↦ rfl
  rw [h1, h2, hc_eq, hw_eq m, hw_eq n]
  field_simp [hBm_ne, h2n_ne, hwn_ne, hLn_ne, hε_ne]

theorem tendsto_rio_variance_sum_first {Ω' : Type*} [MeasurableSpace Ω']
    {PY : Measure Ω'} {Y : Ω' → ℝ} {p a b_exp ε₁ : ℝ} {L : ℝ → ℝ}
    (ha : 1 / 2 < a) (hb_exp : 0 < b_exp) (hab : a + b_exp = 1 / p) (hε₁ : 0 < ε₁)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        ∑ m ∈ Finset.Icc 1 n,
          (2 : ℝ) ^ n *
            ((normalizer p L 1) ^ 2 +
              ∑ k ∈ Finset.Icc 1 (m - 1),
                (normalizer p L (2 ^ k)) ^ 2 *
                  PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|}) /
            (rioLambda a b_exp L ε₁ m n) ^ 2)
      atTop (𝓝 0) := by
  let A : ℝ := (2 : ℝ) ^ a
  let B : ℝ := (2 : ℝ) ^ b_exp
  let α₂ : ℝ := A ^ 2 / 2
  let r : ℝ := 1 / B ^ 2
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) hb_exp
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [div_lt_one (sq_pos_of_pos hB_pos)]
    nlinarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hA_gt : (2 : ℝ) ^ (1 / 2 : ℝ) < A :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  have hsqrt_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hA_sq : 2 < A ^ 2 := by
    have hpos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    nlinarith
  have hα₂ : 1 < α₂ := by dsimp [α₂]; linarith
  have hA_pow_sq : ∀ k : ℕ, (A ^ k) ^ 2 = (2 : ℝ) ^ k * α₂ ^ k := by
    intro k
    have h2 : A ^ 2 = 2 * α₂ := by dsimp [α₂]; ring
    calc (A ^ k) ^ 2 = (A ^ 2) ^ k := by ring
      _ = (2 * α₂) ^ k := by rw [h2]
      _ = (2 : ℝ) ^ k * α₂ ^ k := mul_pow 2 α₂ k
  have hnorm_eq : ∀ k : ℕ, normalizer p L (2 ^ k) = A ^ k * B ^ k * L ((2 : ℝ) ^ k) := by
    intro k
    rw [normalizer_two_pow_eq, ← hab, Real.rpow_add zero_lt_two]
    dsimp [A, B]
    rw [mul_pow]
  have hL2_sv : IsSlowlyVarying (fun x : ℝ ↦ (L x) ^ 2) := by
    simpa [sq] using hL.isSlowlyVarying.mul hL.isSlowlyVarying
  have hL2_pos : ∀ x > 0, 0 < (L x) ^ 2 := fun x hx ↦ sq_pos_of_pos (hL.pos hx)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_geom_sum_bound_of_isSlowlyVarying hL2_sv hL2_pos hα₂ (by norm_num : (1 : ℝ) ≤ 2)
  let w : ℕ → ℝ := fun k ↦ α₂ ^ k * (L ((2 : ℝ) ^ k)) ^ 2
  let c : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (k + 1) * PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|}
  have hw_pos : ∀ k ≥ 1, 0 < w k := fun k _ ↦
    mul_pos (pow_pos (zero_lt_one.trans hα₂) k) (hL2_pos _ (pow_pos zero_lt_two k))
  have hw_top : Tendsto w atTop atTop :=
    tendsto_geom_mul_atTop_of_isSlowlyVarying hL2_sv hL2_pos hα₂ (by norm_num : (1 : ℝ) ≤ 2)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_two_pow_mul_tail_dyadic htail
  have htoep := tendsto_weighted_sum_div_of_tendsto_zero hC_pos hw_pos hC hw_top hc
  have hinv_w : Tendsto (fun n : ℕ ↦ 1 / w n) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hw_top
  let K₁ : ℝ := 1 / (2 * ε₁ ^ 2 * (1 - r))
  let K₂ : ℝ := (normalizer p L 1) ^ 2 / (ε₁ ^ 2 * (1 - r))
  have hbound_lim : Tendsto
      (fun n : ℕ ↦ K₁ * ((∑ k ∈ Finset.Icc 1 n, w k * c k) / w n) + K₂ * (1 / w n))
      atTop (𝓝 0) := by
    simpa using (htoep.const_mul K₁).add (hinv_w.const_mul K₂)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hbound_lim
  · refine Finset.sum_nonneg fun m _ ↦ ?_
    refine div_nonneg (mul_nonneg (pow_nonneg zero_le_two n) (add_nonneg (sq_nonneg _) ?_))
      (sq_nonneg _)
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
  · let u : ℕ → ℝ := fun k ↦
      (normalizer p L (2 ^ k)) ^ 2 *
        PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|}
    have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
    have hwn_pos : 0 < w n :=
      mul_pos (pow_pos (zero_lt_one.trans hα₂) n) (hL2_pos _ (pow_pos zero_lt_two n))
    have hlam_eq : ∀ m : ℕ,
        (2 : ℝ) ^ n / (rioLambda a b_exp L ε₁ m n) ^ 2 =
          (1 / (ε₁ ^ 2 * w n)) * r ^ m := by
      intro m
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := (pow_pos zero_lt_two n).ne'
      have hBm_ne : B ^ m ≠ 0 := (pow_pos hB_pos m).ne'
      have hε_ne : ε₁ ≠ 0 := hε₁.ne'
      have hrm : r ^ m = 1 / (B ^ m) ^ 2 := by
        dsimp [r]; rw [one_div_pow, ← pow_mul, mul_comm 2 m, pow_mul]
      have hlam_sq : (rioLambda a b_exp L ε₁ m n) ^ 2 =
          ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * w n := by
        rw [rioLambda_apply]
        change (ε₁ * B ^ m * A ^ n * L ((2 : ℝ) ^ n)) ^ 2 =
          ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * (α₂ ^ n * (L ((2 : ℝ) ^ n)) ^ 2)
        calc (ε₁ * B ^ m * A ^ n * L ((2 : ℝ) ^ n)) ^ 2
            = ε₁ ^ 2 * (B ^ m) ^ 2 * (A ^ n) ^ 2 * (L ((2 : ℝ) ^ n)) ^ 2 := by ring
          _ = ε₁ ^ 2 * (B ^ m) ^ 2 * (2 : ℝ) ^ n * (α₂ ^ n * (L ((2 : ℝ) ^ n)) ^ 2) := by
              rw [hA_pow_sq n]; ring
      rw [hlam_sq, hrm]
      field_simp [h2n_ne, hwn_pos.ne', hBm_ne, hε_ne]
    have hruk_eq : ∀ k : ℕ, r ^ k * u k = (1 / 2) * (w k * c k) := by
      intro k
      have hBk_ne : B ^ k ≠ 0 := (pow_pos hB_pos k).ne'
      have hrk : r ^ k = 1 / (B ^ k) ^ 2 := by
        dsimp [r]; rw [one_div_pow, ← pow_mul, mul_comm 2 k, pow_mul]
      have huk : u k = (2 : ℝ) ^ k * (B ^ k) ^ 2 * w k *
          PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|} := by
        dsimp [u, w]
        rw [hnorm_eq k]
        calc (A ^ k * B ^ k * L ((2 : ℝ) ^ k)) ^ 2 *
              PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|}
            = (A ^ k) ^ 2 * (B ^ k) ^ 2 * (L ((2 : ℝ) ^ k)) ^ 2 *
                PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|} := by ring
          _ = (2 : ℝ) ^ k * (B ^ k) ^ 2 * (α₂ ^ k * (L ((2 : ℝ) ^ k)) ^ 2) *
                PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|} := by
              rw [hA_pow_sq k]; ring
      have hck : c k = 2 * (2 : ℝ) ^ k *
          PY.real {ω' | normalizer p L (2 ^ (k - 1)) < |Y ω'|} := by
        dsimp [c]; rw [pow_succ' (2 : ℝ) k]
      rw [hrk, huk, hck]
      field_simp [hBk_ne]
    have hsub_sum : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc 1 (m - 1), u k ≤ ∑ k ∈ Finset.Icc 1 m, u k := fun m ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.sub_le m 1)) fun k _ _ ↦ hu_nonneg k
    have hfac_nonneg : 0 ≤ 1 / (ε₁ ^ 2 * w n) := by positivity
    calc ∑ m ∈ Finset.Icc 1 n,
          (2 : ℝ) ^ n * ((normalizer p L 1) ^ 2 + ∑ k ∈ Finset.Icc 1 (m - 1), u k) /
            (rioLambda a b_exp L ε₁ m n) ^ 2
        = ∑ m ∈ Finset.Icc 1 n,
            ((2 : ℝ) ^ n / (rioLambda a b_exp L ε₁ m n) ^ 2) *
              ((normalizer p L 1) ^ 2 + ∑ k ∈ Finset.Icc 1 (m - 1), u k) := by
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Finset.Icc 1 n,
            ((1 / (ε₁ ^ 2 * w n)) * r ^ m) *
              ((normalizer p L 1) ^ 2 + ∑ k ∈ Finset.Icc 1 m, u k) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [hlam_eq m]
          exact mul_le_mul_of_nonneg_left (add_le_add_right (hsub_sum m) _)
            (mul_nonneg hfac_nonneg (pow_nonneg hr_pos.le m))
      _ = (1 / (ε₁ ^ 2 * w n)) *
            ((∑ m ∈ Finset.Icc 1 n, r ^ m * ∑ k ∈ Finset.Icc 1 m, u k) +
              (normalizer p L 1) ^ 2 * ∑ m ∈ Finset.Icc 1 n, r ^ m) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ (1 / (ε₁ ^ 2 * w n)) *
            ((1 / (1 - r)) * (∑ k ∈ Finset.Icc 1 n, r ^ k * u k) +
              (normalizer p L 1) ^ 2 * (1 / (1 - r))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hfac_nonneg
          · exact geom_weighted_double_sum_le hr_pos.le hr_lt_one hu_nonneg n
          · exact mul_le_mul_of_nonneg_left
              (geom_sum_Icc_le_of_lt_one hr_pos.le hr_lt_one n) (sq_nonneg _)
      _ = K₁ * ((∑ k ∈ Finset.Icc 1 n, w k * c k) / w n) + K₂ * (1 / w n) := by
          have hsum_ru : ∑ k ∈ Finset.Icc 1 n, r ^ k * u k =
              (1 / 2) * ∑ k ∈ Finset.Icc 1 n, w k * c k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ hruk_eq k
          rw [hsum_ru]
          dsimp [K₁, K₂]
          field_simp [hε₁.ne', hwn_pos.ne', h1r_pos.ne']

/-! ## Second-moment Markov inequality and dyadic shell variance bounds -/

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

private theorem measureReal_ge_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f P) (hf_int : Integrable (fun ω ↦ (f ω) ^ 2) P)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ f ω} ≤ (∫ ω, (f ω) ^ 2 ∂P) / c ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hc)]
  have hset : NullMeasurableSet {ω | c ≤ f ω} P :=
    hf_meas.nullMeasurable measurableSet_Ici
  have hind_int : Integrable ({ω | c ≤ f ω}.indicator (fun _ ↦ c ^ 2)) P :=
    (integrable_const (c ^ 2)).indicator₀ hset
  have hle : ∀ ω, {ω' | c ≤ f ω'}.indicator (fun _ ↦ c ^ 2) ω ≤ (f ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ {ω' | c ≤ f ω'}
    · rw [indicator_of_mem hω]
      have h1 : c ≤ f ω := hω
      nlinarith
    · rw [indicator_of_notMem hω]
      exact sq_nonneg (f ω)
  calc P.real {ω | c ≤ f ω} * c ^ 2
      = ∫ ω, {ω' | c ≤ f ω'}.indicator (fun _ ↦ c ^ 2) ω ∂P := by
        rw [integral_indicator₀ hset, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_mono hind_int hf_int hle

theorem measureReal_sum_finsetMaxAbs_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (B : ℕ → ℕ → Ω → ℝ) (lam v : ℕ → ℝ) {C : ℝ}
    (hlam : ∀ m ∈ Finset.Icc 1 n, 0 < lam m)
    (hB_meas : ∀ m ∈ Finset.Icc 1 n, ∀ k ∈ Finset.range (2 ^ (n - m)),
      AEMeasurable (B m k) P)
    (hB_sq_int : ∀ m ∈ Finset.Icc 1 n, ∀ k ∈ Finset.range (2 ^ (n - m)),
      Integrable (fun ω ↦ (B m k ω) ^ 2) P)
    (hB_bound : ∀ m ∈ Finset.Icc 1 n, ∀ k ∈ Finset.range (2 ^ (n - m)),
      ∫ ω, (B m k ω) ^ 2 ∂P ≤ C * (2 : ℝ) ^ m * v m) :
    P.real {ω | (∑ m ∈ Finset.Icc 1 n, lam m) ≤
        ∑ m ∈ Finset.Icc 1 n,
          finsetMaxAbs (Finset.range (2 ^ (n - m))) (fun k ↦ B m k ω)} ≤
      C * ∑ m ∈ Finset.Icc 1 n, (2 : ℝ) ^ n * v m / (lam m) ^ 2 := by
  let M : ℕ → Ω → ℝ := fun m ω ↦
    finsetMaxAbs (Finset.range (2 ^ (n - m))) (fun k ↦ B m k ω)
  have hsub : {ω | (∑ m ∈ Finset.Icc 1 n, lam m) ≤ ∑ m ∈ Finset.Icc 1 n, M m ω} ⊆
      ⋃ m ∈ Finset.Icc 1 n, {ω | lam m ≤ M m ω} := by
    intro ω hω
    simp only [mem_ofPred, mem_iUnion] at hω ⊢
    by_contra! hall
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hall
    linarith
  have hM_bound : ∀ m ∈ Finset.Icc 1 n,
      P.real {ω | lam m ≤ M m ω} ≤ C * ((2 : ℝ) ^ n * v m / (lam m) ^ 2) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨_, hmn⟩
    have hM_meas : AEMeasurable (M m) P :=
      aemeasurable_finsetMaxAbs _ (hB_meas m hm)
    have hsum_int : Integrable
        (fun ω ↦ ∑ k ∈ Finset.range (2 ^ (n - m)), (B m k ω) ^ 2) P :=
      integrable_finsetSum _ fun k hk ↦ hB_sq_int m hm k hk
    have hM_sq_int : Integrable (fun ω ↦ (M m ω) ^ 2) P := by
      refine hsum_int.mono' (hM_meas.pow_const 2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact finsetMaxAbs_sq_le_sum_sq _ _
    have h1 := measureReal_ge_le_integral_sq_div hM_meas hM_sq_int (hlam m hm)
    have h2 : ∫ ω, (M m ω) ^ 2 ∂P ≤ C * (2 : ℝ) ^ n * v m := by
      calc ∫ ω, (M m ω) ^ 2 ∂P
          ≤ ∫ ω, (∑ k ∈ Finset.range (2 ^ (n - m)), (B m k ω) ^ 2) ∂P :=
            integral_mono hM_sq_int hsum_int fun ω ↦ finsetMaxAbs_sq_le_sum_sq _ _
        _ = ∑ k ∈ Finset.range (2 ^ (n - m)), ∫ ω, (B m k ω) ^ 2 ∂P :=
            integral_finsetSum _ fun k hk ↦ hB_sq_int m hm k hk
        _ ≤ ∑ _k ∈ Finset.range (2 ^ (n - m)), C * (2 : ℝ) ^ m * v m :=
            Finset.sum_le_sum fun k hk ↦ hB_bound m hm k hk
        _ = ((2 ^ (n - m) : ℕ) : ℝ) * (C * (2 : ℝ) ^ m * v m) := by
            simp [Finset.sum_const]
        _ = C * ((2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m) * v m := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            ring
        _ = C * (2 : ℝ) ^ n * v m := by
            rw [← pow_add, Nat.sub_add_cancel hmn]
    calc P.real {ω | lam m ≤ M m ω}
        ≤ (∫ ω, (M m ω) ^ 2 ∂P) / (lam m) ^ 2 := h1
      _ ≤ (C * (2 : ℝ) ^ n * v m) / (lam m) ^ 2 :=
          div_le_div_of_nonneg_right h2 (sq_nonneg _)
      _ = C * ((2 : ℝ) ^ n * v m / (lam m) ^ 2) := by ring
  calc P.real {ω | (∑ m ∈ Finset.Icc 1 n, lam m) ≤ ∑ m ∈ Finset.Icc 1 n, M m ω}
      ≤ P.real (⋃ m ∈ Finset.Icc 1 n, {ω | lam m ≤ M m ω}) :=
        measureReal_mono_finite hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 n, P.real {ω | lam m ≤ M m ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n, C * ((2 : ℝ) ^ n * v m / (lam m) ^ 2) :=
        Finset.sum_le_sum hM_bound
    _ = C * ∑ m ∈ Finset.Icc 1 n, (2 : ℝ) ^ n * v m / (lam m) ^ 2 := by
        rw [← Finset.mul_sum]

theorem integral_sum_centered_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ℕ) (W : ℕ → Ω → ℝ)
    (hW : ∀ i ∈ s, MemLp (W i) 2 P) :
    ∫ ω, (∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂P)) ^ 2 ∂P =
      variance (∑ i ∈ s, W i) P := by
  have hsum_lp : MemLp (∑ i ∈ s, W i) 2 P := memLp_finsetSum' s hW
  rw [variance_eq_integral hsum_lp.aemeasurable]
  congr with ω
  have hint : ∫ ω', (∑ i ∈ s, W i) ω' ∂P = ∑ i ∈ s, ∫ ω', W i ω' ∂P := by
    simp only [Finset.sum_apply]
    exact integral_finsetSum s fun i hi ↦ (hW i hi).integrable one_le_two
  rw [Finset.sum_apply, hint, ← Finset.sum_sub_distrib]

private theorem integral_sq_truncInd_sub_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} {i n N : ℕ}
    (hXi : AEMeasurable (X i) P) (hbn_pos : 0 ≤ b n) (hbnN : b n ≤ b N)
    (hdom : IsStochasticallyDominated X P Y PY) :
    ∫ ω, (truncInd X b i N ω - truncInd X b i n ω) ^ 2 ∂P ≤
      (b N) ^ 2 * PY.real {ω' | b n < |Y ω'|} := by
  have hbN_pos : 0 ≤ b N := hbn_pos.trans hbnN
  have hlpN : MemLp (truncInd X b i N) 2 P := memLp_truncInd b hXi N 2
  have hlpn : MemLp (truncInd X b i n) 2 P := memLp_truncInd b hXi n 2
  have hmeas_set : NullMeasurableSet {ω | b n < |X i ω|} P :=
    hXi.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : Integrable ({ω | b n < |X i ω|}.indicator (fun _ ↦ (b N) ^ 2)) P :=
    (integrable_const ((b N) ^ 2)).indicator₀ hmeas_set
  have hpt : ∀ ω,
      (truncInd X b i N ω - truncInd X b i n ω) ^ 2 ≤
        {ω' | b n < |X i ω'|}.indicator (fun _ ↦ (b N) ^ 2) ω := by
    intro ω
    have h1 := abs_truncInd_sub_le_indicator X b (i := i) hbnN hbN_pos ω
    by_cases hω : ω ∈ {ω' | b n < |X i ω'|}
    · rw [indicator_of_mem hω] at h1 ⊢
      rw [← sq_abs (truncInd X b i N ω - truncInd X b i n ω)]
      nlinarith [abs_nonneg (truncInd X b i N ω - truncInd X b i n ω)]
    · rw [indicator_of_notMem hω] at h1 ⊢
      have h0 : truncInd X b i N ω - truncInd X b i n ω = 0 :=
        abs_nonpos_iff.mp h1
      rw [h0]
      norm_num
  calc ∫ ω, (truncInd X b i N ω - truncInd X b i n ω) ^ 2 ∂P
      ≤ ∫ ω, {ω' | b n < |X i ω'|}.indicator (fun _ ↦ (b N) ^ 2) ω ∂P :=
        integral_mono (hlpN.sub hlpn).integrable_sq hind_int hpt
    _ = P.real {ω | b n < |X i ω|} * (b N) ^ 2 := by
        rw [integral_indicator₀ hmeas_set, setIntegral_const, smul_eq_mul]
    _ = (b N) ^ 2 * P.real {ω | b n < |X i ω|} := mul_comm _ _
    _ ≤ (b N) ^ 2 * PY.real {ω' | b n < |Y ω'|} :=
        mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b n) hbn_pos) (sq_nonneg _)

private theorem sq_truncInd_dyadic_le_shell_sum {Ω : Type*}
    (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (i m : ℕ) (ω : Ω) :
    (truncInd X b i (2 ^ m) ω) ^ 2 ≤
      (b 1) ^ 2 +
        ∑ k ∈ Finset.Icc 1 m,
          {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω := by
  induction m with
  | zero =>
    simp only [pow_zero, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
    rw [← sq_abs (truncInd X b i 1 ω)]
    have h1 := abs_truncInd_le X b (i := i) (hb_pos 1 le_rfl).le ω
    nlinarith [abs_nonneg (truncInd X b i 1 ω)]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel]
    by_cases h : |X i ω| ≤ b (2 ^ m)
    · have hbm_le : b (2 ^ m) ≤ b (2 ^ (m + 1)) :=
        hb_mono (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ m))
      have h2 : |X i ω| ≤ b (2 ^ (m + 1)) := h.trans hbm_le
      have heq : truncInd X b i (2 ^ (m + 1)) ω = truncInd X b i (2 ^ m) ω := by
        simp [truncInd_apply, h, h2]
      have hind_nonneg : 0 ≤
          {ω' | b (2 ^ m) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ (m + 1))) ^ 2) ω :=
        indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
      rw [heq]
      linarith
    · have hmem : ω ∈ {ω' | b (2 ^ m) < |X i ω'|} := not_le.mp h
      rw [indicator_of_mem hmem]
      have h1 := abs_truncInd_le X b (i := i) (hb_pos (2 ^ (m + 1)) Nat.one_le_two_pow).le ω
      have hsq : (truncInd X b i (2 ^ (m + 1)) ω) ^ 2 ≤ (b (2 ^ (m + 1))) ^ 2 := by
        rw [← sq_abs (truncInd X b i (2 ^ (m + 1)) ω)]
        nlinarith [abs_nonneg (truncInd X b i (2 ^ (m + 1)) ω)]
      have hrest_nonneg : 0 ≤ (b 1) ^ 2 +
          ∑ k ∈ Finset.Icc 1 m,
            {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω :=
        add_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
      linarith

private theorem integral_sq_truncInd_dyadic_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} {i : ℕ}
    (hXi : AEMeasurable (X i) P) (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY) (m : ℕ) :
    ∫ ω, (truncInd X b i (2 ^ m) ω) ^ 2 ∂P ≤
      (b 1) ^ 2 +
        ∑ k ∈ Finset.Icc 1 m,
          (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := by
  have hlp : MemLp (truncInd X b i (2 ^ m)) 2 P := memLp_truncInd b hXi (2 ^ m) 2
  have hmeas_set : ∀ k, NullMeasurableSet {ω | b (2 ^ (k - 1)) < |X i ω|} P := fun k ↦
    hXi.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : ∀ k,
      Integrable ({ω | b (2 ^ (k - 1)) < |X i ω|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2)) P :=
    fun k ↦ (integrable_const ((b (2 ^ k)) ^ 2)).indicator₀ (hmeas_set k)
  have hsum_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.Icc 1 m,
        {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω) P :=
    integrable_finsetSum _ fun k _ ↦ hind_int k
  calc ∫ ω, (truncInd X b i (2 ^ m) ω) ^ 2 ∂P
      ≤ ∫ ω, ((b 1) ^ 2 +
          ∑ k ∈ Finset.Icc 1 m,
            {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω) ∂P :=
        integral_mono hlp.integrable_sq ((integrable_const _).add hsum_int)
          (sq_truncInd_dyadic_le_shell_sum X b hb_mono hb_pos i m)
    _ = (∫ _, (b 1) ^ 2 ∂P) +
          ∑ k ∈ Finset.Icc 1 m,
            ∫ ω, {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω ∂P := by
        rw [integral_add (integrable_const _) hsum_int,
          integral_finsetSum _ fun k _ ↦ hind_int k]
    _ = (b 1) ^ 2 +
          ∑ k ∈ Finset.Icc 1 m,
            (b (2 ^ k)) ^ 2 * P.real {ω | b (2 ^ (k - 1)) < |X i ω|} := by
        simp only [integral_const, probReal_univ, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_indicator₀ (hmeas_set k), setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (b 1) ^ 2 +
          ∑ k ∈ Finset.Icc 1 m,
            (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := by
        refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
        have hbk1 : 0 < b (2 ^ (k - 1)) := hb_pos (2 ^ (k - 1)) Nat.one_le_two_pow
        exact mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b (2 ^ (k - 1))) hbk1.le) (sq_nonneg _)

/-! ## Equations (2.16)–(2.20), (2.9), and Proof of Theorem 2 (`thm_main`) -/

/-- **Equations (2.16) and (2.18) (`tendsto_rio_dyadic_diff_max_sum`, Section 2, lines 478 and
486–496)**:
under pairwise independence, stochastic domination, and `n * PY(|Y| > b_n) → 0`, the probability
`I_n` of the sum of dyadic difference block maxima exceeding `∑_{m=1}^n \lambda_{m, n}`
converges to `0` as `n → ∞`. -/
theorem tendsto_rio_dyadic_diff_max_sum {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p a b_exp ε₁ : ℝ} {L : ℝ → ℝ}
    (ha : 1 / 2 < a) (hab : a + b_exp = 1 / p) (hε₁ : 0 < ε₁)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        P.real {ω |
          (∑ m ∈ Finset.Icc 1 n, rioLambda a b_exp L ε₁ m n) ≤
            ∑ m ∈ Finset.Icc 1 n,
              finsetMaxAbs (Finset.range (2 ^ (n - m)))
                (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
                  dyadicDiffCentered X P (normalizer p L) i m ω)})
      atTop (𝓝 0) := by
  let b := normalizer p L
  have hb_mono : Monotone b := hL.normalizer_mono
  have hb_pos : ∀ n ≥ 1, 0 < b n := fun _ hn ↦ hL.normalizer_pos hn
  have hlim := tendsto_rio_variance_sum_second ha hab hε₁ hL htail
  have hlim1 : Tendsto
      (fun n : ℕ ↦ 1 * ∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ n * ((b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) /
          (rioLambda a b_exp L ε₁ m n) ^ 2)
      atTop (𝓝 0) := by
    simpa only [one_mul, ← mul_assoc] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let W : ℕ → ℕ → Ω → ℝ := fun m i ω ↦
    |truncInd X b i (2 ^ m) ω - truncInd X b i (2 ^ (m - 1)) ω|
  let B_block : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), dyadicDiffCentered X P b i m ω
  have hW_lp : ∀ m i, MemLp (W m i) 2 P := fun m i ↦
    ((memLp_truncInd b (hX_meas i).aemeasurable (2 ^ m) 2).sub
      (memLp_truncInd b (hX_meas i).aemeasurable (2 ^ (m - 1)) 2)).abs
  have hW_indep : ∀ m, Pairwise fun i j ↦ IndepFun (W m i) (W m j) P := by
    intro m i j hij
    let g : ℝ → ℝ := fun x ↦
      |truncClosedBall (b (2 ^ m)) x - truncClosedBall (b (2 ^ (m - 1))) x|
    have hg : Measurable g :=
      ((measurable_truncClosedBall (E := ℝ) _).sub
        (measurable_truncClosedBall (E := ℝ) _)).norm
    have hWi : W m i = g ∘ X i := by
      ext ω; simp [W, g, truncInd_apply]
    have hWj : W m j = g ∘ X j := by
      ext ω; simp [W, g, truncInd_apply]
    rw [hWi, hWj]
    exact (hind hij).comp hg hg
  refine measureReal_sum_finsetMaxAbs_ge_le (P := P) hn B_block
    (fun m ↦ rioLambda a b_exp L ε₁ m n)
    (fun m ↦ (b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|})
    (C := 1) ?_ ?_ ?_ ?_
  · intro m _
    rw [rioLambda_apply]
    have h1 : 0 < (2 : ℝ) ^ b_exp := Real.rpow_pos_of_pos zero_lt_two _
    have h2 : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos zero_lt_two _
    have h3 : 0 < L ((2 : ℝ) ^ n) := hL.pos (pow_pos zero_lt_two n)
    positivity
  · intro m _ k _
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    exact (hW_lp m i).aemeasurable.sub_const _
  · intro m _ k _
    have hsum_lp : MemLp (B_block m k) 2 P := by
      rw [show B_block m k =
        ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
          (W m i - fun _ ↦ ∫ ω', W m i ω' ∂P) by ext ω; simp [B_block, W]]
      exact memLp_finsetSum' _ fun i _ ↦ (hW_lp m i).sub (memLp_const _)
    exact hsum_lp.integrable_sq
  · intro m _ k _
    let s := Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m)
    have hcard : s.card = 2 ^ m := by
      dsimp [s]
      rw [Nat.card_Icc, add_mul, one_mul, Nat.add_right_comm, Nat.add_sub_cancel_left]
    have hbm1_pos : 0 < b (2 ^ (m - 1)) := hb_pos (2 ^ (m - 1)) Nat.one_le_two_pow
    have hbm_mono : b (2 ^ (m - 1)) ≤ b (2 ^ m) :=
      hb_mono (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))
    calc ∫ ω, (B_block m k ω) ^ 2 ∂P
        = variance (∑ i ∈ s, W m i) P :=
          integral_sum_centered_sq_eq_variance s (W m) fun i _ ↦ hW_lp m i
      _ = ∑ i ∈ s, variance (W m i) P :=
          IndepFun.variance_sum (fun i _ ↦ hW_lp m i)
            ((hW_indep m).set_pairwise ↑s)
      _ ≤ ∑ i ∈ s, ∫ ω, (W m i ω) ^ 2 ∂P :=
          Finset.sum_le_sum fun i _ ↦
            variance_le_expectation_sq (hW_lp m i).aestronglyMeasurable
      _ ≤ ∑ _i ∈ s, (b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [W]
          simp_rw [sq_abs]
          exact integral_sq_truncInd_sub_le (hX_meas i).aemeasurable hbm1_pos.le hbm_mono hdom
      _ = 1 * (2 : ℝ) ^ m * ((b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]

/-- **Equations (2.17), (2.19), and (2.20) (`tendsto_rio_dyadic_level_max_sum`, Section 2, lines
482 and 499–516)**:
under pairwise independence, stochastic domination, and `n * PY(|Y| > b_n) → 0`, the probability
`J_n` of the sum of dyadic level block maxima exceeding `∑_{m=1}^n \lambda_{m, n}`
converges to `0` as `n → ∞`. -/
theorem tendsto_rio_dyadic_level_max_sum {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p a b_exp ε₁ : ℝ} {L : ℝ → ℝ}
    (ha : 1 / 2 < a) (hb_exp : 0 < b_exp) (hab : a + b_exp = 1 / p) (hε₁ : 0 < ε₁)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        P.real {ω |
          (∑ m ∈ Finset.Icc 1 n, rioLambda a b_exp L ε₁ m n) ≤
            ∑ m ∈ Finset.Icc 1 n,
              finsetMaxAbs (Finset.range (2 ^ (n - m)))
                (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
                  (truncInd X (normalizer p L) i (2 ^ (m - 1)) ω -
                    ∫ ω', truncInd X (normalizer p L) i (2 ^ (m - 1)) ω' ∂P))})
      atTop (𝓝 0) := by
  let b := normalizer p L
  have hb_mono : Monotone b := hL.normalizer_mono
  have hb_pos : ∀ n ≥ 1, 0 < b n := fun _ hn ↦ hL.normalizer_pos hn
  have hlim := tendsto_rio_variance_sum_first ha hb_exp hab hε₁ hL htail
  have hlim1 : Tendsto
      (fun n : ℕ ↦ 1 * ∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ n *
          ((b 1) ^ 2 +
            ∑ k ∈ Finset.Icc 1 (m - 1),
              (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|}) /
          (rioLambda a b_exp L ε₁ m n) ^ 2)
      atTop (𝓝 0) := by
    simpa only [one_mul] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let W : ℕ → ℕ → Ω → ℝ := fun m i ↦ truncInd X b i (2 ^ (m - 1))
  let B_block : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
      (W m i ω - ∫ ω', W m i ω' ∂P)
  have hW_lp : ∀ m i, MemLp (W m i) 2 P := fun m i ↦
    memLp_truncInd b (hX_meas i).aemeasurable (2 ^ (m - 1)) 2
  have hW_indep : ∀ m, Pairwise fun i j ↦ IndepFun (W m i) (W m j) P := by
    intro m i j hij
    have hg : Measurable (truncClosedBall (E := ℝ) (b (2 ^ (m - 1)))) :=
      measurable_truncClosedBall (E := ℝ) _
    have hWi : W m i = truncClosedBall (b (2 ^ (m - 1))) ∘ X i :=
      truncInd_eq_truncClosedBall X b i (2 ^ (m - 1))
    have hWj : W m j = truncClosedBall (b (2 ^ (m - 1))) ∘ X j :=
      truncInd_eq_truncClosedBall X b j (2 ^ (m - 1))
    rw [hWi, hWj]
    exact (hind hij).comp hg hg
  refine measureReal_sum_finsetMaxAbs_ge_le (P := P) hn B_block
    (fun m ↦ rioLambda a b_exp L ε₁ m n)
    (fun m ↦ (b 1) ^ 2 +
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|})
    (C := 1) ?_ ?_ ?_ ?_
  · intro m _
    rw [rioLambda_apply]
    have h1 : 0 < (2 : ℝ) ^ b_exp := Real.rpow_pos_of_pos zero_lt_two _
    have h2 : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos zero_lt_two _
    have h3 : 0 < L ((2 : ℝ) ^ n) := hL.pos (pow_pos zero_lt_two n)
    positivity
  · intro m _ k _
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    exact (hW_lp m i).aemeasurable.sub_const _
  · intro m _ k _
    have hsum_lp : MemLp (B_block m k) 2 P := by
      rw [show B_block m k =
        ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
          (W m i - fun _ ↦ ∫ ω', W m i ω' ∂P) by ext ω; simp [B_block]]
      exact memLp_finsetSum' _ fun i _ ↦ (hW_lp m i).sub (memLp_const _)
    exact hsum_lp.integrable_sq
  · intro m hm k _
    rcases Finset.mem_Icc.mp hm with ⟨_hm1, _⟩
    let s := Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1))
    have hcard : s.card = 2 ^ (m - 1) := by
      dsimp [s]
      rw [Nat.card_Icc, Nat.add_right_comm, Nat.add_sub_cancel_left]
    have hcard_le : (s.card : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [hcard]
      exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1)
    have hv_nonneg : 0 ≤ (b 1) ^ 2 +
        ∑ k' ∈ Finset.Icc 1 (m - 1),
          (b (2 ^ k')) ^ 2 * PY.real {ω' | b (2 ^ (k' - 1)) < |Y ω'|} :=
      add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg)
    calc ∫ ω, (B_block m k ω) ^ 2 ∂P
        = variance (∑ i ∈ s, W m i) P :=
          integral_sum_centered_sq_eq_variance s (W m) fun i _ ↦ hW_lp m i
      _ = ∑ i ∈ s, variance (W m i) P :=
          IndepFun.variance_sum (fun i _ ↦ hW_lp m i)
            ((hW_indep m).set_pairwise ↑s)
      _ ≤ ∑ i ∈ s, ∫ ω, (W m i ω) ^ 2 ∂P :=
          Finset.sum_le_sum fun i _ ↦
            variance_le_expectation_sq (hW_lp m i).aestronglyMeasurable
      _ ≤ ∑ _i ∈ s,
            ((b 1) ^ 2 +
              ∑ k' ∈ Finset.Icc 1 (m - 1),
                (b (2 ^ k')) ^ 2 * PY.real {ω' | b (2 ^ (k' - 1)) < |Y ω'|}) :=
          Finset.sum_le_sum fun i _ ↦
            integral_sq_truncInd_dyadic_le (hX_meas i).aemeasurable hb_mono hb_pos hdom (m - 1)
      _ = (s.card : ℝ) *
            ((b 1) ^ 2 +
              ∑ k' ∈ Finset.Icc 1 (m - 1),
                (b (2 ^ k')) ^ 2 * PY.real {ω' | b (2 ^ (k' - 1)) < |Y ω'|}) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (2 : ℝ) ^ m *
            ((b 1) ^ 2 +
              ∑ k' ∈ Finset.Icc 1 (m - 1),
                (b (2 ^ k')) ^ 2 * PY.real {ω' | b (2 ^ (k' - 1)) < |Y ω'|}) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hcard_le hv_nonneg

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

/-- **Equation (2.9) (`thm_main_dyadic`, Section 2, lines 428–432)**:
under the assumptions of Theorem 2, the dyadic maximal truncated partial sum
`max_{1 ≤ j < 2^n} |∑_{i=1}^j (X_{i, 2^n} - E[X_{i, 2^n}])| / b_{2^n}` converges in probability
to `0`. -/
theorem thm_main_dyadic {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalDyadicTruncPartialSum X P (normalizer p L) n ω /
        normalizer p L (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b := normalizer p L
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have h1p_gt : 1 / 2 < 1 / p :=
    one_div_lt_one_div_of_lt hp_pos hp2
  let a : ℝ := (1 / 2 + 1 / p) / 2
  let b_exp : ℝ := (1 / p - 1 / 2) / 2
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hb_exp : 0 < b_exp := by dsimp [b_exp]; linarith
  have hab : a + b_exp = 1 / p := by dsimp [a, b_exp]; ring
  let C₁ : ℝ := (2 : ℝ) ^ b_exp / ((2 : ℝ) ^ b_exp - 1)
  have hB : 1 < (2 : ℝ) ^ b_exp := Real.one_lt_rpow (by norm_num) hb_exp
  have hC₁_pos : 0 < C₁ :=
    div_pos (zero_lt_one.trans hB) (sub_pos.mpr hB)
  have hfirst_in_prob : TendstoInMeasure P
      (fun n ω ↦ (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
            (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P))) /
        b (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_zero_iff_measureReal_le]
    intro ε hε
    let ε₁ : ℝ := ε / C₁
    have hε₁ : 0 < ε₁ := div_pos hε hC₁_pos
    have hJn :=
      tendsto_rio_dyadic_level_max_sum ha hb_exp hab hε₁ hL hind hX_meas hdom htail
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hJn
    refine measureReal_mono_finite fun ω hω ↦ ?_
    simp only [mem_ofPred] at hω ⊢
    have hb2n : 0 < b (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
    have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
            (truncInd X b i (2 ^ (m - 1)) ω - ∫ ω', truncInd X b i (2 ^ (m - 1)) ω' ∂P)) :=
      Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _
    rw [abs_of_nonneg (div_nonneg hsum_nonneg hb2n.le), le_div_iff₀ hb2n] at hω
    have hlam_sum := sum_rioLambda_le hab hb_exp hε₁.le (fun _ hx ↦ hL.pos hx) n
    have hC₁_mul : C₁ * ε₁ * b (2 ^ n) = ε * b (2 ^ n) := by
      dsimp [ε₁]
      rw [mul_div_cancel₀ _ hC₁_pos.ne']
    rw [hC₁_mul] at hlam_sum
    exact hlam_sum.trans hω
  have hsecond_in_prob : TendstoInMeasure P
      (fun n ω ↦ (∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            dyadicDiffCentered X P b i m ω)) /
        b (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_zero_iff_measureReal_le]
    intro ε hε
    let ε₁ : ℝ := ε / C₁
    have hε₁ : 0 < ε₁ := div_pos hε hC₁_pos
    have hIn :=
      tendsto_rio_dyadic_diff_max_sum ha hab hε₁ hL hind hX_meas hdom htail
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hIn
    refine measureReal_mono_finite fun ω hω ↦ ?_
    simp only [mem_ofPred] at hω ⊢
    have hb2n : 0 < b (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
    have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 n,
        finsetMaxAbs (Finset.range (2 ^ (n - m)))
          (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            dyadicDiffCentered X P b i m ω) :=
      Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _
    rw [abs_of_nonneg (div_nonneg hsum_nonneg hb2n.le), le_div_iff₀ hb2n] at hω
    have hlam_sum := sum_rioLambda_le hab hb_exp hε₁.le (fun _ hx ↦ hL.pos hx) n
    have hC₁_mul : C₁ * ε₁ * b (2 ^ n) = ε * b (2 ^ n) := by
      dsimp [ε₁]
      rw [mul_div_cancel₀ _ hC₁_pos.ne']
    rw [hC₁_mul] at hlam_sum
    exact hlam_sum.trans hω
  have hthird_in_prob : TendstoInMeasure P
      (fun n _ ↦ (∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|}) /
        b (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_zero_of_tendsto_const (tendsto_dyadic_bias_sum_div hp_pos hL htail)
  refine tendstoInMeasure_zero_of_abs_le ?_
    (tendstoInMeasure_zero_add (tendstoInMeasure_zero_add hfirst_in_prob hsecond_in_prob)
      hthird_in_prob)
  refine Eventually.of_forall fun n ω ↦ ?_
  have hb2n : 0 < b (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
  have hmax_nonneg : 0 ≤ maximalDyadicTruncPartialSum X P b n ω := by
    rw [maximalDyadicTruncPartialSum_apply]
    exact finsetMaxAbs_nonneg _ _
  rw [abs_of_nonneg (div_nonneg hmax_nonneg hb2n.le), ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb2n.le
  exact rio_dyadic_max_bound (fun i ↦ (hX_meas i).aemeasurable) hL.normalizer_mono
    (fun _ hn ↦ hL.normalizer_pos hn) hdom n ω

/-- **Theorem 2 (`thm_main`, Section 1, lines 190–203)**:
for `1 ≤ p < 2`, any sequence `{X_n}` of pairwise independent random variables stochastically
dominated by `Y`, and `b_n = n^{1/p} L(n)` with `L` slowly varying, if `n * PY(|Y| > b_n) → 0`
as `n → ∞`, then the normalized maximal centered partial sum
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n` converges in probability
to `0`. -/
theorem thm_main {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P (normalizer p L) n ω / normalizer p L n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  refine (lem_general (fun i ↦ (hX_meas i).aemeasurable) hL.normalizer_mono
    (fun _ hn ↦ hL.normalizer_pos hn) hL.exists_dyadic_ratio_bound hdom htail).mpr ?_
  exact thm_main_dyadic hp1 hp2 hL hind hX_meas hdom htail

end Papers.arxiv_2208_00130
