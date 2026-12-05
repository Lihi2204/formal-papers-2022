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

public import Papers.arxiv_2208_00130.PairwiseIIDAndGut
public import Papers.arxiv_2208_00130.RioMaximalWLLN

/-!
# Theorem 1 (Gut's WLLN), Corollary 3, and Kruglov's Maximal Equivalence Remark

This module completes the main equivalences in Section 1 and Section 3 of Lê Văn Thành,
*On weak laws of large numbers for maximal partial sums of pairwise independent random variables*
(`arXiv:2208.00130`):

1. **Lévy's maximal inequality (`levy_maximal_inequality_symmetric`)** and **symmetrized necessity
   of Gut's WLLN (`thm_gut_necessity`)**: for mutually independent i.i.d. random variables `{X_n}`
   with common law `Y` and `b_n → ∞`, convergence in probability of `(∑_{i=1}^n X_i - a_n) / b_n`
   to `0` implies `n * PY(|Y| > b_n) → 0`.
2. **Theorem 1 (`thm_gut`, Gut 2004)** and **`thm_gut_lt_two`**:
   for `0 < p ≤ 1` (and more generally `0 < p < 2`), regular slowly varying `L` with
   `b_n = n^{1/p} L(n)`, and mutually independent i.i.d. `{X_n}` with common law `Y`,
   `(∑_{i=1}^n X_i - n E[Y 1(|Y| ≤ b_n)]) / b_n → 0` in probability if and only if
   `n * PY(|Y| > b_n) → 0`.
3. **Corollary 3 (`thm_main3`)**:
   for `1 ≤ p < 2`, regular slowly varying `L`, and pairwise independent i.i.d. `{X_n}` with common
   law `Y`, `n * PY(|Y| > b_n) → 0` if and only if
   `(max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])|) / b_n → 0` in probability.
4. **Section 3 remark (`tendstoInMeasure_centeredTruncPartialSum_of_maximal`,
   `kruglov_iid_maximal_iff_partialSum`)**: `(1.7)` always implies `(1.1)`, and in the mutually
   i.i.d. case for `1 ≤ p < 2`, `(1.7)` and `(1.1)` are equivalent.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped ENNReal NNReal

/-! ## Section 1: Lévy's Maximal Inequality for Independent Symmetric Random Variables -/

private lemma measureReal_half_le_of_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ}
    (hR_sym : IdentDistrib R (-R) P P) :
    (1 / 2 : ℝ) ≤ P.real {ω | 0 ≤ R ω} ∧ (1 / 2 : ℝ) ≤ P.real {ω | R ω ≤ 0} := by
  have heq : P.real {ω | 0 ≤ R ω} = P.real {ω | R ω ≤ 0} := by
    have hpre : (-R) ⁻¹' Set.Ici (0 : ℝ) = {ω | R ω ≤ 0} := by
      ext ω
      simp [mem_preimage, mem_ofPred_eq, Pi.neg_apply, Left.nonneg_neg_iff]
    have hpre' : R ⁻¹' Set.Ici (0 : ℝ) = {ω | 0 ≤ R ω} := rfl
    rw [← hpre', ← hpre, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (hR_sym.measure_mem_eq measurableSet_Ici)
  have huniv : Set.univ = {ω | 0 ≤ R ω} ∪ {ω | R ω ≤ 0} := by
    ext ω
    simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
    exact le_total 0 (R ω)
  have h1 : (1 : ℝ) ≤ P.real {ω | 0 ≤ R ω} + P.real {ω | R ω ≤ 0} := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real ({ω | 0 ≤ R ω} ∪ {ω | R ω ≤ 0}) := by rw [← huniv]
      _ ≤ P.real {ω | 0 ≤ R ω} + P.real {ω | R ω ≤ 0} := measureReal_union_le _ _
  have hhalf : (1 / 2 : ℝ) ≤ P.real {ω | 0 ≤ R ω} := by linarith
  exact ⟨hhalf, by linarith⟩

private lemma identDistrib_neg_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_sym : ∀ i ≥ 1, IdentDistrib (Z i) (-Z i) P P)
    {s : Finset ℕ} (hs : ∀ i ∈ s, 1 ≤ i) :
    IdentDistrib (fun ω ↦ ∑ i ∈ s, Z i ω) (fun ω ↦ -(∑ i ∈ s, Z i ω)) P P := by
  have hind_neg : iIndepFun (fun i ↦ -Z i) P :=
    hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hid : IdentDistrib (fun ω (i : s) ↦ Z i ω) (fun ω (i : s) ↦ -Z i ω) P P := by
    refine ⟨(Measurable.of_eval fun (i : s) ↦ hZ_meas i).aemeasurable,
      (Measurable.of_eval fun (i : s) ↦ (hZ_meas i).neg).aemeasurable, ?_⟩
    have hmap1 : P.map (fun ω (i : s) ↦ Z i ω) = Measure.pi (fun i : s ↦ P.map (Z i)) :=
      (hind.precomp Subtype.val_injective).map_fun_eq_pi_map fun i ↦ (hZ_meas i).aemeasurable
    have hmap2 : P.map (fun ω (i : s) ↦ -Z i ω) = Measure.pi (fun i : s ↦ P.map (-Z i)) :=
      (hind_neg.precomp Subtype.val_injective).map_fun_eq_pi_map
        fun i ↦ (hZ_meas i).neg.aemeasurable
    rw [hmap1, hmap2]
    congr 1
    ext i : 1
    exact (hZ_sym i (hs i i.2)).map_eq
  have hsum_meas : Measurable (fun x : s → ℝ ↦ ∑ i : s, x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hid_sum := hid.comp hsum_meas
  refine
    { aemeasurable_fst := (Finset.measurable_sum s fun i _ ↦ hZ_meas i).aemeasurable
      aemeasurable_snd := (Finset.measurable_sum s fun i _ ↦ hZ_meas i).neg.aemeasurable
      map_eq := ?_ }
  have h1 : (fun x : s → ℝ ↦ ∑ i : s, x i) ∘ (fun ω (i : s) ↦ Z i ω) =
      fun ω ↦ ∑ i ∈ s, Z i ω := by
    ext ω
    change ∑ i : s, Z (i : ℕ) ω = ∑ i ∈ s, Z i ω
    exact Finset.sum_coe_sort s fun i ↦ Z i ω
  have h2 : (fun x : s → ℝ ↦ ∑ i : s, x i) ∘ (fun ω (i : s) ↦ -Z i ω) =
      fun ω ↦ -(∑ i ∈ s, Z i ω) := by
    ext ω
    change ∑ i : s, (-Z (i : ℕ) ω) = -(∑ i ∈ s, Z i ω)
    rw [Finset.sum_coe_sort s fun i ↦ -Z i ω, Finset.sum_neg_distrib]
  simpa only [h1, h2] using hid_sum.map_eq

/-- **Lévy's maximal inequality for independent symmetric random variables**:
for mutually independent symmetric random variables `Z_1, ..., Z_n` on `(Ω, P)` and `t ≥ 0`,
`P(max_{1 ≤ j ≤ n} |∑_{i=1}^j Z_i| > t) ≤ 2 * P(|∑_{i=1}^n Z_i| > t)`. -/
theorem levy_maximal_inequality_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_sym : ∀ i ≥ 1, IdentDistrib (Z i) (-Z i) P P) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i ω)} ≤
      2 * P.real {ω | t < |∑ i ∈ Finset.Icc 1 n, Z i ω|} := by
  let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Icc 1 j, Z i ω
  let A_pos : ℕ → Set Ω := fun k ↦
    {ω | (∀ j ∈ Finset.Ico 1 k, |S j ω| ≤ t) ∧ t < S k ω}
  let A_neg : ℕ → Set Ω := fun k ↦
    {ω | (∀ j ∈ Finset.Ico 1 k, |S j ω| ≤ t) ∧ S k ω < -t}
  let R : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Icc (k + 1) n, Z i ω
  let B_pos : ℕ → Set Ω := fun k ↦ {ω | 0 ≤ R k ω}
  let B_neg : ℕ → Set Ω := fun k ↦ {ω | R k ω ≤ 0}
  let T_pos : ∀ k : ℕ, Set (Finset.Icc 1 k → ℝ) := fun k ↦
    (⋂ j ∈ Finset.Ico 1 k,
      {x : Finset.Icc 1 k → ℝ |
        |∑ i : Finset.Icc 1 k, if (i : ℕ) ≤ j then x i else 0| ≤ t}) ∩
      {x : Finset.Icc 1 k → ℝ | t < ∑ i : Finset.Icc 1 k, x i}
  let T_neg : ∀ k : ℕ, Set (Finset.Icc 1 k → ℝ) := fun k ↦
    (⋂ j ∈ Finset.Ico 1 k,
      {x : Finset.Icc 1 k → ℝ |
        |∑ i : Finset.Icc 1 k, if (i : ℕ) ≤ j then x i else 0| ≤ t}) ∩
      {x : Finset.Icc 1 k → ℝ | (∑ i : Finset.Icc 1 k, x i) < -t}
  let TB_pos : ∀ k : ℕ, Set (Finset.Icc (k + 1) n → ℝ) := fun k ↦
    {y : Finset.Icc (k + 1) n → ℝ | 0 ≤ ∑ i : Finset.Icc (k + 1) n, y i}
  let TB_neg : ∀ k : ℕ, Set (Finset.Icc (k + 1) n → ℝ) := fun k ↦
    {y : Finset.Icc (k + 1) n → ℝ | (∑ i : Finset.Icc (k + 1) n, y i) ≤ 0}
  have hT_prefix_cont (k j : ℕ) :
      Continuous (fun x : Finset.Icc 1 k → ℝ ↦
        ∑ i : Finset.Icc 1 k, if (i : ℕ) ≤ j then x i else 0) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    split_ifs
    · exact continuous_apply i
    · exact continuous_const
  have hT_pos_meas (k : ℕ) : MeasurableSet (T_pos k) := by
    refine (Finset.measurableSet_biInter _ fun j _ ↦
      (isClosed_le (continuous_abs.comp (hT_prefix_cont k j)) continuous_const).measurableSet).inter
      (isOpen_lt continuous_const (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_apply i)).measurableSet
  have hT_neg_meas (k : ℕ) : MeasurableSet (T_neg k) := by
    refine (Finset.measurableSet_biInter _ fun j _ ↦
      (isClosed_le (continuous_abs.comp (hT_prefix_cont k j)) continuous_const).measurableSet).inter
      (isOpen_lt (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const).measurableSet
  have hTB_pos_meas (k : ℕ) : MeasurableSet (TB_pos k) :=
    (isClosed_le continuous_const (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_apply i)).measurableSet
  have hTB_neg_meas (k : ℕ) : MeasurableSet (TB_neg k) :=
    (isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      continuous_const).measurableSet
  have hsum_Icc_ite {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (ω : Ω) :
      (∑ i : Finset.Icc 1 k, if (i : ℕ) ≤ j then Z i ω else 0) = S j ω := by
    rw [Finset.sum_coe_sort (Finset.Icc 1 k) (fun i ↦ if i ≤ j then Z i ω else 0),
      ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hA_pos_pre (k : ℕ) :
      A_pos k = (fun ω (i : Finset.Icc 1 k) ↦ Z i ω) ⁻¹' T_pos k := by
    ext ω
    simp only [A_pos, T_pos, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_Ico,
      mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Icc 1 k) (fun i ↦ Z i ω)]
    refine and_congr_left fun _ ↦ forall₂_congr fun j hj ↦ ?_
    rw [hsum_Icc_ite hj.1 hj.2 ω]
  have hA_neg_pre (k : ℕ) :
      A_neg k = (fun ω (i : Finset.Icc 1 k) ↦ Z i ω) ⁻¹' T_neg k := by
    ext ω
    simp only [A_neg, T_neg, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_Ico,
      mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Icc 1 k) (fun i ↦ Z i ω)]
    refine and_congr_left fun _ ↦ forall₂_congr fun j hj ↦ ?_
    rw [hsum_Icc_ite hj.1 hj.2 ω]
  have hB_pos_pre (k : ℕ) :
      B_pos k = (fun ω (i : Finset.Icc (k + 1) n) ↦ Z i ω) ⁻¹' TB_pos k := by
    ext ω
    simp only [B_pos, TB_pos, R, mem_preimage, mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Icc (k + 1) n) (fun i ↦ Z i ω)]
  have hB_neg_pre (k : ℕ) :
      B_neg k = (fun ω (i : Finset.Icc (k + 1) n) ↦ Z i ω) ⁻¹' TB_neg k := by
    ext ω
    simp only [B_neg, TB_neg, R, mem_preimage, mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Icc (k + 1) n) (fun i ↦ Z i ω)]
  have hA_pos_meas (k : ℕ) : MeasurableSet (A_pos k) :=
    hA_pos_pre k ▸ (hT_pos_meas k).preimage (Measurable.of_eval fun i ↦ hZ_meas i)
  have hA_neg_meas (k : ℕ) : MeasurableSet (A_neg k) :=
    hA_neg_pre k ▸ (hT_neg_meas k).preimage (Measurable.of_eval fun i ↦ hZ_meas i)
  have hB_pos_meas (k : ℕ) : MeasurableSet (B_pos k) :=
    hB_pos_pre k ▸ (hTB_pos_meas k).preimage (Measurable.of_eval fun i ↦ hZ_meas i)
  have hB_neg_meas (k : ℕ) : MeasurableSet (B_neg k) :=
    hB_neg_pre k ▸ (hTB_neg_meas k).preimage (Measurable.of_eval fun i ↦ hZ_meas i)
  have h_ind_pos (k : ℕ) : P.real (A_pos k ∩ B_pos k) = P.real (A_pos k) * P.real (B_pos k) := by
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hind_fg := hind.indepFun_finset (Finset.Icc 1 k) (Finset.Icc (k + 1) n) hdisj hZ_meas
    rw [hA_pos_pre k, hB_pos_pre k, measureReal_def, measureReal_def, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_fg _ _
        (hT_pos_meas k) (hTB_pos_meas k), ENNReal.toReal_mul]
  have h_ind_neg (k : ℕ) : P.real (A_neg k ∩ B_neg k) = P.real (A_neg k) * P.real (B_neg k) := by
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hind_fg := hind.indepFun_finset (Finset.Icc 1 k) (Finset.Icc (k + 1) n) hdisj hZ_meas
    rw [hA_neg_pre k, hB_neg_pre k, measureReal_def, measureReal_def, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_fg _ _
        (hT_neg_meas k) (hTB_neg_meas k), ENNReal.toReal_mul]
  have hB_half (k : ℕ) : (1 / 2 : ℝ) ≤ P.real (B_pos k) ∧ (1 / 2 : ℝ) ≤ P.real (B_neg k) :=
    measureReal_half_le_of_symmetric
      (identDistrib_neg_finset_sum hind hZ_meas hZ_sym fun i hi ↦ by
        have := (Finset.mem_Icc.mp hi).1; omega)
  have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A_pos k₁ ∪ A_neg k₁) (A_pos k₂ ∪ A_neg k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk1_gt : t < |S k₁ ω| := by
        rcases h₁ with h1p | h1n
        · exact h1p.2.trans_le (le_abs_self _)
        · exact (lt_neg.mpr h1n.2).trans_le (neg_le_abs _)
      have hk1_le : |S k₁ ω| ≤ t := by
        rcases h₂ with h2p | h2n
        · by_cases hk1 : 1 ≤ k₁
          · exact h2p.1 k₁ (Finset.mem_Ico.mpr ⟨hk1, hlt⟩)
          · have hk10 : k₁ = 0 := by omega
            have hS0 : S k₁ ω = 0 := by simp [S, hk10]
            rw [hS0, abs_zero]
            exact ht
        · by_cases hk1 : 1 ≤ k₁
          · exact h2n.1 k₁ (Finset.mem_Ico.mpr ⟨hk1, hlt⟩)
          · have hk10 : k₁ = 0 := by omega
            have hS0 : S k₁ ω = 0 := by simp [S, hk10]
            rw [hS0, abs_zero]
            exact ht
      exact not_lt_of_ge hk1_le hk1_gt
    · have hk2_gt : t < |S k₂ ω| := by
        rcases h₂ with h2p | h2n
        · exact h2p.2.trans_le (le_abs_self _)
        · exact (lt_neg.mpr h2n.2).trans_le (neg_le_abs _)
      have hk2_le : |S k₂ ω| ≤ t := by
        rcases h₁ with h1p | h1n
        · by_cases hk2 : 1 ≤ k₂
          · exact h1p.1 k₂ (Finset.mem_Ico.mpr ⟨hk2, hgt⟩)
          · have hk20 : k₂ = 0 := by omega
            have hS0 : S k₂ ω = 0 := by simp [S, hk20]
            rw [hS0, abs_zero]
            exact ht
        · by_cases hk2 : 1 ≤ k₂
          · exact h1n.1 k₂ (Finset.mem_Ico.mpr ⟨hk2, hgt⟩)
          · have hk20 : k₂ = 0 := by omega
            have hS0 : S k₂ ω = 0 := by simp [S, hk20]
            rw [hS0, abs_zero]
            exact ht
      exact not_lt_of_ge hk2_le hk2_gt
  have hA_pn_disj (k : ℕ) : Disjoint (A_pos k) (A_neg k) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    linarith [h1.2, h2.2]
  have hAB_disj (k : ℕ) : Disjoint (A_pos k ∩ B_pos k) (A_neg k ∩ B_neg k) :=
    (hA_pn_disj k).mono inter_subset_left inter_subset_left
  have h_un_max :
      {ω | t < finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ S j ω)} ⊆
        ⋃ k ∈ Finset.Icc 1 n, (A_pos k ∪ A_neg k) := by
    classical
    intro ω hω
    simp only [mem_ofPred_eq, lt_finsetMaxAbs_iff ht] at hω
    have hex : ∃ k : ℕ, k ∈ Finset.Icc 1 n ∧ t < |S k ω| := hω
    let k₀ := Nat.find hex
    have hk₀ := Nat.find_spec hex
    have hk₀_mem : k₀ ∈ Finset.Icc 1 n := hk₀.1
    have hk₀_min : ∀ j ∈ Finset.Ico 1 k₀, |S j ω| ≤ t := by
      intro j hj
      have hj_le_n : j ≤ n := by
        have := (Finset.mem_Icc.mp hk₀_mem).2
        have := (Finset.mem_Ico.mp hj).2
        omega
      have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, hj_le_n⟩
      have hmin := Nat.find_min hex (Finset.mem_Ico.mp hj).2
      push Not at hmin
      exact hmin hj_mem
    simp only [mem_iUnion, exists_prop]
    refine ⟨k₀, hk₀_mem, ?_⟩
    rcases lt_abs.mp hk₀.2 with hpos | hneg
    · left; exact ⟨hk₀_min, hpos⟩
    · right; exact ⟨hk₀_min, by linarith⟩
  have h_sub_Sn :
      (⋃ k ∈ Finset.Icc 1 n, ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k))) ⊆
        {ω | t < |S n ω|} := by
    intro ω hω
    simp only [mem_iUnion, mem_union, mem_inter_iff, exists_prop, mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk, hcase⟩ := hω
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hSn_split : S n ω = S k ω + R k ω := by
      dsimp [S, R]
      have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
        rw [Finset.disjoint_left]
        intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    rcases hcase with ⟨⟨_, hSk⟩, hRk⟩ | ⟨⟨_, hSk⟩, hRk⟩
    · change t < S k ω at hSk
      change 0 ≤ R k ω at hRk
      have hlt : t < S n ω := by linarith
      exact hlt.trans_le (le_abs_self _)
    · change S k ω < -t at hSk
      change R k ω ≤ 0 at hRk
      have hlt : S n ω < -t := by linarith
      exact (lt_neg.mpr hlt).trans_le (neg_le_abs _)
  have hstep1 : P.real {ω | t < finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ S j ω)} ≤
      ∑ k ∈ Finset.Icc 1 n, (P.real (A_pos k) + P.real (A_neg k)) := by
    calc P.real {ω | t < finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ S j ω)}
        ≤ P.real (⋃ k ∈ Finset.Icc 1 n, (A_pos k ∪ A_neg k)) :=
          measureReal_mono h_un_max (measure_ne_top P _)
      _ = ∑ k ∈ Finset.Icc 1 n, P.real (A_pos k ∪ A_neg k) :=
          measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hA_disj hne)
            (fun k _ ↦ (hA_pos_meas k).union (hA_neg_meas k))
      _ = ∑ k ∈ Finset.Icc 1 n, (P.real (A_pos k) + P.real (A_neg k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact measureReal_union (hA_pn_disj k) (hA_neg_meas k)
  have hstep2 : ∑ k ∈ Finset.Icc 1 n, (P.real (A_pos k) + P.real (A_neg k)) ≤
      2 * ∑ k ∈ Finset.Icc 1 n, P.real ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hun : P.real ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k)) =
        P.real (A_pos k) * P.real (B_pos k) + P.real (A_neg k) * P.real (B_neg k) := by
      rw [measureReal_union (hAB_disj k) ((hA_neg_meas k).inter (hB_neg_meas k)),
        h_ind_pos k, h_ind_neg k]
    rw [hun]
    have hp1 : P.real (A_pos k) ≤ 2 * (P.real (A_pos k) * P.real (B_pos k)) := by
      nlinarith [(hB_half k).1, measureReal_nonneg (μ := P) (s := A_pos k)]
    have hp2 : P.real (A_neg k) ≤ 2 * (P.real (A_neg k) * P.real (B_neg k)) := by
      nlinarith [(hB_half k).2, measureReal_nonneg (μ := P) (s := A_neg k)]
    linarith
  have hstep3 : ∑ k ∈ Finset.Icc 1 n, P.real ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k)) ≤
      P.real {ω | t < |S n ω|} := by
    have hdisj_comb : Pairwise fun k₁ k₂ ↦
        Disjoint ((A_pos k₁ ∩ B_pos k₁) ∪ (A_neg k₁ ∩ B_neg k₁))
          ((A_pos k₂ ∩ B_pos k₂) ∪ (A_neg k₂ ∩ B_neg k₂)) := by
      intro k₁ k₂ hne
      refine (hA_disj hne).mono ?_ ?_
      · exact Set.union_subset (inter_subset_left.trans subset_union_left)
          (inter_subset_left.trans subset_union_right)
      · exact Set.union_subset (inter_subset_left.trans subset_union_left)
          (inter_subset_left.trans subset_union_right)
    calc ∑ k ∈ Finset.Icc 1 n, P.real ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k))
        = P.real (⋃ k ∈ Finset.Icc 1 n, ((A_pos k ∩ B_pos k) ∪ (A_neg k ∩ B_neg k))) :=
          (measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj_comb hne)
            fun k _ ↦ ((hA_pos_meas k).inter (hB_pos_meas k)).union
              ((hA_neg_meas k).inter (hB_neg_meas k))).symm
      _ ≤ P.real {ω | t < |S n ω|} := measureReal_mono h_sub_Sn (measure_ne_top P _)
  linarith

/-! ## Section 2: Symmetrization and Necessity of Gut's WLLN -/

private lemma iIndepFun_sub_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hind : iIndepFun X P) :
    iIndepFun (fun i (p : Ω × Ω) ↦ X i p.1 - X i p.2) (P.prod P) := by
  have hpair : iIndepFun (fun i (p : Ω × Ω) ↦ (X i p.1, X i p.2)) (P.prod P) := by
    rw [iIndepFun_iff_finset]
    intro s
    have hm_pair : ∀ i : s,
        AEMeasurable ((s.restrict fun k (p : Ω × Ω) ↦ (X k p.1, X k p.2)) i) (P.prod P) :=
      fun i ↦ (((hX_meas i).comp measurable_fst).prodMk
        ((hX_meas i).comp measurable_snd)).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map hm_pair).mpr ?_
    let Φ : Ω → (s → ℝ) := fun ω i ↦ X i ω
    have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦ hX_meas i
    have hΦ_pi : P.map Φ = Measure.pi (fun i : s ↦ P.map (X i)) :=
      (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : s ↦ X i)
        fun i ↦ (hX_meas i).aemeasurable).mp (hind.precomp Subtype.val_injective)
    let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ s).symm
    have h_mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ s
      (fun i : s ↦ P.map (X i)) (fun i : s ↦ P.map (X i))).symm
    rw [show (fun (p : Ω × Ω) (i : s) ↦
          (s.restrict fun k (q : Ω × Ω) ↦ (X k q.1, X k q.2)) i p) =
        e ∘ Prod.map Φ Φ from rfl, ← Measure.map_map e.measurable (hΦ_meas.prodMap hΦ_meas),
      ← Measure.map_prod_map P P hΦ_meas hΦ_meas, hΦ_pi, h_mp.map_eq]
    congr 1
    ext i : 1
    exact Measure.map_prod_map P P (hX_meas i) (hX_meas i)
  exact hpair.comp (fun _ p ↦ p.1 - p.2) fun _ ↦ measurable_sub

private lemma identDistrib_sub_prod_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) :
    IdentDistrib (fun p : Ω × Ω ↦ X p.1 - X p.2) (fun p : Ω × Ω ↦ -(X p.1 - X p.2))
      (P.prod P) (P.prod P) := by
  have hmp : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (P.prod P) (P.prod P) :=
    Measure.measurePreserving_swap
  have hmeas_sub : Measurable (fun p : Ω × Ω ↦ X p.1 - X p.2) :=
    (hX_meas.comp measurable_fst).sub (hX_meas.comp measurable_snd)
  refine
    { aemeasurable_fst := hmeas_sub.aemeasurable
      aemeasurable_snd := hmeas_sub.neg.aemeasurable
      map_eq := ?_ }
  have hswap : (fun p : Ω × Ω ↦ -(X p.1 - X p.2)) =
      (fun p : Ω × Ω ↦ X p.1 - X p.2) ∘ (Prod.swap : Ω × Ω → Ω × Ω) := by
    ext ⟨ω₁, ω₂⟩; simp [neg_sub]
  rw [hswap, ← Measure.map_map hmeas_sub measurable_swap, hmp.map_eq]

/-- **Symmetrization & necessity of Gut's WLLN (`thm_gut_necessity`)**:
for mutually independent identically distributed random variables `{X_n, n ≥ 1}` with common law
`Y`, positive normalizing constants `b_n → ∞`, and any deterministic centering `a : ℕ → ℝ`, if
`(∑_{i=1}^n X_i - a_n) / b_n → 0` in probability, then `n * PY(|Y| > b_n) → 0`. -/
theorem thm_gut_necessity {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} (a : ℕ → ℝ)
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY)
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_top : Tendsto b atTop atTop)
    (hprob : TendstoInMeasure P
      (fun n ω ↦ ((∑ i ∈ Finset.Icc 1 n, X i ω) - a n) / b n)
      atTop (fun _ ↦ (0 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0) := by
  let Q : Measure (Ω × Ω) := P.prod P
  let Z : ℕ → Ω × Ω → ℝ := fun i p ↦ X i p.1 - X i p.2
  have hZ_meas (i : ℕ) : Measurable (Z i) :=
    (hX_meas i).comp measurable_fst |>.sub ((hX_meas i).comp measurable_snd)
  have hZ_ind : iIndepFun Z Q := iIndepFun_sub_prod hX_meas hind
  have hZ_sym (i : ℕ) (_hi : 1 ≤ i) : IdentDistrib (Z i) (-Z i) Q Q :=
    identDistrib_sub_prod_neg (hX_meas i)
  have hprob_lt := (tendstoInMeasure_zero_iff_measureReal_lt _).mp hprob
  have hZ_sum_prob : TendstoInMeasure Q
      (fun n p ↦ (∑ i ∈ Finset.Icc 1 n, Z i p) / b n) atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_zero_iff_measureReal_lt]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hsum : Tendsto (fun n : ℕ ↦
        2 * P.real {ω | ε / 2 < |((∑ i ∈ Finset.Icc 1 n, X i ω) - a n) / b n|})
        atTop (𝓝 0) := by
      simpa using (hprob_lt (ε / 2) hε2).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n _hn
    let A : Set Ω := {ω | ε / 2 < |((∑ i ∈ Finset.Icc 1 n, X i ω) - a n) / b n|}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.preimage
        (((Finset.measurable_sum _ fun i _ ↦ hX_meas i).sub_const _).div_const _)
    have hsub : {p : Ω × Ω | ε < |(∑ i ∈ Finset.Icc 1 n, Z i p) / b n|} ⊆
        (Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' A) := by
      intro p hp
      simp only [mem_ofPred_eq, mem_union, mem_preimage, A] at hp ⊢
      have hid : (∑ i ∈ Finset.Icc 1 n, Z i p) / b n =
          ((∑ i ∈ Finset.Icc 1 n, X i p.1) - a n) / b n -
            ((∑ i ∈ Finset.Icc 1 n, X i p.2) - a n) / b n := by
        simp only [Z, Finset.sum_sub_distrib]; ring
      rw [hid] at hp
      by_contra! hnot
      have htri := abs_sub (((∑ i ∈ Finset.Icc 1 n, X i p.1) - a n) / b n)
        (((∑ i ∈ Finset.Icc 1 n, X i p.2) - a n) / b n)
      linarith
    have h1 : Q.real (Prod.fst ⁻¹' A) = P.real A :=
      (measurePreserving_fst (μ := P) (ν := P)).measureReal_preimage hA_meas.nullMeasurableSet
    have h2 : Q.real (Prod.snd ⁻¹' A) = P.real A :=
      (measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage hA_meas.nullMeasurableSet
    calc Q.real {p | ε < |(∑ i ∈ Finset.Icc 1 n, Z i p) / b n|}
        ≤ Q.real ((Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' A)) :=
          measureReal_mono hsub (measure_ne_top Q _)
      _ ≤ Q.real (Prod.fst ⁻¹' A) + Q.real (Prod.snd ⁻¹' A) := measureReal_union_le _ _
      _ = 2 * P.real A := by rw [h1, h2, two_mul]
  have hZ_sum_lt := (tendstoInMeasure_zero_iff_measureReal_lt _).mp hZ_sum_prob
  have hZ_maxsum : TendstoInMeasure Q
      (fun n p ↦ finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p) / b n)
      atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_zero_iff_measureReal_lt]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hZ_sum_lt ε hε).const_mul 2)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbn : 0 < b n := hb_pos n hn
    have heq1 : {p : Ω × Ω | ε < |finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p) / b n|} =
        {p : Ω × Ω | b n * ε <
          finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p)} := by
      ext p
      simp only [mem_ofPred_eq, abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _),
        abs_of_pos hbn, lt_div_iff₀ hbn, mul_comm ε (b n)]
    have heq2 : {p : Ω × Ω | ε < |(∑ i ∈ Finset.Icc 1 n, Z i p) / b n|} =
        {p : Ω × Ω | b n * ε < |∑ i ∈ Finset.Icc 1 n, Z i p|} := by
      ext p
      simp only [mem_ofPred_eq, abs_div, abs_of_pos hbn, lt_div_iff₀ hbn, mul_comm ε (b n)]
    rw [heq1, heq2]
    exact levy_maximal_inequality_symmetric hZ_ind hZ_meas hZ_sym n
      (mul_nonneg hbn.le hε.le)
  have hZ_maxsum_lt := (tendstoInMeasure_zero_iff_measureReal_lt _).mp hZ_maxsum
  have hZ_max : TendstoInMeasure Q
      (fun n p ↦ finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ Z i p) / b n)
      atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_zero_iff_measureReal_lt]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hZ_maxsum_lt (ε / 2) (half_pos hε))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbn : 0 < b n := hb_pos n hn
    refine measureReal_mono (fun p hp ↦ ?_) (measure_ne_top Q _)
    simp only [mem_ofPred_eq] at hp ⊢
    rw [abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hbn] at hp ⊢
    have h2 := finsetMaxAbs_le_two_mul_finsetMaxAbs_partialSum (fun i ↦ Z i p) n
    have hdiv : finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ Z i p) / b n ≤
        2 * (finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p) / b n) := by
      calc finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ Z i p) / b n
          ≤ (2 * finsetMaxAbs (Finset.Icc 1 n)
              (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p)) / b n :=
            div_le_div_of_nonneg_right h2 hbn.le
        _ = 2 * (finsetMaxAbs (Finset.Icc 1 n)
              (fun j ↦ ∑ i ∈ Finset.Icc 1 j, Z i p) / b n) := by ring
    linarith
  have hZ_pair : Pairwise fun i j ↦ IndepFun (Z i) (Z j) Q := fun _ _ hij ↦ hZ_ind.indepFun hij
  have hboukhari := (boukhari_max_wlln_iff hZ_pair hZ_meas hb_pos).mp hZ_max
    (1 / 2) (by norm_num)
  have hZ_ident (i : ℕ) (hi : 1 ≤ i) : IdentDistrib (Z i) (Z 1) Q Q := by
    have hpair : IdentDistrib (fun p : Ω × Ω ↦ (X i p.1, X i p.2))
        (fun p : Ω × Ω ↦ (X 1 p.1, X 1 p.2)) Q Q := by
      refine ⟨(((hX_meas i).comp measurable_fst).prodMk
          ((hX_meas i).comp measurable_snd)).aemeasurable,
        (((hX_meas 1).comp measurable_fst).prodMk
          ((hX_meas 1).comp measurable_snd)).aemeasurable, ?_⟩
      change (P.prod P).map (Prod.map (X i) (X i)) = (P.prod P).map (Prod.map (X 1) (X 1))
      have hmap_eq : P.map (X i) = P.map (X 1) :=
        ((hident i hi).trans (hident 1 le_rfl).symm).map_eq
      rw [← Measure.map_prod_map P P (hX_meas i) (hX_meas i),
        ← Measure.map_prod_map P P (hX_meas 1) (hX_meas 1), hmap_eq]
    exact hpair.comp measurable_sub
  have hZ1_tail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Q.real {p | b n * (1 / 2) < |Z 1 p|}) atTop (𝓝 0) := by
    refine hboukhari.congr fun n ↦ ?_
    have hmeas : MeasurableSet {x : ℝ | b n * (1 / 2) < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    calc ∑ i ∈ Finset.Icc 1 n, Q.real {p | b n * (1 / 2) < |Z i p|}
        = ∑ _i ∈ Finset.Icc 1 n, Q.real {p | b n * (1 / 2) < |Z 1 p|} := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [measureReal_def, measureReal_def]
          exact congrArg ENNReal.toReal
            ((hZ_ident i (Finset.mem_Icc.mp hi).1).measure_mem_eq hmeas)
      _ = (n : ℝ) * Q.real {p | b n * (1 / 2) < |Z 1 p|} := by
          simp [Finset.sum_const, Nat.card_Icc]
  have hM_exists : ∃ M : ℕ, (1 / 2 : ℝ) ≤ P.real {ω | |X 1 ω| ≤ (M : ℝ)} := by
    let A : ℕ → Set Ω := fun M ↦ {ω | |X 1 ω| ≤ (M : ℝ)}
    have hA_mono : Monotone A := fun a b hab ω hω ↦ by
      simp only [A, mem_ofPred_eq] at hω ⊢
      exact hω.trans (Nat.cast_le.mpr hab)
    have ht := tendsto_measure_iUnion_atTop (μ := P) hA_mono
    rw [show (⋃ M : ℕ, A M) = Set.univ from by ext ω; simpa [A] using exists_nat_ge |X 1 ω|,
      measure_univ] at ht
    have ht_real : Tendsto (fun M : ℕ ↦ P.real (A M)) atTop (𝓝 1) := by
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (ht_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨M, (hM M le_rfl).le⟩
  obtain ⟨M, hM⟩ := hM_exists
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hZ1_tail.const_mul 2)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hb_top.eventually_ge_atTop (2 * (M : ℝ))]
    with n hn hbn_ge
  have hmeas_gt : MeasurableSet {x : ℝ | b n < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hPY_eq : PY.real {ω' | b n < |Y ω'|} = P.real {ω | b n < |X 1 ω|} := by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal ((hident 1 le_rfl).symm.measure_mem_eq hmeas_gt)
  have hsub_prod : {ω₁ | b n < |X 1 ω₁|} ×ˢ {ω₂ | |X 1 ω₂| ≤ (M : ℝ)} ⊆
      {p : Ω × Ω | b n * (1 / 2) < |Z 1 p|} := by
    rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
    simp only [mem_ofPred_eq, Z] at h₁ h₂ ⊢
    have htri := abs_sub_abs_le_abs_sub (X 1 ω₁) (X 1 ω₂)
    linarith
  have hprod_le : (1 / 2 : ℝ) * P.real {ω | b n < |X 1 ω|} ≤
      Q.real {p | b n * (1 / 2) < |Z 1 p|} := by
    calc (1 / 2 : ℝ) * P.real {ω | b n < |X 1 ω|}
        ≤ P.real {ω | |X 1 ω| ≤ (M : ℝ)} * P.real {ω | b n < |X 1 ω|} :=
          mul_le_mul_of_nonneg_right hM measureReal_nonneg
      _ = Q.real ({ω₁ | b n < |X 1 ω₁|} ×ˢ {ω₂ | |X 1 ω₂| ≤ (M : ℝ)}) := by
          rw [mul_comm, measureReal_prod_prod]
      _ ≤ Q.real {p | b n * (1 / 2) < |Z 1 p|} :=
          measureReal_mono hsub_prod (measure_ne_top Q _)
  rw [hPY_eq]
  have hmul := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg n)
  linarith

/-! ## Section 3: Theorem 1 (Gut's WLLN), Corollary 3, and Kruglov's Remark -/

private lemma centeredTruncPartialSum_eq_sum_sub_nat_mul_integral
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {PY : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) (n : ℕ) (ω : Ω) :
    centeredTruncPartialSum X P b n n ω =
      (∑ i ∈ Finset.Icc 1 n, X i ω) -
        (n : ℝ) * ∫ ω', (if |Y ω'| ≤ b n then Y ω' else 0) ∂PY := by
  have heach (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      ∫ ω', truncInd X b i n ω' ∂P = ∫ ω', (if |Y ω'| ≤ b n then Y ω' else 0) ∂PY := by
    have hcomp : IdentDistrib (truncInd X b i n) (fun ω' ↦ if |Y ω'| ≤ b n then Y ω' else 0)
        P PY := by
      rw [truncInd_eq_truncClosedBall]
      have hY_eq : (fun ω' ↦ if |Y ω'| ≤ b n then Y ω' else 0) =
          fun ω' ↦ truncClosedBall (b n) (Y ω') := by
        ext ω'
        simp [truncClosedBall_apply]
      rw [hY_eq]
      exact (hident i (Finset.mem_Icc.mp hi).1).comp (measurable_truncClosedBall (b n))
    exact hcomp.integral_eq
  rw [centeredTruncPartialSum_apply, Finset.sum_sub_distrib,
    Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Icc]
  simp

private lemma isRegularSlowlyVarying_tendsto_normalizer_atTop {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hL : IsRegularSlowlyVarying L (1 / p)) :
    Tendsto (normalizer p L) atTop atTop := by
  let L₁ : ℝ → ℝ := fun x ↦ if 0 ≤ x then L x else L 0
  have hL₁_cont : Continuous L₁ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : L₁ =ᶠ[𝓝 x] fun _ ↦ L 0 := by
        filter_upwards [eventually_lt_nhds hx] with y hy
        simp [L₁, not_le.mpr hy]
      have h_eq : L₁ x = L 0 := by simp [L₁, not_le.mpr hx]
      rw [ContinuousAt, h_eq]
      exact tendsto_const_nhds.congr' hev.symm
    · have hright : ContinuousWithinAt L₁ (Set.Ici 0) 0 :=
        (hL.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).congr
          (fun y hy ↦ by simp [L₁, Set.mem_Ici.mp hy]) (by simp [L₁])
      have hleft : ContinuousWithinAt L₁ (Set.Iic 0) 0 := by
        have hconst : ContinuousWithinAt (fun _ : ℝ ↦ L 0) (Set.Iic 0) 0 :=
          continuousWithinAt_const
        refine hconst.congr (fun y hy ↦ ?_) (by simp [L₁])
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · simp [L₁]
        · simp [L₁, not_le.mpr hlt]
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · have hev : L₁ =ᶠ[𝓝 x] L := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        simp [L₁, hy.le]
      have hL_at := (hL.continuousOn x hx.le).continuousAt (Ici_mem_nhds hx)
      exact hL_at.congr hev.symm
  have hL₁_sv : IsSlowlyVarying L₁ := by
    refine hL.isSlowlyVarying.congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [L₁, hx]
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hreal : Tendsto (fun x : ℝ ↦ x ^ (1 / p) * L₁ x) atTop atTop :=
    hL₁_sv.tendsto_rpow_mul_atTop hL₁_cont.measurable h1p_pos
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _hn
  rw [normalizer_apply]
  dsimp [L₁]
  simp [Nat.cast_nonneg]

private lemma isStochasticallyDominated_zeroPad {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) :
    IsStochasticallyDominated (fun i ↦ if i = 0 then fun _ ↦ (0 : ℝ) else X i) P Y PY := by
  rw [isStochasticallyDominated_iff]
  intro i t ht
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hemp : {ω : Ω | t < |(0 : ℝ)|} = ∅ := by
      ext ω
      simp only [abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ht
    simp only [↓reduceIte, hemp, measureReal_empty]
    exact measureReal_nonneg
  · simp only [Nat.ne_of_gt hi, ↓reduceIte]
    have hmeas : MeasurableSet {x : ℝ | t < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    rw [measureReal_def, measureReal_def]
    exact le_of_eq (congrArg ENNReal.toReal ((hident i hi).measure_mem_eq hmeas))

private lemma centeredTruncPartialSum_zeroPad_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n j : ℕ) (ω : Ω) :
    centeredTruncPartialSum (fun i ↦ if i = 0 then fun _ ↦ (0 : ℝ) else X i) P b n j ω =
      centeredTruncPartialSum X P b n j ω := by
  rw [centeredTruncPartialSum_apply, centeredTruncPartialSum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
  have htrunc_eq : truncInd (fun k ↦ if k = 0 then fun _ ↦ (0 : ℝ) else X k) b i n =
      truncInd X b i n := by
    ext ω'
    simp only [truncInd_apply, hi0, ↓reduceIte]
  simp only [hi0, ↓reduceIte, htrunc_eq]

private lemma maximalCenteredTruncPartialSum_zeroPad_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    maximalCenteredTruncPartialSum
        (fun i ↦ if i = 0 then fun _ ↦ (0 : ℝ) else X i) P b n ω =
      maximalCenteredTruncPartialSum X P b n ω := by
  rw [maximalCenteredTruncPartialSum_apply, maximalCenteredTruncPartialSum_apply]
  congr 1
  ext j
  exact centeredTruncPartialSum_zeroPad_eq X P b n j ω

/-- **Theorem 1 (`thm_gut_lt_two`, Gut 2004 extension for `0 < p < 2`)**:
for `0 < p < 2`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and mutually
independent identically distributed random variables `{X_n, n ≥ 1}` with common law `Y`,
`(∑_{i=1}^n X_i - n E[Y 1(|Y| ≤ b_n)]) / b_n → 0` in probability if and only if
`n * PY(|Y| > b_n) → 0`. -/
theorem thm_gut_lt_two {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hp_lt : p < 2)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) :
    TendstoInMeasure P
        (fun n ω ↦ ((∑ i ∈ Finset.Icc 1 n, X i ω) -
          (n : ℝ) * ∫ ω', (if |Y ω'| ≤ normalizer p L n then Y ω' else 0) ∂PY) /
          normalizer p L n)
        atTop (fun _ ↦ (0 : ℝ)) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
        atTop (𝓝 0) := by
  have hb_pos : ∀ n ≥ 1, 0 < normalizer p L n := fun _ hn ↦ hL.normalizer_pos hn
  have hb_top : Tendsto (normalizer p L) atTop atTop :=
    isRegularSlowlyVarying_tendsto_normalizer_atTop hp_pos hL
  constructor
  · intro hprob
    exact thm_gut_necessity
      (fun n ↦ (n : ℝ) * ∫ ω', (if |Y ω'| ≤ normalizer p L n then Y ω' else 0) ∂PY)
      hind hX_meas hident hb_pos hb_top hprob
  · intro htail
    let X' : ℕ → Ω → ℝ := fun i ↦ if i = 0 then fun _ ↦ (0 : ℝ) else X i
    have hX'_pair : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P := by
      intro i j hij
      rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact (hij rfl).elim
      · simpa [X', Nat.ne_of_gt hj] using indepFun_const_left (0 : ℝ) (X j)
      · simpa [X', Nat.ne_of_gt hi] using indepFun_const_right (X i) (0 : ℝ)
      · simpa [X', Nat.ne_of_gt hi, Nat.ne_of_gt hj] using hind.indepFun hij
    have hX'_ae : ∀ i, AEMeasurable (X' i) P := fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [X', aemeasurable_const]
      · simpa [X', Nat.ne_of_gt hi] using (hX_meas i).aemeasurable
    have hdom' : IsStochasticallyDominated X' P Y PY := isStochasticallyDominated_zeroPad hident
    have hsuf := thm_gut_sufficiency hp_pos hp_lt hL hX'_pair hX'_ae hdom' htail
    refine hsuf.congr (fun n ↦ EventuallyEq.of_eq ?_) Filter.EventuallyEq.rfl
    ext ω
    rw [centeredTruncPartialSum_zeroPad_eq,
      centeredTruncPartialSum_eq_sum_sub_nat_mul_integral hident]

/-- **Theorem 1 (`thm_gut`, Gut 2004, Section 1, lines 115–129)**:
for `0 < p ≤ 1`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and mutually
independent identically distributed random variables `{X_n, n ≥ 1}` with common law `Y`,
`(∑_{i=1}^n X_i - n E[Y 1(|Y| ≤ b_n)]) / b_n → 0` in probability if and only if
`n * PY(|Y| > b_n) → 0`. -/
theorem thm_gut {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hp_le : p ≤ 1)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) :
    TendstoInMeasure P
        (fun n ω ↦ ((∑ i ∈ Finset.Icc 1 n, X i ω) -
          (n : ℝ) * ∫ ω', (if |Y ω'| ≤ normalizer p L n then Y ω' else 0) ∂PY) /
          normalizer p L n)
        atTop (fun _ ↦ (0 : ℝ)) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
        atTop (𝓝 0) :=
  thm_gut_lt_two hp_pos (lt_of_le_of_lt hp_le one_lt_two) hL hind hX_meas hident

/-- **Corollary 3 (`thm_main3`, Section 1, lines 215–233)**:
for `1 ≤ p < 2`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and pairwise
independent identically distributed random variables `{X_n, n ≥ 1}` with common law `Y`,
`n * PY(|Y| > b_n) → 0` if and only if
`(max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])|) / b_n → 0` in probability. -/
theorem thm_main3 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0) ↔
      TendstoInMeasure P
        (fun n ω ↦ maximalCenteredTruncPartialSum X P (normalizer p L) n ω / normalizer p L n)
        atTop (fun _ ↦ (0 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hb_pos : ∀ n ≥ 1, 0 < normalizer p L n := fun _ hn ↦ hL.normalizer_pos hn
  have hb_top : Tendsto (normalizer p L) atTop atTop :=
    isRegularSlowlyVarying_tendsto_normalizer_atTop hp_pos hL
  constructor
  · intro htail
    let X' : ℕ → Ω → ℝ := fun i ↦ if i = 0 then fun _ ↦ (0 : ℝ) else X i
    have hX'_pair : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P := by
      intro i j hij
      rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact (hij rfl).elim
      · simpa [X', Nat.ne_of_gt hj] using indepFun_const_left (0 : ℝ) (X j)
      · simpa [X', Nat.ne_of_gt hi] using indepFun_const_right (X i) (0 : ℝ)
      · simpa [X', Nat.ne_of_gt hi, Nat.ne_of_gt hj] using hind hij
    have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [X', measurable_const]
      · simpa [X', Nat.ne_of_gt hi] using hX_meas i
    have hdom' : IsStochasticallyDominated X' P Y PY := isStochasticallyDominated_zeroPad hident
    have hmain := thm_main hp1 hp2 hL hX'_pair hX'_meas hdom' htail
    refine hmain.congr (fun n ↦ EventuallyEq.of_eq ?_) Filter.EventuallyEq.rfl
    ext ω
    rw [maximalCenteredTruncPartialSum_zeroPad_eq]
  · intro hmax
    exact thm_main3_necessity hind hX_meas hident hb_pos hb_top hmax

/-- **Section 3 remark (part 1, lines 551–552)**:
convergence in probability of the normalized maximal centered partial sums
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n → 0` always implies
convergence in probability of the normalized centered partial sum
`((∑_{i=1}^n X_i) - n E[Y 1(|Y| ≤ b_n)]) / b_n → 0` for identically distributed variables. -/
theorem tendstoInMeasure_centeredTruncPartialSum_of_maximal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY)
    (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hmax : TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ ((∑ i ∈ Finset.Icc 1 n, X i ω) -
        (n : ℝ) * ∫ ω', (if |Y ω'| ≤ b n then Y ω' else 0) ∂PY) / b n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hmax_lt := (tendstoInMeasure_zero_iff_measureReal_lt _).mp hmax
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmax_lt ε hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbn : 0 < b n := hb_pos n hn
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← centeredTruncPartialSum_eq_sum_sub_nat_mul_integral hident n ω] at hω
  have hmax_nn : 0 ≤ maximalCenteredTruncPartialSum X P b n ω := by
    rw [maximalCenteredTruncPartialSum_apply]
    exact finsetMaxAbs_nonneg _ _
  have hle : |centeredTruncPartialSum X P b n n ω| ≤
      maximalCenteredTruncPartialSum X P b n ω := by
    rw [maximalCenteredTruncPartialSum_apply]
    exact abs_le_finsetMaxAbs (f := fun j ↦ centeredTruncPartialSum X P b n j ω)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [abs_div, abs_of_pos hbn] at hω
  rw [abs_div, abs_of_nonneg hmax_nn, abs_of_pos hbn]
  exact hω.trans_le (div_le_div_of_nonneg_right hle hbn.le)

/-- **Section 3 remark (part 2, lines 551–552; Kruglov 2011, Theorem 2)**:
for mutually independent identically distributed random variables `{X_n, n ≥ 1}` with common law
`Y`, `1 ≤ p < 2`, and regular slowly varying `L` with `b_n = n^{1/p} L(n)`, convergence in
probability of the maximal centered partial sums `(1.7)` is equivalent to convergence in
probability of the centered partial sum `(1.1)`. -/
theorem kruglov_iid_maximal_iff_partialSum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY) :
    TendstoInMeasure P
        (fun n ω ↦ maximalCenteredTruncPartialSum X P (normalizer p L) n ω / normalizer p L n)
        atTop (fun _ ↦ (0 : ℝ)) ↔
      TendstoInMeasure P
        (fun n ω ↦ ((∑ i ∈ Finset.Icc 1 n, X i ω) -
          (n : ℝ) * ∫ ω', (if |Y ω'| ≤ normalizer p L n then Y ω' else 0) ∂PY) /
          normalizer p L n)
        atTop (fun _ ↦ (0 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpair : Pairwise fun i j ↦ IndepFun (X i) (X j) P := fun _ _ hij ↦ hind.indepFun hij
  have h1 := thm_main3 hp1 hp2 hL hpair hX_meas hident
  have h2 := thm_gut_lt_two hp_pos hp2 hL hind hX_meas hident
  exact h1.symm.trans h2.symm

end Papers.arxiv_2208_00130
