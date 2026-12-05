module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudarshan Adiga, Ravi Tandon, "Unsupervised
   Change Detection using DRE-CUSUM", arXiv:2201.11678 (v1), https://arxiv.org/abs/2201.11678.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11678.Defs
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic

/-!
# Concentration and Maximal Inequalities for Change-Point Excursion Sums

Concentration, dyadic-peeling, and finite-horizon maximal inequalities bounding excursion
probabilities of density-ratio CUSUM partial sums away from $T^*$.

## Main declarations

* `Papers.arxiv_2201_11678.measureReal_abs_sum_ge_le_two_mul_exp`: two-sided Hoeffding bound.
* `Papers.arxiv_2201_11678.measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding`,
  `Papers.arxiv_2201_11678.measureReal_exists_abs_sum_range_gt_le_ottaviani_hoeffding`:
  Ottaviani-Hoeffding maximal inequalities.
* `Papers.arxiv_2201_11678.two_mul_div_one_sub_two_mul_le_four_mul`,
  `Papers.arxiv_2201_11678.rpow_two_pow_le_pow`,
  `Papers.arxiv_2201_11678.sum_four_mul_pow_two_pow_le`,
  `Papers.arxiv_2201_11678.four_mul_div_one_sub_le_sixteen_div_three_mul`,
  `Papers.arxiv_2201_11678.sum_four_mul_pow_two_pow_le_sixteen_div_three_mul`,
  `Papers.arxiv_2201_11678.dyadic_peeling_tail_bound`,
  `Papers.arxiv_2201_11678.dyadic_peeling_tail_bound_abs`: dyadic series and peeling bounds.
* `Papers.arxiv_2201_11678.integral_exp_tilted_le_exp`,
  `Papers.arxiv_2201_11678.mul_measureReal_exists_le_mul_prod_le_integral`,
  `Papers.arxiv_2201_11678.measureReal_exists_sum_Icc_nonneg_le_exp`,
  `Papers.arxiv_2201_11678.measureReal_exists_sum_range_nonneg_le_exp_of_le`: tilted moment and
  finite-horizon Ville maximal inequalities.

## Source correspondence

* Source: `arXiv:2201.11678v1` (`main.tex`: lines 266-281, 777-860).
-/

public section

namespace Papers.arxiv_2201_11678

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section BoundedHoeffding
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma iIndepFun_ite_lt {U : ℕ → Ω → ℝ} {m : ℕ}
    (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ) :
    iIndepFun (fun k ω ↦ if k < m then U k ω else 0) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases hzero : ∃ i ∈ S, ¬ i < m ∧ 0 ∉ sets i
  · obtain ⟨i₀, hi₀S, hi₀m, h0not⟩ := hzero
    have hpre : (fun ω ↦ if i₀ < m then U i₀ ω else 0) ⁻¹' sets i₀ = ∅ := by
      ext ω; simp [hi₀m, h0not]
    have hsub : (⋂ i ∈ S, (fun ω ↦ if i < m then U i ω else 0) ⁻¹' sets i) ⊆ ∅ := fun ω hω ↦ by
      have hmem := Set.mem_iInter₂.mp hω i₀ hi₀S; rwa [hpre] at hmem
    rw [measure_mono_null hsub measure_empty, Finset.prod_eq_zero hi₀S]; simp [hpre]
  · push Not at hzero; let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 ∈ S
    have hinter : (⋂ i ∈ S, (fun ω ↦ if i < m then U i ω else 0) ⁻¹' sets i) =
        ⋂ j ∈ T, U j.1 ⁻¹' sets j.1 := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun h j hjS ↦ by have := h j.1 hjS; rwa [ite_eq_left j.2] at this, fun h i hiS ↦ ?_⟩
      by_cases him : i < m
      · rw [ite_eq_left him]; exact h ⟨i, him⟩ hiS
      · rw [ite_eq_right him]; exact hzero i hiS (not_lt.mp him)
    rw [hinter, hind.measure_inter_preimage_eq_mul T
      (fun j hj ↦ hsets j.1 (Finset.mem_filter.mp hj).2),
      ← Finset.prod_filter_mul_prod_filter_not S (· < m)]
    have hright : ∏ i ∈ S with ¬ i < m, μ ((fun ω ↦ if i < m then U i ω else 0) ⁻¹' sets i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        obtain ⟨hiS, him⟩ := Finset.mem_filter.mp hi
        rw [show (fun ω ↦ if i < m then U i ω else 0) ⁻¹' sets i = Set.univ by
          ext ω; simp [him, hzero i hiS (not_lt.mp him)], measure_univ]
    rw [hright, mul_one]
    refine Finset.prod_nbij (fun j : Fin m ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_) (fun j _ ↦ by congr 1; ext ω; simp [j.2])
    obtain ⟨hiS, him⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩

private lemma measureReal_abs_sum_ge_le_two_mul_exp_of_length {U : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ) (hmeas : ∀ j < m, AEMeasurable (U j) μ)
    {a : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (hbdd : ∀ j < m, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc (a j) (a j + L))
    (hmean : ∀ j < m, ∫ ω, U j ω ∂μ = 0) {s : Finset ℕ} (hs : s ⊆ Finset.range m) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ |∑ j ∈ s, U j ω|} ≤ 2 * Real.exp (-2 * lam ^ 2 / ((m : ℝ) * L ^ 2)) := by
  classical
  let s' : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 ∈ s
  have hsum_eq : ∀ ω, (∑ j ∈ s, U j ω) = ∑ i ∈ s', U i.1 ω := fun ω ↦
    (Finset.sum_nbij (fun i : Fin m ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp (hs hj)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) (fun _ _ ↦ rfl)).symm
  let c : ℝ≥0 := (‖L‖₊ / 2) ^ 2
  have hsum_raw := HasSubgaussianMGF.sum_of_iIndepFun hind (s := s') (c := fun _ ↦ c) fun i _ ↦ by
    have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas i.1 i.2) (hbdd i.1 i.2) (hmean i.1 i.2)
    rwa [add_sub_cancel_left (a i.1) L] at h0
  have hle_c : (∑ _i ∈ s', c) ≤ m • c := by
    rw [Finset.sum_const]; exact nsmul_le_nsmul_left (zero_le : 0 ≤ c)
      (by simpa using Finset.card_le_card (Finset.subset_univ s'))
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s', U i.1 ω) (m • c) μ :=
    ⟨hsum_raw.integrable_exp_mul, fun t ↦ (hsum_raw.mgf_le t).trans <| Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle_c) (sq_nonneg t)) zero_le_two⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_eq :
      Real.exp (-lam ^ 2 / (2 * ↑(m • c))) = Real.exp (-2 * lam ^ 2 / ((m : ℝ) * L ^ 2)) := by
    congr 1; simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, c, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_of_nonneg hL.le]
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have hpos := hexp_eq ▸ hsum_subG.measure_ge_le hlam
  have hneg : μ.real {ω | lam ≤ -∑ i ∈ s', U i.1 ω} ≤
      Real.exp (-2 * lam ^ 2 / ((m : ℝ) * L ^ 2)) := hexp_eq ▸ hsum_subG.neg.measure_ge_le hlam
  rw [show {ω : Ω | lam ≤ |∑ j ∈ s, U j ω|} =
      {ω : Ω | lam ≤ ∑ i ∈ s', U i.1 ω} ∪ {ω : Ω | lam ≤ -∑ i ∈ s', U i.1 ω} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, hsum_eq ω, le_abs]]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Two-sided Hoeffding tail bound for a sum over $s \subseteq \{0, \dots, m - 1\}$ ($1 \le m$) of
mutually independent zero-mean real random variables $U_j$ supported almost surely in $[a, b]$
($a < b$). -/
theorem measureReal_abs_sum_ge_le_two_mul_exp {U : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ) (hmeas : ∀ j < m, AEMeasurable (U j) μ)
    {a b : ℝ} (hab : a < b) (hbdd : ∀ j < m, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc a b)
    (hmean : ∀ j < m, ∫ ω, U j ω ∂μ = 0) {s : Finset ℕ} (hs : s ⊆ Finset.range m) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ |∑ j ∈ s, U j ω|} ≤ 2 * Real.exp (-2 * lam ^ 2 / ((m : ℝ) * (b - a) ^ 2)) :=
  measureReal_abs_sum_ge_le_two_mul_exp_of_length hm hind hmeas (a := fun _ ↦ a) (sub_pos.mpr hab)
    (fun j hj ↦ by simpa only [add_sub_cancel] using hbdd j hj) hmean hs hlam

private lemma measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding_of_length
    {U : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ)
    (hmeas : ∀ k < m, AEMeasurable (U k) μ) {a : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hbdd : ∀ k < m, ∀ᵐ ω ∂μ, U k ω ∈ Set.Icc (a k) (a k + L))
    (hmean : ∀ k < m, ∫ ω, U k ω ∂μ = 0) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hden : 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * L ^ 2)) < 1) :
    μ.real {ω | ∃ k ≤ m, lam₁ + lam₂ ≤ |∑ i ∈ Finset.range k, U i ω|} ≤
      (2 * Real.exp (-2 * lam₁ ^ 2 / ((m : ℝ) * L ^ 2))) /
        (1 - 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * L ^ 2))) := by
  let U' : ℕ → Ω → ℝ := fun k ω ↦ if k < m then U k ω else 0
  have hU'_meas : ∀ k, AEMeasurable (U' k) μ := fun k ↦ by
    by_cases hk : k < m; exacts [by simpa only [U', hk, ↓reduceIte] using hmeas k hk,
      by simpa only [U', hk, ↓reduceIte] using aemeasurable_const]
  have hsum_U' : ∀ {s : Finset ℕ}, s ⊆ Finset.range m → ∀ ω,
      (∑ i ∈ s, U' i ω) = ∑ i ∈ s, U i ω := fun hs ω ↦
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp (hs hi))
  have hott := ProbabilityTheory.measureReal_exists_add_le_norm_sum_range_le_of_tail_le
    hU'_meas (iIndepFun_ite_lt hind) m (α := lam₂) (β := lam₁) fun k _ ↦ by
      have hsub : Finset.Ico k m ⊆ Finset.range m := fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      rw [show {ω : Ω | lam₂ ≤ ‖∑ i ∈ Finset.Ico k m, U' i ω‖} =
          {ω : Ω | lam₂ ≤ |∑ i ∈ Finset.Ico k m, U i ω|} by
        ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hsum_U' hsub ω]]
      exact measureReal_abs_sum_ge_le_two_mul_exp_of_length hm hind hmeas hL hbdd hmean hsub hlam₂
  rw [show {ω : Ω | ∃ k ≤ m, lam₂ + lam₁ ≤ ‖∑ i ∈ Finset.range k, U' i ω‖} =
      {ω : Ω | ∃ k ≤ m, lam₁ + lam₂ ≤ |∑ i ∈ Finset.range k, U i ω|} by
    ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, add_comm lam₂ lam₁]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hsum_U' (Finset.range_mono hk) ω],
    show {ω : Ω | lam₁ ≤ ‖∑ i ∈ Finset.range m, U' i ω‖} =
      {ω : Ω | lam₁ ≤ |∑ i ∈ Finset.range m, U i ω|} by
    ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hsum_U' Finset.Subset.rfl ω]] at hott
  rw [le_div_iff₀' (sub_pos.mpr hden)]
  exact hott.trans (measureReal_abs_sum_ge_le_two_mul_exp_of_length hm hind hmeas hL hbdd hmean
    Finset.Subset.rfl hlam₁)

/-- Ottaviani-Hoeffding maximal inequality (weak-inequality form) for mutually independent
zero-mean real random variables $U_0, \dots, U_{m - 1}$ ($1 \le m$) supported almost surely in
$[a, b]$ ($a < b$) whenever $2 \exp(-2 \lambda_2^2 / (m (b - a)^2)) < 1$. -/
theorem measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding {U : ℕ → Ω → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ)
    (hmeas : ∀ k < m, AEMeasurable (U k) μ) {a b : ℝ} (hab : a < b)
    (hbdd : ∀ k < m, ∀ᵐ ω ∂μ, U k ω ∈ Set.Icc a b) (hmean : ∀ k < m, ∫ ω, U k ω ∂μ = 0)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hden : 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * (b - a) ^ 2)) < 1) :
    μ.real {ω | ∃ k ≤ m, lam₁ + lam₂ ≤ |∑ i ∈ Finset.range k, U i ω|} ≤
      (2 * Real.exp (-2 * lam₁ ^ 2 / ((m : ℝ) * (b - a) ^ 2))) /
        (1 - 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * (b - a) ^ 2))) :=
  measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding_of_length hm hind hmeas
    (a := fun _ ↦ a) (sub_pos.mpr hab)
    (fun k hk ↦ by simpa only [add_sub_cancel] using hbdd k hk) hmean hlam₁ hlam₂ hden

/-- Ottaviani-Hoeffding maximal inequality (strict-inequality form) for mutually independent
zero-mean real random variables $U_0, \dots, U_{m - 1}$ ($1 \le m$) supported almost surely in
$[a, b]$ with $a < b$. -/
theorem measureReal_exists_abs_sum_range_gt_le_ottaviani_hoeffding {U : ℕ → Ω → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hind : iIndepFun (fun i : Fin m ↦ U i.1) μ)
    (hmeas : ∀ k < m, AEMeasurable (U k) μ) {a b : ℝ} (hab : a < b)
    (hbdd : ∀ k < m, ∀ᵐ ω ∂μ, U k ω ∈ Set.Icc a b) (hmean : ∀ k < m, ∫ ω, U k ω ∂μ = 0)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hden : 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * (b - a) ^ 2)) < 1) :
    μ.real {ω | ∃ k ≤ m, lam₁ + lam₂ < |∑ i ∈ Finset.range k, U i ω|} ≤
      (2 * Real.exp (-2 * lam₁ ^ 2 / ((m : ℝ) * (b - a) ^ 2))) /
        (1 - 2 * Real.exp (-2 * lam₂ ^ 2 / ((m : ℝ) * (b - a) ^ 2))) := by
  have hsub : {ω : Ω | ∃ k ≤ m, lam₁ + lam₂ < |∑ i ∈ Finset.range k, U i ω|} ⊆
      {ω : Ω | ∃ k ≤ m, lam₁ + lam₂ ≤ |∑ i ∈ Finset.range k, U i ω|} :=
    fun _ ⟨k, hk, hlt⟩ ↦ ⟨k, hk, hlt.le⟩
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding hm hind hmeas hab hbdd hmean
      hlam₁ hlam₂ hden)

end BoundedHoeffding

section DyadicSeries

private lemma le_two_pow_pred : ∀ {i : ℕ}, 1 ≤ i → i ≤ 2 ^ (i - 1)
  | 0, hi => absurd hi (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih : k + 1 ≤ 2 ^ k := le_two_pow_pred (Nat.succ_pos k)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      change k + 2 ≤ 2 ^ (k + 1); omega

private lemma one_sub_mul_sum_Icc_pow (r : ℝ) :
    ∀ K : ℕ, (1 - r) * (∑ i ∈ Finset.Icc 1 K, r ^ i) = r * (1 - r ^ K)
  | 0 => by simp
  | K + 1 => by
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), mul_add,
        one_sub_mul_sum_Icc_pow r K]; ring

/-- Rational upper bound $\frac{2 x}{1 - 2 x} \le 4 x$ for $x \in [0, 1 / 4]$. -/
theorem two_mul_div_one_sub_two_mul_le_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (2 * x) / (1 - 2 * x) ≤ 4 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- For $r \in [0, 1]$ and $i \ge 1$, the dyadic power $r^{2^{i - 1}}$ is at most $r^i$. -/
theorem rpow_two_pow_le_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    r ^ (2 ^ (i - 1)) ≤ r ^ i := pow_le_pow_of_le_one hr0 hr1 (le_two_pow_pred hi)

/-- Finite dyadic geometric-series bound $\sum_{i = 1}^{K} 4 r^{2^{i - 1}} \le \frac{4 r}{1 - r}$
for $r \in [0, 1)$ and any horizon $K \in \mathbb{N}$. -/
theorem sum_four_mul_pow_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ i ∈ Finset.Icc 1 K, 4 * r ^ (2 ^ (i - 1))) ≤ (4 * r) / (1 - r) := by
  refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (rpow_two_pow_le_pow hr0 hr1.le (Finset.mem_Icc.mp hi).1) (by norm_num)).trans ?_
  rw [← Finset.mul_sum, le_div_iff₀' (sub_pos.mpr hr1), ← mul_assoc, mul_comm (1 - r) 4, mul_assoc,
    one_sub_mul_sum_Icc_pow r K]; nlinarith [pow_nonneg hr0 K]

/-- For $r \in [0, 1 / 4]$, $\frac{4 r}{1 - r} \le \frac{16}{3} r$. -/
theorem four_mul_div_one_sub_le_sixteen_div_three_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    (4 * r) / (1 - r) ≤ (16 / 3 : ℝ) * r := by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Combined dyadic geometric-series bound $\sum_{i = 1}^{K} 4 r^{2^{i - 1}} \le \frac{16}{3} r$ for
$r \in [0, 1 / 4]$ and any horizon $K \in \mathbb{N}$. -/
theorem sum_four_mul_pow_two_pow_le_sixteen_div_three_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (K : ℕ) : (∑ i ∈ Finset.Icc 1 K, 4 * r ^ (2 ^ (i - 1))) ≤ (16 / 3 : ℝ) * r :=
  (sum_four_mul_pow_two_pow_le hr0 (by linarith) K).trans
    (four_mul_div_one_sub_le_sixteen_div_three_mul hr0 hr1)

end DyadicSeries

section DyadicPeeling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exists_mem_Icc_dyadic {x : ℝ} (hx1 : 1 ≤ x) :
    ∀ {N : ℕ}, x < (2 : ℝ) ^ N → ∃ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ (i - 1) ≤ x ∧ x < (2 : ℝ) ^ i
  | 0, hlt => by norm_num at hlt; linarith
  | N + 1, hlt => by
      by_cases hmid : x < (2 : ℝ) ^ N
      · obtain ⟨i, hi, hle, hlt'⟩ := exists_mem_Icc_dyadic hx1 hmid
        exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ N)⟩, hle, hlt'⟩
      · exact ⟨N + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩, le_of_not_gt hmid, hlt⟩

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := nat_lt_two_pow n; have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega

/-- Dyadic-peeling tail bound for mutually independent real random variables $Z_0, \dots, Z_{M - 1}$
supported almost surely in $[a, b]$ ($a < b$) with negative expected drift
$\mathbb{E}[Z_j] \le -\Delta < 0$ whenever $\exp(-\alpha \Delta^2 / (4 (b - a)^2)) \le 1 / 4$. -/
theorem dyadic_peeling_tail_bound {Z : ℕ → Ω → ℝ} {M : ℕ}
    (hind : iIndepFun (fun i : Fin M ↦ Z i.1) μ) (hmeas : ∀ j < M, AEMeasurable (Z j) μ)
    {a b Δ α : ℝ} (hab : a < b) (hΔ : 0 < Δ) (hα : 0 < α)
    (hbdd : ∀ j < M, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc a b) (hdrift : ∀ j < M, ∫ ω, Z j ω ∂μ ≤ -Δ)
    (hr : Real.exp (-α * Δ ^ 2 / (4 * (b - a) ^ 2)) ≤ 1 / 4) :
    μ.real {ω | ∃ k ≤ M, α ≤ (k : ℝ) ∧ 0 ≤ ∑ j ∈ Finset.range k, Z j ω} ≤
      (16 / 3 : ℝ) * Real.exp (-α * Δ ^ 2 / (4 * (b - a) ^ 2)) := by
  let L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  let r : ℝ := Real.exp (-α * Δ ^ 2 / (4 * L ^ 2)); let K : ℕ := Nat.floor ((M : ℝ) / α) + 1
  have hM_lt_K : (M : ℝ) < (2 : ℝ) ^ K * α := by
    have h1 : (M : ℝ) / α < (K : ℝ) := by
      simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((M : ℝ) / α)
    exact (div_lt_iff₀ hα).mp (h1.trans (by exact_mod_cast nat_lt_two_pow K))
  let Shell : ℕ → Set Ω := fun i ↦ {ω | ∃ k ≤ M,
    (2 : ℝ) ^ (i - 1) * α ≤ (k : ℝ) ∧ (k : ℝ) < (2 : ℝ) ^ i * α ∧ 0 ≤ ∑ j ∈ Finset.range k, Z j ω}
  have hcover : {ω : Ω | ∃ k ≤ M, α ≤ (k : ℝ) ∧ 0 ≤ ∑ j ∈ Finset.range k, Z j ω} ⊆
      ⋃ i ∈ Finset.Icc 1 K, Shell i := fun ω ⟨k, hkM, hkα, hsum⟩ ↦ by
    obtain ⟨i, hi, hlo, hhi⟩ := exists_mem_Icc_dyadic ((one_le_div hα).mpr hkα)
      ((div_lt_iff₀ hα).mpr ((Nat.cast_le.mpr hkM).trans_lt hM_lt_K))
    exact Set.mem_iUnion₂.mpr ⟨i, hi, k, hkM, (le_div_iff₀ hα).mp hlo, (div_lt_iff₀ hα).mp hhi,
      hsum⟩
  let U : ℕ → Ω → ℝ := fun j ω ↦ Z j ω - ∫ ω', Z j ω' ∂μ
  have hU_bdd : ∀ j < M, ∀ᵐ ω ∂μ, U j ω ∈ Set.Icc (a - ∫ ω', Z j ω' ∂μ)
      ((a - ∫ ω', Z j ω' ∂μ) + L) := fun j hj ↦ by
    filter_upwards [hbdd j hj] with ω ⟨hlo, hhi⟩
    exact ⟨sub_le_sub_right hlo _, by dsimp only [U, L]; linarith⟩
  have hU_mean : ∀ j < M, ∫ ω, U j ω ∂μ = 0 := fun j hj ↦ by
    have hint : Integrable (Z j) μ := Integrable.of_mem_Icc a b (hmeas j hj) (hbdd j hj)
    dsimp only [U]
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hshell_le : ∀ i ∈ Finset.Icc 1 K, μ.real (Shell i) ≤ 4 * r ^ (2 ^ (i - 1)) := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    let m_i : ℕ := min M (Nat.floor ((2 : ℝ) ^ i * α))
    rcases Nat.eq_zero_or_pos m_i with hm0 | hm_pos
    · have hempty : Shell i = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ ⟨k, hkM, hklo, hkhi, _⟩ ↦ by
          have hk0 : k = 0 := by have := le_min hkM (Nat.le_floor hkhi.le); omega
          subst hk0; simp only [Nat.cast_zero] at hklo
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (i - 1) * α by positivity]
      rw [hempty, measureReal_empty]; positivity
    have hm_le_M : m_i ≤ M := min_le_left _ _
    have hm_le_real : (m_i : ℝ) ≤ (2 : ℝ) ^ i * α :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have hind_U : iIndepFun (fun j : Fin m_i ↦ U j.1) μ :=
      (hind.precomp (g := Fin.castLE hm_le_M) (Fin.castLE_injective hm_le_M)).comp
        (fun j x ↦ x - ∫ ω', Z j.1 ω' ∂μ) fun _ ↦ measurable_sub_const _
    let lam : ℝ := (2 : ℝ) ^ (i - 1) * α * Δ / 2; have hlam : 0 ≤ lam := by positivity
    have hsub_shell : Shell i ⊆ {ω | ∃ k ≤ m_i, lam + lam ≤ |∑ j ∈ Finset.range k, U j ω|} :=
      fun ω ⟨k, hkM, hklo, hkhi, hsum_nonneg⟩ ↦ by
        refine ⟨k, le_min hkM (Nat.le_floor hkhi.le), ?_⟩
        have hmean_sum : (∑ j ∈ Finset.range k, ∫ ω', Z j ω' ∂μ) ≤ -(k : ℝ) * Δ :=
          (Finset.sum_le_sum fun j hj ↦ hdrift j ((Finset.mem_range.mp hj).trans_le hkM)).trans_eq
            (by simp [neg_mul])
        have hU_sum : (∑ j ∈ Finset.range k, U j ω) =
            (∑ j ∈ Finset.range k, Z j ω) - ∑ j ∈ Finset.range k, ∫ ω', Z j ω' ∂μ := by
          simp only [U, Finset.sum_sub_distrib]
        rw [show lam + lam = (2 : ℝ) ^ (i - 1) * α * Δ by dsimp only [lam]; ring]
        have hkΔ := mul_le_mul_of_nonneg_right hklo hΔ.le
        exact (by linarith : (2 : ℝ) ^ (i - 1) * α * Δ ≤ ∑ j ∈ Finset.range k, U j ω).trans
          (le_abs_self _)
    let x_i : ℝ := Real.exp (-2 * lam ^ 2 / ((m_i : ℝ) * L ^ 2))
    have hx_i_le : x_i ≤ r ^ (2 ^ (i - 1)) := by
      rw [show r ^ (2 ^ (i - 1)) =
          Real.exp (-(((2 ^ (i - 1) : ℕ) : ℝ) * (α * Δ ^ 2 / (4 * L ^ 2)))) by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hpow_i : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
        cases i with | zero => omega | succ n => simp [pow_succ']
      have hm_pos_real : (0 : ℝ) < (m_i : ℝ) := Nat.cast_pos.mpr hm_pos
      have hquot := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * lam ^ 2) (by positivity)
        (mul_le_mul_of_nonneg_right hm_le_real (sq_nonneg L))
      have hsimp : (2 * lam ^ 2) / (((2 : ℝ) ^ i * α) * L ^ 2) =
          ((2 ^ (i - 1) : ℕ) : ℝ) * (α * Δ ^ 2 / (4 * L ^ 2)) := by
        dsimp only [lam]; rw [Nat.cast_pow, Nat.cast_ofNat, hpow_i]; field_simp; ring
      rw [show -2 * lam ^ 2 / ((m_i : ℝ) * L ^ 2) = -((2 * lam ^ 2) / ((m_i : ℝ) * L ^ 2)) by ring,
        ← hsimp]; exact neg_le_neg hquot
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hx_quarter : x_i ≤ 1 / 4 := hx_i_le.trans <|
      (rpow_two_pow_le_pow hr0 (by linarith) hi1).trans <|
        (pow_le_pow_of_le_one hr0 (by linarith) hi1).trans ((pow_one r).le.trans hr)
    have hott := measureReal_exists_abs_sum_range_ge_le_ottaviani_hoeffding_of_length
      (Nat.succ_le_of_lt hm_pos) hind_U (fun j hj ↦ (hmeas j (hj.trans_le hm_le_M)).sub_const _) hL
      (fun j hj ↦ hU_bdd j (hj.trans_le hm_le_M)) (fun j hj ↦ hU_mean j (hj.trans_le hm_le_M))
      hlam hlam (by linarith)
    exact (measureReal_mono hsub_shell (measure_ne_top μ _)).trans <| hott.trans <|
      (two_mul_div_one_sub_two_mul_le_four_mul (Real.exp_nonneg _) hx_quarter).trans (by linarith)
  exact (measureReal_mono hcover (measure_ne_top μ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum hshell_le).trans <|
      sum_four_mul_pow_two_pow_le_sixteen_div_three_mul (Real.exp_nonneg _) hr K

/-- Dyadic-peeling tail bound specialized to $[-A, A]$-bounded mutually independent variables
($|Z_j| \le A$ almost surely, $A > 0$) with negative drift $\mathbb{E}[Z_j] \le -\Delta < 0$. -/
theorem dyadic_peeling_tail_bound_abs {Z : ℕ → Ω → ℝ} {M : ℕ}
    (hind : iIndepFun (fun i : Fin M ↦ Z i.1) μ) (hmeas : ∀ j < M, AEMeasurable (Z j) μ)
    {A Δ α : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (hα : 0 < α)
    (hbdd : ∀ j < M, ∀ᵐ ω ∂μ, |Z j ω| ≤ A) (hdrift : ∀ j < M, ∫ ω, Z j ω ∂μ ≤ -Δ)
    (hr : Real.exp (-α * Δ ^ 2 / (16 * A ^ 2)) ≤ 1 / 4) :
    μ.real {ω | ∃ k ≤ M, α ≤ (k : ℝ) ∧ 0 ≤ ∑ j ∈ Finset.range k, Z j ω} ≤
      (16 / 3 : ℝ) * Real.exp (-α * Δ ^ 2 / (16 * A ^ 2)) := by
  have h16 : 4 * (A - -A) ^ 2 = 16 * A ^ 2 := by ring
  have hbound := dyadic_peeling_tail_bound hind hmeas (a := -A) (b := A) (by linarith) hΔ hα
    (fun j hj ↦ by filter_upwards [hbdd j hj] with ω hω using abs_le.mp hω) hdrift (by rwa [h16])
  rwa [h16] at hbound

end DyadicPeeling

section TiltedMGF
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Single-factor tilted moment-generating function bound: if $Z : \Omega \to \mathbb{R}$ is
almost-everywhere measurable on a probability space with $|Z| \le A$ almost surely ($A > 0$) and
$\mathbb{E}[Z] \le -c < 0$, then $\int \exp((c / A^2) Z)\,d\mu \le \exp(-c^2 / (2 A^2))$. -/
theorem integral_exp_tilted_le_exp {Z : Ω → ℝ} (hmeas : AEMeasurable Z μ) {A c : ℝ} (hA : 0 < A)
    (hc : 0 < c) (hbdd : ∀ᵐ ω ∂μ, |Z ω| ≤ A) (hdrift : ∫ ω, Z ω ∂μ ≤ -c) :
    ∫ ω, Real.exp ((c / A ^ 2) * Z ω) ∂μ ≤ Real.exp (-c ^ 2 / (2 * A ^ 2)) := by
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas (a := -A) (b := A)
    (by filter_upwards [hbdd] with ω hω using abs_le.mp hω)
  let θ : ℝ := c / A ^ 2; have hθ_pos : 0 < θ := div_pos hc (sq_pos_of_pos hA)
  have hcoeff : (((‖A - -A‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = A ^ 2 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      show A - -A = 2 * A by ring, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * A)]; ring
  calc ∫ ω, Real.exp ((c / A ^ 2) * Z ω) ∂μ = mgf Z μ θ := by rfl
    _ = mgf (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) μ θ * Real.exp (θ * ∫ ω', Z ω' ∂μ) := by
        conv_lhs => rw [show Z = fun ω ↦ (Z ω - ∫ ω', Z ω' ∂μ) + ∫ ω', Z ω' ∂μ by ext ω; ring]
        exact mgf_add_const (∫ ω', Z ω' ∂μ)
    _ ≤ Real.exp ((((‖A - -A‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * θ ^ 2 / 2) * Real.exp (θ * (-c)) :=
        mul_le_mul (hsubG.mgf_le θ)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdrift hθ_pos.le))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-c ^ 2 / (2 * A ^ 2)) := by
        rw [hcoeff, ← Real.exp_add]; congr 1; dsimp only [θ]; field_simp; ring

end TiltedMGF

section VilleTiltedMaximal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma iIndepFun_cons_block {N K : ℕ} {F : Fin N → Ω → ℝ} (hF : ∀ a, Measurable (F a))
    (hind : iIndepFun F μ) (A : Finset (Fin N)) {g : (A → ℝ) → ℝ} (hg : Measurable g)
    (emb : Fin K ↪ Fin N) (hdisj_emb : ∀ j, emb j ∉ A) :
    iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ)
      (fun ω ↦ g (fun a : A ↦ F a.1 ω)) (fun j : Fin K ↦ F (emb j))) μ := by
  classical
  let F' : Fin (K + 1) → Ω → ℝ := Fin.cons (α := fun _ ↦ Ω → ℝ)
    (fun ω ↦ g (fun a : A ↦ F a.1 ω)) (fun j : Fin K ↦ F (emb j))
  have hind_tail : iIndepFun (fun j : Fin K ↦ F (emb j)) μ := hind.precomp emb.injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let T : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ j.succ ∈ S
  have hT_meas : ∀ j ∈ T, MeasurableSet (sets j.succ) := fun j hj ↦
    hsets j.succ (Finset.mem_filter.mp hj).2
  have hprod_erase :
      (∏ j ∈ T, μ (F (emb j) ⁻¹' sets j.succ)) = ∏ i ∈ S.erase 0, μ (F' i ⁻¹' sets i) := by
    refine Finset.prod_nbij Fin.succ
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun i hi ↦ ?_)
      (fun j _ ↦ by dsimp only [F']; rw [Fin.cons_succ])
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi; obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
  by_cases h0S : (0 : Fin (K + 1)) ∈ S
  · let B : Finset (Fin N) := T.map emb
    have hdisj : Disjoint A B := Finset.disjoint_right.mpr fun x hxB hxA ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hxB; exact hdisj_emb j hxA
    let hR : (B → ℝ) → (T → ℝ) := fun y t ↦ y ⟨emb t.1, Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩
    have hhR : Measurable hR := Measurable.of_eval fun t ↦
      measurable_pi_apply (⟨emb t.1, Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩ : B)
    have hind_LR := (hind.indepFun_finset A B hdisj hF).comp hg hhR
    let cylT : Set (T → ℝ) := Set.univ.pi fun t : T ↦ sets t.1.succ
    have hmul := hind_LR.measure_inter_preimage_eq_mul (sets 0) cylT (hsets 0 h0S)
      (MeasurableSet.univ_pi fun t ↦ hT_meas t.1 t.2)
    have hpreR : (hR ∘ fun ω (b : B) ↦ F b.1 ω) ⁻¹' cylT = ⋂ j ∈ T, F (emb j) ⁻¹' sets j.succ := by
      ext ω; simp only [Function.comp_apply, Set.mem_preimage, cylT, Set.mem_univ_pi,
        Subtype.forall, Set.mem_iInter, hR]
    have hinter : (⋂ i ∈ S, F' i ⁻¹' sets i) =
        (F' 0 ⁻¹' sets 0) ∩ (⋂ j ∈ T, F (emb j) ⁻¹' sets j.succ) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, T, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨h 0 h0S, fun j hjS ↦ by simpa [F'] using h j.succ hjS⟩, ?_⟩
      rintro ⟨h0, ht⟩ i; refine Fin.cases (fun _ ↦ h0) (fun j hjS ↦ ?_) i; simpa [F'] using ht j hjS
    have h0eq : F' 0 = (g ∘ fun ω (a : A) ↦ F a.1 ω) := rfl
    rw [hinter, h0eq, ← hpreR, hmul, ← h0eq, hpreR,
      hind_tail.measure_inter_preimage_eq_mul T hT_meas, hprod_erase]
    exact Finset.mul_prod_erase S (fun i ↦ μ (F' i ⁻¹' sets i)) h0S
  · have hinter : (⋂ i ∈ S, F' i ⁻¹' sets i) = ⋂ j ∈ T, F (emb j) ⁻¹' sets j.succ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun h j hjS ↦ by simpa [F'] using h j.succ hjS, fun h i hiS ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h0 ↦ h0S (h0 ▸ hiS)); simpa [F'] using h j hiS
    rw [hinter, hind_tail.measure_inter_preimage_eq_mul T hT_meas, hprod_erase,
      Finset.erase_eq_of_notMem h0S]

/-- Finite-horizon multiplicative Ville maximal inequality for products of independent nonnegative
random variables: if $W_0$ and $V_0, \dots, V_{K - 1}$ are measurable, nonnegative, integrable, and
mutually independent with $\mathbb{E}[V_j] \le 1$, then for all $\lambda > 0$,
$\lambda\,\mu_{\mathbb{R}}(\{\omega \mid \exists k \le K,\, \lambda \le W_0(\omega)
\prod_{j < k} V_j(\omega)\}) \le \int W_0\,d\mu$. -/
theorem mul_measureReal_exists_le_mul_prod_le_integral (K : ℕ) {W₀ : Ω → ℝ} {V : Fin K → Ω → ℝ}
    (hW₀_meas : Measurable W₀) (hV_meas : ∀ j, Measurable (V j))
    (hind : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) W₀ V) μ)
    (hW₀_nonneg : ∀ ω, 0 ≤ W₀ ω) (hW₀_int : Integrable W₀ μ)
    (hV_nonneg : ∀ j ω, 0 ≤ V j ω) (hV_int : ∀ j, Integrable (V j) μ)
    (hV_le : ∀ j, ∫ ω, V j ω ∂μ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    lam * μ.real {ω | ∃ k ≤ K, lam ≤ W₀ ω * ∏ j : Fin K with j.1 < k, V j ω} ≤ ∫ ω, W₀ ω ∂μ := by
  induction K generalizing W₀ with
  | zero =>
    rw [show {ω : Ω | ∃ k ≤ 0, lam ≤ W₀ ω * ∏ j : Fin 0 with j.1 < k, V j ω} =
        {ω : Ω | lam ≤ W₀ ω} by ext ω; simp]
    exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hW₀_nonneg) hW₀_int lam
  | succ K ih =>
    classical
    let φ : ℝ → ℝ → ℝ := fun w v ↦ if lam ≤ w then lam else w * v
    have hφ : Measurable φ.uncurry := Measurable.ite
      (measurableSet_le measurable_const measurable_fst) measurable_const
      (measurable_fst.mul measurable_snd)
    let W₀' : Ω → ℝ := fun ω ↦ φ (W₀ ω) (V 0 ω)
    have hW₀'_meas : Measurable W₀' := hφ.comp (hW₀_meas.prodMk (hV_meas 0))
    let A₀ : Finset (Fin (K + 2)) := {0, Fin.succ 0}
    let gL : (A₀ → ℝ) → ℝ :=
      φ.uncurry ∘ fun x ↦ (x ⟨0, by simp [A₀]⟩, x ⟨Fin.succ 0, by simp [A₀]⟩)
    have hgL : Measurable gL := hφ.comp ((measurable_pi_apply (⟨0, by simp [A₀]⟩ : A₀)).prodMk
      (measurable_pi_apply (⟨Fin.succ 0, by simp [A₀]⟩ : A₀)))
    have hind' : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) W₀' (Fin.tail V)) μ :=
      iIndepFun_cons_block (Fin.cases hW₀_meas hV_meas) hind A₀ (g := gL) hgL
        ⟨fun j : Fin K ↦ j.succ.succ, fun _ _ h ↦ Fin.succ_injective _ (Fin.succ_injective _ h)⟩
        fun j hj ↦ (Finset.mem_insert.mp hj).elim (Fin.succ_ne_zero j.succ)
          fun h1 ↦ Fin.succ_ne_zero j (Fin.succ_injective _ (Finset.mem_singleton.mp h1))
    have hW₀'_nonneg : ∀ ω, 0 ≤ W₀' ω := fun ω ↦ by
      dsimp only [W₀', φ]; split_ifs; exacts [hlam.le, mul_nonneg (hW₀_nonneg ω) (hV_nonneg 0 ω)]
    let f₁ : ℝ → ℝ := fun x ↦ if lam ≤ x then lam else 0
    let g : ℝ → ℝ := fun x ↦ if lam ≤ x then 0 else x
    have hf₁_int : Integrable (f₁ ∘ W₀) μ := hW₀_int.mono'
      ((Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).comp hW₀_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, f₁, Real.norm_eq_abs]
        split_ifs with h; exacts [(abs_of_pos hlam).trans_le h, by simp [hW₀_nonneg ω]])
    have hg_meas : Measurable g := Measurable.ite
      (measurableSet_le measurable_const measurable_id) measurable_const measurable_id
    have hgW_int : Integrable (g ∘ W₀) μ := hW₀_int.mono'
      (hg_meas.comp hW₀_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, g, Real.norm_eq_abs]
        split_ifs; exacts [by simp [hW₀_nonneg ω], (abs_of_nonneg (hW₀_nonneg ω)).le])
    have hind_gV0 : (g ∘ W₀) ⟂ᵢ[μ] V 0 :=
      (by simpa using hind.indepFun (Fin.succ_ne_zero 0).symm : W₀ ⟂ᵢ[μ] V 0).comp
        hg_meas measurable_id
    have hprod_int : Integrable (fun ω ↦ (g ∘ W₀) ω * V 0 ω) μ :=
      hind_gV0.integrable_mul hgW_int (hV_int 0)
    have hW₀'_eq : W₀' = fun ω ↦ (f₁ ∘ W₀) ω + (g ∘ W₀) ω * V 0 ω := by
      ext ω; simp only [W₀', φ, f₁, g, Function.comp_apply]; split_ifs <;> ring
    have hW₀'_int : Integrable W₀' μ := hW₀'_eq ▸ hf₁_int.add hprod_int
    have hint_le : ∫ ω, W₀' ω ∂μ ≤ ∫ ω, W₀ ω ∂μ := by
      have hmul_le : ∫ ω, (g ∘ W₀) ω * V 0 ω ∂μ ≤ ∫ ω, (g ∘ W₀) ω ∂μ := by
        rw [hind_gV0.integral_fun_mul_eq_mul_integral hgW_int.aestronglyMeasurable
          (hV_int 0).aestronglyMeasurable]
        refine mul_le_of_le_one_right (integral_nonneg fun ω ↦ ?_) (hV_le 0)
        simp only [Function.comp_apply, g]; split_ifs; exacts [le_rfl, hW₀_nonneg ω]
      have hfg_le : ∫ ω, ((f₁ ∘ W₀) ω + (g ∘ W₀) ω) ∂μ ≤ ∫ ω, W₀ ω ∂μ :=
        integral_mono (hf₁_int.add hgW_int) hW₀_int fun ω ↦ by
          simp only [Function.comp_apply, f₁, g]; split_ifs with h <;> linarith
      rw [hW₀'_eq, integral_add hf₁_int hprod_int]
      rw [integral_add hf₁_int hgW_int] at hfg_le; linarith
    rw [show {ω : Ω | ∃ k ≤ K + 1, lam ≤ W₀ ω * ∏ j : Fin (K + 1) with j.1 < k, V j ω} =
        {ω : Ω | ∃ k ≤ K, lam ≤ W₀' ω * ∏ j : Fin K with j.1 < k, Fin.tail V j ω} by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hsucc : ∀ l : ℕ, (∏ j : Fin (K + 1) with j.1 < l + 1, V j ω) =
          V 0 ω * ∏ j : Fin K with j.1 < l, Fin.tail V j ω := fun l ↦ by
        rw [show (Finset.univ.filter fun j : Fin (K + 1) ↦ j.1 < l + 1) =
            insert 0 ((Finset.univ.filter fun j : Fin K ↦ j.1 < l).map
              ⟨Fin.succ, Fin.succ_injective _⟩) by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map]
          refine Fin.cases (by simp) (fun j ↦ ?_) x
          simp only [Fin.val_succ, add_lt_add_iff_right, Fin.succ_ne_zero, false_or]
          exact ⟨fun hj ↦ ⟨j, hj, rfl⟩, fun ⟨j', hj', heq⟩ ↦ Fin.succ_injective _ heq ▸ hj'⟩,
          Finset.prod_insert (by simp), Finset.prod_map]; rfl
      by_cases hw : lam ≤ W₀ ω
      · exact ⟨fun _ ↦ ⟨0, Nat.zero_le K, by simp [W₀', φ, hw]⟩,
          fun _ ↦ ⟨0, Nat.zero_le (K + 1), by simpa using hw⟩⟩
      · refine ⟨?_, fun ⟨l, hl, hge⟩ ↦ ⟨l + 1, Nat.succ_le_succ hl, ?_⟩⟩
        · rintro ⟨_ | l, hk, hge⟩
          · simp only [not_lt_zero, Finset.filter_false, Finset.prod_empty, mul_one] at hge
            exact absurd hge hw
          · refine ⟨l, Nat.le_of_succ_le_succ hk, ?_⟩
            rw [hsucc l, ← mul_assoc] at hge; simpa [W₀', φ, hw] using hge
        · rw [hsucc l, ← mul_assoc]; simpa [W₀', φ, hw] using hge]
    exact (ih hW₀'_meas (fun j ↦ hV_meas j.succ) hind' hW₀'_nonneg hW₀'_int
      (fun j ↦ hV_nonneg j.succ) (fun j ↦ hV_int j.succ) (fun j ↦ hV_le j.succ)).trans hint_le

/-- Finite-horizon Ville maximal inequality for negative-drift bounded sums: if $Z_0, \dots,
Z_{M - 1}$ are almost-everywhere measurable and mutually independent with $|Z_i| \le A$ almost
surely ($A > 0$) and $\mathbb{E}[Z_i] \le -c < 0$ for every $i < M$, then for every
$m_0 \in \mathbb{N}$, $\mu_{\mathbb{R}}(\{\omega \mid \exists k \in \{m_0, \dots, M\},\,
0 \le \sum_{i < k} Z_i(\omega)\}) \le \exp(-m_0 c^2 / (2 A^2))$. -/
theorem measureReal_exists_sum_Icc_nonneg_le_exp {Z : ℕ → Ω → ℝ} {M : ℕ}
    (hind : iIndepFun (fun i : Fin M ↦ Z i.1) μ) (hmeas : ∀ i < M, AEMeasurable (Z i) μ)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hbdd : ∀ i < M, ∀ᵐ ω ∂μ, |Z i ω| ≤ A) (hdrift : ∀ i < M, ∫ ω, Z i ω ∂μ ≤ -c) (m₀ : ℕ) :
    μ.real {ω | ∃ k ∈ Finset.Icc m₀ M, 0 ≤ ∑ i ∈ Finset.range k, Z i ω} ≤
      Real.exp (-(m₀ : ℝ) * c ^ 2 / (2 * A ^ 2)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  classical
  by_cases hmM : m₀ ≤ M
  · let Z' : ℕ → Ω → ℝ := fun i ↦ if hi : i < M then (hmeas i hi).mk (Z i) else fun _ ↦ 0
    have hZ'_meas : ∀ i < M, Measurable (Z' i) := fun i hi ↦ by
      simpa only [Z', hi, ↓reduceDIte] using (hmeas i hi).measurable_mk
    have hZ'_ae : ∀ i < M, Z' i =ᵐ[μ] Z i := fun i hi ↦ by
      simpa only [Z', hi, ↓reduceDIte] using (hmeas i hi).ae_eq_mk.symm
    have hZ'_bdd : ∀ i < M, ∀ᵐ ω ∂μ, |Z' i ω| ≤ A := fun i hi ↦ by
      filter_upwards [hZ'_ae i hi, hbdd i hi] with ω hω hbi using hω.symm ▸ hbi
    have h_all : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range M, Z' i ω = Z i ω :=
      (Filter.eventually_all_finset (Finset.range M)).mpr fun i hi ↦
        hZ'_ae i (Finset.mem_range.mp hi)
    let K : ℕ := M - m₀; let θ : ℝ := c / A ^ 2; have hθ : 0 < θ := div_pos hc (sq_pos_of_pos hA)
    let E : ℕ → Ω → ℝ := fun i ω ↦ Real.exp (θ * Z' i ω)
    have hE_meas : ∀ i < M, Measurable (E i) := fun i hi ↦
      Real.measurable_exp.comp ((hZ'_meas i hi).const_mul θ)
    have hind_E : iIndepFun (fun i : Fin M ↦ E i.1) μ :=
      (hind.congr fun (i : Fin M) ↦ (hZ'_ae i.1 i.2).symm).comp (fun _ x ↦ Real.exp (θ * x))
        fun _ ↦ Real.measurable_exp.comp (measurable_const_mul θ)
    have hE_int_le : ∀ i < M, Integrable (E i) μ ∧
        ∫ ω, E i ω ∂μ ≤ Real.exp (-c ^ 2 / (2 * A ^ 2)) := fun i hi ↦
      ⟨ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := -A) (b := A)
        (hZ'_meas i hi).aemeasurable
        (by filter_upwards [hZ'_bdd i hi] with ω hω using abs_le.mp hω),
        integral_exp_tilted_le_exp (hZ'_meas i hi).aemeasurable hA hc (hZ'_bdd i hi)
          ((integral_congr_ae (hZ'_ae i hi)).trans_le (hdrift i hi))⟩
    let embL : Fin m₀ ↪ Fin M := ⟨Fin.castLE hmM, Fin.castLE_injective hmM⟩
    let Apre : Finset (Fin M) := Finset.univ.map embL
    let W₀ : Ω → ℝ := fun ω ↦ ∏ i : Fin m₀, E i.1 ω
    let V : Fin K → Ω → ℝ := fun j ↦ E (m₀ + j.1)
    have hind_WV : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) W₀ V) μ :=
      iIndepFun_cons_block (fun i ↦ hE_meas i.1 i.2) hind_E Apre
        (g := fun x : Apre → ℝ ↦
          ∏ i : Fin m₀, x ⟨embL i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
        (Finset.measurable_prod _ fun _ _ ↦ measurable_pi_apply _)
        ⟨fun j : Fin K ↦ ⟨m₀ + j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
        fun j hj ↦ by
          obtain ⟨i, _, hi_eq⟩ := Finset.mem_map.mp hj
          have hv : i.1 = m₀ + j.1 := congrArg Fin.val hi_eq; omega
    have hW₀_meas : Measurable W₀ :=
      Finset.measurable_prod _ fun i _ ↦ hE_meas i.1 (i.2.trans_le hmM)
    have hW₀_range : ∀ ω, W₀ ω = ∏ i ∈ Finset.range m₀, E i ω := fun ω ↦
      Fin.prod_univ_eq_prod_range (fun i ↦ E i ω) m₀
    have hW₀_int : Integrable W₀ μ := by
      rw [show W₀ = fun ω ↦ Real.exp (θ * ∑ i ∈ Finset.range m₀, Z' i ω) by
        ext ω; simp only [hW₀_range ω, E, Finset.mul_sum, Real.exp_sum]]
      refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := -(m₀ : ℝ) * A)
        (b := (m₀ : ℝ) * A) (Finset.measurable_sum _ fun i hi ↦
          hZ'_meas i ((Finset.mem_range.mp hi).trans_le hmM)).aemeasurable ?_
      filter_upwards [(Filter.eventually_all_finset (Finset.range m₀)).mpr fun i hi ↦
        hZ'_bdd i ((Finset.mem_range.mp hi).trans_le hmM)] with ω hω
      rw [Set.mem_Icc, neg_mul, ← abs_le]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hω).trans (by simp))
    have hW₀_int_le : ∫ ω, W₀ ω ∂μ ≤ Real.exp (-(m₀ : ℝ) * c ^ 2 / (2 * A ^ 2)) := by
      have hind_m₀ : iIndepFun (fun i : Fin m₀ ↦ E i.1) μ := hind_E.precomp embL.injective
      dsimp only [W₀]
      rw [hind_m₀.integral_fun_prod_eq_prod_integral fun i ↦
        (hE_meas i.1 (i.2.trans_le hmM)).aestronglyMeasurable]
      calc (∏ i : Fin m₀, ∫ ω, E i.1 ω ∂μ)
          ≤ ∏ _i : Fin m₀, Real.exp (-c ^ 2 / (2 * A ^ 2)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
              fun i _ ↦ (hE_int_le i.1 (i.2.trans_le hmM)).2
        _ = Real.exp (-(m₀ : ℝ) * c ^ 2 / (2 * A ^ 2)) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
    have hV_le : ∀ j : Fin K, ∫ ω, V j ω ∂μ ≤ 1 := fun j ↦
      (hE_int_le (m₀ + j.1) (by omega)).2.trans <|
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hville := mul_measureReal_exists_le_mul_prod_le_integral K hW₀_meas
      (fun j ↦ hE_meas (m₀ + j.1) (by omega)) hind_WV
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) hW₀_int
      (fun _ _ ↦ Real.exp_nonneg _) (fun j ↦ (hE_int_le (m₀ + j.1) (by omega)).1) hV_le zero_lt_one
    rw [one_mul] at hville
    have hset_congr :
        ({ω : Ω | ∃ k ∈ Finset.Icc m₀ M, 0 ≤ ∑ i ∈ Finset.range k, Z i ω} : Set Ω) =ᵐ[μ]
          {ω : Ω | ∃ l ≤ K, 1 ≤ W₀ ω * ∏ j : Fin K with j.1 < l, V j ω} := by
      filter_upwards [h_all] with ω hω
      simp only [Finset.mem_Icc]
      have hprod_l : ∀ l ≤ K, W₀ ω * (∏ j : Fin K with j.1 < l, V j ω) =
          Real.exp (θ * ∑ i ∈ Finset.range (m₀ + l), Z' i ω) := fun l hl ↦ by
        have htail : (∏ j : Fin K with j.1 < l, V j ω) = ∏ r ∈ Finset.range l, E (m₀ + r) ω :=
          Finset.prod_nbij (fun j : Fin K ↦ j.1)
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans_le hl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hW₀_range ω, htail]
        simp only [E, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add,
          Finset.sum_range_add]
      refine ⟨fun ⟨k, ⟨hkm₀, hkM⟩, hsum⟩ ↦ ⟨k - m₀, Nat.sub_le_sub_right hkM m₀, ?_⟩,
        fun ⟨l, hlK, hprod_ge⟩ ↦ ⟨m₀ + l, ⟨Nat.le_add_right m₀ l, by omega⟩, ?_⟩⟩
      · rw [hprod_l (k - m₀) (Nat.sub_le_sub_right hkM m₀), Nat.add_sub_of_le hkm₀,
          Finset.sum_congr rfl fun i hi ↦
            hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hkM)),
          Real.one_le_exp_iff]
        exact mul_nonneg hθ.le hsum
      · rw [hprod_l l hlK, Real.one_le_exp_iff] at hprod_ge
        have hsum_eq : (∑ i ∈ Finset.range (m₀ + l), Z' i ω) =
            ∑ i ∈ Finset.range (m₀ + l), Z i ω := Finset.sum_congr rfl fun i hi ↦
          hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega)))
        exact hsum_eq ▸ nonneg_of_mul_nonneg_right hprod_ge hθ
    rw [measureReal_congr hset_congr]; exact hville.trans hW₀_int_le
  · have hempty : {ω : Ω | ∃ k ∈ Finset.Icc m₀ M, 0 ≤ ∑ i ∈ Finset.range k, Z i ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hk, _⟩ ↦ by
        have := Finset.mem_Icc.mp hk; omega
    rw [hempty, measureReal_empty]; positivity

/-- Real-threshold corollary of `measureReal_exists_sum_Icc_nonneg_le_exp`: for any real threshold
$\alpha \in \mathbb{R}$, if $Z_0, \dots, Z_{M - 1}$ are almost-everywhere measurable and mutually
independent with $|Z_i| \le A$ almost surely ($A > 0$) and $\mathbb{E}[Z_i] \le -c < 0$, then
$\mu_{\mathbb{R}}(\{\omega \mid \exists k \le M,\, \alpha \le k \wedge
0 \le \sum_{i < k} Z_i(\omega)\}) \le \exp(-\alpha c^2 / (2 A^2))$. -/
theorem measureReal_exists_sum_range_nonneg_le_exp_of_le {Z : ℕ → Ω → ℝ} {M : ℕ}
    (hind : iIndepFun (fun i : Fin M ↦ Z i.1) μ) (hmeas : ∀ i < M, AEMeasurable (Z i) μ)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (α : ℝ)
    (hbdd : ∀ i < M, ∀ᵐ ω ∂μ, |Z i ω| ≤ A) (hdrift : ∀ i < M, ∫ ω, Z i ω ∂μ ≤ -c) :
    μ.real {ω | ∃ k ≤ M, α ≤ (k : ℝ) ∧ 0 ≤ ∑ i ∈ Finset.range k, Z i ω} ≤
      Real.exp (-α * c ^ 2 / (2 * A ^ 2)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let m₀ : ℕ := Nat.ceil α
  have hsub : {ω : Ω | ∃ k ≤ M, α ≤ (k : ℝ) ∧ 0 ≤ ∑ i ∈ Finset.range k, Z i ω} ⊆
      {ω : Ω | ∃ k ∈ Finset.Icc m₀ M, 0 ≤ ∑ i ∈ Finset.range k, Z i ω} :=
    fun _ ⟨k, hkM, hkα, hsum⟩ ↦ ⟨k, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hkα, hkM⟩, hsum⟩
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans <|
    (measureReal_exists_sum_Icc_nonneg_le_exp hind hmeas hA hc hbdd hdrift m₀).trans ?_
  apply Real.exp_le_exp.mpr
  have hmul :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil α) (by positivity : 0 ≤ c ^ 2 / (2 * A ^ 2))
  linarith [show -(m₀ : ℝ) * c ^ 2 / (2 * A ^ 2) = -((m₀ : ℝ) * (c ^ 2 / (2 * A ^ 2))) by ring,
    show -α * c ^ 2 / (2 * A ^ 2) = -(α * (c ^ 2 / (2 * A ^ 2))) by ring]

end VilleTiltedMaximal

end Papers.arxiv_2201_11678
