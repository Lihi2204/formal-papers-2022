module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Papers.arxiv_2208_02891.JacobiProjectionAPI
import Papers.arxiv_2208_02891.JacobiSobolevDecay
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weighted `L²` Projection Quality Estimate and Remark 3 (`arXiv:2208.02891`)

This module formalizes the weighted `L²(I^d, w_α)` approximation estimate of Theorem 3
(`\label{th:quality}`, lines 1288–1301) and Remark 3 (lines 1424–1428) of
`arXiv:2208.02891` under standard Lean axioms.

Because `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` can fail for sub-orders `v ⊊ u`, we apply the
orthogonal projection contraction `weightedL2NormComplex_jacobiProj_le` to `f - T_m f`, bound the
truncation error by `weightedL2NormComplex_sub_torusAnovaTruncFun_le`, and bound the
`T_m f - \Pi_{N,m}(T_m f)` tail via `norm_jacobiCoeff_le_prod_rpow` and a shifted `p`-series
estimate over multi-index fibers `(supp k, ‖k‖_∞)`.

## Main declarations

* `Papers.arxiv_2208_02891.memWeightedSobolev_torusAnovaTruncFun`,
  `sobolevNorm_torusAnovaTruncFun_le`, `memWeightedSobolev_sub_torusAnovaTruncFun`,
  `sobolevNorm_sub_torusAnovaTruncFun_le`, `tsum_rpow_neg_shift_le`: Sobolev ANOVA truncation
  contractions and shifted `p`-series bound.
* `Papers.arxiv_2208_02891.weightedL2NormComplex_sub_jacobiProj_le`,
  `weightedL2Norm_sub_jacobiProjReal_le`: weighted `L²` bound of Theorem 3.
* `Papers.arxiv_2208_02891.weightedL2NormComplex_sub_jacobiProj_diag_le`,
  `weightedL2NormComplex_sub_jacobiProj_of_dom_le`,
  `weightedL2NormComplex_sub_jacobiProj_remark3`, `remark3_hypothesis_nonvacuous`:
  Remark 3 (`3^d` form) bounds under the `m = d` diagonal case, the relaxed dominance condition
  `2^{-(s + d/2)(m + 1)} ≤ (m / (N + 1))^{s + d/2 - m}`, the paper's literal Remark 3 condition
  `3^d (m / (N + 1))^{m - d/2 - s} < 2^{(s + d/2)(m + 1)}` (which strictly strengthens the
  dominance condition), and a joint non-vacuity witness on `UnitAddTorus (Fin 2)`.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1288–1381, 1424–1428):
  `\label{th:quality}`, and Remark 3.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat
open MeasureTheory

noncomputable section

/-! ### 1. Shared Embedding, Truncation Sobolev Contractions, and Shifted `p`-Series -/

/-- Continuity of `torusEmbed d : (Fin d → ℝ) → UnitAddTorus (Fin d)`. -/
theorem continuous_torusEmbed (d : ℕ) : Continuous (torusEmbed d) := by
  rw [show torusEmbed d = fun x i ↦ (x i : UnitAddCircle) from
    funext fun x ↦ funext (torusEmbed_apply d x)]
  fun_prop

/-- Preservation of `MemWeightedSobolev` under `torusAnovaTruncFun`. -/
theorem memWeightedSobolev_torusAnovaTruncFun {d m : ℕ} {r : ℝ}
    {f : UnitAddTorus (Fin d) → ℂ}
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d r f) :
    MemWeightedSobolev d r (torusAnovaTruncFun d m f) := by
  rw [memWeightedSobolev_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun p ↦ ?_
  rw [torusFourierCoeff_torusAnovaTruncFun hf_sum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Contraction `sobolevNorm d r (torusAnovaTruncFun d m f) ≤ sobolevNorm d r f`. -/
theorem sobolevNorm_torusAnovaTruncFun_le {d m : ℕ} {r : ℝ}
    {f : UnitAddTorus (Fin d) → ℂ}
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d r f) :
    sobolevNorm d r (torusAnovaTruncFun d m f) ≤ sobolevNorm d r f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [sobolevNormSq_def, sobolevNormSq_def]
  have hf_tr := (memWeightedSobolev_iff d r (torusAnovaTruncFun d m f)).mp
    (memWeightedSobolev_torusAnovaTruncFun hf_sum hf)
  refine hf_tr.tsum_le_tsum (fun p ↦ ?_) ((memWeightedSobolev_iff d r f).mp hf)
  rw [torusFourierCoeff_torusAnovaTruncFun hf_sum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Preservation of `MemWeightedSobolev` under the ANOVA remainder `f - T_m f`. -/
theorem memWeightedSobolev_sub_torusAnovaTruncFun {d m : ℕ} {r : ℝ}
    {f : UnitAddTorus (Fin d) → ℂ} (hf_int : Integrable f volume)
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d r f) :
    MemWeightedSobolev d r (fun z ↦ f z - torusAnovaTruncFun d m f z) := by
  rw [memWeightedSobolev_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun p ↦ ?_
  rw [torusFourierCoeff_sub_torusAnovaTruncFun hf_int hf_sum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Contraction `sobolevNorm d r (f - T_m f) ≤ sobolevNorm d r f`. -/
theorem sobolevNorm_sub_torusAnovaTruncFun_le {d m : ℕ} {r : ℝ}
    {f : UnitAddTorus (Fin d) → ℂ} (hf_int : Integrable f volume)
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d r f) :
    sobolevNorm d r (fun z ↦ f z - torusAnovaTruncFun d m f z) ≤ sobolevNorm d r f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [sobolevNormSq_def, sobolevNormSq_def]
  have hf_sub := (memWeightedSobolev_iff d r (fun z ↦ f z - torusAnovaTruncFun d m f z)).mp
    (memWeightedSobolev_sub_torusAnovaTruncFun hf_int hf_sum hf)
  refine hf_sub.tsum_le_tsum (fun p ↦ ?_) ((memWeightedSobolev_iff d r f).mp hf)
  rw [torusFourierCoeff_sub_torusAnovaTruncFun hf_int hf_sum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Telescoping mean-value upper bound for a shifted `p`-series with exponent `q > 1`. -/
theorem tsum_rpow_neg_shift_le {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : 1 ≤ L) :
    Summable (fun n : ℕ ↦ ((L + n : ℕ) : ℝ) ^ (-q)) ∧
      ∑' n : ℕ, ((L + n : ℕ) : ℝ) ^ (-q) ≤ (L : ℝ) ^ (-q) + (L : ℝ) ^ (-(q - 1)) / (q - 1) := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ (-(q - 1))) / (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-q) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn F (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.div_const ?_ _
      refine ContinuousOn.neg ?_
      exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt F (t ^ (-q)) t := by
      intro t ht
      have ht_pos : 0 < t := hk_pos.trans ht.1
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ (-(q - 1)))
          (-(q - 1) * t ^ (-(q - 1) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      have hd1 := hd0.neg.div_const (q - 1)
      have heq : -(-(q - 1) * t ^ (-(q - 1) - 1)) / (q - 1) = t ^ (-q) := by
        rw [show -(q - 1) - 1 = -q by ring]
        field_simp [hq1.ne']
      simpa only [F, Pi.neg_apply, heq] using hd1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ t ^ (-q)) hk1_lt hcont hderiv
    have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    have hc_pos : 0 < c := hk_pos.trans hc_mem.1
    have hcomp : ((k + 1 : ℕ) : ℝ) ^ (-q) ≤ c ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
    rw [hc_eq, hden, div_one] at hcomp
    exact hcomp
  have hrange : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), ((L + n : ℕ) : ℝ) ^ (-q) ≤
      (L : ℝ) ^ (-q) + (L : ℝ) ^ (-(q - 1)) / (q - 1) := by
    intro M
    rw [Finset.sum_range_succ']
    have htail : ∑ n ∈ Finset.range M, ((L + (n + 1) : ℕ) : ℝ) ^ (-q) ≤
        (L : ℝ) ^ (-(q - 1)) / (q - 1) := by
      have hterm : ∑ n ∈ Finset.range M, ((L + (n + 1) : ℕ) : ℝ) ^ (-q) ≤
          ∑ n ∈ Finset.range M, (F ((L + (n + 1) : ℕ) : ℝ) - F ((L + n : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have h1 := hstep (L + n) (by omega)
        simpa only [Nat.add_assoc] using h1
      have htel := Finset.sum_range_sub (fun n : ℕ ↦ F ((L + n : ℕ) : ℝ)) M
      have hF_nonpos : F ((L + M : ℕ) : ℝ) ≤ 0 := by
        dsimp [F]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hq1.le
      have heq_f : -F ((L + 0 : ℕ) : ℝ) = (L : ℝ) ^ (-(q - 1)) / (q - 1) := by
        dsimp [F]; simp [neg_div]
      linarith
    simp only [Nat.add_zero]
    linarith
  have hfin : ∀ S : Finset ℕ, ∑ n ∈ S, ((L + n : ℕ) : ℝ) ^ (-q) ≤
      (L : ℝ) ^ (-q) + (L : ℝ) ^ (-(q - 1)) / (q - 1) := fun S ↦ by
    let M : ℕ := S.sup id
    have hsub : S ⊆ Finset.range (M + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (hrange M)
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin⟩

/-! ### 2. Combinatorial Multi-Index Fiber Bound and Weighted `L²` Theorem 3 -/

section QualityL2Proof

private def fiberUL (d : ℕ) (u : Finset (Fin d)) (l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (l + 1)).filter
    fun k ↦ Function.coeffSupp k = u ∧ kInfNorm k = l

private lemma mem_fiberUL_iff {d l : ℕ} {u : Finset (Fin d)} {k : Fin d → ℕ} :
    k ∈ fiberUL d u l ↔ Function.coeffSupp k = u ∧ kInfNorm k = l := by
  unfold fiberUL
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hk i
  exact Nat.lt_succ_of_le ((apply_le_kInfNorm k i).trans_eq hk.2)

private lemma card_fiberUL_le {d l : ℕ} (hl : 1 ≤ l) {u : Finset (Fin d)} (hu : 1 ≤ u.card) :
    (fiberUL d u l).card ≤ u.card * l ^ (u.card - 1) := by
  have hd : 1 ≤ d := by
    have hle : u.card ≤ d := by simpa only [Fintype.card_fin] using Finset.card_le_univ u
    exact hu.trans hle
  have hcov : fiberUL d u l ⊆ u.biUnion fun i₀ ↦ (fiberUL d u l).filter fun k ↦ k i₀ = l := by
    intro k hk
    rw [Finset.mem_biUnion]
    obtain ⟨i₀, hi₀⟩ := exists_eq_kInfNorm hd k
    have hmem := mem_fiberUL_iff.mp hk
    have hki₀ : k i₀ = l := hi₀.trans hmem.2
    have hi₀_u : i₀ ∈ u := by
      rw [← hmem.1, Function.mem_coeffSupp_iff]; omega
    exact ⟨i₀, hi₀_u, Finset.mem_filter.mpr ⟨hk, hki₀⟩⟩
  have hsingle : ∀ i₀ ∈ u, ((fiberUL d u l).filter fun k ↦ k i₀ = l).card ≤ l ^ (u.card - 1) := by
    intro i₀ hi₀
    let embed : (Fin d → ℕ) → (↥(u.erase i₀) → Fin l) := fun k i ↦
      ⟨min (k i.1 - 1) (l - 1), by omega⟩
    have hinj : Set.InjOn embed ↑((fiberUL d u l).filter fun k ↦ k i₀ = l) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      have h1 := mem_fiberUL_iff.mp hk₁.1
      have h2 := mem_fiberUL_iff.mp hk₂.1
      ext i
      by_cases hi : i = i₀
      · rw [hi, hk₁.2, hk₂.2]
      · by_cases hiu : i ∈ u
        · have hi_er : i ∈ u.erase i₀ := Finset.mem_erase.mpr ⟨hi, hiu⟩
          have hem := congrArg (fun f ↦ (f ⟨i, hi_er⟩).1) heq
          dsimp [embed] at hem
          have hk1_pos : 1 ≤ k₁ i := by
            have := (Function.mem_coeffSupp_iff k₁ i).mp (h1.1.symm ▸ hiu); omega
          have hk2_pos : 1 ≤ k₂ i := by
            have := (Function.mem_coeffSupp_iff k₂ i).mp (h2.1.symm ▸ hiu); omega
          have hk1_le : k₁ i ≤ l := (apply_le_kInfNorm k₁ i).trans_eq h1.2
          have hk2_le : k₂ i ≤ l := (apply_le_kInfNorm k₂ i).trans_eq h2.2
          omega
        · have hk1_0 : k₁ i = 0 := by
            by_contra hne; exact hiu (h1.1 ▸ (Function.mem_coeffSupp_iff k₁ i).mpr hne)
          have hk2_0 : k₂ i = 0 := by
            by_contra hne; exact hiu (h2.1 ▸ (Function.mem_coeffSupp_iff k₂ i).mpr hne)
          rw [hk1_0, hk2_0]
    have hle := Finset.card_le_card_of_injOn embed
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    refine hle.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem hi₀]
  calc (fiberUL d u l).card
      ≤ (u.biUnion fun i₀ ↦ (fiberUL d u l).filter fun k ↦ k i₀ = l).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i₀ ∈ u, ((fiberUL d u l).filter fun k ↦ k i₀ = l).card := Finset.card_biUnion_le
    _ ≤ ∑ _i₀ ∈ u, l ^ (u.card - 1) := Finset.sum_le_sum hsingle
    _ = u.card * l ^ (u.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith

private lemma sum_rpow_kInfNorm_tail_le {d m N : ℕ} (hm : 1 ≤ m) (_hmd : m ≤ d) (hmN : m ≤ N)
    {r : ℝ} (hr : (m : ℝ) + 1 < r) :
    Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧
        (Function.coeffSupp k).card ≤ m} ↦ (kInfNorm k.1 : ℝ) ^ (-r)) ∧
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧
          (Function.coeffSupp k).card ≤ m}, (kInfNorm k.1 : ℝ) ^ (-r) ≤
        ((r + 1) * (m : ℝ) / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
          ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
  classical
  let Um : Finset (Finset (Fin d)) := Finset.univ.filter fun u ↦ 1 ≤ u.card ∧ u.card ≤ m
  let L0 : ℕ → ℕ := fun j ↦ (N + j) / j
  have hL0_ge2 : ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 ≤ L0 j := fun j hj hjm ↦ by
    dsimp [L0]
    have hdiv := Nat.lt_div_mul_add (a := N + j) (b := j) (by omega)
    have hle : N + 1 ≤ j * ((N + j) / j) := by rw [mul_comm]; omega
    have hjN : j ≤ N := hjm.trans hmN
    by_contra hlt
    have h1 : (N + j) / j ≤ 1 := by omega
    have h2 : j * ((N + j) / j) ≤ j * 1 := Nat.mul_le_mul_left j h1
    omega
  have hL0_real : ∀ j : ℕ, 1 ≤ j → ((N : ℝ) + 1) / (j : ℝ) ≤ (L0 j : ℝ) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    rw [div_le_iff₀ hj_pos]
    have hdiv := Nat.lt_div_mul_add (a := N + j) (b := j) (by omega)
    have hnat : N + 1 ≤ (N + j) / j * j := by nlinarith
    exact_mod_cast hnat
  have hbound : ∀ (j : ℕ), 1 ≤ j → j ≤ m →
      Summable (fun n : ℕ ↦ ((L0 j + n : ℕ) : ℝ) ^ (-(r - (j : ℝ) + 1))) ∧
      (j : ℝ) * ∑' n : ℕ, ((L0 j + n : ℕ) : ℝ) ^ (-(r - (j : ℝ) + 1)) ≤
        ((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
    intro j hj hjm
    have hq : 1 < r - (j : ℝ) + 1 := by
      have hjm_r : (j : ℝ) ≤ m := by exact_mod_cast hjm
      linarith
    have hL2 := hL0_ge2 j hj hjm
    have hL1 : 1 ≤ L0 j := by omega
    have hs := tsum_rpow_neg_shift_le hq hL1
    refine ⟨hs.1, ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj_le_m : (j : ℝ) ≤ m := by exact_mod_cast hjm
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hL_ge2 : (2 : ℝ) ≤ (L0 j : ℝ) := by exact_mod_cast hL2
    have hL_pos : (0 : ℝ) < (L0 j : ℝ) := by linarith
    have hq1_eq : (r - (j : ℝ) + 1) - 1 = r - (j : ℝ) := by ring
    have hrj_pos : 0 < r - (j : ℝ) := by linarith
    have hrm_pos : 0 < r - (m : ℝ) := by linarith
    have hrm_le_rj : r - (m : ℝ) ≤ r - (j : ℝ) := by linarith
    have hfirst_le : (L0 j : ℝ) ^ (-(r - (j : ℝ) + 1)) ≤ (L0 j : ℝ) ^ (-(r - (j : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsum_le : ∑' n : ℕ, ((L0 j + n : ℕ) : ℝ) ^ (-(r - (j : ℝ) + 1)) ≤
        (1 + (r - (j : ℝ))⁻¹) * (L0 j : ℝ) ^ (-(r - (j : ℝ))) := by
      have h1 := hs.2
      rw [hq1_eq] at h1
      calc ∑' n : ℕ, ((L0 j + n : ℕ) : ℝ) ^ (-(r - (j : ℝ) + 1))
          ≤ (L0 j : ℝ) ^ (-(r - (j : ℝ) + 1)) +
              (L0 j : ℝ) ^ (-(r - (j : ℝ))) / (r - (j : ℝ)) := h1
        _ ≤ (L0 j : ℝ) ^ (-(r - (j : ℝ))) +
              (L0 j : ℝ) ^ (-(r - (j : ℝ))) / (r - (j : ℝ)) := by gcongr
        _ = (1 + (r - (j : ℝ))⁻¹) * (L0 j : ℝ) ^ (-(r - (j : ℝ))) := by
              rw [div_eq_mul_inv]; ring
    have hL_pow : (L0 j : ℝ) ^ (-(r - (j : ℝ))) ≤
        ((j : ℝ) / ((N : ℝ) + 1)) ^ (r - (j : ℝ)) := by
      have hratio : ((N : ℝ) + 1) / (j : ℝ) ≤ (L0 j : ℝ) := hL0_real j hj
      have hr1 : (L0 j : ℝ) ^ (-(r - (j : ℝ))) ≤
          (((N : ℝ) + 1) / (j : ℝ)) ^ (-(r - (j : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hN_pos hj_pos) hratio (by linarith)
      have hinv : (((N : ℝ) + 1) / (j : ℝ)) ^ (-(r - (j : ℝ))) =
          ((j : ℝ) / ((N : ℝ) + 1)) ^ (r - (j : ℝ)) := by
        rw [Real.rpow_neg (div_nonneg hN_pos.le hj_pos.le),
          ← Real.inv_rpow (div_nonneg hN_pos.le hj_pos.le), inv_div]
      exact hr1.trans_eq hinv
    have hbase_le : (j : ℝ) / ((N : ℝ) + 1) ≤ (m : ℝ) / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_right hj_le_m hN_pos.le
    have hbase_le1 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN_pos]
      have : (m : ℝ) ≤ N := by exact_mod_cast hmN
      linarith
    have hpow_le : ((j : ℝ) / ((N : ℝ) + 1)) ^ (r - (j : ℝ)) ≤
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
      calc ((j : ℝ) / ((N : ℝ) + 1)) ^ (r - (j : ℝ))
          ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - (j : ℝ)) :=
            Real.rpow_le_rpow (div_nonneg hj_pos.le hN_pos.le) hbase_le hrj_pos.le
        _ ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos hj_pos hN_pos |>.trans_le hbase_le)
              hbase_le1 hrm_le_rj
    have hcoef_le : (1 + (r - (j : ℝ))⁻¹) ≤ (r + 1) / (r - m) := by
      have hinv_le : (r - (j : ℝ))⁻¹ ≤ (r - m)⁻¹ := inv_anti₀ hrm_pos hrm_le_rj
      have h1_le : 1 ≤ r / (r - m) := (one_le_div hrm_pos).mpr (by linarith)
      calc 1 + (r - (j : ℝ))⁻¹ ≤ 1 + (r - m)⁻¹ := by linarith
        _ ≤ r / (r - m) + (r - m)⁻¹ := by linarith
        _ = (r + 1) / (r - m) := by rw [div_eq_mul_inv]; ring
    have hL_pow_nn : 0 ≤ (L0 j : ℝ) ^ (-(r - (j : ℝ))) := Real.rpow_nonneg hL_pos.le _
    have hcoef_nn : 0 ≤ (r + 1) / (r - m) := div_nonneg (by linarith) hrm_pos.le
    calc (j : ℝ) * ∑' n : ℕ, ((L0 j + n : ℕ) : ℝ) ^ (-(r - (j : ℝ) + 1))
        ≤ (j : ℝ) * ((1 + (r - (j : ℝ))⁻¹) * (L0 j : ℝ) ^ (-(r - (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_le hj_pos.le
      _ ≤ (m : ℝ) * ((r + 1) / (r - m) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
          exact mul_le_mul hj_le_m
            (mul_le_mul hcoef_le (hL_pow.trans hpow_le) hL_pow_nn hcoef_nn)
            (mul_nonneg (by positivity) hL_pow_nn) (Nat.cast_nonneg m)
      _ = ((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by ring
  let B : ℝ := ((r + 1) * (m : ℝ) / (r - m)) *
    (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)
  have hfin : ∀ S : Finset {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧
      (Function.coeffSupp k).card ≤ m},
      ∑ k ∈ S, (kInfNorm k.1 : ℝ) ^ (-r) ≤ B := by
    intro S
    let S₀ : Finset (Fin d → ℕ) := S.image Subtype.val
    have hS_eq : ∑ k ∈ S, (kInfNorm k.1 : ℝ) ^ (-r) = ∑ k ∈ S₀, (kInfNorm k : ℝ) ^ (-r) := by
      dsimp [S₀]; rw [Finset.sum_image]
      intro a _ b _ h; exact Subtype.ext h
    let Lmax : ℕ := S₀.sup kInfNorm
    have hcov : S₀ ⊆ Um.biUnion fun u ↦
        (Finset.Icc (L0 u.card) Lmax).biUnion fun l ↦ fiberUL d u l := by
      intro k hk
      obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hk
      have hk_not := k'.2.1
      have hk_card := k'.2.2
      rw [mem_KNmdFinset_iff] at hk_not
      have hk_sum : N + 1 ≤ ∑ i : Fin d, k'.1 i := by
        by_contra hlt
        exact hk_not ⟨hk_card, by omega⟩
      have hk_supp_ne : (Function.coeffSupp k'.1).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Function.coeffSupp_eq_empty_iff] at hne
        have h0 : ∑ i : Fin d, k'.1 i = 0 := by simp [hne]
        omega
      have hu_mem : Function.coeffSupp k'.1 ∈ Um := by
        simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pos.mpr hk_supp_ne, hk_card⟩
      have hL0_le : L0 (Function.coeffSupp k'.1).card ≤ kInfNorm k'.1 := by
        have hsum_u : ∑ i : Fin d, k'.1 i = ∑ i ∈ Function.coeffSupp k'.1, k'.1 i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          by_contra hne
          exact hi ((Function.mem_coeffSupp_iff k'.1 i).mpr hne)
        have hsum_le : ∑ i ∈ Function.coeffSupp k'.1, k'.1 i ≤
            (Function.coeffSupp k'.1).card * kInfNorm k'.1 := by
          calc ∑ i ∈ Function.coeffSupp k'.1, k'.1 i
              ≤ ∑ _i ∈ Function.coeffSupp k'.1, kInfNorm k'.1 :=
                Finset.sum_le_sum fun i _ ↦ apply_le_kInfNorm k'.1 i
            _ = (Function.coeffSupp k'.1).card * kInfNorm k'.1 := by
                rw [Finset.sum_const, smul_eq_mul]
        have hj : 1 ≤ (Function.coeffSupp k'.1).card := Finset.card_pos.mpr hk_supp_ne
        have hlt : N + (Function.coeffSupp k'.1).card <
            (kInfNorm k'.1).succ * (Function.coeffSupp k'.1).card := by
          rw [Nat.succ_mul, mul_comm (kInfNorm k'.1)]; omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hj).mpr hlt)
      have hLmax_le : kInfNorm k'.1 ≤ Lmax := Finset.le_sup (f := kInfNorm) hk
      rw [Finset.mem_biUnion]
      refine ⟨Function.coeffSupp k'.1, hu_mem, Finset.mem_biUnion.mpr
        ⟨kInfNorm k'.1, Finset.mem_Icc.mpr ⟨hL0_le, hLmax_le⟩,
          mem_fiberUL_iff.mpr ⟨rfl, rfl⟩⟩⟩
    have hsum1 : ∑ k ∈ S₀, (kInfNorm k : ℝ) ^ (-r) ≤
        ∑ u ∈ Um, ∑ l ∈ Finset.Icc (L0 u.card) Lmax, ∑ k ∈ fiberUL d u l,
          (kInfNorm k : ℝ) ^ (-r) := by
      calc ∑ k ∈ S₀, (kInfNorm k : ℝ) ^ (-r)
          ≤ ∑ k ∈ Um.biUnion (fun u ↦ (Finset.Icc (L0 u.card) Lmax).biUnion fun l ↦
              fiberUL d u l), (kInfNorm k : ℝ) ^ (-r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
        _ ≤ ∑ u ∈ Um, ∑ k ∈ (Finset.Icc (L0 u.card) Lmax).biUnion (fun l ↦ fiberUL d u l),
              (kInfNorm k : ℝ) ^ (-r) := sum_biUnion_le_sum Um _ fun _ ↦ by positivity
        _ ≤ ∑ u ∈ Um, ∑ l ∈ Finset.Icc (L0 u.card) Lmax, ∑ k ∈ fiberUL d u l,
              (kInfNorm k : ℝ) ^ (-r) :=
            Finset.sum_le_sum fun u _ ↦
              sum_biUnion_le_sum (Finset.Icc (L0 u.card) Lmax) (fiberUL d u) fun _ ↦ by positivity
    have hsum_u : ∀ u ∈ Um,
        ∑ l ∈ Finset.Icc (L0 u.card) Lmax, ∑ k ∈ fiberUL d u l, (kInfNorm k : ℝ) ^ (-r) ≤
          ((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
      intro u hu
      simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hs_u, hbd_u⟩ := hbound u.card hu.1 hu.2
      have hterm_l : ∀ l ∈ Finset.Icc (L0 u.card) Lmax,
          ∑ k ∈ fiberUL d u l, (kInfNorm k : ℝ) ^ (-r) ≤
            (u.card : ℝ) * (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := by
        intro l hl
        have hl1 : 1 ≤ l := (by
          have := hL0_ge2 u.card hu.1 hu.2
          have := (Finset.mem_Icc.mp hl).1
          omega)
        have hconst : ∑ k ∈ fiberUL d u l, (kInfNorm k : ℝ) ^ (-r) =
            ((fiberUL d u l).card : ℝ) * (l : ℝ) ^ (-r) := by
          have heq : ∀ k ∈ fiberUL d u l, (kInfNorm k : ℝ) ^ (-r) = (l : ℝ) ^ (-r) :=
            fun k hk ↦ by rw [(mem_fiberUL_iff.mp hk).2]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hcard_r : ((fiberUL d u l).card : ℝ) ≤ (u.card : ℝ) * (l : ℝ) ^ (u.card - 1) := by
          exact_mod_cast card_fiberUL_le hl1 hu.1
        have hpow_eq : (l : ℝ) ^ (u.card - 1) * (l : ℝ) ^ (-r) =
            (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := by
          have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
          rw [← Real.rpow_natCast (l : ℝ) (u.card - 1), ← Real.rpow_add hl_pos]
          congr 1
          have h1 : ((u.card - 1 : ℕ) : ℝ) = (u.card : ℝ) - 1 := by
            rw [Nat.cast_sub hu.1, Nat.cast_one]
          rw [h1]; ring
        calc ((fiberUL d u l).card : ℝ) * (l : ℝ) ^ (-r)
            ≤ ((u.card : ℝ) * (l : ℝ) ^ (u.card - 1)) * (l : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
          _ = (u.card : ℝ) * ((l : ℝ) ^ (u.card - 1) * (l : ℝ) ^ (-r)) := by ring
          _ = (u.card : ℝ) * (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := by rw [hpow_eq]
      have hIcc_le : ∑ l ∈ Finset.Icc (L0 u.card) Lmax, (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) ≤
          ∑' n : ℕ, ((L0 u.card + n : ℕ) : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := by
        let K : Finset ℕ := (Finset.Icc (L0 u.card) Lmax).image fun l ↦ l - L0 u.card
        have hinj : ∀ l ∈ Finset.Icc (L0 u.card) Lmax,
            ((L0 u.card + (l - L0 u.card) : ℕ) : ℝ) ^ (-(r - (u.card : ℝ) + 1)) =
              (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := fun l hl ↦ by
          have := (Finset.mem_Icc.mp hl).1
          rw [Nat.add_sub_cancel' this]
        have hsum_K : ∑ l ∈ Finset.Icc (L0 u.card) Lmax, (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) =
            ∑ n ∈ K, ((L0 u.card + n : ℕ) : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := by
          dsimp [K]
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun l hl ↦ (hinj l hl).symm
          · intro a ha b hb hab
            dsimp only at hab
            have ha1 := (Finset.mem_Icc.mp ha).1
            have hb1 := (Finset.mem_Icc.mp hb).1
            omega
        rw [hsum_K]
        exact hs_u.sum_le_tsum K fun _ _ ↦ by positivity
      calc ∑ l ∈ Finset.Icc (L0 u.card) Lmax, ∑ k ∈ fiberUL d u l, (kInfNorm k : ℝ) ^ (-r)
          ≤ ∑ l ∈ Finset.Icc (L0 u.card) Lmax,
              (u.card : ℝ) * (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) :=
            Finset.sum_le_sum hterm_l
        _ = (u.card : ℝ) * ∑ l ∈ Finset.Icc (L0 u.card) Lmax,
              (l : ℝ) ^ (-(r - (u.card : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (u.card : ℝ) * ∑' n : ℕ, ((L0 u.card + n : ℕ) : ℝ) ^ (-(r - (u.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hIcc_le (Nat.cast_nonneg _)
        _ ≤ ((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := hbd_u
    have hUm_card : (Um.card : ℝ) ≤ (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d := by
      have hcard_le : Um.card ≤ 2 ^ d := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin d)))
          fun u ↦ 1 ≤ u.card ∧ u.card ≤ m
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
        exact h1
      have h2pow : ((2 ^ d : ℕ) : ℝ) ≤ (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d := by
        rw [Nat.cast_pow, Nat.cast_two]
        have hdiv_nn : (0 : ℝ) ≤ (m : ℝ) / ((N : ℝ) + 1) := by positivity
        exact pow_le_pow_left₀ (by norm_num) (by linarith) d
      exact (Nat.cast_le.mpr hcard_le).trans h2pow
    have htot := hsum1.trans (Finset.sum_le_sum hsum_u)
    rw [Finset.sum_const, nsmul_eq_mul] at htot
    have hrm_pos' : 0 < r - m := by linarith
    have htail_nn : 0 ≤ ((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg m)) hrm_pos'.le)
        (by positivity)
    calc ∑ k ∈ S, (kInfNorm k.1 : ℝ) ^ (-r)
        = ∑ k ∈ S₀, (kInfNorm k : ℝ) ^ (-r) := hS_eq
      _ ≤ (Um.card : ℝ) * (((r + 1) * (m : ℝ) / (r - m)) *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := htot
      _ ≤ (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            (((r + 1) * (m : ℝ) / (r - m)) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) :=
          mul_le_mul_of_nonneg_right hUm_card htail_nn
      _ = B := by dsimp [B]; ring
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin⟩

end QualityL2Proof

/-- Theorem 3 (`\label{th:quality}`, weighted `L²` part): for `1 ≤ d`,
`α ≥ -1/2`, `s > 0`, `1 ≤ m ≤ min d N`, and `m + 1 < s + d/2`, any continuous function
`f ∈ H^{s + d/2}(I^d)` satisfies the Jacobi–ANOVA projection `L²(I^d, w_α)` error bound with a
constant `C > 0` depending only on `(α, d, s)`. -/
theorem weightedL2NormComplex_sub_jacobiProj_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
          weightedL2NormComplex d α
              (fun x ↦ f (torusEmbed d x) -
                jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x) ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) *
                  sobolevNorm d (s + (d : ℝ) / 2) f +
                ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                  (s + (d : ℝ) / 2 - m)) *
                  (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                  ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  let r : ℝ := s + (d : ℝ) / 2
  have hα' : -1 < α := by linarith
  have hr_half : 1 / 2 < r := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  obtain ⟨C_tr, hC_tr_pos, hC_tr⟩ := weightedL2NormComplex_sub_torusAnovaTruncFun_le hd hα hs
  obtain ⟨C_jac, hC_jac_pos, hC_jac⟩ := norm_jacobiCoeff_le_prod_rpow d hα hr_half
  let C : ℝ := max (2 * C_tr) (C_jac * (r + 1))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun m N hm hmd hmN hmr f hf_cont hf_sob ↦ ?_⟩
  have hf_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  let f_e : (Fin d → ℝ) → ℂ := fun x ↦ f (torusEmbed d x)
  let Tm : UnitAddTorus (Fin d) → ℂ := torusAnovaTruncFun d m f
  let Tm_e : (Fin d → ℝ) → ℂ := fun x ↦ Tm (torusEmbed d x)
  have hf_e_cont : Continuous f_e := hf_cont.comp (continuous_torusEmbed d)
  have hTm_cont : Continuous Tm := continuous_torusAnovaTruncFun hf_sum
  have hTm_e_cont : Continuous Tm_e := hTm_cont.comp (continuous_torusEmbed d)
  have hf_lp : MemLp f_e 2 (prodJacobiMeasure d α) := memLp_two_of_continuous hα' hf_e_cont
  have hTm_lp : MemLp Tm_e 2 (prodJacobiMeasure d α) := memLp_two_of_continuous hα' hTm_e_cont
  have hp_f_lp : MemLp (jacobiProj N m α f_e) 2 (prodJacobiMeasure d α) :=
    memLp_two_jacobiProj hα' f_e
  have hp_Tm_lp : MemLp (jacobiProj N m α Tm_e) 2 (prodJacobiMeasure d α) :=
    memLp_two_jacobiProj hα' Tm_e
  have hsplit_fn : (fun x ↦ f_e x - jacobiProj N m α f_e x) =
      fun x ↦ (f_e x - Tm_e x) +
        ((Tm_e x - jacobiProj N m α Tm_e x) + (jacobiProj N m α Tm_e x - jacobiProj N m α f_e x)) :=
    funext fun x ↦ by ring
  have htri1 : weightedL2NormComplex d α (fun x ↦ f_e x - jacobiProj N m α f_e x) ≤
      weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x) +
        (weightedL2NormComplex d α (fun x ↦ Tm_e x - jacobiProj N m α Tm_e x) +
          weightedL2NormComplex d α
            (fun x ↦ jacobiProj N m α Tm_e x - jacobiProj N m α f_e x)) := by
    rw [hsplit_fn]
    refine (weightedL2NormComplex_add_le (hf_lp.sub hTm_lp)
      ((hTm_lp.sub hp_Tm_lp).add (hp_Tm_lp.sub hp_f_lp))).trans ?_
    exact add_le_add le_rfl
      (weightedL2NormComplex_add_le (hTm_lp.sub hp_Tm_lp) (hp_Tm_lp.sub hp_f_lp))
  have hproj_sub : weightedL2NormComplex d α
        (fun x ↦ jacobiProj N m α Tm_e x - jacobiProj N m α f_e x) ≤
      weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x) := by
    have heq_sub : (fun x ↦ jacobiProj N m α Tm_e x - jacobiProj N m α f_e x) =
        jacobiProj N m α (fun y ↦ Tm_e y - f_e y) :=
      funext fun x ↦ (jacobiProj_sub hα' hTm_lp hf_lp x).symm
    have hsym : weightedL2NormComplex d α (fun y ↦ Tm_e y - f_e y) =
        weightedL2NormComplex d α (fun y ↦ f_e y - Tm_e y) := by
      simp only [weightedL2NormComplex_def, weightedL2NormSqComplex_def]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← norm_neg (f_e x - Tm_e x), neg_sub]
    rw [heq_sub]
    exact (weightedL2NormComplex_jacobiProj_le hα' (hTm_lp.sub hf_lp)).trans_eq hsym
  have htrunc_bd : weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x) ≤
      C_tr * 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f :=
    hC_tr m hmd f hf_cont hf_sob
  have hTm_sob : MemWeightedSobolev d r Tm := memWeightedSobolev_torusAnovaTruncFun hf_sum hf_sob
  have hTm_snorm : sobolevNorm d r Tm ≤ sobolevNorm d r f :=
    sobolevNorm_torusAnovaTruncFun_le hf_sum hf_sob
  have hcoeff_bd : ∀ k : Fin d → ℕ, k ∉ KNmdFinset d N m →
      ‖jacobiCoeff α Tm_e k‖ ≤
        if (Function.coeffSupp k).card ≤ m then
          C_jac * sobolevNorm d r f * (kInfNorm k : ℝ) ^ (-r)
        else 0 := by
    intro k _
    by_cases hkm : (Function.coeffSupp k).card ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      have hne0 : k ≠ 0 := by
        intro h0; subst h0
        have : (0 : Fin d → ℕ) ∈ KNmdFinset d N m := by simp [mem_KNmdFinset_iff]
        contradiction
      obtain ⟨j₀, hj₀⟩ := exists_eq_kInfNorm hd k
      have hk_pos : 0 < kInfNorm k := by
        have hex : ∃ j : Fin d, k j ≠ 0 := by
          by_contra h; push Not at h; exact hne0 (funext h)
        obtain ⟨j₁, hj₁⟩ := hex
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj₁) (apply_le_kInfNorm k j₁)
      have hk_rpos : (0 : ℝ) < (kInfNorm k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hprod_le : (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) ≤ (kInfNorm k : ℝ) ^ (-r) := by
        have hj0_le : (1 + (k j₀ : ℝ)) ^ (-r) ≤ (kInfNorm k : ℝ) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos hk_rpos (by rw [hj₀]; linarith) (by linarith : -r ≤ 0)
        have herase : ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦
            Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [(Nat.cast_nonneg (k j) : (0 : ℝ) ≤ k j)]) (by linarith : -r ≤ 0)
        calc ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)
            = (1 + (k j₀ : ℝ)) ^ (-r) * ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) :=
              (Finset.mul_prod_erase Finset.univ (fun j ↦ (1 + (k j : ℝ)) ^ (-r))
                (Finset.mem_univ j₀)).symm
          _ ≤ (kInfNorm k : ℝ) ^ (-r) * 1 :=
              mul_le_mul hj0_le herase (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = (kInfNorm k : ℝ) ^ (-r) := mul_one _
      have h1 := hC_jac Tm hTm_cont hTm_sob k
      calc ‖jacobiCoeff α Tm_e k‖
          ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r Tm := h1
        _ ≤ C_jac * (kInfNorm k : ℝ) ^ (-r) * sobolevNorm d r f :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_le hC_jac_pos.le) hTm_snorm
              (sobolevNorm_nonneg _ _ _) (by positivity)
        _ = C_jac * sobolevNorm d r f * (kInfNorm k : ℝ) ^ (-r) := by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
      have hgt : m < (Function.coeffSupp k).card := Nat.lt_of_not_ge hkm
      rw [jacobiCoeff_torusAnovaTruncFun_eq_zero hα' hf_sum hgt, norm_zero]
  obtain ⟨hs_tail, hbd_tail⟩ := sum_rpow_kInfNorm_tail_le hm hmd hmN hmr
  have he_inj : Function.Injective (fun k : {k : Fin d → ℕ //
      k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m} ↦
      (⟨k.1, k.2.1⟩ : {k : Fin d → ℕ // k ∉ KNmdFinset d N m})) := by
    intro a b h; exact Subtype.ext (congrArg (fun x ↦ x.1) h)
  let e_sub : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m} ↪
      {k : Fin d → ℕ // k ∉ KNmdFinset d N m} :=
    ⟨fun k ↦ ⟨k.1, k.2.1⟩, he_inj⟩
  let g_dom : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} → ℝ := fun k ↦
    if (Function.coeffSupp k.1).card ≤ m then
      C_jac * sobolevNorm d r f * (kInfNorm k.1 : ℝ) ^ (-r)
    else 0
  have hcomp : g_dom ∘ e_sub = fun k ↦ C_jac * sobolevNorm d r f * (kInfNorm k.1 : ℝ) ^ (-r) := by
    ext k; dsimp [g_dom, e_sub]
    split_ifs with hkm
    · rfl
    · exact absurd k.2.2 hkm
  have hrange : ∀ k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m},
      k ∉ Set.range e_sub → g_dom k = 0 := by
    intro k hk; dsimp [g_dom]
    split_ifs with hkm
    · exact absurd ⟨⟨k.1, k.2, hkm⟩, rfl⟩ hk
    · rfl
  have hs_dom : Summable g_dom := by
    rw [← Function.Injective.summable_iff e_sub.injective hrange, hcomp]
    exact hs_tail.mul_left _
  have hsum_coeff : Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} ↦
      ‖jacobiCoeff α Tm_e k.1‖) := by
    refine hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have h1 := hcoeff_bd k.1 k.2
    dsimp [g_dom]; split_ifs with hkm <;> simpa [hkm] using h1
  have htsum_dom : ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, g_dom k =
      C_jac * sobolevNorm d r f *
        ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m},
          (kInfNorm k.1 : ℝ) ^ (-r) := by
    rw [← tsum_mul_left, ← hcomp]
    exact (e_sub.injective.tsum_eq (Function.support_subset_iff'.mpr hrange)).symm
  have htail_bd : weightedL2NormComplex d α (fun x ↦ Tm_e x - jacobiProj N m α Tm_e x) ≤
      C_jac * sobolevNorm d r f *
        (((r + 1) * (m : ℝ) / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
          ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
    refine (weightedL2NormComplex_sub_jacobiProj_le_tsum hα' hTm_lp hsum_coeff).trans ?_
    have h1 : (∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, ‖jacobiCoeff α Tm_e k.1‖) ≤
        ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, g_dom k := by
      refine hsum_coeff.tsum_le_tsum (fun k ↦ ?_) hs_dom
      have h2 := hcoeff_bd k.1 k.2
      dsimp [g_dom]; split_ifs with hkm <;> simpa [hkm] using h2
    refine h1.trans (htsum_dom ▸ ?_)
    exact mul_le_mul_of_nonneg_left hbd_tail (mul_nonneg hC_jac_pos.le (sobolevNorm_nonneg _ _ _))
  have hsnorm_le : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d _)
  have htail_bd' : weightedL2NormComplex d α (fun x ↦ Tm_e x - jacobiProj N m α Tm_e x) ≤
      C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
    have hC2 : C_jac * (r + 1) ≤ C := le_max_right _ _
    have hrm : 0 < r - m := sub_pos.mpr (by dsimp [r]; linarith)
    have hfac_le : (m : ℝ) * sobolevNorm d r f / (r - m) ≤
        (m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsnorm_le (Nat.cast_nonneg m)) hrm.le
    have hbase_nn : 0 ≤ (m : ℝ) * sobolevNorm d r f / (r - m) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sobolevNorm_nonneg d r f)) hrm.le
    have hrhs_nn : 0 ≤ ((m : ℝ) * sobolevNorm d r f / (r - m)) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) :=
      mul_nonneg (mul_nonneg hbase_nn (pow_nonneg (by positivity) d)) (by positivity)
    have hmid_le : ((m : ℝ) * sobolevNorm d r f / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) ≤
        ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac_le (pow_nonneg (by positivity) d)) (by positivity)
    have hC_nn : 0 ≤ C := (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
    calc weightedL2NormComplex d α (fun x ↦ Tm_e x - jacobiProj N m α Tm_e x)
        ≤ C_jac * sobolevNorm d r f *
            (((r + 1) * (m : ℝ) / (r - m)) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
              ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := htail_bd
      _ = (C_jac * (r + 1)) * (((m : ℝ) * sobolevNorm d r f / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by ring
      _ ≤ C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := mul_le_mul hC2 hmid_le hrhs_nn hC_nn
  have htrunc_bd' : 2 * weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x) ≤
      C * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f) := by
    have hC1 : 2 * C_tr ≤ C := le_max_left _ _
    have hsn_nn : 0 ≤ 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f :=
      mul_nonneg (by positivity) (sobolevNorm_nonneg d r f)
    calc 2 * weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x)
        ≤ 2 * (C_tr * 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f) := by gcongr
      _ = (2 * C_tr) * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f) := by ring
      _ ≤ C * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f) :=
          mul_le_mul_of_nonneg_right hC1 hsn_nn
  calc weightedL2NormComplex d α (fun x ↦ f_e x - jacobiProj N m α f_e x)
      ≤ 2 * weightedL2NormComplex d α (fun x ↦ f_e x - Tm_e x) +
          weightedL2NormComplex d α (fun x ↦ Tm_e x - jacobiProj N m α Tm_e x) := by linarith
    _ ≤ C * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f) +
          C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := add_le_add htrunc_bd' htail_bd'
    _ = C * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f +
          ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by ring

/-- Real-valued version of Theorem 3 weighted `L²` bound. -/
theorem weightedL2Norm_sub_jacobiProjReal_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        (∀ z : UnitAddTorus (Fin d), (f z).im = 0) →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
          weightedL2Norm d α
              (fun x ↦ (f (torusEmbed d x)).re -
                jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).re) x) ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) *
                  sobolevNorm d (s + (d : ℝ) / 2) f +
                ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                  (s + (d : ℝ) / 2 - m)) *
                  (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                  ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  obtain ⟨C, hC_pos, hC⟩ := weightedL2NormComplex_sub_jacobiProj_le hd hα hs
  refine ⟨C, hC_pos, fun m N hm hmd hmN hmr f hf_cont hf_im hf_sob ↦ ?_⟩
  have hα' : -1 < α := by linarith
  have hf_e_cont : Continuous (fun x ↦ f (torusEmbed d x)) :=
    hf_cont.comp (continuous_torusEmbed d)
  have hf_lp : MemLp (fun x ↦ f (torusEmbed d x)) 2 (prodJacobiMeasure d α) :=
    memLp_two_of_continuous hα' hf_e_cont
  have heq_f : (fun x ↦ (((f (torusEmbed d x)).re : ℝ) : ℂ)) = fun x ↦ f (torusEmbed d x) :=
    funext fun x ↦ Complex.ext rfl (hf_im _).symm
  have heq_proj : ∀ x : Fin d → ℝ,
      ((jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).re) x : ℝ) : ℂ) =
        jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x := fun x ↦ by
    have hp := jacobiProj_eq_re_add_im (N := N) (m := m) hα' hf_lp x
    have him0 : (fun y : Fin d → ℝ ↦ (f (torusEmbed d y)).im) = 0 :=
      funext fun y ↦ hf_im (torusEmbed d y)
    have hcoeff0 : ∀ k, jacobiCoeffReal α (fun y ↦ (f (torusEmbed d y)).im) k = 0 := fun k ↦ by
      simp [jacobiCoeffReal_def, weightedL2Inner_def, him0]
    have hp_im0 : jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).im) x = 0 := by
      simp [jacobiProjReal_def, hcoeff0]
    rw [hp_im0, Complex.ofReal_zero, mul_zero, add_zero] at hp
    exact hp.symm
  have heq_norm : weightedL2Norm d α
        (fun x ↦ (f (torusEmbed d x)).re -
          jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).re) x) =
      weightedL2NormComplex d α
        (fun x ↦ f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x) := by
    rw [← weightedL2NormComplex_ofReal]
    congr 1; ext x; push_cast
    rw [congrFun heq_f x, heq_proj x]
  rw [heq_norm]
  exact hC m N hm hmd hmN hmr f hf_cont hf_sob

/-! ### 3. Remark 3 Bounds and Non-Vacuity Witness -/

/-- Remark 3 (`m = d` diagonal case): when `m = d`, `T_d f = f` eliminates the ANOVA truncation
term unconditionally (requiring no dominance condition), yielding the
`O(3^d (d / (N + 1))^{s + d/2 - d})` bound. -/
theorem weightedL2NormComplex_sub_jacobiProj_diag_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (N : ℕ), d ≤ N → (d : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
          weightedL2NormComplex d α
              (fun x ↦ f (torusEmbed d x) -
                jacobiProj N d α (fun y ↦ f (torusEmbed d y)) x) ≤
            C * ((d : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                  (s + (d : ℝ) / 2 - d)) *
                (3 : ℝ) ^ d * ((d : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - d) := by
  let r : ℝ := s + (d : ℝ) / 2
  have hα' : -1 < α := by linarith
  have hr_half : 1 / 2 < r := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  obtain ⟨C_jac, hC_jac_pos, hC_jac⟩ := norm_jacobiCoeff_le_prod_rpow d hα hr_half
  refine ⟨C_jac * (r + 1), mul_pos hC_jac_pos (by linarith [hr_half]),
    fun N hdN hdr f hf_cont hf_sob ↦ ?_⟩
  have hf_e_cont : Continuous (fun x ↦ f (torusEmbed d x)) := hf_cont.comp (continuous_torusEmbed d)
  have hf_lp : MemLp (fun x ↦ f (torusEmbed d x)) 2 (prodJacobiMeasure d α) :=
    memLp_two_of_continuous hα' hf_e_cont
  obtain ⟨hs_tail, hbd_tail⟩ := sum_rpow_kInfNorm_tail_le hd le_rfl hdN hdr
  have he_inj : Function.Injective (fun k : {k : Fin d → ℕ //
      k ∉ KNmdFinset d N d ∧ (Function.coeffSupp k).card ≤ d} ↦
      (⟨k.1, k.2.1⟩ : {k : Fin d → ℕ // k ∉ KNmdFinset d N d})) := by
    intro a b h; exact Subtype.ext (congrArg (fun x ↦ x.1) h)
  let e_sub : {k : Fin d → ℕ // k ∉ KNmdFinset d N d ∧ (Function.coeffSupp k).card ≤ d} ↪
      {k : Fin d → ℕ // k ∉ KNmdFinset d N d} :=
    ⟨fun k ↦ ⟨k.1, k.2.1⟩, he_inj⟩
  have hsurj : ∀ k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d},
      (Function.coeffSupp k.1).card ≤ d := fun k ↦ by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (Function.coeffSupp k.1)
  have hcoeff_bd : ∀ k : Fin d → ℕ, k ∉ KNmdFinset d N d →
      ‖jacobiCoeff α (fun x ↦ f (torusEmbed d x)) k‖ ≤
        C_jac * sobolevNorm d r f * (kInfNorm k : ℝ) ^ (-r) := by
    intro k hk
    have hne0 : k ≠ 0 := by
      intro h0; subst h0; exact hk (by simp [mem_KNmdFinset_iff])
    obtain ⟨j₀, hj₀⟩ := exists_eq_kInfNorm hd k
    have hk_pos : 0 < kInfNorm k := by
      have hex : ∃ j : Fin d, k j ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (funext h)
      obtain ⟨j₁, hj₁⟩ := hex
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj₁) (apply_le_kInfNorm k j₁)
    have hk_rpos : (0 : ℝ) < (kInfNorm k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hprod_le : (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) ≤ (kInfNorm k : ℝ) ^ (-r) := by
      have hj0_le : (1 + (k j₀ : ℝ)) ^ (-r) ≤ (kInfNorm k : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos hk_rpos (by rw [hj₀]; linarith) (by linarith : -r ≤ 0)
      have herase : ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [(Nat.cast_nonneg (k j) : (0 : ℝ) ≤ k j)]) (by linarith : -r ≤ 0)
      calc ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)
          = (1 + (k j₀ : ℝ)) ^ (-r) * ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) :=
            (Finset.mul_prod_erase Finset.univ (fun j ↦ (1 + (k j : ℝ)) ^ (-r))
              (Finset.mem_univ j₀)).symm
        _ ≤ (kInfNorm k : ℝ) ^ (-r) * 1 :=
            mul_le_mul hj0_le herase (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (kInfNorm k : ℝ) ^ (-r) := mul_one _
    calc ‖jacobiCoeff α (fun x ↦ f (torusEmbed d x)) k‖
        ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f :=
          hC_jac f hf_cont hf_sob k
      _ ≤ C_jac * (kInfNorm k : ℝ) ^ (-r) * sobolevNorm d r f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hC_jac_pos.le)
            (sobolevNorm_nonneg _ _ _)
      _ = C_jac * sobolevNorm d r f * (kInfNorm k : ℝ) ^ (-r) := by ring
  let g_dom : {k : Fin d → ℕ // k ∉ KNmdFinset d N d} → ℝ :=
    fun k ↦ C_jac * sobolevNorm d r f * (kInfNorm k.1 : ℝ) ^ (-r)
  have hcomp : g_dom ∘ e_sub = fun k ↦ C_jac * sobolevNorm d r f * (kInfNorm k.1 : ℝ) ^ (-r) :=
    rfl
  have hrange : ∀ k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d},
      k ∉ Set.range e_sub → g_dom k = 0 := fun k hk ↦
    absurd ⟨⟨k.1, k.2, hsurj k⟩, rfl⟩ hk
  have hs_dom : Summable g_dom := by
    rw [← Function.Injective.summable_iff e_sub.injective hrange, hcomp]
    exact hs_tail.mul_left _
  have hsum_coeff : Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d} ↦
      ‖jacobiCoeff α (fun x ↦ f (torusEmbed d x)) k.1‖) :=
    hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hcoeff_bd k.1 k.2
  have htsum_dom : ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d}, g_dom k =
      C_jac * sobolevNorm d r f *
        ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d ∧ (Function.coeffSupp k).card ≤ d},
          (kInfNorm k.1 : ℝ) ^ (-r) := by
    rw [← tsum_mul_left, ← hcomp]
    exact (e_sub.injective.tsum_eq (Function.support_subset_iff'.mpr hrange)).symm
  have h23 : 2 + (d : ℝ) / ((N : ℝ) + 1) ≤ 3 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdN_r : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    linarith [(div_le_one hN_pos).mpr (by linarith : (d : ℝ) ≤ (N : ℝ) + 1)]
  have hsnorm : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d _)
  calc weightedL2NormComplex d α
        (fun x ↦ f (torusEmbed d x) - jacobiProj N d α (fun y ↦ f (torusEmbed d y)) x)
      ≤ ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d},
          ‖jacobiCoeff α (fun x ↦ f (torusEmbed d x)) k.1‖ :=
        weightedL2NormComplex_sub_jacobiProj_le_tsum hα' hf_lp hsum_coeff
    _ ≤ ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N d}, g_dom k :=
        hsum_coeff.tsum_le_tsum (fun k ↦ hcoeff_bd k.1 k.2) hs_dom
    _ ≤ C_jac * sobolevNorm d r f *
          (((r + 1) * (d : ℝ) / (r - d)) * (2 + (d : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((d : ℝ) / ((N : ℝ) + 1)) ^ (r - d)) := by
        rw [htsum_dom]; exact mul_le_mul_of_nonneg_left hbd_tail
          (mul_nonneg hC_jac_pos.le (sobolevNorm_nonneg d r f))
    _ ≤ (C_jac * (r + 1)) *
          ((d : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - d)) *
          (3 : ℝ) ^ d * ((d : ℝ) / ((N : ℝ) + 1)) ^ (r - d) := by
        have hpow23 : (2 + (d : ℝ) / ((N : ℝ) + 1)) ^ d ≤ (3 : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) h23 d
        have hdr_pos : 0 < r - d := sub_pos.mpr (by dsimp [r]; linarith)
        have hts_nn : 0 ≤ torusL2Norm d f + sobolevNorm d r f :=
          add_nonneg (torusL2Norm_nonneg d f) (sobolevNorm_nonneg d r f)
        have hfac_le : (d : ℝ) * sobolevNorm d r f / (r - d) ≤
            (d : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsnorm (Nat.cast_nonneg d)) hdr_pos.le
        have hcoef_le : (C_jac * (r + 1)) * ((d : ℝ) * sobolevNorm d r f / (r - d)) ≤
            (C_jac * (r + 1)) * ((d : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - d)) :=
          mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hC_jac_pos.le (by positivity))
        have hcoef_nn : 0 ≤ (C_jac * (r + 1)) *
            ((d : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - d)) :=
          mul_nonneg (mul_nonneg hC_jac_pos.le (by positivity))
            (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hts_nn) hdr_pos.le)
        calc C_jac * sobolevNorm d r f *
              (((r + 1) * (d : ℝ) / (r - d)) * (2 + (d : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((d : ℝ) / ((N : ℝ) + 1)) ^ (r - d))
            = (C_jac * (r + 1)) * ((d : ℝ) * sobolevNorm d r f / (r - d)) *
                (2 + (d : ℝ) / ((N : ℝ) + 1)) ^ d * ((d : ℝ) / ((N : ℝ) + 1)) ^ (r - d) := by
              ring
          _ ≤ (C_jac * (r + 1)) *
                ((d : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - d)) *
                (3 : ℝ) ^ d * ((d : ℝ) / ((N : ℝ) + 1)) ^ (r - d) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hcoef_le hpow23 (pow_nonneg (by positivity) d) hcoef_nn)
                (by positivity)

/-- Relaxed Remark 3 (`1 ≤ m ≤ d` dominance case): under the dominance condition
`2 ^ (-(s + d/2) * (m + 1)) ≤ (m / (N + 1)) ^ (s + d/2 - m)`, Theorem 3 yields the
`O(3^d (m / (N + 1))^{s + d/2 - m})` bound. Note that Remark 3 in the source paper assumes
the strictly stronger hypothesis `3^d (m / (N + 1))^{m - d/2 - s} < 2^{(s + d/2)(m + 1)}`
(equivalently `2^{-(s + d/2)(m + 1)} < 3^{-d} (m / (N + 1))^{s + d/2 - m}`), which directly
implies this dominance condition (`weightedL2NormComplex_sub_jacobiProj_remark3`). -/
theorem weightedL2NormComplex_sub_jacobiProj_of_dom_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      (2 : ℝ) ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) ≤
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
          weightedL2NormComplex d α
              (fun x ↦ f (torusEmbed d x) -
                jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x) ≤
            C * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                  (s + (d : ℝ) / 2 - m)) *
                (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) := by
  let r : ℝ := s + (d : ℝ) / 2
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := weightedL2NormComplex_sub_jacobiProj_le hd hα hs
  have hr_pos : 0 < r := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  refine ⟨C₀ * (r + 1), mul_pos hC₀_pos (by linarith),
    fun m N hm hmd hmN hmr hdom f hf_cont hf_sob ↦ ?_⟩
  have h1 := hC₀ m N hm hmd hmN hmr f hf_cont hf_sob
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h23 : 2 + (m : ℝ) / ((N : ℝ) + 1) ≤ 3 := by
    have hmN_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    linarith [(div_le_one hN_pos).mpr (by linarith : (m : ℝ) ≤ (N : ℝ) + 1)]
  have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hpow23 : (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d ≤ (3 : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) h23 d
  have hrm_pos : 0 < r - m := sub_pos.mpr (by dsimp [r]; linarith)
  have hr_coef : 1 ≤ r * (m : ℝ) / (r - m) := by
    rw [one_le_div hrm_pos]
    have hm_pos : (0 : ℝ) ≤ r * (m - 1) := mul_nonneg hr_pos.le (by linarith)
    nlinarith
  have hts_nn : 0 ≤ torusL2Norm d f + sobolevNorm d r f :=
    add_nonneg (torusL2Norm_nonneg d f) (sobolevNorm_nonneg d r f)
  have hpow_nn : 0 ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by positivity
  have hsnorm : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d _)
  have hterm1 : 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f ≤
      r * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
        (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
    have h13 : torusL2Norm d f + sobolevNorm d r f ≤
        (r * (m : ℝ) / (r - m)) * (torusL2Norm d f + sobolevNorm d r f) * (3 : ℝ) ^ d := by
      calc torusL2Norm d f + sobolevNorm d r f
          = 1 * (torusL2Norm d f + sobolevNorm d r f) * 1 := by ring
        _ ≤ (r * (m : ℝ) / (r - m)) * (torusL2Norm d f + sobolevNorm d r f) * (3 : ℝ) ^ d :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr_coef hts_nn) h3pow zero_le_one
              (mul_nonneg (div_nonneg (mul_nonneg hr_pos.le (Nat.cast_nonneg m)) hrm_pos.le)
                hts_nn)
    calc 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f
        ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) *
            (torusL2Norm d f + sobolevNorm d r f) :=
          mul_le_mul hdom hsnorm (sobolevNorm_nonneg _ _ _) (by positivity)
      _ ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) *
            ((r * (m : ℝ) / (r - m)) * (torusL2Norm d f + sobolevNorm d r f) * (3 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left h13 hpow_nn
      _ = r * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) * (3 : ℝ) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by ring
  have hterm2 : ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) ≤
      1 * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
        (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
    rw [one_mul]
    have hcoeff_nn : 0 ≤ (m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg m) hts_nn) hrm_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow23 hcoeff_nn) hpow_nn
  calc weightedL2NormComplex d α
        (fun x ↦ f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x)
      ≤ C₀ * (2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f +
          ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := h1
    _ ≤ C₀ * ((r + 1) * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
          (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀_pos.le
        calc 2 ^ (-r * ((m : ℝ) + 1)) * sobolevNorm d r f +
              ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)
            ≤ (r * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
                  (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) +
                (1 * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
                  (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) :=
              add_le_add hterm1 hterm2
          _ = (r + 1) * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
                (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by ring
    _ = (C₀ * (r + 1)) *
          ((m : ℝ) * (torusL2Norm d f + sobolevNorm d r f) / (r - m)) *
          (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by ring

/-- Remark 3 (`\label{th:quality}` consequence, lines 1424–1428): under the exact dominance
hypothesis `3^d (m / (N + 1))^{m - d/2 - s} < 2^{(s + d/2)(m + 1)}` (which strictly strengthens
`2^{-(s + d/2)(m + 1)} ≤ (m / (N + 1))^{s + d/2 - m}`), Theorem 3 yields the
`O(3^d (m / (N + 1))^{s + d/2 - m})` bound. -/
theorem weightedL2NormComplex_sub_jacobiProj_remark3 {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) <
        (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
          weightedL2NormComplex d α
              (fun x ↦ f (torusEmbed d x) -
                jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x) ≤
            C * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                  (s + (d : ℝ) / 2 - m)) *
                (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) := by
  obtain ⟨C, hC_pos, hC⟩ := weightedL2NormComplex_sub_jacobiProj_of_dom_le hd hα hs
  refine ⟨C, hC_pos, fun m N hm hmd hmN hmr hrem f hf_cont hf_sob ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hγ_pos : 0 < (m : ℝ) / ((N : ℝ) + 1) := div_pos hm_pos (by positivity)
  have hexp_eq : (m : ℝ) - (d : ℝ) / 2 - s = -(s + (d : ℝ) / 2 - m) := by ring
  have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hinv_γ : (((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m))⁻¹ =
      ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) := by
    rw [hexp_eq, Real.rpow_neg hγ_pos.le]
  have hinv_lt : (((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m))⁻¹ <
      (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by
    calc (((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m))⁻¹
        = 1 * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) := by
            rw [one_mul, hinv_γ]
      _ ≤ (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) :=
            mul_le_mul_of_nonneg_right h3pow (by positivity)
      _ < (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := hrem
  have hdom : (2 : ℝ) ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) ≤
      ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) := by
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by positivity
    have hγ_pow_pos : 0 < ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) :=
      Real.rpow_pos_of_pos hγ_pos _
    have h2_inv : (2 : ℝ) ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) =
        ((2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)))⁻¹ := by
      rw [show -(s + (d : ℝ) / 2) * ((m : ℝ) + 1) = -((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) by ring,
        Real.rpow_neg zero_le_two]
    rw [h2_inv]
    have hlt := (inv_lt_inv₀ h2_pos (inv_pos.mpr hγ_pow_pos)).mpr hinv_lt
    simpa only [inv_inv] using hlt.le
  exact hC m N hm hmd hmN hmr hdom f hf_cont hf_sob

/-- Non-vacuity witness for Remark 3 (`weightedL2NormComplex_sub_jacobiProj_remark3`) and the
relaxed dominance estimate (`weightedL2NormComplex_sub_jacobiProj_of_dom_le`): exhibits the
parameter tuples `(d, m, N, s) = (2, 1, 1, 2)` and `(4, 2, 2, 3)` satisfying all standing and
dominance hypotheses, together with a non-constant real-valued continuous Sobolev function
`f ∈ H^{2 + 2/2}(I^2)` instantiating the Remark 3 bound. -/
theorem remark3_hypothesis_nonvacuous :
    ((1 : ℕ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧
      (1 : ℝ) + 1 < (2 : ℝ) + (2 : ℝ) / 2 ∧
      (3 : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / ((1 : ℝ) + 1)) ^ ((1 : ℝ) - (2 : ℝ) / 2 - 2) <
        (2 : ℝ) ^ ((2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) ∧
      (2 : ℝ) ^ (-(2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) ≤
        ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (2 + (2 : ℝ) / 2 - 1)) ∧
    ((1 : ℕ) ≤ 4 ∧ (0 : ℝ) < 3 ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 4 ∧ (2 : ℕ) ≤ 2 ∧
      (2 : ℝ) + 1 < (3 : ℝ) + (4 : ℝ) / 2 ∧
      (3 : ℝ) ^ (4 : ℕ) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ ((2 : ℝ) - (4 : ℝ) / 2 - 3) <
        (2 : ℝ) ^ ((3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) ∧
      (2 : ℝ) ^ (-(3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) ≤
        ((2 : ℝ) / ((2 : ℝ) + 1)) ^ (3 + (4 : ℝ) / 2 - 2)) ∧
    (∃ f : UnitAddTorus (Fin 2) → ℂ,
      Continuous f ∧
      (∀ z : UnitAddTorus (Fin 2), (f z).im = 0) ∧
      MemWeightedSobolev 2 (2 + (2 : ℝ) / 2) f ∧
      (∃ z₁ z₂ : UnitAddTorus (Fin 2), f z₁ ≠ f z₂) ∧
      ∀ {α : ℝ}, -(1 / 2 : ℝ) ≤ α →
        ∃ C > 0,
          weightedL2NormComplex 2 α
              (fun x ↦ f (torusEmbed 2 x) -
                jacobiProj 1 1 α (fun y ↦ f (torusEmbed 2 y)) x) ≤
            C * ((1 : ℝ) * (torusL2Norm 2 f + sobolevNorm 2 (2 + (2 : ℝ) / 2) f) /
                  (2 + (2 : ℝ) / 2 - 1)) *
                (3 : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (2 + (2 : ℝ) / 2 - 1)) := by
  have hdom1_strict : (3 : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / ((1 : ℝ) + 1)) ^ ((1 : ℝ) - (2 : ℝ) / 2 - 2) <
      (2 : ℝ) ^ ((2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) := by
    rw [show (1 : ℝ) / ((1 : ℝ) + 1) = (2 : ℝ)⁻¹ by norm_num,
      show (1 : ℝ) - (2 : ℝ) / 2 - 2 = -((2 : ℕ) : ℝ) by norm_num,
      show (2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hdom1_le : (2 : ℝ) ^ (-(2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) ≤
      ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (2 + (2 : ℝ) / 2 - 1) := by
    rw [show (1 : ℝ) / ((1 : ℝ) + 1) = (2 : ℝ)⁻¹ by norm_num,
      show -(2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1) = -((6 : ℕ) : ℝ) by norm_num,
      show 2 + (2 : ℝ) / 2 - 1 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hdom2_strict : (3 : ℝ) ^ (4 : ℕ) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ ((2 : ℝ) - (4 : ℝ) / 2 - 3) <
      (2 : ℝ) ^ ((3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) := by
    rw [show (2 : ℝ) / ((2 : ℝ) + 1) = (2 / 3 : ℝ) by norm_num,
      show (2 : ℝ) - (4 : ℝ) / 2 - 3 = -((3 : ℕ) : ℝ) by norm_num,
      show (3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1) = ((15 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hdom2_le : (2 : ℝ) ^ (-(3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) ≤
      ((2 : ℝ) / ((2 : ℝ) + 1)) ^ (3 + (4 : ℝ) / 2 - 2) := by
    rw [show (2 : ℝ) / ((2 : ℝ) + 1) = (2 / 3 : ℝ) by norm_num,
      show -(3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1) = -((15 : ℕ) : ℝ) by norm_num,
      show 3 + (4 : ℝ) / 2 - 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have ht1 : (1 : ℕ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧
      (1 : ℝ) + 1 < (2 : ℝ) + (2 : ℝ) / 2 ∧
      (3 : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / ((1 : ℝ) + 1)) ^ ((1 : ℝ) - (2 : ℝ) / 2 - 2) <
        (2 : ℝ) ^ ((2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) ∧
      (2 : ℝ) ^ (-(2 + (2 : ℝ) / 2) * ((1 : ℝ) + 1)) ≤
        ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (2 + (2 : ℝ) / 2 - 1) :=
    ⟨by omega, by norm_num, by omega, by omega, by omega, by norm_num, hdom1_strict, hdom1_le⟩
  have ht2 : (1 : ℕ) ≤ 4 ∧ (0 : ℝ) < 3 ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 4 ∧ (2 : ℕ) ≤ 2 ∧
      (2 : ℝ) + 1 < (3 : ℝ) + (4 : ℝ) / 2 ∧
      (3 : ℝ) ^ (4 : ℕ) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ ((2 : ℝ) - (4 : ℝ) / 2 - 3) <
        (2 : ℝ) ^ ((3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) ∧
      (2 : ℝ) ^ (-(3 + (4 : ℝ) / 2) * ((2 : ℝ) + 1)) ≤
        ((2 : ℝ) / ((2 : ℝ) + 1)) ^ (3 + (4 : ℝ) / 2 - 2) :=
    ⟨by omega, by norm_num, by omega, by omega, by omega, by norm_num, hdom2_strict, hdom2_le⟩
  let q : Fin 2 → ℤ := Pi.single 0 1
  let f_cm : C(UnitAddTorus (Fin 2), ℂ) := UnitAddTorus.mFourier q + UnitAddTorus.mFourier (-q)
  let f : UnitAddTorus (Fin 2) → ℂ := ⇑f_cm
  have hf_cont : Continuous f := f_cm.continuous
  have hf_im : ∀ z : UnitAddTorus (Fin 2), (f z).im = 0 := fun z ↦ by
    change (UnitAddTorus.mFourier q z + UnitAddTorus.mFourier (-q) z).im = 0
    rw [UnitAddTorus.mFourier_neg]
    simp
  have hf_sob : MemWeightedSobolev 2 (2 + (2 : ℝ) / 2) f := by
    let μ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hcoeff0 : ∀ p : Fin 2 → ℤ, p ∉ ({q, -q} : Finset (Fin 2 → ℤ)) →
        torusFourierCoeff f p = 0 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [torusFourierCoeff_def]
      change UnitAddTorus.mFourierCoeff (⇑f_cm) p = 0
      have hm : UnitAddTorus.mFourierCoeff (⇑f_cm) p =
          UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 μ ℂ f_cm)) p :=
        (UnitAddTorus.mFourierCoeff_toLp f_cm p).symm
      rw [hm]
      have hl2 : ContinuousMap.toLp 2 μ ℂ f_cm =
          UnitAddTorus.mFourierLp (d := Fin 2) 2 q +
            UnitAddTorus.mFourierLp (d := Fin 2) 2 (-q) := by
        change ContinuousMap.toLp 2 μ ℂ (UnitAddTorus.mFourier q + UnitAddTorus.mFourier (-q)) = _
        rw [map_add]
        rfl
      have hrepr : UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 μ ℂ f_cm)) p =
          (UnitAddTorus.mFourierBasis (d := Fin 2)).repr (ContinuousMap.toLp 2 μ ℂ f_cm) p :=
        (UnitAddTorus.mFourierBasis_repr (ContinuousMap.toLp 2 μ ℂ f_cm) p).symm
      have horth : ∀ n : Fin 2 → ℤ, p ≠ n →
          (UnitAddTorus.mFourierBasis (d := Fin 2)).repr
            (UnitAddTorus.mFourierLp (d := Fin 2) 2 n) p = 0 := by
        intro n hpn
        rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis]
        rw [orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2)) p n]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hpn
      rw [hrepr, hl2, map_add, lp.coeFn_add, Pi.add_apply, horth q hp.1, horth (-q) hp.2,
        add_zero]
    rw [memWeightedSobolev_iff]
    refine summable_of_ne_finset_zero (s := {q, -q}) fun p hp ↦ ?_
    rw [hcoeff0 p hp]
    simp
  have hf_nc : ∃ z₁ z₂ : UnitAddTorus (Fin 2), f z₁ ≠ f z₂ := by
    let z₁ : UnitAddTorus (Fin 2) := 0
    let z₂ : UnitAddTorus (Fin 2) := torusEmbed 2 (Pi.single 0 (1 / 2 : ℝ))
    refine ⟨z₁, z₂, ?_⟩
    have hz1_q : UnitAddTorus.mFourier q z₁ = 1 := by
      dsimp [q, z₁]
      rw [UnitAddTorus.mFourier_single]
      exact fourier_eval_zero 1
    have hz1 : f z₁ = 2 := by
      change UnitAddTorus.mFourier q z₁ + UnitAddTorus.mFourier (-q) z₁ = 2
      rw [UnitAddTorus.mFourier_neg, hz1_q]
      norm_num
    have hz2_q : UnitAddTorus.mFourier q z₂ = -1 := by
      dsimp [q, z₂]
      rw [UnitAddTorus.mFourier_single, torusEmbed_apply, Pi.single_eq_same, fourier_coe_apply]
      rw [show (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) /
          ((1 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I by push_cast; ring]
      exact Complex.exp_pi_mul_I
    have hz2 : f z₂ = -2 := by
      change UnitAddTorus.mFourier q z₂ + UnitAddTorus.mFourier (-q) z₂ = -2
      rw [UnitAddTorus.mFourier_neg, hz2_q]
      norm_num
    rw [hz1, hz2]
    norm_num
  refine ⟨ht1, ht2, f, hf_cont, hf_im, hf_sob, hf_nc, fun {α} hα ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := weightedL2NormComplex_sub_jacobiProj_remark3
    (by omega : (1 : ℕ) ≤ 2) hα (by norm_num : (0 : ℝ) < 2)
  refine ⟨C, hC_pos, ?_⟩
  simpa using hC 1 1 (by omega) (by omega) (by omega) (by norm_num)
    (by push_cast; exact hdom1_strict) f hf_cont hf_sob

end

end Papers.arxiv_2208_02891
