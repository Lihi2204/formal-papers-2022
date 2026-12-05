module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "A Bijective Proof of a
   Generalization of the Non-Negative Crank-Odd Mex Identity", arXiv:2203.04267,
   https://arxiv.org/abs/2203.04267, DOI: https://doi.org/10.37236/11472. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2203_04267.Defs

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Combinatorics.Enumerative.Partition
import PaperLib.Combinatorics.Enumerative.PartitionStats
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Generating-Function Proof of the Odd-$j$-Mex / Frobenius-Avoidance Identity

This module formalizes Section 2 of Isaac Konan, *A Bijective Proof
of a Generalization of the Non-Negative Crank-Odd Mex Identity* (`arXiv:2203.04267`), proving the
equinumerosity between $\mathcal{M}_j$ (`IsOddMexPart`) and $\mathcal{F}_j$ (`AvoidsFrobPart`) via
generating series under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tsum_partitionLengthGenFun`, `tsum_not_hasPart_lengthGenFun`, `mexFrom_fixed_genFun`,
  `mexFrom_trivariate_genFun`: length-weight and trivariate $(x, y, q)$ generating series for
  $(\mathrm{mex}_j(\lambda), \ell(\lambda), |\lambda|)$ over `‖q‖ < 1` and `‖q * y‖ < 1`.
- `oddMex_genFun_step1`, `oddMex_genFun_step2`, `oddMex_genFun`: three-step specialization to
  $\mathcal{M}_j$ via shifted-staircase pairing of `2 * k` and `2 * k + 1`.
- `jacobi_line234_sign_counterexample`, `jacobi_triple_product_repaired`: non-degenerate
  counterexample at `(q, x) = (1 / 2, 1)` to the spurious `(-1)^k` factor in the displayed Jacobi
  triple product and the repaired positive-sign Jacobi triple product identity.
- `frobLaurentCoeff`, `tsum_frobLaurentCoeff`, `jacobiGeomLaurentCoeff`,
  `tsum_jacobiGeomLaurentCoeff`, `avoidsFrob_genFun`, `coeffXZero`,
  `coeffXZero_frob_product_eq_avoidsFrobPowerSeries`: analytic Laurent and formal `[x^0]`
  generating-series derivations for $\mathcal{F}_j$.
- `oddMex_genFun_eq_avoidsFrob_genFun`, `oddMexPowerSeries_eq_avoidsFrobPowerSeries`,
  `analytic_thm_mainbis`, `analytic_cor_mainbis`: generating-series and fixed-weight identities.

## Source correspondence

Source: `main.tex` (, lines 219–243):
- Lines 221–226: `mexFrom_fixed_genFun`, `summable_norm_mexFromTrivariateLHS`,
  `summable_mexFromTrivariateLHS`, `summable_norm_mexFromTrivariateRHS`,
  `summable_mexFromTrivariateRHS`, `mexFrom_trivariate_genFun`.
- Lines 228–232: `summable_norm_oddMexGenTerm`, `summable_oddMexGenTerm`, `oddMex_genFun_step1`,
  `oddMex_genFun_step2`, `oddMex_genFun`.
- Line 234: `jacobi_line234_sign_counterexample`, `summable_norm_jacobi_repaired`,
  `jacobi_triple_product_repaired`.
- Lines 235–240: `frobLaurentCoeff`, `frobLaurentCoeff_zero_eq_avoidsFrob_tsum`,
  `tsum_frobLaurentCoeff`, `jacobiGeomLaurentCoeff`, `jacobiGeomLaurentCoeff_zero`,
  `tsum_jacobiGeomLaurentCoeff`, `avoidsFrob_genFun`, `coeffXZero`,
  `coeffXZero_frob_product_eq_avoidsFrobPowerSeries`.
- Line 242 & , : `oddMex_genFun_eq_avoidsFrob_genFun`,
  `oddMexPowerSeries_eq_avoidsFrobPowerSeries`, `analytic_thm_mainbis`,
  `not_oddMex_genFun_eq_not_avoidsFrob_genFun`, `analytic_cor_mainbis`.

## Formalization Notes

In Section 2 (`main.tex`, lines 234 and 238), the displayed Jacobi triple product includes an
extra `(-1)^k` factor: with `(-1)^k`, the right-hand side vanishes at `(q, x) = (1 / 2, 1)` while
the left-hand side is nonzero (`jacobi_line234_sign_counterexample`), and on line 238 `(-1)^k`
would cancel the alternating sign from `1 / (1 + x q^j)`. Omitting `(-1)^k` gives the valid
identity (`jacobi_triple_product_repaired`) matching line 240.
-/

public section

namespace Papers.arxiv_2203_04267

open Filter YoungDiagram Nat.Partition
open scoped BigOperators Finset Topology PowerSeries

/-! ### Elementary Summability and Partition Part-Splitting Helpers -/

private lemma card_parts_le_weight {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  suffices ∀ m : Multiset ℕ, (∀ a ∈ m, 0 < a) → m.card ≤ m.sum from
    (this p.parts fun _ ↦ p.parts_pos).trans_eq p.parts_sum
  intro m hm; induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have := hm a (Multiset.mem_cons_self a m)
    have := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.card_cons, Multiset.sum_cons]; omega
private lemma summable_card_partition_mul_pow {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * R ^ n := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (by rwa [abs_of_nonneg hR0])
private lemma norm_pow_card_parts_mul_pow_le {q y : ℂ} {n : ℕ} (p : n.Partition) :
    ‖y ^ p.parts.card * q ^ n‖ ≤ (max ‖q‖ ‖q * y‖) ^ n := by
  set R : ℝ := max ‖q‖ ‖q * y‖
  have hlen := card_parts_le_weight p
  rw [norm_mul, norm_pow, norm_pow, show ‖q‖ ^ n = ‖q‖ ^ p.parts.card * ‖q‖ ^ (n - p.parts.card) by
    rw [← pow_add, Nat.add_sub_cancel' hlen],
    show ‖y‖ ^ p.parts.card * (‖q‖ ^ p.parts.card * ‖q‖ ^ (n - p.parts.card)) =
      ‖q * y‖ ^ p.parts.card * ‖q‖ ^ (n - p.parts.card) by rw [norm_mul]; ring]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (by positivity)
    (by positivity)).trans_eq (by rw [← pow_add, Nat.add_sub_cancel' hlen])
private lemma summable_norm_card_filter {q : ℂ} (hq : ‖q‖ < 1)
    (P : ∀ n, n.Partition → Prop) [∀ n, DecidablePred (P n)] :
    Summable fun n : ℕ ↦ ‖(#{p : n.Partition | P n p} : ℂ) * q ^ n‖ :=
  (summable_card_partition_mul_pow (norm_nonneg q) hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq Finset.card_univ))
        (pow_nonneg (norm_nonneg q) n)
private lemma summable_norm_filter_length {q y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1)
    (P : ∀ n, n.Partition → Prop) [∀ n, DecidablePred (P n)] :
    Summable fun n : ℕ ↦ ‖(∑ p ∈ Finset.univ.filter (P n), y ^ p.parts.card) * q ^ n‖ :=
  (summable_card_partition_mul_pow ((norm_nonneg q).trans (le_max_left _ _))
    (max_lt hq hqy)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _).trans <|
      (Finset.sum_le_sum fun p _ ↦ norm_pow_card_parts_mul_pow_le p).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
private lemma summable_pow_mul_staircase {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (j : ℕ) : Summable fun k : ℕ ↦ C ^ k * r ^ (k * (k + 1) / 2 + j * k) := by
  have htend : Tendsto (fun K : ℕ ↦ C * r ^ K) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [mul_zero] at htend
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  refine (summable_geometric_of_lt_one hr0 hr1).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (2 * K + 1)] with k hk
  have hexp : K * k + k ≤ k * (k + 1) / 2 + j * k := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
      (by nlinarith : (K * k + k) * 2 ≤ k * (k + 1))
    omega
  rw [Real.norm_of_nonneg (by positivity)]
  calc C ^ k * r ^ (k * (k + 1) / 2 + j * k)
      ≤ (C * r ^ K) ^ k * r ^ k := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hexp) (pow_nonneg hC k)
    _ ≤ r ^ k := by
        simpa using mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hK.le k) (pow_nonneg hr0 k)
private def consPartEquiv {m : ℕ} (hm : 0 < m) (n : ℕ) :
    n.Partition ≃ {p : (n + m).Partition // m ∈ p.parts} where
  toFun p := ⟨⟨m ::ₘ p.parts, fun ha ↦ (Multiset.mem_cons.mp ha).elim (· ▸ hm) p.parts_pos,
    by rw [Multiset.sum_cons, p.parts_sum, add_comm]⟩, Multiset.mem_cons_self m p.parts⟩
  invFun q := ⟨q.1.parts.erase m, fun ha ↦ q.1.parts_pos (Multiset.mem_of_mem_erase ha), by
    have hsum := q.1.parts_sum; rw [← Multiset.cons_erase q.2, Multiset.sum_cons] at hsum; omega⟩
  left_inv p := by ext1; exact Multiset.erase_cons_head m p.parts
  right_inv q := by apply Subtype.ext; ext1; exact Multiset.cons_erase q.2
private lemma parts_consPartEquiv {m : ℕ} (hm : 0 < m) (n : ℕ) (p : n.Partition) :
    (consPartEquiv hm n p).1.parts = m ::ₘ p.parts := rfl
private lemma largestPart_consPartEquiv_le_iff {m : ℕ} (hm : 0 < m) (n : ℕ)
    (p : n.Partition) : (consPartEquiv hm n p).1.largestPart ≤ m ↔ p.largestPart ≤ m := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.Partition.largestPart_zero]
    · exact ((consPartEquiv hm n p).1.le_largestPart_of_mem (by
        rw [parts_consPartEquiv]
        exact Multiset.mem_cons_of_mem (p.largestPart_mem_parts hn))).trans hle
  · have hmem := (consPartEquiv hm n p).1.largestPart_mem_parts (by omega)
    rw [parts_consPartEquiv] at hmem
    exact (Multiset.mem_cons.mp hmem).elim (by omega) fun h ↦ (p.le_largestPart_of_mem h).trans hle
private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 := fun heq ↦ by
  have hnorm := congrArg norm (sub_eq_zero.mp heq)
  rw [norm_one, norm_pow] at hnorm; linarith [pow_lt_one₀ (norm_nonneg q) hq hm.ne']
private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammer q q k ≠ 0 := by
  induction k with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_succ' q k]
    exact mul_ne_zero ih (one_sub_pow_ne_zero hq (Nat.succ_pos k))
private lemma card_largestPart_succ_with_part (k r : ℕ) :
    #{p : (r + (k + 1)).Partition | p.largestPart ≤ k + 1 ∧ k + 1 ∈ p.parts} =
      #{p : r.Partition | p.largestPart ≤ k + 1} := by
  refine Finset.card_bij
    (fun q hq ↦ (consPartEquiv (Nat.succ_pos k) r).symm ⟨q, (Finset.mem_filter.mp hq).2.2⟩)
    (fun q hq ↦ ?_)
    (fun _ _ _ _ heq ↦
      congrArg Subtype.val ((consPartEquiv (Nat.succ_pos k) r).symm.injective heq))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hiff := largestPart_consPartEquiv_le_iff (Nat.succ_pos k) r
      ((consPartEquiv (Nat.succ_pos k) r).symm ⟨q, hq.2⟩)
    rw [(consPartEquiv (Nat.succ_pos k) r).apply_symm_apply] at hiff; exact hiff.mp hq.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(consPartEquiv (Nat.succ_pos k) r p).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (largestPart_consPartEquiv_le_iff (Nat.succ_pos k) r p).mpr hp,
        (consPartEquiv (Nat.succ_pos k) r p).2⟩,
      (consPartEquiv (Nat.succ_pos k) r).symm_apply_apply p⟩
private lemma tsum_card_largestPart_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' n : ℕ, (#{p : n.Partition | p.largestPart ≤ k} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammer q q k := by
  have hsum : ∀ m : ℕ, Summable fun n : ℕ ↦ (#{p : n.Partition | p.largestPart ≤ m} : ℂ) * q ^ n :=
    fun m ↦ (summable_norm_card_filter hq fun _ p ↦ p.largestPart ≤ m).of_norm
  induction k with
  | zero =>
    rw [TauCeti.qPochhammer_zero, div_one, tsum_eq_single 0]
    · have hset : ({p : (0 : ℕ).Partition | p.largestPart ≤ 0} : Finset (0 : ℕ).Partition) =
          {Nat.Partition.indiscrete 0} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp [Nat.Partition.largestPart_zero]⟩
      rw [hset, Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
    · intro n hn
      have hempty : ({p : n.Partition | p.largestPart ≤ 0} : Finset n.Partition) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact not_le.mpr (p.largestPart_pos (Nat.pos_iff_ne_zero.mpr hn))
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  | succ k ih =>
    let f : ℕ → ℂ := fun n ↦ (#{p : n.Partition | p.largestPart ≤ k + 1} : ℂ) * q ^ n
    let g : ℕ → ℂ := fun n ↦ (#{p : n.Partition | p.largestPart ≤ k} : ℂ) * q ^ n
    let h : ℕ → ℂ := fun n ↦ if n < k + 1 then 0
      else (#{p : (n - (k + 1)).Partition | p.largestPart ≤ k + 1} : ℂ) * q ^ n
    have hsplit_n : ∀ n : ℕ, f n = g n + h n := fun n ↦ by
      dsimp only [f, g, h]
      have hpart : #{p : n.Partition | p.largestPart ≤ k + 1} =
          #{p : n.Partition | p.largestPart ≤ k} +
            #{p : n.Partition | p.largestPart ≤ k + 1 ∧ k + 1 ∈ p.parts} := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          refine ⟨fun hle ↦ (lt_or_eq_of_le hle).elim (fun _ ↦ Or.inl (by omega)) fun heq ↦
            Or.inr ⟨hle, heq ▸ p.largestPart_mem_parts (by
              by_contra hn0; rw [not_lt, Nat.le_zero] at hn0; subst hn0
              simp [Nat.Partition.largestPart_zero] at heq)⟩,
            fun h' ↦ h'.elim (fun _ ↦ by omega) And.left⟩
        · rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have := p.le_largestPart_of_mem hp2.2; omega
      split_ifs with hlt
      · have hempty : #{p : n.Partition | p.largestPart ≤ k + 1 ∧ k + 1 ∈ p.parts} = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have := p.le_of_mem_parts hp.2; omega
        rw [hpart, hempty, add_zero, add_zero]
      · have hcard_eq : #{p : n.Partition | p.largestPart ≤ k + 1 ∧ k + 1 ∈ p.parts} =
            #{p : (n - (k + 1)).Partition | p.largestPart ≤ k + 1} := by
          conv_lhs => rw [show n = (n - (k + 1)) + (k + 1) by omega]
          exact card_largestPart_succ_with_part k (n - (k + 1))
        rw [hpart, hcard_eq, Nat.cast_add, add_mul]
    have hh_sum : HasSum h (q ^ (k + 1) * ∑' n : ℕ, f n) := by
      have hsupp : ∀ n : ℕ, n ∉ Set.range (fun r : ℕ ↦ r + (k + 1)) → h n = 0 := fun n hn ↦
        ite_eq_left_iff.mpr fun hge ↦
          (hn ⟨n - (k + 1), Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩).elim
      rw [mul_comm (q ^ (k + 1)), ← (add_left_injective (k + 1)).hasSum_iff hsupp]
      refine ((hsum (k + 1)).hasSum.mul_right (q ^ (k + 1))).congr_fun fun r ↦ ?_
      dsimp only [Function.comp_apply, h, f]
      rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, pow_add, mul_assoc]
    have hts : ∑' n : ℕ, f n = (∑' n : ℕ, g n) + q ^ (k + 1) * ∑' n : ℕ, f n := by
      simpa only [hsplit_n] using ((hsum k).hasSum.add hh_sum).tsum_eq
    have hlin : (1 - q ^ (k + 1)) * ∑' n : ℕ, f n = ∑' n : ℕ, g n := by linear_combination hts
    change ∑' n : ℕ, f n = 1 / TauCeti.qPochhammer q q (k + 1)
    rw [ih] at hlin; have hqk := qPochhammer_self_ne_zero hq k
    rw [TauCeti.qPochhammer_succ, ← pow_succ' q k]
    refine eq_div_of_mul_eq (mul_ne_zero hqk (one_sub_pow_ne_zero hq (Nat.succ_pos k))) ?_
    calc (∑' n : ℕ, f n) * (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)))
        = TauCeti.qPochhammer q q k * ((1 - q ^ (k + 1)) * ∑' n : ℕ, f n) := by ring
      _ = 1 := by rw [hlin, mul_one_div_cancel hqk]
private lemma card_parts_eq_card_largestPart (n k : ℕ) :
    #{p : n.Partition | p.parts.card = k} = #{p : n.Partition | p.largestPart = k} := by
  refine Finset.card_bij (fun p _ ↦ p.conjugate)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [Nat.Partition.largestPart_conjugate, hp])
    (fun p₁ _ p₂ _ h ↦ by
      rw [← Nat.Partition.conjugate_conjugate p₁, ← Nat.Partition.conjugate_conjugate p₂, h])
    (fun q hq ↦ ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [← Nat.Partition.largestPart_conjugate, Nat.Partition.conjugate_conjugate, hq]⟩,
      Nat.Partition.conjugate_conjugate q⟩)

/-! ### Partition Length Generating Function and Trivariate $j$-Mex Generating Series -/

private lemma summable_partitionLengthGenTerm {q y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1) :
    Summable fun n : ℕ ↦ (∑ p : n.Partition, y ^ p.parts.card) * q ^ n :=
  Summable.of_norm (by simpa using summable_norm_filter_length hq hqy fun _ _ ↦ True)
private lemma sum_fiberwise_parts_card {R : Type*} [CommSemiring R] (Y Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (#{p : n.Partition | p.parts.card = k} : R) * Y ^ k * Q ^ n =
      ∑ p : n.Partition, Y ^ p.parts.card * Q ^ n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ p.parts.card)
    (t := Finset.range (n + 1))
    (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_parts_le_weight p)))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Bivariate length-weight generating function for all integer partitions (`‖q‖ < 1`,
`‖q * y‖ < 1`). -/
theorem tsum_partitionLengthGenFun {q y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1) :
    (∑' n : ℕ, (∑ p : n.Partition, y ^ p.parts.card) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q * y) q := by
  let a : ℕ → ℕ → ℂ := fun n k ↦ (#{p : n.Partition | p.parts.card = k} : ℂ) * y ^ k * q ^ n
  have ha_zero : ∀ {n k : ℕ}, n < k → a n k = 0 := fun {n k} hnk ↦ by
    have hempty : #{p : n.Partition | p.parts.card = k} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have := card_parts_le_weight p; omega
    simp [a, hempty]
  have ha_norm : Summable fun nk : ℕ × ℕ ↦ ‖a nk.1 nk.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [ha_zero (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero],
      (summable_card_partition_mul_pow ((norm_nonneg q).trans (le_max_left _ _))
        (max_lt hq hqy)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [ha_zero (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero]]
    have hfib : ∑ k ∈ Finset.range (n + 1), ‖a n k‖ =
        ∑ p : n.Partition, ‖y ^ p.parts.card * q ^ n‖ := by
      simp_rw [a, norm_mul, Complex.norm_natCast, norm_pow]
      exact sum_fiberwise_parts_card ‖y‖ ‖q‖ n
    rw [hfib]
    exact (Finset.sum_le_sum fun p _ ↦ norm_pow_card_parts_mul_pow_le p).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have ha_uncurry : Summable (Function.uncurry a) := Summable.of_norm ha_norm
  have hrow : ∀ n : ℕ, ∑' k : ℕ, a n k = (∑ p : n.Partition, y ^ p.parts.card) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      ha_zero (not_lt.mp (Finset.mem_range.not.mp hk)), Finset.sum_mul]
    exact sum_fiberwise_parts_card y q n
  have hcol : ∀ k : ℕ, ∑' n : ℕ, a n k = (q * y) ^ k / TauCeti.qPochhammer q q k := fun k ↦ by
    simp_rw [show ∀ n : ℕ, a n k =
      y ^ k * ((#{p : n.Partition | p.largestPart = k} : ℂ) * q ^ n) from fun n ↦ by
      dsimp only [a]; rw [card_parts_eq_card_largestPart]; ring, tsum_mul_left]
    cases k with
    | zero =>
      simp_rw [show ∀ n : ℕ, #{p : n.Partition | p.largestPart = 0} =
        #{p : n.Partition | p.largestPart ≤ 0} from fun n ↦ by congr 1; ext p; simp]
      rw [tsum_card_largestPart_le hq 0, pow_zero, pow_zero, one_mul, TauCeti.qPochhammer_zero,
        div_one]
    | succ k =>
      have hsub_card : ∀ n : ℕ, (#{p : n.Partition | p.largestPart = k + 1} : ℂ) * q ^ n =
          (#{p : n.Partition | p.largestPart ≤ k + 1} : ℂ) * q ^ n -
            (#{p : n.Partition | p.largestPart ≤ k} : ℂ) * q ^ n := fun n ↦ by
        have hadd : #{p : n.Partition | p.largestPart ≤ k + 1} =
            #{p : n.Partition | p.largestPart ≤ k} +
              #{p : n.Partition | p.largestPart = k + 1} := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
          · rw [Finset.disjoint_left]; intro p hp1 hp2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
        rw [hadd, Nat.cast_add]; ring
      have hs_le : ∀ m : ℕ, Summable fun n : ℕ ↦
          (#{p : n.Partition | p.largestPart ≤ m} : ℂ) * q ^ n :=
        fun m ↦ (summable_norm_card_filter hq fun _ p ↦ p.largestPart ≤ m).of_norm
      simp_rw [hsub_card]
      rw [(hs_le (k + 1)).tsum_sub (hs_le k), tsum_card_largestPart_le hq (k + 1),
        tsum_card_largestPart_le hq k, TauCeti.qPochhammer_succ, ← pow_succ' q k]
      have hqk := qPochhammer_self_ne_zero hq k
      have h1q := one_sub_pow_ne_zero hq (Nat.succ_pos k)
      rw [mul_pow]; field_simp [hqk, h1q]; ring
  calc (∑' n : ℕ, (∑ p : n.Partition, y ^ p.parts.card) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, a n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, a n k := ha_uncurry.tsum_comm.symm
    _ = ∑' k : ℕ, (q * y) ^ k / TauCeti.qPochhammer q q k := tsum_congr hcol
    _ = 1 / TauCeti.qPochhammerInf (q * y) q := QCalculus.tsum_inv_qPochhammer_mul_pow hq hqy

/-- Bivariate length-weight generating function for partitions in $\mathcal{P}_m$ avoiding `m > 0`
(`‖q‖ < 1`, `‖q * y‖ < 1`). -/
theorem tsum_not_hasPart_lengthGenFun {m : ℕ} (hm : 0 < m) {q y : ℂ} (hq : ‖q‖ < 1)
    (hqy : ‖q * y‖ < 1) :
    (∑' n : ℕ, (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ¬ hasPart p m),
      y ^ p.parts.card) * q ^ n) = (1 - y * q ^ m) / TauCeti.qPochhammerInf (q * y) q := by
  let f : ℕ → ℂ := fun n ↦ (∑ p : n.Partition, y ^ p.parts.card) * q ^ n
  let g : ℕ → ℂ := fun n ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ¬ hasPart p m), y ^ p.parts.card) * q ^ n
  let h : ℕ → ℂ := fun n ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ hasPart p m), y ^ p.parts.card) * q ^ n
  have hg_sum : Summable g := (summable_norm_filter_length hq hqy fun _ p ↦ ¬ hasPart p m).of_norm
  have hh_hasSum : HasSum h (y * q ^ m * ∑' n : ℕ, f n) := by
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun r : ℕ ↦ r + m) → h n = 0 := fun n hn ↦ by
      have hlt : n < m := by
        by_contra hge; exact hn ⟨n - m, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
      have hempty : Finset.univ.filter (fun p : n.Partition ↦ hasPart p m) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, hasPart_of_pos hm]; intro hmem; have := p.le_of_mem_parts hmem; omega
      dsimp only [h]; rw [hempty, Finset.sum_empty, zero_mul]
    rw [mul_comm (y * q ^ m), ← (add_left_injective m).hasSum_iff hsupp]
    refine ((summable_partitionLengthGenTerm hq hqy).hasSum.mul_right (y * q ^ m)).congr_fun
      fun r ↦ ?_
    dsimp only [Function.comp_apply, h, f]
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : (r + m).Partition ↦ hasPart p m),
        y ^ p.parts.card = ∑ p' : r.Partition, y ^ (p'.parts.card + 1) :=
      (Finset.sum_bij (fun p' _ ↦ (consPartEquiv hm r p').1)
        (fun p' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hasPart_of_pos hm).mpr (consPartEquiv hm r p').2⟩)
        (fun _ _ _ _ heq ↦ (consPartEquiv hm r).injective (Subtype.ext heq))
        (fun p hp ↦ ⟨(consPartEquiv hm r).symm ⟨p, (hasPart_of_pos hm).mp
          (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _,
          congrArg Subtype.val ((consPartEquiv hm r).apply_symm_apply _)⟩)
        (fun p' _ ↦ by rw [parts_consPartEquiv, Multiset.card_cons])).symm
    rw [hbij, pow_add q r m, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  have hsplit : ∀ n : ℕ, f n = g n + h n := fun n ↦ by
    dsimp only [f, g, h]
    rw [← add_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : n.Partition ↦
      hasPart p m), add_comm]
  have hts : ∑' n : ℕ, f n = (∑' n : ℕ, g n) + y * q ^ m * ∑' n : ℕ, f n := by
    simpa only [hsplit] using (hg_sum.hasSum.add hh_hasSum).tsum_eq
  have hg_eq : ∑' n : ℕ, g n = (1 - y * q ^ m) * ∑' n : ℕ, f n := by linear_combination -hts
  change ∑' n : ℕ, g n = _; rw [hg_eq, tsum_partitionLengthGenFun hq hqy, mul_one_div]
private noncomputable def mexDecompPart (j k s : ℕ)
    (p : (s + (shiftedStaircase j k).card).Partition) (hm : p.mexFrom j = j + k + 1) :
    s.Partition :=
  let hmex : (YoungDiagram.ofPartition p).mexFrom j = j + k + 1 := by
    rwa [← Nat.Partition.mexFrom_def]
  (mexFrom_decomp_equiv j k ⟨YoungDiagram.ofPartition p, hmex⟩).1.toPartition (by
    have hc := card_mexFrom_decomp_equiv j k ⟨YoungDiagram.ofPartition p, hmex⟩
    rw [YoungDiagram.card_ofPartition] at hc; omega)
private lemma ofPartition_mexDecompPart (j k s : ℕ)
    (p : (s + (shiftedStaircase j k).card).Partition) (hm : p.mexFrom j = j + k + 1) :
    YoungDiagram.ofPartition (mexDecompPart j k s p hm) =
      (mexFrom_decomp_equiv j k ⟨YoungDiagram.ofPartition p, by
        rwa [← Nat.Partition.mexFrom_def]⟩).1 := by
  dsimp only [mexDecompPart]; exact YoungDiagram.ofPartition_toPartition _
private lemma mexFrom_le_add_weight {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.mexFrom j ≤ j + n + 1 := by
  have hlt := YoungDiagram.lt_mexFrom j (YoungDiagram.ofPartition p)
  rw [← Nat.Partition.mexFrom_def] at hlt
  have hlen := colLen_zero_mexFrom_decomp_equiv j (p.mexFrom j - (j + 1))
    ⟨YoungDiagram.ofPartition p, by rw [← Nat.Partition.mexFrom_def]; omega⟩
  rw [YoungDiagram.colLen_zero_ofPartition] at hlen; have := card_parts_le_weight p; omega
private lemma filter_mexFrom_eq_empty {n j k : ℕ} (hnk : n < k) :
    Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1) = ∅ := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := mexFrom_le_add_weight p j; omega

/-- Generating series for partitions with prescribed $j$-mex equal to `j + k + 1` (`‖q‖ < 1`,
`‖q * y‖ < 1`). -/
theorem mexFrom_fixed_genFun (j k : ℕ) {q y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1) :
    (∑' n : ℕ, (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
      y ^ p.parts.card) * q ^ n) =
      y ^ k * (1 - y * q ^ (j + k + 1)) * q ^ (shiftedStaircase j k).card /
        TauCeti.qPochhammerInf (q * y) q := by
  set d := (shiftedStaircase j k).card
  let g : ℕ → ℂ := fun s ↦
    (∑ p' ∈ Finset.univ.filter (fun p' : s.Partition ↦ ¬ hasPart p' (j + k + 1)),
      y ^ p'.parts.card) * q ^ s
  let f : ℕ → ℂ := fun n ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
      y ^ p.parts.card) * q ^ n
  have hg_sum : Summable g :=
    (summable_norm_filter_length hq hqy fun _ p' ↦ ¬ hasPart p' (j + k + 1)).of_norm
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun s : ℕ ↦ s + d) → f n = 0 := fun n hn ↦ by
    have hlt : n < d := by
      by_contra hge; exact hn ⟨n - d, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
    have hempty : Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; intro hm
      have hcard := card_mexFrom_decomp_equiv j k ⟨YoungDiagram.ofPartition p, by
        rwa [← Nat.Partition.mexFrom_def]⟩
      rw [YoungDiagram.card_ofPartition] at hcard; omega
    dsimp only [f]; rw [hempty, Finset.sum_empty, zero_mul]
  have hcongr : ∀ s : ℕ, f (s + d) = g s * (y ^ k * q ^ d) := fun s ↦ by
    dsimp only [f, g]
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : (s + d).Partition ↦ p.mexFrom j = j + k + 1),
          y ^ p.parts.card =
        ∑ p' ∈ Finset.univ.filter (fun p' : s.Partition ↦ ¬ hasPart p' (j + k + 1)),
          y ^ (k + p'.parts.card) := by
      refine Finset.sum_bij (fun p hp ↦ mexDecompPart j k s p (Finset.mem_filter.mp hp).2)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hasPartDiagram_ofPartition, ofPartition_mexDecompPart]
          exact (mexFrom_decomp_equiv j k _).2⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          have hγ := congrArg YoungDiagram.ofPartition heq
          rw [ofPartition_mexDecompPart, ofPartition_mexDecompPart] at hγ
          exact YoungDiagram.ofPartition_injective
            (congrArg Subtype.val ((mexFrom_decomp_equiv j k).injective (Subtype.ext hγ))))
        (fun p' hp' ↦ ?_) (fun p hp ↦ ?_)
      · have hnot : ¬ hasPartDiagram (YoungDiagram.ofPartition p') (j + k + 1) := by
          rw [hasPartDiagram_ofPartition]; exact (Finset.mem_filter.mp hp').2
        let μ := (mexFrom_decomp_equiv j k).symm ⟨YoungDiagram.ofPartition p', hnot⟩
        have hμ_card : μ.1.card = s + d := by
          rw [mexFrom_decomp_equiv_symm_apply_coe, card_joinParts, YoungDiagram.card_ofPartition,
            add_comm]
        let p : (s + d).Partition := μ.1.toPartition hμ_card
        have hp_mex : p.mexFrom j = j + k + 1 := by
          rw [Nat.Partition.mexFrom_def, YoungDiagram.ofPartition_toPartition]; exact μ.2
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_mex⟩, ?_⟩
        apply YoungDiagram.ofPartition_injective
        rw [ofPartition_mexDecompPart, show (⟨YoungDiagram.ofPartition p,
            by rw [← Nat.Partition.mexFrom_def]; exact hp_mex⟩ :
            {ν : YoungDiagram // ν.mexFrom j = j + k + 1}) = μ from
          Subtype.ext (YoungDiagram.ofPartition_toPartition hμ_card)]
        exact congrArg Subtype.val ((mexFrom_decomp_equiv j k).apply_symm_apply _)
      · have hmex : (YoungDiagram.ofPartition p).mexFrom j = j + k + 1 := by
          rw [← Nat.Partition.mexFrom_def]; exact (Finset.mem_filter.mp hp).2
        have hlen := colLen_zero_mexFrom_decomp_equiv j k ⟨YoungDiagram.ofPartition p, hmex⟩
        rw [YoungDiagram.colLen_zero_ofPartition] at hlen
        rw [← YoungDiagram.colLen_zero_ofPartition (mexDecompPart j k s p _),
          ofPartition_mexDecompPart, ← hlen]
    rw [hbij, pow_add q s d, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add y]; ring
  have hf_hasSum : HasSum f ((∑' s : ℕ, g s) * (y ^ k * q ^ d)) := by
    rw [← (add_left_injective d).hasSum_iff hsupp]
    exact (hg_sum.hasSum.mul_right (y ^ k * q ^ d)).congr_fun hcongr
  change ∑' n : ℕ, f n = _
  rw [hf_hasSum.tsum_eq, tsum_not_hasPart_lengthGenFun (by omega) hq hqy]; ring

/-- Absolute summability of the right-hand side `k`-series in `mexFrom_trivariate_genFun`. -/
theorem summable_norm_mexFromTrivariateRHS (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x y : ℂ) :
    Summable fun k : ℕ ↦
      ‖(x * y) ^ k * (1 - y * q ^ (j + k + 1)) * q ^ (k * (k + 1) / 2 + j * k)‖ := by
  refine ((summable_pow_mul_staircase (norm_nonneg (x * y)) (norm_nonneg q) hq j).mul_left
    (1 + ‖y‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have h1 : ‖1 - y * q ^ (j + k + 1)‖ ≤ 1 + ‖y‖ := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul, norm_pow]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg y)
      (pow_le_one₀ (norm_nonneg q) hq.le))
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖x * y‖ ^ k * ‖1 - y * q ^ (j + k + 1)‖ * ‖q‖ ^ (k * (k + 1) / 2 + j * k)
      ≤ ‖x * y‖ ^ k * (1 + ‖y‖) * ‖q‖ ^ (k * (k + 1) / 2 + j * k) := by gcongr
    _ = (1 + ‖y‖) * (‖x * y‖ ^ k * ‖q‖ ^ (k * (k + 1) / 2 + j * k)) := by ring

/-- Summability of the right-hand side `k`-series in `mexFrom_trivariate_genFun`. -/
theorem summable_mexFromTrivariateRHS (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x y : ℂ) :
    Summable fun k : ℕ ↦
      (x * y) ^ k * (1 - y * q ^ (j + k + 1)) * q ^ (k * (k + 1) / 2 + j * k) :=
  (summable_norm_mexFromTrivariateRHS j hq x y).of_norm
private lemma summable_norm_mexFromDouble (j : ℕ) {q x y : ℂ} (hq : ‖q‖ < 1)
    (hqy : ‖q * y‖ < 1) :
    Summable fun nk : ℕ × ℕ ↦
      ‖(∑ p ∈ Finset.univ.filter (fun p : nk.1.Partition ↦ p.mexFrom j = j + nk.2 + 1),
          x ^ p.mexFrom j * y ^ p.parts.card) * q ^ nk.1‖ := by
  let b : ℕ → ℕ → ℝ := fun n k ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
      ‖y‖ ^ p.parts.card * ‖q‖ ^ n) * ‖x‖ ^ (j + k + 1)
  have hb_le : ∀ nk : ℕ × ℕ,
      ‖(∑ p ∈ Finset.univ.filter (fun p : nk.1.Partition ↦ p.mexFrom j = j + nk.2 + 1),
          x ^ p.mexFrom j * y ^ p.parts.card) * q ^ nk.1‖ ≤ b nk.1 nk.2 := fun ⟨n, k⟩ ↦ by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans_eq ?_; dsimp only [b]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]; ring
  have hq_c : ‖(‖q‖ : ℂ)‖ < 1 := by simp [hq]
  have hqy_c : ‖(‖q‖ : ℂ) * (‖y‖ : ℂ)‖ < 1 := by simpa [norm_mul] using hqy
  have hcast : ∀ (k n : ℕ), ((∑ p ∈ Finset.univ.filter
      (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
        ‖y‖ ^ p.parts.card * ‖q‖ ^ n : ℝ) : ℂ) =
      (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
        (‖y‖ : ℂ) ^ p.parts.card) * (‖q‖ : ℂ) ^ n := fun _ _ ↦ by
    rw [Finset.sum_mul]; push_cast; rfl
  have hcol_sum : ∀ k : ℕ, Summable fun n : ℕ ↦ b n k := fun k ↦
    ((summable_norm_filter_length hq_c hqy_c fun _ p ↦ p.mexFrom j = j + k + 1).mul_right
      (‖x‖ ^ (j + k + 1))).congr fun n ↦ by
        dsimp only [b]; congr 1
        rw [← hcast k n, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hcol_val : ∀ k : ℕ, (∑' n : ℕ, b n k) ≤
      (‖x‖ ^ (j + 1) / ‖TauCeti.qPochhammerInf (‖q‖ * ‖y‖ : ℂ) (‖q‖ : ℂ)‖) *
        (‖x * y‖ ^ k * ‖q‖ ^ (k * (k + 1) / 2 + j * k)) := fun k ↦ by
    have hnorm_ts : ‖((∑' n : ℕ,
        ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
          ‖y‖ ^ p.parts.card * ‖q‖ ^ n : ℝ) : ℂ)‖ =
        ∑' n : ℕ, ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
          ‖y‖ ^ p.parts.card * ‖q‖ ^ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [Complex.ofReal_tsum] at hnorm_ts; simp_rw [hcast k] at hnorm_ts
    rw [mexFrom_fixed_genFun j k hq_c hqy_c, card_shiftedStaircase_eq] at hnorm_ts
    have h1_le : ‖(1 : ℂ) - (‖y‖ : ℂ) * (‖q‖ : ℂ) ^ (j + k + 1)‖ ≤ 1 := by
      have hle1 : ‖y‖ * ‖q‖ ^ (j + k + 1) ≤ 1 := by
        rw [pow_succ, show ‖y‖ * (‖q‖ ^ (j + k) * ‖q‖) = ‖q * y‖ * ‖q‖ ^ (j + k) by
          rw [norm_mul]; ring]
        exact (mul_le_mul hqy.le (pow_le_one₀ (norm_nonneg q) hq.le)
          (pow_nonneg (norm_nonneg q) _) zero_le_one).trans_eq (one_mul 1)
      rw [show (1 : ℂ) - (‖y‖ : ℂ) * (‖q‖ : ℂ) ^ (j + k + 1) =
          ((1 - ‖y‖ * ‖q‖ ^ (j + k + 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [mul_nonneg (norm_nonneg y) (pow_nonneg (norm_nonneg q) (j + k + 1))]
    dsimp only [b]
    rw [tsum_mul_right, ← hnorm_ts, norm_div, norm_mul, norm_mul,
      show ‖(‖y‖ : ℂ) ^ k‖ = ‖y‖ ^ k by simp,
      show ‖(‖q‖ : ℂ) ^ (k * (k + 1) / 2 + j * k)‖ = ‖q‖ ^ (k * (k + 1) / 2 + j * k) by simp]
    calc (‖y‖ ^ k * ‖(1 : ℂ) - (‖y‖ : ℂ) * (‖q‖ : ℂ) ^ (j + k + 1)‖ *
            ‖q‖ ^ (k * (k + 1) / 2 + j * k) /
            ‖TauCeti.qPochhammerInf ((‖q‖ : ℂ) * (‖y‖ : ℂ)) (‖q‖ : ℂ)‖) * ‖x‖ ^ (j + k + 1)
        ≤ (‖y‖ ^ k * 1 * ‖q‖ ^ (k * (k + 1) / 2 + j * k) /
            ‖TauCeti.qPochhammerInf ((‖q‖ : ℂ) * (‖y‖ : ℂ)) (‖q‖ : ℂ)‖) * ‖x‖ ^ (j + k + 1) := by
          gcongr
      _ = _ := by rw [norm_mul, mul_pow, show j + k + 1 = (j + 1) + k by omega, pow_add]; ring
  have hb_swap : Summable fun kn : ℕ × ℕ ↦ b kn.2 kn.1 :=
    (summable_prod_of_nonneg fun _ ↦ by dsimp only [b]; positivity).mpr
      ⟨hcol_sum, ((summable_pow_mul_staircase (norm_nonneg (x * y)) (norm_nonneg q) hq j
        |>.mul_left _)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp only [b]; positivity) hcol_val⟩
  have hb_sum : Summable fun nk : ℕ × ℕ ↦ b nk.1 nk.2 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hb_swap
  exact hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_le
private lemma sum_mexFrom_fiberwise {n : ℕ} (j : ℕ) (x y q : ℂ) :
    (∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
          x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n := by
  rw [← Finset.sum_mul,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ p.mexFrom j - (j + 1))
      (t := Finset.range (n + 1))
      (fun p _ ↦ Finset.mem_range.mpr (by have := mexFrom_le_add_weight p j; omega))]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt := YoungDiagram.lt_mexFrom j (YoungDiagram.ofPartition p)
  rw [← Nat.Partition.mexFrom_def] at hlt; omega

/-- Absolute summability of the left-hand side `n`-series in `mexFrom_trivariate_genFun`. -/
theorem summable_norm_mexFromTrivariateLHS (j : ℕ) {q x y : ℂ} (hq : ‖q‖ < 1)
    (hqy : ‖q * y‖ < 1) :
    Summable fun n : ℕ ↦ ‖(∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n‖ := by
  have hdbl := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    (summable_norm_mexFromDouble j (x := x) hq hqy)
  refine hdbl.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
    rw [filter_mexFrom_eq_empty (not_lt.mp (Finset.mem_range.not.mp hk)), Finset.sum_empty,
      zero_mul, norm_zero], sum_mexFrom_fiberwise j x y q]
  exact norm_sum_le _ _

/-- Summability of the left-hand side `n`-series in `mexFrom_trivariate_genFun`. -/
theorem summable_mexFromTrivariateLHS (j : ℕ) {q x y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1) :
    Summable fun n : ℕ ↦ (∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n :=
  (summable_norm_mexFromTrivariateLHS j hq hqy).of_norm

/-- **Trivariate $j$-mex / length / weight generating function** (`‖q‖ < 1`, `‖q * y‖ < 1`). -/
theorem mexFrom_trivariate_genFun (j : ℕ) {q x y : ℂ} (hq : ‖q‖ < 1) (hqy : ‖q * y‖ < 1) :
    (∑' n : ℕ, (∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n) =
      x ^ (j + 1) / TauCeti.qPochhammerInf (q * y) q *
        ∑' k : ℕ, (x * y) ^ k * (1 - y * q ^ (j + k + 1)) * q ^ (k * (k + 1) / 2 + j * k) := by
  let a : ℕ → ℕ → ℂ := fun n k ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
      x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n
  have ha_uncurry : Summable (Function.uncurry a) :=
    Summable.of_norm (summable_norm_mexFromDouble j (x := x) hq hqy)
  have hrow : ∀ n : ℕ, ∑' k : ℕ, a n k =
      (∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      dsimp only [a]; rw [filter_mexFrom_eq_empty (not_lt.mp (Finset.mem_range.not.mp hk)),
        Finset.sum_empty, zero_mul]]
    exact (sum_mexFrom_fiberwise j x y q).symm
  have hcol : ∀ k : ℕ, ∑' n : ℕ, a n k =
      (x ^ (j + 1) / TauCeti.qPochhammerInf (q * y) q) *
        ((x * y) ^ k * (1 - y * q ^ (j + k + 1)) * q ^ (k * (k + 1) / 2 + j * k)) := fun k ↦ by
    simp_rw [show ∀ n : ℕ, a n k = x ^ (j + k + 1) *
      ((∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + k + 1),
        y ^ p.parts.card) * q ^ n) from fun n ↦ by
      dsimp only [a]; rw [← mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      tsum_mul_left]
    rw [mexFrom_fixed_genFun j k hq hqy, card_shiftedStaircase_eq,
      show j + k + 1 = (j + 1) + k by omega, pow_add x, mul_pow]; ring
  calc (∑' n : ℕ, (∑ p : n.Partition, x ^ p.mexFrom j * y ^ p.parts.card) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, a n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, a n k := ha_uncurry.tsum_comm.symm
    _ = _ := (tsum_congr hcol).trans tsum_mul_left

/-! ### Generating Series of $\mathcal{M}_j$ via Even-$k$ Specialization -/

/-- Absolute summability of the $\mathcal{M}_j$ generating series for `‖q‖ < 1`. -/
theorem summable_norm_oddMexGenTerm (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n‖ :=
  summable_norm_card_filter hq fun _ p ↦ IsOddMexPart p j

/-- Summability of the $\mathcal{M}_j$ generating series for `‖q‖ < 1`. -/
theorem summable_oddMexGenTerm (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n :=
  (summable_norm_oddMexGenTerm j hq).of_norm

/-- Absolute summability of `k ↦ (-1)^k * q ^ (k * (k + 1) / 2 + j * k)` for `‖q‖ < 1`. -/
theorem summable_norm_shiftedStaircase_alt (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2 + j * k)‖ :=
  (summable_pow_mul_staircase zero_le_one (norm_nonneg q) hq j).congr fun k ↦ by
    rw [one_pow, one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]

/-- First step of the $\mathcal{M}_j$ specialization (`x = y = 1`, even `k`, `‖q‖ < 1`). -/
theorem oddMex_genFun_step1 (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, (1 - q ^ (j + 2 * k + 1)) * q ^ (shiftedStaircase j (2 * k)).card := by
  have hq1 : ‖q * (1 : ℂ)‖ < 1 := by simpa using hq
  let a : ℕ → ℕ → ℂ := fun n k ↦
    (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + 2 * k + 1),
      (1 : ℂ) ^ p.parts.card) * q ^ n
  have ha_uncurry : Summable (Function.uncurry a) := by
    have hinj : Function.Injective (fun nk : ℕ × ℕ ↦ (nk.1, 2 * nk.2)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    exact Summable.of_norm (((summable_norm_mexFromDouble j (x := 1) (y := 1) hq hq1
      |>.comp_injective hinj)).congr fun ⟨n, k⟩ ↦ by
      dsimp only [Function.comp_apply, Function.uncurry, a]; simp)
  have hrow : ∀ n : ℕ, ∑' k : ℕ, a n k = (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n :=
      fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      have hnk : n < 2 * k := by rw [Finset.mem_range, not_lt] at hk; omega
      dsimp only [a]; rw [filter_mexFrom_eq_empty hnk, Finset.sum_empty, zero_mul]]
    dsimp only [a]; simp_rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    congr 1; rw [← Nat.cast_sum]; congr 1
    rw [← Finset.card_biUnion (s := Finset.range (n + 1))
      (t := fun k ↦ Finset.univ.filter (fun p : n.Partition ↦ p.mexFrom j = j + 2 * k + 1))
      (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega)]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, isOddMexPart_iff]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, by
      have := mexFrom_le_add_weight p j; omega, hk⟩⟩
  have hcol : ∀ k : ℕ, ∑' n : ℕ, a n k = (1 / TauCeti.qPochhammerInf q q) *
      ((1 - q ^ (j + 2 * k + 1)) * q ^ (shiftedStaircase j (2 * k)).card) := fun k ↦ by
    dsimp only [a]; have hmf := mexFrom_fixed_genFun j (2 * k) hq hq1
    rw [mul_one, one_pow, one_mul, one_mul] at hmf; rw [hmf]; ring
  calc (∑' n : ℕ, (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, a n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, a n k := ha_uncurry.tsum_comm.symm
    _ = _ := (tsum_congr hcol).trans tsum_mul_left

/-- Second step of the $\mathcal{M}_j$ generating series, pairing `2 * k` and `2 * k + 1`. -/
theorem oddMex_genFun_step2 (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (shiftedStaircase j k).card := by
  rw [oddMex_genFun_step1 j hq]; congr 1
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * q ^ (shiftedStaircase j m).card
  have hf_sum : Summable f := ((summable_norm_shiftedStaircase_alt j hq).congr fun m ↦ by
    dsimp only [f]; rw [card_shiftedStaircase_eq]).of_norm
  let e : ℕ × Fin 2 ≃ ℕ :=
    { toFun := fun p ↦ 2 * p.1 + p.2.val
      invFun := fun m ↦ (m / 2, ⟨m % 2, Nat.mod_lt m (by omega)⟩)
      left_inv := fun ⟨_, b⟩ ↦ by have := b.isLt; ext <;> dsimp only <;> omega
      right_inv := fun _ ↦ by dsimp only; omega }
  have hpair : ∑' m : ℕ, f m = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) :=
    (e.tsum_eq f).symm.trans <| (e.summable_iff.mpr hf_sum).tsum_prod.trans <|
      tsum_congr fun k ↦ by rw [tsum_fintype, Fin.sum_univ_two]; simp [e]
  change (∑' k : ℕ, (1 - q ^ (j + 2 * k + 1)) * q ^ (shiftedStaircase j (2 * k)).card) =
    ∑' m : ℕ, f m
  rw [hpair]; refine tsum_congr fun k ↦ ?_; dsimp only [f]
  have h0 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h0, one_mul]
  rw [h0, h1, card_shiftedStaircase_succ j (2 * k),
    show (shiftedStaircase j (2 * k)).card + j + (2 * k) + 1 =
      (shiftedStaircase j (2 * k)).card + (j + 2 * k + 1) by omega, pow_add]; ring

/-- Closed form of the $\mathcal{M}_j$ generating series for `‖q‖ < 1`. -/
theorem oddMex_genFun (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2 + j * k) := by
  rw [oddMex_genFun_step2 j hq]; congr 1
  exact tsum_congr fun _ ↦ by rw [card_shiftedStaircase_eq]

/-! ### Jacobi Triple Product Sign Discrepancy and Repaired Identity -/

/-- Non-degenerate counterexample at `q = 1 / 2`, `x = 1` (`0 < ‖q‖ < 1`, `x ≠ 0`) to the literal
`(-1)^k` factor in the displayed Jacobi triple product formula. -/
theorem jacobi_line234_sign_counterexample :
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    0 < ‖q‖ ∧ ‖q‖ < 1 ∧ x ≠ 0 ∧
      TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q ≠ 0 ∧
      (1 / TauCeti.qPochhammerInf q q) *
        (∑' k : ℤ, (-1 : ℂ) ^ k * x ^ k * q ^ (k * (k - 1) / 2)) = 0 ∧
      TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q ≠
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℤ, (-1 : ℂ) ^ k * x ^ k * q ^ (k * (k - 1) / 2) := by
  let q : ℂ := 1 / 2; let x : ℂ := 1
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hlhs : TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq1 (by norm_num [x])
      (by norm_num [x])) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [x, q]))
  have hts0 : (∑' k : ℤ, (-1 : ℂ) ^ k * x ^ k * q ^ (k * (k - 1) / 2)) = 0 := by
    have hj := QCalculus.tsum_jacobi_triple_product hq1 (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [TauCeti.qPochhammerInf_one_left, mul_zero, zero_mul] at hj
    exact (tsum_congr fun _ ↦ by dsimp only [x]; ring).trans hj
  have hrhs0 : (1 / TauCeti.qPochhammerInf q q) *
      (∑' k : ℤ, (-1 : ℂ) ^ k * x ^ k * q ^ (k * (k - 1) / 2)) = 0 := by rw [hts0, mul_zero]
  exact ⟨by norm_num [q], hq1, one_ne_zero, hlhs, hrhs0, fun heq ↦ hlhs (heq.trans hrhs0)⟩

/-- Absolute summability of `k ↦ x ^ k * q ^ (k * (k - 1) / 2)` for `‖q‖ < 1` and `x ≠ 0`. -/
theorem summable_norm_jacobi_repaired {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun k : ℤ ↦ ‖x ^ k * q ^ (k * (k - 1) / 2)‖ :=
  (QCalculus.summable_norm_jacobi_triple_product hq (neg_ne_zero.mpr hx)).congr fun k ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow (-x), norm_neg, ← norm_zpow x, mul_comm]

/-- **Repaired Jacobi triple product identity** (omitting `(-1)^k`) for `‖q‖ < 1` and `x ≠ 0`. -/
theorem jacobi_triple_product_repaired {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q =
      1 / TauCeti.qPochhammerInf q q * ∑' k : ℤ, x ^ k * q ^ (k * (k - 1) / 2) := by
  have hj := QCalculus.tsum_jacobi_triple_product_pos hq hx
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [show (∑' k : ℤ, x ^ k * q ^ (k * (k - 1) / 2)) =
      ∑' k : ℤ, q ^ (k * (k - 1) / 2) * x ^ k from tsum_congr fun _ ↦ mul_comm _ _,
    hj, show -q / x = -x⁻¹ * q by ring]
  field_simp [hqq_ne]

/-! ### Fourier Uniqueness for Analytic Laurent and Power Series -/

private lemma fourier_one_zpow (θ : AddCircle (1 : ℝ)) (m : ℤ) :
    (fourier 1 θ : ℂ) ^ m = fourier m θ := by
  have hnat : ∀ k : ℕ, (fourier 1 θ : ℂ) ^ k = fourier (k : ℤ) θ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]
  rcases m with k | k
  · exact hnat k
  · rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, hnat (k + 1)]
    exact inv_eq_of_mul_eq_one_right (by rw [← fourier_add, add_neg_cancel, fourier_zero])
private lemma eq_of_laurent_half_eq {c d : ℤ → ℂ}
    (hc : Summable fun m : ℤ ↦ ‖c m * (1 / 2 : ℂ) ^ m‖)
    (hd : Summable fun m : ℤ ↦ ‖d m * (1 / 2 : ℂ) ^ m‖)
    (heq : ∀ x : ℂ, ‖x‖ = 1 / 2 → ∑' m : ℤ, c m * x ^ m = ∑' m : ℤ, d m * x ^ m) (m : ℤ) :
    c m = d m := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfun : (fun θ : AddCircle (1 : ℝ) ↦ ∑' k : ℤ, fourier k θ • (c k * (1 / 2 : ℂ) ^ k)) =
      (fun θ : AddCircle (1 : ℝ) ↦ ∑' k : ℤ, fourier k θ • (d k * (1 / 2 : ℂ) ^ k)) := by
    ext1 θ; let x : ℂ := (1 / 2 : ℂ) * fourier 1 θ
    have hx : ‖x‖ = 1 / 2 := by
      dsimp only [x]; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; norm_num
    have hterm : ∀ (f : ℤ → ℂ) (k : ℤ),
        fourier k θ • (f k * (1 / 2 : ℂ) ^ k) = f k * x ^ k := fun f k ↦ by
      dsimp only [x]; rw [smul_eq_mul, mul_zpow, fourier_one_zpow]; ring
    simp_rw [hterm]; exact heq x hx
  have hfc := congrArg (fun f ↦ fourierCoeff f m) hfun
  rw [fourierCoeff_tsum_fourier_smul hc, fourierCoeff_tsum_fourier_smul hd] at hfc
  exact mul_right_cancel₀ (zpow_ne_zero m (by norm_num)) hfc
private lemma eq_of_powerSeries_lt_one_eq {a b : ℕ → ℂ}
    (ha : Summable fun n : ℕ ↦ ‖a n * (1 / 2 : ℂ) ^ n‖)
    (hb : Summable fun n : ℕ ↦ ‖b n * (1 / 2 : ℂ) ^ n‖)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → ∑' n : ℕ, a n * q ^ n = ∑' n : ℕ, b n * q ^ n) (n : ℕ) :
    a n = b n := by
  let extN (f : ℕ → ℂ) : ℤ → ℂ := fun m ↦ if 0 ≤ m then f m.toNat else 0
  have hsupp : ∀ (f : ℕ → ℂ) (x : ℂ) (m : ℤ),
      m ∉ Set.range (Nat.cast : ℕ → ℤ) → extN f m * x ^ m = 0 := fun f x m hm ↦ by
    have hneg : ¬ 0 ≤ m := fun h0 ↦ hm ⟨m.toNat, Int.toNat_of_nonneg h0⟩
    simp [extN, ite_eq_right_iff.mpr fun h0 ↦ (hneg h0).elim]
  have hsum : ∀ {f : ℕ → ℂ}, Summable (fun k : ℕ ↦ ‖f k * (1 / 2 : ℂ) ^ k‖) →
      Summable fun m : ℤ ↦ ‖extN f m * (1 / 2 : ℂ) ^ m‖ := fun {f} hf ↦
    (Nat.cast_injective (R := ℤ)).summable_iff
      (fun m hm ↦ by rw [hsupp f _ m hm, norm_zero]) |>.mp (hf.congr fun k ↦ by simp [extN])
  have hcd : ∀ x : ℂ, ‖x‖ = 1 / 2 →
      ∑' m : ℤ, extN a m * x ^ m = ∑' m : ℤ, extN b m * x ^ m := fun x hx ↦ by
    have hts : ∀ f : ℕ → ℂ, ∑' m : ℤ, extN f m * x ^ m = ∑' k : ℕ, f k * x ^ k :=
      fun f ↦ ((Nat.cast_injective (R := ℤ)).tsum_eq
        (fun m hm ↦ by by_contra hnr; exact hm (hsupp f x m hnr))).symm.trans
        (tsum_congr fun k ↦ by simp [extN])
    rw [hts a, hts b]; exact heq x (by linarith)
  simpa [extN] using eq_of_laurent_half_eq (hsum ha) (hsum hb) hcd (n : ℤ)
private lemma laurent_fiber_tsum {α : Type*} (c : α → ℂ) (g : α → ℤ) {x : ℂ}
    (hsum : Summable fun a : α ↦ ‖c a * x ^ g a‖) :
    Summable (fun m : ℤ ↦ ‖(∑' b : {a : α // g a = m}, c b.1) * x ^ m‖) ∧
      (∑' a : α, c a * x ^ g a) = ∑' m : ℤ, (∑' b : {a : α // g a = m}, c b.1) * x ^ m := by
  let efib := Equiv.sigmaFiberEquiv g
  have hsig_norm : Summable fun p : Σ m : ℤ, {a : α // g a = m} ↦
      ‖c (efib p) * x ^ g (efib p)‖ := efib.summable_iff.mpr hsum
  have hinj : ∀ m : ℤ, Function.Injective
      (fun b : {a : α // g a = m} ↦ (⟨m, b⟩ : Σ m : ℤ, {a : α // g a = m})) :=
    fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hfib_norm : ∀ m : ℤ, Summable fun b : {a : α // g a = m} ↦ ‖c b.1 * x ^ m‖ := fun m ↦
    (hsig_norm.comp_injective (hinj m)).congr fun b ↦ by
      dsimp only [Function.comp_apply, efib, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]; rw [b.2]
  refine ⟨hsig_norm.sigma.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_, ?_⟩
  · rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm (hfib_norm m)).trans_eq (tsum_congr fun b ↦ ?_)
    dsimp only [efib, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]; rw [b.2]
  · have hsig : Summable fun p : Σ m : ℤ, {a : α // g a = m} ↦ c (efib p) * x ^ g (efib p) :=
      hsig_norm.of_norm
    rw [← efib.tsum_eq, hsig.tsum_sigma' fun m ↦ hsig.comp_injective (hinj m)]
    refine tsum_congr fun m ↦ ?_; rw [← tsum_mul_right]; refine tsum_congr fun b ↦ ?_
    dsimp only [efib, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]; rw [b.2]

/-! ### Analytic Frobenius Laurent Expansion and `[x^0]` Extraction -/

private lemma sum_powerset_range_pow (N : ℕ) (z q : ℂ) :
    ∑ A ∈ (Finset.range N).powerset, z ^ A.card * q ^ (∑ a ∈ A, a) =
      TauCeti.qPochhammer (-z) q N := by
  induction N with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]
    have himg : ∑ A ∈ (Finset.range N).powerset,
          z ^ (insert N A).card * q ^ (∑ a ∈ insert N A, a) =
        (∑ A ∈ (Finset.range N).powerset, z ^ A.card * q ^ (∑ a ∈ A, a)) * (z * q ^ N) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hN : N ∉ A := fun h ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_notMem hN, Finset.sum_insert hN, pow_succ, pow_add]; ring
    rw [himg, ih, TauCeti.qPochhammer_succ]; ring
private lemma summable_norm_finset_pow {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun A : Finset ℕ ↦ ‖z ^ A.card * q ^ (∑ a ∈ A, a)‖ := by
  have hq_c : ‖(‖q‖ : ℂ)‖ < 1 := by simp [hq]
  refine summable_of_sum_le (c := Real.exp (‖(-(‖z‖ : ℂ))‖ / (1 - ‖(‖q‖ : ℂ)‖)))
    (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  let N : ℕ := u.sup (fun A ↦ A.sup id) + 1
  have hsub : u ⊆ (Finset.range N).powerset := fun A hA ↦
    Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_range.mpr <| by
      have h1 : a ≤ A.sup id := Finset.le_sup (f := id) ha
      have h2 : A.sup id ≤ u.sup (fun B ↦ B.sup id) :=
        Finset.le_sup (f := fun B : Finset ℕ ↦ B.sup id) hA
      dsimp only [N]; omega
  calc ∑ A ∈ u, ‖z ^ A.card * q ^ (∑ a ∈ A, a)‖
      ≤ ∑ A ∈ (Finset.range N).powerset, ‖z ^ A.card * q ^ (∑ a ∈ A, a)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ‖((∑ A ∈ (Finset.range N).powerset, ‖z ^ A.card * q ^ (∑ a ∈ A, a)‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ = ‖TauCeti.qPochhammer (-(‖z‖ : ℂ)) (‖q‖ : ℂ) N‖ := by
        rw [← sum_powerset_range_pow N (‖z‖ : ℂ) (‖q‖ : ℂ)]; congr 1; push_cast
        exact Finset.sum_congr rfl fun A _ ↦ by rw [norm_mul, norm_pow, norm_pow]; push_cast; rfl
    _ ≤ _ := QCalculus.norm_qPochhammer_le_exp (-(‖z‖ : ℂ)) hq_c N
private lemma tsum_finset_pow {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' A : Finset ℕ, z ^ A.card * q ^ (∑ a ∈ A, a)) = TauCeti.qPochhammerInf (-z) q := by
  let g : Finset ℕ → ℂ := fun A ↦ z ^ A.card * q ^ (∑ a ∈ A, a)
  let f : ℕ → Finset ℕ → ℂ := fun N A ↦ if A ⊆ Finset.range N then g A else 0
  have hval : ∀ N : ℕ, ∑' A : Finset ℕ, f N A = TauCeti.qPochhammer (-z) q N := fun N ↦ by
    rw [tsum_eq_sum (s := (Finset.range N).powerset) fun A hA ↦ by
      rw [Finset.mem_powerset] at hA; exact ite_eq_right_iff.mpr fun h ↦ (hA h).elim,
      Finset.sum_congr rfl fun A hA ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_powerset.mp hA)).elim]
    exact sum_powerset_range_pow N z q
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑' A : Finset ℕ, f N A) atTop
      (𝓝 (TauCeti.qPochhammerInf (-z) q)) := by
    simp_rw [hval]; exact TauCeti.tendsto_qPochhammer hq (-z)
  refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence
    (summable_norm_finset_pow hq z) (fun A ↦ tendsto_const_nhds.congr' ?_)
    (Eventually.of_forall fun N A ↦ ?_)) hlim_rhs
  · filter_upwards [eventually_ge_atTop (A.sup id + 1)] with N hN
    have hsub : A ⊆ Finset.range N := fun a ha ↦ Finset.mem_range.mpr <| by
      have hle : a ≤ A.sup id := Finset.le_sup (f := id) ha; omega
    exact (ite_eq_left_iff.mpr fun h ↦ (h hsub).elim).symm
  · dsimp only [f]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
private lemma tsum_finset_avoid_pow (j : ℕ) {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : 1 + z * q ^ j ≠ 0) :
    (∑' A : {A : Finset ℕ // j ∉ A}, z ^ A.1.card * q ^ (∑ a ∈ A.1, a)) =
      TauCeti.qPochhammerInf (-z) q / (1 + z * q ^ j) := by
  let g : Finset ℕ → ℂ := fun A ↦ z ^ A.card * q ^ (∑ a ∈ A, a)
  let e : Bool × {A : Finset ℕ // j ∉ A} ≃ Finset ℕ :=
    { toFun := fun ⟨b, A⟩ ↦ if b then insert j A.1 else A.1
      invFun := fun B ↦ (decide (j ∈ B), ⟨B.erase j, Finset.notMem_erase j B⟩)
      left_inv := fun ⟨b, A⟩ ↦ Bool.casesOn b (by simp [A.2]) (by simp [Finset.erase_insert A.2])
      right_inv := fun B ↦ by by_cases hj : j ∈ B <;> simp [hj] }
  have he_sum : Summable (fun p : Bool × {A : Finset ℕ // j ∉ A} ↦ g (e p)) :=
    e.summable_iff.mpr (summable_norm_finset_pow hq z).of_norm
  have hprod : TauCeti.qPochhammerInf (-z) q =
      (1 + z * q ^ j) * ∑' A : {A : Finset ℕ // j ∉ A}, g A.1 := by
    calc TauCeti.qPochhammerInf (-z) q
        = ∑' p : Bool × {A : Finset ℕ // j ∉ A}, g (e p) :=
          (tsum_finset_pow hq z).symm.trans (e.tsum_eq g).symm
      _ = (∑' A : {A : Finset ℕ // j ∉ A}, g A.1) +
            ∑' A : {A : Finset ℕ // j ∉ A}, g (insert j A.1) := by
          rw [he_sum.tsum_prod, tsum_fintype, Fintype.sum_bool, add_comm]; rfl
      _ = (1 + z * q ^ j) * ∑' A : {A : Finset ℕ // j ∉ A}, g A.1 := by
          simp_rw [show ∀ A : {A : Finset ℕ // j ∉ A},
            g (insert j A.1) = (z * q ^ j) * g A.1 from fun A ↦ by
            dsimp only [g]
            rw [Finset.card_insert_of_notMem A.2, Finset.sum_insert A.2, pow_succ, pow_add]; ring,
            tsum_mul_left]; ring
  exact eq_div_of_mul_eq hz (by rw [mul_comm, ← hprod])

/-- `m`-th Laurent coefficient in `x` of `(-x; q)_∞ (-x⁻¹ q; q)_∞ / (1 + x q^j)`. -/
noncomputable def frobLaurentCoeff (j : ℕ) (q : ℂ) (m : ℤ) : ℂ :=
  ∑' AB : {AB : {A : Finset ℕ // j ∉ A} × Finset ℕ // (AB.1.1.card : ℤ) - AB.2.card = m},
    q ^ (AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b)

/-- Definitional unfolding of `frobLaurentCoeff`. -/
theorem frobLaurentCoeff_def (j : ℕ) (q : ℂ) (m : ℤ) :
    frobLaurentCoeff j q m =
      ∑' AB : {AB : {A : Finset ℕ // j ∉ A} × Finset ℕ // (AB.1.1.card : ℤ) - AB.2.card = m},
        q ^ (AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b) := by rfl

/-- Absolute summability of the $\mathcal{F}_j$ generating series for `‖q‖ < 1`. -/
theorem summable_norm_avoidsFrobGenTerm (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(#{p : n.Partition | AvoidsFrobPart p j} : ℂ) * q ^ n‖ :=
  summable_norm_card_filter hq fun _ p ↦ AvoidsFrobPart p j

/-- Summability of the $\mathcal{F}_j$ generating series for `‖q‖ < 1`. -/
theorem summable_avoidsFrobGenTerm (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (#{p : n.Partition | AvoidsFrobPart p j} : ℂ) * q ^ n :=
  (summable_norm_avoidsFrobGenTerm j hq).of_norm

/-- `frobLaurentCoeff j q 0` equals the $\mathcal{F}_j$ generating series for `‖q‖ < 1`. -/
theorem frobLaurentCoeff_zero_eq_avoidsFrob_tsum (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    frobLaurentCoeff j q 0 =
      ∑' n : ℕ, (#{p : n.Partition | AvoidsFrobPart p j} : ℂ) * q ^ n := by
  rw [frobLaurentCoeff_def]
  let Dom := {AB : {A : Finset ℕ // j ∉ A} × Finset ℕ // (AB.1.1.card : ℤ) - AB.2.card = 0}
  let Mid := {μ : YoungDiagram // μ.AvoidsFrobeniusTop j}
  let e1 : Dom ≃ Mid :=
    { toFun := fun AB ↦ ⟨YoungDiagram.ofFrobeniusSets AB.1.1.1 AB.1.2 (by have := AB.2; omega), by
        rw [YoungDiagram.avoidsFrobeniusTop_iff, YoungDiagram.frobeniusTop_ofFrobeniusSets]
        exact AB.1.1.2⟩
      invFun := fun μ ↦
        ⟨(⟨μ.1.frobeniusTop, YoungDiagram.avoidsFrobeniusTop_iff.mp μ.2⟩, μ.1.frobeniusBot), by
          rw [YoungDiagram.card_frobeniusTop, YoungDiagram.card_frobeniusBot, sub_self]⟩
      left_inv := fun ⟨⟨⟨A, _⟩, B⟩, h0⟩ ↦ by
        dsimp only at h0; have hcard : A.card = B.card := by omega
        apply Subtype.ext; dsimp only; ext1
        · apply Subtype.ext; exact YoungDiagram.frobeniusTop_ofFrobeniusSets A B hcard
        · exact YoungDiagram.frobeniusBot_ofFrobeniusSets A B hcard
      right_inv := fun ⟨μ, _⟩ ↦ Subtype.ext (YoungDiagram.ofFrobeniusSets_frobenius μ) }
  let en (n : ℕ) : {μ : Mid // μ.1.card = n} ≃ {p : n.Partition // AvoidsFrobPart p j} :=
    { toFun := fun μ ↦ ⟨μ.1.1.toPartition μ.2, (avoidsFrobPart_toPartition μ.1.1 μ.2 j).mpr μ.1.2⟩
      invFun := fun p ↦ ⟨⟨YoungDiagram.ofPartition p.1, (avoidsFrobPart_def p.1 j).mp p.2⟩,
        YoungDiagram.card_ofPartition p.1⟩
      left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦
        Subtype.ext (Subtype.ext (YoungDiagram.ofPartition_toPartition hc))
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (YoungDiagram.ofPartition_injective
        (YoungDiagram.ofPartition_toPartition (YoungDiagram.card_ofPartition p))) }
  have hdom_sum : Summable (fun AB : Dom ↦
      q ^ (AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b)) := by
    have hinj : Function.Injective (fun AB : Dom ↦ (AB.1.1.1, AB.1.2)) :=
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    exact Summable.of_norm (((summable_mul_of_summable_norm (summable_norm_finset_pow hq 1)
      (summable_norm_finset_pow hq q)).norm.comp_injective hinj).congr fun AB ↦ by
      dsimp only [Function.comp_apply]
      rw [one_pow, one_mul, ← pow_add, ← pow_add,
        show (∑ a ∈ AB.1.1.1, a) + (AB.1.2.card + ∑ b ∈ AB.1.2, b) =
          AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b by omega])
  have hmid_eq : ∀ μ : Mid,
      q ^ ((e1.symm μ).1.2.card + (∑ a ∈ (e1.symm μ).1.1.1, a) + ∑ b ∈ (e1.symm μ).1.2, b) =
        q ^ μ.1.card := fun μ ↦ by
    dsimp only [e1, Equiv.coe_fn_symm_mk]
    rw [YoungDiagram.card_frobeniusBot, ← YoungDiagram.card_eq_durfee_add_sum_top_bot]
  let efib := Equiv.sigmaFiberEquiv (fun μ : Mid ↦ μ.1.card)
  have hsig_sum : Summable (fun np : Σ n : ℕ, {μ : Mid // μ.1.card = n} ↦ q ^ (efib np).1.card) :=
    efib.summable_iff.mpr ((e1.symm.summable_iff.mpr hdom_sum).congr hmid_eq)
  have hinj_n : ∀ n : ℕ, Function.Injective
      (fun μ : {μ : Mid // μ.1.card = n} ↦ (⟨n, μ⟩ : Σ n : ℕ, {μ : Mid // μ.1.card = n})) :=
    fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hstep1 : (∑' AB : Dom, q ^ (AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b)) =
      ∑' μ : Mid, q ^ μ.1.card :=
    (e1.symm.tsum_eq (fun AB : Dom ↦
      q ^ (AB.1.2.card + (∑ a ∈ AB.1.1.1, a) + ∑ b ∈ AB.1.2, b))).symm.trans (tsum_congr hmid_eq)
  have hstep2 : (∑' μ : Mid, q ^ μ.1.card) =
      ∑' n : ℕ, ∑' μ : {μ : Mid // μ.1.card = n}, q ^ (efib ⟨n, μ⟩).1.card :=
    (efib.tsum_eq (fun μ : Mid ↦ q ^ μ.1.card)).symm.trans
      (hsig_sum.tsum_sigma' fun n ↦ hsig_sum.comp_injective (hinj_n n))
  rw [hstep1, hstep2]; refine tsum_congr fun n ↦ ?_
  simp_rw [show ∀ μ : {μ : Mid // μ.1.card = n}, q ^ (efib ⟨n, μ⟩).1.card = q ^ n from fun μ ↦ by
    dsimp only [efib, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]; rw [μ.2]]
  rw [(en n).tsum_eq (fun _ : {p : n.Partition // AvoidsFrobPart p j} ↦ q ^ n), tsum_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
private lemma frob_term_eq {q x : ℂ} (hx : x ≠ 0) (A B : Finset ℕ) :
    (x ^ A.card * q ^ (∑ a ∈ A, a)) * ((x⁻¹ * q) ^ B.card * q ^ (∑ b ∈ B, b)) =
      q ^ (B.card + (∑ a ∈ A, a) + ∑ b ∈ B, b) * x ^ ((A.card : ℤ) - B.card) := by
  rw [mul_pow x⁻¹ q B.card, inv_pow, zpow_sub₀ hx, zpow_natCast, zpow_natCast,
    div_eq_mul_inv, pow_add q, pow_add q]; ring
private lemma frob_double_summable (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun AB : {A : Finset ℕ // j ∉ A} × Finset ℕ ↦
      ‖q ^ (AB.2.card + (∑ a ∈ AB.1.1, a) + ∑ b ∈ AB.2, b) *
        x ^ ((AB.1.1.card : ℤ) - AB.2.card)‖ :=
  (summable_mul_of_summable_norm
    ((summable_norm_finset_pow hq x).comp_injective Subtype.val_injective)
    (summable_norm_finset_pow hq (x⁻¹ * q))).norm.congr fun AB ↦
      congrArg norm (frob_term_eq hx AB.1.1 AB.2)
private lemma frobLaurentCoeff_norm_summable (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun m : ℤ ↦ ‖frobLaurentCoeff j q m * x ^ m‖ := by
  simpa only [frobLaurentCoeff_def] using
    (laurent_fiber_tsum (fun AB : {A : Finset ℕ // j ∉ A} × Finset ℕ ↦
        q ^ (AB.2.card + (∑ a ∈ AB.1.1, a) + ∑ b ∈ AB.2, b))
      (fun AB ↦ (AB.1.1.card : ℤ) - AB.2.card) (frob_double_summable j hq hx)).1

/-- Analytic Laurent expansion of `(-x; q)_∞ (-x⁻¹ q; q)_∞ / (1 + x q^j)` via `frobLaurentCoeff`. -/
theorem tsum_frobLaurentCoeff (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hxj : 1 + x * q ^ j ≠ 0) :
    TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q / (1 + x * q ^ j) =
      ∑' m : ℤ, frobLaurentCoeff j q m * x ^ m := by
  have h1 := tsum_finset_avoid_pow j hq hxj
  have h2 := tsum_finset_pow hq (x⁻¹ * q)
  rw [show -(x⁻¹ * q) = -x⁻¹ * q by ring] at h2
  calc TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q / (1 + x * q ^ j)
      = (TauCeti.qPochhammerInf (-x) q / (1 + x * q ^ j)) *
          TauCeti.qPochhammerInf (-x⁻¹ * q) q := by ring
    _ = ∑' AB : {A : Finset ℕ // j ∉ A} × Finset ℕ,
          q ^ (AB.2.card + (∑ a ∈ AB.1.1, a) + ∑ b ∈ AB.2, b) *
            x ^ ((AB.1.1.card : ℤ) - AB.2.card) := by
        rw [← h1, ← h2, tsum_mul_tsum_of_summable_norm
          ((summable_norm_finset_pow hq x).comp_injective Subtype.val_injective)
          (summable_norm_finset_pow hq (x⁻¹ * q))]
        exact tsum_congr fun AB ↦ frob_term_eq hx AB.1.1 AB.2
    _ = ∑' m : ℤ, frobLaurentCoeff j q m * x ^ m := by
        simpa only [frobLaurentCoeff_def] using
          (laurent_fiber_tsum (fun AB : {A : Finset ℕ // j ∉ A} × Finset ℕ ↦
              q ^ (AB.2.card + (∑ a ∈ AB.1.1, a) + ∑ b ∈ AB.2, b))
            (fun AB ↦ (AB.1.1.card : ℤ) - AB.2.card) (frob_double_summable j hq hx)).2

/-- `m`-th Laurent coefficient in `x` from the repaired Jacobi triple product times
`1 / (1 + x q^j)`. -/
noncomputable def jacobiGeomLaurentCoeff (j : ℕ) (q : ℂ) (m : ℤ) : ℂ :=
  1 / TauCeti.qPochhammerInf q q *
    ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((m - r) * (m - r - 1) / 2) * q ^ (j * r)

/-- Definitional unfolding of `jacobiGeomLaurentCoeff`. -/
theorem jacobiGeomLaurentCoeff_def (j : ℕ) (q : ℂ) (m : ℤ) :
    jacobiGeomLaurentCoeff j q m =
      1 / TauCeti.qPochhammerInf q q *
        ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((m - r) * (m - r - 1) / 2) * q ^ (j * r) := by rfl

/-- Evaluation of `jacobiGeomLaurentCoeff` at `m = 0`. -/
theorem jacobiGeomLaurentCoeff_zero (j : ℕ) (q : ℂ) :
    jacobiGeomLaurentCoeff j q 0 =
      1 / TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2 + k * j) := by
  rw [jacobiGeomLaurentCoeff_def]; congr 1; refine tsum_congr fun k ↦ ?_
  have hexp : ((0 : ℤ) - (k : ℤ)) * ((0 : ℤ) - (k : ℤ) - 1) / 2 =
      ((k * (k + 1) / 2 : ℕ) : ℤ) := by
    rw [show ((0 : ℤ) - (k : ℤ)) * ((0 : ℤ) - (k : ℤ) - 1) = ((k * (k + 1) : ℕ) : ℤ) by
      push_cast; ring, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
  rw [hexp, zpow_natCast, mul_assoc, ← pow_add, mul_comm j k]
private lemma jacobiGeom_term_eq (j : ℕ) {q x : ℂ} (hx : x ≠ 0) (k : ℤ) (r : ℕ) :
    (x ^ k * q ^ (k * (k - 1) / 2)) * (-(x * q ^ j)) ^ r =
      ((-1 : ℂ) ^ r * q ^ (k * (k - 1) / 2) * q ^ (j * r)) * x ^ (k + (r : ℤ)) := by
  rw [zpow_add₀ hx, zpow_natCast, neg_eq_neg_one_mul (x * q ^ j), mul_pow, mul_pow, ← pow_mul]; ring
private lemma jacobiGeom_fiber_eq (j : ℕ) (q : ℂ) (m : ℤ) :
    (∑' b : {kr : ℤ × ℕ // kr.1 + kr.2 = m},
        (-1 : ℂ) ^ b.1.2 * q ^ (b.1.1 * (b.1.1 - 1) / 2) * q ^ (j * b.1.2)) =
      ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((m - r) * (m - r - 1) / 2) * q ^ (j * r) := by
  let ef : ℕ ≃ {kr : ℤ × ℕ // kr.1 + kr.2 = m} :=
    { toFun := fun r ↦ ⟨(m - r, r), sub_add_cancel m r⟩
      invFun := fun b ↦ b.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext (by dsimp only at h ⊢; omega) rfl) }
  exact (ef.tsum_eq _).symm
private lemma jacobiGeom_double_summable (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hxj : ‖x * q ^ j‖ < 1) :
    Summable fun kr : ℤ × ℕ ↦
      ‖((-1 : ℂ) ^ kr.2 * q ^ (kr.1 * (kr.1 - 1) / 2) * q ^ (j * kr.2)) *
        x ^ (kr.1 + (kr.2 : ℤ))‖ := by
  have hP₂ : Summable fun r : ℕ ↦ ‖(-(x * q ^ j)) ^ r‖ := by
    simp_rw [norm_pow, norm_neg]; exact summable_geometric_of_lt_one (norm_nonneg _) hxj
  exact (summable_mul_of_summable_norm (summable_norm_jacobi_repaired hq hx) hP₂).norm.congr
    fun ⟨k, r⟩ ↦ congrArg norm (jacobiGeom_term_eq j hx k r)
private lemma jacobiGeomLaurentCoeff_norm_summable (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hxj : ‖x * q ^ j‖ < 1) :
    Summable fun m : ℤ ↦ ‖jacobiGeomLaurentCoeff j q m * x ^ m‖ := by
  refine ((laurent_fiber_tsum
    (fun kr : ℤ × ℕ ↦ (-1 : ℂ) ^ kr.2 * q ^ (kr.1 * (kr.1 - 1) / 2) * q ^ (j * kr.2))
    (fun kr ↦ kr.1 + kr.2) (jacobiGeom_double_summable j hq hx hxj)).1.mul_left
      ‖1 / TauCeti.qPochhammerInf q q‖).congr fun m ↦ ?_
  rw [jacobiGeomLaurentCoeff_def, ← jacobiGeom_fiber_eq j q m, mul_assoc,
    norm_mul (1 / TauCeti.qPochhammerInf q q)]

/-- Analytic Laurent expansion of `(-x; q)_∞ (-x⁻¹ q; q)_∞ / (1 + x q^j)` via
`jacobiGeomLaurentCoeff` for `‖q‖ < 1`, `x ≠ 0`, and `‖x * q ^ j‖ < 1`. -/
theorem tsum_jacobiGeomLaurentCoeff (j : ℕ) {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hxj : ‖x * q ^ j‖ < 1) :
    TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q / (1 + x * q ^ j) =
      ∑' m : ℤ, jacobiGeomLaurentCoeff j q m * x ^ m := by
  have hP₂ : Summable fun r : ℕ ↦ ‖(-(x * q ^ j)) ^ r‖ := by
    simp_rw [norm_pow, norm_neg]; exact summable_geometric_of_lt_one (norm_nonneg _) hxj
  have hgeom : ∑' r : ℕ, (-(x * q ^ j)) ^ r = (1 + x * q ^ j)⁻¹ := by
    have hg := (hasSum_geometric_of_norm_lt_one (by rwa [norm_neg] : ‖-(x * q ^ j)‖ < 1)).tsum_eq
    rwa [sub_neg_eq_add] at hg
  calc TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf (-x⁻¹ * q) q / (1 + x * q ^ j)
      = (1 / TauCeti.qPochhammerInf q q) * ∑' kr : ℤ × ℕ,
          ((-1 : ℂ) ^ kr.2 * q ^ (kr.1 * (kr.1 - 1) / 2) * q ^ (j * kr.2)) *
            x ^ (kr.1 + (kr.2 : ℤ)) := by
        rw [jacobi_triple_product_repaired hq hx, div_eq_mul_inv, ← hgeom, mul_assoc,
          tsum_mul_tsum_of_summable_norm (summable_norm_jacobi_repaired hq hx) hP₂]
        congr 1; exact tsum_congr fun ⟨k, r⟩ ↦ jacobiGeom_term_eq j hx k r
    _ = ∑' m : ℤ, jacobiGeomLaurentCoeff j q m * x ^ m := by
        rw [(laurent_fiber_tsum
            (fun kr : ℤ × ℕ ↦ (-1 : ℂ) ^ kr.2 * q ^ (kr.1 * (kr.1 - 1) / 2) * q ^ (j * kr.2))
            (fun kr ↦ kr.1 + kr.2) (jacobiGeom_double_summable j hq hx hxj)).2, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by
          rw [jacobiGeom_fiber_eq j q m, jacobiGeomLaurentCoeff_def, mul_assoc]

/-- **Frobenius arm-avoidance generating series** for `‖q‖ < 1`. -/
theorem avoidsFrob_genFun (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | AvoidsFrobPart p j} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2 + k * j) := by
  have hqj : ∀ {z : ℂ}, ‖z‖ = 1 / 2 → ‖z * q ^ j‖ < 1 := fun {z} hz ↦ by
    rw [norm_mul, hz, norm_pow]
    exact (mul_le_mul le_rfl (pow_le_one₀ (norm_nonneg q) hq.le)
      (pow_nonneg (norm_nonneg q) j) (by norm_num)).trans_lt (by norm_num)
  have half_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have heq0 := eq_of_laurent_half_eq (frobLaurentCoeff_norm_summable j hq half_ne)
    (jacobiGeomLaurentCoeff_norm_summable j hq half_ne (hqj (by norm_num)))
    (fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have hxj_lt := hqj hx
      have hxj_ne : 1 + x * q ^ j ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        rw [norm_neg, norm_one] at hn; linarith
      rw [← tsum_frobLaurentCoeff j hq hx0 hxj_ne, ← tsum_jacobiGeomLaurentCoeff j hq hx0 hxj_lt]) 0
  rwa [frobLaurentCoeff_zero_eq_avoidsFrob_tsum j hq, jacobiGeomLaurentCoeff_zero j q] at heq0

/-! ### Formal `[x^0]` Extraction in `(ℤ⸨X⸩)⟦X⟧` and `PowerSeries ℤ` Generating Series -/

/-- Formal `[x^0]` coefficient-extraction linear map `(ℤ⸨X⸩)⟦X⟧ →ₗ[ℤ] ℤ⟦X⟧`. -/
noncomputable def coeffXZero : (LaurentSeries ℤ)⟦X⟧ →ₗ[ℤ] ℤ⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).coeff 0
  map_add' F G := by ext n; simp
  map_smul' c F := by
    ext n; simp only [RingHom.id_apply, map_zsmul, PowerSeries.coeff_mk, HahnSeries.coeff_smul]

/-- Definitional unfolding of `coeffXZero`. -/
theorem coeffXZero_def (F : (LaurentSeries ℤ)⟦X⟧) :
    coeffXZero F = PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).coeff 0 := by rfl

/-- Coefficient evaluation of `coeffXZero`. -/
@[simp, grind =]
theorem coeff_coeffXZero (F : (LaurentSeries ℤ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (coeffXZero F) = (PowerSeries.coeff n F).coeff 0 := by
  rw [coeffXZero_def, PowerSeries.coeff_mk]

/-- Formal $q$-series `(-x; q)_∞` in `(ℤ⸨X⸩)⟦X⟧` where `x = HahnSeries.single 1 1` and `q = X`. -/
noncomputable def negXQSeries : (LaurentSeries ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n
    (∏ a ∈ Finset.range (n + 1),
      (1 + PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ a))

/-- Definitional unfolding of `negXQSeries`. -/
theorem negXQSeries_def :
    negXQSeries = PowerSeries.mk fun n ↦ PowerSeries.coeff n
      (∏ a ∈ Finset.range (n + 1),
        (1 + PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ a)) := by rfl

/-- Formal $q$-series `(-x⁻¹ q; q)_∞` in `(ℤ⸨X⸩)⟦X⟧` where `x⁻¹ = HahnSeries.single (-1) 1`. -/
noncomputable def negXInvQSeries : (LaurentSeries ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n
    (∏ b ∈ Finset.range n,
      (1 + PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ (b + 1)))

/-- Definitional unfolding of `negXInvQSeries`. -/
theorem negXInvQSeries_def :
    negXInvQSeries = PowerSeries.mk fun n ↦ PowerSeries.coeff n
      (∏ b ∈ Finset.range n,
        (1 + PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ (b + 1))) := by
  rfl
private lemma isUnit_one_add_single_X_pow (j : ℕ) :
    IsUnit (1 + PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ j :
      (LaurentSeries ℤ)⟦X⟧) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, mul_one, PowerSeries.isUnit_iff_constantCoeff]
    simpa only [map_add, map_one, PowerSeries.constantCoeff_C, HahnSeries.ofPowerSeries_X] using
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
        IsUnit (1 + PowerSeries.X : ℤ⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ ℤ)
  · rw [PowerSeries.isUnit_iff_constantCoeff]; simp [zero_pow hj.ne']

/-- Formal inverse `1 / (1 + x q^j)` in `(ℤ⸨X⸩)⟦X⟧` for any `j : ℕ`. -/
noncomputable def invOneAddXQPow (j : ℕ) : (LaurentSeries ℤ)⟦X⟧ :=
  ↑(isUnit_one_add_single_X_pow j).unit⁻¹

/-- `invOneAddXQPow j` is the exact multiplicative inverse of `1 + x q^j` in `(ℤ⸨X⸩)⟦X⟧`. -/
theorem one_add_mul_invOneAddXQPow (j : ℕ) :
    (1 + PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℤ)) * PowerSeries.X ^ j) *
      invOneAddXQPow j = 1 :=
  (isUnit_one_add_single_X_pow j).mul_val_inv

/-- Formal generating series $\sum_{n \ge 0} \#\mathcal{M}_j(n)\, X^n$ in `ℤ⟦X⟧`. -/
noncomputable def oddMexPowerSeries (j : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#{p : n.Partition | IsOddMexPart p j} : ℤ)

/-- Definitional unfolding of `oddMexPowerSeries`. -/
theorem oddMexPowerSeries_def (j : ℕ) :
    oddMexPowerSeries j = PowerSeries.mk fun n ↦ (#{p : n.Partition | IsOddMexPart p j} : ℤ) := by
  rfl

/-- Coefficient evaluation of `oddMexPowerSeries`. -/
@[simp, grind =]
theorem coeff_oddMexPowerSeries (j n : ℕ) :
    PowerSeries.coeff n (oddMexPowerSeries j) = (#{p : n.Partition | IsOddMexPart p j} : ℤ) := by
  rw [oddMexPowerSeries_def, PowerSeries.coeff_mk]

/-- Formal generating series $\sum_{n \ge 0} \#\mathcal{F}_j(n)\, X^n$ in `ℤ⟦X⟧`. -/
def avoidsFrobPowerSeries (j : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#{p : n.Partition | AvoidsFrobPart p j} : ℤ)

/-- Definitional unfolding of `avoidsFrobPowerSeries`. -/
theorem avoidsFrobPowerSeries_def (j : ℕ) :
    avoidsFrobPowerSeries j =
      PowerSeries.mk fun n ↦ (#{p : n.Partition | AvoidsFrobPart p j} : ℤ) := by rfl

/-- Coefficient evaluation of `avoidsFrobPowerSeries`. -/
@[simp, grind =]
theorem coeff_avoidsFrobPowerSeries (j n : ℕ) :
    PowerSeries.coeff n (avoidsFrobPowerSeries j) =
      (#{p : n.Partition | AvoidsFrobPart p j} : ℤ) := by
  rw [avoidsFrobPowerSeries_def, PowerSeries.coeff_mk]
private lemma dvd_prod_one_add_sub_one {R : Type*} [CommRing R] (T : Finset ℕ) (f : ℕ → R)
    {d : R} (hd : ∀ i ∈ T, d ∣ f i) : d ∣ (∏ i ∈ T, (1 + f i)) - 1 := by
  classical
  rw [Finset.prod_one_add, ← Finset.add_sum_erase T.powerset _ (Finset.empty_mem_powerset T),
    Finset.prod_empty, add_sub_cancel_left]
  refine Finset.dvd_sum fun A hA ↦ ?_
  obtain ⟨hAne, hAsub⟩ := Finset.mem_erase.mp hA
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
  exact (hd a (Finset.mem_powerset.mp hAsub ha)).trans (Finset.dvd_prod_of_mem f ha)
private lemma dvd_mk_sub_prod (M n : ℕ) (f : ℕ → (LaurentSeries ℤ)⟦X⟧) (g : ℕ → ℕ)
    (hsub : ∀ k ≤ n, g k ≤ M)
    (hd : ∀ k ≤ n, ∀ a, g k ≤ a → a < M → PowerSeries.X ^ (k + 1) ∣ f a) :
    PowerSeries.X ^ (n + 1) ∣
      (PowerSeries.mk fun k ↦ PowerSeries.coeff k (∏ a ∈ Finset.range (g k), (1 + f a))) -
        ∏ a ∈ Finset.range M, (1 + f a) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  have hprod_dvd : PowerSeries.X ^ (k + 1) ∣
      (∏ a ∈ Finset.range M, (1 + f a)) - ∏ a ∈ Finset.range (g k), (1 + f a) := by
    rw [← Finset.prod_sdiff (Finset.range_mono (hsub k (Nat.lt_succ_iff.mp hk)))]
    set R := ∏ a ∈ Finset.range M \ Finset.range (g k), (1 + f a)
    set L := ∏ a ∈ Finset.range (g k), (1 + f a)
    rw [show R * L - L = (R - 1) * L by ring]
    refine dvd_mul_of_dvd_left (dvd_prod_one_add_sub_one _ _ fun a ha ↦ ?_) L
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at ha
    exact hd k (Nat.lt_succ_iff.mp hk) a ha.2 ha.1
  exact (sub_eq_zero.mp (by
    rw [← map_sub]; exact PowerSeries.X_pow_dvd_iff.mp hprod_dvd k (Nat.lt_succ_self k))).symm
private lemma prod_one_add_cx_pow (S : Finset ℕ) (s : ℤ) (sh : ℕ → ℕ) :
    ∏ i ∈ S, (1 + PowerSeries.C (HahnSeries.single s (1 : ℤ)) * PowerSeries.X ^ (sh i)) =
      ∑ A ∈ S.powerset,
        PowerSeries.C (HahnSeries.single ((A.card : ℤ) * s) (1 : ℤ)) *
          PowerSeries.X ^ (∑ i ∈ A, sh i) := by
  rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← map_pow,
    HahnSeries.single_pow, one_pow, nsmul_eq_mul]

/-- Formal `[x^0]` extraction identity in `(ℤ⸨X⸩)⟦X⟧` for `avoidsFrobPowerSeries`. -/
theorem coeffXZero_frob_product_eq_avoidsFrobPowerSeries (j : ℕ) :
    coeffXZero (negXQSeries * negXInvQSeries * invOneAddXQPow j) = avoidsFrobPowerSeries j := by
  ext n; rw [coeff_coeffXZero, coeff_avoidsFrobPowerSeries]
  let M : ℕ := max (n + 1) (j + 1)
  let xL : LaurentSeries ℤ := HahnSeries.single 1 1
  let xiL : LaurentSeries ℤ := HahnSeries.single (-1) 1
  let P₁ : (LaurentSeries ℤ)⟦X⟧ :=
    ∏ a ∈ (Finset.range M).erase j, (1 + PowerSeries.C xL * PowerSeries.X ^ a)
  let P₂ : (LaurentSeries ℤ)⟦X⟧ :=
    ∏ b ∈ Finset.range n, (1 + PowerSeries.C xiL * PowerSeries.X ^ (b + 1))
  have hdvd_A : PowerSeries.X ^ (n + 1) ∣
      negXQSeries - ∏ a ∈ Finset.range M, (1 + PowerSeries.C xL * PowerSeries.X ^ a) := by
    rw [negXQSeries_def]
    exact dvd_mk_sub_prod M n (fun a ↦ PowerSeries.C xL * PowerSeries.X ^ a) (· + 1)
      (fun _ _ ↦ by dsimp only [M]; omega)
      (fun _ _ _ hga _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hga) _)
  have hdvd_B : PowerSeries.X ^ (n + 1) ∣ negXInvQSeries - P₂ := by
    rw [negXInvQSeries_def]
    exact dvd_mk_sub_prod n n (fun b ↦ PowerSeries.C xiL * PowerSeries.X ^ (b + 1)) id
      (fun _ hk ↦ hk) (fun _ _ _ hgb _ ↦ dvd_mul_of_dvd_right
        (pow_dvd_pow PowerSeries.X (by dsimp only [id] at hgb; omega)) _)
  set u : (LaurentSeries ℤ)⟦X⟧ := 1 + PowerSeries.C xL * PowerSeries.X ^ j
  set v : (LaurentSeries ℤ)⟦X⟧ := invOneAddXQPow j
  have hfac_M : (∏ a ∈ Finset.range M, (1 + PowerSeries.C xL * PowerSeries.X ^ a)) = u * P₁ :=
    (Finset.mul_prod_erase (Finset.range M) (fun a ↦ 1 + PowerSeries.C xL * PowerSeries.X ^ a)
      (Finset.mem_range.mpr (by dsimp only [M]; omega))).symm
  have hdvd_tot : PowerSeries.X ^ (n + 1) ∣ negXQSeries * negXInvQSeries * v - P₁ * P₂ := by
    have heq : negXQSeries * negXInvQSeries * v - P₁ * P₂ =
        (negXQSeries - u * P₁) * (negXInvQSeries * v) + P₁ * (negXInvQSeries - P₂) := by
      linear_combination (P₁ * negXInvQSeries) * one_add_mul_invOneAddXQPow j
    rw [heq, ← hfac_M]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_A _) (dvd_mul_of_dvd_right hdvd_B _)
  rw [show PowerSeries.coeff n (negXQSeries * negXInvQSeries * v) = PowerSeries.coeff n (P₁ * P₂)
    from sub_eq_zero.mp (by
      rw [← map_sub]; exact PowerSeries.X_pow_dvd_iff.mp hdvd_tot n (by omega)),
    show P₁ = ∑ A ∈ ((Finset.range M).erase j).powerset,
      PowerSeries.C (HahnSeries.single (A.card : ℤ) (1 : ℤ)) * PowerSeries.X ^ (∑ a ∈ A, a) by
      simpa [P₁, xL] using prod_one_add_cx_pow ((Finset.range M).erase j) 1 id,
    show P₂ = ∑ B ∈ (Finset.range n).powerset,
      PowerSeries.C (HahnSeries.single (-(B.card : ℤ)) (1 : ℤ)) *
        PowerSeries.X ^ (∑ b ∈ B, (b + 1)) by
      simpa [P₂, xiL] using prod_one_add_cx_pow (Finset.range n) (-1) (· + 1),
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, HahnSeries.coeff_sum]; rw [← Finset.sum_product']
  let cond (AB : Finset ℕ × Finset ℕ) : Prop :=
    AB.1.card = AB.2.card ∧ AB.2.card + (∑ a ∈ AB.1, a) + (∑ b ∈ AB.2, b) = n
  have hterm_AB : ∀ AB ∈ ((Finset.range M).erase j).powerset ×ˢ (Finset.range n).powerset,
      (PowerSeries.coeff n
        ((PowerSeries.C (HahnSeries.single (AB.1.card : ℤ) (1 : ℤ)) *
            PowerSeries.X ^ (∑ a ∈ AB.1, a)) *
          (PowerSeries.C (HahnSeries.single (-(AB.2.card : ℤ)) (1 : ℤ)) *
            PowerSeries.X ^ (∑ b ∈ AB.2, (b + 1))))).coeff 0 =
        if cond AB then (1 : ℤ) else 0 := fun AB _ ↦ by
    have hsum_b : ∑ b ∈ AB.2, (b + 1) = (∑ b ∈ AB.2, b) + AB.2.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hmul_c : (PowerSeries.C (HahnSeries.single (AB.1.card : ℤ) (1 : ℤ)) *
          PowerSeries.X ^ (∑ a ∈ AB.1, a)) *
        (PowerSeries.C (HahnSeries.single (-(AB.2.card : ℤ)) (1 : ℤ)) *
          PowerSeries.X ^ (∑ b ∈ AB.2, (b + 1))) =
        PowerSeries.C (HahnSeries.single ((AB.1.card : ℤ) - AB.2.card) (1 : ℤ)) *
          PowerSeries.X ^ (AB.2.card + (∑ a ∈ AB.1, a) + ∑ b ∈ AB.2, b) := by
      calc _ = PowerSeries.C (HahnSeries.single (AB.1.card : ℤ) (1 : ℤ) *
              HahnSeries.single (-(AB.2.card : ℤ)) (1 : ℤ)) *
            (PowerSeries.X ^ (∑ a ∈ AB.1, a) * PowerSeries.X ^ (∑ b ∈ AB.2, (b + 1))) := by
            rw [map_mul]; ring
        _ = _ := by
            rw [HahnSeries.single_mul_single, one_mul, ← sub_eq_add_neg, ← pow_add, hsum_b,
              show (∑ a ∈ AB.1, a) + ((∑ b ∈ AB.2, b) + AB.2.card) =
                AB.2.card + (∑ a ∈ AB.1, a) + ∑ b ∈ AB.2, b by omega]
    rw [hmul_c, PowerSeries.coeff_C_mul_X_pow]; dsimp only [cond]
    split_ifs with hw hcd hcd
    · rw [hcd.1, sub_self, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne fun h0 ↦ hcd ⟨by omega, hw.symm⟩
    · exact (hw hcd.2.symm).elim
    · exact HahnSeries.coeff_zero
  rw [Finset.sum_congr rfl hterm_AB, Finset.sum_boole]; congr 1
  refine Finset.card_bij
    (fun AB hAB ↦
      (YoungDiagram.ofFrobeniusSets AB.1 AB.2 (Finset.mem_filter.mp hAB).2.1).toPartition
        (by have hm := (Finset.mem_filter.mp hAB).2
            rw [YoungDiagram.card_ofFrobeniusSets, hm.1, hm.2]))
    (fun AB hAB ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hAB
    obtain ⟨hA, _⟩ := Finset.mem_product.mp hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [avoidsFrobPart_toPartition, YoungDiagram.avoidsFrobeniusTop_iff,
      YoungDiagram.frobeniusTop_ofFrobeniusSets]
    exact fun hjA ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA hjA)).1 rfl
  · have hdiag := congrArg YoungDiagram.ofPartition heq
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at hdiag
    have htop := congrArg YoungDiagram.frobeniusTop hdiag
    have hbot := congrArg YoungDiagram.frobeniusBot hdiag
    rw [YoungDiagram.frobeniusTop_ofFrobeniusSets,
      YoungDiagram.frobeniusTop_ofFrobeniusSets] at htop
    rw [YoungDiagram.frobeniusBot_ofFrobeniusSets,
      YoungDiagram.frobeniusBot_ofFrobeniusSets] at hbot
    exact Prod.ext htop hbot
  · rw [Finset.mem_filter] at hp; let μ := YoungDiagram.ofPartition p
    have hcard_eq : μ.frobeniusTop.card = μ.frobeniusBot.card := by
      rw [YoungDiagram.card_frobeniusTop, YoungDiagram.card_frobeniusBot]
    have hw : μ.frobeniusBot.card + (∑ a ∈ μ.frobeniusTop, a) + (∑ b ∈ μ.frobeniusBot, b) = n := by
      rw [YoungDiagram.card_frobeniusBot, ← YoungDiagram.card_eq_durfee_add_sum_top_bot,
        YoungDiagram.card_ofPartition]
    refine ⟨(μ.frobeniusTop, μ.frobeniusBot), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩,
        Finset.mem_powerset.mpr fun b hb ↦ Finset.mem_range.mpr ?_⟩, hcard_eq, hw⟩, ?_⟩
    · rintro rfl; exact avoidsFrobPart_iff.mp hp.2 ha
    · have ha_le := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha
      exact Finset.mem_range.mpr (by dsimp only [M, id] at ha_le ⊢; omega)
    · have hb_pos : 0 < μ.frobeniusBot.card := Finset.card_pos.mpr ⟨b, hb⟩
      have hb_le := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hb
      dsimp only [id] at hb_le; omega
    · apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]; exact YoungDiagram.ofFrobeniusSets_frobenius μ

/-! ### Equality of Generating Series and Analytic Proofs at Fixed Weight -/

/-- Equality of the $\mathcal{M}_j$ and $\mathcal{F}_j$ generating series (`‖q‖ < 1`). -/
theorem oddMex_genFun_eq_avoidsFrob_genFun (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | IsOddMexPart p j} : ℂ) * q ^ n) =
      ∑' n : ℕ, (#{p : n.Partition | AvoidsFrobPart p j} : ℂ) * q ^ n := by
  rw [oddMex_genFun j hq, avoidsFrob_genFun j hq]; congr 2; ext1 k; rw [mul_comm j k]

/-- **Analytic proof of the odd-$j$-mex / Frobenius-avoidance identity** at fixed weight `n`. -/
theorem analytic_thm_mainbis (j n : ℕ) :
    #{p : n.Partition | IsOddMexPart p j} = #{p : n.Partition | AvoidsFrobPart p j} := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact Nat.cast_injective (R := ℂ) <| eq_of_powerSeries_lt_one_eq
    (summable_norm_oddMexGenTerm j hhalf) (summable_norm_avoidsFrobGenTerm j hhalf)
    (fun _ hq ↦ oddMex_genFun_eq_avoidsFrob_genFun j hq) n

/-- Equality of `oddMexPowerSeries j` and `avoidsFrobPowerSeries j` in `ℤ⟦X⟧`. -/
theorem oddMexPowerSeries_eq_avoidsFrobPowerSeries (j : ℕ) :
    oddMexPowerSeries j = avoidsFrobPowerSeries j := by
  ext n; rw [coeff_oddMexPowerSeries, coeff_avoidsFrobPowerSeries, analytic_thm_mainbis]

/-- Equality of the complementary analytic generating series on `‖q‖ < 1`. -/
theorem not_oddMex_genFun_eq_not_avoidsFrob_genFun (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#{p : n.Partition | ¬ IsOddMexPart p j} : ℂ) * q ^ n) =
      ∑' n : ℕ, (#{p : n.Partition | ¬ AvoidsFrobPart p j} : ℂ) * q ^ n := by
  have hall : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n :=
    Summable.of_norm ((summable_card_partition_mul_pow (norm_nonneg q) hq).congr fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow])
  have hsub : ∀ (P : ∀ n, n.Partition → Prop) [∀ n, DecidablePred (P n)] (n : ℕ),
      (#{p : n.Partition | ¬ P n p} : ℂ) * q ^ n =
        (Fintype.card n.Partition : ℂ) * q ^ n - (#{p : n.Partition | P n p} : ℂ) * q ^ n :=
      fun P _ n ↦ by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n.Partition))
      (P n)
    rw [Finset.card_univ] at hcard
    have hcast : (Fintype.card n.Partition : ℂ) =
        (#{p : n.Partition | P n p} : ℂ) + (#{p : n.Partition | ¬ P n p} : ℂ) := by
      exact_mod_cast hcard.symm
    rw [hcast]; ring
  simp_rw [hsub (fun _ p ↦ IsOddMexPart p j), hsub (fun _ p ↦ AvoidsFrobPart p j)]
  rw [hall.tsum_sub (summable_oddMexGenTerm j hq),
    hall.tsum_sub (summable_avoidsFrobGenTerm j hq), oddMex_genFun_eq_avoidsFrob_genFun j hq]

/-- **Analytic proof of the complementary even-$j$-mex / Frobenius-hit identity** at weight `n`. -/
theorem analytic_cor_mainbis (j n : ℕ) :
    #{p : n.Partition | ¬ IsOddMexPart p j} = #{p : n.Partition | ¬ AvoidsFrobPart p j} := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n.Partition))
    (fun p ↦ IsOddMexPart p j)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n.Partition))
    (fun p ↦ AvoidsFrobPart p j)
  have := analytic_thm_mainbis j n; omega

end Papers.arxiv_2203_04267
