module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06486.Defs
public import Papers.arxiv_2207_06486.EvenHooks
public import Papers.arxiv_2207_06486.ThreeHooksPMF
public import Papers.arxiv_2207_06486.DistributionLimit

/-!
# Formalization Notes: Counterexamples and Non-Vacuity Witnesses

This module formalizes canonical-carrier counterexamples for the source divergences documented in
`README.md` for Lang–Wan–Xu (`arXiv:2207.06486v2`, `hooklengthdistributionsv2.tex`) and provides a
joint intended-domain non-vacuity check under standard Lean axioms:

1. **Erratum 1 (Section 2, ordered tuples vs unordered multisets of partitions)**:
   `erratum_coloredPartition_multiset_counterexample`.
2. **Erratum 2 (Theorem 1.3(a), $t = 2$ endpoint $m = 0$ at triangular $n$)**:
   `erratum_t2_endpoint_counterexample`.
3. **Erratum 3 (Theorem 1.4(a,b), $t = 3$ endpoint $m = 0$ and negative-$x$ support of $g_3$)**:
   `erratum_t3_endpoint_counterexample`, `erratum_t3_neg_limit_counterexample`.
4. **Erratum 4 (Remark on $3$-core parity and factorization $k = r_1^2 r_2$)**:
   `erratum_charSum_odd_counterexample`, `erratum_charSum_factorization_counterexample`.
5. **Erratum 5 (Theorem 1.5(a), $t = 2$ mode formula exceeds $\lfloor n/2 \rfloor$)**:
   `erratum_t2_mode_exceeds_bound`.
6. **Erratum 6 (Theorem 1.5(b) and Section 3, CDF limit sign flip and missing `i`)**:
   `paperCDFClaim`, `erratum_cdf_limit_t3_x1_counterexample`,
   `erratum_cdf_limit_t3_x0_counterexample`, `erratum_shifted_charFun_missing_I_counterexample`.
7. **Joint intended-domain non-vacuity witness**:
   `joint_intended_domain_nonvacuity`.

## Main declarations

- `erratum_coloredPartition_multiset_counterexample`.
- `erratum_t2_endpoint_counterexample`, `erratum_t3_endpoint_counterexample`,
  `erratum_t3_neg_limit_counterexample`.
- `erratum_charSum_odd_counterexample`, `erratum_charSum_factorization_counterexample`.
- `erratum_t2_mode_exceeds_bound`.
- `paperCDFClaim`, `erratum_cdf_limit_t3_x1_counterexample`,
  `erratum_cdf_limit_t3_x0_counterexample`, `erratum_shifted_charFun_missing_I_counterexample`.
- `joint_intended_domain_nonvacuity`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- Section 2 (`\label{eqn:tcolored_gf}`, lines 420–425):
  `erratum_coloredPartition_multiset_counterexample`.
- Theorem 1.3(a) (`\label{intro_thm:pmf_no_converge}`, lines 318–320):
  `erratum_t2_endpoint_counterexample`.
- Theorem 1.4(a,b) (`\label{intro_thm:pmf_converge_t3}`, lines 346–351):
  `erratum_t3_endpoint_counterexample`, `erratum_t3_neg_limit_counterexample`.
- Remark (line 574):
  `erratum_charSum_odd_counterexample`, `erratum_charSum_factorization_counterexample`.
- Theorem 1.5(a) (`\label{intro_thm:convergence_in_distribution}`, line 385):
  `erratum_t2_mode_exceeds_bound`.
- Theorem 1.5(b) (line 386) and Section 3 (line 639):
  `paperCDFClaim`, `erratum_cdf_limit_t3_x1_counterexample`,
  `erratum_cdf_limit_t3_x0_counterexample`, `erratum_shifted_charFun_missing_I_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2207_06486

/-! ### Erratum 1: Ordered tuples vs unordered multisets of partitions -/

private lemma partition_zero_parts (p : (0 : ℕ).Partition) : p.parts = 0 := by
  refine Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hpos : 0 < x := p.parts_pos hx
  have hle : x ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
  rw [p.parts_sum] at hle
  omega

private lemma subsingleton_partition_zero : Subsingleton (0 : ℕ).Partition :=
  ⟨fun p q ↦ Nat.Partition.ext ((partition_zero_parts p).trans (partition_zero_parts q).symm)⟩

private lemma partition_one_parts (p : (1 : ℕ).Partition) : p.parts = {1} := by
  have hall : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
    have hpos : 0 < x := p.parts_pos hx
    have hle : x ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
    rw [p.parts_sum] at hle
    omega
  have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
    Multiset.eq_replicate_card.mpr hall
  have hcard : p.parts.card = 1 := by
    have hsum := p.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact hsum
  rw [hrep, hcard, Multiset.replicate_one]

private lemma subsingleton_partition_one : Subsingleton (1 : ℕ).Partition :=
  ⟨fun p q ↦ Nat.Partition.ext ((partition_one_parts p).trans (partition_one_parts q).symm)⟩

private lemma unorderedTwoPartSumOne_eq_default
    (s : {s : Multiset (Σ k : ℕ, k.Partition) // s.card = 2 ∧ (s.map Sigma.fst).sum = 1}) :
    s = ⟨{⟨1, Nat.Partition.indiscrete 1⟩, ⟨0, Nat.Partition.indiscrete 0⟩}, by simp⟩ := by
  rcases s with ⟨s, hcard, hsum⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
  have hab : a.1 + b.1 = 1 := by
    simpa [Multiset.insert_eq_cons] using hsum
  have h1 : ∀ p : (1 : ℕ).Partition, p = Nat.Partition.indiscrete 1 :=
    fun p ↦ subsingleton_partition_one.elim p _
  have h0 : ∀ p : (0 : ℕ).Partition, p = Nat.Partition.indiscrete 0 :=
    fun p ↦ subsingleton_partition_zero.elim p _
  rcases (by omega : (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 1)) with
    ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
  · rcases a with ⟨ka, pa⟩
    rcases b with ⟨kb, pb⟩
    dsimp only at ha1 hb0
    subst ha1 hb0
    rw [h1 pa, h0 pb]
  · rcases a with ⟨ka, pa⟩
    rcases b with ⟨kb, pb⟩
    dsimp only at ha0 hb1
    subst ha0 hb1
    rw [h0 pa, h1 pb]
    ext1
    exact Multiset.pair_comm _ _

/-- **Erratum 1 (Section 2, lines 420–425)**: the number of unordered multisets of $2$ integer
partitions of total weight $1$ is $1$, whereas the generating-function count
`Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 1)` of ordered $2$-colored partitions of
$1$ equals $2$. -/
theorem erratum_coloredPartition_multiset_counterexample :
    Nat.card {s : Multiset (Σ k : ℕ, k.Partition) // s.card = 2 ∧ (s.map Sigma.fst).sum = 1} =
        1 ∧
      Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 1) = 2 ∧
      Nat.card {s : Multiset (Σ k : ℕ, k.Partition) // s.card = 2 ∧ (s.map Sigma.fst).sum = 1} ≠
        Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 1) := by
  have h1 : Nat.card {s : Multiset (Σ k : ℕ, k.Partition) //
      s.card = 2 ∧ (s.map Sigma.fst).sum = 1} = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ ?_⟩, ⟨?_⟩⟩
    · exact (unorderedTwoPartSumOne_eq_default x).trans
        (unorderedTwoPartSumOne_eq_default y).symm
    · exact ⟨{⟨1, Nat.Partition.indiscrete 1⟩, ⟨0, Nat.Partition.indiscrete 0⟩}, by simp⟩
  have h2 : Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 1) = 2 := by
    rw [Combinatorics.card_coloredPartition, Combinatorics.weightedPartitionCount_one]
  exact ⟨h1, h2, by omega⟩

/-! ### Erratum 2: $t = 2$ endpoint $m = 0$ at triangular $n = 3$ -/

/-- **Erratum 2 (Theorem 1.3(a), lines 318–320)**: at the triangular number $n = 3$ and right
endpoint $x = \pi$ (corresponding to $m = 0$), we have $x \in \mathcal{S}_{2; 3}$,
`scaledSupportIndex 2 3 x = 0`, and $f_{2; 3}(x) > 0$, whereas the continuous curve $h_{2; 3}(x)$
vanishes because its denominator contains $0^{5/4} = 0$. Hence `scaledHookDivPMF 2 3 x` cannot
equal `h2Approx 3 x * (1 + β)` for any `β : ℝ`. -/
theorem erratum_t2_endpoint_counterexample :
    1 ≤ (3 : ℕ) ∧
      Real.pi ∈ scaledSupportDomain 2 3 ∧
      scaledSupportIndex 2 3 Real.pi = 0 ∧
      0 < scaledHookDivPMF 2 3 Real.pi ∧
      h2Approx 3 Real.pi = 0 ∧
      ∀ β : ℝ, scaledHookDivPMF 2 3 Real.pi ≠ h2Approx 3 Real.pi * (1 + β) := by
  have hx_eq : (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * ((0 : ℕ) : ℝ)) * Real.pi /
      Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) = Real.pi := by
    have h9 : Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) = 3 := by
      simp only [Nat.cast_ofNat]
      rw [show (3 : ℝ) * (2 - 1) * 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    norm_num
  have hmem : Real.pi ∈ scaledSupportDomain 2 3 := by
    rw [← hx_eq]
    exact div_mem_scaledSupportDomain (by decide : 2 ≤ 2) (by decide : 1 ≤ 3) (Nat.zero_le _)
  have hidx : scaledSupportIndex 2 3 Real.pi = 0 := by
    rw [← hx_eq]
    exact scaledSupportIndex_div (by decide : 2 ≤ 2) (by decide : 1 ≤ 3) 0
  have hpmf_pos : 0 < scaledHookDivPMF 2 3 Real.pi := by
    rw [← hx_eq, scaledHookDivPMF_div (by decide : 2 ≤ 2) (by decide : 1 ≤ 3) 0]
    have hnum_pos : (0 : ℝ) < (Nat.Partition.numPartitionsWithHookDivCount 2 0 3 : ℝ) := by
      rw [Nat.Partition.numPartitionsWithHookDivCount_zero_mid,
        Nat.Partition.numPCorePartitions_two_witnesses.1]
      norm_num
    have hcard_pos : (0 : ℝ) < (Fintype.card (3 : ℕ).Partition : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfac_pos :
        0 < Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) /
          (((2 : ℕ) : ℝ) * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
    exact mul_pos hfac_pos (div_pos hnum_pos hcard_pos)
  have hh2 : h2Approx 3 Real.pi = 0 := by
    rw [h2Approx_apply]
    have hden : ((3 : ℕ) : ℝ) / 2 - Real.sqrt (3 * ((3 : ℕ) : ℝ)) / (2 * Real.pi) * Real.pi =
        0 := by
      have h9 : Real.sqrt (3 * ((3 : ℕ) : ℝ)) = 3 := by
        rw [Nat.cast_ofNat, show (3 : ℝ) * 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      field_simp [Real.pi_pos.ne']
      ring
    rw [hden, Real.zero_rpow (by norm_num), mul_zero, div_zero]
  refine ⟨by decide, hmem, hidx, hpmf_pos, hh2, fun β h ↦ ?_⟩
  rw [hh2, zero_mul] at h
  exact hpmf_pos.ne' h

/-! ### Erratum 3: $t = 3$ endpoint $m = 0$ and negative-$x$ support of $g_3$ -/

/-- **Erratum 3(a) (Theorem 1.4(a), lines 346–350)**: at $n = 1$ and right endpoint
$x = \pi / \sqrt{6}$ (corresponding to $m = 0$), we have $x \in \mathcal{S}_{3; 1}$,
`scaledSupportIndex 3 1 x = 0`, and $f_{3; 1}(x) > 0$, whereas $h_{3; 1}(x) = 0$ because its
denominator contains $0^{3/2} = 0$. Hence `scaledHookDivPMF 3 1 x` cannot equal
`(α : ℝ) * h3Approx 1 x * (1 + β)` for any `α : ℕ` and `β : ℝ`. -/
theorem erratum_t3_endpoint_counterexample :
    1 ≤ (1 : ℕ) ∧
      Real.pi / Real.sqrt 6 ∈ scaledSupportDomain 3 1 ∧
      scaledSupportIndex 3 1 (Real.pi / Real.sqrt 6) = 0 ∧
      0 < scaledHookDivPMF 3 1 (Real.pi / Real.sqrt 6) ∧
      h3Approx 1 (Real.pi / Real.sqrt 6) = 0 ∧
      ∀ (α : ℕ) (β : ℝ),
        scaledHookDivPMF 3 1 (Real.pi / Real.sqrt 6) ≠
          (α : ℝ) * h3Approx 1 (Real.pi / Real.sqrt 6) * (1 + β) := by
  have hx_eq : (((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * ((0 : ℕ) : ℝ)) * Real.pi /
      Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ)) = Real.pi / Real.sqrt 6 := by
    rw [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat,
      show (3 : ℝ) * ((3 : ℝ) - 1) * 1 = 6 by norm_num]
    ring
  have hmem : Real.pi / Real.sqrt 6 ∈ scaledSupportDomain 3 1 := by
    rw [← hx_eq]
    exact div_mem_scaledSupportDomain (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) (Nat.zero_le _)
  have hidx : scaledSupportIndex 3 1 (Real.pi / Real.sqrt 6) = 0 := by
    rw [← hx_eq]
    exact scaledSupportIndex_div (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) 0
  have hpmf_pos : 0 < scaledHookDivPMF 3 1 (Real.pi / Real.sqrt 6) := by
    rw [← hx_eq, scaledHookDivPMF_div (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) 0]
    have hc1 : (Nat.Partition.numPCorePartitions 3 1 : ℤ) = 1 := by
      rw [natCast_numPCorePartitions_three_eq_threeCoreCharSum]
      exact threeCoreCharSum_small_values.2.1
    have hnum_pos : (0 : ℝ) < (Nat.Partition.numPartitionsWithHookDivCount 3 0 1 : ℝ) := by
      rw [Nat.Partition.numPartitionsWithHookDivCount_zero_mid,
        show Nat.Partition.numPCorePartitions 3 1 = 1 by omega]
      norm_num
    have hcard_pos : (0 : ℝ) < (Fintype.card (1 : ℕ).Partition : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfac_pos :
        0 < Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ)) /
          (((3 : ℕ) : ℝ) * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
    exact mul_pos hfac_pos (div_pos hnum_pos hcard_pos)
  have hh3 : h3Approx 1 (Real.pi / Real.sqrt 6) = 0 := by
    rw [h3Approx_apply]
    have hden : ((1 : ℕ) : ℝ) - Real.sqrt (6 * ((1 : ℕ) : ℝ)) / Real.pi *
        (Real.pi / Real.sqrt 6) = 0 := by
      rw [Nat.cast_one, mul_one]
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [Real.pi_pos.ne', hs6]
      ring
    rw [hden, Real.zero_rpow (by norm_num), mul_zero, div_zero]
  refine ⟨by decide, hmem, hidx, hpmf_pos, hh3, fun α β h ↦ ?_⟩
  rw [hh3, mul_zero, zero_mul] at h
  exact hpmf_pos.ne' h

/-- **Erratum 3(b) (Theorem 1.4(b), line 351)**: at $x = -1$, `h3Approx n (-1)` converges to
`3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp 1 > 0`, whereas `limitingGammaPDF 3 (-1) = 0`. Thus
`h3Approx n (-1)` does not converge to
`3 * Real.sqrt 3 / (2 * Real.pi) * limitingGammaPDF 3 (-1)`. -/
theorem erratum_t3_neg_limit_counterexample :
    Filter.Tendsto (fun n : ℕ ↦ h3Approx n (-1)) Filter.atTop
        (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp 1)) ∧
      limitingGammaPDF 3 (-1) = 0 ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦ h3Approx n (-1)) Filter.atTop
        (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * limitingGammaPDF 3 (-1))) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ h3Approx n (-1)) Filter.atTop
      (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp 1)) := by
    simpa only [neg_neg] using intro_thm_pmf_converge_t3_b_exp (-1)
  have hpdf : limitingGammaPDF 3 (-1) = 0 := limitingGammaPDF_of_neg (by norm_num)
  have hne : 3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp 1 ≠
      3 * Real.sqrt 3 / (2 * Real.pi) * limitingGammaPDF 3 (-1) := by
    rw [hpdf, mul_zero]
    positivity
  refine ⟨htend, hpdf, fun hbad ↦ hne (tendsto_nhds_unique htend hbad)⟩

/-! ### Erratum 4: Parity and factorization of $3k + 1$ for $c(k)$ -/

/-- **Erratum 4(a) (Remark, line 574)**: the parity condition for `threeCoreCharSum k` is
`IsSquare (3 * k + 1)` rather than `IsSquare k`, refuted at both `k = 5` (where
`threeCoreCharSum 5 = 1` is odd while `5` is not a square) and `k = 4` (where
`threeCoreCharSum 4 = 2` is even while `4 = 2^2` is a square). -/
theorem erratum_charSum_odd_counterexample :
    threeCoreCharSum 5 = 1 ∧
      Odd (threeCoreCharSum 5) ∧
      ¬ IsSquare (5 : ℕ) ∧
      threeCoreCharSum 4 = 2 ∧
      Even (threeCoreCharSum 4) ∧
      IsSquare (4 : ℕ) ∧
      ¬ (∀ k : ℕ, Odd (threeCoreCharSum k) ↔ IsSquare k) := by
  have hc5 : threeCoreCharSum 5 = 1 := by
    simp only [threeCoreCharSum_apply]
    decide
  have hc4 : threeCoreCharSum 4 = 2 := by
    simp only [threeCoreCharSum_apply]
    decide
  have hodd5 : Odd (threeCoreCharSum 5) := by rw [hc5]; exact odd_one
  have heven4 : Even (threeCoreCharSum 4) := by rw [hc4]; exact even_two
  have hnot5 : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨m, hm⟩
    rcases le_or_gt m 2 with hm2 | hm3
    · interval_cases m <;> omega
    · nlinarith
  have hsq4 : IsSquare (4 : ℕ) := ⟨2, by norm_num⟩
  refine ⟨hc5, hodd5, hnot5, hc4, heven4, hsq4, fun hall ↦ hnot5 ((hall 5).mp hodd5)⟩

/-- **Erratum 4(b) (Remark, line 574)**: the divisor-count factorization applies to `3 * k + 1`
rather than `k`. At `k = 4 = 2^2 * 1` (with `r₁ = 2` having only prime factor `2 ≡ 2 (mod 3)` and
`r₂ = 1` vacuously having only prime factors `≡ 1 (mod 3)`), `(1 : ℕ).divisors.card = 1 ≠ 2 =
threeCoreCharSum 4`. -/
theorem erratum_charSum_factorization_counterexample :
    1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (4 : ℕ) = 2 ^ 2 * 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 → p % 3 = 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ 1 → p % 3 = 1) ∧
      (1 : ℕ).divisors.card = 1 ∧
      threeCoreCharSum 4 = 2 ∧
      ((1 : ℕ).divisors.card : ℤ) ≠ threeCoreCharSum 4 := by
  have hc4 : threeCoreCharSum 4 = 2 := by
    simp only [threeCoreCharSum_apply]
    decide
  have hp1 : ∀ p : ℕ, p.Prime → p ∣ 2 → p % 3 = 2 := fun p hp hdvd ↦ by
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
    subst hp2; rfl
  have hp2 : ∀ p : ℕ, p.Prime → p ∣ 1 → p % 3 = 1 := fun p hp hdvd ↦
    absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  refine ⟨by decide, by decide, by norm_num, hp1, hp2, by decide, hc4, ?_⟩
  rw [hc4]; decide

/-! ### Erratum 5: $t = 2$ mode formula exceeds $\lfloor n / 2 \rfloor$ -/

/-- **Erratum 5 (Theorem 1.5(a), line 385)**: for every positive integer `n ≥ 1`, every partition
`π : n.Partition` satisfies `(π.hookDivCount 2 : ℝ) ≤ (n / 2 : ℕ) ≤ (n : ℝ) / 2`, whereas
`approxModeFormula 2 n = (n : ℝ) / 2 + Real.sqrt (6 * n) / (4 * Real.pi)` strictly exceeds
`(n : ℝ) / 2`. Hence no partition of `n` can have at least `approxModeFormula 2 n` even hooks. -/
theorem erratum_t2_mode_exceeds_bound {n : ℕ} (hn : 1 ≤ n) :
    (∀ π : n.Partition, (π.hookDivCount 2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ)) ∧
      ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 ∧
      (n : ℝ) / 2 < approxModeFormula 2 n ∧
      ¬ ∃ π : n.Partition, approxModeFormula 2 n ≤ (π.hookDivCount 2 : ℝ) := by
  have hpi_le : ∀ π : n.Partition, (π.hookDivCount 2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := fun π ↦ by
    exact_mod_cast π.hookDivCount_le_div (by decide : 1 ≤ 2)
  have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hmul : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hmulR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    linarith
  have hmode_gt : (n : ℝ) / 2 < approxModeFormula 2 n := by
    rw [approxModeFormula_apply, Nat.cast_ofNat]
    have hpos : 0 < Real.sqrt (6 * (n : ℝ)) / (4 * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos (by norm_num) Real.pi_pos)
    have heq : (n : ℝ) / 2 - ((2 : ℝ) - 3) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * 2) =
        (n : ℝ) / 2 + Real.sqrt (6 * (n : ℝ)) / (4 * Real.pi) := by ring
    rw [heq]
    linarith
  refine ⟨hpi_le, hdiv_le, hmode_gt, ?_⟩
  rintro ⟨π, hle⟩
  linarith [hpi_le π]

/-! ### Erratum 6: Incomplete Gamma CDF limit sign flip and missing `i` in `charFun` -/

/-- The uncomplemented lower incomplete Gamma ratio printed in Theorem 1.5(b) (`line 386`) of the
source paper:
$$\frac{\gamma\left(\frac{t - 1}{2},\, \sqrt{\frac{t - 1}{2}}\, x + \frac{t - 1}{2}\right)}
{\Gamma\left(\frac{t - 1}{2}\right)}.$$ -/
noncomputable def paperCDFClaim (t : ℕ) (x : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma (((t : ℝ) - 1) / 2)
      (Real.sqrt (((t : ℝ) - 1) / 2) * x + ((t : ℝ) - 1) / 2) /
    Real.Gamma (((t : ℝ) - 1) / 2)

theorem paperCDFClaim_def :
    paperCDFClaim = fun (t : ℕ) (x : ℝ) ↦
      TauCeti.lowerIncompleteGamma (((t : ℝ) - 1) / 2)
          (Real.sqrt (((t : ℝ) - 1) / 2) * x + ((t : ℝ) - 1) / 2) /
        Real.Gamma (((t : ℝ) - 1) / 2) := by rfl

@[simp, grind =] theorem paperCDFClaim_apply (t : ℕ) (x : ℝ) :
    paperCDFClaim t x =
      TauCeti.lowerIncompleteGamma (((t : ℝ) - 1) / 2)
          (Real.sqrt (((t : ℝ) - 1) / 2) * x + ((t : ℝ) - 1) / 2) /
        Real.Gamma (((t : ℝ) - 1) / 2) := by rfl

private lemma paperCDFClaim_three_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) :
    paperCDFClaim 3 x = 1 - Real.exp (-(x + 1)) := by
  rw [paperCDFClaim_apply]
  have h1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h1, Real.sqrt_one, one_mul, Real.Gamma_one, div_one,
    TauCeti.lowerIncompleteGamma_one (by linarith)]

/-- **Erratum 6(a) (Theorem 1.5(b), line 386, `t = 3, x = 1`)**: the true limit of
`hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 1)` is `1`, whereas
`paperCDFClaim 3 1 = 1 - Real.exp (-2) < 1`. -/
theorem erratum_cdf_limit_t3_x1_counterexample :
    Filter.Tendsto
        (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 1))
        Filter.atTop (nhds 1) ∧
      paperCDFClaim 3 1 = 1 - Real.exp (-2) ∧
      paperCDFClaim 3 1 < 1 ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 1))
        Filter.atTop (nhds (paperCDFClaim 3 1)) := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 1))
      Filter.atTop (nhds 1) := by
    simpa only [le_refl, ↓reduceIte] using intro_thm_convergence_in_distribution_b_three 1
  have hclaim : paperCDFClaim 3 1 = 1 - Real.exp (-2) := by
    rw [paperCDFClaim_three_of_neg_one_le (by norm_num)]
    norm_num
  have hlt : paperCDFClaim 3 1 < 1 := by
    rw [hclaim]
    linarith [Real.exp_pos (-2)]
  refine ⟨htend, hclaim, hlt, fun hbad ↦ hlt.ne (tendsto_nhds_unique hbad htend)⟩

/-- **Erratum 6(b) (Theorem 1.5(b), line 386, `t = 3, x = 0`)**: the true limit of
`hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 0)` is `Real.exp (-1) < 1 / 2`,
whereas `paperCDFClaim 3 0 = 1 - Real.exp (-1) > 1 / 2`. -/
theorem erratum_cdf_limit_t3_x0_counterexample :
    Filter.Tendsto
        (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 0))
        Filter.atTop (nhds (Real.exp (-1))) ∧
      paperCDFClaim 3 0 = 1 - Real.exp (-1) ∧
      Real.exp (-1) < 1 / 2 ∧
      1 / 2 < paperCDFClaim 3 0 ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 0))
        Filter.atTop (nhds (paperCDFClaim 3 0)) := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n 0))
      Filter.atTop (nhds (Real.exp (-1))) := by
    simpa only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, zero_sub] using
      intro_thm_convergence_in_distribution_b_three 0
  have hclaim : paperCDFClaim 3 0 = 1 - Real.exp (-1) := by
    rw [paperCDFClaim_three_of_neg_one_le (by norm_num), zero_add]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2
  have hgt : 1 / 2 < paperCDFClaim 3 0 := by rw [hclaim]; linarith
  refine ⟨htend, hclaim, hexp_lt, hgt, fun hbad ↦ ?_⟩
  have heq : Real.exp (-1) = paperCDFClaim 3 0 := tendsto_nhds_unique htend hbad
  linarith

/-- **Erratum 6(c) (Section 3, line 639)**: the informal shift formula
$e^{br} / (1 - i \theta a r)^k$ omits the imaginary unit $i$ in the exponent $e^{i b r}$. At
$t = 3$, $r = 1$, $a = -1$, and $b = \sqrt{2(t - 1)} / 2 = 1$, the printed expression has norm
$e / \sqrt{2} > 1$, so it cannot be the characteristic function `charFun μ 1` of any probability
measure `μ` on `ℝ` (every probability measure satisfies `‖charFun μ r‖ ≤ 1`). -/
theorem erratum_shifted_charFun_missing_I_counterexample :
    1 < ‖Complex.exp ((Real.sqrt (2 * ((3 : ℝ) - 1)) / 2 : ℝ) : ℂ) /
        (1 - Complex.I * (gammaScale 3 : ℂ) * (-1 : ℝ) * (1 : ℝ)) ^ (gammaShape 3 : ℂ)‖ ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ), ‖charFun μ r‖ ≤ 1) ∧
      (¬ ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        charFun μ 1 =
          Complex.exp ((Real.sqrt (2 * ((3 : ℝ) - 1)) / 2 : ℝ) : ℂ) /
            (1 - Complex.I * (gammaScale 3 : ℂ) * (-1 : ℝ) * (1 : ℝ)) ^
              (gammaShape 3 : ℂ)) := by
  have hnum_arg : Real.sqrt (2 * ((3 : ℝ) - 1)) / 2 = 1 := by
    rw [show (2 : ℝ) * ((3 : ℝ) - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hscale : gammaScale 3 = 1 := by
    rw [gammaScale_apply]; norm_num
  have hshape : gammaShape 3 = 1 := by
    rw [gammaShape_apply]; norm_num
  have hexpr :
      Complex.exp ((Real.sqrt (2 * ((3 : ℝ) - 1)) / 2 : ℝ) : ℂ) /
          (1 - Complex.I * (gammaScale 3 : ℂ) * (-1 : ℝ) * (1 : ℝ)) ^ (gammaShape 3 : ℂ) =
        Complex.exp (1 : ℂ) / (1 + Complex.I) := by
    rw [hnum_arg, hscale, hshape]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, sub_neg_eq_add,
      Complex.cpow_one]
  have hnorm_gt :
      1 < ‖Complex.exp ((Real.sqrt (2 * ((3 : ℝ) - 1)) / 2 : ℝ) : ℂ) /
        (1 - Complex.I * (gammaScale 3 : ℂ) * (-1 : ℝ) * (1 : ℝ)) ^ (gammaShape 3 : ℂ)‖ := by
    rw [hexpr, norm_div]
    have hnorm_exp : ‖Complex.exp (1 : ℂ)‖ = Real.exp 1 := by
      simpa using Complex.norm_exp (1 : ℂ)
    have hnorm_den : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      simpa [one_add_one_eq_two] using Complex.norm_add_mul_I 1 1
    rw [hnorm_exp, hnorm_den]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    exact (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr (hsqrt2_lt.trans h2_lt_e)
  refine ⟨hnorm_gt, fun μ _ r ↦ norm_charFun_le_one r, ?_⟩
  rintro ⟨μ, hμ, hEq⟩
  have hle : ‖charFun μ 1‖ ≤ 1 := norm_charFun_le_one (μ := μ) 1
  rw [hEq] at hle
  linarith

/-! ### Joint intended-domain non-vacuity check -/

/-- **Joint intended-domain non-vacuity witness**: simultaneously verifies nonemptiness and
positivity of `scaledHookDivPMF` on `scaledSupportDomain 2 4` and `scaledSupportDomain 3 3`, exact
colored-partition counts `twoColoredCount 2 = 5` and `threeColoredCount 2 = 9`, exact hook counts
for `examplePartition14`, and positivity of the limiting Gamma densities `limitingGammaPDF 2 1`
and `limitingGammaPDF 3 1`. -/
theorem joint_intended_domain_nonvacuity :
    ((0 : ℝ) ∈ scaledSupportDomain 2 4 ∧ 0 < scaledHookDivPMF 2 4 0) ∧
      ((0 : ℝ) ∈ scaledSupportDomain 3 3 ∧ 0 < scaledHookDivPMF 3 3 0) ∧
      twoColoredCount 2 = 5 ∧
      threeColoredCount 2 = 9 ∧
      (examplePartition14.hookDivCount 2 = 7 ∧ examplePartition14.hookDivCount 3 = 4) ∧
      (0 < limitingGammaPDF 2 1 ∧ 0 < limitingGammaPDF 3 1) := by
  have hx24 : (((4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) * Real.pi /
      Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * ((4 : ℕ) : ℝ)) = 0 := by
    norm_num
  have h24_mem : (0 : ℝ) ∈ scaledSupportDomain 2 4 := by
    rw [← hx24]
    exact div_mem_scaledSupportDomain
      (by decide : 2 ≤ 2) (by decide : 1 ≤ 4) (by decide : 2 ≤ 4 / 2)
  have h24_pos : 0 < scaledHookDivPMF 2 4 0 := by
    have hdiv := scaledHookDivPMF_div (by decide : 2 ≤ 2) (by decide : 1 ≤ 4) 2
    rw [hx24] at hdiv
    rw [hdiv]
    have hnum : (0 : ℝ) < (Nat.Partition.numPartitionsWithHookDivCount 2 2 4 : ℝ) := by
      rw [Nat.Partition.numPCorePartitions_three_and_hookDiv_witnesses.2.2.2]
      norm_num
    have hcard : (0 : ℝ) < (Fintype.card (4 : ℕ).Partition : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfac :
        0 < Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * ((4 : ℕ) : ℝ)) /
          (((2 : ℕ) : ℝ) * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
    exact mul_pos hfac (div_pos hnum hcard)
  have hx33 : (((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) * Real.pi /
      Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) = 0 := by
    norm_num
  have h33_mem : (0 : ℝ) ∈ scaledSupportDomain 3 3 := by
    rw [← hx33]
    exact div_mem_scaledSupportDomain
      (by decide : 2 ≤ 3) (by decide : 1 ≤ 3) (by decide : 1 ≤ 3 / 3)
  have h33_pos : 0 < scaledHookDivPMF 3 3 0 := by
    have hdiv := scaledHookDivPMF_div (by decide : 2 ≤ 3) (by decide : 1 ≤ 3) 1
    rw [hx33] at hdiv
    rw [hdiv]
    have hnum_nat : Nat.Partition.numPartitionsWithHookDivCount 3 1 3 = 3 := by
      rw [Nat.Partition.numPartitionsWithHookDivCount_eq (by decide : 1 ≤ 3)]
      split_ifs
      · rw [Nat.sub_self]
        have hc0 : Nat.Partition.numPCorePartitions 3 0 = 1 := by
          have hz := natCast_numPCorePartitions_three_eq_threeCoreCharSum 0
          rw [threeCoreCharSum_small_values.1] at hz
          omega
        rw [hc0, one_mul, Combinatorics.weightedPartitionCount_one]
      · omega
    have hnum : (0 : ℝ) < (Nat.Partition.numPartitionsWithHookDivCount 3 1 3 : ℝ) := by
      rw [hnum_nat]; norm_num
    have hcard : (0 : ℝ) < (Fintype.card (3 : ℕ).Partition : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfac :
        0 < Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) /
          (((3 : ℕ) : ℝ) * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
    exact mul_pos hfac (div_pos hnum hcard)
  have h2col : twoColoredCount 2 = 5 := by
    rw [twoColoredCount_apply, Combinatorics.weightedPartitionCount_two]
    decide
  have h3col : threeColoredCount 2 = 9 := by
    rw [threeColoredCount_apply, Combinatorics.weightedPartitionCount_two]
    decide
  exact ⟨⟨h24_mem, h24_pos⟩, ⟨h33_mem, h33_pos⟩, h2col, h3col,
    ⟨examplePartition14_hookDivCount_two, examplePartition14_hookDivCount_three⟩,
    ⟨limitingGammaPDF_pos (by decide : 2 ≤ 2) zero_lt_one,
      limitingGammaPDF_pos (by decide : 2 ≤ 3) zero_lt_one⟩⟩

end Papers.arxiv_2207_06486
