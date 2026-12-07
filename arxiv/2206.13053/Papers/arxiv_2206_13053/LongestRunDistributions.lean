module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.ClassicalCounts
public import Papers.arxiv_2206_13053.CoefficientDefs

/-!
# Marginal and Joint Longest-Run Distributions for $q$-Binary Trials

Exact probability mass and cumulative distribution functions, classical $q = 1$ specializations,
$q \to 1^-$ left-limit theorems, total-probability consistency, and rational counterexamples for
the marginal longest success run $L_n^{(1)}$ and joint longest runs $(L_n^{(1)}, L_n^{(0)})$ in
Sections 6 and 7 of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v6`,
`q-sooner_and_laterf_combine_2022-12-03.tex`), proved under
standard Lean axioms.

## Main declarations

* **Section 6.1 ($L_n^{(1)} = k$, Theorem 6.1 & Remark 31, lines 7170–7283)**:
  `qBinaryMeasure_real_longestSuccessRun_eq_zero`,
  `qBinaryMeasure_one_real_longestSuccessRun_eq_zero`,
  `qBinaryMeasure_real_longestSuccessRun_of_gt`, `qBinaryMeasure_real_longestSuccessRun_eq`,
  `qBinaryMeasure_one_real_longestSuccessRun_eq`,
  `tendsto_qBinaryMeasure_real_longestSuccessRun_eq_nhdsLT_one`.
* **Section 6.2 ($L_n^{(1)} \le k$, Theorem 6.2 & Remark 33, lines 7410–7512)**:
  `qBinaryMeasure_real_longestSuccessRun_le`, `qBinaryMeasure_one_real_longestSuccessRun_le`,
  `tendsto_qBinaryMeasure_real_longestSuccessRun_le_nhdsLT_one`.
* **Section 7 ($(L_n^{(1)}, L_n^{(0)})$, Theorems 7.1–7.4 & Remarks 34, 39, 44, 53,
  lines 7593–11078)**:
  `qBinaryMeasure_real_longestSuccessRun_le_and_longestFailureRun_le`,
  `qBinaryMeasure_real_longestSuccessRun_le_and_le_longestFailureRun`,
  `qBinaryMeasure_real_le_longestSuccessRun_and_longestFailureRun_le`,
  `qBinaryMeasure_real_le_longestSuccessRun_and_le_longestFailureRun`, their `q = 1`
  specializations and `q → 1⁻` limits, and `jointLongestRun_four_quadrant_sum_eq_one`.

## Source correspondence

* Section 6.1 (Theorem 6.1, Remark 31, lines 7170–7283) and Section 6.2 (Theorem 6.2, Remark 33,
  lines 7410–7512) of `arXiv:2206.13053v6`.
* Section 7.1–7.4 (Theorems 7.1–7.4, Remarks 34, 39, 44, 53, lines 7585–11078).

## Formalization Notes (`arXiv:2206.13053v6`)

* **Remark 31 (line 7269)**: prints $C(n - y + i k, y + 1 - i, k - 1)$ instead of
  $C(n - y - i k, y + 1 - i, k - 1)$; witnessed by
  `longestSuccessRun_one_counterexample_printed_remark_31`.
* **Theorem 6.2 (line 7414)**: prints upper summation limit $y = n - k$ instead of $y = n$
  (compare proof line 7483 and Remark 33 line 7497); witnessed by
  `longestSuccessRun_le_counterexample_printed_thm_6_2`.
* **Remark 34 (line 7875)**: prints $S(s, k_1 + 1, n - i)$ for the second summand instead of
  $S(s - 1, k_1 + 1, n - i)$; witnessed by
  `jointLongestRun_le_le_one_counterexample_printed_remark_34`.
* **Remark 44 (line 9573)**: prints $S(s + 1, k_1, n - i)$ for the third summand instead of
  $R(s + 1, k_1, n - i)$; witnessed by
  `jointLongestRun_ge_le_one_counterexample_printed_remark_44`.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2206_13053

open Combinatorics Filter MeasureTheory

/-! ### Private combinatorial, prefix-word, $q = 1$, and left-limit helpers -/

private lemma count_ge_of_le_listLongestRun {b : Bool} {k : ℕ} {w : List Bool}
    (h : k ≤ listLongestRun b w) : k ≤ w.count b := by
  rcases le_listLongestRun_iff.mp h with ⟨a, c, hac⟩
  rw [← hac, List.count_append, List.count_append, List.count_replicate_self]; omega

private lemma count_true_le_succ_mul_of_listLongestRun_le (w : List Bool) {k : ℕ}
    (hrun : listLongestRun true w ≤ k) : w.count true ≤ (w.count false + 1) * k := by
  by_cases hmem : false ∈ w
  · rcases List.append_of_mem hmem with ⟨u, v, rfl⟩
    have hlen_u : u.length < (u ++ false :: v).length := by simp
    have hlen_v : v.length < (u ++ false :: v).length := by simp; omega
    rw [show u ++ false :: v = u ++ (!true) :: v from rfl,
      listLongestRun_append_not_cons true u v, max_le_iff] at hrun
    have hu := count_true_le_succ_mul_of_listLongestRun_le u hrun.1
    have hv := count_true_le_succ_mul_of_listLongestRun_le v hrun.2
    have hcf : (u ++ false :: v).count false + 1 =
        (u.count false + 1) + (v.count false + 1) := by simp [List.count_append]; omega
    have hct : (u ++ false :: v).count true = u.count true + v.count true := by
      simp [List.count_append]
    rw [hcf, Nat.add_mul, hct]; omega
  · have hw : w = List.replicate w.length true :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ by cases b <;> [exact absurd hb hmem; rfl]⟩
    rw [hw] at hrun ⊢; simpa [List.count_replicate] using hrun
termination_by w.length

private lemma div_succ_le_count_false_of_listLongestRun_le {n k : ℕ} {w : List Bool}
    (hlen : w.length = n) (hrun : listLongestRun true w ≤ k) :
    n / (k + 1) ≤ w.count false := by
  have hct := count_true_le_succ_mul_of_listLongestRun_le w hrun
  have hsum := count_true_add_count_false w
  have hlt : n < (w.count false + 1) * (k + 1) := by rw [Nat.mul_succ]; omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hlt)

private lemma tendsto_prefixWords_event_nhdsLT_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) (Q : List Bool → Prop) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | Q (prefixWords n ω)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | Q (prefixWords n ω)})) := by
  classical
  have hset : {ω : ℕ → Bool | Q (prefixWords n ω)} =
      {ω | prefixWords n ω ∈ (allBoolWords n).filter Q} := by
    ext ω; simp [Set.mem_ofPred_eq, mem_allBoolWords_iff]
  rw [hset]
  exact tendsto_qBinaryMeasure_real_prefixWords_mem_nhdsLT_one hθ0 hθ1 n _
    fun _ hw ↦ mem_allBoolWords_iff.mp (Finset.mem_filter.mp hw).1

private lemma filter_count_false_zero_eq (n : ℕ) (Q : List Bool → Prop) [DecidablePred Q] :
    (allBoolWords n).filter (fun w ↦ w.count false = 0 ∧ Q w) =
      if Q (List.replicate n true) then {List.replicate n true} else ∅ := by
  ext w; simp only [Finset.mem_filter, mem_allBoolWords_iff]
  have heq : w.length = n ∧ w.count false = 0 ↔ w = List.replicate n true := by
    refine ⟨fun ⟨hlen, hcf⟩ ↦ List.eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ ?_⟩, ?_⟩
    · cases b
      · exact absurd hb (List.count_eq_zero.mp hcf)
      · rfl
    · rintro rfl; simp [List.count_replicate]
  split_ifs with hQ
  · simp only [Finset.mem_singleton]
    exact ⟨fun ⟨hl, hc, _⟩ ↦ heq.mp ⟨hl, hc⟩, fun hw ↦ ⟨(heq.mpr hw).1, (heq.mpr hw).2, hw ▸ hQ⟩⟩
  · simp only [Finset.notMem_empty, iff_false]
    exact fun ⟨hl, hc, hwQ⟩ ↦ hQ (heq.mp ⟨hl, hc⟩ ▸ hwQ)

private lemma sum_words_joint_pos_eq (q : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦
        w.count false = i ∧ P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 i,
      (runPairQSum q exp01
          ((posCompositionsOfLength s (n - i)).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp00
          ((posCompositionsOfLength (s - 1) (n - i)).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp11
          ((posCompositionsOfLength (s + 1) (n - i)).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp10
          ((posCompositionsOfLength s (n - i)).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0))) := by
  rw [congrArg allBoolWords (Nat.sub_add_cancel hin).symm,
    sum_words_all_quadrants_pos_eq q (n - i) i hi1 P₁ P₂]

private lemma filter_foldr_max_le_posCompositionsOfLength (ℓ m k : ℕ) :
    (posCompositionsOfLength ℓ m).filter (fun x ↦ x.foldr max 0 ≤ k) =
      boundedPosCompositionsInt ℓ (m : ℤ) (k + 1) := by
  have heq : (posCompositionsOfLength ℓ m).filter (fun x ↦ x.foldr max 0 ≤ k) =
      (posCompositionsOfLength ℓ m).filter (fun x ↦ x.foldr max 0 < k + 1) :=
    Finset.filter_congr fun _ _ ↦ Nat.le_iff_lt_add_one
  rw [heq, filter_foldr_max_lt_posCompositionsOfLength (Nat.succ_pos k),
    ← boundedPosCompositionsInt_natCast]

private lemma exceedsCompositionsInt_eq_empty_of_gt {i k s : ℕ} (hk : 1 ≤ k)
    (hs : i - k + 1 < s) : exceedsCompositionsInt (i : ℤ) s (k - 1) = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp (by rw [exceedsCompositionsInt_nonempty_iff]; omega)

private lemma exceedsPosCount_eq_zero_of_lt {s k : ℕ} {m : ℤ} (h : m < (s : ℤ) + k - 1) :
    exceedsPosCount s k m = 0 := by
  rw [exceedsPosCount_def]; split_ifs with hk
  · exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (by rw [exceedsCompositionsInt_nonempty_iff]; omega))
  · rfl

private lemma boundedPosCount_two_mid (ℓ : ℕ) (m : ℤ) :
    boundedPosCount ℓ 2 m = if m = ℓ then 1 else 0 := by
  rw [boundedPosCount_eq_boundedWeakCount (by decide : 2 ≤ 2), show 2 - 2 = 0 by rfl]
  by_cases hm : m = ℓ
  · subst hm; simp
  · rw [ite_eq_right hm]
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact boundedWeakCount_of_neg (by omega) ℓ 0
    · exact boundedWeakCount_eq_zero_of_gt (by simp; omega)

/-! ### Section 6.1: Marginal longest success run PMF $P_{q,\theta}(L_n^{(1)} = k)$ -/

/-- Probability that the longest success run $L_n^{(1)}$ equals $0$ (line 7170): observed iff all
`n` trials are failures (`false`). -/
theorem qBinaryMeasure_real_longestSuccessRun_eq_zero {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω = 0} =
      ∏ j ∈ Finset.range n, (1 - θ * q ^ j) := by
  have hset : {ω : ℕ → Bool | longestSuccessRun n ω = 0} =
      {ω | prefixWords (List.replicate n false).length ω = List.replicate n false} := by
    ext ω; simp only [Set.mem_ofPred_eq, List.length_replicate, longestSuccessRun_def,
      longestRun_eq_listLongestRun]
    refine ⟨fun h0 ↦ List.eq_replicate_iff.mpr ⟨length_prefixWords n ω, fun b hb ↦ ?_⟩,
      fun hpref ↦ hpref ▸ listLongestRun_replicate_not n true⟩
    cases b
    · rfl
    · rcases List.append_of_mem hb with ⟨u, v, huv⟩
      have h1 : 1 ≤ listLongestRun true (prefixWords n ω) :=
        le_listLongestRun_iff.mpr ⟨u, v, by simpa using huv.symm⟩
      omega
  rw [hset, qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]

/-- Classical $q = 1$ IID Bernoulli specialization of `longestSuccessRun n = 0` (Remark 31,
line 7264). -/
theorem qBinaryMeasure_one_real_longestSuccessRun_eq_zero {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω = 0} = (1 - θ) ^ n := by
  rw [qBinaryMeasure_real_longestSuccessRun_eq_zero zero_le_one le_rfl hθ0 hθ1 n]; simp

/-- `longestSuccessRun n` has probability zero strictly above the horizon `n`. -/
theorem qBinaryMeasure_real_longestSuccessRun_of_gt (q θ : ℝ) {n k : ℕ} (hn : n < k) :
    (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω = k} = 0 := by
  suffices h : {ω | longestSuccessRun n ω = k} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun ω hω ↦
    absurd (hω ▸ longestRun_le true n ω) (not_le_of_gt hn)

/-- **Theorem 6.1** (lines 7175–7182): exact probability mass function
$P_{q,\theta}(L_n^{(1)} = k)$ for $1 \le k \le n$ in terms of the weak-composition cell sums
`U_q`. -/
theorem qBinaryMeasure_real_longestSuccessRun_eq {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω = k} =
      ∑ y ∈ Finset.Icc (n / (k + 1)) (n - k),
        θ ^ (n - y) * (∏ j ∈ Finset.range y, (1 - θ * q ^ j)) *
          ∑ i ∈ Finset.Icc 1 (y + 1), U_q q k (y + 1) (n - y : ℕ) i := by
  let Q (w : List Bool) : Prop := listLongestRun true w = k
  have hset : {ω : ℕ → Bool | longestSuccessRun n ω = k} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp [Q, longestSuccessRun_def, longestRun_eq_listLongestRun]
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc (n / (k + 1)) (n - k) := by
    intro w hlen hQ
    have hlo := div_succ_le_count_false_of_listLongestRun_le hlen hQ.le
    have hct := count_ge_of_le_listLongestRun hQ.ge
    have hsum := count_true_add_count_false w
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hylo, hyhi⟩ := Finset.mem_Icc.mp hy
  have hykn : y + k ≤ n := Nat.add_le_of_le_sub hkn hyhi
  have hyn : y ≤ n := by omega
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = y ∧ Q w) = _ from rfl,
    sum_words_longestRun_eq_U_q q n y k hk hyn, ← Int.ofNat_sub hyn]
  congr 1
  have hdiv_le : (n - y) / k ≤ y + 1 := by
    have hlt_n : n < (y + 1) * (k + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp (by omega)
    have hlt_ny : n - y < (y + 1 + 1) * k := by
      rw [Nat.mul_succ] at hlt_n; rw [Nat.add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr hlt_ny)
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hdiv_le) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  have hmul_int : ((n - y : ℕ) : ℤ) < (i : ℤ) * k := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have hnot1 : ¬ (1 < y + 1 ∧ (i : ℤ) ≤ (y + 1 : ℕ) ∧ (i : ℤ) * k ≤ (n - y : ℕ) ∧
      ((n - y : ℕ) : ℤ) ≤ (y + 1 : ℕ) * k) := fun ⟨_, _, hle, _⟩ ↦ not_lt_of_ge hle hmul_int
  rw [U_q_rec, ite_eq_right hnot1, ite_eq_right]
  rintro ⟨_, ⟨hsk, hi1⟩ | ⟨_, _, hi0⟩⟩
  · rw [hi1, one_mul, hsk] at hmul_int; exact lt_irrefl _ hmul_int
  · omega

/-- **Remark 31** (lines 7263–7283, repairing $+ i k$ at line 7269 to $- i k$): classical $q = 1$
IID Bernoulli PMF $P_{1,\theta}(L_n^{(1)} = k)$ for $1 \le k \le n$ in terms of
`boundedWeakCount`. -/
theorem qBinaryMeasure_one_real_longestSuccessRun_eq {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω = k} =
      ∑ y ∈ Finset.Icc (n / (k + 1)) (n - k), θ ^ (n - y) * (1 - θ) ^ y *
        ∑ i ∈ Finset.Icc 1 (y + 1), ((y + 1).choose i : ℝ) *
          (boundedWeakCount (((n - y : ℕ) : ℤ) - (i : ℤ) * k) (y + 1 - i) (k - 1) : ℝ) := by
  rw [qBinaryMeasure_real_longestSuccessRun_eq zero_le_one le_rfl hθ0 hθ1 hk hkn]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ U_q_one hk (Nat.succ_pos y) _ (Finset.mem_Icc.mp hi).2

/-- Left-hand classical limit as $q \to 1^-$ of $P_{q,\theta}(L_n^{(1)} = k)$ for all
`n k : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_longestSuccessRun_eq_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω = k})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω = k})) := by
  simp only [longestSuccessRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n (fun w ↦ listLongestRun true w = k)

/-! ### Section 6.2: Marginal longest success run CDF $P_{q,\theta}(L_n^{(1)} \le k)$ -/

/-- **Theorem 6.2** (lines 7410–7417 & 7483, repairing upper summation limit $n - k$ at line 7414
to $n$): exact cumulative distribution function $P_{q,\theta}(L_n^{(1)} \le k)$ in terms of
`V_q`. -/
theorem qBinaryMeasure_real_longestSuccessRun_le {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k : ℕ) :
    (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω ≤ k} =
      ∑ y ∈ Finset.Icc (n / (k + 1)) n,
        θ ^ (n - y) * (∏ j ∈ Finset.range y, (1 - θ * q ^ j)) *
          V_q q (y + 1) (n - y : ℕ) k := by
  let Q (w : List Bool) : Prop := listLongestRun true w ≤ k
  have hset : {ω : ℕ → Bool | longestSuccessRun n ω ≤ k} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp [Q, longestSuccessRun_def, longestRun_eq_listLongestRun]
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc (n / (k + 1)) n :=
    fun w hlen hQ ↦ Finset.mem_Icc.mpr
      ⟨div_succ_le_count_false_of_listLongestRun_le hlen hQ, hlen ▸ List.count_le_length⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyn := (Finset.mem_Icc.mp hy).2
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = y ∧ Q w) = _ from rfl,
    sum_words_longestRun_le_V_q q n y k hyn, Int.ofNat_sub hyn]

/-- **Remark 33** (lines 7492–7512): classical $q = 1$ IID Bernoulli CDF
$P_{1,\theta}(L_n^{(1)} \le k)$ in terms of `boundedWeakCount`. -/
theorem qBinaryMeasure_one_real_longestSuccessRun_le {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω ≤ k} =
      ∑ y ∈ Finset.Icc (n / (k + 1)) n,
        θ ^ (n - y) * (1 - θ) ^ y * (boundedWeakCount (n - y : ℕ) (y + 1) k : ℝ) := by
  rw [qBinaryMeasure_real_longestSuccessRun_le zero_le_one le_rfl hθ0 hθ1 n k]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range, V_q_one (Nat.succ_pos y)]

/-- Left-hand classical limit as $q \to 1^-$ of $P_{q,\theta}(L_n^{(1)} \le k)$ for all
`n k : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_longestSuccessRun_le_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω ≤ k})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω ≤ k})) := by
  simp only [longestSuccessRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n (fun w ↦ listLongestRun true w ≤ k)

/-! ### Section 7.1: Joint distribution $P_{q,\theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \le k_2)$
  (Theorem 7.1 & Remark 34) -/

/-- **Theorem 7.1** (lines 7593–7603, valid for all `n : ℕ` including $n \ge 1$): exact joint
probability $P_{q,\theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \le k_2)$ in terms of `coeffD`,
`coeffA`, `coeffC`, and `coeffB`. -/
theorem qBinaryMeasure_real_longestSuccessRun_le_and_longestFailureRun_le {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    (qBinaryMeasure q θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂} =
      (∑ i ∈ Finset.Icc 1 n, θ ^ (n - i) * (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) *
        ∑ s ∈ Finset.Icc 1 i, (coeffD q (k₁ + 1) (k₂ + 1) (n - i : ℕ) i s +
          coeffA q (k₁ + 1) (k₂ + 1) (n - i : ℕ) i s +
          coeffC q (k₁ + 1) (k₂ + 1) (n - i : ℕ) i (s + 1) +
          coeffB q (k₁ + 1) (k₂ + 1) (n - i : ℕ) i s)) +
      (if n ≤ k₁ then 1 else 0) * θ ^ n := by
  let Q (w : List Bool) : Prop := listLongestRun true w ≤ k₁ ∧ listLongestRun false w ≤ k₂
  have hset : {ω : ℕ → Bool | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂} =
      {ω | Q (prefixWords n ω)} := by
    ext ω; simp [Q, longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc 0 n :=
    fun w hlen _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hlen ▸ List.count_le_length⟩
  have hIcc : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp,
    hIcc, Finset.sum_insert (by simp), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
      sum_words_joint_pos_eq q hi1 hin (· ≤ k₁) (· ≤ k₂)]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    simp only [filter_foldr_max_le_posCompositionsOfLength, coeffD_def, coeffA_def, coeffC_def,
      coeffB_def, hs1, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  · rw [filter_count_false_zero_eq n Q]
    simp only [Q, listLongestRun_replicate_self,
      show listLongestRun false (List.replicate n true) = 0 from
        listLongestRun_replicate_not n false,
      Nat.zero_le, and_true, Nat.sub_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    split_ifs <;> simp [zeroOnePairs_replicate]

/-- **Remark 34** (lines 7869–7885, repairing `S(s, k₁ + 1, n - i)` at line 7875 to
`S(s - 1, k₁ + 1, n - i)`): classical $q = 1$ IID Bernoulli joint probability
$P_{1,\theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \le k_2)$ in terms of `boundedPosCount`. -/
theorem qBinaryMeasure_one_real_longestSuccessRun_le_and_longestFailureRun_le {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂} =
      (∑ i ∈ Finset.Icc 1 n, θ ^ (n - i) * (1 - θ) ^ i * ∑ s ∈ Finset.Icc 1 i,
        ((boundedPosCount s (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount (s - 1) (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount (s + 1) (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount s (k₁ + 1) (n - i : ℕ) : ℝ)) * (boundedPosCount s (k₂ + 1) i : ℝ)) +
      (if n ≤ k₁ then 1 else 0) * θ ^ n := by
  rw [qBinaryMeasure_real_longestSuccessRun_le_and_longestFailureRun_le
    zero_le_one le_rfl hθ0 hθ1 n k₁ k₂]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  simp only [coeffD_def, coeffA_def, coeffC_def, coeffB_def, hs1, Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel, runPairQSum_one, card_boundedPosCompositionsInt]; ring

/-- Left-hand classical limit as $q \to 1^-$ of
$P_{q,\theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \le k_2)$ for all `n k₁ k₂ : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_longestSuccessRun_le_and_longestFailureRun_le_nhdsLT_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂})) := by
  simp only [longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n
    (fun w ↦ listLongestRun true w ≤ k₁ ∧ listLongestRun false w ≤ k₂)

/-! ### Section 7.2: Joint distribution $P_{q,\theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \ge k_2)$
  (Theorem 7.2 & Remark 39) -/

/-- **Theorem 7.2** (lines 8444–8453, valid for all `n : ℕ` including $k_2 \le n$): exact joint
probability $P_{q,\theta}(L_n^{(1)} \le k_1 \wedge k_2 \le L_n^{(0)})$ for $1 \le k_2$ in terms of
`coeffM`, `coeffE`, `coeffN`, and `coeffF`. -/
theorem qBinaryMeasure_real_longestSuccessRun_le_and_le_longestFailureRun {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n k₁ : ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | longestSuccessRun n ω ≤ k₁ ∧ k₂ ≤ longestFailureRun n ω} =
      ∑ i ∈ Finset.Icc k₂ n, θ ^ (n - i) * (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) *
        ∑ s ∈ Finset.Icc 1 (i - k₂ + 1), (coeffM q (k₁ + 1) k₂ (n - i : ℕ) i s +
          coeffE q (k₁ + 1) k₂ (n - i : ℕ) i s + coeffN q (k₁ + 1) k₂ (n - i : ℕ) i (s + 1) +
          coeffF q (k₁ + 1) k₂ (n - i : ℕ) i s) := by
  let Q (w : List Bool) : Prop := listLongestRun true w ≤ k₁ ∧ k₂ ≤ listLongestRun false w
  have hset : {ω : ℕ → Bool | longestSuccessRun n ω ≤ k₁ ∧ k₂ ≤ longestFailureRun n ω} =
      {ω | Q (prefixWords n ω)} := by
    ext ω; simp [Q, longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc k₂ n :=
    fun w hlen ⟨_, hge⟩ ↦ Finset.mem_Icc.mpr
      ⟨count_ge_of_le_listLongestRun hge, hlen ▸ List.count_le_length⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hik₂, hin⟩ := Finset.mem_Icc.mp hi
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
    sum_words_joint_pos_eq q (hk₂.trans hik₂) hin (· ≤ k₁) (k₂ ≤ ·)]
  congr 1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : i - k₂ + 1 ≤ i))]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    simp only [filter_foldr_max_le_posCompositionsOfLength,
      filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
      coeffM_def, coeffE_def, coeffN_def, coeffF_def, hs1, hk₂, Nat.le_add_left, and_self,
      ↓reduceIte, Nat.add_sub_cancel]
  · intro s hs hnot
    rw [Finset.mem_Icc] at hs hnot
    rw [filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
      exceedsCompositionsInt_eq_empty_of_gt hk₂ (by omega)]; simp

/-- **Remark 39** (lines 8695–8726): classical $q = 1$ IID Bernoulli joint probability
$P_{1,\theta}(L_n^{(1)} \le k_1 \wedge k_2 \le L_n^{(0)})$ for $1 \le k_2$ in terms of
`boundedPosCount` and `exceedsPosCount`. -/
theorem qBinaryMeasure_one_real_longestSuccessRun_le_and_le_longestFailureRun {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ : ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure 1 θ).real {ω | longestSuccessRun n ω ≤ k₁ ∧ k₂ ≤ longestFailureRun n ω} =
      ∑ i ∈ Finset.Icc k₂ n, θ ^ (n - i) * (1 - θ) ^ i * ∑ s ∈ Finset.Icc 1 (i - k₂ + 1),
        ((boundedPosCount s (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount (s - 1) (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount (s + 1) (k₁ + 1) (n - i : ℕ) : ℝ) +
          (boundedPosCount s (k₁ + 1) (n - i : ℕ) : ℝ)) * (exceedsPosCount s k₂ i : ℝ) := by
  rw [qBinaryMeasure_real_longestSuccessRun_le_and_le_longestFailureRun
    zero_le_one le_rfl hθ0 hθ1 n k₁ hk₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  simp only [coeffM_def, coeffE_def, coeffN_def, coeffF_def, hs1, hk₂, Nat.le_add_left, and_self,
    ↓reduceIte, Nat.add_sub_cancel, runPairQSum_one, card_boundedPosCompositionsInt,
    card_exceedsCompositionsInt hk₂]; ring

/-- Left-hand classical limit as $q \to 1^-$ of
$P_{q,\theta}(L_n^{(1)} \le k_1 \wedge k_2 \le L_n^{(0)})$ for all `n k₁ k₂ : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_longestSuccessRun_le_and_le_longestFailureRun_nhdsLT_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ k₂ ≤ longestFailureRun n ω}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ k₂ ≤ longestFailureRun n ω})) := by
  simp only [longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n
    (fun w ↦ listLongestRun true w ≤ k₁ ∧ k₂ ≤ listLongestRun false w)

/-! ### Section 7.3: Joint distribution $P_{q,\theta}(L_n^{(1)} \ge k_1 \wedge L_n^{(0)} \le k_2)$
  (Theorem 7.3 & Remark 44) -/

/-- **Theorem 7.3** (lines 9312–9324, valid for all `n : ℕ` including $k_1 \le n$): exact joint
probability $P_{q,\theta}(k_1 \le L_n^{(1)} \wedge L_n^{(0)} \le k_2)$ for $1 \le k_1$ in terms of
`coeffH`, `coeffO`, `coeffG`, and `coeffP`. -/
theorem qBinaryMeasure_real_le_longestSuccessRun_and_longestFailureRun_le {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ : ℕ) :
    (qBinaryMeasure q θ).real {ω | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂} =
      (∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) *
        ∑ s ∈ Finset.Icc 1 i, (coeffH q k₁ (k₂ + 1) (n - i : ℕ) i s +
          coeffO q k₁ (k₂ + 1) (n - i : ℕ) i s + coeffG q k₁ (k₂ + 1) (n - i : ℕ) i (s + 1) +
          coeffP q k₁ (k₂ + 1) (n - i : ℕ) i s)) * (if k₁ + 1 ≤ n then 1 else 0) +
      (if k₁ ≤ n then 1 else 0) * θ ^ n := by
  rcases lt_or_ge n k₁ with hlt | hge
  · have hemp : {ω : ℕ → Bool | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨hge', _⟩ ↦ ?_
      have := longestRun_le true n ω; rw [← longestSuccessRun_def] at this; omega
    simp [hemp, show ¬ k₁ + 1 ≤ n by omega, show ¬ k₁ ≤ n by omega]
  · let Q (w : List Bool) : Prop := k₁ ≤ listLongestRun true w ∧ listLongestRun false w ≤ k₂
    have hset : {ω : ℕ → Bool | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂} =
        {ω | Q (prefixWords n ω)} := by
      ext ω; simp [Q, longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
    have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc 0 (n - k₁) := by
      rintro w hlen ⟨hs, _⟩
      have hct := count_ge_of_le_listLongestRun hs
      have hsum := count_true_add_count_false w
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hIcc : Finset.Icc 0 (n - k₁) = insert 0 (Finset.Icc 1 (n - k₁)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _
      hsupp, hIcc, Finset.sum_insert (by simp), add_comm, ite_eq_left hge, one_mul]
    congr 1
    · rcases lt_or_ge n (k₁ + 1) with hnk | hnk
      · simp [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ n - k₁)]
      · rw [ite_eq_left hnk, mul_one]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi1, hink⟩ := Finset.mem_Icc.mp hi
        rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
          sum_words_joint_pos_eq q hi1 (by omega) (k₁ ≤ ·) (· ≤ k₂)]
        congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs1 := (Finset.mem_Icc.mp hs).1
        simp only [filter_le_foldr_max_posCompositionsOfLength hk₁,
          ← exceedsCompositionsInt_natCast, filter_foldr_max_le_posCompositionsOfLength,
          coeffH_def, coeffO_def, coeffG_def, coeffP_def, hs1, hk₁, Nat.le_add_left, and_self,
          ↓reduceIte, Nat.add_sub_cancel]
    · rw [filter_count_false_zero_eq n Q]
      simp [Q, hge, show listLongestRun false (List.replicate n true) = 0 from
        listLongestRun_replicate_not n false]

/-- **Remark 44** (lines 9567–9598, repairing `S(s + 1, k₁, n - i)` at line 9573 to
`R(s + 1, k₁, n - i)`): classical $q = 1$ IID Bernoulli joint probability
$P_{1,\theta}(k_1 \le L_n^{(1)} \wedge L_n^{(0)} \le k_2)$ for $1 \le k_1$ in terms of
`boundedPosCount` and `exceedsPosCount`. -/
theorem qBinaryMeasure_one_real_le_longestSuccessRun_and_longestFailureRun_le {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂} =
      (∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
        ∑ s ∈ Finset.Icc 1 i, (boundedPosCount s (k₂ + 1) i : ℝ) *
          ((exceedsPosCount s k₁ (n - i : ℕ) : ℝ) + (exceedsPosCount (s - 1) k₁ (n - i : ℕ) : ℝ) +
            (exceedsPosCount (s + 1) k₁ (n - i : ℕ) : ℝ) +
            (exceedsPosCount s k₁ (n - i : ℕ) : ℝ))) * (if k₁ + 1 ≤ n then 1 else 0) +
      (if k₁ ≤ n then 1 else 0) * θ ^ n := by
  rw [qBinaryMeasure_real_le_longestSuccessRun_and_longestFailureRun_le
    zero_le_one le_rfl hθ0 hθ1 n hk₁ k₂]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  simp only [coeffH_def, coeffO_def, coeffG_def, coeffP_def, hs1, hk₁, Nat.le_add_left, and_self,
    ↓reduceIte, Nat.add_sub_cancel, runPairQSum_one, card_boundedPosCompositionsInt,
    card_exceedsCompositionsInt hk₁]; ring

/-- Left-hand classical limit as $q \to 1^-$ of
$P_{q,\theta}(k_1 \le L_n^{(1)} \wedge L_n^{(0)} \le k_2)$ for all `n k₁ k₂ : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_le_longestSuccessRun_and_longestFailureRun_le_nhdsLT_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real
        {ω | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real
        {ω | k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂})) := by
  simp only [longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n
    (fun w ↦ k₁ ≤ listLongestRun true w ∧ listLongestRun false w ≤ k₂)

/-! ### Section 7.4: Joint distribution $P_{q,\theta}(L_n^{(1)} \ge k_1 \wedge L_n^{(0)} \ge k_2)$
  (Theorem 7.4 & Remark 53) -/

/-- **Theorem 7.4** (lines 10791–10801, valid for all `n : ℕ` including $k_1 + k_2 \le n$): exact
joint probability $P_{q,\theta}(k_1 \le L_n^{(1)} \wedge k_2 \le L_n^{(0)})$ for
$1 \le k_1, 1 \le k_2$ in terms of `coeffQ`, `coeffR`, `coeffS`, and `coeffT`. -/
theorem qBinaryMeasure_real_le_longestSuccessRun_and_le_longestFailureRun {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω} =
      ∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) *
        ∑ s ∈ Finset.Icc 1 i, (coeffQ q k₁ k₂ (n - i : ℕ) i s + coeffR q k₁ k₂ (n - i : ℕ) i s +
          coeffS q k₁ k₂ (n - i : ℕ) i (s + 1) + coeffT q k₁ k₂ (n - i : ℕ) i s) := by
  let Q (w : List Bool) : Prop := k₁ ≤ listLongestRun true w ∧ k₂ ≤ listLongestRun false w
  have hset : {ω : ℕ → Bool | k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω} =
      {ω | Q (prefixWords n ω)} := by
    ext ω; simp [Q, longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc k₂ (n - k₁) := by
    rintro w hlen ⟨hs, hf⟩
    have hct := count_ge_of_le_listLongestRun hs
    have hcf := count_ge_of_le_listLongestRun hf
    have hsum := count_true_add_count_false w
    exact Finset.mem_Icc.mpr ⟨hcf, by omega⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hik₂, hink⟩ := Finset.mem_Icc.mp hi
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
    sum_words_joint_pos_eq q (hk₂.trans hik₂) (by omega) (k₁ ≤ ·) (k₂ ≤ ·)]
  congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  simp only [filter_le_foldr_max_posCompositionsOfLength hk₁,
    filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
    coeffQ_def, coeffR_def, coeffS_def, coeffT_def, hs1, hk₁, hk₂, Nat.le_add_left, and_self,
    ↓reduceIte, Nat.add_sub_cancel]

/-- **Remark 53** (lines 11058–11078): classical $q = 1$ IID Bernoulli joint probability
$P_{1,\theta}(k_1 \le L_n^{(1)} \wedge k_2 \le L_n^{(0)})$ for $1 \le k_1, 1 \le k_2$ in terms of
`exceedsPosCount`. -/
theorem qBinaryMeasure_one_real_le_longestSuccessRun_and_le_longestFailureRun {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure 1 θ).real {ω | k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω} =
      ∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * (1 - θ) ^ i * ∑ s ∈ Finset.Icc 1 i,
        ((exceedsPosCount s k₁ (n - i : ℕ) : ℝ) + (exceedsPosCount (s - 1) k₁ (n - i : ℕ) : ℝ) +
          (exceedsPosCount (s + 1) k₁ (n - i : ℕ) : ℝ) + (exceedsPosCount s k₁ (n - i : ℕ) : ℝ)) *
        (exceedsPosCount s k₂ i : ℝ) := by
  rw [qBinaryMeasure_real_le_longestSuccessRun_and_le_longestFailureRun
    zero_le_one le_rfl hθ0 hθ1 n hk₁ hk₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  simp only [coeffQ_def, coeffR_def, coeffS_def, coeffT_def, hs1, hk₁, hk₂, Nat.le_add_left,
    and_self, ↓reduceIte, Nat.add_sub_cancel, runPairQSum_one, card_exceedsCompositionsInt hk₁,
    card_exceedsCompositionsInt hk₂]; ring

/-- Left-hand classical limit as $q \to 1^-$ of
$P_{q,\theta}(k_1 \le L_n^{(1)} \wedge k_2 \le L_n^{(0)})$ for all `n k₁ k₂ : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_le_longestSuccessRun_and_le_longestFailureRun_nhdsLT_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k₁ k₂ : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real
        {ω | k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real
        {ω | k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω})) := by
  simp only [longestSuccessRun_def, longestFailureRun_def, longestRun_eq_listLongestRun]
  exact tendsto_prefixWords_event_nhdsLT_one hθ0 hθ1 n
    (fun w ↦ k₁ ≤ listLongestRun true w ∧ k₂ ≤ listLongestRun false w)

/-! ### Four-quadrant total-probability consistency and source-errata counterexamples -/

private lemma measureReal_split_joint (q θ : ℝ) (n : ℕ) (A B : ℕ × ℕ → Prop) :
    (qBinaryMeasure q θ).real
        {ω | A (longestSuccessRun n ω, longestFailureRun n ω) ∧
          B (longestSuccessRun n ω, longestFailureRun n ω)} +
      (qBinaryMeasure q θ).real
        {ω | A (longestSuccessRun n ω, longestFailureRun n ω) ∧
          ¬ B (longestSuccessRun n ω, longestFailureRun n ω)} =
      (qBinaryMeasure q θ).real {ω | A (longestSuccessRun n ω, longestFailureRun n ω)} := by
  let f : (ℕ → Bool) → ℕ × ℕ := fun ω ↦ (longestSuccessRun n ω, longestFailureRun n ω)
  have hf : Measurable f :=
    (measurable_longestSuccessRun n).prodMk (measurable_longestFailureRun n)
  have hunion : {ω | A (f ω)} = {ω | A (f ω) ∧ B (f ω)} ∪ {ω | A (f ω) ∧ ¬ B (f ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  have hdisj : Disjoint {ω | A (f ω) ∧ B (f ω)} {ω | A (f ω) ∧ ¬ B (f ω)} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hmeas : MeasurableSet {ω | A (f ω) ∧ ¬ B (f ω)} :=
    hf (DiscreteMeasurableSpace.forall_measurableSet {p : ℕ × ℕ | A p ∧ ¬ B p})
  exact (measureReal_union hdisj hmeas).symm.trans (congrArg _ hunion.symm)

/-- Total-probability partition of unity across the four mutually exclusive joint longest-run
quadrants $(L_n^{(1)} \le k_1, L_n^{(1)} \ge k_1 + 1) \times
(L_n^{(0)} \le k_2, L_n^{(0)} \ge k_2 + 1)$ of Theorems 7.1–7.4. -/
theorem jointLongestRun_four_quadrant_sum_eq_one (q θ : ℝ) (n k₁ k₂ : ℕ) :
    (qBinaryMeasure q θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ longestFailureRun n ω ≤ k₂} +
      (qBinaryMeasure q θ).real
        {ω | longestSuccessRun n ω ≤ k₁ ∧ k₂ + 1 ≤ longestFailureRun n ω} +
      (qBinaryMeasure q θ).real
        {ω | k₁ + 1 ≤ longestSuccessRun n ω ∧ longestFailureRun n ω ≤ k₂} +
      (qBinaryMeasure q θ).real
        {ω | k₁ + 1 ≤ longestSuccessRun n ω ∧ k₂ + 1 ≤ longestFailureRun n ω} = 1 := by
  have hnot₂ (m : ℕ) : (k₂ + 1 ≤ m) ↔ ¬ (m ≤ k₂) := by omega
  have hnot₁ (m : ℕ) : (k₁ + 1 ≤ m) ↔ ¬ (m ≤ k₁) := by omega
  simp only [hnot₂, hnot₁]
  have h1 := measureReal_split_joint q θ n (fun p ↦ p.1 ≤ k₁) (fun p ↦ p.2 ≤ k₂)
  have h2 := measureReal_split_joint q θ n (fun p ↦ ¬ p.1 ≤ k₁) (fun p ↦ p.2 ≤ k₂)
  have h3 := measureReal_split_joint q θ n (fun _ ↦ True) (fun p ↦ p.1 ≤ k₁)
  simp only [true_and] at h3
  rw [add_assoc _ _ ((qBinaryMeasure q θ).real {ω | ¬ longestSuccessRun n ω ≤ k₁ ∧ ¬ _}),
    h1, h2, h3, show {ω : ℕ → Bool | True} = Set.univ from rfl]
  simp

/-- At `q = 1`, `θ = 1 / 2`, `n = 2`, `k = 1`, `longestSuccessRun 2 = 1` has probability `1 / 2`
(words `01` and `10`), whereas printed Remark 31 (line 7269, `+ i * k` instead of `- i * k`)
evaluates to `0`. -/
theorem longestSuccessRun_one_counterexample_printed_remark_31 :
    (qBinaryMeasure 1 (1 / 2)).real {ω | longestSuccessRun 2 ω = 1} = 1 / 2 ∧
      (∑ y ∈ Finset.Icc (2 / (1 + 1) : ℕ) (2 - 1),
        (1 / 2 : ℝ) ^ (2 - y) * (1 - (1 / 2 : ℝ)) ^ y *
          ∑ i ∈ Finset.Icc (1 : ℕ) (y + 1), ((y + 1).choose i : ℝ) *
            (boundedWeakCount (((2 - y : ℕ) : ℤ) + (i : ℤ) * (1 : ℕ)) (y + 1 - i) (1 - 1) : ℝ)) =
        0 := by
  have ⟨hI11, hI12⟩ : Finset.Icc 1 1 = {1} ∧ Finset.Icc 1 2 = {1, 2} := by decide
  have hm12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [qBinaryMeasure_one_real_longestSuccessRun_eq (by norm_num) (by norm_num)
    (by decide) (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, hI11, Finset.sum_singleton, hI12,
    Finset.sum_insert hm12]
  have hc2 : boundedWeakCount 2 1 0 = 0 := boundedWeakCount_eq_zero_of_gt (by decide)
  have hc3 : boundedWeakCount 3 0 0 = 0 := boundedWeakCount_eq_zero_of_gt (by decide)
  have hcm1 : boundedWeakCount (-1) 0 0 = 0 := boundedWeakCount_of_neg (by decide) 0 0
  norm_num [boundedWeakCount_zero_left, hc2, hc3, hcm1]

/-- At `q = 1 / 2`, `θ = 1 / 2`, `n = 2`, `k = 1`, `longestSuccessRun 2 ≤ 1` has probability
`3 / 4` (excluding only `11`), whereas printed Theorem 6.2 (line 7414, summing to `n - k = 1`
instead of `n = 2`) omits the all-failure outcome `00` and evaluates to `3 / 8`. -/
theorem longestSuccessRun_le_counterexample_printed_thm_6_2 :
    (qBinaryMeasure (1 / 2) (1 / 2)).real {ω | longestSuccessRun 2 ω ≤ 1} = 3 / 4 ∧
      (∑ y ∈ Finset.Icc (2 / (1 + 1)) (2 - 1),
        (1 / 2 : ℝ) ^ (2 - y) * (∏ j ∈ Finset.range y, (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)) *
          V_q (1 / 2) (y + 1) (2 - y : ℕ) 1) = 3 / 8 := by
  have ⟨hI12, hI11⟩ : Finset.Icc 1 2 = {1, 2} ∧ Finset.Icc 1 1 = {1} := by decide
  have hm12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have hV21 : V_q (1 / 2) 2 1 1 = 3 / 2 := by
    rw [V_q_rec, ite_eq_left (by decide)]; norm_num [Finset.sum_range_succ, V_q_one_r]
  have hV20 : V_q (1 / 2) 2 0 1 = 1 := by
    rw [V_q_rec, ite_eq_left (by decide)]; norm_num [Finset.sum_range_succ, V_q_one_r]
  have hV30 : V_q (1 / 2) 3 0 1 = 1 := by
    rw [V_q_rec, ite_eq_left (by decide)]
    norm_num [Finset.sum_range_succ, hV20, V_q_of_neg (1 / 2) 2 (by decide : (-1 : ℤ) < 0) 1]
  rw [qBinaryMeasure_real_longestSuccessRun_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, hI12, hI11,
    Finset.sum_insert hm12, Finset.sum_singleton]
  norm_num [Finset.prod_range_succ, hV21, hV30]

/-- At `q = 1`, `θ = 1 / 2`, `n = 2`, `k₁ = 1`, `k₂ = 1`,
`longestSuccessRun 2 ≤ 1 ∧ longestFailureRun 2 ≤ 1` has probability `1 / 2` (words `01` and `10`),
whereas printed Remark 34 (line 7875, replacing `boundedPosCount (s - 1) 2 (2 - i : ℕ)` by
`boundedPosCount s 2 (2 - i : ℕ)`) evaluates to `3 / 4`. -/
theorem jointLongestRun_le_le_one_counterexample_printed_remark_34 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | longestSuccessRun 2 ω ≤ 1 ∧ longestFailureRun 2 ω ≤ 1} = 1 / 2 ∧
      ((∑ i ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ (2 - i) * (1 - (1 / 2 : ℝ)) ^ i *
        ∑ s ∈ Finset.Icc 1 i,
          ((boundedPosCount s (1 + 1) (2 - i : ℕ) : ℝ) +
           (boundedPosCount s (1 + 1) (2 - i : ℕ) : ℝ) +
           (boundedPosCount (s + 1) (1 + 1) (2 - i : ℕ) : ℝ) +
           (boundedPosCount s (1 + 1) (2 - i : ℕ) : ℝ)) *
          (boundedPosCount s (1 + 1) i : ℝ)) +
        (if 2 ≤ 1 then 1 else 0) * (1 / 2 : ℝ) ^ 2) = 3 / 4 := by
  have ⟨hI12, hI11⟩ : Finset.Icc 1 2 = {1, 2} ∧ Finset.Icc 1 1 = {1} := by decide
  have hm12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [qBinaryMeasure_one_real_longestSuccessRun_le_and_longestFailureRun_le
    (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, hI12, hI11, Finset.sum_insert hm12, Finset.sum_singleton,
    boundedPosCount_two_mid]
  norm_num

/-- At `q = 1`, `θ = 1 / 2`, `n = 4`, `k₁ = 2`, `k₂ = 1`,
`2 ≤ longestSuccessRun 4 ∧ longestFailureRun 4 ≤ 1` has probability `3 / 8` (the 6 words
`1111, 0111, 1011, 1101, 1110, 0110`), whereas printed Remark 44 (line 9573, replacing
`exceedsPosCount (s + 1) 2 (4 - i : ℕ)` by `boundedPosCount (s + 1) 2 (4 - i : ℕ)`) omits `1011`
and `1101` and evaluates to `1 / 4`. -/
theorem jointLongestRun_ge_le_one_counterexample_printed_remark_44 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | 2 ≤ longestSuccessRun 4 ω ∧ longestFailureRun 4 ω ≤ 1} = 3 / 8 ∧
      ((∑ i ∈ Finset.Icc 1 (4 - 2), (1 / 2 : ℝ) ^ (4 - i) * (1 - (1 / 2 : ℝ)) ^ i *
        ∑ s ∈ Finset.Icc 1 i, (boundedPosCount s (1 + 1) i : ℝ) *
          ((exceedsPosCount s 2 (4 - i : ℕ) : ℝ) +
           (exceedsPosCount (s - 1) 2 (4 - i : ℕ) : ℝ) +
           (boundedPosCount (s + 1) 2 (4 - i : ℕ) : ℝ) +
           (exceedsPosCount s 2 (4 - i : ℕ) : ℝ))) * (if 2 + 1 ≤ 4 then 1 else 0) +
        (if 2 ≤ 4 then 1 else 0) * (1 / 2 : ℝ) ^ 4) = 1 / 4 := by
  have ⟨hI12, hI11⟩ : Finset.Icc 1 2 = {1, 2} ∧ Finset.Icc 1 1 = {1} := by decide
  have hm12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have hR123 : exceedsPosCount 1 2 3 = 1 := by
    rw [exceedsPosCount_def, ite_eq_left (by decide), exceedsCompositionsInt_one_mid]; decide
  have hR122 : exceedsPosCount 1 2 2 = 1 := by
    rw [exceedsPosCount_def, ite_eq_left (by decide), exceedsCompositionsInt_one_mid]; decide
  have hR223 : exceedsPosCount 2 2 3 = 2 := by
    have hZ : (exceedsPosCount 2 2 3 : ℤ) = 2 := by
      rw [exceedsPosCount_eq_alternating_sum (by decide) (by decide) (by decide)]; decide
    exact_mod_cast hZ
  have hR222 := exceedsPosCount_eq_zero_of_lt (s := 2) (k := 2) (m := 2) (by decide)
  have hR322 := exceedsPosCount_eq_zero_of_lt (s := 3) (k := 2) (m := 2) (by decide)
  rw [qBinaryMeasure_one_real_le_longestSuccessRun_and_longestFailureRun_le
    (by norm_num) (by norm_num) 4 (by decide) 1]
  simp only [Nat.reduceSub, Nat.reduceAdd, hI12, hI11, Finset.sum_insert hm12,
    Finset.sum_singleton, boundedPosCount_two_mid]
  norm_num [hR123, hR122, hR223, hR222, hR322]

end Papers.arxiv_2206_13053
