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
# Exact PMFs of Sooner and Later Frequency-Quota Waiting Times

Exact probability mass functions, $q$-binomial tail-difference formulas, classical $q = 1$
specializations, and $q \to 1^-$ left-limit theorems under standard Lean axioms for the sooner
($\overline{W}_S$) and later ($\overline{W}_L$) frequency-quota waiting times in Section 5 of
Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"* (`arXiv:2206.13053v6`,
`q-sooner_and_laterf_combine_2022-12-03.tex`).

## Main declarations

* **Section 5.1 ($\overline{W}_S$, Theorems 5.1 & 5.2, Remarks 27 & 28)**:
  `qBinaryMeasure_real_soonerFreqWaitingTime_of_lt`, `..._soonerFreqWaitingTime_of_ge_add`,
  `..._soonerFreqSuccWaitingTime_eq`, `..._soonerFreqFailWaitingTime_eq`,
  `..._soonerFreqWaitingTime_eq`, `qBinaryMeasure_one_real_soonerFreq*`,
  `tendsto_qBinaryMeasure_real_soonerFreq*_nhdsLT_one`,
  `qBinaryMeasure_real_le_soonerFreqWaitingTime` (`_min`),
  `qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom` (`_min`),
  `qBinaryMeasure_one_real_soonerFreqWaitingTime_eq_sub_choose` (`_min`).
* **Section 5.2 ($\overline{W}_L$, Theorem 5.3 & Remark 29)**:
  `qBinaryMeasure_real_laterFreqWaitingTime_of_lt`, `..._laterFreqSuccWaitingTime_eq`,
  `..._laterFreqFailWaitingTime_eq`, `..._laterFreqWaitingTime_eq`,
  `qBinaryMeasure_one_real_laterFreq*`, `tendsto_qBinaryMeasure_real_laterFreq*_nhdsLT_one`,
  and `soonerFreqWaitingTime_benchmark_two_two`.

## Source correspondence

* Section 5.1 (lines 6183–6616): support bounds, Theorem 5.1, Remark 27, Theorem 5.2, Remark 28.
* Section 5.2 (lines 6632–7012): support bound, Theorem 5.3, Remark 29, and $q \to 1^-$ limits.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2206_13053

open Combinatorics Filter MeasureTheory

/-! ### Private prefix-hitting, $q = 1$, and left-limit helpers -/

private lemma posCompositionsOfLengthInt_of_neg (ℓ : ℕ) {m : ℤ} (hm : m < 0) :
    posCompositionsOfLengthInt ℓ m = ∅ := by
  rw [posCompositionsOfLengthInt_def, liftInt_of_lt_zero _ hm]

private lemma posCompositionsOfLengthInt_eq_empty_of_lt {ℓ : ℕ} {m : ℤ} (hℓ : 1 ≤ ℓ)
    (hm : m < ℓ) : posCompositionsOfLengthInt ℓ m = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp (by rw [posCompositionsOfLengthInt_nonempty_iff]; omega)

private lemma soonerFreqSucc_iff_prefix {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : n < k₁ + k₂) (ω : ℕ → Bool) :
    soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      (prefixWords n ω).count true = k₁ ∧ (prefixWords n ω).getLast? = some true := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨fun h0 ↦ ?_, by rintro ⟨hcnt, _⟩; simp at hcnt; omega⟩
    have hW := (Set.ext_iff.mp (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ 0) ω).mpr (Or.inl h0)
    have := min_le_of_soonerFreqWaitingTime_eq hk₁ hk₂ hW; omega
  · rw [soonerFreqSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hn1]
    refine ⟨fun ⟨hs1, _, hs2, _, hb⟩ ↦
      (count_prefixWords_lt_and_le_iff (b := true) hn1 ω).mp ⟨hs1, hs2, hb⟩, fun h ↦ ?_⟩
    obtain ⟨hs1, hs2, hb⟩ := (count_prefixWords_lt_and_le_iff (b := true) hn1 ω).mpr h
    have hfn : failureCount n ω < k₂ := by
      have hsum := successCount_add_failureCount n ω; rw [successCount_def, h.1] at hsum; omega
    exact ⟨hs1, (monotone_failureCount ω (Nat.sub_le n 1)).trans_lt hfn, hs2, hfn, hb⟩

private lemma soonerFreqFail_iff_prefix {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : n < k₁ + k₂) (ω : ℕ → Bool) :
    soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      (prefixWords n ω).count false = k₂ ∧ (prefixWords n ω).getLast? = some false := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨fun h0 ↦ ?_, by rintro ⟨hcnt, _⟩; simp at hcnt; omega⟩
    have hW := (Set.ext_iff.mp (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ 0) ω).mpr (Or.inr h0)
    have := min_le_of_soonerFreqWaitingTime_eq hk₁ hk₂ hW; omega
  · rw [soonerFreqFailWaitingTime_eq_natCast_iff hk₁ hk₂ hn1]
    refine ⟨fun ⟨_, hf1, _, hf2, hb⟩ ↦
      (count_prefixWords_lt_and_le_iff (b := false) hn1 ω).mp ⟨hf1, hf2, hb⟩, fun h ↦ ?_⟩
    obtain ⟨hf1, hf2, hb⟩ := (count_prefixWords_lt_and_le_iff (b := false) hn1 ω).mpr h
    have hsn : successCount n ω < k₁ := by
      have hsum := successCount_add_failureCount n ω; rw [failureCount_def, h.1] at hsum; omega
    exact ⟨(monotone_successCount ω (Nat.sub_le n 1)).trans_lt hsn, hf1, hsn, hf2, hb⟩

private lemma laterFreqSucc_iff_prefix {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) (ω : ℕ → Bool) :
    laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      (prefixWords n ω).count true = k₁ ∧ (prefixWords n ω).getLast? = some true := by
  have hn1 : 1 ≤ n := by omega
  rw [laterFreqSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hn1]
  refine ⟨fun ⟨hs1, _, hs2, _, hb⟩ ↦
    (count_prefixWords_lt_and_le_iff (b := true) hn1 ω).mp ⟨hs1, hs2, hb⟩, fun h ↦ ?_⟩
  obtain ⟨hs1, hs2, hb⟩ := (count_prefixWords_lt_and_le_iff (b := true) hn1 ω).mpr h
  have hfn : k₂ ≤ failureCount n ω := by
    have hsum := successCount_add_failureCount n ω; rw [successCount_def, h.1] at hsum; omega
  have hfprev : failureCount (n - 1) ω = failureCount n ω :=
    count_prefixWords_sub_one_of_ne (b := false) hn1 (by rw [hb]; decide)
  exact ⟨hs1, hfprev.symm ▸ hfn, hs2, hfn, hb⟩

private lemma laterFreqFail_iff_prefix {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) (ω : ℕ → Bool) :
    laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      (prefixWords n ω).count false = k₂ ∧ (prefixWords n ω).getLast? = some false := by
  have hn1 : 1 ≤ n := by omega
  rw [laterFreqFailWaitingTime_eq_natCast_iff hk₁ hk₂ hn1]
  refine ⟨fun ⟨_, hf1, _, hf2, hb⟩ ↦
    (count_prefixWords_lt_and_le_iff (b := false) hn1 ω).mp ⟨hf1, hf2, hb⟩, fun h ↦ ?_⟩
  obtain ⟨hf1, hf2, hb⟩ := (count_prefixWords_lt_and_le_iff (b := false) hn1 ω).mpr h
  have hsn : k₁ ≤ successCount n ω := by
    have hsum := successCount_add_failureCount n ω; rw [failureCount_def, h.1] at hsum; omega
  have hsprev : successCount (n - 1) ω = successCount n ω :=
    count_prefixWords_sub_one_of_ne (b := true) hn1 (by rw [hb]; decide)
  exact ⟨hsprev.symm ▸ hsn, hf1, hsn, hf2, hb⟩

private lemma qBinaryMeasure_real_count_true_getLast_true {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (n : ℕ) :
    (qBinaryMeasure q θ).real
        {ω | (prefixWords n ω).count true = k₁ ∧ (prefixWords n ω).getLast? = some true} =
      θ ^ k₁ * (∏ j ∈ Finset.range (n - k₁), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₁,
        (coeffIBar q k₁ ((n : ℤ) - k₁) s + coeffJBar q k₁ ((n : ℤ) - k₁) s) := by
  rcases lt_or_ge n k₁ with hlt | hge
  · have hemp : {ω : ℕ → Bool | (prefixWords n ω).count true = k₁ ∧
        (prefixWords n ω).getLast? = some true} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hcnt, _⟩ ↦ by
        have hle : (prefixWords n ω).count true ≤ n := by
          simpa using List.count_le_length (a := true) (l := prefixWords n ω)
        omega
    have hneg : (n : ℤ) - k₁ < 0 := by omega
    rw [hemp, measureReal_empty]; symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ ↦ ?_)
    simp [coeffIBar_def, coeffJBar_def, posCompositionsOfLengthInt_of_neg _ hneg, runPairQSum_def]
  · let S := (allBoolWords n).filter fun w ↦ w.count true = k₁ ∧ w.getLast? = some true
    have hset : {ω : ℕ → Bool | (prefixWords n ω).count true = k₁ ∧
        (prefixWords n ω).getLast? = some true} = {ω | prefixWords n ω ∈ S} := by
      ext ω; simp [S, mem_allBoolWords_iff]
    have hS : ∀ w ∈ S, w.length = n ∧ w.count false = n - k₁ := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hlen, hct, _⟩; rw [mem_allBoolWords_iff] at hlen
      have := count_true_add_count_false w; exact ⟨hlen, by omega⟩
    rw [hset,
      qBinaryMeasure_real_prefixWords_mem_of_count_false hq0 hq1 hθ0 hθ1 (Nat.sub_le n k₁) S hS,
      Nat.sub_sub_self hge]
    congr 1
    have hfilt : S = (allBoolWords (k₁ + (n - k₁))).filter fun w ↦
        w.count false = n - k₁ ∧ w.getLast? = some true ∧
          (fun _ ↦ True) (listLongestRun true w) ∧ (fun _ ↦ True) (listLongestRun false w) := by
      ext w
      simp only [S, Finset.mem_filter, mem_allBoolWords_iff, Nat.add_sub_of_le hge, and_true]
      refine ⟨fun ⟨hlen, hct, hgl⟩ ↦ ⟨hlen, ?_, hgl⟩, fun ⟨hlen, hcf, hgl⟩ ↦ ⟨hlen, ?_, hgl⟩⟩ <;>
        (have := count_true_add_count_false w; omega)
    rw [hfilt, sum_words_getLast_true_eq q k₁ (n - k₁) hk₁ (fun _ ↦ True) (fun _ ↦ True)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    simp [← posCompositionsOfLengthInt_natCast, Int.ofNat_sub hge,
      coeffIBar_def, coeffJBar_def, hs1]

private lemma qBinaryMeasure_real_count_false_getLast_false {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real
        {ω | (prefixWords n ω).count false = k₂ ∧ (prefixWords n ω).getLast? = some false} =
      θ ^ (n - k₂) * (∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₂,
        (coeffKBar q ((n : ℤ) - k₂) k₂ s + coeffLBar q ((n : ℤ) - k₂) k₂ s) := by
  rcases lt_or_ge n k₂ with hlt | hge
  · have hemp : {ω : ℕ → Bool | (prefixWords n ω).count false = k₂ ∧
        (prefixWords n ω).getLast? = some false} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hcnt, _⟩ ↦ by
        have hle : (prefixWords n ω).count false ≤ n := by
          simpa using List.count_le_length (a := false) (l := prefixWords n ω)
        omega
    have hneg : (n : ℤ) - k₂ < 0 := by omega
    rw [hemp, measureReal_empty]; symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ ↦ ?_)
    simp [coeffKBar_def, coeffLBar_def, posCompositionsOfLengthInt_of_neg _ hneg, runPairQSum_def]
  · let S := (allBoolWords n).filter fun w ↦ w.count false = k₂ ∧ w.getLast? = some false
    have hset : {ω : ℕ → Bool | (prefixWords n ω).count false = k₂ ∧
        (prefixWords n ω).getLast? = some false} = {ω | prefixWords n ω ∈ S} := by
      ext ω; simp [S, mem_allBoolWords_iff]
    have hS : ∀ w ∈ S, w.length = n ∧ w.count false = k₂ := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hlen, hcf, _⟩
      exact ⟨mem_allBoolWords_iff.mp hlen, hcf⟩
    rw [hset, qBinaryMeasure_real_prefixWords_mem_of_count_false hq0 hq1 hθ0 hθ1 hge S hS]
    congr 1
    have hfilt : S = (allBoolWords ((n - k₂) + k₂)).filter fun w ↦
        w.count false = k₂ ∧ w.getLast? = some false ∧
          (fun _ ↦ True) (listLongestRun true w) ∧ (fun _ ↦ True) (listLongestRun false w) := by
      ext w; simp [S, Finset.mem_filter, mem_allBoolWords_iff, Nat.sub_add_cancel hge]
    rw [hfilt, sum_words_getLast_false_eq q (n - k₂) k₂ hk₂ (fun _ ↦ True) (fun _ ↦ True)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    simp [← posCompositionsOfLengthInt_natCast, Int.ofNat_sub hge,
      coeffKBar_def, coeffLBar_def, hs1]

private lemma coeffIBar_add_coeffJBar_one {s : ℕ} (hs : 1 ≤ s) (u v : ℤ) :
    coeffIBar 1 u v s + coeffJBar 1 u v s = (unrestrictedPosCount s u : ℝ) *
      ((unrestrictedPosCount (s - 1) v : ℝ) + (unrestrictedPosCount s v : ℝ)) := by
  rw [coeffIBar_def, coeffJBar_def, ite_eq_left hs, ite_eq_left hs, runPairQSum_one,
    runPairQSum_one, card_posCompositionsOfLengthInt, card_posCompositionsOfLengthInt,
    card_posCompositionsOfLengthInt]; ring

private lemma coeffKBar_add_coeffLBar_one {s : ℕ} (hs : 1 ≤ s) (u v : ℤ) :
    coeffKBar 1 u v s + coeffLBar 1 u v s =
      ((unrestrictedPosCount (s - 1) u : ℝ) + (unrestrictedPosCount s u : ℝ)) *
        (unrestrictedPosCount s v : ℝ) := by
  rw [coeffKBar_def, coeffLBar_def, ite_eq_left hs, ite_eq_left hs, runPairQSum_one,
    runPairQSum_one, card_posCompositionsOfLengthInt, card_posCompositionsOfLengthInt,
    card_posCompositionsOfLengthInt]; ring

private lemma tendsto_of_continuous_eq_on_Ioo {f g : ℝ → ℝ} (hg : Continuous g)
    (h1 : f 1 = g 1) (hIoo : ∀ q : ℝ, 0 < q → q < 1 → f q = g q) :
    Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
  rw [h1]; refine (hg.tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq; exact (hIoo q hq.1 hq.2).symm

/-! ### Section 5.1: Sooner frequency-quota waiting time $\overline{W}_S$ (Theorems 5.1 & 5.2) -/

/-- `soonerFreqWaitingTime k₁ k₂` has probability zero for `n < min k₁ k₂` (line 6183). -/
theorem qBinaryMeasure_real_soonerFreqWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < min k₁ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun _ hω ↦
    not_le_of_gt hn (min_le_of_soonerFreqWaitingTime_eq hk₁ hk₂ hω)

/-- `soonerFreqWaitingTime k₁ k₂` has probability zero for `k₁ + k₂ ≤ n` since at least one
frequency quota is met by trial `k₁ + k₂ - 1` (`soonerFreqWaitingTime_lt_add`). -/
theorem qBinaryMeasure_real_soonerFreqWaitingTime_of_ge_add (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  have hnat : n ≤ k₁ + k₂ - 1 := Nat.cast_le.mp (hω ▸ soonerFreqWaitingTime_lt_add hk₁ hk₂ ω)
  omega

private lemma qBinaryMeasure_real_soonerFreqSuccWaitingTime_of_ge_add (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  have hW := (Set.ext_iff.mp (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ n) ω).mpr (Or.inl hω)
  have hnat : n ≤ k₁ + k₂ - 1 := Nat.cast_le.mp (hW ▸ soonerFreqWaitingTime_lt_add hk₁ hk₂ ω)
  omega

private lemma qBinaryMeasure_real_soonerFreqFailWaitingTime_of_ge_add (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  have hW := (Set.ext_iff.mp (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ n) ω).mpr (Or.inr hω)
  have hnat : n ≤ k₁ + k₂ - 1 := Nat.cast_le.mp (hW ▸ soonerFreqWaitingTime_lt_add hk₁ hk₂ ω)
  omega

/-- Theorem 5.1 (`\label{thm:5.1}`, success-first component $\overline{P}_{q,S}^{(1)}(n)$,
lines 6202–6206): exact PMF of `soonerFreqSuccWaitingTime k₁ k₂` for `n < k₁ + k₂` in terms of
`coeffIBar` and `coeffJBar` evaluated at `(n : ℤ) - k₁`. -/
theorem qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (∏ j ∈ Finset.range (n - k₁), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₁,
        (coeffIBar q k₁ ((n : ℤ) - k₁) s + coeffJBar q k₁ ((n : ℤ) - k₁) s) := by
  have hset : {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | (prefixWords n ω).count true = k₁ ∧ (prefixWords n ω).getLast? = some true} :=
    Set.ext (soonerFreqSucc_iff_prefix hk₁ hk₂ hn)
  rw [hset, qBinaryMeasure_real_count_true_getLast_true hq0 hq1 hθ0 hθ1 hk₁ n]

/-- Theorem 5.1 (`\label{thm:5.1}`, failure-first component $\overline{P}_{q,S}^{(0)}(n)$,
lines 6215–6219): exact PMF of `soonerFreqFailWaitingTime k₁ k₂` for `n < k₁ + k₂` in terms of
`coeffKBar` and `coeffLBar` evaluated at `(n : ℤ) - k₂`. -/
theorem qBinaryMeasure_real_soonerFreqFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ (n - k₂) * (∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₂,
        (coeffKBar q ((n : ℤ) - k₂) k₂ s + coeffLBar q ((n : ℤ) - k₂) k₂ s) := by
  have hset : {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | (prefixWords n ω).count false = k₂ ∧ (prefixWords n ω).getLast? = some false} :=
    Set.ext (soonerFreqFail_iff_prefix hk₁ hk₂ hn)
  rw [hset, qBinaryMeasure_real_count_false_getLast_false hq0 hq1 hθ0 hθ1 hk₂ n]

/-- Theorem 5.1 (`\label{thm:5.1}`, lines 6190–6220): exact PMF of `soonerFreqWaitingTime k₁ k₂`
for `n < k₁ + k₂` (covering `min k₁ k₂ ≤ n ≤ k₁ + k₂ - 1`). -/
theorem qBinaryMeasure_real_soonerFreqWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (∏ j ∈ Finset.range (n - k₁), (1 - θ * q ^ j)) *
        (∑ s ∈ Finset.Icc 1 k₁,
          (coeffIBar q k₁ ((n : ℤ) - k₁) s + coeffJBar q k₁ ((n : ℤ) - k₁) s)) +
      θ ^ (n - k₂) * (∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)) *
        (∑ s ∈ Finset.Icc 1 k₂,
          (coeffKBar q ((n : ℤ) - k₂) k₂ s + coeffLBar q ((n : ℤ) - k₂) k₂ s)) := by
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_add hk₁ hk₂ n,
    qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_soonerFreqFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]

/-- Remark 27 (lines 6543–6547): classical $q = 1$ IID Bernoulli PMF of
`soonerFreqSuccWaitingTime k₁ k₂` for `n < k₁ + k₂` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_soonerFreqSuccWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) * ∑ s ∈ Finset.Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
        ((unrestrictedPosCount (s - 1) ((n : ℤ) - k₁) : ℝ) +
          (unrestrictedPosCount s ((n : ℤ) - k₁) : ℝ)) := by
  rw [qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦
    coeffIBar_add_coeffJBar_one (Finset.mem_Icc.mp hs).1 _ _

/-- Remark 27 (lines 6553–6557): classical $q = 1$ IID Bernoulli PMF of
`soonerFreqFailWaitingTime k₁ k₂` for `n < k₁ + k₂` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_soonerFreqFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ (n - k₂) * (1 - θ) ^ k₂ * ∑ s ∈ Finset.Icc 1 k₂,
        ((unrestrictedPosCount (s - 1) ((n : ℤ) - k₂) : ℝ) +
          (unrestrictedPosCount s ((n : ℤ) - k₂) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ) := by
  rw [qBinaryMeasure_real_soonerFreqFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦
    coeffKBar_add_coeffLBar_one (Finset.mem_Icc.mp hs).1 _ _

/-- Remark 27 (lines 6532–6568): classical $q = 1$ IID Bernoulli PMF of
`soonerFreqWaitingTime k₁ k₂` for `n < k₁ + k₂` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_soonerFreqWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) *
        (∑ s ∈ Finset.Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
          ((unrestrictedPosCount (s - 1) ((n : ℤ) - k₁) : ℝ) +
            (unrestrictedPosCount s ((n : ℤ) - k₁) : ℝ))) +
      θ ^ (n - k₂) * (1 - θ) ^ k₂ *
        (∑ s ∈ Finset.Icc 1 k₂,
          ((unrestrictedPosCount (s - 1) ((n : ℤ) - k₂) : ℝ) +
            (unrestrictedPosCount s ((n : ℤ) - k₂) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ)) := by
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_add hk₁ hk₂ n,
    qBinaryMeasure_one_real_soonerFreqSuccWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_one_real_soonerFreqFailWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn]

/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqSuccWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hlt)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hlt
  · simp [qBinaryMeasure_real_soonerFreqSuccWaitingTime_of_ge_add _ θ hk₁ hk₂ hge]

/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqFailWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_soonerFreqFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hlt)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_soonerFreqFailWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hlt
  · simp [qBinaryMeasure_real_soonerFreqFailWaitingTime_of_ge_add _ θ hk₁ hk₂ hge]

/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  simp only [qBinaryMeasure_real_soonerFreqWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_soonerFreqSuccWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n).add
    (tendsto_qBinaryMeasure_real_soonerFreqFailWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n)

/-! ### Theorem 5.2 & Remark 28: $q$-Binomial Difference Representation of $\overline{W}_S$ -/

private lemma le_soonerFreqWaitingTime_iff {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) (ω : ℕ → Bool) :
    (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω ↔
      successCount (n - 1) ω ≤ k₁ - 1 ∧ failureCount (n - 1) ω ≤ k₂ - 1 := by
  cases hW : soonerFreqWaitingTime k₁ k₂ ω with
  | top =>
    have hfin := soonerFreqWaitingTime_lt_add hk₁ hk₂ ω
    rw [hW] at hfin; exact absurd hfin (by simp)
  | coe m =>
    have hm1 : 1 ≤ m := by have := min_le_of_soonerFreqWaitingTime_eq hk₁ hk₂ hW; omega
    have hunion := (Set.ext_iff.mp (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ m) ω).mp hW
    have ⟨hs_lt, hf_lt, hor⟩ : successCount (m - 1) ω < k₁ ∧ failureCount (m - 1) ω < k₂ ∧
        (k₁ ≤ successCount m ω ∨ k₂ ≤ failureCount m ω) := by
      rcases hunion with hS | hF
      · rcases (soonerFreqSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hm1 ω).mp hS with
          ⟨hs, hf, hge, _, _⟩
        exact ⟨hs, hf, Or.inl hge⟩
      · rcases (soonerFreqFailWaitingTime_eq_natCast_iff hk₁ hk₂ hm1 ω).mp hF with
          ⟨hs, hf, _, hge, _⟩
        exact ⟨hs, hf, Or.inr hge⟩
    rw [Nat.cast_le]
    refine ⟨fun hnm ↦ ?_, fun ⟨hs, hf⟩ ↦ not_lt.mp fun hmn ↦ ?_⟩
    · have hs' : successCount (n - 1) ω ≤ successCount (m - 1) ω :=
        monotone_successCount ω (Nat.sub_le_sub_right hnm 1)
      have hf' : failureCount (n - 1) ω ≤ failureCount (m - 1) ω :=
        monotone_failureCount ω (Nat.sub_le_sub_right hnm 1)
      omega
    · have hs' : successCount m ω ≤ successCount (n - 1) ω := monotone_successCount ω (by omega)
      have hf' : failureCount m ω ≤ failureCount (n - 1) ω := monotone_failureCount ω (by omega)
      omega

private lemma setOf_le_soonerFreqWaitingTime_eq_biUnion {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) :
    {ω | (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} =
      ⋃ x ∈ Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)), {ω | successCount (n - 1) ω = x} := by
  ext ω
  simp only [Set.mem_ofPred_eq, le_soonerFreqWaitingTime_iff hk₁ hk₂ n, Set.mem_iUnion,
    Finset.mem_Icc, exists_prop]
  have hsum := successCount_add_failureCount (n - 1) ω
  exact ⟨fun ⟨hs, hf⟩ ↦ ⟨successCount (n - 1) ω, ⟨by omega, le_min hs (by omega)⟩, rfl⟩,
    by rintro ⟨x, ⟨hlo, hhi⟩, rfl⟩; exact ⟨le_trans hhi (min_le_left _ _), by omega⟩⟩

/-- Tail probability of `soonerFreqWaitingTime k₁ k₂` (`1 ≤ n`) summed up to
`min (k₁ - 1) (n - 1)` so `n - 1 - x` never underflows in `ℕ` (lines 6585–6589). -/
theorem qBinaryMeasure_real_le_soonerFreqWaitingTime_min {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) :
    (qBinaryMeasure q θ).real {ω | (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} =
      ∑ x ∈ Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)),
        QAnalogue.qBinom q (n - 1) x * θ ^ x *
          ∏ i ∈ Finset.range (n - 1 - x), (1 - θ * q ^ i) := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)) : Set ℕ)
      (fun x ↦ {ω : ℕ → Bool | successCount (n - 1) ω = x}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas : ∀ x ∈ Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)),
      MeasurableSet {ω : ℕ → Bool | successCount (n - 1) ω = x} :=
    fun x _ ↦ measurable_successCount (n - 1) (.singleton x)
  rw [setOf_le_soonerFreqWaitingTime_eq_biUnion hk₁ hk₂ hn,
    measureReal_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun x hx ↦ qBinaryMeasure_real_successCount_eq hq0 hq1 hθ0 hθ1
    (le_trans (Finset.mem_Icc.mp hx).2 (min_le_right _ _))

/-- Tail probability $P_{q,\theta}(\overline{W}_S \ge n)$ for `1 ≤ n` in the printed $q$-binomial
summation range `Finset.Icc (n - k₂) (k₁ - 1)` (Section 5.1, lines 6585–6589). -/
theorem qBinaryMeasure_real_le_soonerFreqWaitingTime {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) :
    (qBinaryMeasure q θ).real {ω | (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} =
      ∑ x ∈ Finset.Icc (n - k₂) (k₁ - 1),
        QAnalogue.qBinom q (n - 1) x * θ ^ x *
          ∏ i ∈ Finset.range (n - 1 - x), (1 - θ * q ^ i) := by
  rw [qBinaryMeasure_real_le_soonerFreqWaitingTime_min hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun x hx hnot ↦ ?_
  simp only [Finset.mem_Icc, le_min_iff, not_and] at hx hnot
  rw [QAnalogue.qBinom_eq_zero_of_lt q (not_le.mp (hnot hx.1 hx.2)), zero_mul, zero_mul]

private lemma qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_tail (q θ : ℝ)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} -
        (qBinaryMeasure q θ).real {ω | ((n + 1 : ℕ) : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} := by
  let E₀ : Set (ℕ → Bool) := {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)}
  let E₁ : Set (ℕ → Bool) := {ω | ((n + 1 : ℕ) : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω}
  have hunion : {ω | (n : ℕ∞) ≤ soonerFreqWaitingTime k₁ k₂ ω} = E₀ ∪ E₁ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, E₀, E₁]
    cases soonerFreqWaitingTime k₁ k₂ ω with
    | top => simp
    | coe m => simp only [Nat.cast_le, Nat.cast_inj]; omega
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
    simp only [Set.mem_ofPred_eq, E₀, E₁] at h0 h1; rw [h0] at h1
    exact Nat.not_succ_le_self n (Nat.cast_le.mp h1)
  have hmeas₁ : MeasurableSet E₁ := by
    have heq : E₁ = {ω | successCount n ω ≤ k₁ - 1} ∩ {ω | failureCount n ω ≤ k₂ - 1} := by
      ext ω; simpa [E₁] using le_soonerFreqWaitingTime_iff hk₁ hk₂ (n + 1) ω
    rw [heq]
    exact (measurable_successCount n (Set.Iic (k₁ - 1)).to_countable.measurableSet).inter
      (measurable_failureCount n (Set.Iic (k₂ - 1)).to_countable.measurableSet)
  rw [hunion, measureReal_union hdisj hmeas₁, add_sub_cancel_right]

/-- Theorem 5.2 (lines 6571–6601, truncation-free upper bounds): $q$-binomial difference formula
for `soonerFreqWaitingTime k₁ k₂` at `1 ≤ n` with `min` upper bounds. -/
theorem qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom_min {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : 1 ≤ n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ x ∈ Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)),
          QAnalogue.qBinom q (n - 1) x * θ ^ x *
            ∏ i ∈ Finset.range (n - 1 - x), (1 - θ * q ^ i)) -
        ∑ x ∈ Finset.Icc (n + 1 - k₂) (min (k₁ - 1) n),
          QAnalogue.qBinom q n x * θ ^ x * ∏ i ∈ Finset.range (n - x), (1 - θ * q ^ i) := by
  have hn1 : 1 ≤ n + 1 := by omega
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_tail q θ hk₁ hk₂,
    qBinaryMeasure_real_le_soonerFreqWaitingTime_min hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_le_soonerFreqWaitingTime_min hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn1,
    Nat.add_sub_cancel]

/-- Theorem 5.2 (lines 6571–6601): exact $q$-binomial difference formula for the PMF of
`soonerFreqWaitingTime k₁ k₂` across all `1 ≤ n` (covering `min k₁ k₂ ≤ n ≤ k₁ + k₂ - 1`). -/
theorem qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : 1 ≤ n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ x ∈ Finset.Icc (n - k₂) (k₁ - 1),
          QAnalogue.qBinom q (n - 1) x * θ ^ x *
            ∏ i ∈ Finset.range (n - 1 - x), (1 - θ * q ^ i)) -
        ∑ x ∈ Finset.Icc (n + 1 - k₂) (k₁ - 1),
          QAnalogue.qBinom q n x * θ ^ x * ∏ i ∈ Finset.range (n - x), (1 - θ * q ^ i) := by
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_tail q θ hk₁ hk₂,
    qBinaryMeasure_real_le_soonerFreqWaitingTime hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_le_soonerFreqWaitingTime hq0 hq1 hθ0 hθ1 hk₁ hk₂ (by omega : 1 ≤ n + 1),
    Nat.add_sub_cancel]

/-- Remark 28 (lines 6606–6616, truncation-free upper bounds): classical $q = 1$ binomial
difference formula for `soonerFreqWaitingTime k₁ k₂` at `1 ≤ n` with `min` upper bounds. -/
theorem qBinaryMeasure_one_real_soonerFreqWaitingTime_eq_sub_choose_min {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ x ∈ Finset.Icc (n - k₂) (min (k₁ - 1) (n - 1)),
          ((n - 1).choose x : ℝ) * θ ^ x * (1 - θ) ^ (n - 1 - x)) -
        ∑ x ∈ Finset.Icc (n + 1 - k₂) (min (k₁ - 1) n),
          (n.choose x : ℝ) * θ ^ x * (1 - θ) ^ (n - x) := by
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom_min zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp [QAnalogue.qBinom_one_left]

/-- Remark 28 (lines 6606–6616): classical $q = 1$ binomial difference formula for the PMF of
`soonerFreqWaitingTime k₁ k₂` across all `1 ≤ n`. -/
theorem qBinaryMeasure_one_real_soonerFreqWaitingTime_eq_sub_choose {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ x ∈ Finset.Icc (n - k₂) (k₁ - 1),
          ((n - 1).choose x : ℝ) * θ ^ x * (1 - θ) ^ (n - 1 - x)) -
        ∑ x ∈ Finset.Icc (n + 1 - k₂) (k₁ - 1),
          (n.choose x : ℝ) * θ ^ x * (1 - θ) ^ (n - x) := by
  rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp [QAnalogue.qBinom_one_left]

/-! ### Section 5.2: Later frequency-quota waiting time $\overline{W}_L$ (Theorem 5.3) -/

/-- `laterFreqWaitingTime k₁ k₂` has probability zero strictly below `k₁ + k₂` (line 6640). -/
theorem qBinaryMeasure_real_laterFreqWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun _ hω ↦
    not_le_of_gt hn (add_le_of_laterFreqWaitingTime_eq hk₁ hk₂ hω)

private lemma qBinaryMeasure_real_laterFreqSuccWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hn
    (add_le_of_laterFreqWaitingTime_eq hk₁ hk₂
      ((Set.ext_iff.mp (setOf_laterFreqWaitingTime_eq_union hk₁ hk₂ n) ω).mpr (Or.inl hω)))

private lemma qBinaryMeasure_real_laterFreqFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hn
    (add_le_of_laterFreqWaitingTime_eq hk₁ hk₂
      ((Set.ext_iff.mp (setOf_laterFreqWaitingTime_eq_union hk₁ hk₂ n) ω).mpr (Or.inr hω)))

/-- Theorem 5.3 (`\label{thm:5.3}`, success-second component $\overline{P}_{q,L}^{(1)}(n)$,
lines 6657–6661): exact PMF of `laterFreqSuccWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterFreqSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (∏ j ∈ Finset.range (n - k₁), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₁,
        (coeffIBar q k₁ (n - k₁ : ℕ) s + coeffJBar q k₁ (n - k₁ : ℕ) s) := by
  have hset : {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | (prefixWords n ω).count true = k₁ ∧ (prefixWords n ω).getLast? = some true} :=
    Set.ext (laterFreqSucc_iff_prefix hk₁ hk₂ hn)
  rw [hset, qBinaryMeasure_real_count_true_getLast_true hq0 hq1 hθ0 hθ1 hk₁ n,
    Int.ofNat_sub (by omega : k₁ ≤ n)]

/-- Theorem 5.3 (`\label{thm:5.3}`, failure-second component $\overline{P}_{q,L}^{(0)}(n)$,
lines 6670–6674): exact PMF of `laterFreqFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterFreqFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ (n - k₂) * (∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 k₂,
        (coeffKBar q (n - k₂ : ℕ) k₂ s + coeffLBar q (n - k₂ : ℕ) k₂ s) := by
  have hset : {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | (prefixWords n ω).count false = k₂ ∧ (prefixWords n ω).getLast? = some false} :=
    Set.ext (laterFreqFail_iff_prefix hk₁ hk₂ hn)
  rw [hset, qBinaryMeasure_real_count_false_getLast_false hq0 hq1 hθ0 hθ1 hk₂ n,
    Int.ofNat_sub (by omega : k₂ ≤ n)]

/-- Theorem 5.3 (`\label{thm:5.3}`, lines 6645–6675): exact PMF of `laterFreqWaitingTime k₁ k₂`
for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterFreqWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (∏ j ∈ Finset.range (n - k₁), (1 - θ * q ^ j)) *
        (∑ s ∈ Finset.Icc 1 k₁,
          (coeffIBar q k₁ (n - k₁ : ℕ) s + coeffJBar q k₁ (n - k₁ : ℕ) s)) +
      θ ^ (n - k₂) * (∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)) *
        (∑ s ∈ Finset.Icc 1 k₂,
          (coeffKBar q (n - k₂ : ℕ) k₂ s + coeffLBar q (n - k₂ : ℕ) k₂ s)) := by
  rw [qBinaryMeasure_real_laterFreqWaitingTime_eq_add hk₁ hk₂ n,
    qBinaryMeasure_real_laterFreqSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_laterFreqFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]

/-- Remark 29 (lines 6994–6998): classical $q = 1$ IID Bernoulli PMF of
`laterFreqSuccWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_laterFreqSuccWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) * ∑ s ∈ Finset.Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
        ((unrestrictedPosCount (s - 1) (n - k₁ : ℕ) : ℝ) +
          (unrestrictedPosCount s (n - k₁ : ℕ) : ℝ)) := by
  rw [qBinaryMeasure_real_laterFreqSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ coeffIBar_add_coeffJBar_one (Finset.mem_Icc.mp hs).1 _ _

/-- Remark 29 (lines 7001–7005): classical $q = 1$ IID Bernoulli PMF of
`laterFreqFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_laterFreqFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ (n - k₂) * (1 - θ) ^ k₂ * ∑ s ∈ Finset.Icc 1 k₂,
        ((unrestrictedPosCount (s - 1) (n - k₂ : ℕ) : ℝ) +
          (unrestrictedPosCount s (n - k₂ : ℕ) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ) := by
  rw [qBinaryMeasure_real_laterFreqFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ coeffKBar_add_coeffLBar_one (Finset.mem_Icc.mp hs).1 _ _

/-- Remark 29 (lines 6983–7012): classical $q = 1$ IID Bernoulli PMF of
`laterFreqWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` in terms of `unrestrictedPosCount`. -/
theorem qBinaryMeasure_one_real_laterFreqWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) *
        (∑ s ∈ Finset.Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
          ((unrestrictedPosCount (s - 1) (n - k₁ : ℕ) : ℝ) +
            (unrestrictedPosCount s (n - k₁ : ℕ) : ℝ))) +
      θ ^ (n - k₂) * (1 - θ) ^ k₂ *
        (∑ s ∈ Finset.Icc 1 k₂,
          ((unrestrictedPosCount (s - 1) (n - k₂ : ℕ) : ℝ) +
            (unrestrictedPosCount s (n - k₂ : ℕ) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ)) := by
  rw [qBinaryMeasure_real_laterFreqWaitingTime_eq_add hk₁ hk₂ n,
    qBinaryMeasure_one_real_laterFreqSuccWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_one_real_laterFreqFailWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn]

/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqSuccWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · simp [qBinaryMeasure_real_laterFreqSuccWaitingTime_of_lt _ θ hk₁ hk₂ hlt]
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_laterFreqSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hge)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_laterFreqSuccWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hge

/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqFailWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · simp [qBinaryMeasure_real_laterFreqFailWaitingTime_of_lt _ θ hk₁ hk₂ hlt]
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_laterFreqFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hge)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_laterFreqFailWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hge

/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqWaitingTime` across all `n : ℕ`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  simp only [qBinaryMeasure_real_laterFreqWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_laterFreqSuccWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n).add
    (tendsto_qBinaryMeasure_real_laterFreqFailWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n)

/-! ### Concrete non-degenerate rational benchmark check -/

private lemma posCompositionsOfLengthInt_two_two :
    posCompositionsOfLengthInt 2 2 = {[1, 1]} := by
  ext x; simp only [mem_posCompositionsOfLengthInt_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hpos, hsum⟩ ↦ ?_, by rintro rfl; simp⟩
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
  have ha := hpos a List.mem_cons_self
  have hb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
  simp only [List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_zero] at hsum; simp; omega

/-- Concrete intended-domain check at `q = 1 / 2`, `θ = 1 / 3`, `k₁ = 2`, `k₂ = 2`, `n = 3`
confirming non-vacuity and agreement between Theorem 5.1 (`1 / 18 + 5 / 18 = 1 / 3`) and
Theorem 5.2 (`1 / 3`). -/
theorem soonerFreqWaitingTime_benchmark_two_two :
    (qBinaryMeasure (1 / 2) (1 / 3)).real
        {ω | soonerFreqSuccWaitingTime 2 2 ω = ((3 : ℕ) : ℕ∞)} = 1 / 18 ∧
      (qBinaryMeasure (1 / 2) (1 / 3)).real
        {ω | soonerFreqFailWaitingTime 2 2 ω = ((3 : ℕ) : ℕ∞)} = 5 / 18 ∧
      (qBinaryMeasure (1 / 2) (1 / 3)).real
        {ω | soonerFreqWaitingTime 2 2 ω = ((3 : ℕ) : ℕ∞)} = 1 / 3 := by
  have hI12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hm12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have h21 : posCompositionsOfLengthInt 2 1 = ∅ :=
    posCompositionsOfLengthInt_eq_empty_of_lt (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [qBinaryMeasure_real_soonerFreqSuccWaitingTime_eq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]
    simp only [Nat.reduceSub, hI12, Finset.sum_insert hm12, Finset.sum_singleton,
      coeffIBar_def, coeffJBar_def]
    norm_num [posCompositionsOfLengthInt_zero_left, posCompositionsOfLengthInt_one_left,
      posCompositionsOfLengthInt_two_two, h21, runPairQSum_def, exp11_def, exp01_def,
      Finset.prod_range_succ]
  · rw [qBinaryMeasure_real_soonerFreqFailWaitingTime_eq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]
    simp only [Nat.reduceSub, hI12, Finset.sum_insert hm12, Finset.sum_singleton,
      coeffKBar_def, coeffLBar_def]
    norm_num [posCompositionsOfLengthInt_zero_left, posCompositionsOfLengthInt_one_left,
      posCompositionsOfLengthInt_two_two, h21, runPairQSum_def, exp00_def, exp10_def,
      Finset.prod_range_succ]
  · rw [qBinaryMeasure_real_soonerFreqWaitingTime_eq_sub_qBinom (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]
    have hI11 : Finset.Icc 1 1 = {1} := by decide
    have hI21 : Finset.Icc 2 1 = ∅ := by decide
    simp only [Nat.reduceAdd, Nat.reduceSub, hI11, hI21, Finset.sum_singleton, Finset.sum_empty,
      QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right]
    norm_num [Finset.prod_range_succ]

end Papers.arxiv_2206_13053
