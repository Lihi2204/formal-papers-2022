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
# Exact PMFs of Sooner and Later Run-Quota Waiting Times

Exact probability mass functions, classical $q = 1$ specializations, $q \to 1^-$ left-limit
theorems, and rational counterexamples for the sooner ($W_S$) and later ($W_L$) run-quota waiting
times in Section 3 of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v6`, `q-sooner_and_laterf_combine_2022-12-03.tex`).

## Main declarations

* **Section 3.1 ($W_S$, Theorem 3.1 & Remark 5)**:
  `qBinaryMeasure_real_soonerRunSuccWaitingTime_of_lt`, `..._soonerRunFailWaitingTime_of_lt`,
  `..._soonerRunWaitingTime_of_lt`, `..._soonerRunSuccWaitingTime_self`,
  `..._soonerRunFailWaitingTime_self`, `..._soonerRunSuccWaitingTime_gt`,
  `..._soonerRunFailWaitingTime_gt`, `..._soonerRunWaitingTime_eq`, `qBinaryMeasure_one_real_*`,
  and `tendsto_qBinaryMeasure_real_soonerRun*_nhdsLT_one`.
* **Section 3.2 ($W_L$, Theorem 3.2 & Remark 14)**:
  `qBinaryMeasure_real_laterRunWaitingTime_of_lt`, `..._laterRunSuccWaitingTime_eq`,
  `..._laterRunFailWaitingTime_eq`, `..._laterRunWaitingTime_eq`, `qBinaryMeasure_one_real_*`,
  and `tendsto_qBinaryMeasure_real_laterRun*_nhdsLT_one`.

## Source correspondence

* Section 3.1 (`\label{thm:3.1}`, Remark 5, lines 1062–1096, 1543–1583).
* Section 3.2 (`\label{thm:3.2}`, Remark 14, lines 2989–3017, 3379–3423).

## Formalization Notes

* `\label{thm:3.1}` (lines 1092–1093) and Remark 5 (line 1566) of `arXiv:2206.13053v6` start the
  outer sum of $f_{q, S}^{(0)}(n; \theta)$ and $P_S^{(0)}(n)$ at $i = 1$ instead of $i = 0$
  (`soonerRunFailWaitingTime_counterexample_printed_thm_3_1`,
  `soonerRunFailWaitingTime_one_counterexample_printed_remark_5`).
* Remark 5 (lines 1557–1558) prints $S(s - 1, \cdot) + S(s - 1, \cdot)$ instead of
  $S(s - 1, \cdot) + S(s, \cdot)$ (`soonerRunSuccWaitingTime_one_counterexample_printed_remark_5`).
* `\label{thm:3.2}` (lines 3006–3007) prints subscript $k_2 - 1$ instead of $k_2$ on $E$ and $F$
  (`laterRunSuccWaitingTime_counterexample_printed_thm_3_2`).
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

private lemma run_self_iff_prefixWords_eq_replicate {b : Bool} {k k' : ℕ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (ω : ℕ → Bool) :
    (longestRun b (k - 1) ω < k ∧ longestRun (!b) (k - 1) ω < k' ∧
        k ≤ longestRun b k ω ∧ longestRun (!b) k ω < k' ∧ ω (k - 1) = b) ↔
      prefixWords k ω = List.replicate k b := by
  constructor
  · rintro ⟨_, _, hge, _, _⟩; rw [longestRun_eq_listLongestRun] at hge
    have hcb := count_ge_of_le_listLongestRun hge
    have hsum := count_true_add_count_false (prefixWords k ω)
    have hnot : (prefixWords k ω).count (!b) = 0 := by
      have := length_prefixWords k ω; cases b <;> simp at hcb ⊢ <;> omega
    refine List.eq_replicate_iff.mpr ⟨length_prefixWords k ω, fun c hc ↦ ?_⟩
    cases b <;> cases c <;> first | rfl | exact absurd hc (List.count_eq_zero.mp hnot)
  · intro hpref
    have hnot : longestRun (!b) k ω = 0 := by
      rw [longestRun_eq_listLongestRun, hpref]; simpa using listLongestRun_replicate_not k (!b)
    have hnot' : longestRun (!b) (k - 1) ω ≤ 0 :=
      hnot ▸ monotone_longestRun (!b) ω (Nat.sub_le k 1)
    have hgl := getLast?_prefixWords hk ω
    rw [hpref, List.getLast?_replicate, ite_eq_right (by omega), Option.some.injEq] at hgl
    refine ⟨(longestRun_le b (k - 1) ω).trans_lt (by omega), by omega, ?_, by omega, hgl.symm⟩
    rw [longestRun_eq_listLongestRun, hpref, listLongestRun_replicate_self]

private lemma sooner_dir_iff {b : Bool} {k k' n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (longestRun b (n - 1) ω < k ∧ longestRun (!b) (n - 1) ω < k' ∧
        k ≤ longestRun b n ω ∧ longestRun (!b) n ω < k' ∧ ω (n - 1) = b) ↔
      listLongestRun b (prefixWords n ω).dropLast < k ∧ k ≤ listLongestRun b (prefixWords n ω) ∧
        listLongestRun (!b) (prefixWords n ω) < k' := by
  refine ⟨fun ⟨h1, _, h2, h3, hb⟩ ↦ ⟨((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).1,
    ((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).2,
    longestRun_eq_listLongestRun (!b) n ω ▸ h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨hs1, hs2, hb⟩ := (longestRun_lt_and_le_iff hk hn ω).mpr ⟨h1, h2⟩
  have hf : longestRun (!b) n ω < k' := (longestRun_eq_listLongestRun (!b) n ω).symm ▸ h3
  exact ⟨hs1, (monotone_longestRun (!b) ω (Nat.sub_le n 1)).trans_lt hf, hs2, hf, hb⟩

private lemma and_perm5 {A B C D E : Prop} : (A ∧ B ∧ C ∧ D ∧ E) ↔ (B ∧ A ∧ D ∧ C ∧ E) := by tauto

private lemma mul_prod_qpow (a b c d : ℝ) : a * b * (c * d) = a * c * b * d := by ring

private lemma later_dir_iff {b : Bool} {k k' n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (longestRun b (n - 1) ω < k ∧ k' ≤ longestRun (!b) (n - 1) ω ∧
        k ≤ longestRun b n ω ∧ k' ≤ longestRun (!b) n ω ∧ ω (n - 1) = b) ↔
      listLongestRun b (prefixWords n ω).dropLast < k ∧ k ≤ listLongestRun b (prefixWords n ω) ∧
        k' ≤ listLongestRun (!b) (prefixWords n ω) := by
  refine ⟨fun ⟨h1, _, h2, h3, hb⟩ ↦ ⟨((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).1,
    ((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).2,
    longestRun_eq_listLongestRun (!b) n ω ▸ h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨hs1, hs2, hb⟩ := (longestRun_lt_and_le_iff hk hn ω).mpr ⟨h1, h2⟩
  have hf : k' ≤ longestRun (!b) n ω := (longestRun_eq_listLongestRun (!b) n ω).symm ▸ h3
  have hfprev := longestRun_sub_one_of_ne (b := !b) (ω := ω) hn (by rw [hb]; cases b <;> decide)
  exact ⟨hs1, hfprev.symm ▸ hf, hs2, hf, hb⟩

private lemma count_false_bounds_of_terminal_true {k₁ n : ℕ} {w : List Bool} (hk₁ : 1 ≤ k₁)
    (hn : k₁ < n) (hlen : w.length = n) (hlt : listLongestRun true w.dropLast < k₁)
    (hge : k₁ ≤ listLongestRun true w) : 1 ≤ w.count false ∧ w.count false ≤ n - k₁ := by
  rcases (listLongestRun_dropLast_decomp_iff hk₁).mp ⟨hge, hlt⟩ with ⟨u, rfl, hulen, _, hlast⟩
  simp only [List.length_append, List.length_replicate] at hlen hulen
  have hpos : 1 ≤ u.count false :=
    List.count_pos_iff.mpr (List.mem_of_mem_getLast? (hlast (by omega)))
  have hle : u.count false ≤ u.length := List.count_le_length
  have hcf : (u ++ List.replicate k₁ true).count false = u.count false := by
    simp [List.count_replicate]
  exact ⟨by omega, by omega⟩

private lemma exceedsCompositionsInt_eq_empty_of_gt {i k s : ℕ} (hk : 1 ≤ k)
    (hs : i - k + 1 < s) : exceedsCompositionsInt (i : ℤ) s (k - 1) = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp (by rw [exceedsCompositionsInt_nonempty_iff]; omega)

private lemma boundedPosCompositionsInt_two_right (ℓ : ℕ) (m : ℤ) :
    boundedPosCompositionsInt ℓ m 2 = if m = ℓ then {List.replicate ℓ 1} else ∅ := by
  ext x; simp only [mem_boundedPosCompositionsInt_iff]
  split_ifs with hm
  · subst hm; simp only [Finset.mem_singleton]
    refine ⟨fun ⟨hlen, hpos, hlt, _⟩ ↦ List.eq_replicate_iff.mpr
      ⟨hlen, fun v hv ↦ by have := hpos v hv; have := hlt v hv; omega⟩, ?_⟩
    rintro rfl; simp [List.mem_replicate]
  · simp only [Finset.notMem_empty, iff_false]; rintro ⟨hlen, hpos, hlt, hsum⟩
    have hx : x = List.replicate ℓ 1 := List.eq_replicate_iff.mpr
      ⟨hlen, fun v hv ↦ by have := hpos v hv; have := hlt v hv; omega⟩
    subst hx; simp at hsum; omega

private lemma boundedPosCount_two_mid (ℓ : ℕ) (m : ℤ) :
    boundedPosCount ℓ 2 m = if m = ℓ then 1 else 0 := by
  rw [boundedPosCount_def, boundedPosCompositionsInt_two_right]; split_ifs <;> simp

private lemma sum_words_terminal_true_eq (q : ℝ) {n k₁ i : ℕ} (hk₁ : 1 ≤ k₁) (hn : k₁ < n)
    (hi1 : 1 ≤ i) (hink : i ≤ n - k₁) (P₂ : ℕ → Prop) [DecidablePred P₂] :
    (∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count false = i ∧
        listLongestRun true w.dropLast < k₁ ∧ k₁ ≤ listLongestRun true w ∧
        P₂ (listLongestRun false w)), q ^ zeroOnePairs w) =
      q ^ (i * k₁) * ∑ s ∈ Finset.Icc 1 i,
        (runPairQSum q exp00 (boundedPosCompositionsInt (s - 1) ((n - k₁ : ℕ) - i) k₁)
            ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0)) +
         runPairQSum q exp10 (boundedPosCompositionsInt s ((n - k₁ : ℕ) - i) k₁)
            ((posCompositionsOfLength s i).filter fun y ↦ P₂ (y.foldr max 0))) := by
  have hlen : allBoolWords (n - k₁) = allBoolWords ((n - k₁ - i) + i) :=
    congrArg allBoolWords (by omega)
  rw [sum_words_append_replicate_true_eq q hk₁ hn i P₂, hlen,
    sum_words_getLast_false_eq q (n - k₁ - i) i hi1 (· < k₁) P₂]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [filter_foldr_max_lt_posCompositionsOfLength hk₁,
    filter_foldr_max_lt_posCompositionsOfLength hk₁,
    ← boundedPosCompositionsInt_natCast, ← boundedPosCompositionsInt_natCast, Int.ofNat_sub hink]

private lemma sum_words_terminal_false_eq (q : ℝ) {n k₂ r : ℕ} (m : ℕ) (hk₂ : 1 ≤ k₂)
    (hn : k₂ < n) (hrk₂ : k₂ ≤ r) (hm : 1 ≤ m) (hsum : n - k₂ = m + (r - k₂))
    (P₁ : ℕ → Prop) [DecidablePred P₁] :
    (∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count false = r ∧
        listLongestRun false w.dropLast < k₂ ∧ k₂ ≤ listLongestRun false w ∧
        P₁ (listLongestRun true w)), q ^ zeroOnePairs w) =
      ∑ s ∈ Finset.Icc 1 m,
        (runPairQSum q exp11 ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
            (boundedPosCompositionsInt (s - 1) (r - k₂ : ℕ) k₂) +
         runPairQSum q exp01 ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
            (boundedPosCompositionsInt s (r - k₂ : ℕ) k₂)) := by
  have hlen : allBoolWords (n - k₂) = allBoolWords (m + (r - k₂)) := congrArg allBoolWords hsum
  rw [sum_words_append_replicate_false_eq q hk₂ hn hrk₂ P₁, hlen,
    sum_words_getLast_true_eq q m (r - k₂) hm P₁ (· < k₂)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [filter_foldr_max_lt_posCompositionsOfLength hk₂,
    filter_foldr_max_lt_posCompositionsOfLength hk₂,
    ← boundedPosCompositionsInt_natCast, ← boundedPosCompositionsInt_natCast]

private lemma coeffA_add_coeffB_one {s : ℕ} (hs : 1 ≤ s) (k₁ k₂ : ℕ) (m r : ℤ) :
    coeffA 1 k₁ k₂ m r s + coeffB 1 k₁ k₂ m r s = (boundedPosCount s k₂ r : ℝ) *
      ((boundedPosCount (s - 1) k₁ m : ℝ) + (boundedPosCount s k₁ m : ℝ)) := by
  rw [coeffA_def, coeffB_def, ite_eq_left hs, ite_eq_left hs, runPairQSum_one, runPairQSum_one,
    card_boundedPosCompositionsInt, card_boundedPosCompositionsInt,
    card_boundedPosCompositionsInt]; ring

private lemma coeffC_add_coeffD_one {s : ℕ} (hs : 1 ≤ s) (k₁ k₂ : ℕ) (m r : ℤ) :
    coeffC 1 k₁ k₂ m r s + coeffD 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) *
      ((boundedPosCount (s - 1) k₂ r : ℝ) + (boundedPosCount s k₂ r : ℝ)) := by
  rw [coeffC_def, coeffD_def, ite_eq_left hs, ite_eq_left hs, runPairQSum_one, runPairQSum_one,
    card_boundedPosCompositionsInt, card_boundedPosCompositionsInt,
    card_boundedPosCompositionsInt]; ring

private lemma coeffE_add_coeffF_one {s k₂ : ℕ} (hs : 1 ≤ s) (hk₂ : 1 ≤ k₂) (k₁ : ℕ) (m r : ℤ) :
    coeffE 1 k₁ k₂ m r s + coeffF 1 k₁ k₂ m r s = (exceedsPosCount s k₂ r : ℝ) *
      ((boundedPosCount (s - 1) k₁ m : ℝ) + (boundedPosCount s k₁ m : ℝ)) := by
  rw [coeffE_def, coeffF_def, ite_eq_left ⟨hs, hk₂⟩, ite_eq_left ⟨hs, hk₂⟩, runPairQSum_one,
    runPairQSum_one, card_boundedPosCompositionsInt, card_boundedPosCompositionsInt,
    card_exceedsCompositionsInt hk₂]; ring

private lemma coeffG_add_coeffH_one {s k₁ : ℕ} (hs : 1 ≤ s) (hk₁ : 1 ≤ k₁) (k₂ : ℕ) (m r : ℤ) :
    coeffG 1 k₁ k₂ m r s + coeffH 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) *
      ((boundedPosCount (s - 1) k₂ r : ℝ) + (boundedPosCount s k₂ r : ℝ)) := by
  rw [coeffG_def, coeffH_def, ite_eq_left ⟨hs, hk₁⟩, ite_eq_left ⟨hs, hk₁⟩, runPairQSum_one,
    runPairQSum_one, card_boundedPosCompositionsInt, card_boundedPosCompositionsInt,
    card_exceedsCompositionsInt hk₁]; ring

private lemma tendsto_of_continuous_eq_on_Ioo {f g : ℝ → ℝ} (hg : Continuous g)
    (h1 : f 1 = g 1) (hIoo : ∀ q : ℝ, 0 < q → q < 1 → f q = g q) :
    Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
  rw [h1]; refine (hg.tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq; exact (hIoo q hq.1 hq.2).symm

/-! ### Section 3.1: Sooner run-quota waiting time $W_S$ (Theorem 3.1 & Remark 5) -/

/-- `soonerRunSuccWaitingTime k₁ k₂` has probability zero strictly below `k₁`. -/
theorem qBinaryMeasure_real_soonerRunSuccWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hW := Set.ext_iff.mp (setOf_soonerRunWaitingTime_eq_union hk₁ hk₂ 0) ω |>.mpr (Or.inl hω)
    have := min_le_of_soonerRunWaitingTime_eq hk₁ hk₂ hW; omega
  · have hge := ((soonerRunSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hnpos ω).mp hω).2.2.1
    rw [longestSuccessRun_def] at hge; exact absurd (hge.trans (longestRun_le true n ω)) (by omega)

/-- `soonerRunFailWaitingTime k₁ k₂` has probability zero strictly below `k₂`. -/
theorem qBinaryMeasure_real_soonerRunFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hW := Set.ext_iff.mp (setOf_soonerRunWaitingTime_eq_union hk₁ hk₂ 0) ω |>.mpr (Or.inr hω)
    have := min_le_of_soonerRunWaitingTime_eq hk₁ hk₂ hW; omega
  · have hge := ((soonerRunFailWaitingTime_eq_natCast_iff hk₁ hk₂ hnpos ω).mp hω).2.2.2.1
    rw [longestFailureRun_def] at hge
    exact absurd (hge.trans (longestRun_le false n ω)) (by omega)

/-- `soonerRunWaitingTime k₁ k₂` has probability zero for `n < min k₁ k₂`. -/
theorem qBinaryMeasure_real_soonerRunWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < min k₁ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun _ hω ↦
    not_le_of_gt hn (min_le_of_soonerRunWaitingTime_eq hk₁ hk₂ hω)

/-- At boundary step `n = k₁`, `soonerRunSuccWaitingTime k₁ k₂` has probability `θ ^ k₁`. -/
theorem qBinaryMeasure_real_soonerRunSuccWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (k₁ : ℕ∞)} = θ ^ k₁ := by
  have hset : {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (k₁ : ℕ∞)} =
      {ω | prefixWords (List.replicate k₁ true).length ω = List.replicate k₁ true} := by
    ext ω; simp only [Set.mem_ofPred_eq, List.length_replicate,
      soonerRunSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hk₁, longestSuccessRun_def,
      longestFailureRun_def]
    exact run_self_iff_prefixWords_eq_replicate (b := true) hk₁ hk₂ ω
  rw [hset, qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]

/-- At boundary step `n = k₂`, `soonerRunFailWaitingTime k₁ k₂` has probability
`∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)`. -/
theorem qBinaryMeasure_real_soonerRunFailWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (k₂ : ℕ∞)} =
      ∏ j ∈ Finset.range k₂, (1 - θ * q ^ j) := by
  have hset : {ω | soonerRunFailWaitingTime k₁ k₂ ω = (k₂ : ℕ∞)} =
      {ω | prefixWords (List.replicate k₂ false).length ω = List.replicate k₂ false} := by
    ext ω; simp only [Set.mem_ofPred_eq, List.length_replicate,
      soonerRunFailWaitingTime_eq_natCast_iff hk₁ hk₂ hk₂, longestSuccessRun_def,
      longestFailureRun_def]
    exact and_perm5.trans (run_self_iff_prefixWords_eq_replicate (b := false) hk₂ hk₁ ω)
  rw [hset, qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]

/-- Exact PMF of `soonerRunSuccWaitingTime k₁ k₂` for `k₁ < n` in terms of `coeffA` and `coeffB`. -/
theorem qBinaryMeasure_real_soonerRunSuccWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ < n) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * q ^ (i * k₁) *
        (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 i,
          (coeffA q k₁ k₂ ((n - k₁ : ℕ) - i) i s + coeffB q k₁ k₂ ((n - k₁ : ℕ) - i) i s) := by
  have hn1 : 1 ≤ n := by omega
  let Q (w : List Bool) : Prop :=
    listLongestRun true w.dropLast < k₁ ∧ k₁ ≤ listLongestRun true w ∧ listLongestRun false w < k₂
  have hset : {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, soonerRunSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hn1,
      longestSuccessRun_def, longestFailureRun_def, Q]
    exact sooner_dir_iff (b := true) hk₁ hn1 ω
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc 1 (n - k₁) :=
    fun _ hlen ⟨hlt, hge, _⟩ ↦ Finset.mem_Icc.mpr
      (count_false_bounds_of_terminal_true hk₁ hn hlen hlt hge)
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hink⟩ := Finset.mem_Icc.mp hi
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
    sum_words_terminal_true_eq q hk₁ hn hi1 hink (· < k₂), mul_prod_qpow]
  congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 := (Finset.mem_Icc.mp hs).1
  rw [filter_foldr_max_lt_posCompositionsOfLength hk₂, ← boundedPosCompositionsInt_natCast,
    coeffA_def, coeffB_def, ite_eq_left hs1, ite_eq_left hs1]

/-- Exact PMF of `soonerRunFailWaitingTime k₁ k₂` for `k₂ < n` in terms of `coeffC` and `coeffD`,
summing from `i = 0` so trajectories with zero earlier failures are included. -/
theorem qBinaryMeasure_real_soonerRunFailWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₂ < n) :
    (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc 0 (n - k₂), θ ^ (n - k₂ - i) *
        (∏ j ∈ Finset.range (i + k₂), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 (n - k₂ - i),
          (coeffC q k₁ k₂ ((n - k₂ : ℕ) - i) i s + coeffD q k₁ k₂ ((n - k₂ : ℕ) - i) i s) := by
  have hn1 : 1 ≤ n := by omega
  let Q (w : List Bool) : Prop :=
    listLongestRun false w.dropLast < k₂ ∧ k₂ ≤ listLongestRun false w ∧ listLongestRun true w < k₁
  have hset : {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, soonerRunFailWaitingTime_eq_natCast_iff hk₁ hk₂ hn1,
      longestSuccessRun_def, longestFailureRun_def, Q]
    exact and_perm5.trans (sooner_dir_iff (b := false) (k' := k₁) hk₂ hn1 ω)
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc k₂ n := fun w hlen ⟨_, hge, _⟩ ↦
    Finset.mem_Icc.mpr ⟨count_ge_of_le_listLongestRun hge, hlen ▸ List.count_le_length⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  have hbij : Finset.Icc k₂ n = (Finset.Icc 0 (n - k₂)).image (· + k₂) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - k₂, ⟨Nat.zero_le _, by omega⟩, by omega⟩,
      by rintro ⟨i, ⟨_, hi⟩, rfl⟩; omega⟩
  rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hink : i ≤ n - k₂ := (Finset.mem_Icc.mp hi).2
  rw [show n - (i + k₂) = n - k₂ - i by omega]
  rcases Nat.eq_zero_or_pos (n - k₂ - i) with hm0 | hmpos
  · rw [show ((allBoolWords n).filter fun w ↦ w.count false = i + k₂ ∧ Q w) = _ from rfl,
      sum_words_append_replicate_false_eq q hk₂ hn (Nat.le_add_left k₂ i) (· < k₁),
      Nat.add_sub_cancel]
    have hemp : ((allBoolWords (n - k₂)).filter fun u ↦ u.count false = i ∧
        u.getLast? = some true ∧ listLongestRun true u < k₁ ∧ listLongestRun false u < k₂) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun u hu ⟨hcf, hgl, _, _⟩ ↦ ?_
      rw [mem_allBoolWords_iff] at hu
      have hpos : 1 ≤ u.count true := List.count_pos_iff.mpr (List.mem_of_mem_getLast? hgl)
      have hsum := count_true_add_count_false u; omega
    rw [hemp, Finset.sum_empty, hm0]; simp
  · rw [show ((allBoolWords n).filter fun w ↦ w.count false = i + k₂ ∧ Q w) = _ from rfl,
      sum_words_terminal_false_eq q (n - k₂ - i) hk₂ hn (Nat.le_add_left k₂ i) hmpos (by omega)
        (· < k₁)]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    rw [Nat.add_sub_cancel, filter_foldr_max_lt_posCompositionsOfLength hk₁,
      ← boundedPosCompositionsInt_natCast, Int.ofNat_sub hink,
      coeffC_def, coeffD_def, ite_eq_left hs1, ite_eq_left hs1]

private lemma qBinaryMeasure_real_soonerRunSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      if n = k₁ then θ ^ k₁
      else ∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * q ^ (i * k₁) *
        (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 i,
          (coeffA q k₁ k₂ ((n - k₁ : ℕ) - i) i s + coeffB q k₁ k₂ ((n - k₁ : ℕ) - i) i s) := by
  rcases lt_trichotomy n k₁ with hlt | rfl | hgt
  · rw [ite_eq_right (ne_of_lt hlt),
      qBinaryMeasure_real_soonerRunSuccWaitingTime_of_lt q θ hk₁ hk₂ hlt,
      Nat.sub_eq_zero_of_le hlt.le]; simp
  · rw [ite_eq_left rfl, qBinaryMeasure_real_soonerRunSuccWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂]
  · rw [ite_eq_right (ne_of_gt hgt),
      qBinaryMeasure_real_soonerRunSuccWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂ hgt]

private lemma qBinaryMeasure_real_soonerRunFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      if n = k₂ then ∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)
      else ∑ i ∈ Finset.Icc 0 (n - k₂), θ ^ (n - k₂ - i) *
        (∏ j ∈ Finset.range (i + k₂), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 (n - k₂ - i),
          (coeffC q k₁ k₂ ((n - k₂ : ℕ) - i) i s + coeffD q k₁ k₂ ((n - k₂ : ℕ) - i) i s) := by
  rcases lt_trichotomy n k₂ with hlt | rfl | hgt
  · rw [ite_eq_right (ne_of_lt hlt),
      qBinaryMeasure_real_soonerRunFailWaitingTime_of_lt q θ hk₁ hk₂ hlt,
      Nat.sub_eq_zero_of_le hlt.le]; simp
  · rw [ite_eq_left rfl, qBinaryMeasure_real_soonerRunFailWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂]
  · rw [ite_eq_right (ne_of_gt hgt),
      qBinaryMeasure_real_soonerRunFailWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂ hgt]

/-- Complete PMF of `soonerRunWaitingTime k₁ k₂` across all `n : ℕ` (including `min k₁ k₂ ≤ n`). -/
theorem qBinaryMeasure_real_soonerRunWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (if n = k₁ then θ ^ k₁
       else ∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * q ^ (i * k₁) *
         (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 i,
           (coeffA q k₁ k₂ ((n - k₁ : ℕ) - i) i s + coeffB q k₁ k₂ ((n - k₁ : ℕ) - i) i s)) +
      (if n = k₂ then ∏ j ∈ Finset.range k₂, (1 - θ * q ^ j)
       else ∑ i ∈ Finset.Icc 0 (n - k₂), θ ^ (n - k₂ - i) *
         (∏ j ∈ Finset.range (i + k₂), (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 (n - k₂ - i),
           (coeffC q k₁ k₂ ((n - k₂ : ℕ) - i) i s + coeffD q k₁ k₂ ((n - k₂ : ℕ) - i) i s)) := by
  rw [qBinaryMeasure_real_soonerRunWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_real_soonerRunSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂,
    qBinaryMeasure_real_soonerRunFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂]

/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunSuccWaitingTime` for `k₁ < n` in terms of
`boundedPosCount`, with repaired factor `S(s - 1, k₁, n - k₁ - i) + S(s, k₁, n - k₁ - i)`. -/
theorem qBinaryMeasure_one_real_soonerRunSuccWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
        ∑ s ∈ Finset.Icc 1 i, (boundedPosCount s k₂ i : ℝ) *
          ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
            (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) := by
  rw [qBinaryMeasure_real_soonerRunSuccWaitingTime_gt zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ coeffA_add_coeffB_one (Finset.mem_Icc.mp hs).1 _ _ _ _

/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunFailWaitingTime` for `k₂ < n` in terms of
`boundedPosCount`, summing from `i = 0` to `n - k₂`. -/
theorem qBinaryMeasure_one_real_soonerRunFailWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₂ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc 0 (n - k₂), θ ^ (n - k₂ - i) * (1 - θ) ^ (i + k₂) *
        ∑ s ∈ Finset.Icc 1 (n - k₂ - i), (boundedPosCount s k₁ ((n - k₂ : ℕ) - i) : ℝ) *
          ((boundedPosCount (s - 1) k₂ i : ℝ) + (boundedPosCount s k₂ i : ℝ)) := by
  rw [qBinaryMeasure_real_soonerRunFailWaitingTime_gt zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ coeffC_add_coeffD_one (Finset.mem_Icc.mp hs).1 _ _ _ _

/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunWaitingTime k₁ k₂` across all `n : ℕ`. -/
theorem qBinaryMeasure_one_real_soonerRunWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (if n = k₁ then θ ^ k₁
       else ∑ i ∈ Finset.Icc 1 (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
         ∑ s ∈ Finset.Icc 1 i, (boundedPosCount s k₂ i : ℝ) *
           ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
             (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ))) +
      (if n = k₂ then (1 - θ) ^ k₂
       else ∑ i ∈ Finset.Icc 0 (n - k₂), θ ^ (n - k₂ - i) * (1 - θ) ^ (i + k₂) *
         ∑ s ∈ Finset.Icc 1 (n - k₂ - i), (boundedPosCount s k₁ ((n - k₂ : ℕ) - i) : ℝ) *
           ((boundedPosCount (s - 1) k₂ i : ℝ) + (boundedPosCount s k₂ i : ℝ))) := by
  rw [qBinaryMeasure_real_soonerRunWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ n]
  congr 1 <;> split_ifs <;> simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]
  · exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ hs ↦
      coeffA_add_coeffB_one (Finset.mem_Icc.mp hs).1 _ _ _ _)
  · exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ hs ↦
      coeffC_add_coeffD_one (Finset.mem_Icc.mp hs).1 _ _ _ _)

/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})) :=
  tendsto_of_continuous_eq_on_Ioo (by split_ifs <;> fun_prop)
    (qBinaryMeasure_real_soonerRunSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ n)
    fun _ hq0 hq1 ↦
      qBinaryMeasure_real_soonerRunSuccWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ n

/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})) :=
  tendsto_of_continuous_eq_on_Ioo (by split_ifs <;> fun_prop)
    (qBinaryMeasure_real_soonerRunFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ n)
    fun _ hq0 hq1 ↦
      qBinaryMeasure_real_soonerRunFailWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ n

/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  simp only [qBinaryMeasure_real_soonerRunWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_soonerRunSuccWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n).add
    (tendsto_qBinaryMeasure_real_soonerRunFailWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n)

/-! ### Section 3.2: Later run-quota waiting time $W_L$ (Theorem 3.2 & Remark 14) -/

/-- `laterRunWaitingTime k₁ k₂` has probability zero strictly below `k₁ + k₂`. -/
theorem qBinaryMeasure_real_laterRunWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun _ hω ↦
    not_le_of_gt hn (add_le_of_laterRunWaitingTime_eq hk₁ hk₂ hω)

private lemma qBinaryMeasure_real_laterRunSuccWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hn
    (add_le_of_laterRunWaitingTime_eq hk₁ hk₂
      (Set.ext_iff.mp (setOf_laterRunWaitingTime_eq_union hk₁ hk₂ n) ω |>.mpr (Or.inl hω)))

private lemma qBinaryMeasure_real_laterRunFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = 0 := by
  suffices h : {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = ∅ by simp [h]
  exact Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hn
    (add_le_of_laterRunWaitingTime_eq hk₁ hk₂
      (Set.ext_iff.mp (setOf_laterRunWaitingTime_eq_union hk₁ hk₂ n) ω |>.mpr (Or.inr hω)))

/-- Exact PMF of `laterRunSuccWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` in terms of `coeffE` and
`coeffF` (with repaired threshold parameter `k₂` corresponding to failure runs at least `k₂`). -/
theorem qBinaryMeasure_real_laterRunSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * q ^ (i * k₁) *
        (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 (i - k₂ + 1),
          (coeffE q k₁ k₂ ((n - k₁ : ℕ) - i) i s + coeffF q k₁ k₂ ((n - k₁ : ℕ) - i) i s) := by
  have hnk₁ : k₁ < n := by omega
  have hn1 : 1 ≤ n := by omega
  let Q (w : List Bool) : Prop :=
    listLongestRun true w.dropLast < k₁ ∧ k₁ ≤ listLongestRun true w ∧ k₂ ≤ listLongestRun false w
  have hset : {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, laterRunSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hn1,
      longestSuccessRun_def, longestFailureRun_def, Q]
    exact later_dir_iff (b := true) hk₁ hn1 ω
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc k₂ (n - k₁) :=
    fun _ hlen ⟨hlt, hge, hfge⟩ ↦ Finset.mem_Icc.mpr
      ⟨count_ge_of_le_listLongestRun hfge,
        (count_false_bounds_of_terminal_true hk₁ hnk₁ hlen hlt hge).2⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hik₂, hink⟩ := Finset.mem_Icc.mp hi
  rw [show ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = _ from rfl,
    sum_words_terminal_true_eq q hk₁ hnk₁ (by omega) hink (k₂ ≤ ·), mul_prod_qpow]
  congr 1; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : i - k₂ + 1 ≤ i))]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    rw [filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
      coeffE_def, coeffF_def, ite_eq_left ⟨hs1, hk₂⟩, ite_eq_left ⟨hs1, hk₂⟩]
  · intro s hs hnot; rw [Finset.mem_Icc] at hs hnot
    rw [filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
      exceedsCompositionsInt_eq_empty_of_gt hk₂ (by omega)]; simp

/-- Exact PMF of `laterRunFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` in terms of `coeffG` and
`coeffH`. -/
theorem qBinaryMeasure_real_laterRunFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc k₁ (n - k₂), θ ^ i * (∏ j ∈ Finset.range (n - i), (1 - θ * q ^ j)) *
        ∑ s ∈ Finset.Icc 1 (i - k₁ + 1),
          (coeffG q k₁ k₂ i ((n - k₂ : ℕ) - i) s + coeffH q k₁ k₂ i ((n - k₂ : ℕ) - i) s) := by
  have hnk₂ : k₂ < n := by omega
  have hn1 : 1 ≤ n := by omega
  let Q (w : List Bool) : Prop :=
    listLongestRun false w.dropLast < k₂ ∧ k₂ ≤ listLongestRun false w ∧ k₁ ≤ listLongestRun true w
  have hset : {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, laterRunFailWaitingTime_eq_natCast_iff hk₁ hk₂ hn1,
      longestSuccessRun_def, longestFailureRun_def, Q]
    exact and_perm5.trans (later_dir_iff (b := false) (k' := k₁) hk₂ hn1 ω)
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ Finset.Icc k₂ (n - k₁) := by
    rintro w hlen ⟨_, hfge, hsge⟩
    have hcf := count_ge_of_le_listLongestRun hfge
    have hct := count_ge_of_le_listLongestRun hsge
    have hsum := count_true_add_count_false w; exact Finset.mem_Icc.mpr ⟨hcf, by omega⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp]
  refine Finset.sum_bij (fun r _ ↦ n - r) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
    (fun _ hr₁ _ hr₂ _ ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
    (fun i hi ↦ ⟨n - i, by rw [Finset.mem_Icc] at hi ⊢; omega, by rw [Finset.mem_Icc] at hi; omega⟩)
    fun r hr ↦ ?_
  obtain ⟨hrk₂, hrnk₁⟩ := Finset.mem_Icc.mp hr
  set i := n - r
  have hink₂ : i ≤ n - k₂ := by omega
  rw [show r = n - i by omega,
    show ((allBoolWords n).filter fun w ↦ w.count false = n - i ∧ Q w) = _ from rfl,
    sum_words_terminal_false_eq q i hk₂ hnk₂ (by omega) (by omega) (by omega) (k₁ ≤ ·)]
  congr 1; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : i - k₁ + 1 ≤ i))]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    rw [show n - i - k₂ = n - k₂ - i by omega, filter_le_foldr_max_posCompositionsOfLength hk₁,
      ← exceedsCompositionsInt_natCast, Int.ofNat_sub hink₂,
      coeffG_def, coeffH_def, ite_eq_left ⟨hs1, hk₁⟩, ite_eq_left ⟨hs1, hk₁⟩]
  · intro s hs hnot; rw [Finset.mem_Icc] at hs hnot
    rw [filter_le_foldr_max_posCompositionsOfLength hk₁, ← exceedsCompositionsInt_natCast,
      exceedsCompositionsInt_eq_empty_of_gt hk₁ (by omega)]; simp

/-- Complete PMF of `laterRunWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterRunWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * q ^ (i * k₁) *
         (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) * ∑ s ∈ Finset.Icc 1 (i - k₂ + 1),
           (coeffE q k₁ k₂ ((n - k₁ : ℕ) - i) i s + coeffF q k₁ k₂ ((n - k₁ : ℕ) - i) i s)) +
      (∑ i ∈ Finset.Icc k₁ (n - k₂), θ ^ i * (∏ j ∈ Finset.range (n - i), (1 - θ * q ^ j)) *
         ∑ s ∈ Finset.Icc 1 (i - k₁ + 1),
           (coeffG q k₁ k₂ i ((n - k₂ : ℕ) - i) s + coeffH q k₁ k₂ i ((n - k₂ : ℕ) - i) s)) := by
  rw [qBinaryMeasure_real_laterRunWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_real_laterRunSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_laterRunFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]

/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunSuccWaitingTime` for `k₁ + k₂ ≤ n` in terms of
`exceedsPosCount` and `boundedPosCount`. -/
theorem qBinaryMeasure_one_real_laterRunSuccWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
        ∑ s ∈ Finset.Icc 1 (i - k₂ + 1), (exceedsPosCount s k₂ i : ℝ) *
          ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
            (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) := by
  rw [qBinaryMeasure_real_laterRunSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦
    coeffE_add_coeffF_one (Finset.mem_Icc.mp hs).1 hk₂ _ _ _

/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunFailWaitingTime` for `k₁ + k₂ ≤ n` in terms of
`exceedsPosCount` and `boundedPosCount`. -/
theorem qBinaryMeasure_one_real_laterRunFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      ∑ i ∈ Finset.Icc k₁ (n - k₂), θ ^ i * (1 - θ) ^ (n - i) *
        ∑ s ∈ Finset.Icc 1 (i - k₁ + 1), (exceedsPosCount s k₁ i : ℝ) *
          ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
            (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ)) := by
  rw [qBinaryMeasure_real_laterRunFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦
    coeffG_add_coeffH_one (Finset.mem_Icc.mp hs).1 hk₁ _ _ _

/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_one_real_laterRunWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (∑ i ∈ Finset.Icc k₂ (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
         ∑ s ∈ Finset.Icc 1 (i - k₂ + 1), (exceedsPosCount s k₂ i : ℝ) *
           ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
             (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ))) +
      (∑ i ∈ Finset.Icc k₁ (n - k₂), θ ^ i * (1 - θ) ^ (n - i) *
         ∑ s ∈ Finset.Icc 1 (i - k₁ + 1), (exceedsPosCount s k₁ i : ℝ) *
           ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
             (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ))) := by
  rw [qBinaryMeasure_real_laterRunWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_one_real_laterRunSuccWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_one_real_laterRunFailWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn]

/-- Left-hand classical limit as $q \to 1^-$ of `laterRunSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · simp [qBinaryMeasure_real_laterRunSuccWaitingTime_of_lt _ θ hk₁ hk₂ hlt]
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_laterRunSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hge)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_laterRunSuccWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hge

/-- Left-hand classical limit as $q \to 1^-$ of `laterRunFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  rcases lt_or_ge n (k₁ + k₂) with hlt | hge
  · simp [qBinaryMeasure_real_laterRunFailWaitingTime_of_lt _ θ hk₁ hk₂ hlt]
  · exact tendsto_of_continuous_eq_on_Ioo (by fun_prop)
      (qBinaryMeasure_real_laterRunFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂ hge)
      fun _ hq0 hq1 ↦
        qBinaryMeasure_real_laterRunFailWaitingTime_eq hq0.le hq1.le hθ0 hθ1 hk₁ hk₂ hge

/-- Left-hand classical limit as $q \to 1^-$ of `laterRunWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)})) := by
  simp only [qBinaryMeasure_real_laterRunWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_laterRunSuccWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n).add
    (tendsto_qBinaryMeasure_real_laterRunFailWaitingTime_nhdsLT_one hθ0 hθ1 hk₁ hk₂ n)

/-! ### Concrete counterexamples to printed index/subscript formulas on `qBinaryMeasure` -/

/-- At `q = 1 / 2`, `θ = 1 / 3`, `k₁ = 2`, `k₂ = 1`, `n = 2`, `soonerRunFailWaitingTime 2 1 = 2`
has probability `2 / 9` (prefix `10`), whereas summing from `i = 1` instead of `i = 0` gives `0`. -/
theorem soonerRunFailWaitingTime_counterexample_printed_thm_3_1 :
    (qBinaryMeasure (1 / 2) (1 / 3)).real
        {ω | soonerRunFailWaitingTime 2 1 ω = ((2 : ℕ) : ℕ∞)} = 2 / 9 ∧
      (∑ i ∈ Finset.Icc 1 (2 - 1), (1 / 3 : ℝ) ^ (2 - 1 - i) *
        (∏ j ∈ Finset.range (i + 1), (1 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ j)) *
        ∑ s ∈ Finset.Icc 1 (2 - 1 - i),
          (coeffC (1 / 2) 2 1 ((2 - 1 : ℕ) - i) i s +
            coeffD (1 / 2) 2 1 ((2 - 1 : ℕ) - i) i s)) = 0 := by
  refine ⟨?_, by simp⟩
  rw [qBinaryMeasure_real_soonerRunFailWaitingTime_gt (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)]
  have ⟨hI01, hI11⟩ : Finset.Icc 0 1 = {0, 1} ∧ Finset.Icc 1 1 = {1} := by decide
  simp only [Nat.reduceSub, Nat.reduceAdd, hI01, hI11, coeffC_def, coeffD_def,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  norm_num [boundedPosCompositionsInt_two_right, boundedPosCompositionsInt_zero_left,
    boundedPosCompositionsInt_one_left, runPairQSum_def]

/-- At `q = 1`, `θ = 1 / 2`, `k₁ = 2`, `k₂ = 1`, `n = 2`, `soonerRunFailWaitingTime 2 1 = 2` has
probability `1 / 4` (prefix `10`), whereas summing the classical `boundedPosCount` formula from
`i = 1` instead of `i = 0` yields `0`. -/
theorem soonerRunFailWaitingTime_one_counterexample_printed_remark_5 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | soonerRunFailWaitingTime 2 1 ω = ((2 : ℕ) : ℕ∞)} = 1 / 4 ∧
      (∑ i ∈ Finset.Icc (1 : ℕ) (2 - 1),
        (1 / 2 : ℝ) ^ (2 - 1 - i) * (1 - (1 / 2 : ℝ)) ^ (i + 1) *
        ∑ s ∈ Finset.Icc 1 (2 - 1 - i), (boundedPosCount s 2 ((2 - 1 : ℕ) - i) : ℝ) *
          ((boundedPosCount (s - 1) 1 i : ℝ) + (boundedPosCount s 1 i : ℝ))) = 0 := by
  refine ⟨?_, by simp⟩
  rw [qBinaryMeasure_one_real_soonerRunFailWaitingTime_gt (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)]
  have ⟨hI01, hI11⟩ : Finset.Icc 0 1 = {0, 1} ∧ Finset.Icc 1 1 = {1} := by decide
  simp only [Nat.reduceSub, Nat.reduceAdd, hI01, hI11,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
    boundedPosCount_def]
  norm_num [boundedPosCompositionsInt_two_right, boundedPosCompositionsInt_zero_left,
    boundedPosCompositionsInt_one_left]

/-- At `q = 1`, `θ = 1 / 2`, `k₁ = 2`, `k₂ = 2`, `n = 4`, `soonerRunSuccWaitingTime 2 2 = 4` has
probability `1 / 16` (prefix `1011`), whereas duplicating `S(s - 1, k₁, n - k₁ - i)` yields `0`. -/
theorem soonerRunSuccWaitingTime_one_counterexample_printed_remark_5 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | soonerRunSuccWaitingTime 2 2 ω = ((4 : ℕ) : ℕ∞)} = 1 / 16 ∧
      (∑ i ∈ Finset.Icc 1 (4 - 2), (1 / 2 : ℝ) ^ (4 - i) * (1 - (1 / 2 : ℝ)) ^ i *
        ∑ s ∈ Finset.Icc 1 i, (boundedPosCount s 2 i : ℝ) *
          ((boundedPosCount (s - 1) 2 ((4 - 2 : ℕ) - i) : ℝ) +
            (boundedPosCount (s - 1) 2 ((4 - 2 : ℕ) - i) : ℝ))) = 0 := by
  have ⟨hI2, hI1⟩ : Finset.Icc 1 2 = {1, 2} ∧ Finset.Icc 1 1 = {1} := by decide
  rw [qBinaryMeasure_one_real_soonerRunSuccWaitingTime_gt (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)]
  simp only [Nat.reduceSub, hI2, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, hI1, boundedPosCount_two_mid]
  norm_num

/-- At `q = 1 / 2`, `θ = 1 / 2`, `k₁ = 2`, `k₂ = 3`, `n = 7` (`1 ≤ k₂ - 1`, `k₁ + k₂ ≤ n`),
`laterRunSuccWaitingTime 2 3 = 7` has probability `42525 / 134217728`, whereas replacing `k₂` by
`k₂ - 1` in `coeffE` and `coeffF` yields `47565 / 134217728` (counting `0010011`). -/
theorem laterRunSuccWaitingTime_counterexample_printed_thm_3_2 :
    (qBinaryMeasure (1 / 2) (1 / 2)).real
        {ω | laterRunSuccWaitingTime 2 3 ω = ((7 : ℕ) : ℕ∞)} = 42525 / 134217728 ∧
      (∑ i ∈ Finset.Icc 3 (7 - 2), (1 / 2 : ℝ) ^ (7 - i) * (1 / 2 : ℝ) ^ (i * 2) *
        (∏ j ∈ Finset.range i, (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)) *
        ∑ s ∈ Finset.Icc 1 (i - 3 + 1),
          (coeffE (1 / 2) 2 (3 - 1) ((7 - 2 : ℕ) - i) i s +
            coeffF (1 / 2) 2 (3 - 1) ((7 - 2 : ℕ) - i) i s)) = 47565 / 134217728 := by
  have ⟨hI35, hI11, hI12, hI13, hI23, hI33⟩ : Finset.Icc 3 5 = {3, 4, 5} ∧ Finset.Icc 1 1 = {1} ∧
      Finset.Icc 1 2 = {1, 2} ∧ Finset.Icc 1 3 = {1, 2, 3} ∧ Finset.Icc 2 3 = {2, 3} ∧
      Finset.Icc 3 3 = {3} := by decide
  have ⟨hm1, hm2, hm3, hm4, hm5⟩ : (3 : ℕ) ∉ ({4, 5} : Finset ℕ) ∧ (4 : ℕ) ∉ ({5} : Finset ℕ) ∧
      (1 : ℕ) ∉ ({2, 3} : Finset ℕ) ∧ (1 : ℕ) ∉ ({2} : Finset ℕ) ∧
      (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have hexp422 : runPairQSum (1 / 2) exp00 {[1]} (exceedsCompositionsInt 4 2 2) = 5 / 8 := by
    rw [runPairQSum_def, Finset.sum_singleton, show (2 : ℕ) = 1 + 1 from rfl,
      sum_exceedsCompositionsInt_succ_concat 1 4 2]
    simp only [Nat.reduceAdd, show (4 - (1 : ℕ) : ℤ).toNat = 3 by decide, hI12, hI33,
      Finset.sum_insert hm4, Finset.sum_singleton, exceedsCompositionsInt_one_mid,
      posCompositionsOfLengthInt_one_left]
    norm_num [show (4 - (2 : ℕ) : ℤ).toNat = 2 by decide,
      show (4 - (3 : ℕ) : ℤ).toNat = 1 by decide, List.concat_eq_append, exp00_def]
  have hexp421 : runPairQSum (1 / 2) exp00 {[1]} (exceedsCompositionsInt 4 2 1) = 7 / 8 := by
    rw [runPairQSum_def, Finset.sum_singleton, show (2 : ℕ) = 1 + 1 from rfl,
      sum_exceedsCompositionsInt_succ_concat 1 4 1]
    simp only [Nat.reduceAdd, show (4 - (1 : ℕ) : ℤ).toNat = 3 by decide, hI11, hI23,
      Finset.sum_insert hm5, Finset.sum_singleton, exceedsCompositionsInt_one_mid,
      posCompositionsOfLengthInt_one_left]
    norm_num [show (4 - (2 : ℕ) : ℤ).toNat = 2 by decide,
      show (4 - (3 : ℕ) : ℤ).toNat = 1 by decide, List.concat_eq_append, exp00_def]
  rw [qBinaryMeasure_real_laterRunSuccWaitingTime_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)]
  simp only [Nat.reduceSub, Nat.reduceAdd, hI35, hI11, hI12, hI13, coeffE_def, coeffF_def,
    boundedPosCompositionsInt_two_right, Finset.sum_insert hm1, Finset.sum_insert hm2,
    Finset.sum_insert hm3, Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
  norm_num [exceedsCompositionsInt_one_mid, hexp422, hexp421, runPairQSum_def,
    Finset.prod_range_succ]

end Papers.arxiv_2206_13053
