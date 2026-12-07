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
# Exact PMFs of Sooner and Later Mixed Run/Frequency Waiting Times

Exact probability mass functions, classical $q = 1$ specializations, $q \to 1^-$ left-limit
theorems, and rational counterexamples under standard Lean axioms for $\widehat{W}_S,
\widehat{W}_L, \widetilde{W}_S, \widetilde{W}_L$ in Section 4 (Theorems 4.1–4.4 and Remarks 15,
20, 21, 26) of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v6`, `q-sooner_and_laterf_combine_2022-12-03.tex`).

## Main declarations

* **Section 4.1 ($\widehat{W}_S, \widehat{W}_L$, Theorems 4.1–4.2 & Remarks 15, 20)**:
  `qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq`,
  `qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq`, their directional components,
  `qBinaryMeasure_one_real_*` specializations, and `tendsto_*_nhdsLT_one` limits.
* **Section 4.2 ($\widetilde{W}_S, \widetilde{W}_L$, Theorems 4.3–4.4 & Remarks 21, 26)**:
  `qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq`,
  `qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq`, their directional components,
  `qBinaryMeasure_one_real_*` specializations, and `tendsto_*_nhdsLT_one` limits.

## Source correspondence

* Section 4.1 (`\label{thm:4.1}`, Remark 15, Remark 20, lines 3462–4771).
* Section 4.2 (`\label{thm:4.3}`, Remark 21, Remark 26, lines 4950–6168).

## Formalization Notes

* `\label{thm:4.2}` (line 4367) and Remark 20 (line 4730) of `arXiv:2206.13053v6` start the inner
  sum at $s = k_1$ instead of $s = 1$
  (`laterFreqSuccRunFailFailWaitingTime_counterexample_printed_thm_4_2`,
  `laterFreqSuccRunFailFailWaitingTime_one_counterexample_printed_remark_20`).
* Remark 21 (lines 5305–5306) swaps the composition-sum arguments of $M$ and $S$
  (`soonerRunSuccFreqFailSuccWaitingTime_one_counterexample_printed_remark_21`).
* Section 4.2.2 (line 5675) prints $S_{m, s}^{k_1}$ instead of $S_{m, s}^{k_1 - 1}$ in
  $L_{q, k_1, 0}$, propagating into `\label{thm:4.4}`
  (`laterRunSuccFreqFailFailWaitingTime_counterexample_printed_def_4_8`).
-/

@[expose] public section
open scoped Finset Topology
namespace Papers.arxiv_2206_13053
open Combinatorics Filter Finset MeasureTheory

/-! ### Private combinatorial, prefix-word, $q = 1$, and left-limit helpers -/

section
local notation "μ[" q ", " θ "]" => MeasureTheory.Measure.real (qBinaryMeasure q θ)
local notation "Π[" θ ", " q ", " r "]" => ∏ j ∈ range r, (1 - θ * q ^ j)

private lemma zero_of_not {μ : Measure (ℕ → Bool)} {P : (ℕ → Bool) → Prop} (h : ∀ ω, ¬ P ω) :
    μ.real {ω | P ω} = 0 := by rw [show {ω | P ω} = ∅ from Set.eq_empty_of_forall_notMem h]; simp
private lemma dir_eq_natCast {W : (ℕ → Bool) → ℕ∞} {C : ℕ → (ℕ → Bool) → Prop} {ω : ℕ → Bool}
    {n : ℕ} (h : directionalWaitingTime W C ω = n) : W ω = n ∧ C n ω :=
  directionalWaitingTime_eq_natCast_iff.mp h
private lemma sooner_dir_of_lt {q θ : ℝ} {W : (ℕ → Bool) → ℕ∞} {C : ℕ → (ℕ → Bool) → Prop}
    {k₁ k₂ k n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k)
    (hmin : ∀ {ω}, W ω = (0 : ℕ) → min k₁ k₂ ≤ 0) (hle : ∀ ω, C n ω → k ≤ n) :
    μ[q, θ] {ω | directionalWaitingTime W C ω = n} = 0 :=
  zero_of_not fun ω hω ↦ by
    obtain ⟨hW, hC⟩ := dir_eq_natCast hω
    rcases Nat.eq_zero_or_pos n with hn0 | _
    · rw [hn0] at hW
      exact absurd ((le_min hk₁ hk₂).trans (hmin hW)) (by omega)
    · exact hn.not_ge (hle ω hC)
private lemma filter_const_true (S : Finset (List ℕ)) : S.filter (fun _ ↦ True) = S :=
  filter_true_of_mem fun _ _ ↦ trivial
private lemma and_perm5 {A B C D E : Prop} : (A ∧ B ∧ C ∧ D ∧ E) ↔ (B ∧ A ∧ D ∧ C ∧ E) := by tauto
private lemma mul_prod_qpow (a b c d : ℝ) : a * b * (c * d) = a * c * b * d := by ring
private lemma trichotomy_eq {W : (ℕ → Bool) → ℕ∞} {q θ a b : ℝ} {k n : ℕ}
    (hlt : n < k → μ[q, θ] {ω | W ω = n} = 0) (heq : μ[q, θ] {ω | W ω = k} = a)
    (hgt : k < n → μ[q, θ] {ω | W ω = n} = b) :
    μ[q, θ] {ω | W ω = n} = if n = k then a else if k < n then b else 0 := by
  rcases lt_trichotomy n k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_right h.not_gt, hlt h]
  · exact (ite_eq_left rfl).symm ▸ heq
  · rw [ite_eq_right h.ne', ite_eq_left h, hgt h]
private lemma setOf_self_eq_replicate {b : Bool} {k k' : ℕ} {P : (ℕ → Bool) → Prop}
    {Q₁ Q₂ : ℕ → (ℕ → Bool) → ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hP : ∀ ω, P ω ↔ Q₁ (k - 1) ω < k ∧ Q₂ (k - 1) ω < k' ∧
      k ≤ Q₁ k ω ∧ Q₂ k ω < k' ∧ ω (k - 1) = b)
    (hQ₁ : ∀ n ω, longestRun b n ω ≤ Q₁ n ω ∧ Q₁ n ω ≤ (prefixWords n ω).count b)
    (hQ₂ : ∀ n ω, Q₂ n ω ≤ (prefixWords n ω).count (!b)) :
    {ω | P ω} = {ω | prefixWords (List.replicate k b).length ω = List.replicate k b} := by
  ext ω; simp only [Set.mem_ofPred_eq, hP ω, List.length_replicate]
  refine ⟨fun ⟨_, _, hge, _, _⟩ ↦ ?_, fun hpref ↦ ?_⟩
  · have hcb := hge.trans (hQ₁ k ω).2; have hlen := length_prefixWords k ω
    have hsum := count_true_add_count_false (prefixWords k ω)
    have h0 : (prefixWords k ω).count (!b) = 0 := by cases b <;> simp at hcb ⊢ <;> omega
    exact List.eq_replicate_iff.mpr ⟨hlen, fun c hc ↦ by
      cases b <;> cases c <;> first | rfl | exact absurd hc (List.count_eq_zero.mp h0)⟩
  · have hnc : (prefixWords k ω).count (!b) = 0 := by
      rw [hpref, List.count_replicate]; cases b <;> simp
    have hnc' : (prefixWords (k - 1) ω).count (!b) ≤ 0 := hnc ▸ by
      cases b; exacts [monotone_successCount ω (Nat.sub_le k 1),
        monotone_failureCount ω (Nat.sub_le k 1)]
    have hcb := ((List.count_le_length (a := b)).trans (length_prefixWords (k - 1) ω).le).trans_lt
      (by omega : k - 1 < k)
    have hlr : k ≤ longestRun b k ω := by
      rw [longestRun_eq_listLongestRun, hpref, listLongestRun_replicate_self]
    have hgl := getLast?_prefixWords hk ω
    rw [hpref, List.getLast?_replicate, ite_eq_right (by omega), Option.some.injEq] at hgl
    exact ⟨(hQ₁ _ ω).2.trans_lt hcb, ((hQ₂ _ ω).trans hnc').trans_lt hk',
      hlr.trans (hQ₁ k ω).1, ((hQ₂ k ω).trans hnc.le).trans_lt hk', hgl.symm⟩
private lemma freq_dir_iff {b : Bool} {k n : ℕ} {R : ℕ → Prop} (hn : 1 ≤ n) (ω : ℕ → Bool) :
    ((prefixWords (n - 1) ω).count b < k ∧ R (longestRun (!b) (n - 1) ω) ∧
        k ≤ (prefixWords n ω).count b ∧ R (longestRun (!b) n ω) ∧ ω (n - 1) = b) ↔
      (prefixWords n ω).count b = k ∧ (prefixWords n ω).getLast? = some b ∧
        R (listLongestRun (!b) (prefixWords n ω)) := by
  rw [← longestRun_eq_listLongestRun]; refine ⟨fun ⟨h1, _, h2, h3, hb⟩ ↦
    ⟨((count_prefixWords_lt_and_le_iff hn ω).mp ⟨h1, h2, hb⟩).1,
     ((count_prefixWords_lt_and_le_iff hn ω).mp ⟨h1, h2, hb⟩).2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨s1, s2, hb⟩ := (count_prefixWords_lt_and_le_iff hn ω).mpr ⟨h1, h2⟩
  exact ⟨s1, (longestRun_sub_one_of_ne (b := !b) (ω := ω) hn
    (by rw [hb]; cases b <;> decide)).symm ▸ h3, s2, h3, hb⟩
private lemma run_dir_iff {b : Bool} {k n : ℕ} {R : ℕ → Prop} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (ω : ℕ → Bool) :
    (longestRun b (n - 1) ω < k ∧ R ((prefixWords (n - 1) ω).count (!b)) ∧
        k ≤ longestRun b n ω ∧ R ((prefixWords n ω).count (!b)) ∧ ω (n - 1) = b) ↔
      listLongestRun b (prefixWords n ω).dropLast < k ∧ k ≤ listLongestRun b (prefixWords n ω) ∧
        R ((prefixWords n ω).count (!b)) := by
  refine ⟨fun ⟨h1, _, h2, h3, hb⟩ ↦ ⟨((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).1,
    ((longestRun_lt_and_le_iff hk hn ω).mp ⟨h1, h2, hb⟩).2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨s1, s2, hb⟩ := (longestRun_lt_and_le_iff hk hn ω).mpr ⟨h1, h2⟩
  exact ⟨s1, (count_prefixWords_sub_one_of_ne (b := !b) (ω := ω) hn
    (by rw [hb]; cases b <;> decide)).symm ▸ h3, s2, h3, hb⟩
private lemma count_bounds_of_terminal_run {b : Bool} {k n : ℕ} {w : List Bool} (hk : 1 ≤ k)
    (hn : k < n) (hlen : w.length = n) (hlt : listLongestRun b w.dropLast < k)
    (hge : k ≤ listLongestRun b w) : 1 ≤ w.count (!b) ∧ w.count (!b) ≤ n - k := by
  rcases (listLongestRun_dropLast_decomp_iff hk).mp ⟨hge, hlt⟩ with ⟨u, rfl, hulen, _, hlast⟩
  simp only [List.length_append, List.length_replicate] at hlen hulen
  have hp := List.count_pos_iff.mpr (List.mem_of_mem_getLast? (hlast (by omega)))
  have hl : u.count (!b) ≤ u.length := List.count_le_length
  have hc : (u ++ List.replicate k b).count (!b) = u.count (!b) := by
    rw [List.count_append, List.count_replicate]; cases b <;> simp
  exact ⟨by omega, by omega⟩
private lemma measure_freq_true_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {W : (ℕ → Bool) → ℕ∞} {k₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hn : k₁ < n)
    (P₂ : ℕ → Prop) [DecidablePred P₂]
    (hW : ∀ ω, W ω = n ↔ successCount (n - 1) ω < k₁ ∧ P₂ (longestFailureRun (n - 1) ω) ∧
      k₁ ≤ successCount n ω ∧ P₂ (longestFailureRun n ω) ∧ ω (n - 1) = true) :
    μ[q, θ] {ω | W ω = n} = θ ^ k₁ * Π[θ, q, n - k₁] * ∑ s ∈ Icc 1 k₁,
      (runPairQSum q exp11 (posCompositionsOfLengthInt s k₁)
          ((posCompositionsOfLength (s - 1) (n - k₁)).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp01 (posCompositionsOfLengthInt s k₁)
          ((posCompositionsOfLength s (n - k₁)).filter fun y ↦ P₂ (y.foldr max 0))) := by
  let Q w := w.count true = k₁ ∧ w.getLast? = some true ∧ P₂ (listLongestRun false w)
  have hset : {ω | W ω = n} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hW ω, successCount_def, longestFailureRun_def, Q]
    exact freq_dir_iff (b := true) (by omega) ω
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q {n - k₁}
    (fun w _ h ↦ by have := count_true_add_count_false w; have := h.1; simp; omega),
    sum_singleton, show n - (n - k₁) = k₁ by omega]; congr 1
  have hf : ((allBoolWords n).filter fun w ↦ w.count false = n - k₁ ∧ Q w) =
      (allBoolWords (k₁ + (n - k₁))).filter fun w ↦ w.count false = n - k₁ ∧
        w.getLast? = some true ∧ True ∧ P₂ (listLongestRun false w) := by
    rw [show k₁ + (n - k₁) = n by omega]; refine filter_congr fun w hw ↦ ?_
    have := (count_true_add_count_false w).trans (mem_allBoolWords_iff.mp hw)
    exact ⟨fun ⟨hc, _, hg, hP⟩ ↦ ⟨hc, hg, trivial, hP⟩,
      fun ⟨hc, hg, _, hP⟩ ↦ ⟨hc, by omega, hg, hP⟩⟩
  rw [hf, sum_words_getLast_true_eq q k₁ (n - k₁) hk₁ (fun _ ↦ True) P₂]
  exact sum_congr rfl fun s _ ↦ by rw [filter_const_true, ← posCompositionsOfLengthInt_natCast]
private lemma measure_freq_false_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {W : (ℕ → Bool) → ℕ∞} {k₂ n : ℕ} (hk₂ : 1 ≤ k₂) (hn : k₂ < n)
    (P₁ : ℕ → Prop) [DecidablePred P₁]
    (hW : ∀ ω, W ω = n ↔ P₁ (longestSuccessRun (n - 1) ω) ∧ failureCount (n - 1) ω < k₂ ∧
      P₁ (longestSuccessRun n ω) ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = false) :
    μ[q, θ] {ω | W ω = n} = θ ^ (n - k₂) * Π[θ, q, k₂] * ∑ s ∈ Icc 1 k₂,
      (runPairQSum q exp00
          ((posCompositionsOfLength (s - 1) (n - k₂)).filter fun x ↦ P₁ (x.foldr max 0))
          (posCompositionsOfLengthInt s k₂) +
       runPairQSum q exp10
          ((posCompositionsOfLength s (n - k₂)).filter fun x ↦ P₁ (x.foldr max 0))
          (posCompositionsOfLengthInt s k₂)) := by
  let Q w := w.count false = k₂ ∧ w.getLast? = some false ∧ P₁ (listLongestRun true w)
  have hset : {ω | W ω = n} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hW ω, longestSuccessRun_def, failureCount_def, Q]
    exact and_perm5.trans (freq_dir_iff (b := false) (by omega) ω)
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q {k₂}
    (fun _ _ h ↦ mem_singleton.mpr h.1), sum_singleton]; congr 1
  have hf : ((allBoolWords n).filter fun w ↦ w.count false = k₂ ∧ Q w) =
      (allBoolWords ((n - k₂) + k₂)).filter fun w ↦ w.count false = k₂ ∧
        w.getLast? = some false ∧ P₁ (listLongestRun true w) ∧ True := by
    rw [show (n - k₂) + k₂ = n by omega]; exact filter_congr fun _ _ ↦ by dsimp only [Q]; tauto
  rw [hf, sum_words_getLast_false_eq q (n - k₂) k₂ hk₂ P₁ (fun _ ↦ True)]
  exact sum_congr rfl fun s _ ↦ by rw [filter_const_true, ← posCompositionsOfLengthInt_natCast s k₂]
private lemma measure_run_true_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {W : (ℕ → Bool) → ℕ∞} {k₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hn : k₁ < n)
    (P : ℕ → Prop) (J : Finset ℕ) (hJ : ∀ i, i ∈ J ↔ (1 ≤ i ∧ i ≤ n - k₁) ∧ P i)
    (hW : ∀ ω, W ω = n ↔ longestSuccessRun (n - 1) ω < k₁ ∧ P (failureCount (n - 1) ω) ∧
      k₁ ≤ longestSuccessRun n ω ∧ P (failureCount n ω) ∧ ω (n - 1) = true) :
    μ[q, θ] {ω | W ω = n} = ∑ i ∈ J, θ ^ (n - i) * q ^ (i * k₁) * Π[θ, q, i] * ∑ s ∈ Icc 1 i,
      (coeffEBar q k₁ ((n - k₁ : ℕ) - i) i s + coeffFBar q k₁ ((n - k₁ : ℕ) - i) i s) := by
  classical
  let Q w := listLongestRun true w.dropLast < k₁ ∧ k₁ ≤ listLongestRun true w ∧ P (w.count false)
  have hset : {ω | W ω = n} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hW ω, longestSuccessRun_def, failureCount_def, Q]
    exact run_dir_iff (b := true) hk₁ (by omega) ω
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q J
    fun w hlen ⟨h1, h2, hP⟩ ↦ (hJ _).mpr ⟨count_bounds_of_terminal_run hk₁ hn hlen h1 h2, hP⟩]
  refine sum_congr rfl fun i hi ↦ ?_; obtain ⟨⟨hi1, hink⟩, hPi⟩ := (hJ i).mp hi
  have hf : ((allBoolWords n).filter fun w ↦ w.count false = i ∧ Q w) = (allBoolWords n).filter
      fun w ↦ w.count false = i ∧ listLongestRun true w.dropLast < k₁ ∧
        k₁ ≤ listLongestRun true w ∧ True :=
    filter_congr fun _ _ ↦ ⟨fun ⟨h, h1, h2, _⟩ ↦ ⟨h, h1, h2, trivial⟩,
      fun ⟨h, h1, h2, _⟩ ↦ ⟨h, h1, h2, h.symm ▸ hPi⟩⟩
  rw [hf, sum_words_append_replicate_true_eq q hk₁ hn i (fun _ ↦ True),
    congrArg allBoolWords (show n - k₁ = (n - k₁ - i) + i by omega),
    sum_words_getLast_false_eq q (n - k₁ - i) i hi1 (· < k₁) (fun _ ↦ True), mul_prod_qpow]
  congr 1; refine sum_congr rfl fun s hs ↦ ?_; have hs1 := (mem_Icc.mp hs).1
  rw [filter_const_true, filter_foldr_max_lt_posCompositionsOfLength hk₁,
    filter_foldr_max_lt_posCompositionsOfLength hk₁, ← boundedPosCompositionsInt_natCast,
    ← boundedPosCompositionsInt_natCast, ← posCompositionsOfLengthInt_natCast s i,
    Int.ofNat_sub hink, coeffEBar_def, coeffFBar_def, ite_eq_left hs1, ite_eq_left hs1]
private lemma measure_run_false_eq {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {W : (ℕ → Bool) → ℕ∞} {k₂ n : ℕ} (hk₂ : 1 ≤ k₂) (hn : k₂ < n)
    (P : ℕ → Prop) (J : Finset ℕ) (hJ : ∀ i, i ∈ J ↔ (1 ≤ i ∧ i ≤ n - k₂) ∧ P i)
    (hW : ∀ ω, W ω = n ↔ P (successCount (n - 1) ω) ∧ longestFailureRun (n - 1) ω < k₂ ∧
      P (successCount n ω) ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = false) :
    μ[q, θ] {ω | W ω = n} = ∑ i ∈ J, θ ^ i * Π[θ, q, n - i] * ∑ s ∈ Icc 1 i,
      (coeffGBar q k₂ i ((n - k₂ : ℕ) - i) s + coeffHBar q k₂ i ((n - k₂ : ℕ) - i) s) := by
  classical
  let Q w := listLongestRun false w.dropLast < k₂ ∧ k₂ ≤ listLongestRun false w ∧ P (w.count true)
  have hset : {ω | W ω = n} = {ω | Q (prefixWords n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hW ω, successCount_def, longestFailureRun_def, Q]
    exact and_perm5.trans (run_dir_iff (b := false) hk₂ (by omega) ω)
  have hsupp : ∀ w, w.length = n → Q w → w.count false ∈ J.image (n - ·) :=
    fun w hlen ⟨h1, h2, hP⟩ ↦ by
      have b := count_bounds_of_terminal_run (b := false) hk₂ hn hlen h1 h2
      have := count_true_add_count_false w
      exact mem_image.mpr ⟨w.count true, (hJ _).mpr ⟨b, hP⟩, by omega⟩
  rw [hset, qBinaryMeasure_real_prefixWords_event_eq_sum_count_false hq0 hq1 hθ0 hθ1 n Q _ hsupp,
    sum_image fun i₁ h₁ i₂ h₂ h ↦ by
      have := ((hJ i₁).mp h₁).1.2; have := ((hJ i₂).mp h₂).1.2; omega]
  refine sum_congr rfl fun i hi ↦ ?_; obtain ⟨⟨hi1, hink⟩, hPi⟩ := (hJ i).mp hi
  have hf : ((allBoolWords n).filter fun w ↦ w.count false = n - i ∧ Q w) =
      (allBoolWords n).filter fun w ↦ w.count false = n - i ∧
        listLongestRun false w.dropLast < k₂ ∧ k₂ ≤ listLongestRun false w ∧ True :=
    filter_congr fun w hw ↦ by
      have := (count_true_add_count_false w).trans (mem_allBoolWords_iff.mp hw)
      exact ⟨fun ⟨h, h1, h2, _⟩ ↦ ⟨h, h1, h2, trivial⟩,
        fun ⟨h, h1, h2, _⟩ ↦ ⟨h, h1, h2, by rwa [show w.count true = i by omega]⟩⟩
  rw [show n - (n - i) = i by omega, hf,
    sum_words_append_replicate_false_eq q hk₂ hn (by omega) (fun _ ↦ True),
    show n - i - k₂ = n - k₂ - i by omega,
    congrArg allBoolWords (show n - k₂ = i + (n - k₂ - i) by omega),
    sum_words_getLast_true_eq q i (n - k₂ - i) hi1 (fun _ ↦ True) (· < k₂)]
  congr 1; refine sum_congr rfl fun s hs ↦ ?_; have hs1 := (mem_Icc.mp hs).1
  rw [filter_const_true, filter_foldr_max_lt_posCompositionsOfLength hk₂,
    filter_foldr_max_lt_posCompositionsOfLength hk₂, ← boundedPosCompositionsInt_natCast,
    ← boundedPosCompositionsInt_natCast, ← posCompositionsOfLengthInt_natCast s i,
    Int.ofNat_sub hink, coeffGBar_def, coeffHBar_def, ite_eq_left hs1, ite_eq_left hs1]
private lemma sum_coeffGBar_HBar_one (m k₂ : ℕ) (u v : ℤ) :
    ∑ s ∈ Icc 1 m, (coeffGBar 1 k₂ u v s + coeffHBar 1 k₂ u v s) = ∑ s ∈ Icc 1 m,
      (unrestrictedPosCount s u : ℝ) *
        ((boundedPosCount (s - 1) k₂ v : ℝ) + (boundedPosCount s k₂ v : ℝ)) :=
  sum_congr rfl fun _ hs ↦ by
    simp only [coeffGBar_def, coeffHBar_def, ite_eq_left (mem_Icc.mp hs).1, runPairQSum_one,
      card_posCompositionsOfLengthInt, card_boundedPosCompositionsInt]; ring
private lemma sum_coeffHBar_GBar_one (m k₂ : ℕ) (u v : ℤ) :
    ∑ s ∈ Icc 1 m, (coeffHBar 1 k₂ u v s + coeffGBar 1 k₂ u v s) = ∑ s ∈ Icc 1 m,
      (unrestrictedPosCount s u : ℝ) *
        ((boundedPosCount s k₂ v : ℝ) + (boundedPosCount (s - 1) k₂ v : ℝ)) := by
  simpa only [add_comm] using sum_coeffGBar_HBar_one m k₂ u v
private lemma sum_coeffEBar_FBar_one (m k₁ : ℕ) (u v : ℤ) :
    ∑ s ∈ Icc 1 m, (coeffEBar 1 k₁ u v s + coeffFBar 1 k₁ u v s) = ∑ s ∈ Icc 1 m,
      ((boundedPosCount (s - 1) k₁ u : ℝ) + (boundedPosCount s k₁ u : ℝ)) *
        (unrestrictedPosCount s v : ℝ) :=
  sum_congr rfl fun _ hs ↦ by
    simp only [coeffEBar_def, coeffFBar_def, ite_eq_left (mem_Icc.mp hs).1, runPairQSum_one,
      card_posCompositionsOfLengthInt, card_boundedPosCompositionsInt]; ring
private lemma bcount_zero {a b : ℕ} {c : ℤ} (h : c < a) : boundedPosCount a b c = 0 :=
  card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
    (by rw [boundedPosCompositionsInt_nonempty_iff]; omega))
private lemma tendsto_of_continuous_eq_on_Ioo {f g : ℝ → ℝ} (hg : Continuous g) (h1 : f 1 = g 1)
    (hIoo : ∀ q : ℝ, 0 < q → q < 1 → f q = g q) : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
  rw [h1]; refine (hg.tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq; exact (hIoo q hq.1 hq.2).symm
private lemma tendsto_sooner_dir {θ : ℝ} {W : (ℕ → Bool) → ℕ∞} {k n : ℕ} {a g : ℝ → ℝ}
    (hlt : ∀ q, n < k → μ[q, θ] {ω | W ω = n} = 0)
    (hself : ∀ {q}, 0 ≤ q → q ≤ 1 → μ[q, θ] {ω | W ω = k} = a q)
    (hgt : ∀ {q}, 0 ≤ q → q ≤ 1 → k < n → μ[q, θ] {ω | W ω = n} = g q)
    (ha : Continuous a := by fun_prop) (hg : Continuous g := by fun_prop) :
    Tendsto (fun q ↦ μ[q, θ] {ω | W ω = n}) (𝓝[<] 1) (𝓝 (μ[1, θ] {ω | W ω = n})) := by
  rcases lt_trichotomy n k with h | rfl | h
  · simp only [hlt _ h]; exact tendsto_const_nhds
  · exact tendsto_of_continuous_eq_on_Ioo ha (hself zero_le_one le_rfl)
      fun _ h0 h1 ↦ hself h0.le h1.le
  · exact tendsto_of_continuous_eq_on_Ioo hg (hgt zero_le_one le_rfl h)
      fun _ h0 h1 ↦ hgt h0.le h1.le h
private lemma tendsto_later_dir {θ : ℝ} {W : (ℕ → Bool) → ℕ∞} {k₁ k₂ n : ℕ} {g : ℝ → ℝ}
    (hlt : ∀ ω, W ω = n → k₁ + k₂ ≤ n)
    (hge : ∀ {q}, 0 ≤ q → q ≤ 1 → k₁ + k₂ ≤ n → μ[q, θ] {ω | W ω = n} = g q)
    (hg : Continuous g := by fun_prop) :
    Tendsto (fun q ↦ μ[q, θ] {ω | W ω = n}) (𝓝[<] 1) (𝓝 (μ[1, θ] {ω | W ω = n})) := by
  rcases lt_or_ge n (k₁ + k₂) with h | h
  · have hz : ∀ q, μ[q, θ] {ω | W ω = n} = 0 := fun _ ↦ zero_of_not fun ω hω ↦ h.not_ge (hlt ω hω)
    simp only [hz]; exact tendsto_const_nhds
  · exact tendsto_of_continuous_eq_on_Ioo hg (hge zero_le_one le_rfl h)
      fun _ h0 h1 ↦ hge h0.le h1.le h
end

/-! ### Section 4.1.1: Sooner mixed waiting time $\widehat{W}_S$ (Theorem 4.1 & Remark 15) -/

/-- `soonerFreqSuccRunFailSuccWaitingTime k₁ k₂` has probability zero strictly below `k₁`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n} = 0 :=
  sooner_dir_of_lt hk₁ hk₂ hn (min_le_of_soonerFreqSuccRunFailWaitingTime_eq hk₁ hk₂)
    fun ω h ↦ le_trans h (successCount_le n ω)
/-- `soonerFreqSuccRunFailFailWaitingTime k₁ k₂` has probability zero strictly below `k₂`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n} = 0 :=
  sooner_dir_of_lt hk₁ hk₂ hn (min_le_of_soonerFreqSuccRunFailWaitingTime_eq hk₁ hk₂)
    fun ω h ↦ le_trans h (longestRun_le false n ω)
/-- `soonerFreqSuccRunFailWaitingTime k₁ k₂` has probability zero for `n < min k₁ k₂`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < min k₁ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = n} = 0 :=
  zero_of_not fun _ h ↦ hn.not_ge (min_le_of_soonerFreqSuccRunFailWaitingTime_eq hk₁ hk₂ h)
/-- Boundary PMF of `soonerFreqSuccRunFailSuccWaitingTime k₁ k₂` at `n = k₁`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = k₁} = θ ^ k₁ := by
  rw [setOf_self_eq_replicate (b := true) hk₁ hk₂
    (soonerFreqSuccRunFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hk₁)
    (fun n ω ↦ ⟨longestRun_le_count true n ω, le_rfl⟩) (longestRun_le_count false),
    qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]
/-- Boundary PMF of `soonerFreqSuccRunFailFailWaitingTime k₁ k₂` at `n = k₂`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = k₂} =
      ∏ j ∈ range k₂, (1 - θ * q ^ j) := by
  rw [setOf_self_eq_replicate (b := false) hk₂ hk₁
    (fun ω ↦ (soonerFreqSuccRunFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ hk₂ ω).trans and_perm5)
    (fun n ω ↦ ⟨le_rfl, longestRun_le_count false n ω⟩) (fun _ _ ↦ le_rfl),
    qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]
/-- Exact PMF of `soonerFreqSuccRunFailSuccWaitingTime k₁ k₂` for `k₁ < n`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ < n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n} =
      θ ^ k₁ * (∏ j ∈ range (n - k₁), (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 k₁,
        (coeffHBar q k₂ k₁ (n - k₁ : ℕ) s + coeffGBar q k₂ k₁ (n - k₁ : ℕ) s) := by
  rw [measure_freq_true_eq hq0 hq1 hθ0 hθ1 hk₁ hn (· < k₂)
    (soonerFreqSuccRunFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have h1 := (mem_Icc.mp hs).1
  simp only [filter_foldr_max_lt_posCompositionsOfLength hk₂, ← boundedPosCompositionsInt_natCast,
    coeffGBar_def, coeffHBar_def, ite_eq_left h1, add_comm]
/-- Exact PMF of `soonerFreqSuccRunFailFailWaitingTime k₁ k₂` for `k₂ < n`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₂ < n) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc 1 (min (n - k₂) (k₁ - 1)), θ ^ i * (∏ j ∈ range (n - i), (1 - θ * q ^ j)) *
        ∑ s ∈ Icc 1 i,
          (coeffGBar q k₂ i ((n - k₂ : ℕ) - i) s + coeffHBar q k₂ i ((n - k₂ : ℕ) - i) s) :=
  measure_run_false_eq hq0 hq1 hθ0 hθ1 hk₂ hn (· < k₁) _
    (fun _ ↦ by simp only [mem_Icc, le_min_iff]; omega)
    (soonerFreqSuccRunFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))
/-- Complete PMF of `soonerFreqSuccRunFailWaitingTime k₁ k₂` across all `n : ℕ`. -/
theorem qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = n} =
      (if n = k₁ then θ ^ k₁ else if k₁ < n then θ ^ k₁ *
         (∏ j ∈ range (n - k₁), (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 k₁,
           (coeffHBar q k₂ k₁ (n - k₁ : ℕ) s + coeffGBar q k₂ k₁ (n - k₁ : ℕ) s) else 0) +
      (if n = k₂ then ∏ j ∈ range k₂, (1 - θ * q ^ j) else if k₂ < n then
         ∑ i ∈ Icc 1 (min (n - k₂) (k₁ - 1)), θ ^ i * (∏ j ∈ range (n - i), (1 - θ * q ^ j)) *
           ∑ s ∈ Icc 1 i, (coeffGBar q k₂ i ((n - k₂ : ℕ) - i) s +
             coeffHBar q k₂ i ((n - k₂ : ℕ) - i) s) else 0) := by
  rw [qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq_add hk₁ hk₂, trichotomy_eq
      (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_of_lt q θ hk₁ hk₂)
      (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂)
      (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂),
    trichotomy_eq (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_of_lt q θ hk₁ hk₂)
      (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂)
      (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂)]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerFreqSuccRunFailSuccWaitingTime` for `k₁ < n`. -/
theorem qBinaryMeasure_one_real_soonerFreqSuccRunFailSuccWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) * ∑ s ∈ Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
        ((boundedPosCount s k₂ (n - k₁ : ℕ) : ℝ) +
          (boundedPosCount (s - 1) k₂ (n - k₁ : ℕ) : ℝ)) := by
  rw [qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_gt zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffHBar_GBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerFreqSuccRunFailFailWaitingTime` for `k₂ < n`. -/
theorem qBinaryMeasure_one_real_soonerFreqSuccRunFailFailWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₂ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc 1 (min (n - k₂) (k₁ - 1)), θ ^ i * (1 - θ) ^ (n - i) *
        ∑ s ∈ Icc 1 i, (unrestrictedPosCount s i : ℝ) *
          ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
            (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ)) := by
  rw [qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_gt zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffGBar_HBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerFreqSuccRunFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_soonerFreqSuccRunFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = n} =
      (if n = k₁ then θ ^ k₁ else if k₁ < n then θ ^ k₁ * (1 - θ) ^ (n - k₁) *
         ∑ s ∈ Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
           ((boundedPosCount s k₂ (n - k₁ : ℕ) : ℝ) +
             (boundedPosCount (s - 1) k₂ (n - k₁ : ℕ) : ℝ)) else 0) +
      (if n = k₂ then (1 - θ) ^ k₂ else if k₂ < n then
         ∑ i ∈ Icc 1 (min (n - k₂) (k₁ - 1)), θ ^ i * (1 - θ) ^ (n - i) *
           ∑ s ∈ Icc 1 i, (unrestrictedPosCount s i : ℝ) *
             ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
               (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ)) else 0) := by
  rw [qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂]
  simp only [one_pow, mul_one, prod_const, card_range, sum_coeffHBar_GBar_one,
    sum_coeffGBar_HBar_one]
/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqSuccRunFailSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n})) :=
  tendsto_sooner_dir (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_of_lt · θ hk₁ hk₂)
    (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_self · · hθ0 hθ1 hk₁ hk₂)
    (qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_gt · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqSuccRunFailFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n})) :=
  tendsto_sooner_dir (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_of_lt · θ hk₁ hk₂)
    (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_self · · hθ0 hθ1 hk₁ hk₂)
    (qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_gt · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `soonerFreqSuccRunFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = n})) := by
  simp only [qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_soonerFreqSuccRunFailSuccWaitingTime_nhdsLT_one hθ0 hθ1
    hk₁ hk₂ n).add (tendsto_qBinaryMeasure_real_soonerFreqSuccRunFailFailWaitingTime_nhdsLT_one
      hθ0 hθ1 hk₁ hk₂ n)

/-! ### Section 4.1.2: Later mixed waiting time $\widehat{W}_L$ (Theorem 4.2 & Remark 20) -/

/-- `laterFreqSuccRunFailWaitingTime k₁ k₂` has probability zero strictly below `k₁ + k₂`. -/
theorem qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = n} = 0 :=
  zero_of_not fun _ h ↦ hn.not_ge (add_le_of_laterFreqSuccRunFailWaitingTime_eq hk₁ hk₂ h)
/-- Exact PMF of `laterFreqSuccRunFailSuccWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n} =
      θ ^ k₁ * (∏ j ∈ range (n - k₁), (1 - θ * q ^ j)) *
        ∑ s ∈ Icc 1 k₁, (coeffI q k₂ k₁ (n - k₁ : ℕ) s + coeffJ q k₂ k₁ (n - k₁ : ℕ) s) := by
  rw [measure_freq_true_eq hq0 hq1 hθ0 hθ1 hk₁ (by omega) (k₂ ≤ ·)
    (laterFreqSuccRunFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have hc : 1 ≤ s ∧ 1 ≤ k₂ := ⟨(mem_Icc.mp hs).1, hk₂⟩
  simp only [filter_le_foldr_max_posCompositionsOfLength hk₂, ← exceedsCompositionsInt_natCast,
    coeffI_def, coeffJ_def, ite_eq_left hc]
/-- Exact PMF of `laterFreqSuccRunFailFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n` (`s ∈ Icc 1 i`). -/
theorem qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc k₁ (n - k₂), θ ^ i * (∏ j ∈ range (n - i), (1 - θ * q ^ j)) *
        ∑ s ∈ Icc 1 i,
          (coeffGBar q k₂ i ((n - k₂ : ℕ) - i) s + coeffHBar q k₂ i ((n - k₂ : ℕ) - i) s) :=
  measure_run_false_eq hq0 hq1 hθ0 hθ1 hk₂ (by omega) (k₁ ≤ ·) _
    (fun _ ↦ by simp only [mem_Icc]; omega)
    (laterFreqSuccRunFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))
/-- Complete PMF of `laterFreqSuccRunFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = n} =
      (θ ^ k₁ * (∏ j ∈ range (n - k₁), (1 - θ * q ^ j)) *
         ∑ s ∈ Icc 1 k₁, (coeffI q k₂ k₁ (n - k₁ : ℕ) s + coeffJ q k₂ k₁ (n - k₁ : ℕ) s)) +
      (∑ i ∈ Icc k₁ (n - k₂), θ ^ i * (∏ j ∈ range (n - i), (1 - θ * q ^ j)) *
         ∑ s ∈ Icc 1 i,
           (coeffGBar q k₂ i ((n - k₂ : ℕ) - i) s + coeffHBar q k₂ i ((n - k₂ : ℕ) - i) s)) := by
  rw [qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]
/-- Classical $q = 1$ IID Bernoulli PMF of `laterFreqSuccRunFailSuccWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterFreqSuccRunFailSuccWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n} =
      θ ^ k₁ * (1 - θ) ^ (n - k₁) * ∑ s ∈ Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
        ((exceedsPosCount (s - 1) k₂ (n - k₁ : ℕ) : ℝ) +
          (exceedsPosCount s k₂ (n - k₁ : ℕ) : ℝ)) := by
  rw [qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have hc : 1 ≤ s ∧ 1 ≤ k₂ := ⟨(mem_Icc.mp hs).1, hk₂⟩
  simp only [coeffI_def, coeffJ_def, ite_eq_left hc, runPairQSum_one,
    card_posCompositionsOfLengthInt, card_exceedsCompositionsInt hk₂]; ring
/-- Classical $q = 1$ IID Bernoulli PMF of `laterFreqSuccRunFailFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterFreqSuccRunFailFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc k₁ (n - k₂), θ ^ i * (1 - θ) ^ (n - i) *
        ∑ s ∈ Icc 1 i, (unrestrictedPosCount s i : ℝ) *
          ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
            (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ)) := by
  rw [qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffGBar_HBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `laterFreqSuccRunFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterFreqSuccRunFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = n} =
      (θ ^ k₁ * (1 - θ) ^ (n - k₁) * ∑ s ∈ Icc 1 k₁, (unrestrictedPosCount s k₁ : ℝ) *
         ((exceedsPosCount (s - 1) k₂ (n - k₁ : ℕ) : ℝ) +
           (exceedsPosCount s k₂ (n - k₁ : ℕ) : ℝ))) +
      (∑ i ∈ Icc k₁ (n - k₂), θ ^ i * (1 - θ) ^ (n - i) *
         ∑ s ∈ Icc 1 i, (unrestrictedPosCount s i : ℝ) *
           ((boundedPosCount (s - 1) k₂ ((n - k₂ : ℕ) - i) : ℝ) +
             (boundedPosCount s k₂ ((n - k₂ : ℕ) - i) : ℝ))) := by
  rw [qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_one_real_laterFreqSuccRunFailSuccWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_one_real_laterFreqSuccRunFailFailWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn]
/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqSuccRunFailSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = n})) :=
  tendsto_later_dir (fun _ h ↦
    add_le_of_laterFreqSuccRunFailWaitingTime_eq hk₁ hk₂ (dir_eq_natCast h).1)
    (qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_eq · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqSuccRunFailFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = n})) :=
  tendsto_later_dir (fun _ h ↦
    add_le_of_laterFreqSuccRunFailWaitingTime_eq hk₁ hk₂ (dir_eq_natCast h).1)
    (qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `laterFreqSuccRunFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = n})) := by
  simp only [qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_laterFreqSuccRunFailSuccWaitingTime_nhdsLT_one hθ0 hθ1
    hk₁ hk₂ n).add (tendsto_qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_nhdsLT_one
      hθ0 hθ1 hk₁ hk₂ n)

/-! ### Section 4.2.1: Sooner mixed waiting time $\widetilde{W}_S$ (Theorem 4.3 & Remark 21) -/

/-- `soonerRunSuccFreqFailSuccWaitingTime k₁ k₂` has probability zero strictly below `k₁`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n} = 0 :=
  sooner_dir_of_lt hk₁ hk₂ hn (min_le_of_soonerRunSuccFreqFailWaitingTime_eq hk₁ hk₂)
    fun ω h ↦ le_trans h (longestRun_le true n ω)
/-- `soonerRunSuccFreqFailFailWaitingTime k₁ k₂` has probability zero strictly below `k₂`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n} = 0 :=
  sooner_dir_of_lt hk₁ hk₂ hn (min_le_of_soonerRunSuccFreqFailWaitingTime_eq hk₁ hk₂)
    fun ω h ↦ le_trans h (failureCount_le n ω)
/-- `soonerRunSuccFreqFailWaitingTime k₁ k₂` has probability zero for `n < min k₁ k₂`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < min k₁ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = n} = 0 :=
  zero_of_not fun _ h ↦ hn.not_ge (min_le_of_soonerRunSuccFreqFailWaitingTime_eq hk₁ hk₂ h)
/-- Boundary PMF of `soonerRunSuccFreqFailSuccWaitingTime k₁ k₂` at `n = k₁`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = k₁} = θ ^ k₁ := by
  rw [setOf_self_eq_replicate (b := true) hk₁ hk₂
    (soonerRunSuccFreqFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ hk₁)
    (fun n ω ↦ ⟨le_rfl, longestRun_le_count true n ω⟩) (fun _ _ ↦ le_rfl),
    qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]
/-- Boundary PMF of `soonerRunSuccFreqFailFailWaitingTime k₁ k₂` at `n = k₂`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_self {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = k₂} =
      ∏ j ∈ range k₂, (1 - θ * q ^ j) := by
  rw [setOf_self_eq_replicate (b := false) hk₂ hk₁
    (fun ω ↦ (soonerRunSuccFreqFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ hk₂ ω).trans and_perm5)
    (fun n ω ↦ ⟨longestRun_le_count false n ω, le_rfl⟩) (longestRun_le_count true),
    qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1]; simp [List.count_replicate]
/-- Exact PMF of `soonerRunSuccFreqFailSuccWaitingTime k₁ k₂` for `k₁ < n`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ < n) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc 1 (min (n - k₁) (k₂ - 1)), θ ^ (n - i) * q ^ (i * k₁) *
        (∏ j ∈ range i, (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 i,
          (coeffEBar q k₁ ((n - k₁ : ℕ) - i) i s + coeffFBar q k₁ ((n - k₁ : ℕ) - i) i s) :=
  measure_run_true_eq hq0 hq1 hθ0 hθ1 hk₁ hn (· < k₂) _
    (fun _ ↦ by simp only [mem_Icc, le_min_iff]; omega)
    (soonerRunSuccFreqFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))
/-- Exact PMF of `soonerRunSuccFreqFailFailWaitingTime k₁ k₂` for `k₂ < n`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_gt {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₂ < n) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n} =
      θ ^ (n - k₂) * (∏ j ∈ range k₂, (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 k₂,
        (coeffEBar q k₁ (n - k₂ : ℕ) k₂ s + coeffFBar q k₁ (n - k₂ : ℕ) k₂ s) := by
  rw [measure_freq_false_eq hq0 hq1 hθ0 hθ1 hk₂ hn (· < k₁)
    (soonerRunSuccFreqFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have h1 := (mem_Icc.mp hs).1
  simp only [filter_foldr_max_lt_posCompositionsOfLength hk₁, ← boundedPosCompositionsInt_natCast,
    coeffEBar_def, coeffFBar_def, ite_eq_left h1]
/-- Complete PMF of `soonerRunSuccFreqFailWaitingTime k₁ k₂` across all `n : ℕ`. -/
theorem qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = n} =
      (if n = k₁ then θ ^ k₁ else if k₁ < n then
         ∑ i ∈ Icc 1 (min (n - k₁) (k₂ - 1)), θ ^ (n - i) * q ^ (i * k₁) *
           (∏ j ∈ range i, (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 i,
             (coeffEBar q k₁ ((n - k₁ : ℕ) - i) i s +
               coeffFBar q k₁ ((n - k₁ : ℕ) - i) i s) else 0) +
      (if n = k₂ then ∏ j ∈ range k₂, (1 - θ * q ^ j) else if k₂ < n then
         θ ^ (n - k₂) * (∏ j ∈ range k₂, (1 - θ * q ^ j)) * ∑ s ∈ Icc 1 k₂,
           (coeffEBar q k₁ (n - k₂ : ℕ) k₂ s + coeffFBar q k₁ (n - k₂ : ℕ) k₂ s) else 0) := by
  rw [qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq_add hk₁ hk₂, trichotomy_eq
      (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_of_lt q θ hk₁ hk₂)
      (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂)
      (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂),
    trichotomy_eq (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_of_lt q θ hk₁ hk₂)
      (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_self hq0 hq1 hθ0 hθ1 hk₁ hk₂)
      (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_gt hq0 hq1 hθ0 hθ1 hk₁ hk₂)]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunSuccFreqFailSuccWaitingTime` for `k₁ < n`. -/
theorem qBinaryMeasure_one_real_soonerRunSuccFreqFailSuccWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc 1 (min (n - k₁) (k₂ - 1)), θ ^ (n - i) * (1 - θ) ^ i *
        ∑ s ∈ Icc 1 i, ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
          (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) * (unrestrictedPosCount s i : ℝ) := by
  rw [qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_gt zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffEBar_FBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunSuccFreqFailFailWaitingTime` for `k₂ < n`. -/
theorem qBinaryMeasure_one_real_soonerRunSuccFreqFailFailWaitingTime_gt {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₂ < n) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n} =
      θ ^ (n - k₂) * (1 - θ) ^ k₂ * ∑ s ∈ Icc 1 k₂,
        ((boundedPosCount (s - 1) k₁ (n - k₂ : ℕ) : ℝ) +
          (boundedPosCount s k₁ (n - k₂ : ℕ) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ) := by
  rw [qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_gt zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffEBar_FBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `soonerRunSuccFreqFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_soonerRunSuccFreqFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = n} =
      (if n = k₁ then θ ^ k₁ else if k₁ < n then
         ∑ i ∈ Icc 1 (min (n - k₁) (k₂ - 1)), θ ^ (n - i) * (1 - θ) ^ i *
           ∑ s ∈ Icc 1 i, ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
             (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) *
               (unrestrictedPosCount s i : ℝ) else 0) +
      (if n = k₂ then (1 - θ) ^ k₂ else if k₂ < n then θ ^ (n - k₂) * (1 - θ) ^ k₂ *
         ∑ s ∈ Icc 1 k₂, ((boundedPosCount (s - 1) k₁ (n - k₂ : ℕ) : ℝ) +
           (boundedPosCount s k₁ (n - k₂ : ℕ) : ℝ)) *
             (unrestrictedPosCount s k₂ : ℝ) else 0) := by
  rw [qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1 hk₁ hk₂]
  simp only [one_pow, mul_one, prod_const, card_range, sum_coeffEBar_FBar_one]
/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunSuccFreqFailSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n})) :=
  tendsto_sooner_dir (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_of_lt · θ hk₁ hk₂)
    (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_self · · hθ0 hθ1 hk₁ hk₂)
    (qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_gt · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunSuccFreqFailFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n})) :=
  tendsto_sooner_dir (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_of_lt · θ hk₁ hk₂)
    (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_self · · hθ0 hθ1 hk₁ hk₂)
    (qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_gt · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `soonerRunSuccFreqFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = n})) := by
  simp only [qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_soonerRunSuccFreqFailSuccWaitingTime_nhdsLT_one hθ0 hθ1
    hk₁ hk₂ n).add (tendsto_qBinaryMeasure_real_soonerRunSuccFreqFailFailWaitingTime_nhdsLT_one
      hθ0 hθ1 hk₁ hk₂ n)

/-! ### Section 4.2.2: Later mixed waiting time $\widetilde{W}_L$ (Theorem 4.4 & Remark 26) -/

/-- `laterRunSuccFreqFailWaitingTime k₁ k₂` has probability zero strictly below `k₁ + k₂`. -/
theorem qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_of_lt (q θ : ℝ) {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : n < k₁ + k₂) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = n} = 0 :=
  zero_of_not fun _ h ↦ hn.not_ge (add_le_of_laterRunSuccFreqFailWaitingTime_eq hk₁ hk₂ h)
/-- Exact PMF of `laterRunSuccFreqFailSuccWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc k₂ (n - k₁), θ ^ (n - i) * q ^ (i * k₁) * (∏ j ∈ range i, (1 - θ * q ^ j)) *
        ∑ s ∈ Icc 1 i,
          (coeffEBar q k₁ ((n - k₁ : ℕ) - i) i s + coeffFBar q k₁ ((n - k₁ : ℕ) - i) i s) :=
  measure_run_true_eq hq0 hq1 hθ0 hθ1 hk₁ (by omega) (k₂ ≤ ·) _
    (fun _ ↦ by simp only [mem_Icc]; omega)
    (laterRunSuccFreqFailSuccWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))
/-- Exact PMF of `laterRunSuccFreqFailFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n} =
      θ ^ (n - k₂) * (∏ j ∈ range k₂, (1 - θ * q ^ j)) *
        ∑ s ∈ Icc 1 k₂, (coeffK q k₁ (n - k₂ : ℕ) k₂ s + coeffL q k₁ (n - k₂ : ℕ) k₂ s) := by
  rw [measure_freq_false_eq hq0 hq1 hθ0 hθ1 hk₂ (by omega) (k₁ ≤ ·)
    (laterRunSuccFreqFailFailWaitingTime_eq_natCast_iff hk₁ hk₂ (by omega))]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have hc : 1 ≤ s ∧ 1 ≤ k₁ := ⟨(mem_Icc.mp hs).1, hk₁⟩
  simp only [filter_le_foldr_max_posCompositionsOfLength hk₁, ← exceedsCompositionsInt_natCast,
    coeffK_def, coeffL_def, ite_eq_left hc]
/-- Complete PMF of `laterRunSuccFreqFailWaitingTime k₁ k₂` for `k₁ + k₂ ≤ n`. -/
theorem qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = n} =
      (∑ i ∈ Icc k₂ (n - k₁), θ ^ (n - i) * q ^ (i * k₁) * (∏ j ∈ range i, (1 - θ * q ^ j)) *
         ∑ s ∈ Icc 1 i,
           (coeffEBar q k₁ ((n - k₁ : ℕ) - i) i s + coeffFBar q k₁ ((n - k₁ : ℕ) - i) i s)) +
      (θ ^ (n - k₂) * (∏ j ∈ range k₂, (1 - θ * q ^ j)) *
         ∑ s ∈ Icc 1 k₂, (coeffK q k₁ (n - k₂ : ℕ) k₂ s + coeffL q k₁ (n - k₂ : ℕ) k₂ s)) := by
  rw [qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_eq hq0 hq1 hθ0 hθ1 hk₁ hk₂ hn]
/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunSuccFreqFailSuccWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterRunSuccFreqFailSuccWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n} =
      ∑ i ∈ Icc k₂ (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
        ∑ s ∈ Icc 1 i, ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
          (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) * (unrestrictedPosCount s i : ℝ) := by
  rw [qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_eq zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range, sum_coeffEBar_FBar_one]
/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunSuccFreqFailFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterRunSuccFreqFailFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n} =
      θ ^ (n - k₂) * (1 - θ) ^ k₂ * ∑ s ∈ Icc 1 k₂,
        ((exceedsPosCount (s - 1) k₁ (n - k₂ : ℕ) : ℝ) +
          (exceedsPosCount s k₁ (n - k₂ : ℕ) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ) := by
  rw [qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_eq zero_le_one le_rfl hθ0 hθ1
    hk₁ hk₂ hn]; simp only [one_pow, mul_one, prod_const, card_range]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_; have hc : 1 ≤ s ∧ 1 ≤ k₁ := ⟨(mem_Icc.mp hs).1, hk₁⟩
  simp only [coeffK_def, coeffL_def, ite_eq_left hc, runPairQSum_one,
    card_posCompositionsOfLengthInt, card_exceedsCompositionsInt hk₁]; ring
/-- Classical $q = 1$ IID Bernoulli PMF of `laterRunSuccFreqFailWaitingTime`. -/
theorem qBinaryMeasure_one_real_laterRunSuccFreqFailWaitingTime_eq {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : k₁ + k₂ ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = n} =
      (∑ i ∈ Icc k₂ (n - k₁), θ ^ (n - i) * (1 - θ) ^ i *
         ∑ s ∈ Icc 1 i, ((boundedPosCount (s - 1) k₁ ((n - k₁ : ℕ) - i) : ℝ) +
           (boundedPosCount s k₁ ((n - k₁ : ℕ) - i) : ℝ)) * (unrestrictedPosCount s i : ℝ)) +
      (θ ^ (n - k₂) * (1 - θ) ^ k₂ * ∑ s ∈ Icc 1 k₂,
         ((exceedsPosCount (s - 1) k₁ (n - k₂ : ℕ) : ℝ) +
           (exceedsPosCount s k₁ (n - k₂ : ℕ) : ℝ)) * (unrestrictedPosCount s k₂ : ℝ)) := by
  rw [qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq_add hk₁ hk₂,
    qBinaryMeasure_one_real_laterRunSuccFreqFailSuccWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn,
    qBinaryMeasure_one_real_laterRunSuccFreqFailFailWaitingTime_eq hθ0 hθ1 hk₁ hk₂ hn]
/-- Left-hand classical limit as $q \to 1^-$ of `laterRunSuccFreqFailSuccWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = n})) :=
  tendsto_later_dir (fun _ h ↦
    add_le_of_laterRunSuccFreqFailWaitingTime_eq hk₁ hk₂ (dir_eq_natCast h).1)
    (qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_eq · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `laterRunSuccFreqFailFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = n})) :=
  tendsto_later_dir (fun _ h ↦
    add_le_of_laterRunSuccFreqFailWaitingTime_eq hk₁ hk₂ (dir_eq_natCast h).1)
    (qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_eq · · hθ0 hθ1 hk₁ hk₂)
/-- Left-hand classical limit as $q \to 1^-$ of `laterRunSuccFreqFailWaitingTime`. -/
theorem tendsto_qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Tendsto (fun q ↦ (qBinaryMeasure q θ).real
        {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = n}) (𝓝[<] 1)
      (𝓝 ((qBinaryMeasure 1 θ).real {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = n})) := by
  simp only [qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq_add hk₁ hk₂ n]
  exact (tendsto_qBinaryMeasure_real_laterRunSuccFreqFailSuccWaitingTime_nhdsLT_one hθ0 hθ1
    hk₁ hk₂ n).add (tendsto_qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_nhdsLT_one
      hθ0 hθ1 hk₁ hk₂ n)

/-! ### Concrete counterexamples to printed formulas on `qBinaryMeasure` -/

/-- Counterexample showing `s` must start at `1` rather than `k₁ = 2` at `q = θ = 1 / 2`. -/
theorem laterFreqSuccRunFailFailWaitingTime_counterexample_printed_thm_4_2 :
    (qBinaryMeasure (1 / 2) (1 / 2)).real
        {ω | laterFreqSuccRunFailFailWaitingTime 2 1 ω = ((3 : ℕ) : ℕ∞)} =
      1 / 8 ∧ (∑ i ∈ Icc 2 (3 - 1), (1 / 2 : ℝ) ^ i *
        (∏ j ∈ range (3 - i), (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)) * ∑ s ∈ Icc 2 i,
          (coeffGBar (1 / 2) 1 i ((3 - 1 : ℕ) - i) s +
            coeffHBar (1 / 2) 1 i ((3 - 1 : ℕ) - i) s)) = 0 := by
  have ⟨hI22, hI12⟩ : Icc 2 2 = {2} ∧ Icc 1 2 = {1, 2} := by decide
  rw [qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]
  have h20 : boundedPosCompositionsInt 2 0 1 = ∅ :=
    not_nonempty_iff_eq_empty.mp (by rw [boundedPosCompositionsInt_nonempty_iff]; decide)
  simp only [Nat.reduceSub, hI22, hI12, coeffGBar_def, coeffHBar_def,
    sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  norm_num [posCompositionsOfLengthInt_one_left, boundedPosCompositionsInt_zero_left,
    boundedPosCompositionsInt_one_left, h20, runPairQSum_def, exp11_def]
/-- Counterexample showing `s` must start at `1` rather than `k₁ = 2` at `q = 1`, `θ = 1 / 2`. -/
theorem laterFreqSuccRunFailFailWaitingTime_one_counterexample_printed_remark_20 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | laterFreqSuccRunFailFailWaitingTime 2 1 ω = ((3 : ℕ) : ℕ∞)} = 1 / 8 ∧
      (∑ i ∈ Icc 2 (3 - 1), (1 / 2 : ℝ) ^ i * (1 - (1 / 2 : ℝ)) ^ (3 - i) *
        ∑ s ∈ Icc 2 i, (unrestrictedPosCount s i : ℝ) *
          ((boundedPosCount (s - 1) 1 ((3 - 1 : ℕ) - i) : ℝ) +
            (boundedPosCount s 1 ((3 - 1 : ℕ) - i) : ℝ))) = 0 := by
  have ⟨hI22, hI12⟩ : Icc 2 2 = {2} ∧ Icc 1 2 = {1, 2} := by decide
  rw [qBinaryMeasure_one_real_laterFreqSuccRunFailFailWaitingTime_eq (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)]
  simp only [Nat.reduceSub, hI22, hI12,
    sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  norm_num [unrestrictedPosCount_eq_choose, boundedPosCount_zero_left,
    bcount_zero (by decide : (0 : ℤ) < (1 : ℕ)), bcount_zero (by decide : (0 : ℤ) < (2 : ℕ))]
/-- Counterexample to swapped `unrestrictedPosCount` and `boundedPosCount` at `q = 1`. -/
theorem soonerRunSuccFreqFailSuccWaitingTime_one_counterexample_printed_remark_21 :
    (qBinaryMeasure 1 (1 / 2)).real
        {ω | soonerRunSuccFreqFailSuccWaitingTime 2 2 ω = ((3 : ℕ) : ℕ∞)} = 1 / 8 ∧
      (∑ i ∈ Icc 1 (min (3 - 2) (2 - 1)), (1 / 2 : ℝ) ^ (3 - i) * (1 - (1 / 2 : ℝ)) ^ i *
        ∑ s ∈ Icc 1 i, (unrestrictedPosCount s ((3 - 2 : ℕ) - i) : ℝ) *
          ((boundedPosCount (s - 1) 2 i : ℝ) + (boundedPosCount s 2 i : ℝ))) = 0 := by
  have hI11 : Icc 1 1 = {1} := by decide
  rw [qBinaryMeasure_one_real_soonerRunSuccFreqFailSuccWaitingTime_gt (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)]; simp only [Nat.reduceSub, min_self, hI11, sum_singleton]
  norm_num [unrestrictedPosCount_eq_choose, boundedPosCount_zero_left,
    bcount_zero (by decide : (0 : ℤ) < (1 : ℕ))]
/-- Counterexample to replacing threshold `k₁ - 1` by `k₁` in `exceedsCompositionsInt`. -/
theorem laterRunSuccFreqFailFailWaitingTime_counterexample_printed_def_4_8 :
    (qBinaryMeasure (1 / 2) (1 / 2)).real
        {ω | laterRunSuccFreqFailFailWaitingTime 2 1 ω = ((3 : ℕ) : ℕ∞)} =
      1 / 8 ∧ ((1 / 2 : ℝ) ^ (3 - 1) * (∏ j ∈ range 1, (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)) *
        ∑ s ∈ Icc 1 1, (coeffK (1 / 2) 2 (3 - 1 : ℕ) 1 s +
          runPairQSum (1 / 2) exp10 (exceedsCompositionsInt (3 - 1 : ℕ) s 2)
            (posCompositionsOfLengthInt s 1))) = 0 := by
  have hI11 : Icc 1 1 = {1} := by decide
  rw [qBinaryMeasure_real_laterRunSuccFreqFailFailWaitingTime_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]
  simp only [Nat.reduceSub, hI11, sum_singleton, coeffK_def, coeffL_def]
  norm_num [exceedsCompositionsInt_zero_mid, exceedsCompositionsInt_one_mid,
    posCompositionsOfLengthInt_one_left, runPairQSum_def, exp10_def]

end Papers.arxiv_2206_13053
