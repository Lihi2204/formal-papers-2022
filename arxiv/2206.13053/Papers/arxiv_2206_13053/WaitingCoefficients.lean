module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.ClassicalCounts
public import Papers.arxiv_2206_13053.CoefficientDefs

/-!
# Waiting-Time Bilinear $q$-Coefficient Recurrences and Classical $q = 1$ Evaluations

Two-sided composition-pair recurrences, classical $q = 1$ product evaluations, and base-case
discrepancy witnesses for the 20 waiting-time $q$-coefficients (`coeffA`..`coeffL`) in Sections
3.1, 3.2, 4.1.2, and 4.2.2 of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v1`).

## Main declarations

- Section 3.1: `coeffA_rec`..`coeffD_rec`, `coeffD_counterexample_printed_lemma_3_4`,
  `coeffA_one`..`coeffD_one`.
- Section 3.2: `coeffEBar_rec`..`coeffH_rec`, `coeffHBar_counterexample_printed_lemma_3_11`,
  `coeffH_counterexample_printed_lemma_3_12`, `coeffEBar_one`..`coeffH_one`.
- Sections 4.1.2 & 4.2.2: `coeffIBar_rec`..`coeffL_rec`,
  `coeffJBar_counterexample_printed_lemma_4_3`, `coeffJ_counterexample_printed_lemma_4_4`,
  `coeffL_counterexample_printed_def_4_8`, `coeffIBar_one`..`coeffL_one`.

## Source correspondence

Staged source: `q-sooner_and_laterf_combine_2022-12-03.tex`
(`arXiv:2206.13053v1`): Section 3.1 (`\label{lemma:3.1}`–`\label{lemma:3.4}`, Remarks 1–4, lines
425–966), Section 3.2 (`\label{lemma:3.5}`–`\label{lemma:3.12}`, Remarks 6–13, lines 1636–2878),
Section 4.1.2 (`\label{lemma:4.1}`–`\label{lemma:4.4}`, Remarks 16–19, lines 3886–4328), and
Section 4.2.2 (`\label{lemma:4.5}`–`\label{lemma:4.8}`, Remarks 22–25, lines 5353–5778).

## Formalization Notes

- In `\label{lemma:3.4}` (line 889), `\label{lemma:3.11}` (line 2648), `\label{lemma:3.12}`
  (line 2792), `\label{lemma:4.3}` (line 4152), and `\label{lemma:4.4}` (line 4256) of
  `arXiv:2206.13053v1`, the $(0, 1)$-type base case at $s = 1$ prints $1$, whereas the single pair
  $([x_1], [y_1])$ has weight $q^{y_1 x_1} = q^{x_1 y_1}$
  (`coeffD_counterexample_printed_lemma_3_4`, `coeffHBar_counterexample_printed_lemma_3_11`,
  `coeffH_counterexample_printed_lemma_3_12`, `coeffJBar_counterexample_printed_lemma_4_3`,
  `coeffJ_counterexample_printed_lemma_4_4`).
- In Section 4.2.2 (line 5675 of `arXiv:2206.13053v1`), $L_{q, k_1, 0}(m, r, s)$ prints
  $S_{m, s}^{k_1}$ instead of $S_{m, s}^{k_1 - 1}$; `coeffL_counterexample_printed_def_4_8` shows
  that $S_{m, s}^{k_1}$ yields $0 \ne 1$ at $s = k_1 = m = r = 1$, refuting `\label{lemma:4.8}`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

open Combinatorics

/-! ### Private base-case, emptiness, and recurrence-dispatch helpers -/

private lemma runPairQSum_eq_zero_of_not_nonempty (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    {X Y : Finset (List ℕ)} (h : ¬ (X.Nonempty ∧ Y.Nonempty)) :
    runPairQSum q expFn X Y = 0 := by
  by_cases hX : X.Nonempty
  · rw [Finset.not_nonempty_iff_eq_empty.mp (fun hY ↦ h ⟨hX, hY⟩), runPairQSum_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, runPairQSum_empty_left]

private lemma bounded_one_eq (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt 1 m k = if 1 ≤ m ∧ m ≤ (k : ℤ) - 1 then {[m.toNat]} else ∅ := by
  rw [boundedPosCompositionsInt_one_left]
  by_cases h : 1 ≤ m ∧ m < (k : ℤ)
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

private lemma exceeds_one_eq (r : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    exceedsCompositionsInt r 1 (k - 1) = if (k : ℤ) ≤ r then {[r.toNat]} else ∅ := by
  rw [exceedsCompositionsInt_one_mid]
  by_cases h : ((k - 1 : ℕ) : ℤ) + 1 ≤ r
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

private lemma bounded_nonempty_succ_iff (d : ℕ) (m : ℤ) (k : ℕ) :
    (boundedPosCompositionsInt (d + 1) m k).Nonempty ↔
      ((d + 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((d + 1 : ℕ) : ℤ) * ((k : ℤ) - 1) := by
  rw [boundedPosCompositionsInt_nonempty_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_sub, mul_neg, mul_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ by omega⟩
  · rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]

private lemma pos_nonempty_succ_iff (d : ℕ) (m : ℤ) :
    (posCompositionsOfLengthInt (d + 1) m).Nonempty ↔ ((d + 1 : ℕ) : ℤ) ≤ m := by
  rw [posCompositionsOfLengthInt_nonempty_iff]; omega

private lemma exceeds_nonempty_succ_iff (d : ℕ) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (exceedsCompositionsInt m (d + 1) (k - 1)).Nonempty ↔ ((d : ℕ) : ℤ) + (k : ℤ) ≤ m := by
  rw [exceedsCompositionsInt_nonempty_iff]; omega

private lemma qsum_ite_single {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hR : R ↔ P ∧ Q) (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (x y : List ℕ) {V : ℝ}
    (hV : P ∧ Q → q ^ expFn x y = V) :
    runPairQSum q expFn (if P then {x} else ∅) (if Q then {y} else ∅) = if R then V else 0 := by
  by_cases hPQ : P ∧ Q
  · rw [ite_eq_left hPQ.1, ite_eq_left hPQ.2, ite_eq_left (hR.mpr hPQ),
      runPairQSum_singleton_singleton, hV hPQ]
  · rw [ite_eq_right (mt hR.mp hPQ)]
    by_cases hp : P
    · rw [ite_eq_right (fun hq ↦ hPQ ⟨hp, hq⟩), runPairQSum_empty_right]
    · rw [ite_eq_right hp, runPairQSum_empty_left]

private lemma qsum_ite_single_zero {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hR : R ↔ P ∧ Q) (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (x y : List ℕ) (hexp : expFn x y = 0) :
    runPairQSum q expFn (if P then {x} else ∅) (if Q then {y} else ∅) = if R then 1 else 0 :=
  qsum_ite_single hR q expFn x y fun _ ↦ by rw [hexp, pow_zero]

private lemma qsum_ite_single_exp01 {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hR : R ↔ P ∧ Q) (q : ℝ) {u v : ℤ} (hP : P → 1 ≤ u) (hQ : Q → 1 ≤ v) :
    runPairQSum q exp01 (if P then {[u.toNat]} else ∅) (if Q then {[v.toNat]} else ∅) =
      if R then q ^ (u * v) else 0 :=
  qsum_ite_single hR q exp01 [u.toNat] [v.toNat] fun hPQ ↦ by
    rw [exp01_singleton_singleton, mul_comm, ← zpow_natCast, Nat.cast_mul,
      Int.toNat_of_nonneg (by have := hP hPQ.1; omega),
      Int.toNat_of_nonneg (by have := hQ hPQ.2; omega)]

private lemma rec_qsum {q : ℝ} {expFn : List ℕ → List ℕ → ℕ} {X Y : Finset (List ℕ)}
    {lhs S_gt V_one : ℝ} {s : ℕ} {P_gt P_one : Prop} [Decidable P_gt] [Decidable P_one]
    (hz : s = 0 → lhs = 0) (hpos : 1 ≤ s → lhs = runPairQSum q expFn X Y)
    (hone : s = 1 → runPairQSum q expFn X Y = if P_one then V_one else 0)
    (hne : ∀ d, s = d + 2 → X.Nonempty ∧ Y.Nonempty → P_gt)
    (hstep : ∀ d, s = d + 2 → runPairQSum q expFn X Y = S_gt) :
    lhs = if 1 < s ∧ P_gt then S_gt else if s = 1 ∧ P_one then V_one else 0 := by
  rcases s with _ | _ | d
  · simp [hz rfl]
  · rw [ite_eq_right (by omega), hpos le_rfl, hone rfl]
    by_cases hp : P_one
    · rw [ite_eq_left hp, ite_eq_left ⟨rfl, hp⟩]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.2)]
  · rw [hpos (by omega), ite_eq_right (by omega : ¬ (d + 2 = 1 ∧ P_one))]
    by_cases hp : P_gt
    · rw [ite_eq_left ⟨by omega, hp⟩, hstep d rfl]
    · rw [ite_eq_right (fun h ↦ hp h.2)]
      exact runPairQSum_eq_zero_of_not_nonempty q expFn (mt (hne d rfl) hp)

private lemma rec_qsum_two {q : ℝ} {expFn : List ℕ → List ℕ → ℕ} {X Y : Finset (List ℕ)}
    {lhs S_gt : ℝ} {s : ℕ} {P_gt : Prop} [Decidable P_gt]
    (hz : s = 0 → lhs = 0) (hpos : 1 ≤ s → lhs = runPairQSum q expFn X Y)
    (hone : s = 1 → runPairQSum q expFn X Y = 0)
    (hne : ∀ d, s = d + 2 → X.Nonempty ∧ Y.Nonempty → P_gt)
    (hstep : ∀ d, s = d + 2 → runPairQSum q expFn X Y = S_gt) :
    lhs = if 1 < s ∧ P_gt then S_gt else 0 := by
  simpa using rec_qsum (P_one := False) (V_one := 0) hz hpos (by simpa using hone) hne hstep

private lemma qsum_one_eq {expFn : List ℕ → List ℕ → ℕ} {X Y : Finset (List ℕ)} {a b s : ℕ}
    (hX : #X = a) (hY : #Y = b) (hs : 1 ≤ s) :
    (if 1 ≤ s then runPairQSum 1 expFn X Y else 0) = (a : ℝ) * (b : ℝ) := by
  rw [ite_eq_left hs, runPairQSum_one, hX, hY]

private lemma qsum_one_exceeds_right {expFn : List ℕ → List ℕ → ℕ} {X : Finset (List ℕ)}
    {a s ℓ k₂ : ℕ} {r : ℤ} (hX : #X = a) (hs : 1 ≤ s) :
    (if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum 1 expFn X (exceedsCompositionsInt r ℓ (k₂ - 1)) else 0) =
      (a : ℝ) * (exceedsPosCount ℓ k₂ r : ℝ) := by
  by_cases hk₂ : 1 ≤ k₂
  · rw [ite_eq_left ⟨hs, hk₂⟩, runPairQSum_one, hX, card_exceedsCompositionsInt hk₂]
  · rw [show k₂ = 0 by omega]; simp [exceedsPosCount_def]

private lemma qsum_one_exceeds_left {expFn : List ℕ → List ℕ → ℕ} {Y : Finset (List ℕ)}
    {b s ℓ k₁ : ℕ} {m : ℤ} (hY : #Y = b) (hs : 1 ≤ s) :
    (if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum 1 expFn (exceedsCompositionsInt m ℓ (k₁ - 1)) Y else 0) =
      (exceedsPosCount ℓ k₁ m : ℝ) * (b : ℝ) := by
  by_cases hk₁ : 1 ≤ k₁
  · rw [ite_eq_left ⟨hs, hk₁⟩, runPairQSum_one, card_exceedsCompositionsInt hk₁, hY]
  · rw [show k₁ = 0 by omega]; simp [exceedsPosCount_def]

private lemma sub_one_add_two (d : ℕ) : d + 2 - 1 = d + 1 := rfl
private lemma cast_sub_one (d : ℕ) : ((d + 2 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) := by omega
private lemma cast_sub_two (d : ℕ) : ((d + 2 : ℕ) : ℤ) - 2 = (d : ℤ) := by omega

/-! ### Section 3.1: Bounded Run-Quota Coefficients `coeffA`..`coeffD` -/

/-- Two-sided step recurrence for $A_q^{k_1, k_2}(m, r, s)$ (`coeffA`). -/
theorem coeffA_rec (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffA q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1 ≤ m ∧ m ≤ ((s : ℤ) - 1) * ((k₁ : ℤ) - 1) ∧
          (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffA q k₁ k₂ (m - a) (r - b) (s - 1)
      else if s = 1 ∧ (m = 0 ∧ 1 ≤ r ∧ r ≤ (k₂ : ℤ) - 1) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffA_zero_s ..)
    (fun hs ↦ by rw [coeffA_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, boundedPosCompositionsInt_zero_left, bounded_one_eq]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp00_nil_left _))
    (by rintro d rfl ⟨hX, hY⟩; rw [sub_one_add_two, bounded_nonempty_succ_iff] at hX
        rw [bounded_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, runPairQSum_bounded_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp00_bounded q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffA_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $B_q^{k_1, k_2}(m, r, s)$ (`coeffB`). -/
theorem coeffB_rec (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffB q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧
          (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffB q k₁ k₂ (m - a) (r - b) (s - 1)
      else if s = 1 ∧ (1 ≤ m ∧ m ≤ (k₁ : ℤ) - 1 ∧ 1 ≤ r ∧ r ≤ (k₂ : ℤ) - 1) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffB_zero_s ..)
    (fun hs ↦ by rw [coeffB_def, ite_eq_left hs])
    (by rintro rfl; rw [bounded_one_eq, bounded_one_eq]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp10_singleton_left _ _))
    (by rintro d rfl ⟨hX, hY⟩; rw [bounded_nonempty_succ_iff] at hX hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, runPairQSum_bounded_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp10_bounded q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffB_def, ite_eq_left (by omega)])

/-- Two-sided step recurrence for $C_q^{k_1, k_2}(m, r, s)$ (`coeffC`). -/
theorem coeffC_rec (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffC q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧
          (s : ℤ) - 1 ≤ r ∧ r ≤ ((s : ℤ) - 1) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ (r * (a : ℤ)) * coeffC q k₁ k₂ (m - a) (r - b) (s - 1)
      else if s = 1 ∧ (1 ≤ m ∧ m ≤ (k₁ : ℤ) - 1 ∧ r = 0) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffC_zero_s ..)
    (fun hs ↦ by rw [coeffC_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, bounded_one_eq, boundedPosCompositionsInt_zero_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp11_nil_right _))
    (by rintro d rfl ⟨hX, hY⟩; rw [bounded_nonempty_succ_iff] at hX
        rw [sub_one_add_two, bounded_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, runPairQSum_bounded_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp11_bounded q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffC_def, ite_eq_left (by omega)]; rfl)

/-- Repaired two-sided step recurrence for $D_q^{k_1, k_2}(m, r, s)$ (`coeffD`), with base value
`q ^ (m * r)` at $s = 1$. -/
theorem coeffD_rec (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffD q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧
          (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ (r * (a : ℤ)) * coeffD q k₁ k₂ (m - a) (r - b) (s - 1)
      else if s = 1 ∧ (1 ≤ m ∧ m ≤ (k₁ : ℤ) - 1 ∧ 1 ≤ r ∧ r ≤ (k₂ : ℤ) - 1) then q ^ (m * r)
      else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffD_zero_s ..)
    (fun hs ↦ by rw [coeffD_def, ite_eq_left hs])
    (by rintro rfl; rw [bounded_one_eq, bounded_one_eq]
        exact qsum_ite_single_exp01 (by tauto) _ (fun h ↦ h.1) (fun h ↦ h.1))
    (by rintro d rfl ⟨hX, hY⟩; rw [bounded_nonempty_succ_iff] at hX hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, runPairQSum_bounded_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp01_bounded q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffD_def, ite_eq_left (by omega)])

/-- Discrepancy witness for `coeffD` at $s = 1$: at $q = 1 / 2$, $k_1 = k_2 = 2$, $m = r = s = 1$,
`coeffD` evaluates to $1 / 2 \ne 1$. -/
theorem coeffD_counterexample_printed_lemma_3_4 :
    coeffD (1 / 2) 2 2 1 1 1 = 1 / 2 ∧ coeffD (1 / 2) 2 2 1 1 1 ≠ 1 := by
  rw [coeffD_rec]; norm_num

/-- At $q = 1$ and $1 \le s$, `coeffA` factors as $S(s - 1, k_1, m) S(s, k_2, r)$. -/
theorem coeffA_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffA 1 k₁ k₂ m r s = (boundedPosCount (s - 1) k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) :=
  (coeffA_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffB` factors as $S(s, k_1, m) S(s, k_2, r)$. -/
theorem coeffB_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffB 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) :=
  (coeffB_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffC` factors as $S(s, k_1, m) S(s - 1, k_2, r)$. -/
theorem coeffC_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffC 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (boundedPosCount (s - 1) k₂ r : ℝ) :=
  (coeffC_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffD` factors as $S(s, k_1, m) S(s, k_2, r)$. -/
theorem coeffD_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffD 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) :=
  (coeffD_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_boundedPosCompositionsInt ..) hs)

/-! ### Section 3.2: Later Run-Quota Coefficients `coeffEBar`..`coeffH` -/

/-- Two-sided step recurrence for $\overline{E}_{q, 0, 0}^{k_1, \infty}(u, v, s)$ (`coeffEBar`). -/
theorem coeffEBar_rec (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) :
    coeffEBar q k₁ u v s =
      if 1 < s ∧ ((s : ℤ) - 1 ≤ u ∧ u ≤ ((s : ℤ) - 1) * ((k₁ : ℤ) - 1) ∧ (s : ℤ) ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (v - b)) * coeffEBar q k₁ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (u = 0 ∧ 1 ≤ v) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffEBar_zero_s ..)
    (fun hs ↦ by rw [coeffEBar_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, boundedPosCompositionsInt_zero_left,
          posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp00_nil_left _))
    (by rintro d rfl ⟨hX, hY⟩; rw [sub_one_add_two, bounded_nonempty_succ_iff] at hX
        rw [pos_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_bounded_left,
          ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp00_pos q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffEBar_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $E_{q, 0, k_2}^{k_1, \infty}(m, r, s)$ (`coeffE`) for
$1 \le k_2$. -/
theorem coeffE_rec (q : ℝ) (k₁ : ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffE q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1 ≤ m ∧ m ≤ ((s : ℤ) - 1) * ((k₁ : ℤ) - 1) ∧
          (s : ℤ) - 1 + k₂ ≤ r) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffE q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffEBar q k₁ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (m = 0 ∧ (k₂ : ℤ) ≤ r) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffE_zero_s ..)
    (fun hs ↦ by rw [coeffE_def, ite_eq_left ⟨hs, hk₂⟩])
    (by rintro rfl; rw [Nat.sub_self, boundedPosCompositionsInt_zero_left, exceeds_one_eq r hk₂]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp00_nil_left _))
    (by rintro d rfl ⟨hX, hY⟩; rw [sub_one_add_two, bounded_nonempty_succ_iff] at hX
        rw [exceeds_nonempty_succ_iff _ _ hk₂] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_bounded_left,
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc k₂ _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp00_exceeds q (boundedPosCompositionsInt_subset_pos _ _ _),
          Nat.sub_add_cancel hk₂]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffE_def, ite_eq_left ⟨by omega, hk₂⟩]; rfl)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffEBar_def, ite_eq_left (by omega)]; rfl))

/-- Two-sided step recurrence for $\overline{F}_{q, 0, 0}^{k_1, \infty}(u, v, s)$ (`coeffFBar`). -/
theorem coeffFBar_rec (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) :
    coeffFBar q k₁ u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ u ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ (s : ℤ) ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (v - b)) * coeffFBar q k₁ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ u ≤ (k₁ : ℤ) - 1 ∧ 1 ≤ v) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffFBar_zero_s ..)
    (fun hs ↦ by rw [coeffFBar_def, ite_eq_left hs])
    (by rintro rfl; rw [bounded_one_eq, posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp10_singleton_left _ _))
    (by rintro d rfl ⟨hX, hY⟩; rw [bounded_nonempty_succ_iff] at hX
        rw [pos_nonempty_succ_iff] at hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_bounded_left,
          ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp10_pos q (boundedPosCompositionsInt_subset_pos _ _ _)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffFBar_def, ite_eq_left (by omega)])

/-- Two-sided step recurrence for $F_{q, 0, k_2}^{k_1, \infty}(m, r, s)$ (`coeffF`) for
$1 \le k_2$. -/
theorem coeffF_rec (q : ℝ) (k₁ : ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffF q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ (s : ℤ) - 1 + k₂ ≤ r) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffF q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffFBar q k₁ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (1 ≤ m ∧ m ≤ (k₁ : ℤ) - 1 ∧ (k₂ : ℤ) ≤ r) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffF_zero_s ..)
    (fun hs ↦ by rw [coeffF_def, ite_eq_left ⟨hs, hk₂⟩])
    (by rintro rfl; rw [bounded_one_eq, exceeds_one_eq r hk₂]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp10_singleton_left _ _))
    (by rintro d rfl ⟨hX, hY⟩; rw [bounded_nonempty_succ_iff] at hX
        rw [exceeds_nonempty_succ_iff _ _ hk₂] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_bounded_left,
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc k₂ _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp10_exceeds q (boundedPosCompositionsInt_subset_pos _ _ _),
          Nat.sub_add_cancel hk₂]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffF_def, ite_eq_left ⟨by omega, hk₂⟩])
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffFBar_def, ite_eq_left (by omega)]))

/-- Two-sided step recurrence for $\overline{G}_{q, 0, 0}^{\infty, k_2}(u, v, s)$ (`coeffGBar`). -/
theorem coeffGBar_rec (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) :
    coeffGBar q k₂ u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ (s : ℤ) - 1 ≤ v ∧ v ≤ ((s : ℤ) - 1) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 1)).toNat, ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ (v * (a : ℤ)) * coeffGBar q k₂ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ v = 0) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffGBar_zero_s ..)
    (fun hs ↦ by rw [coeffGBar_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, posCompositionsOfLengthInt_one_left,
          boundedPosCompositionsInt_zero_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp11_nil_right _))
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX
        rw [sub_one_add_two, bounded_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_pos_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp11_bounded q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffGBar_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $G_{q, k_1, 0}^{\infty, k_2}(m, r, s)$ (`coeffG`) for
$1 \le k_1$. -/
theorem coeffG_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffG q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1 + k₁ ≤ m ∧ (s : ℤ) - 1 ≤ r ∧
          r ≤ ((s : ℤ) - 1) * ((k₂ : ℤ) - 1)) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffG q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffGBar q k₂ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ ((k₁ : ℤ) ≤ m ∧ r = 0) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffG_zero_s ..)
    (fun hs ↦ by rw [coeffG_def, ite_eq_left ⟨hs, hk₁⟩])
    (by rintro rfl; rw [Nat.sub_self, exceeds_one_eq m hk₁, boundedPosCompositionsInt_zero_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp11_nil_right _))
    (by rintro d rfl ⟨hX, hY⟩; rw [exceeds_nonempty_succ_iff _ _ hk₁] at hX
        rw [sub_one_add_two, bounded_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_exceeds_left,
          Nat.sub_add_cancel hk₁, Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1))]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
        · rw [runPairStepX_exp11_bounded q (exceedsCompositionsInt_subset_pos _ _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffG_def, ite_eq_left ⟨by omega, hk₁⟩]; rfl
        · rw [runPairStepX_exp11_bounded q Finset.Subset.rfl]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffGBar_def, ite_eq_left (by omega)]; rfl)

/-- Repaired two-sided step recurrence for $\overline{H}_{q, 0, 0}^{\infty, k_2}(u, v, s)$
(`coeffHBar`), with base value `q ^ (u * v)` at $s = 1$. -/
theorem coeffHBar_rec (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) :
    coeffHBar q k₂ u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ (s : ℤ) ≤ v ∧ v ≤ (s : ℤ) * ((k₂ : ℤ) - 1)) then
        ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 1)).toNat, ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ (v * (a : ℤ)) * coeffHBar q k₂ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ 1 ≤ v ∧ v ≤ (k₂ : ℤ) - 1) then q ^ (u * v) else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffHBar_zero_s ..)
    (fun hs ↦ by rw [coeffHBar_def, ite_eq_left hs])
    (by rintro rfl; rw [posCompositionsOfLengthInt_one_left, bounded_one_eq]
        exact qsum_ite_single_exp01 (by tauto) _ id fun h ↦ h.1)
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX
        rw [bounded_nonempty_succ_iff] at hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_pos_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp01_bounded q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffHBar_def, ite_eq_left (by omega)])

/-- Repaired two-sided step recurrence for $H_{q, k_1, 0}^{\infty, k_2}(m, r, s)$ (`coeffH`) for
$1 \le k_1$, with base value `q ^ (m * r)` at $s = 1$. -/
theorem coeffH_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ : ℕ) (m r : ℤ) (s : ℕ) :
    coeffH q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1 + k₁ ≤ m ∧ (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1)) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffH q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffHBar q k₂ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ ((k₁ : ℤ) ≤ m ∧ 1 ≤ r ∧ r ≤ (k₂ : ℤ) - 1) then q ^ (m * r) else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffH_zero_s ..)
    (fun hs ↦ by rw [coeffH_def, ite_eq_left ⟨hs, hk₁⟩])
    (by rintro rfl; rw [exceeds_one_eq m hk₁, bounded_one_eq]
        exact qsum_ite_single_exp01 (by tauto) _ (fun _ ↦ by omega) fun h ↦ h.1)
    (by rintro d rfl ⟨hX, hY⟩; rw [exceeds_nonempty_succ_iff _ _ hk₁] at hX
        rw [bounded_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_exceeds_left,
          Nat.sub_add_cancel hk₁, Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1))]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
        · rw [runPairStepX_exp01_bounded q (exceedsCompositionsInt_subset_pos _ _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffH_def, ite_eq_left ⟨by omega, hk₁⟩]
        · rw [runPairStepX_exp01_bounded q Finset.Subset.rfl]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffHBar_def, ite_eq_left (by omega)])

/-- Discrepancy witness for `coeffHBar` at $s = 1$: at $q = 1 / 2$, $k_2 = 2$, $u = v = s = 1$,
`coeffHBar` evaluates to $1 / 2 \ne 1$. -/
theorem coeffHBar_counterexample_printed_lemma_3_11 :
    coeffHBar (1 / 2) 2 1 1 1 = 1 / 2 ∧ coeffHBar (1 / 2) 2 1 1 1 ≠ 1 := by
  rw [coeffHBar_rec]; norm_num

/-- Discrepancy witness for `coeffH` at $s = 1$: at $q = 1 / 2$, $k_1 = 1$, $k_2 = 2$,
$m = r = s = 1$, `coeffH` evaluates to $1 / 2 \ne 1$. -/
theorem coeffH_counterexample_printed_lemma_3_12 :
    coeffH (1 / 2) 1 2 1 1 1 = 1 / 2 ∧ coeffH (1 / 2) 1 2 1 1 1 ≠ 1 := by
  rw [coeffH_rec _ (by decide)]; norm_num

/-- At $q = 1$ and $1 \le s$, `coeffEBar` factors as $S(s - 1, k_1, u) M(s, v)$. -/
theorem coeffEBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffEBar 1 k₁ u v s =
      (boundedPosCount (s - 1) k₁ u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffEBar_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffE` factors as $S(s - 1, k_1, m) R(s, k_2, r)$. -/
theorem coeffE_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffE 1 k₁ k₂ m r s = (boundedPosCount (s - 1) k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffE_def ..).trans (qsum_one_exceeds_right (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffFBar` factors as $S(s, k_1, u) M(s, v)$. -/
theorem coeffFBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffFBar 1 k₁ u v s = (boundedPosCount s k₁ u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffFBar_def ..).trans
    (qsum_one_eq (card_boundedPosCompositionsInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffF` factors as $S(s, k_1, m) R(s, k_2, r)$. -/
theorem coeffF_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffF 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffF_def ..).trans (qsum_one_exceeds_right (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffGBar` factors as $M(s, u) S(s - 1, k_2, v)$. -/
theorem coeffGBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffGBar 1 k₂ u v s =
      (unrestrictedPosCount s u : ℝ) * (boundedPosCount (s - 1) k₂ v : ℝ) :=
  (coeffGBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffG` factors as $R(s, k_1, m) S(s - 1, k_2, r)$. -/
theorem coeffG_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffG 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (boundedPosCount (s - 1) k₂ r : ℝ) :=
  (coeffG_def ..).trans (qsum_one_exceeds_left (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffHBar` factors as $M(s, u) S(s, k_2, v)$. -/
theorem coeffHBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffHBar 1 k₂ u v s = (unrestrictedPosCount s u : ℝ) * (boundedPosCount s k₂ v : ℝ) :=
  (coeffHBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_boundedPosCompositionsInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffH` factors as $R(s, k_1, m) S(s, k_2, r)$. -/
theorem coeffH_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffH 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) :=
  (coeffH_def ..).trans (qsum_one_exceeds_left (card_boundedPosCompositionsInt ..) hs)

/-! ### Sections 4.1.2 & 4.2.2: Mixed Run-and-Frequency Quota Coefficients `coeffIBar`..`coeffL` -/

/-- Two-sided step recurrence for $\overline{I}_q(u, v, s)$ (`coeffIBar`). -/
theorem coeffIBar_rec (q : ℝ) (u v : ℤ) (s : ℕ) :
    coeffIBar q u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ (s : ℤ) - 1 ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 2)).toNat, ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 1)).toNat,
          q ^ (v * (a : ℤ)) * coeffIBar q (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ v = 0) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffIBar_zero_s ..)
    (fun hs ↦ by rw [coeffIBar_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, posCompositionsOfLengthInt_one_left,
          posCompositionsOfLengthInt_zero_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp11_nil_right _))
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX
        rw [sub_one_add_two, pos_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, cast_sub_two, runPairQSum_pos_left,
          ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp11_pos q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffIBar_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $I_{q, 0, k_2}(m, r, s)$ (`coeffI`) for $1 \le k_2$. -/
theorem coeffI_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffI q k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ (s : ℤ) - 2 + k₂ ≤ r) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffI q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - ((s : ℤ) - 2)).toNat,
          ∑ a ∈ Finset.Icc 1 (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffIBar q (m - a) (r - b) (s - 1))
      else 0 := by
  refine rec_qsum_two (by rintro rfl; exact coeffI_zero_s ..)
    (fun hs ↦ by rw [coeffI_def, ite_eq_left ⟨hs, hk₂⟩])
    (by rintro rfl; rw [Nat.sub_self, exceedsCompositionsInt_zero_mid, runPairQSum_empty_right])
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX
        rw [sub_one_add_two, exceeds_nonempty_succ_iff _ _ hk₂] at hY; exact ⟨hX, by omega⟩)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, cast_sub_two, runPairQSum_pos_left,
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc k₂ _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp11_exceeds q Finset.Subset.rfl, Nat.sub_add_cancel hk₂]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffI_def, ite_eq_left ⟨by omega, hk₂⟩]; rfl)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffIBar_def, ite_eq_left (by omega)]; rfl))

/-- Repaired two-sided step recurrence for $\overline{J}_q(u, v, s)$ (`coeffJBar`), with base
value `q ^ (u * v)` at $s = 1$. -/
theorem coeffJBar_rec (q : ℝ) (u v : ℤ) (s : ℕ) :
    coeffJBar q u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ (s : ℤ) ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 1)).toNat,
          q ^ (v * (a : ℤ)) * coeffJBar q (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ 1 ≤ v) then q ^ (u * v) else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffJBar_zero_s ..)
    (fun hs ↦ by rw [coeffJBar_def, ite_eq_left hs])
    (by rintro rfl; rw [posCompositionsOfLengthInt_one_left, posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_exp01 (by tauto) _ id id)
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_pos_left, ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp01_pos q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffJBar_def, ite_eq_left (by omega)])

/-- Repaired two-sided step recurrence for $J_{q, 0, k_2}(m, r, s)$ (`coeffJ`) for $1 \le k_2$,
with base value `q ^ (m * r)` at $s = 1$. -/
theorem coeffJ_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffJ q k₂ m r s =
      if 1 < s ∧ ((s : ℤ) ≤ m ∧ (s : ℤ) - 1 + k₂ ≤ r) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffJ q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - ((s : ℤ) - 1)).toNat,
          ∑ a ∈ Finset.Icc 1 (m - ((s : ℤ) - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffJBar q (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (1 ≤ m ∧ (k₂ : ℤ) ≤ r) then q ^ (m * r) else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffJ_zero_s ..)
    (fun hs ↦ by rw [coeffJ_def, ite_eq_left ⟨hs, hk₂⟩])
    (by rintro rfl; rw [posCompositionsOfLengthInt_one_left, exceeds_one_eq r hk₂]
        exact qsum_ite_single_exp01 (by tauto) _ id fun _ ↦ by omega)
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX
        rw [exceeds_nonempty_succ_iff _ _ hk₂] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_pos_left,
          Finset.sum_comm (s := Finset.Icc 1 (k₂ - 1)),
          Finset.sum_comm (s := Finset.Icc k₂ _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp01_exceeds q Finset.Subset.rfl, Nat.sub_add_cancel hk₂]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffJ_def, ite_eq_left ⟨by omega, hk₂⟩])
          (Finset.sum_congr rfl fun b _ ↦ by rw [coeffJBar_def, ite_eq_left (by omega)]))

/-- Two-sided step recurrence for $\overline{K}_q(u, v, s)$ (`coeffKBar`). -/
theorem coeffKBar_rec (q : ℝ) (u v : ℤ) (s : ℕ) :
    coeffKBar q u v s =
      if 1 < s ∧ ((s : ℤ) - 1 ≤ u ∧ (s : ℤ) ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 2)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffKBar q (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (u = 0 ∧ 1 ≤ v) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffKBar_zero_s ..)
    (fun hs ↦ by rw [coeffKBar_def, ite_eq_left hs])
    (by rintro rfl; rw [Nat.sub_self, posCompositionsOfLengthInt_zero_left,
          posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp00_nil_left _))
    (by rintro d rfl ⟨hX, hY⟩; rw [sub_one_add_two, pos_nonempty_succ_iff] at hX
        rw [pos_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, cast_sub_two, runPairQSum_pos_left,
          ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp00_pos q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffKBar_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $K_{q, k_1, 0}(m, r, s)$ (`coeffK`) for $1 \le k_1$. -/
theorem coeffK_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (m r : ℤ) (s : ℕ) :
    coeffK q k₁ m r s =
      if 1 < s ∧ ((s : ℤ) - 2 + k₁ ≤ m ∧ (s : ℤ) ≤ r) then
        (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (r - ((s : ℤ) - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffK q k₁ (m - a) (r - b) (s - 1)) +
        (∑ a ∈ Finset.Icc k₁ (m - ((s : ℤ) - 2)).toNat,
          ∑ b ∈ Finset.Icc 1 (r - ((s : ℤ) - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffKBar q (m - a) (r - b) (s - 1))
      else 0 := by
  refine rec_qsum_two (by rintro rfl; exact coeffK_zero_s ..)
    (fun hs ↦ by rw [coeffK_def, ite_eq_left ⟨hs, hk₁⟩])
    (by rintro rfl; rw [Nat.sub_self, exceedsCompositionsInt_zero_mid, runPairQSum_empty_left])
    (by rintro d rfl ⟨hX, hY⟩; rw [sub_one_add_two, exceeds_nonempty_succ_iff _ _ hk₁] at hX
        rw [pos_nonempty_succ_iff] at hY; exact ⟨by omega, hY⟩)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, cast_sub_two, runPairQSum_exceeds_left,
          Nat.sub_add_cancel hk₁]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
        · rw [runPairStepX_exp00_pos q (exceedsCompositionsInt_subset_pos _ _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffK_def, ite_eq_left ⟨by omega, hk₁⟩]; rfl
        · rw [runPairStepX_exp00_pos q Finset.Subset.rfl]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffKBar_def, ite_eq_left (by omega)]; rfl)

/-- Two-sided step recurrence for $\overline{L}_q(u, v, s)$ (`coeffLBar`). -/
theorem coeffLBar_rec (q : ℝ) (u v : ℤ) (s : ℕ) :
    coeffLBar q u v s =
      if 1 < s ∧ ((s : ℤ) ≤ u ∧ (s : ℤ) ≤ v) then
        ∑ b ∈ Finset.Icc 1 (v - ((s : ℤ) - 1)).toNat, ∑ a ∈ Finset.Icc 1 (u - ((s : ℤ) - 1)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffLBar q (u - a) (v - b) (s - 1)
      else if s = 1 ∧ (1 ≤ u ∧ 1 ≤ v) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffLBar_zero_s ..)
    (fun hs ↦ by rw [coeffLBar_def, ite_eq_left hs])
    (by rintro rfl; rw [posCompositionsOfLengthInt_one_left, posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp10_singleton_left _ _))
    (by rintro d rfl ⟨hX, hY⟩; rw [pos_nonempty_succ_iff] at hX hY; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_pos_left, ← Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [runPairStepX_exp10_pos q Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffLBar_def, ite_eq_left (by omega)])

/-- Two-sided step recurrence for $L_{q, k_1, 0}(m, r, s)$ (`coeffL`) for $1 \le k_1$. -/
theorem coeffL_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (m r : ℤ) (s : ℕ) :
    coeffL q k₁ m r s =
      if 1 < s ∧ ((s : ℤ) - 1 + k₁ ≤ m ∧ (s : ℤ) ≤ r) then
        (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (r - ((s : ℤ) - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffL q k₁ (m - a) (r - b) (s - 1)) +
        (∑ a ∈ Finset.Icc k₁ (m - ((s : ℤ) - 1)).toNat,
          ∑ b ∈ Finset.Icc 1 (r - ((s : ℤ) - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffLBar q (m - a) (r - b) (s - 1))
      else if s = 1 ∧ ((k₁ : ℤ) ≤ m ∧ 1 ≤ r) then 1 else 0 := by
  refine rec_qsum (by rintro rfl; exact coeffL_zero_s ..)
    (fun hs ↦ by rw [coeffL_def, ite_eq_left ⟨hs, hk₁⟩])
    (by rintro rfl; rw [exceeds_one_eq m hk₁, posCompositionsOfLengthInt_one_left]
        exact qsum_ite_single_zero (by tauto) _ _ _ _ (exp10_singleton_left _ _))
    (by rintro d rfl ⟨hX, hY⟩; rw [exceeds_nonempty_succ_iff _ _ hk₁] at hX
        rw [pos_nonempty_succ_iff] at hY; rw [cast_sub_one]; tauto)
    (by rintro d rfl; rw [sub_one_add_two, cast_sub_one, runPairQSum_exceeds_left,
          Nat.sub_add_cancel hk₁]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
        · rw [runPairStepX_exp10_pos q (exceedsCompositionsInt_subset_pos _ _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffL_def, ite_eq_left ⟨by omega, hk₁⟩]
        · rw [runPairStepX_exp10_pos q Finset.Subset.rfl]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [coeffLBar_def, ite_eq_left (by omega)])

/-- Discrepancy witness for `coeffJBar` at $s = 1$: at $q = 1 / 2$ and $u = v = s = 1$,
`coeffJBar` evaluates to $1 / 2 \ne 1$. -/
theorem coeffJBar_counterexample_printed_lemma_4_3 :
    coeffJBar (1 / 2) 1 1 1 = 1 / 2 ∧ coeffJBar (1 / 2) 1 1 1 ≠ 1 := by
  rw [coeffJBar_rec]; norm_num

/-- Discrepancy witness for `coeffJ` at $s = 1$: at $q = 1 / 2$ and $k_2 = m = r = s = 1$,
`coeffJ` evaluates to $1 / 2 \ne 1$. -/
theorem coeffJ_counterexample_printed_lemma_4_4 :
    coeffJ (1 / 2) 1 1 1 1 = 1 / 2 ∧ coeffJ (1 / 2) 1 1 1 1 ≠ 1 := by
  rw [coeffJ_rec _ (by decide)]; norm_num

/-- Discrepancy witness for the threshold index of $L_{q, k_1, 0}(m, r, s)$: using
`exceedsCompositionsInt 1 1 1` ($S_{m, s}^{k_1}$ instead of $S_{m, s}^{k_1 - 1}$) at
$q = 1 / 2, k_1 = m = r = s = 1$ gives $0 \ne 1$, whereas `coeffL` evaluates to $1$. -/
theorem coeffL_counterexample_printed_def_4_8 :
    runPairQSum (1 / 2) exp10 (exceedsCompositionsInt 1 1 1)
        (posCompositionsOfLengthInt 1 1) = 0 ∧
      coeffL (1 / 2) 1 1 1 1 = 1 ∧
      runPairQSum (1 / 2) exp10 (exceedsCompositionsInt 1 1 1)
        (posCompositionsOfLengthInt 1 1) ≠ 1 := by
  have hem : exceedsCompositionsInt 1 1 1 = ∅ := by
    rw [exceedsCompositionsInt_one_mid, ite_eq_right (by omega)]
  refine ⟨by simp [hem], ?_, by simp [hem]⟩
  rw [coeffL_rec _ (by decide)]; norm_num

/-- At $q = 1$ and $1 \le s$, `coeffIBar` factors as $M(s, u) M(s - 1, v)$. -/
theorem coeffIBar_one (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffIBar 1 u v s =
      (unrestrictedPosCount s u : ℝ) * (unrestrictedPosCount (s - 1) v : ℝ) :=
  (coeffIBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffI` factors as $M(s, m) R(s - 1, k_2, r)$. -/
theorem coeffI_one (k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffI 1 k₂ m r s =
      (unrestrictedPosCount s m : ℝ) * (exceedsPosCount (s - 1) k₂ r : ℝ) :=
  (coeffI_def ..).trans (qsum_one_exceeds_right (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffJBar` factors as $M(s, u) M(s, v)$. -/
theorem coeffJBar_one (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffJBar 1 u v s = (unrestrictedPosCount s u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffJBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffJ` factors as $M(s, m) R(s, k_2, r)$. -/
theorem coeffJ_one (k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffJ 1 k₂ m r s = (unrestrictedPosCount s m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffJ_def ..).trans (qsum_one_exceeds_right (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffKBar` factors as $M(s - 1, u) M(s, v)$. -/
theorem coeffKBar_one (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffKBar 1 u v s =
      (unrestrictedPosCount (s - 1) u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffKBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffK` factors as $R(s - 1, k_1, m) M(s, r)$. -/
theorem coeffK_one (k₁ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffK 1 k₁ m r s =
      (exceedsPosCount (s - 1) k₁ m : ℝ) * (unrestrictedPosCount s r : ℝ) :=
  (coeffK_def ..).trans (qsum_one_exceeds_left (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffLBar` factors as $M(s, u) M(s, v)$. -/
theorem coeffLBar_one (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffLBar 1 u v s = (unrestrictedPosCount s u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffLBar_def ..).trans
    (qsum_one_eq (card_posCompositionsOfLengthInt ..) (card_posCompositionsOfLengthInt ..) hs)

/-- At $q = 1$ and $1 \le s$, `coeffL` factors as $R(s, k_1, m) M(s, r)$. -/
theorem coeffL_one (k₁ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffL 1 k₁ m r s = (exceedsPosCount s k₁ m : ℝ) * (unrestrictedPosCount s r : ℝ) :=
  (coeffL_def ..).trans (qsum_one_exceeds_left (card_posCompositionsOfLengthInt ..) hs)

end Papers.arxiv_2206_13053
