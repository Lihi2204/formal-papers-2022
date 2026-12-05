module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Small-Delay Counting Bounds, Virtual Iterates, Lemma 1, and Hilbert-Space Sum Inequalities

Bijection of `{1, ..., K - 1}` dispatches into completed updates plus active step-`K` workers
(`sum_Ico_eq_completed_add_active`), small-delay (`τ ≤ 3 * M`) counting lower bounds
(`card_completed_add_active_small_delay_ge`, `card_prefix_small_delay_ge`), homogeneous and
heterogeneous Asynchronous SGD actual and virtual iterate recursions (`asyncSGDIter`, `virtualIter`,
`heteroAsyncSGDIter`, `heteroVirtualIter`), Lemma 1 (`asyncSGDIter_sub_virtualIter` and
`heteroAsyncSGDIter_sub_heteroVirtualIter`), slot-dependency invariance proving that `x_k`
never depends on `ξ_k^{m_k}` or on any in-flight sample `ξ_{prev(k, m)}^m` (`m ≠ m_k`), and
Hilbert-space Cauchy–Schwarz and Young finite-sum inequalities under standard Lean axioms.

## Main declarations

- **Completed + active dispatch bijection & small-delay counting**:
  `Papers.arxiv_2206_07638.sum_Ico_eq_completed_add_active`,
  `Papers.arxiv_2206_07638.sum_hatStepSize_eq_completed_add_active`,
  `Papers.arxiv_2206_07638.card_completed_add_active_small_delay_ge`,
  `Papers.arxiv_2206_07638.card_prefix_small_delay_ge`.
- **Actual & virtual iterates and Lemma 1**:
  `Papers.arxiv_2206_07638.asyncSGDIter`, `Papers.arxiv_2206_07638.virtualIter`,
  `Papers.arxiv_2206_07638.asyncSGDIter_sub_virtualIter`,
  `Papers.arxiv_2206_07638.heteroAsyncSGDIter`, `Papers.arxiv_2206_07638.heteroVirtualIter`,
  `Papers.arxiv_2206_07638.heteroAsyncSGDIter_sub_heteroVirtualIter`.
- **Used-slot causality & Hilbert-space inequalities**:
  `Papers.arxiv_2206_07638.usedSlots`, `Papers.arxiv_2206_07638.asyncSGDIter_congr_usedSlots`,
  `Papers.arxiv_2206_07638.notMem_usedSlots_of_ge`,
  `Papers.arxiv_2206_07638.prevIter_notMem_usedSlots_of_ne`,
  `Papers.arxiv_2206_07638.norm_sum_sq_le_card_mul_sum`,
  `Papers.arxiv_2206_07638.norm_sum_smul_sq_le_sum_mul_sum`,
  `Papers.arxiv_2206_07638.norm_add_sq_le_two`,
  `Papers.arxiv_2206_07638.norm_sub_sq_le_two`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Algorithm 1 (`asy_sgd.tex` ): `asyncSGDIter`, `usedSlots`.
- Section 2 (, `\eqref{eq:def-xhat}`,
  Lemma 1 ): `virtualIter`, `asyncSGDIter_sub_virtualIter`.
- Section 5 (, `\eqref{eq:hete_data_algo}`,
  `\eqref{eq:def-xhat-heterogeneous}`): `heteroAsyncSGDIter`, `heteroVirtualIter`,
  `heteroAsyncSGDIter_sub_heteroVirtualIter`.
- Appendix D (Lemmas 4, 6, 8): `sum_Ico_eq_completed_add_active`,
  `sum_hatStepSize_eq_completed_add_active`, `card_completed_add_active_small_delay_ge`,
  `card_prefix_small_delay_ge`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 6 in `SmoothStronglyConvex`).
-/

public section

open Finset BigOperators
open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_07638

/-! ### 1. Bijection of `{1, ..., K - 1}` into completed updates + active step-`K` workers -/

/-- Exact partition of any sum over dispatches `k ∈ {1, ..., K - 1}` (`K ≥ 1`) into:
- updates `n ∈ {1, ..., K - 1}` whose gradient was dispatched after initialization
  (`0 < prev(n, m_n)`), where `k = prev(n, m_n)` and `next(k + 1, m_k) = n`, and
- workers `m` whose step-`K` gradient was dispatched after initialization (`0 < prev(K, m)`),
  where `k = prev(K, m)` and `next(k + 1, m_k) = next(K, m)`.
Used in Lemmas 4, 6, and 8. -/
theorem sum_Ico_eq_completed_add_active {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) (φ : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Ico 1 K, φ k (nextIter worker K (k + 1) (worker k))) =
      (∑ n ∈ (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter worker n (worker n)),
          φ (prevIter worker n (worker n)) n) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter worker K m),
          φ (prevIter worker K m) (nextIter worker K K m) := by
  classical
  set A := (Finset.Ico 1 K).filter (fun k ↦ nextIter worker K (k + 1) (worker k) < K)
  set B := (Finset.Ico 1 K).filter (fun k ↦ ¬ nextIter worker K (k + 1) (worker k) < K)
  have hsplit : (∑ k ∈ Finset.Ico 1 K, φ k (nextIter worker K (k + 1) (worker k))) =
      (∑ k ∈ A, φ k (nextIter worker K (k + 1) (worker k))) +
        ∑ k ∈ B, φ k (nextIter worker K (k + 1) (worker k)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 K)
      (fun k ↦ nextIter worker K (k + 1) (worker k) < K) _).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ nextIter worker K (k + 1) (worker k)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      have hk1 : 1 ≤ k := hk.1.1
      have hnlt : nextIter worker K (k + 1) (worker k) < K := hk.2
      have hnle : nextIter worker K (k + 1) (worker k) ≤ K := hnlt.le
      have hge : k + 1 ≤ nextIter worker K (k + 1) (worker k) :=
        le_nextIter worker K (k + 1) (worker k)
      have hwn := worker_nextIter_of_le worker hnle
      have hp : prevIter worker (nextIter worker K (k + 1) (worker k)) (worker k) = k :=
        prevIter_eq_of_le_nextIter (K := K) worker hk1 hge (by omega) le_rfl
      rw [hwn, hp]
      exact ⟨⟨by omega, hnlt⟩, hk1⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
      have hn₁ : nextIter worker K (k₁ + 1) (worker k₁) ≤ K := hk₁.2.le
      have hn₂ : nextIter worker K (k₂ + 1) (worker k₂) ≤ K := hk₂.2.le
      have hge₁ := le_nextIter worker K (k₁ + 1) (worker k₁)
      have hge₂ := le_nextIter worker K (k₂ + 1) (worker k₂)
      have hw₁ := worker_nextIter_of_le worker hn₁
      have hw₂ := worker_nextIter_of_le worker hn₂
      have hw12 : worker k₁ = worker k₂ := by
        rw [← hw₁, heq, hw₂]
      have hp₁ := prevIter_eq_of_le_nextIter (K := K) worker hk₁.1.1 hge₁ (by omega) le_rfl
      have hp₂ := prevIter_eq_of_le_nextIter (K := K) worker hk₂.1.1 hge₂ (by omega) le_rfl
      rw [heq, hw12] at hp₁
      exact hp₁.symm.trans hp₂
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      set k := prevIter worker n (worker n)
      have hk1 : 1 ≤ k := hn.2
      have hklt : k < n := prevIter_lt worker hn.1.1 (worker n)
      obtain ⟨hnext, _, _⟩ :=
        nextIter_eq_of_prevIter_eq (K := K) worker hk1 (by omega) rfl
      have hnn : nextIter worker K n (worker n) = n := nextIter_self worker hn.1.2.le
      have hn_eq : nextIter worker K (k + 1) (worker k) = n := hnext.symm.trans hnn
      refine ⟨k, ?_, hn_eq⟩
      simp only [A, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hk1, by omega⟩, by omega⟩
    · intro k hk
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hk
      have hnle : nextIter worker K (k + 1) (worker k) ≤ K := hk.2.le
      have hge := le_nextIter worker K (k + 1) (worker k)
      have hwn := worker_nextIter_of_le worker hnle
      have hp := prevIter_eq_of_le_nextIter (K := K) worker hk.1.1 hge (by omega) le_rfl
      rw [hwn, hp]
  · refine Finset.sum_bij (fun k _ ↦ worker k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_Ico, not_lt, Finset.mem_univ, true_and] at hk ⊢
      have hp : prevIter worker K (worker k) = k :=
        prevIter_eq_of_le_nextIter (K := K) worker hk.1.1 hk.1.2 (by omega) hk.2
      rw [hp]; exact hk.1.1
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [B, Finset.mem_filter, Finset.mem_Ico, not_lt] at hk₁ hk₂
      have hp₁ : prevIter worker K (worker k₁) = k₁ :=
        prevIter_eq_of_le_nextIter (K := K) worker hk₁.1.1 hk₁.1.2 (by omega) hk₁.2
      have hp₂ : prevIter worker K (worker k₂) = k₂ :=
        prevIter_eq_of_le_nextIter (K := K) worker hk₂.1.1 hk₂.1.2 (by omega) hk₂.2
      rw [heq] at hp₁
      exact hp₁.symm.trans hp₂
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      set k := prevIter worker K m
      have hk1 : 1 ≤ k := hm
      have hklt : k < K := prevIter_lt worker hK m
      have hwk : worker k = m := worker_prevIter_of_pos worker hm
      obtain ⟨_, _, hkle⟩ :=
        nextIter_eq_of_prevIter_eq (K := K) worker hk1 (by omega) rfl
      refine ⟨k, ?_, hwk⟩
      simp only [B, Finset.mem_filter, Finset.mem_Ico, not_lt]
      exact ⟨⟨hk1, hklt⟩, hkle⟩
    · intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_Ico, not_lt] at hk
      have hp : prevIter worker K (worker k) = k :=
        prevIter_eq_of_le_nextIter (K := K) worker hk.1.1 hk.1.2 (by omega) hk.2
      obtain ⟨hnext, _, _⟩ :=
        nextIter_eq_of_prevIter_eq (K := K) worker hk.1.1 (by omega) hp
      rw [hp, hnext]

/-- Exact formula for `∑_{k=1}^K γ̂_k` (`K ≥ 1`): equals the paper's decomposition on lines 793 and
1155 plus the step-`K` term `γ̂_K`. -/
theorem sum_hatStepSize_eq_completed_add_active {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) (γ : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, hatStepSize worker K γ k =
      (∑ n ∈ (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter worker n (worker n)), γ n) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter worker K m),
          γ (nextIter worker K K m)) +
        hatStepSize worker K γ K := by
  have hIcc : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm (hatStepSize worker K γ K)]
  congr 1
  simp_rw [hatStepSize_def]
  exact sum_Ico_eq_completed_add_active worker hK (fun _ n ↦ γ n)

private lemma nat_le_div_three_of_mul_le {M N K : ℕ} (h : (3 * M + 1) * N ≤ K * M) :
    N ≤ K / 3 := by
  have h3N : 3 * N ≤ K := by
    by_contra hgt
    have hge : K + 1 ≤ 3 * N := by omega
    have h1 : (K + 1) * M ≤ (3 * N) * M := Nat.mul_le_mul_right M hge
    have hNpos : 1 ≤ N := by omega
    nlinarith
  omega

/-- Cardinality of the `prev > 0` index set in `sum_Ico_eq_completed_add_active`:
the number of positive-`prev` completed-or-active terms with delay `≤ 3 * M` is at least
`K - 1 - min (K / 3) (K - 3 * M)`. -/
theorem card_completed_add_active_small_delay_ge {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) :
    let C1 := (Finset.Ico 1 K).filter
      (fun n ↦ 0 < prevIter worker n (worker n) ∧ iterDelay worker n ≤ 3 * M)
    let C2 := Finset.univ.filter
      (fun m : Fin M ↦ 0 < prevIter worker K m ∧ workerDelay worker K m ≤ 3 * M)
    K - 1 - min (K / 3) (K - 3 * M) ≤ C1.card + C2.card := by
  classical
  intro C1 C2
  set P1 := (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter worker n (worker n))
  set P2 := Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter worker K m)
  set B1 := (Finset.Ico 1 K).filter
    (fun n ↦ 0 < prevIter worker n (worker n) ∧ ¬ iterDelay worker n ≤ 3 * M)
  set B2 := Finset.univ.filter
    (fun m : Fin M ↦ 0 < prevIter worker K m ∧ ¬ workerDelay worker K m ≤ 3 * M)
  have htot : P1.card + P2.card = K - 1 := by
    have hsum := sum_Ico_eq_completed_add_active worker hK (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at hsum
    exact_mod_cast hsum.symm
  have hpart1 : C1.card + B1.card = P1.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P1) (fun n ↦ iterDelay worker n ≤ 3 * M)
    simpa only [C1, B1, P1, Finset.filter_filter] using h
  have hpart2 : C2.card + B2.card = P2.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P2)
      (fun m ↦ workerDelay worker K m ≤ 3 * M)
    simpa only [C2, B2, P2, Finset.filter_filter] using h
  have hbad_div : B1.card + B2.card ≤ K / 3 := by
    have h1 : (3 * M + 1) * B1.card ≤ ∑ n ∈ Finset.Ico 1 K, iterDelay worker n := by
      calc (3 * M + 1) * B1.card
          = ∑ _n ∈ B1, (3 * M + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ n ∈ B1, iterDelay worker n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simp only [B1, Finset.mem_filter] at hn; omega
        _ ≤ ∑ n ∈ Finset.Ico 1 K, iterDelay worker n :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : (3 * M + 1) * B2.card ≤ ∑ m : Fin M, workerDelay worker K m := by
      calc (3 * M + 1) * B2.card
          = ∑ _m ∈ B2, (3 * M + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ B2, workerDelay worker K m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          simp only [B2, Finset.mem_filter] at hm; omega
        _ ≤ ∑ m : Fin M, workerDelay worker K m :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hd := sum_iterDelay_add_workerDelay_le worker hK
    have hmul : (3 * M + 1) * (B1.card + B2.card) ≤ K * M := by
      linarith [Nat.mul_add (3 * M + 1) B1.card B2.card]
    exact nat_le_div_three_of_mul_le hmul
  have hbad_sub : B1.card + B2.card ≤ K - 3 * M := by
    set BadK := (Finset.Ico 1 K).filter
      (fun k ↦ 3 * M < min (nextIter worker K (k + 1) (worker k)) K - k)
    have hBadK_sub : BadK ⊆ Finset.Ico 1 (K - 3 * M) := by
      intro k hk
      simp only [BadK, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      have : min (nextIter worker K (k + 1) (worker k)) K ≤ K := min_le_right _ _
      omega
    have hBadK_card : BadK.card ≤ K - 3 * M := by
      calc BadK.card ≤ (Finset.Ico 1 (K - 3 * M)).card := Finset.card_le_card hBadK_sub
        _ = K - 3 * M - 1 := Nat.card_Ico 1 (K - 3 * M)
        _ ≤ K - 3 * M := Nat.sub_le _ _
    have hsum_bad := sum_Ico_eq_completed_add_active worker hK
      (fun k n ↦ if 3 * M < min n K - k then (1 : ℝ) else 0)
    have hlhs : (∑ k ∈ Finset.Ico 1 K,
        if 3 * M < min (nextIter worker K (k + 1) (worker k)) K - k then (1 : ℝ) else 0) =
        BadK.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs1 : (∑ n ∈ P1,
        if 3 * M < min n K - prevIter worker n (worker n) then (1 : ℝ) else 0) = B1.card := by
      have hcongr : (∑ n ∈ P1,
          if 3 * M < min n K - prevIter worker n (worker n) then (1 : ℝ) else 0) =
          ∑ n ∈ P1, if ¬ iterDelay worker n ≤ 3 * M then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [P1, Finset.mem_filter, Finset.mem_Ico] at hn
        rw [min_eq_left hn.1.2.le, ← workerDelay_def, ← iterDelay_def]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
        · omega
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [B1, P1, Finset.filter_filter]
    have hrhs2 : (∑ m ∈ P2,
        if 3 * M < min (nextIter worker K K m) K - prevIter worker K m then (1 : ℝ) else 0) =
        B2.card := by
      have hcongr : (∑ m ∈ P2,
          if 3 * M < min (nextIter worker K K m) K - prevIter worker K m then (1 : ℝ) else 0) =
          ∑ m ∈ P2, if ¬ workerDelay worker K m ≤ 3 * M then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [P2, Finset.mem_filter] at hm
        have hmin : min (nextIter worker K K m) K = K :=
          min_eq_right (le_nextIter worker K K m)
        rw [hmin, ← workerDelay_def]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
        · omega
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [B2, P2, Finset.filter_filter]
    rw [hlhs, hrhs1, hrhs2] at hsum_bad
    have hcard_eq : BadK.card = B1.card + B2.card := by exact_mod_cast hsum_bad
    omega
  have hbad_le : B1.card + B2.card ≤ min (K / 3) (K - 3 * M) := le_min hbad_div hbad_sub
  omega

/-- Prefix small-delay counting bound for `1 ≤ J ≤ K` (used in Lemma 6
, lines 978–985): the number of iterations `n ∈ {1, ..., J}` with
`prev(n, m_n) > 0` and `τ(n) ≤ 3 * M` is at least `J - M - min (J / 3) (J - 3 * M)`. -/
theorem card_prefix_small_delay_ge {M : ℕ} (worker : ℕ → Fin M) (J : ℕ) :
    let C := (Finset.Icc 1 J).filter
      (fun n ↦ 0 < prevIter worker n (worker n) ∧ iterDelay worker n ≤ 3 * M)
    J - M - min (J / 3) (J - 3 * M) ≤ C.card := by
  classical
  intro C
  set Z := (Finset.Icc 1 J).filter (fun n ↦ prevIter worker n (worker n) = 0)
  set P := (Finset.Icc 1 J).filter (fun n ↦ 0 < prevIter worker n (worker n))
  set B := (Finset.Icc 1 J).filter
    (fun n ↦ 0 < prevIter worker n (worker n) ∧ ¬ iterDelay worker n ≤ 3 * M)
  have hZ_le : Z.card ≤ M := by
    have hinj : Set.InjOn worker Z := by
      intro n₁ hn₁ n₂ hn₂ hw
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exfalso
        have hnone := (prevIter_eq_zero_iff worker n₂ (worker n₂)).mp hn₂.2
        exact hnone n₁ hn₁.1.1 hlt hw
      · rfl
      · exfalso
        have hnone := (prevIter_eq_zero_iff worker n₁ (worker n₁)).mp hn₁.2
        exact hnone n₂ hn₂.1.1 hgt hw.symm
    calc Z.card = (Z.image worker).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = M := Finset.card_fin M
  have hZP : Z.card + P.card = J := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 J)
      (fun n ↦ prevIter worker n (worker n) = 0)
    have hP : (Finset.Icc 1 J).filter (fun n ↦ ¬ prevIter worker n (worker n) = 0) = P := by
      refine Finset.filter_congr fun n _ ↦ ?_
      omega
    rw [hP, Nat.card_Icc] at h1
    simpa using h1
  have hCB : C.card + B.card = P.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P) (fun n ↦ iterDelay worker n ≤ 3 * M)
    simpa only [C, B, P, Finset.filter_filter] using h
  have hB_div : B.card ≤ J / 3 := by
    have h1 : (3 * M + 1) * B.card ≤ ∑ n ∈ Finset.Icc 1 J, iterDelay worker n := by
      calc (3 * M + 1) * B.card
          = ∑ _n ∈ B, (3 * M + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ n ∈ B, iterDelay worker n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simp only [B, Finset.mem_filter] at hn; omega
        _ ≤ ∑ n ∈ Finset.Icc 1 J, iterDelay worker n :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hd := sum_iterDelay_le worker J
    exact nat_le_div_three_of_mul_le (h1.trans hd)
  have hB_sub : B.card ≤ J - 3 * M := by
    have hsub : B ⊆ Finset.Icc (3 * M + 2) J := by
      intro n hn
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hd : iterDelay worker n = n - prevIter worker n (worker n) := by
        rw [iterDelay_def, workerDelay_def]
      omega
    calc B.card ≤ (Finset.Icc (3 * M + 2) J).card := Finset.card_le_card hsub
      _ = J + 1 - (3 * M + 2) := Nat.card_Icc _ _
      _ ≤ J - 3 * M := by omega
  have hB_le : B.card ≤ min (J / 3) (J - 3 * M) := le_min hB_div hB_sub
  omega

/-! ### 2. Actual and virtual Asynchronous SGD iterates and Lemma 1 -/

section Iterates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Homogeneous Asynchronous SGD actual iterate sequence `x_0, x_1, ...` from Algorithm 1
(`asy_sgd.tex` ):
- `x_0 = x₀`,
- `x_k = x_{k-1} - γ_k • g(x_{prev(k, m_k)}, ξ_{prev(k, m_k)}^{m_k})` for `k ≥ 1`,
where `gradOracle j m x` represents the stochastic (sub)gradient `∇f(x; ξ_j^m)` evaluated by worker
`m` on its sample `ξ_j^m` drawn when dispatched at iteration `j`. -/
def asyncSGDIter {M : ℕ} (worker : ℕ → Fin M) (γ : ℕ → ℝ) (gradOracle : ℕ → Fin M → E → E)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let m := worker (k + 1)
      let p := prevIter worker (k + 1) m
      asyncSGDIter worker γ gradOracle x₀ k -
        γ (k + 1) • gradOracle p m (asyncSGDIter worker γ gradOracle x₀ p)
  termination_by k => k
  decreasing_by
    · omega
    · exact prevIter_lt worker (by omega) _

/-- Initial iterate `asyncSGDIter ... 0 = x₀`. -/
@[simp]
theorem asyncSGDIter_zero {M : ℕ} (worker : ℕ → Fin M) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) :
    asyncSGDIter worker γ gradOracle x₀ 0 = x₀ := by
  unfold asyncSGDIter; rfl

/-- Step recurrence for `asyncSGDIter`. -/
@[simp]
theorem asyncSGDIter_succ {M : ℕ} (worker : ℕ → Fin M) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) (k : ℕ) :
    asyncSGDIter worker γ gradOracle x₀ (k + 1) =
      asyncSGDIter worker γ gradOracle x₀ k -
        γ (k + 1) • gradOracle (prevIter worker (k + 1) (worker (k + 1))) (worker (k + 1))
          (asyncSGDIter worker γ gradOracle x₀ (prevIter worker (k + 1) (worker (k + 1)))) := by
  conv_lhs => unfold asyncSGDIter

/-- Complementary virtual iterate sequence `x̂_1, x̂_2, ...` from `\eqref{eq:def-xhat}`:
- `x̂_1 = x_0 - ∑_{m=1}^M γ_{next(1, m)} • ∇f(x_0; ξ_0^m)` (with `x̂_0 = x_0`),
- `x̂_{k+1} = x̂_k - γ̂_k • ∇f(x_k; ξ_k^{m_k})` for `k ≥ 1`. -/
noncomputable def virtualIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ - ∑ m : Fin M, γ (nextIter worker K 1 m) • gradOracle 0 m x₀
  | k + 2 =>
      virtualIter worker K γ gradOracle x₀ (k + 1) -
        hatStepSize worker K γ (k + 1) •
          gradOracle (k + 1) (worker (k + 1))
            (asyncSGDIter worker γ gradOracle x₀ (k + 1))

/-- Virtual iterate `x̂_0 = x₀`. -/
@[simp]
theorem virtualIter_zero {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) :
    virtualIter worker K γ gradOracle x₀ 0 = x₀ := by
  unfold virtualIter; rfl

/-- First virtual iterate `x̂_1 = x_0 - ∑_m γ_{next(1, m)} • g(x_0, ξ_0^m)`. -/
@[simp]
theorem virtualIter_one {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) :
    virtualIter worker K γ gradOracle x₀ 1 =
      x₀ - ∑ m : Fin M, γ (nextIter worker K 1 m) • gradOracle 0 m x₀ := by
  unfold virtualIter; rfl

/-- Virtual iterate recurrence `x̂_{k+1} = x̂_k - γ̂_k • g_k` for `k ≥ 1`. -/
theorem virtualIter_succ_of_pos {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    virtualIter worker K γ gradOracle x₀ (k + 1) =
      virtualIter worker K γ gradOracle x₀ k -
        hatStepSize worker K γ k •
          gradOracle k (worker k) (asyncSGDIter worker γ gradOracle x₀ k) := by
  cases k with
  | zero => omega
  | succ t => rfl

/-- **Lemma 1**: Exact virtual-iterate error representation as the sum of
the `M - 1` currently in-flight delayed stochastic gradients (`1 ≤ k ≤ K`):
`x_k - x̂_k = ∑_{m ≠ m_k} γ_{next(k, m)} • ∇f(x_{prev(k, m)}; ξ_{prev(k, m)}^m)`. -/
theorem asyncSGDIter_sub_virtualIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ} (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    asyncSGDIter worker γ gradOracle x₀ k - virtualIter worker K γ gradOracle x₀ k =
      ∑ m ∈ Finset.univ.erase (worker k),
        γ (nextIter worker K k m) •
          gradOracle (prevIter worker k m) m
            (asyncSGDIter worker γ gradOracle x₀ (prevIter worker k m)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction t with
  | zero =>
    have h1K : 1 ≤ K := hkK
    rw [Nat.add_zero, show (1 : ℕ) = 0 + 1 from rfl, asyncSGDIter_succ, virtualIter_one]
    simp only [Nat.zero_add, prevIter_one, asyncSGDIter_zero]
    have hsplit : (∑ m : Fin M, γ (nextIter worker K 1 m) • gradOracle 0 m x₀) =
        γ (nextIter worker K 1 (worker 1)) • gradOracle 0 (worker 1) x₀ +
          ∑ m ∈ Finset.univ.erase (worker 1), γ (nextIter worker K 1 m) • gradOracle 0 m x₀ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (worker 1))).symm
    rw [hsplit, nextIter_self worker h1K]
    abel
  | succ t ih =>
    set j := 1 + t
    have hj1 : 1 ≤ j := by omega
    have hjK : j ≤ K := by omega
    have hj1K : j + 1 ≤ K := by omega
    rw [show 1 + (t + 1) = j + 1 by omega,
      asyncSGDIter_succ, virtualIter_succ_of_pos worker K γ gradOracle x₀ hj1]
    have hdiff :
        (asyncSGDIter worker γ gradOracle x₀ j -
            γ (j + 1) • gradOracle (prevIter worker (j + 1) (worker (j + 1))) (worker (j + 1))
              (asyncSGDIter worker γ gradOracle x₀ (prevIter worker (j + 1) (worker (j + 1))))) -
          (virtualIter worker K γ gradOracle x₀ j -
            hatStepSize worker K γ j •
              gradOracle j (worker j) (asyncSGDIter worker γ gradOracle x₀ j)) =
        (asyncSGDIter worker γ gradOracle x₀ j - virtualIter worker K γ gradOracle x₀ j) +
          hatStepSize worker K γ j •
            gradOracle j (worker j) (asyncSGDIter worker γ gradOracle x₀ j) -
          γ (j + 1) • gradOracle (prevIter worker (j + 1) (worker (j + 1))) (worker (j + 1))
            (asyncSGDIter worker γ gradOracle x₀ (prevIter worker (j + 1) (worker (j + 1)))) := by
      abel
    rw [hdiff, ih hj1 hjK]
    have hfull :
        (∑ m ∈ Finset.univ.erase (worker j),
            γ (nextIter worker K j m) •
              gradOracle (prevIter worker j m) m
                (asyncSGDIter worker γ gradOracle x₀ (prevIter worker j m))) +
          hatStepSize worker K γ j •
            gradOracle j (worker j) (asyncSGDIter worker γ gradOracle x₀ j) =
        ∑ m : Fin M,
          γ (nextIter worker K (j + 1) m) •
            gradOracle (prevIter worker (j + 1) m) m
              (asyncSGDIter worker γ gradOracle x₀ (prevIter worker (j + 1) m)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (worker j)), add_comm]
      congr 1
      · rw [hatStepSize_def, prevIter_succ_self worker hj1]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : worker j ≠ m := (Finset.ne_of_mem_erase hm).symm
        rw [nextIter_eq_succ_of_ne worker hjK hne, prevIter_succ_of_ne worker hj1 hne]
    rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ (worker (j + 1))),
      nextIter_self worker hj1K]
    abel

/-- Heterogeneous Asynchronous SGD actual iterate sequence from Section 5
(`\eqref{eq:hete_data_algo}`), which coincides with `asyncSGDIter` because `gradOracle j m` already
indexes the local stochastic gradient `∇f_m(·; ξ_j^m)` by worker `m`. -/
abbrev heteroAsyncSGDIter {M : ℕ} (worker : ℕ → Fin M) (γ : ℕ → ℝ)
    (gradOracle : ℕ → Fin M → E → E) (x₀ : E) : ℕ → E :=
  asyncSGDIter worker γ gradOracle x₀

/-- Heterogeneous Asynchronous SGD virtual iterate sequence from Appendix E
(`\eqref{eq:def-xhat-heterogeneous}`). -/
noncomputable abbrev heteroVirtualIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) (K : ℕ)
    (γ : ℕ → ℝ) (gradOracle : ℕ → Fin M → E → E) (x₀ : E) : ℕ → E :=
  virtualIter worker K γ gradOracle x₀

/-- Heterogeneous analogue of Lemma 1 (used in Lemma 9, line 1228). -/
theorem heteroAsyncSGDIter_sub_heteroVirtualIter {M : ℕ} [NeZero M] (worker : ℕ → Fin M) {K : ℕ}
    (γ : ℕ → ℝ) (gradOracle : ℕ → Fin M → E → E) (x₀ : E) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    heteroAsyncSGDIter worker γ gradOracle x₀ k -
        heteroVirtualIter worker K γ gradOracle x₀ k =
      ∑ m ∈ Finset.univ.erase (worker k),
        γ (nextIter worker K k m) •
          gradOracle (prevIter worker k m) m
            (heteroAsyncSGDIter worker γ gradOracle x₀ (prevIter worker k m)) :=
  asyncSGDIter_sub_virtualIter worker γ gradOracle x₀ hk1 hkK

/-! ### 3. Used-slot causality and in-flight sample disjointness -/

/-- Finite set `{(prev(i, m_i), m_i) : 1 ≤ i ≤ k}` of dispatch slots whose stochastic gradients have
actually been delivered and applied in computing `x_0, ..., x_k`. -/
def usedSlots {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) : Finset (ℕ × Fin M) :=
  (Finset.Icc 1 k).image (fun i ↦ (prevIter worker i (worker i), worker i))

/-- Defining formula for `usedSlots`. -/
theorem usedSlots_def {M : ℕ} (worker : ℕ → Fin M) (k : ℕ) :
    usedSlots worker k =
      (Finset.Icc 1 k).image (fun i ↦ (prevIter worker i (worker i), worker i)) := by
  unfold usedSlots; rfl

/-- Monotonicity `usedSlots worker j ⊆ usedSlots worker k` for `j ≤ k`. -/
theorem usedSlots_mono {M : ℕ} (worker : ℕ → Fin M) {j k : ℕ} (hjk : j ≤ k) :
    usedSlots worker j ⊆ usedSlots worker k := by
  rw [usedSlots_def, usedSlots_def]
  exact Finset.image_subset_image (Finset.Icc_subset_Icc_right hjk)

/-- Every slot `(p, m) ∈ usedSlots worker k` was dispatched strictly before step `k` (`p < k`). -/
theorem fst_lt_of_mem_usedSlots {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} {pm : ℕ × Fin M}
    (hmem : pm ∈ usedSlots worker k) :
    pm.1 < k := by
  rw [usedSlots_def, Finset.mem_image] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  rw [Finset.mem_Icc] at hi
  exact lt_of_lt_of_le (prevIter_lt worker hi.1 (worker i)) hi.2

/-- No slot `(j, m)` with `j ≥ k` has been used by step `k`. -/
theorem notMem_usedSlots_of_ge {M : ℕ} (worker : ℕ → Fin M) {k j : ℕ} (hkj : k ≤ j) (m : Fin M) :
    (j, m) ∉ usedSlots worker k := by
  intro hmem
  have := fst_lt_of_mem_usedSlots worker hmem
  omega

/-- Key causality property for Lemma 3: at iteration `k`,
for every worker `m ≠ m_k`, worker `m`'s currently in-flight dispatch slot `(prev(k, m), m)` has
**not yet arrived** in `{1, ..., k}`, and therefore `(prev(k, m), m) ∉ usedSlots worker k`. -/
theorem prevIter_notMem_usedSlots_of_ne {M : ℕ} (worker : ℕ → Fin M) {k : ℕ} {m : Fin M}
    (hne : m ≠ worker k) :
    (prevIter worker k m, m) ∉ usedSlots worker k := by
  rw [usedSlots_def, Finset.mem_image]
  rintro ⟨i, hi, hpair⟩
  rw [Finset.mem_Icc] at hi
  injection hpair with hp hw
  subst hw
  rcases hi.2.eq_or_lt with rfl | hilt
  · exact hne rfl
  · have hwi_pos : 1 ≤ i := hi.1
    have hp_lt : prevIter worker i (worker i) < i := prevIter_lt worker hwi_pos (worker i)
    rcases Nat.eq_zero_or_pos (prevIter worker k (worker i)) with hp0 | hp_pos
    · have hnone := (prevIter_eq_zero_iff worker k (worker i)).mp hp0
      exact hnone i hwi_pos hilt rfl
    · obtain ⟨_, _, hnone⟩ :=
        (prevIter_eq_iff_of_pos worker hp_pos).mp rfl
      exact hnone i (by omega) hilt rfl

/-- `asyncSGDIter worker γ gradOracle x₀ k` depends on `gradOracle` solely at slots in
`usedSlots worker k`. -/
theorem asyncSGDIter_congr_usedSlots {M : ℕ} (worker : ℕ → Fin M) (γ : ℕ → ℝ)
    {grad₁ grad₂ : ℕ → Fin M → E → E} (x₀ : E) (k : ℕ)
    (hgrad : ∀ pm ∈ usedSlots worker k, ∀ x, grad₁ pm.1 pm.2 x = grad₂ pm.1 pm.2 x) :
    asyncSGDIter worker γ grad₁ x₀ k = asyncSGDIter worker γ grad₂ x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | t
    · simp
    · rw [asyncSGDIter_succ, asyncSGDIter_succ]
      set m := worker (t + 1)
      set p := prevIter worker (t + 1) m
      have hp_lt : p < t + 1 := prevIter_lt worker (by omega) m
      have heq_t : asyncSGDIter worker γ grad₁ x₀ t = asyncSGDIter worker γ grad₂ x₀ t :=
        ih t (by omega) fun pm hpm ↦ hgrad pm (usedSlots_mono worker (by omega) hpm)
      have heq_p : asyncSGDIter worker γ grad₁ x₀ p = asyncSGDIter worker γ grad₂ x₀ p :=
        ih p hp_lt fun pm hpm ↦ hgrad pm (usedSlots_mono worker hp_lt.le hpm)
      have hmem_pm : (p, m) ∈ usedSlots worker (t + 1) := by
        rw [usedSlots_def]
        exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
      rw [heq_t, heq_p, hgrad (p, m) hmem_pm]

end Iterates

/-! ### 4. Hilbert-space Young and Cauchy–Schwarz finite-sum inequalities -/

section SeminormInequalities

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Cauchy–Schwarz bound for the squared norm of a finite sum of vectors:
`‖∑ i ∈ s, v i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  calc ‖∑ i ∈ s, v i‖ ^ 2
      ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
    _ = (∑ i ∈ s, (1 : ℝ) * ‖v i‖) ^ 2 := by simp
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by simp

end SeminormInequalities

section NormedInequalities

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted Cauchy–Schwarz bound for nonnegative scalars `α i ≥ 0`:
`‖∑ i ∈ s, α i • v i‖ ^ 2 ≤ (∑ i ∈ s, α i) * ∑ i ∈ s, α i * ‖v i‖ ^ 2`. -/
theorem norm_sum_smul_sq_le_sum_mul_sum {ι : Type*} (s : Finset ι) {α : ι → ℝ}
    (hα : ∀ i ∈ s, 0 ≤ α i) (v : ι → E) :
    ‖∑ i ∈ s, α i • v i‖ ^ 2 ≤ (∑ i ∈ s, α i) * ∑ i ∈ s, α i * ‖v i‖ ^ 2 := by
  calc ‖∑ i ∈ s, α i • v i‖ ^ 2
      ≤ (∑ i ∈ s, ‖α i • v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2
    _ = (∑ i ∈ s, Real.sqrt (α i) * (Real.sqrt (α i) * ‖v i‖)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hα i hi), ← mul_assoc, Real.mul_self_sqrt (hα i hi)]
    _ ≤ (∑ i ∈ s, Real.sqrt (α i) ^ 2) * ∑ i ∈ s, (Real.sqrt (α i) * ‖v i‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ i ∈ s, α i) * ∑ i ∈ s, α i * ‖v i‖ ^ 2 := by
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hα i hi)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hα i hi)]

end NormedInequalities

section InnerProductInequalities

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector Young inequality `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_two (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsub : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_sub_sq_real] at *
  linarith

/-- Vector Young inequality for subtraction `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_sub_sq_le_two (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_sq_le_two a (-b)
  simpa [sub_eq_add_neg] using this

/-- Polarization identity `2 * ⟪a, b⟫ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_sq_add_sub (a b : E) :
    2 * ⟪a, b⟫ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

end InnerProductInequalities

end Papers.arxiv_2206_07638
