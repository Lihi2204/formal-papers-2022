module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Mirzaee, Hamed Samarghandi, Keith
   Willoughby, "A robust optimization model for green supplier selection and order allocation in
   a closed-loop supply chain considering cap-and-trade mechanism", arXiv:2208.02926,
   https://arxiv.org/abs/2208.02926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.SOS2
public import Papers.arxiv_2208_02926.SupplyChainCore

import Mathlib.Tactic.FinCases

/-!
# Truck-Category Dispatch, Compound Cost Inflation, and Benchmark Data

Formalization under standard Lean axioms of the truck-category breakpoint dispatch constraints,
compound-interest cost inflation laws, and concrete numerical benchmark instance from Mirzaee,
Samarghandi, and Willoughby (`arXiv:2208.02926`), continuing the closed-loop green supply chain
model defined in `Papers/arxiv_2208_02926/SupplyChainCore.lean`.

## Main declarations

- **Truck-category dispatch formulations**: `IsLiteralTruckOne`, `IsLiteralTruckFeasible`,
  `IsLiteralTruckFeasible.two_mul_le`, `anchoredBreakpoints`, `IsAnchoredTruckSlot`,
  `IsAnchoredTruckFeasible`, `isAnchoredTruckSlot_iff_zero_or_sos2`,
  `exists_isAnchoredTruckSlot_iff_mem_Icc`.
- **Compound interest cost inflation**: `IsCostInflated`, `isCostInflated_iff_pow`,
  `basePeriodCostParams`, `operationalPeriodCost_inflated`.
- **Concrete numerical benchmark**: `table2Params`, `isProbWeights_table2Params_Pr`,
  `isCostInflated_table2Params`, `table3Orders`, `table3Orders_nonneg`,
  `table3Orders_load_mem_Icc`, `table3Orders_active_regimes`, `table3Slot`,
  `table3AnchoredState`, `table3AnchoredTruckWitness`.

## Source correspondence

Corresponds to `main.tex` Section 3.2 and Section 4:
- Truck-category breakpoint constraints: Eqs. (27)–(33) (`main.tex:446-452`).
- Compound interest cost inflation constraints: Eqs. (34)–(42) (`main.tex:453-461`).
- Benchmark data and order solution: Table 2 (`main.tex:482-637`) and Table 3
  (`main.tex:642-714`).

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 4. Truck-category breakpoint formulations -/

section TruckDispatch

/-- Literal single-`(j, t, n)` truck-category constraints over `m + 2` categories (`K = m + 2`).
-/
def IsLiteralTruckOne {m : ℕ} (W q : Fin (m + 2) → ℝ) : Prop :=
  (∀ k, Optimization.IsBinary (q k)) ∧ W 0 ≤ q 0 ∧
  (∀ k : Fin (m + 1), W k.succ ≤ q k.succ + q k.castSucc) ∧
  W (Fin.last (m + 1)) ≤ q (Fin.castSucc (Fin.last m)) ∧
  ∑ k, q k = 1 ∧ ∑ k, W k = 1 ∧ (∀ k, 0 ≤ W k ∧ W k ≤ 1)

lemma isLiteralTruckOne_def {m : ℕ} (W q : Fin (m + 2) → ℝ) :
    IsLiteralTruckOne W q = ((∀ k, Optimization.IsBinary (q k)) ∧ W 0 ≤ q 0 ∧
      (∀ k : Fin (m + 1), W k.succ ≤ q k.succ + q k.castSucc) ∧
      W (Fin.last (m + 1)) ≤ q (Fin.castSucc (Fin.last m)) ∧
      ∑ k, q k = 1 ∧ ∑ k, W k = 1 ∧ (∀ k, 0 ≤ W k ∧ W k ≤ 1)) := by rfl

@[grind =] lemma isLiteralTruckOne_iff {m : ℕ} (W q : Fin (m + 2) → ℝ) :
    IsLiteralTruckOne W q ↔ (∀ k, Optimization.IsBinary (q k)) ∧ W 0 ≤ q 0 ∧
      (∀ k : Fin (m + 1), W k.succ ≤ q k.succ + q k.castSucc) ∧
      W (Fin.last (m + 1)) ≤ q (Fin.castSucc (Fin.last m)) ∧
      ∑ k, q k = 1 ∧ ∑ k, W k = 1 ∧ (∀ k, 0 ≤ W k ∧ W k ≤ 1) := Iff.rfl

/-- Literal truck-category feasibility across all suppliers, periods, and both echelons. -/
def IsLiteralTruckFeasible {I J T m S M : ℕ} (P : SupplyChainParams I J T (m + 2) S M)
    (u : DecisionState I J T (m + 2) S) : Prop :=
  (∀ j t, ∑ i, u.x i j t = ∑ k, P.Mload k * ∑ n, u.W j t k n) ∧
  (∀ j t n, IsLiteralTruckOne (fun k ↦ u.W j t k n) (fun k ↦ u.q j t k n))

lemma isLiteralTruckFeasible_def {I J T m S M : ℕ} (P : SupplyChainParams I J T (m + 2) S M)
    (u : DecisionState I J T (m + 2) S) :
    IsLiteralTruckFeasible P u =
      ((∀ j t, ∑ i, u.x i j t = ∑ k, P.Mload k * ∑ n, u.W j t k n) ∧
        (∀ j t n, IsLiteralTruckOne (fun k ↦ u.W j t k n) (fun k ↦ u.q j t k n))) := by rfl

@[grind =] lemma isLiteralTruckFeasible_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsLiteralTruckFeasible P u ↔
      (∀ j t, ∑ i, u.x i j t = ∑ k, P.Mload k * ∑ n, u.W j t k n) ∧
        (∀ j t n, IsLiteralTruckOne (fun k ↦ u.W j t k n) (fun k ↦ u.q j t k n)) := Iff.rfl

/-- Any literally truck-feasible state satisfies `2 * M0 ≤ ∑ i, u.x i j t` whenever every load
breakpoint satisfies `M0 ≤ P.Mload k`. -/
theorem IsLiteralTruckFeasible.two_mul_le {I J T m S M : ℕ}
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsLiteralTruckFeasible P u) {M0 : ℝ} (hM0 : ∀ k, M0 ≤ P.Mload k)
    (j : Fin J) (t : Fin T) :
    2 * M0 ≤ ∑ i, u.x i j t := by
  rw [h.1 j t]
  have hnonneg : ∀ k n, 0 ≤ u.W j t k n := fun k n ↦ ((h.2 j t n).2.2.2.2.2.2 k).1
  have hsumW : ∀ n, ∑ k, u.W j t k n = 1 := fun n ↦ (h.2 j t n).2.2.2.2.2.1
  calc
    2 * M0 = M0 * ∑ k, (u.W j t k 0 + u.W j t k 1) := by
      simp only [Finset.sum_add_distrib, hsumW]; ring
    _ = ∑ k, M0 * ∑ n : Fin 2, u.W j t k n := by
      simp only [Fin.sum_univ_two, Finset.mul_sum]
    _ ≤ ∑ k, P.Mload k * ∑ n : Fin 2, u.W j t k n :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hM0 k) (Finset.sum_nonneg fun n _ ↦ hnonneg k n)

/-- Zero-anchored breakpoint vector `[0, Mload 0, ..., Mload m]` over `m + 2` anchors for `m + 1`
truck categories. -/
def anchoredBreakpoints {m : ℕ} (Mload : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases 0 Mload

lemma anchoredBreakpoints_def {m : ℕ} (Mload : Fin (m + 1) → ℝ) :
    anchoredBreakpoints Mload = Fin.cases 0 Mload := by rfl

@[simp, grind =] lemma anchoredBreakpoints_zero {m : ℕ} (Mload : Fin (m + 1) → ℝ) :
    anchoredBreakpoints Mload 0 = 0 := by rfl

@[simp, grind =] lemma anchoredBreakpoints_succ {m : ℕ} (Mload : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : anchoredBreakpoints Mload k.succ = Mload k := by rfl

@[simp, grind =] lemma anchoredBreakpoints_last {m : ℕ} (Mload : Fin (m + 1) → ℝ) :
    anchoredBreakpoints Mload (Fin.last (m + 1)) = Mload (Fin.last m) := by
  rw [← Fin.succ_last, anchoredBreakpoints_succ]

lemma monotone_anchoredBreakpoints {m : ℕ} {Mload : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ Mload 0) (hm : Monotone Mload) :
    Monotone (anchoredBreakpoints Mload) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact le_rfl
    | succ k =>
      simpa [anchoredBreakpoints_zero, anchoredBreakpoints_succ] using h0.trans (hm (Fin.zero_le k))
  | succ ka =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_pos ka).not_ge
    | succ kb =>
      simpa [anchoredBreakpoints_succ] using hm (Fin.succ_le_succ_iff.mp hab)

lemma anchoredBreakpoints_mem_Icc {m : ℕ} {Mload : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ Mload 0) (hm : Monotone Mload) (d : Fin (m + 2)) :
    anchoredBreakpoints Mload d ∈ Set.Icc (0 : ℝ) (Mload (Fin.last m)) := by
  have hmono := monotone_anchoredBreakpoints h0 hm
  exact ⟨by simpa using hmono (Fin.zero_le d),
    by simpa [anchoredBreakpoints_last] using hmono (Fin.le_last d)⟩

/-- Repaired single-`(j, t)` anchored SOS2 slot allowing either complete inactivity (`W = 0, q = 0`)
or a single active echelon forming a Beale–Tomlin `IsSOS2Pair` over `m + 2` anchors. -/
def IsAnchoredTruckSlot {m : ℕ} (W : Fin (m + 2) → Fin 2 → ℝ) (q : Fin (m + 1) → Fin 2 → ℝ) :
    Prop :=
  (∀ d n, 0 ≤ W d n) ∧ (∀ k n, Optimization.IsBinary (q k n)) ∧ (∑ n, ∑ k, q k n ≤ 1) ∧
  (∀ n, ∑ d, W d n = ∑ k, q k n) ∧ (∀ n, W 0 n ≤ q 0 n) ∧
  (∀ (n : Fin 2) (k : Fin m), W k.succ.castSucc n ≤ q k.castSucc n + q k.succ n) ∧
  (∀ n, W (Fin.last (m + 1)) n ≤ q (Fin.last m) n)

lemma isAnchoredTruckSlot_def {m : ℕ}
    (W : Fin (m + 2) → Fin 2 → ℝ) (q : Fin (m + 1) → Fin 2 → ℝ) :
    IsAnchoredTruckSlot W q =
      ((∀ d n, 0 ≤ W d n) ∧ (∀ k n, Optimization.IsBinary (q k n)) ∧ (∑ n, ∑ k, q k n ≤ 1) ∧
        (∀ n, ∑ d, W d n = ∑ k, q k n) ∧ (∀ n, W 0 n ≤ q 0 n) ∧
        (∀ (n : Fin 2) (k : Fin m), W k.succ.castSucc n ≤ q k.castSucc n + q k.succ n) ∧
        (∀ n, W (Fin.last (m + 1)) n ≤ q (Fin.last m) n)) := by rfl

@[grind =] lemma isAnchoredTruckSlot_iff {m : ℕ}
    (W : Fin (m + 2) → Fin 2 → ℝ) (q : Fin (m + 1) → Fin 2 → ℝ) :
    IsAnchoredTruckSlot W q ↔
      (∀ d n, 0 ≤ W d n) ∧ (∀ k n, Optimization.IsBinary (q k n)) ∧ (∑ n, ∑ k, q k n ≤ 1) ∧
        (∀ n, ∑ d, W d n = ∑ k, q k n) ∧ (∀ n, W 0 n ≤ q 0 n) ∧
        (∀ (n : Fin 2) (k : Fin m), W k.succ.castSucc n ≤ q k.castSucc n + q k.succ n) ∧
        (∀ n, W (Fin.last (m + 1)) n ≤ q (Fin.last m) n) := Iff.rfl

/-- Repaired anchored SOS2 truck-dispatch feasibility across all `(j, t)` pairs. -/
def IsAnchoredTruckFeasible {I J T m S M : ℕ} (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) : Prop :=
  (∀ j t, ∑ i, st.base.x i j t = ∑ d, anchoredBreakpoints P.Mload d * ∑ n, st.Wanchor j t d n) ∧
  (∀ j t, IsAnchoredTruckSlot (st.Wanchor j t) (st.base.q j t))

lemma isAnchoredTruckFeasible_def {I J T m S M : ℕ} (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredTruckFeasible P st =
      ((∀ j t,
          ∑ i, st.base.x i j t = ∑ d, anchoredBreakpoints P.Mload d * ∑ n, st.Wanchor j t d n) ∧
        (∀ j t, IsAnchoredTruckSlot (st.Wanchor j t) (st.base.q j t))) := by rfl

@[grind =]
lemma isAnchoredTruckFeasible_iff {I J T m S M : ℕ} (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredTruckFeasible P st ↔
      (∀ j t,
          ∑ i, st.base.x i j t = ∑ d, anchoredBreakpoints P.Mload d * ∑ n, st.Wanchor j t d n) ∧
        (∀ j t, IsAnchoredTruckSlot (st.Wanchor j t) (st.base.q j t)) := by
  rw [isAnchoredTruckFeasible_def P st]

/-- Structural equivalence between `IsAnchoredTruckSlot` and either total inactivity (`W = 0`,
`q = 0`) or a single active echelon forming `Optimization.IsSOS2Pair` with the opposite echelon
zeroed. -/
theorem isAnchoredTruckSlot_iff_zero_or_sos2 {m : ℕ}
    (W : Fin (m + 2) → Fin 2 → ℝ) (q : Fin (m + 1) → Fin 2 → ℝ) :
    IsAnchoredTruckSlot W q ↔
      (W = 0 ∧ q = 0) ∨
        (∃ n : Fin 2, Optimization.IsSOS2Pair (fun d ↦ W d n) (fun k ↦ q k n) ∧
          ∀ n' : Fin 2, n' ≠ n → (∀ d, W d n' = 0) ∧ (∀ k, q k n' = 0)) := by
  constructor
  · rintro ⟨hWn, hqb, hqsum, hWq, h0, hk, hlast⟩
    by_cases hqzero : ∀ n k, q k n = 0
    · left
      refine ⟨?_, ?_⟩
      · ext d n
        have hsum0 : ∑ d', W d' n = 0 := by
          rw [hWq n]
          exact Finset.sum_eq_zero fun k _ ↦ hqzero n k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun d' _ ↦ hWn d' n)).mp hsum0 d
          (Finset.mem_univ d)
      · ext k n; exact hqzero n k
    · right
      push Not at hqzero
      obtain ⟨n, k0, hk0⟩ := hqzero
      have hq1 : q k0 n = 1 := (hqb k0 n).eq_one_of_ne_zero hk0
      have hSn_ge : 1 ≤ ∑ k, q k n := by
        rw [← hq1]
        exact Finset.single_le_sum (fun k _ ↦ (hqb k n).nonneg) (Finset.mem_univ k0)
      have hSother : ∀ n' : Fin 2, n' ≠ n → ∑ k, q k n' = 0 := by
        intro n' hne
        have hsum_pair : ∑ k, q k n + ∑ k, q k n' ≤ 1 := by
          have h2 : (∑ m : Fin 2, ∑ k, q k m) = ∑ k, q k n + ∑ k, q k n' := by
            fin_cases n <;> fin_cases n' <;> simp_all [Fin.sum_univ_two, add_comm]
          linarith
        have hnonneg' : 0 ≤ ∑ k, q k n' := Finset.sum_nonneg fun k _ ↦ (hqb k n').nonneg
        linarith
      have hSn_eq : ∑ k, q k n = 1 := by
        have hn' : (1 - n) ≠ n := by fin_cases n <;> decide
        have hother0 := hSother (1 - n) hn'
        have h2 : (∑ m : Fin 2, ∑ k, q k m) = ∑ k, q k n + ∑ k, q k (1 - n) := by
          fin_cases n <;> simp [Fin.sum_univ_two, add_comm]
        linarith
      refine ⟨n, ⟨fun d ↦ hWn d n, fun k ↦ hqb k n, ?_, hSn_eq, h0 n, hk n, hlast n⟩, ?_⟩
      · rw [hWq n, hSn_eq]
      · intro n' hne
        have hq0 : ∀ k, q k n' = 0 := fun k ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hqb j n').nonneg)).mp
            (hSother n' hne) k (Finset.mem_univ k)
        have hW0 : ∀ d, W d n' = 0 := by
          have hsumW0 : ∑ d', W d' n' = 0 := by rw [hWq n', hSother n' hne]
          exact fun d ↦
            (Finset.sum_eq_zero_iff_of_nonneg (fun d' _ ↦ hWn d' n')).mp hsumW0 d
              (Finset.mem_univ d)
        exact ⟨hW0, hq0⟩
  · rintro (⟨rfl, rfl⟩ | ⟨n, hsos, hother⟩)
    · refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ Optimization.isBinary_zero, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp
    · have hW0 : ∀ d n', 0 ≤ W d n' := fun d n' ↦ by
        rcases eq_or_ne n' n with rfl | hne
        · exact hsos.lam_nonneg d
        · rw [(hother n' hne).1 d]
      have hqbin : ∀ k n', Optimization.IsBinary (q k n') := fun k n' ↦ by
        rcases eq_or_ne n' n with rfl | hne
        · exact hsos.z_isBinary k
        · rw [(hother n' hne).2 k]; exact Optimization.isBinary_zero
      have hqsum_n' : ∀ n', n' ≠ n → ∑ k, q k n' = 0 := fun n' hne ↦
        Finset.sum_eq_zero fun k _ ↦ (hother n' hne).2 k
      have hWsum_n' : ∀ n', n' ≠ n → ∑ d, W d n' = 0 := fun n' hne ↦
        Finset.sum_eq_zero fun d _ ↦ (hother n' hne).1 d
      refine ⟨hW0, hqbin, ?_, ?_, ?_, ?_, ?_⟩
      · have hsplit : ∑ n', ∑ k, q k n' = ∑ k, q k n + ∑ k, q k (1 - n) := by
          fin_cases n <;> simp [Fin.sum_univ_two, add_comm]
        have hn' : (1 - n) ≠ n := by fin_cases n <;> decide
        rw [hsplit, hsos.sum_z_eq_one, hqsum_n' (1 - n) hn', add_zero]
      · intro n'
        rcases eq_or_ne n' n with rfl | hne
        · rw [hsos.sum_lam_eq_one, hsos.sum_z_eq_one]
        · rw [hWsum_n' n' hne, hqsum_n' n' hne]
      · intro n'
        rcases eq_or_ne n' n with rfl | hne
        · exact hsos.lam_zero_le
        · rw [(hother n' hne).1 0, (hother n' hne).2 0]
      · intro n' k
        rcases eq_or_ne n' n with rfl | hne
        · exact hsos.lam_succ_castSucc_le k
        · rw [(hother n' hne).1 _, (hother n' hne).2 _, (hother n' hne).2 _, add_zero]
      · intro n'
        rcases eq_or_ne n' n with rfl | hne
        · exact hsos.lam_last_le
        · rw [(hother n' hne).1 _, (hother n' hne).2 _]

lemma isAnchoredTruckSlot_zero {m : ℕ} :
    IsAnchoredTruckSlot (0 : Fin (m + 2) → Fin 2 → ℝ) (0 : Fin (m + 1) → Fin 2 → ℝ) :=
  (isAnchoredTruckSlot_iff_zero_or_sos2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)

lemma isAnchoredTruckSlot_single_echelon {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (hsos : Optimization.IsSOS2Pair lam z) (n : Fin 2) :
    IsAnchoredTruckSlot (fun d n' ↦ if n' = n then lam d else 0)
      (fun k n' ↦ if n' = n then z k else 0) := by
  classical
  refine (isAnchoredTruckSlot_iff_zero_or_sos2 _ _).mpr (Or.inr ⟨n, ?_, ?_⟩)
  · simpa using hsos
  · intro n' hne; simp [hne]

private lemma exists_fin_interval_mem :
    ∀ {m : ℕ} {b : Fin (m + 2) → ℝ}, Monotone b → ∀ {Q : ℝ}, b 0 ≤ Q → Q ≤ b (Fin.last (m + 1)) →
      ∃ k : Fin (m + 1), b k.castSucc ≤ Q ∧ Q ≤ b k.succ
  | 0, _, _, _, hlo, hhi => ⟨0, hlo, by simpa [Fin.last] using hhi⟩
  | m + 1, b, hb, Q, hlo, hhi => by
    by_cases htop : b (Fin.last (m + 1)).castSucc ≤ Q
    · exact ⟨Fin.last (m + 1), htop, by simpa [Fin.succ_last] using hhi⟩
    · push Not at htop
      have hb' : Monotone (b ∘ Fin.castSucc) :=
        fun i j hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij)
      obtain ⟨k, hklo, hkhi⟩ :=
        exists_fin_interval_mem hb' (by simpa using hlo) htop.le
      exact ⟨k.castSucc, hklo, by simpa [Fin.castSucc_succ] using hkhi⟩

/-- Exact representability theorem: a load `Q` is representable by an anchored SOS2 truck slot
over nonnegative nondecreasing breakpoints `Mload` if and only if `Q ∈ [0, Mload (Fin.last m)]`.
-/
theorem exists_isAnchoredTruckSlot_iff_mem_Icc {m : ℕ} {Mload : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ Mload 0) (hm : Monotone Mload) (Q : ℝ) :
    (∃ (W : Fin (m + 2) → Fin 2 → ℝ) (q : Fin (m + 1) → Fin 2 → ℝ),
      IsAnchoredTruckSlot W q ∧ Q = ∑ d, anchoredBreakpoints Mload d * ∑ n, W d n) ↔
      Q ∈ Set.Icc (0 : ℝ) (Mload (Fin.last m)) := by
  constructor
  · rintro ⟨W, q, hslot, rfl⟩
    have hmem : ∀ d, anchoredBreakpoints Mload d ∈ Set.Icc (0 : ℝ) (Mload (Fin.last m)) :=
      anchoredBreakpoints_mem_Icc h0 hm
    have hconv : Convex ℝ (Set.Icc (0 : ℝ) (Mload (Fin.last m))) := convex_Icc _ _
    rcases (isAnchoredTruckSlot_iff_zero_or_sos2 W q).mp hslot with
      ⟨rfl, rfl⟩ | ⟨n, hsos, hother⟩
    · simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, Set.mem_Icc]
      exact ⟨le_rfl, h0.trans (hm (Fin.zero_le _))⟩
    · have hsum_eq :
          ∑ d, anchoredBreakpoints Mload d * ∑ n', W d n' =
            Optimization.sos2Interp (anchoredBreakpoints Mload) (fun d ↦ W d n) := by
        rw [Optimization.sos2Interp_def]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hW : ∑ n' : Fin 2, W d n' = W d n := by
          rw [Finset.sum_eq_single n]
          · intro n' _ hne; exact (hother n' hne).1 d
          · intro hmem'; exact absurd (Finset.mem_univ n) hmem'
        rw [hW, smul_eq_mul, mul_comm]
      rw [hsum_eq]
      exact hsos.sos2Interp_mem_of_convex hconv hmem
  · intro ⟨hQ0, hQtop⟩
    classical
    let b := anchoredBreakpoints Mload
    have hb : Monotone b := monotone_anchoredBreakpoints h0 hm
    have hlo : b 0 ≤ Q := by simpa [b, anchoredBreakpoints_zero] using hQ0
    have hhi : Q ≤ b (Fin.last (m + 1)) := by
      simpa [b, anchoredBreakpoints_last] using hQtop
    obtain ⟨k, hklo, hkhi⟩ := exists_fin_interval_mem hb hlo hhi
    let t : ℝ :=
      if b k.castSucc = b k.succ then 0 else (Q - b k.castSucc) / (b k.succ - b k.castSucc)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [t]
      split_ifs with heq
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < b k.succ - b k.castSucc :=
          lt_of_le_of_ne (sub_nonneg.mpr (hb k.castSucc_lt_succ.le))
            (sub_ne_zero.mpr (Ne.symm heq)).symm
        exact ⟨div_nonneg (sub_nonneg.mpr hklo) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hkhi _)⟩
    have hinterp : Optimization.sos2Interp b (Optimization.sos2SegmentWeight k t) = Q := by
      rw [Optimization.sos2Interp_sos2SegmentWeight]
      simp only [smul_eq_mul]
      dsimp [t]
      split_ifs with heq
      · linarith
      · have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        field_simp
        ring
    refine ⟨fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight k t d else 0,
      fun j n ↦ if n = 0 then (Pi.single k 1 : Fin (m + 1) → ℝ) j else 0,
      isAnchoredTruckSlot_single_echelon (Optimization.isSOS2Pair_sos2SegmentWeight k ht) 0, ?_⟩
    rw [← hinterp, Optimization.sos2Interp_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, ↓reduceIte, h10, add_zero, smul_eq_mul]
    exact mul_comm _ (b d)

end TruckDispatch

/-! ### 5. Compound interest cost inflation -/

section CostInflation

/-- Period-to-period compound interest inflation constraints across all nine cost-parameter
families (`C`, `h`, `f`, `G`, `O`, `DC`, `RC`, `DP`, `TC`) with factor `1 + P.ir`. -/
def IsCostInflated {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) : Prop :=
  (∀ s i j (t : Fin T) (ht : t.1 + 1 < T), P.C s i j ⟨t.1 + 1, ht⟩ = P.C s i j t * (1 + P.ir)) ∧
  (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.h i ⟨t.1 + 1, ht⟩ = P.h i t * (1 + P.ir)) ∧
  (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.f i ⟨t.1 + 1, ht⟩ = P.f i t * (1 + P.ir)) ∧
  (∀ i j (t : Fin T) (ht : t.1 + 1 < T), P.G i j ⟨t.1 + 1, ht⟩ = P.G i j t * (1 + P.ir)) ∧
  (∀ i j (t : Fin T) (ht : t.1 + 1 < T), P.O i j ⟨t.1 + 1, ht⟩ = P.O i j t * (1 + P.ir)) ∧
  (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.DC i ⟨t.1 + 1, ht⟩ = P.DC i t * (1 + P.ir)) ∧
  (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.RC i ⟨t.1 + 1, ht⟩ = P.RC i t * (1 + P.ir)) ∧
  (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.DP i ⟨t.1 + 1, ht⟩ = P.DP i t * (1 + P.ir)) ∧
  (∀ j (t : Fin T) (ht : t.1 + 1 < T) k n, P.TC j ⟨t.1 + 1, ht⟩ k n = P.TC j t k n * (1 + P.ir))

lemma isCostInflated_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) :
    IsCostInflated P =
      ((∀ s i j (t : Fin T) (ht : t.1 + 1 < T),
          P.C s i j ⟨t.1 + 1, ht⟩ = P.C s i j t * (1 + P.ir)) ∧
        (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.h i ⟨t.1 + 1, ht⟩ = P.h i t * (1 + P.ir)) ∧
        (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.f i ⟨t.1 + 1, ht⟩ = P.f i t * (1 + P.ir)) ∧
        (∀ i j (t : Fin T) (ht : t.1 + 1 < T), P.G i j ⟨t.1 + 1, ht⟩ = P.G i j t * (1 + P.ir)) ∧
        (∀ i j (t : Fin T) (ht : t.1 + 1 < T), P.O i j ⟨t.1 + 1, ht⟩ = P.O i j t * (1 + P.ir)) ∧
        (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.DC i ⟨t.1 + 1, ht⟩ = P.DC i t * (1 + P.ir)) ∧
        (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.RC i ⟨t.1 + 1, ht⟩ = P.RC i t * (1 + P.ir)) ∧
        (∀ i (t : Fin T) (ht : t.1 + 1 < T), P.DP i ⟨t.1 + 1, ht⟩ = P.DP i t * (1 + P.ir)) ∧
        (∀ j (t : Fin T) (ht : t.1 + 1 < T) k n,
          P.TC j ⟨t.1 + 1, ht⟩ k n = P.TC j t k n * (1 + P.ir))) := by rfl

private lemma fin_step_mul_iff_pow {T : ℕ} [NeZero T] (A : Fin T → ℝ) (r : ℝ) :
    (∀ (t : Fin T) (ht : (t : ℕ) + 1 < T), A ⟨(t : ℕ) + 1, ht⟩ = A t * r) ↔
      ∀ t : Fin T, A t = A 0 * r ^ (t : ℕ) := by
  constructor
  · intro hstep
    have hnat : ∀ (n : ℕ) (hn : n < T), A ⟨n, hn⟩ = A 0 * r ^ n := by
      intro n
      induction n with
      | zero =>
        intro hn; have h0 : (⟨0, hn⟩ : Fin T) = 0 := Fin.ext rfl
        rw [h0, pow_zero, mul_one]
      | succ n ih =>
        intro hn; have hn' : n < T := Nat.lt_of_succ_lt hn
        rw [hstep ⟨n, hn'⟩ hn, ih hn', pow_succ, mul_assoc]
    intro t; exact hnat t.1 t.2
  · intro hpow t ht; rw [hpow ⟨(t : ℕ) + 1, ht⟩, hpow t, pow_succ, mul_assoc]

/-- Closed-form equivalence: `IsCostInflated P` holds if and only if each of the nine cost families
grows geometrically as `(1 + P.ir) ^ (t : ℕ)` from its period-`0` rate. -/
theorem isCostInflated_iff_pow {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) :
    IsCostInflated P ↔
      (∀ s i j (t : Fin T), P.C s i j t = P.C s i j 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i (t : Fin T), P.h i t = P.h i 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i (t : Fin T), P.f i t = P.f i 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i j (t : Fin T), P.G i j t = P.G i j 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i j (t : Fin T), P.O i j t = P.O i j 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i (t : Fin T), P.DC i t = P.DC i 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i (t : Fin T), P.RC i t = P.RC i 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ i (t : Fin T), P.DP i t = P.DP i 0 * (1 + P.ir) ^ (t : ℕ)) ∧
      (∀ j (t : Fin T) k n, P.TC j t k n = P.TC j 0 k n * (1 + P.ir) ^ (t : ℕ)) := by
  rw [isCostInflated_def]
  constructor
  · rintro ⟨hC, hh, hf, hG, hO, hDC, hRC, hDP, hTC⟩
    exact ⟨fun s i j ↦ (fin_step_mul_iff_pow (P.C s i j) (1 + P.ir)).mp (hC s i j),
      fun i ↦ (fin_step_mul_iff_pow (P.h i) (1 + P.ir)).mp (hh i),
      fun i ↦ (fin_step_mul_iff_pow (P.f i) (1 + P.ir)).mp (hf i),
      fun i j ↦ (fin_step_mul_iff_pow (P.G i j) (1 + P.ir)).mp (hG i j),
      fun i j ↦ (fin_step_mul_iff_pow (P.O i j) (1 + P.ir)).mp (hO i j),
      fun i ↦ (fin_step_mul_iff_pow (P.DC i) (1 + P.ir)).mp (hDC i),
      fun i ↦ (fin_step_mul_iff_pow (P.RC i) (1 + P.ir)).mp (hRC i),
      fun i ↦ (fin_step_mul_iff_pow (P.DP i) (1 + P.ir)).mp (hDP i),
      fun j t k n ↦ (fin_step_mul_iff_pow (fun t' ↦ P.TC j t' k n) (1 + P.ir)).mp
        (fun t' ht' ↦ hTC j t' ht' k n) t⟩
  · rintro ⟨hC, hh, hf, hG, hO, hDC, hRC, hDP, hTC⟩
    exact ⟨fun s i j ↦ (fin_step_mul_iff_pow (P.C s i j) (1 + P.ir)).mpr (hC s i j),
      fun i ↦ (fin_step_mul_iff_pow (P.h i) (1 + P.ir)).mpr (hh i),
      fun i ↦ (fin_step_mul_iff_pow (P.f i) (1 + P.ir)).mpr (hf i),
      fun i j ↦ (fin_step_mul_iff_pow (P.G i j) (1 + P.ir)).mpr (hG i j),
      fun i j ↦ (fin_step_mul_iff_pow (P.O i j) (1 + P.ir)).mpr (hO i j),
      fun i ↦ (fin_step_mul_iff_pow (P.DC i) (1 + P.ir)).mpr (hDC i),
      fun i ↦ (fin_step_mul_iff_pow (P.RC i) (1 + P.ir)).mpr (hRC i),
      fun i ↦ (fin_step_mul_iff_pow (P.DP i) (1 + P.ir)).mpr (hDP i),
      fun j t ht k n ↦ (fin_step_mul_iff_pow (fun t' ↦ P.TC j t' k n) (1 + P.ir)).mpr
        (fun t' ↦ hTC j t' k n) t ht⟩

/-- Parameter set with all nine cost-rate tables held constant at their period-`0` values while
preserving all scenario-dependent rates, yields, emissions, and capacities. -/
def basePeriodCostParams {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : SupplyChainParams I J T K S M :=
  { P with
    C := fun s i j _ ↦ P.C s i j 0
    h := fun i _ ↦ P.h i 0
    f := fun i _ ↦ P.f i 0
    G := fun i j _ ↦ P.G i j 0
    O := fun i j _ ↦ P.O i j 0
    DC := fun i _ ↦ P.DC i 0
    RC := fun i _ ↦ P.RC i 0
    DP := fun i _ ↦ P.DP i 0
    TC := fun j _ k n ↦ P.TC j 0 k n }

lemma basePeriodCostParams_def {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) :
    basePeriodCostParams P =
      { P with
        C := fun s i j _ ↦ P.C s i j 0
        h := fun i _ ↦ P.h i 0
        f := fun i _ ↦ P.f i 0
        G := fun i j _ ↦ P.G i j 0
        O := fun i j _ ↦ P.O i j 0
        DC := fun i _ ↦ P.DC i 0
        RC := fun i _ ↦ P.RC i 0
        DP := fun i _ ↦ P.DP i 0
        TC := fun j _ k n ↦ P.TC j 0 k n } := by rfl

@[simp, grind =] lemma basePeriodCostParams_Pr {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).Pr = P.Pr := by rfl
@[simp, grind =] lemma basePeriodCostParams_C {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (s : Fin S) (i : Fin I) (j : Fin J) (t : Fin T) :
    (basePeriodCostParams P).C s i j t = P.C s i j 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_ir {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).ir = P.ir := by rfl
@[simp, grind =] lemma basePeriodCostParams_h {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (t : Fin T) :
    (basePeriodCostParams P).h i t = P.h i 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_f {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (t : Fin T) :
    (basePeriodCostParams P).f i t = P.f i 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_L {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).L = P.L := by rfl
@[simp, grind =] lemma basePeriodCostParams_G {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (j : Fin J) (t : Fin T) :
    (basePeriodCostParams P).G i j t = P.G i j 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_e {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).e = P.e := by rfl
@[simp, grind =] lemma basePeriodCostParams_u {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).u = P.u := by rfl
@[simp, grind =] lemma basePeriodCostParams_p {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).p = P.p := by rfl
@[simp, grind =] lemma basePeriodCostParams_v {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).v = P.v := by rfl
@[simp, grind =] lemma basePeriodCostParams_O {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (j : Fin J) (t : Fin T) :
    (basePeriodCostParams P).O i j t = P.O i j 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_SP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).SP = P.SP := by rfl
@[simp, grind =] lemma basePeriodCostParams_BP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).BP = P.BP := by rfl
@[simp, grind =] lemma basePeriodCostParams_DC {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (t : Fin T) :
    (basePeriodCostParams P).DC i t = P.DC i 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_RC {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (t : Fin T) :
    (basePeriodCostParams P).RC i t = P.RC i 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_DP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (i : Fin I) (t : Fin T) :
    (basePeriodCostParams P).DP i t = P.DP i 0 := by rfl
@[simp, grind =] lemma basePeriodCostParams_TC {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) (j : Fin J) (t : Fin T) (k : Fin K) (n : Fin 2) :
    (basePeriodCostParams P).TC j t k n = P.TC j 0 k n := by rfl
@[simp, grind =] lemma basePeriodCostParams_DE {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).DE = P.DE := by rfl
@[simp, grind =] lemma basePeriodCostParams_d {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).d = P.d := by rfl
@[simp, grind =] lemma basePeriodCostParams_CET {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).CET = P.CET := by rfl
@[simp, grind =] lemma basePeriodCostParams_CEP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).CEP = P.CEP := by rfl
@[simp, grind =] lemma basePeriodCostParams_CER {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).CER = P.CER := by rfl
@[simp, grind =] lemma basePeriodCostParams_EM {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).EM = P.EM := by rfl
@[simp, grind =] lemma basePeriodCostParams_GP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).GP = P.GP := by rfl
@[simp, grind =] lemma basePeriodCostParams_RE {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).RE = P.RE := by rfl
@[simp, grind =] lemma basePeriodCostParams_PT {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).PT = P.PT := by rfl
@[simp, grind =] lemma basePeriodCostParams_CAP {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).CAP = P.CAP := by rfl
@[simp, grind =] lemma basePeriodCostParams_Mload {I J T K S M : ℕ} [NeZero T]
    (P : SupplyChainParams I J T K S M) : (basePeriodCostParams P).Mload = P.Mload := by rfl

/-- Under `IsCostInflated P`, the period-`t` operational cost equals `(1 + P.ir) ^ (t : ℕ)` times
the operational cost of period `t`'s decisions evaluated at period-`0` cost rates. -/
theorem operationalPeriodCost_inflated {I J T K S M : ℕ} [NeZero T]
    {P : SupplyChainParams I J T K S M} (hinf : IsCostInflated P)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    operationalPeriodCost P u t s =
      (1 + P.ir) ^ (t : ℕ) * operationalPeriodCost (basePeriodCostParams P) u t s := by
  obtain ⟨hC, hh, hf, hG, hO, hDC, hRC, hDP, hTC⟩ := (isCostInflated_iff_pow P).mp hinf
  have hCt : ∀ i j, P.C s i j t = P.C s i j 0 * (1 + P.ir) ^ (t : ℕ) := fun i j ↦ hC s i j t
  have hht : ∀ i, P.h i t = P.h i 0 * (1 + P.ir) ^ (t : ℕ) := fun i ↦ hh i t
  have hft : ∀ i, P.f i t = P.f i 0 * (1 + P.ir) ^ (t : ℕ) := fun i ↦ hf i t
  have hGt : ∀ i j, P.G i j t = P.G i j 0 * (1 + P.ir) ^ (t : ℕ) := fun i j ↦ hG i j t
  have hOt : ∀ i j, P.O i j t = P.O i j 0 * (1 + P.ir) ^ (t : ℕ) := fun i j ↦ hO i j t
  have hDCt : ∀ i, P.DC i t = P.DC i 0 * (1 + P.ir) ^ (t : ℕ) := fun i ↦ hDC i t
  have hRCt : ∀ i, P.RC i t = P.RC i 0 * (1 + P.ir) ^ (t : ℕ) := fun i ↦ hRC i t
  have hDPt : ∀ i, P.DP i t = P.DP i 0 * (1 + P.ir) ^ (t : ℕ) := fun i ↦ hDP i t
  have hTCt : ∀ j k n, P.TC j t k n = P.TC j 0 k n * (1 + P.ir) ^ (t : ℕ) :=
    fun j k n ↦ hTC j t k n
  rw [operationalPeriodCost_def, operationalPeriodCost_def]
  simp only [basePeriodCostParams_C, basePeriodCostParams_h, basePeriodCostParams_f,
    basePeriodCostParams_G, basePeriodCostParams_O, basePeriodCostParams_DC,
    basePeriodCostParams_RC, basePeriodCostParams_DP, basePeriodCostParams_TC,
    basePeriodCostParams_L, basePeriodCostParams_e, basePeriodCostParams_u,
    basePeriodCostParams_p, basePeriodCostParams_v]
  simp_rw [hCt, hht, hft, hGt, hOt, hDCt, hRCt, hDPt, hTCt]
  simp only [mul_add, ← mul_assoc, Finset.mul_sum]
  repeat' apply congr_arg₂ (· + ·)
  all_goals
    repeat (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    ring

end CostInflation

/-! ### 6. Numerical benchmark instance and order-allocation witness -/

section Benchmark

/-- Concrete `4 × 5 × 4 × 3 × 3 × 3` parameter instance strictly interior to every uniform
sampling interval in the numerical example, with exact `ir = 0.04` geometric inflation. -/
noncomputable def table2Params : SupplyChainParams 4 5 4 3 3 3 where
  Pr := ![(1 : ℝ) / 5, 3 / 5, 1 / 5]
  C := fun s i j t ↦ (11 + 2 * (s : ℝ) + (i : ℝ) + (j : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ)
  ir := 1 / 25
  h := fun i t ↦ (29 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ)
  f := fun i t ↦ (34 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ)
  L := fun s j _ ↦ 1 + ((s : ℝ) + (j : ℝ)) / 4
  G := fun i j t ↦ (7 + ((i : ℝ) + (j : ℝ)) / 2) * (26 / 25 : ℝ) ^ (t : ℕ)
  e := fun s _ _ ↦ ![(1 : ℝ) / 20, 7 / 100, 9 / 100] s
  u := fun s _ _ ↦ ![(7 : ℝ) / 10, 3 / 4, 4 / 5] s
  p := fun s _ _ ↦ ![(1 : ℝ) / 25, 1 / 20, 3 / 50] s
  v := fun s _ _ ↦ ![(7 : ℝ) / 10, 4 / 5, 17 / 20] s
  O := fun i j t ↦ (6 + ((i : ℝ) + (j : ℝ)) / 2) * (26 / 25 : ℝ) ^ (t : ℕ)
  SP := fun _ ↦ ![(4005 : ℝ), 4010, 4015]
  BP := fun _ ↦ ![(3985 : ℝ), 3990, 3995]
  DC := fun i t ↦ (5 + (i : ℝ) / 3) * (26 / 25 : ℝ) ^ (t : ℕ)
  RC := fun i t ↦ (11 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ)
  DP := fun i t ↦ (7 / 2 + (i : ℝ) / 3) * (26 / 25 : ℝ) ^ (t : ℕ)
  TC := fun _ t k n ↦ ![![(32 : ℝ), 33], ![37, 38], ![45, 46]] k n * (26 / 25 : ℝ) ^ (t : ℕ)
  DE := fun s i _ ↦ ![(3500 : ℝ), 3800, 4100] s + 100 * (i : ℝ)
  d := fun j ↦ 4 + (j : ℝ) / 2
  CET := fun _ _ k _ ↦ ![(33 : ℝ) / 100, 39 / 100, 9 / 20] k
  CEP := fun _ _ _ ↦ 9 / 1000
  CER := fun _ _ ↦ 9 / 1000
  EM := fun _ j _ ↦ 3 + (j : ℝ)
  GP := fun _ j _ ↦ 4 + (j : ℝ)
  RE := fun _ j _ ↦ 8 - (j : ℝ)
  PT := fun _ j _ ↦ 9 - (j : ℝ)
  CAP := fun _ ↦ 185
  Mload := ![(3000 : ℝ), 6000, 14000]

@[simp, grind =] lemma table2Params_Pr : table2Params.Pr = ![(1 : ℝ) / 5, 3 / 5, 1 / 5] := by rfl
@[simp, grind =] lemma table2Params_C (s : Fin 3) (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.C s i j t =
      (11 + 2 * (s : ℝ) + (i : ℝ) + (j : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_ir : table2Params.ir = 1 / 25 := by rfl
@[simp, grind =] lemma table2Params_h (i : Fin 4) (t : Fin 4) :
    table2Params.h i t = (29 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_f (i : Fin 4) (t : Fin 4) :
    table2Params.f i t = (34 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_L (s : Fin 3) (j : Fin 5) (t : Fin 4) :
    table2Params.L s j t = 1 + ((s : ℝ) + (j : ℝ)) / 4 := by rfl
@[simp, grind =] lemma table2Params_G (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.G i j t = (7 + ((i : ℝ) + (j : ℝ)) / 2) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_e (s : Fin 3) (i : Fin 4) (t : Fin 4) :
    table2Params.e s i t = ![(1 : ℝ) / 20, 7 / 100, 9 / 100] s := by rfl
@[simp, grind =] lemma table2Params_u (s : Fin 3) (i : Fin 4) (t : Fin 4) :
    table2Params.u s i t = ![(7 : ℝ) / 10, 3 / 4, 4 / 5] s := by rfl
@[simp, grind =] lemma table2Params_p (s : Fin 3) (i : Fin 4) (t : Fin 4) :
    table2Params.p s i t = ![(1 : ℝ) / 25, 1 / 20, 3 / 50] s := by rfl
@[simp, grind =] lemma table2Params_v (s : Fin 3) (i : Fin 4) (t : Fin 4) :
    table2Params.v s i t = ![(7 : ℝ) / 10, 4 / 5, 17 / 20] s := by rfl
@[simp, grind =] lemma table2Params_O (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.O i j t = (6 + ((i : ℝ) + (j : ℝ)) / 2) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_SP (t : Fin 4) :
    table2Params.SP t = ![(4005 : ℝ), 4010, 4015] := by rfl
@[simp, grind =] lemma table2Params_BP (t : Fin 4) :
    table2Params.BP t = ![(3985 : ℝ), 3990, 3995] := by rfl
@[simp, grind =] lemma table2Params_DC (i : Fin 4) (t : Fin 4) :
    table2Params.DC i t = (5 + (i : ℝ) / 3) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_RC (i : Fin 4) (t : Fin 4) :
    table2Params.RC i t = (11 + (i : ℝ)) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_DP (i : Fin 4) (t : Fin 4) :
    table2Params.DP i t = (7 / 2 + (i : ℝ) / 3) * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_TC (j : Fin 5) (t : Fin 4) (k : Fin 3) (n : Fin 2) :
    table2Params.TC j t k n =
      ![![(32 : ℝ), 33], ![37, 38], ![45, 46]] k n * (26 / 25 : ℝ) ^ (t : ℕ) := by rfl
@[simp, grind =] lemma table2Params_DE (s : Fin 3) (i : Fin 4) (t : Fin 4) :
    table2Params.DE s i t = ![(3500 : ℝ), 3800, 4100] s + 100 * (i : ℝ) := by rfl
@[simp, grind =] lemma table2Params_d (j : Fin 5) :
    table2Params.d j = 4 + (j : ℝ) / 2 := by rfl
@[simp, grind =] lemma table2Params_CET (j : Fin 5) (t : Fin 4) (k : Fin 3) (n : Fin 2) :
    table2Params.CET j t k n = ![(33 : ℝ) / 100, 39 / 100, 9 / 20] k := by rfl
@[simp, grind =] lemma table2Params_CEP (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.CEP i j t = 9 / 1000 := by rfl
@[simp, grind =] lemma table2Params_CER (i : Fin 4) (t : Fin 4) :
    table2Params.CER i t = 9 / 1000 := by rfl
@[simp, grind =] lemma table2Params_EM (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.EM i j t = 3 + (j : ℝ) := by rfl
@[simp, grind =] lemma table2Params_GP (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.GP i j t = 4 + (j : ℝ) := by rfl
@[simp, grind =] lemma table2Params_RE (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.RE i j t = 8 - (j : ℝ) := by rfl
@[simp, grind =] lemma table2Params_PT (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table2Params.PT i j t = 9 - (j : ℝ) := by rfl
@[simp, grind =] lemma table2Params_CAP (t : Fin 4) : table2Params.CAP t = 185 := by rfl
@[simp, grind =] lemma table2Params_Mload :
    table2Params.Mload = ![(3000 : ℝ), 6000, 14000] := by rfl

/-- The scenario probability weights in `table2Params` satisfy `Optimization.IsProbWeights`. -/
theorem isProbWeights_table2Params_Pr : Optimization.IsProbWeights table2Params.Pr :=
  ⟨fun s ↦ by fin_cases s <;> norm_num [table2Params_Pr],
    by simp [table2Params_Pr, Fin.sum_univ_three]; norm_num⟩

/-- The benchmark parameter set `table2Params` satisfies exact geometric cost inflation. -/
theorem isCostInflated_table2Params : IsCostInflated table2Params := by
  rw [isCostInflated_iff_pow]
  have hir : (1 : ℝ) + table2Params.ir = 26 / 25 := by simp [table2Params_ir]; norm_num
  simp only [hir]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro; simp [pow_zero, mul_one])

/-- Exact eighteen nonzero optimal order quantities `x i j t` from the benchmark solution. -/
def table3Orders (i : Fin 4) (j : Fin 5) (t : Fin 4) : ℝ :=
  match i.1, j.1, t.1 with
  | 0, 0, 1 => 2617 | 0, 3, 0 => 1825 | 0, 3, 1 => 2506 | 0, 4, 1 => 1627 | 0, 4, 2 => 4091
  | 1, 0, 0 => 2558 | 1, 0, 1 => 381  | 1, 0, 3 => 3121 | 1, 2, 0 => 126  | 1, 3, 2 => 810
  | 1, 4, 1 => 2340 | 1, 4, 2 => 1908 | 2, 0, 0 => 2962 | 2, 0, 1 => 2756 | 2, 3, 2 => 2813
  | 3, 0, 1 => 2861 | 3, 0, 3 => 2690 | 3, 1, 0 => 3382 | _, _, _ => 0

lemma table3Orders_def (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table3Orders i j t =
      match i.1, j.1, t.1 with
      | 0, 0, 1 => 2617 | 0, 3, 0 => 1825 | 0, 3, 1 => 2506 | 0, 4, 1 => 1627
      | 0, 4, 2 => 4091 | 1, 0, 0 => 2558 | 1, 0, 1 => 381  | 1, 0, 3 => 3121
      | 1, 2, 0 => 126  | 1, 3, 2 => 810  | 1, 4, 1 => 2340 | 1, 4, 2 => 1908
      | 2, 0, 0 => 2962 | 2, 0, 1 => 2756 | 2, 3, 2 => 2813 | 3, 0, 1 => 2861
      | 3, 0, 3 => 2690 | 3, 1, 0 => 3382 | _, _, _ => 0 := by rfl

/-- Every order quantity in the benchmark solution `table3Orders` is nonnegative. -/
theorem table3Orders_nonneg (i : Fin 4) (j : Fin 5) (t : Fin 4) : 0 ≤ table3Orders i j t := by
  fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [table3Orders]

/-- Every supplier-period order total of `table3Orders` lies in `[0, 14000]`. -/
theorem table3Orders_load_mem_Icc (j : Fin 5) (t : Fin 4) :
    (∑ i, table3Orders i j t) ∈ Set.Icc (0 : ℝ) 14000 := by
  fin_cases j <;> fin_cases t <;> simp [Fin.sum_univ_four, table3Orders] <;> norm_num

/-- Exact supplier-period load totals illustrating all four truck regimes: segment 0 (`126`),
segment 1 (`5999`), segment 2 (`8615`), and inactive (`0`). -/
theorem table3Orders_active_regimes :
    (∑ i, table3Orders i 2 0 = 126) ∧ (∑ i, table3Orders i 4 2 = 5999) ∧
    (∑ i, table3Orders i 0 1 = 8615) ∧ (∑ i, table3Orders i 4 0 = 0) :=
  ⟨by norm_num [Fin.sum_univ_four, table3Orders], by norm_num [Fin.sum_univ_four, table3Orders],
   by norm_num [Fin.sum_univ_four, table3Orders], by norm_num [Fin.sum_univ_four, table3Orders]⟩

/-- Explicit SOS2 slot assignment `(Wanchor, q)` on echelon `0` for any load `Q ∈ [0, 14000]`. -/
noncomputable def table3Slot (Q : ℝ) : (Fin 4 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) :=
  if Q ≤ 0 then (0, 0)
  else if Q ≤ 3000 then
    (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 0 (Q / 3000) d else 0,
      fun k n ↦ if n = 0 then (Pi.single 0 1 : Fin 3 → ℝ) k else 0)
  else if Q ≤ 6000 then
    (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 1 ((Q - 3000) / 3000) d else 0,
      fun k n ↦ if n = 0 then (Pi.single 1 1 : Fin 3 → ℝ) k else 0)
  else
    (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 2 ((Q - 6000) / 8000) d else 0,
      fun k n ↦ if n = 0 then (Pi.single 2 1 : Fin 3 → ℝ) k else 0)

lemma table3Slot_def (Q : ℝ) :
    table3Slot Q =
      if Q ≤ 0 then (0, 0)
      else if Q ≤ 3000 then
        (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 0 (Q / 3000) d else 0,
          fun k n ↦ if n = 0 then (Pi.single 0 1 : Fin 3 → ℝ) k else 0)
      else if Q ≤ 6000 then
        (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 1 ((Q - 3000) / 3000) d else 0,
          fun k n ↦ if n = 0 then (Pi.single 1 1 : Fin 3 → ℝ) k else 0)
      else
        (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 2 ((Q - 6000) / 8000) d else 0,
          fun k n ↦ if n = 0 then (Pi.single 2 1 : Fin 3 → ℝ) k else 0) := by rfl

@[simp, grind =] lemma table3Slot_snd_one (Q : ℝ) (k : Fin 3) : (table3Slot Q).2 k 1 = 0 := by
  rw [table3Slot_def]
  split_ifs <;> simp

private lemma table3Seg_ok {Q a b t : ℝ} (k : Fin 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : anchoredBreakpoints table2Params.Mload k.castSucc = a)
    (hb : anchoredBreakpoints table2Params.Mload k.succ = b) (hQ : Q = (1 - t) * a + t * b) :
    IsAnchoredTruckSlot
        (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight k t d else 0)
        (fun j n ↦ if n = 0 then (Pi.single k 1 : Fin 3 → ℝ) j else 0) ∧
      Q = ∑ d, anchoredBreakpoints table2Params.Mload d *
        ∑ n : Fin 2, if n = 0 then Optimization.sos2SegmentWeight k t d else 0 := by
  refine ⟨isAnchoredTruckSlot_single_echelon
      (Optimization.isSOS2Pair_sos2SegmentWeight k ⟨ht0, ht1⟩) 0, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinterp :
      ∑ d, anchoredBreakpoints table2Params.Mload d *
        ∑ n : Fin 2, (if n = 0 then Optimization.sos2SegmentWeight k t d else 0) =
        Optimization.sos2Interp (anchoredBreakpoints table2Params.Mload)
          (Optimization.sos2SegmentWeight k t) := by
    rw [Optimization.sos2Interp_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Fin.sum_univ_two, ↓reduceIte, h10, add_zero, smul_eq_mul]
    exact mul_comm _ _
  rw [hinterp, Optimization.sos2Interp_sos2SegmentWeight, smul_eq_mul, smul_eq_mul, ha, hb]
  exact hQ

/-- Soundness of `table3Slot`: for any load `Q ∈ [0, 14000]`, `table3Slot Q` forms a valid
`IsAnchoredTruckSlot` and exactly interpolates `Q` against `anchoredBreakpoints table2Params.Mload`.
-/
theorem table3Slot_spec {Q : ℝ} (hQ0 : 0 ≤ Q) (hQhi : Q ≤ 14000) :
    IsAnchoredTruckSlot (table3Slot Q).1 (table3Slot Q).2 ∧
      Q = ∑ d, anchoredBreakpoints table2Params.Mload d * ∑ n, (table3Slot Q).1 d n := by
  rw [table3Slot_def]
  split_ifs with h0 h1 h2
  · exact ⟨isAnchoredTruckSlot_zero, by simp; linarith⟩
  · exact table3Seg_ok (a := 0) (b := 3000) 0 (by linarith) (by linarith) rfl rfl (by ring)
  · exact table3Seg_ok (a := 3000) (b := 6000) 1 (by linarith) (by linarith) rfl rfl (by ring)
  · exact table3Seg_ok (a := 6000) (b := 14000) 2 (by linarith) (by linarith) rfl rfl (by ring)

/-- Explicit `AnchoredDecisionState` realizing the Table 3 order allocation `table3Orders` under
the anchored SOS2 truck-dispatch formulation. -/
noncomputable def table3AnchoredState : AnchoredDecisionState 4 5 4 3 3 where
  base :=
    { x := table3Orders
      r := 0, b := 0, alpha := 0, beta := 0
      tau := fun t ↦ maxBuyerPrice table2Params t
      phi := fun t ↦ minSellerPrice table2Params t
      q := fun j t ↦ (table3Slot (∑ i, table3Orders i j t)).2
      W := 0, deltaPos := 0, deltaNeg := 0, theta1 := 0, theta2 := 0 }
  Wanchor := fun j t ↦ (table3Slot (∑ i, table3Orders i j t)).1

@[simp, grind =] lemma table3AnchoredState_base_x :
    table3AnchoredState.base.x = table3Orders := by rfl
@[simp, grind =] lemma table3AnchoredState_base_r : table3AnchoredState.base.r = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_b : table3AnchoredState.base.b = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_alpha :
    table3AnchoredState.base.alpha = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_beta : table3AnchoredState.base.beta = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_tau (t : Fin 4) :
    table3AnchoredState.base.tau t = maxBuyerPrice table2Params t := by rfl
@[simp, grind =] lemma table3AnchoredState_base_phi (t : Fin 4) :
    table3AnchoredState.base.phi t = minSellerPrice table2Params t := by rfl
@[simp, grind =] lemma table3AnchoredState_base_q (j : Fin 5) (t : Fin 4) :
    table3AnchoredState.base.q j t = (table3Slot (∑ i, table3Orders i j t)).2 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_W : table3AnchoredState.base.W = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_deltaPos :
    table3AnchoredState.base.deltaPos = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_deltaNeg :
    table3AnchoredState.base.deltaNeg = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_theta1 :
    table3AnchoredState.base.theta1 = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_base_theta2 :
    table3AnchoredState.base.theta2 = 0 := by rfl
@[simp, grind =] lemma table3AnchoredState_Wanchor (j : Fin 5) (t : Fin 4) :
    table3AnchoredState.Wanchor j t = (table3Slot (∑ i, table3Orders i j t)).1 := by rfl

/-- Concrete truck-dispatch feasibility witness for `table3Orders` under `table2Params`. -/
theorem table3AnchoredTruckWitness :
    ∃ st : AnchoredDecisionState 4 5 4 3 3,
      st.base.x = table3Orders ∧ IsAnchoredTruckFeasible table2Params st :=
  ⟨table3AnchoredState, rfl,
    fun j t ↦
      (table3Slot_spec (table3Orders_load_mem_Icc j t).1 (table3Orders_load_mem_Icc j t).2).2,
    fun j t ↦
      (table3Slot_spec (table3Orders_load_mem_Icc j t).1 (table3Orders_load_mem_Icc j t).2).1⟩

end Benchmark

end Papers.arxiv_2208_02926
