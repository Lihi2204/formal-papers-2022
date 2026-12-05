module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04793.HallTheorem
public import Papers.arxiv_2201_04793.RyserTheorem

/-!
# Specializations and Overflow-Free Reformulations (Remarks 4.1 and 4.2)

Formalizes the two remarks following the proof of Theorem 1.3 in Section 4 of Amin Bahmanian's
"Ryser's Theorem for $\rho$-latin Rectangles" (`arXiv:2201.04793`, 2022-01-13) under standard Lean
axioms:

1. **Remark 4.1(a)**: Setting $s = n$ in Theorem 1.3 forces $P_r = \emptyset$ and the unique
   fitting sequence $(a, b) = (0, 0)$, makes the six row conditions hold trivially, and reduces the
   six repaired column conditions identically to the six Hall conditions of Theorem 3.1.
2. **Remark 4.1(b)**: Setting $k = n$ and $\rho = (n, \dots, n)$ recovers Ryser's classical
   theorem directly via $\Theta = \Gamma$ witnessing `HasAuxSubgraph`.
3. **Remark 4.2**: Restates Theorem 1.3 without the overflow sets $P_r$ and $P_s$, replacing each
   split condition by its truncated-difference counterpart in terms of
   $a_\ell + (\rho_\ell - e_\ell + r \mathbin{\dotdiv} n)$ and
   $b_\ell + (\rho_\ell - e_\ell + s \mathbin{\dotdiv} n)$.

## Main declarations

- `Papers.arxiv_2201_04793.isFitting_fullCols_iff`, `ryserRowCond_fullCols_zero`,
  `ryserColCond1_fullCols_zero_iff`..`ryserColCond6_fullCols_zero_iff`,
  `tfae_hall_of_ryser`: Remark 4.1(a), recovering Theorem 3.1 from Theorem 1.3 at $s = n$.
- `Papers.arxiv_2201_04793.hasAuxSubgraph_self_of_classical_ryser`,
  `classical_ryser_rhoLatin_iff`, `classical_ryser_latinSquare_iff`: Remark 4.1(b), classical
  Ryser's theorem via $\Theta = \Gamma$.
- `Papers.arxiv_2201_04793.RyserRowPosCond1`–`RyserRowPosCond6`, `ryserRowPosCond`,
  `Papers.arxiv_2201_04793.RyserColPosCond1`–`RyserColPosCond6`, `ryserColPosCond`,
  `ryserRowPosCond_iff_ryserRowCond`, `ryserColPosCond_iff_ryserColCond`,
  `canCompleteRhoLatinFin_iff_ryserPos`: Remark 4.2, $P_r, P_s$-free restatement of Theorem 1.3.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 4, Remark 4.1(a) (lines 523–537): `isFitting_fullCols_iff`, `ryserRowCond_fullCols_zero`,
  `ryserColCond1_fullCols_zero_iff`..`ryserColCond6_fullCols_zero_iff`, `tfae_hall_of_ryser`.
- Section 4, Remark 4.1(b) (lines 538–539): `hasAuxSubgraph_self_of_classical_ryser`,
  `classical_ryser_rhoLatin_iff`, `classical_ryser_latinSquare_iff`.
- Section 4, Remark 4.2 (lines 542–561): `RyserRowPosCond1`–`6`, `RyserColPosCond1`–`6`,
  `ryserRowPosCond_iff_ryserRowCond`, `ryserColPosCond_iff_ryserColCond`,
  `canCompleteRhoLatinFin_iff_ryserPos`.

## Formalization Notes

None (uses the repaired third column condition `RyserColCond3` from `RyserTheorem.lean`).
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare
open scoped Graph

/-! ### Remark 4.1(a): Specialization `s = n` Recovers Theorem 3.1 -/

section Remark41a

private lemma sum_rho_sub_symbolOcc_eq_fullCols {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ) = n * (n - r) := by
  have hle : ∀ ℓ : Fin k, symbolOcc L ℓ ≤ ρ ℓ := fun ℓ ↦ hL.symbolOcc_le_rho ℓ
  have hadd :
      (∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ)) + ∑ ℓ : Fin k, symbolOcc L ℓ = ∑ ℓ : Fin k, ρ ℓ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hle ℓ)
  have hocc := sum_symbolOcc_eq_mul L
  simp only [Fintype.card_fin] at hocc
  have hsum := hρ.sum_eq
  have hmul : n * (n - r) + r * n = n ^ 2 := by
    rw [Nat.mul_sub, Nat.mul_comm r n, ← sq]
    exact Nat.sub_add_cancel (by rw [sq]; exact Nat.mul_le_mul_left n hr)
  omega

/-- When `s = n` and `ρ ℓ - symbolOcc L ℓ ≤ n - r` for all `ℓ`, the row overflow set
`overflowSet n r ρ L` is empty. -/
theorem overflowSet_fullCols_row_empty {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k}
    (hbound : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) :
    overflowSet n r ρ L = ∅ := by
  ext ℓ
  simp only [mem_overflowSet_iff, Finset.notMem_empty, iff_false, not_lt]
  exact hbound ℓ

/-- When `s = n`, the column overflow set `overflowSet n n ρ L` consists of all symbols `ℓ` with
`symbolOcc L ℓ < ρ ℓ`. -/
theorem overflowSet_fullCols_col_eq {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    overflowSet n n ρ L = Finset.univ.filter fun ℓ : Fin k ↦ symbolOcc L ℓ < ρ ℓ := by
  ext ℓ
  simp only [mem_overflowSet_iff, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self]
  omega

/-- Remark 4.1(a) (fitting uniqueness at `s = n`): an `r × n` `ρ`-latin rectangle has a fitting
sequence `(a, b)` iff `ρ ℓ - symbolOcc L ℓ ≤ n - r` for all `ℓ` and `a = 0`, `b = 0`. -/
theorem isFitting_fullCols_iff {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L)
    {a b : Fin k → ℕ} :
    IsFitting r n n ρ L a b ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ a = 0 ∧ b = 0 := by
  rw [isFitting_iff_nat hr le_rfl hL]
  have hsum_rem := sum_rho_sub_symbolOcc_eq_fullCols hr hρ hL
  have hself : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + n - n = ρ ℓ - symbolOcc L ℓ := fun _ ↦ by omega
  simp_rw [Nat.sub_self, mul_zero, hself, hsum_rem]
  constructor
  · rintro ⟨ha, hb, _⟩
    have ha0 : ∀ ℓ : Fin k, a ℓ = 0 := fun ℓ ↦
      Finset.sum_eq_zero_iff.mp (by omega : ∑ x : Fin k, a x = 0) ℓ (Finset.mem_univ ℓ)
    have hrem0 : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r - n = 0 := fun ℓ ↦
      Finset.sum_eq_zero_iff.mp (by omega : ∑ x : Fin k, (ρ x - symbolOcc L x + r - n) = 0)
        ℓ (Finset.mem_univ ℓ)
    have hb0 : ∀ ℓ : Fin k, b ℓ = 0 := fun ℓ ↦
      Finset.sum_eq_zero_iff.mp (by omega : ∑ x : Fin k, b x = 0) ℓ (Finset.mem_univ ℓ)
    refine ⟨fun ℓ ↦ by have := hrem0 ℓ; omega, funext ha0, funext hb0⟩
  · rintro ⟨hbound, rfl, rfl⟩
    have hzero : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r - n = 0 := fun ℓ ↦ by
      have := hbound ℓ; omega
    simp_rw [Pi.zero_apply, hzero, Finset.sum_const_zero, add_zero, zero_add]
    exact ⟨trivial, trivial, fun _ ↦ le_rfl⟩

/-- Remark 4.1(a): when `s = n` and `ρ ℓ - symbolOcc L ℓ ≤ n - r` for all `ℓ`, every row
condition `ryserRowCond i r n n ρ L 0` holds trivially. -/
theorem ryserRowCond_fullCols_zero {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L)
    (hbound : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) (i : Fin 6) :
    ryserRowCond i r n n ρ L 0 := by
  have hzero : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r - n = 0 := fun ℓ ↦ by
    have := hbound ℓ; omega
  have hbal : ∑ ℓ : Fin k, (0 : Fin k → ℕ) ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) =
      r * (n - n) := by
    simp [hzero]
  have h0 : RyserRowCond1 r n n ρ L 0 := by
    rw [ryserRowCond1_iff]
    intro I
    simp
  rw [← hasFFactor_ryserRowCap_iff_ryserRowCond hr le_rfl hL hbal i,
    hasFFactor_ryserRowCap_iff_ryserRowCond hr le_rfl hL hbal 0, ryserRowCond_zero]
  exact h0

/-- Remark 4.1(a): at `s = n` with `b = 0`, `RyserColCond1` is equivalent to `HallCond1`. -/
theorem ryserColCond1_fullCols_zero_iff {r n k : ℕ} {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} :
    RyserColCond1 r n n ρ L 0 ↔ HallCond1 r n ρ L := by
  rw [ryserColCond1_iff, hallCond1_iff]
  refine forall_congr' fun J ↦ ?_
  have hsum :
      (∑ ℓ ∈ overflowSet n n ρ L,
        min ((0 : Fin k → ℕ) ℓ + (ρ ℓ - symbolOcc L ℓ) + n - n) (missingColsForSym L J ℓ)) +
      (∑ ℓ ∈ (overflowSet n n ρ L)ᶜ, min ((0 : Fin k → ℕ) ℓ) (missingColsForSym L J ℓ)) =
      ∑ ℓ : Fin k, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L J ℓ) := by
    rw [← Finset.sum_add_sum_compl (overflowSet n n ρ L)]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; simp
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_compl, mem_overflowSet_iff, Nat.sub_self, not_lt, Nat.le_zero] at hℓ
      simp [hℓ]
  rw [hsum]

private lemma sum_inter_overflowSet_fullCols_eq {r n k : ℕ} {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) (K : Finset (Fin k)) :
    ∑ ℓ ∈ K ∩ overflowSet n n ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) =
      ((∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not K (· ∈ overflowSet n n ρ L)]
  have hfilt : K.filter (· ∈ overflowSet n n ρ L) = K ∩ overflowSet n n ρ L := by
    ext ℓ; simp
  have hzero :
      ∑ ℓ ∈ K.filter (· ∉ overflowSet n n ρ L), ((ρ ℓ - symbolOcc L ℓ : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_filter, mem_overflowSet_iff, Nat.sub_self, not_lt, Nat.le_zero] at hℓ
    simp [hℓ.2]
  rw [hfilt, hzero, add_zero]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have := hL.symbolOcc_le_rho ℓ; omega

/-- Remark 4.1(a): at `s = n` with `b = 0`, `RyserColCond2` is equivalent to `HallCond2`. -/
theorem ryserColCond2_fullCols_zero_iff {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    RyserColCond2 r n n ρ L 0 ↔ HallCond2 r n ρ L := by
  rw [ryserColCond2_iff, hallCond2_iff]
  refine forall_congr' fun K ↦ ?_
  have h2 :
      (∑ j : Fin n, (min (n - r) (missingSymsInCol L K j) : ℤ)) -
          (∑ ℓ ∈ K, ((0 : Fin k → ℕ) ℓ : ℤ)) +
          ((K ∩ overflowSet n n ρ L).card : ℤ) * ((n : ℤ) - n) =
        ((∑ j : Fin n, min (n - r) (missingSymsInCol L K j) : ℕ) : ℤ) := by
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero, sub_self, mul_zero,
      add_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_min, Nat.cast_sub hr]
  rw [sum_inter_overflowSet_fullCols_eq hL K, h2]
  exact Nat.cast_le

/-- Remark 4.1(a): at `s = n` with `b = 0`, repaired `RyserColCond3` is equivalent to
`HallCond3`. -/
theorem ryserColCond3_fullCols_zero_iff {r n k : ℕ} {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    RyserColCond3 r n n ρ L 0 ↔ HallCond3 r n ρ L := by
  rw [ryserColCond3_iff, hallCond3_iff]
  refine forall_congr' fun J ↦ ?_
  have hsum :
      (∑ ℓ ∈ overflowSet n n ρ L, ((0 : Fin k → ℕ) ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
      (∑ ℓ ∈ (overflowSet n n ρ L)ᶜ, ((0 : Fin k → ℕ) ℓ - missingColsForSym L Jᶜ ℓ)) =
      ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ) - missingColsForSym L Jᶜ ℓ) := by
    rw [← Finset.sum_add_sum_compl (overflowSet n n ρ L)]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hcomp := missingColsForSym_add_compl hL.isLatinRectangle J ℓ
      simp only [Fintype.card_fin] at hcomp
      have hocc := hL.symbolOcc_le_rho ℓ
      have hocc_n := symbolOcc_le_card_cols hL.isLatinRectangle ℓ
      simp only [Fintype.card_fin] at hocc_n
      simp only [Pi.zero_apply, zero_add]
      omega
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_compl, mem_overflowSet_iff, Nat.sub_self, not_lt, Nat.le_zero] at hℓ
      simp [hℓ]
  rw [hsum]

/-- Remark 4.1(a): at `s = n` with `b = 0`, `RyserColCond4` is equivalent to `HallCond4`. -/
theorem ryserColCond4_fullCols_zero_iff {r n k : ℕ} {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    RyserColCond4 r n n ρ L 0 ↔ HallCond4 r n ρ L := by
  rw [ryserColCond4_iff, hallCond4_iff]
  refine forall_congr' fun K ↦ ?_
  have h2 :
      (∑ j : Fin n, (((n - r) - missingSymsInCol L Kᶜ j : ℕ) : ℤ)) +
          ((K ∩ overflowSet n n ρ L).card : ℤ) * ((n : ℤ) - n) -
          (∑ ℓ ∈ K, ((0 : Fin k → ℕ) ℓ : ℤ)) =
        ((∑ j : Fin n, ((n - r) - missingSymsInCol L Kᶜ j) : ℕ) : ℤ) := by
    simp [Nat.cast_sum]
  rw [sum_inter_overflowSet_fullCols_eq hL K, h2]
  exact Nat.cast_le

/-- Remark 4.1(a): at `s = n` with `b = 0`, `RyserColCond5` is equivalent to `HallCond5`. -/
theorem ryserColCond5_fullCols_zero_iff {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    RyserColCond5 r n n ρ L 0 ↔ HallCond5 r n ρ L := by
  rw [ryserColCond5_iff, hallCond5_iff]
  refine forall_congr' fun J ↦ forall_congr' fun K ↦ ?_
  have hlhs : (J.card : ℤ) * ((n : ℤ) - r) = ((J.card * (n - r) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hr]
  have hrhs :
      (∑ ℓ ∈ K ∩ overflowSet n n ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, ((0 : Fin k → ℕ) ℓ : ℤ)) + (missingSymsCols L J Kᶜ : ℤ) -
          ((K ∩ overflowSet n n ρ L).card : ℤ) * ((n : ℤ) - n) =
        (((∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) + missingColsSyms L J Kᶜ : ℕ) : ℤ) := by
    rw [sum_inter_overflowSet_fullCols_eq hL K, missingColsSyms_eq_missingSymsCols]; simp
  rw [hlhs, hrhs]
  exact Nat.cast_le

/-- Remark 4.1(a): at `s = n` with `b = 0`, `RyserColCond6` is equivalent to `HallCond6`. -/
theorem ryserColCond6_fullCols_zero_iff {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    RyserColCond6 r n n ρ L 0 ↔ HallCond6 r n ρ L := by
  rw [ryserColCond6_iff, hallCond6_iff]
  refine forall_congr' fun J ↦ forall_congr' fun K ↦ ?_
  have hrhs :
      (J.card : ℤ) * ((n : ℤ) - r) + ((K ∩ overflowSet n n ρ L).card : ℤ) * ((n : ℤ) - n) +
          (missingColsSyms L Jᶜ K : ℤ) - (∑ ℓ ∈ K, ((0 : Fin k → ℕ) ℓ : ℤ)) =
        ((J.card * (n - r) + missingSymsCols L Jᶜ K : ℕ) : ℤ) := by
    rw [missingColsSyms_eq_missingSymsCols, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr]; simp
  rw [sum_inter_overflowSet_fullCols_eq hL K, hrhs]
  exact Nat.cast_le

/-- Remark 4.1(a): deducing Theorem 3.1 (`tfae_canCompleteRhoLatinFin_fullCols`) directly from
Theorem 1.3 (`canCompleteRhoLatinFin_iff_ryser`) at `s = n`. -/
theorem tfae_hall_of_ryser {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    List.TFAE
      [CanCompleteRhoLatinFin hr le_rfl ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond1 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond2 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond3 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond4 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond5 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond6 r n ρ L] := by
  have hred : ∀ j : Fin 6, CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ ryserColCond j r n n ρ L 0 := by
    intro j
    rw [canCompleteRhoLatinFin_iff_ryser hr le_rfl hρ hL 0 j]
    constructor
    · rintro ⟨a, b, hfit, _, hcol⟩
      obtain ⟨hbnd, rfl, rfl⟩ := (isFitting_fullCols_iff hr hρ hL).mp hfit
      exact ⟨hbnd, hcol⟩
    · rintro ⟨hbnd, hcol⟩
      exact ⟨0, 0, (isFitting_fullCols_iff hr hρ hL).mpr ⟨hbnd, rfl, rfl⟩,
        ryserRowCond_fullCols_zero hr hL hbnd 0, hcol⟩
  tfae_have 1 ↔ 2 := by
    simpa only [ryserColCond_zero, ryserColCond1_fullCols_zero_iff] using hred 0
  tfae_have 1 ↔ 3 := by
    simpa only [ryserColCond_one, ryserColCond2_fullCols_zero_iff hr hL] using hred 1
  tfae_have 1 ↔ 4 := by
    simpa only [ryserColCond_two, ryserColCond3_fullCols_zero_iff hL] using hred 2
  tfae_have 1 ↔ 5 := by
    simpa only [ryserColCond_three, ryserColCond4_fullCols_zero_iff hL] using hred 3
  tfae_have 1 ↔ 6 := by
    simpa only [ryserColCond_four, ryserColCond5_fullCols_zero_iff hr hL] using hred 4
  tfae_have 1 ↔ 7 := by
    simpa only [ryserColCond_five, ryserColCond6_fullCols_zero_iff hr hL] using hred 5
  tfae_finish

end Remark41a

/-! ### Remark 4.1(b): Classical Ryser's Theorem via `Θ = Γ` -/

section Remark41b

/-- Remark 4.1(b): when `k = n` and `ρ = fun _ ↦ n`, the full auxiliary bipartite graph
`Θ = auxGraph L` directly witnesses `HasAuxSubgraph r s n n (fun _ ↦ n) L` whenever
`r + s ≤ symbolOcc L ℓ + n` for every symbol `ℓ`. -/
theorem hasAuxSubgraph_self_of_classical_ryser {r s n : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {L : Fin r → Fin s → Fin n} (hL : IsLatinRectangle L)
    (hryser : ∀ ℓ : Fin n, r + s ≤ symbolOcc L ℓ + n) :
    HasAuxSubgraph r s n n (fun _ : Fin n ↦ n) L := by
  rw [hasAuxSubgraph_iff]
  refine ⟨auxGraph L, ⟨(le_rfl : auxGraph L ≤ auxGraph L), rfl⟩,
    fun i ↦ auxGraph_degree_inl_inl hL i,
    fun j ↦ auxGraph_degree_inl_inr hL j,
    fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · rw [auxGraph_degree_inr hL ℓ]
    have h1 := symbolOcc_le_card_rows hL ℓ
    have h2 := symbolOcc_le_card_cols hL ℓ
    simp only [Fintype.card_fin] at h1 h2
    have h3 := hryser ℓ
    omega
  · have hrow : ∑ i : Fin r, (auxGraph L).edgeMultiplicity (.inl (.inl i)) (.inr ℓ) =
        r - symbolOcc L ℓ := by
      have h := auxRowGraph_degree_inr hL ℓ
      rw [Graph.degree_ofBiadjMatrix_inr] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr, auxAdj_apply_inl]
    have h1 := symbolOcc_le_card_rows hL ℓ
    simp only [Fintype.card_fin] at h1
    rw [hrow]
    omega
  · have hcol : ∑ j : Fin s, (auxGraph L).edgeMultiplicity (.inl (.inr j)) (.inr ℓ) =
        s - symbolOcc L ℓ := by
      have h := auxColGraph_degree_inr hL ℓ
      rw [Graph.degree_ofBiadjMatrix_inr] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr, auxAdj_apply_inr]
    have h2 := symbolOcc_le_card_cols hL ℓ
    simp only [Fintype.card_fin] at h2
    rw [hcol]
    omega

/-- Remark 4.1(b) (Classical Ryser's theorem via `CanCompleteRhoLatinFin`): an `r × s` Latin
rectangle `L : Fin r → Fin s → Fin n` (with `1 ≤ n`, `r ≤ n`, `s ≤ n`) can be completed to an
`n × n` `(fun _ ↦ n)`-latin square if and only if `r + s ≤ symbolOcc L ℓ + n` for every symbol
`ℓ : Fin n`. -/
theorem classical_ryser_rhoLatin_iff {r s n : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) (hs : s ≤ n)
    {L : Fin r → Fin s → Fin n} (hL : IsLatinRectangle L) :
    CanCompleteRhoLatinFin hr hs (fun _ : Fin n ↦ n) L ↔
      ∀ ℓ : Fin n, r + s ≤ symbolOcc L ℓ + n := by
  have hρ : IsRhoMultiplicity n (fun _ : Fin n ↦ n) := isRhoMultiplicity_const hn
  have hLρ : IsRhoLatinRect (fun _ : Fin n ↦ n) L :=
    ⟨hL, fun ℓ ↦ (symbolOcc_le_card_rows hL ℓ).trans (by simpa using hr)⟩
  constructor
  · intro hcan ℓ
    have h := hcan.ryser_ineq ℓ
    omega
  · intro hryser
    exact (canCompleteRhoLatinFin_iff_hasAuxSubgraph hr hs hρ hLρ).mpr
      (hasAuxSubgraph_self_of_classical_ryser hr hs hL hryser)

/-- Remark 4.1(b) (Classical Ryser's theorem on `IsLatinSquare`): an `r × s` Latin rectangle
`L : Fin r → Fin s → Fin n` (`1 ≤ n`, `r ≤ n`, `s ≤ n`) extends to an `n × n` Latin square
`L' : Fin n → Fin n → Fin n` if and only if `r + s ≤ symbolOcc L ℓ + n` for every `ℓ : Fin n`. -/
theorem classical_ryser_latinSquare_iff {r s n : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) (hs : s ≤ n)
    {L : Fin r → Fin s → Fin n} (hL : IsLatinRectangle L) :
    (∃ L' : Fin n → Fin n → Fin n, IsLatinSquare L' ∧
      ∀ (i : Fin r) (j : Fin s), L' (Fin.castLE hr i) (Fin.castLE hs j) = L i j) ↔
      ∀ ℓ : Fin n, r + s ≤ symbolOcc L ℓ + n := by
  rw [← classical_ryser_rhoLatin_iff hn hr hs hL, canCompleteRhoLatinFin_iff]
  exact exists_congr fun L' ↦ and_congr_left fun _ ↦ isLatinSquare_iff_isRhoLatinSquare_const

end Remark41b

/-! ### Remark 4.2: Overflow-Set-Free Restatement of Theorem 1.3 -/

section Remark42

/-- First `P_r`-free row condition (Remark 4.2, line 554). -/
def RyserRowPosCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin r), I.card * (n - s) ≤
    ∑ ℓ : Fin k, min (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) (missingRowsForSym L I ℓ)

/-- Definitional unfolding of `RyserRowPosCond1`. -/
lemma ryserRowPosCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond1 r s n ρ L a = (∀ I : Finset (Fin r), I.card * (n - s) ≤
      ∑ ℓ : Fin k, min (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) (missingRowsForSym L I ℓ)) := (rfl)

/-- Characterization of `RyserRowPosCond1`. -/
@[simp, grind =]
lemma ryserRowPosCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond1 r s n ρ L a ↔ ∀ I : Finset (Fin r), I.card * (n - s) ≤
      ∑ ℓ : Fin k, min (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) (missingRowsForSym L I ℓ) := Iff.rfl

/-- Second `P_r`-free row condition (Remark 4.2, line 555). -/
def RyserRowPosCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k), ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
    ∑ i : Fin r, min (n - s) (missingSymsInRow L K i)

/-- Definitional unfolding of `RyserRowPosCond2`. -/
lemma ryserRowPosCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond2 r s n ρ L a = (∀ K : Finset (Fin k),
      ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
        ∑ i : Fin r, min (n - s) (missingSymsInRow L K i)) := (rfl)

/-- Characterization of `RyserRowPosCond2`. -/
@[simp, grind =]
lemma ryserRowPosCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond2 r s n ρ L a ↔ ∀ K : Finset (Fin k),
      ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
        ∑ i : Fin r, min (n - s) (missingSymsInRow L K i) := Iff.rfl

/-- Third `P_r`-free row condition (Remark 4.2, line 556). -/
def RyserRowPosCond3 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin r),
    ∑ ℓ : Fin k, ((a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) - missingRowsForSym L Iᶜ ℓ) ≤
      I.card * (n - s)

/-- Definitional unfolding of `RyserRowPosCond3`. -/
lemma ryserRowPosCond3_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond3 r s n ρ L a = (∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) - missingRowsForSym L Iᶜ ℓ) ≤
        I.card * (n - s)) := (rfl)

/-- Characterization of `RyserRowPosCond3`. -/
@[simp, grind =]
lemma ryserRowPosCond3_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond3 r s n ρ L a ↔ ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) - missingRowsForSym L Iᶜ ℓ) ≤
        I.card * (n - s) := Iff.rfl

/-- Fourth `P_r`-free row condition (Remark 4.2, line 557). -/
def RyserRowPosCond4 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ i : Fin r, ((n - s) - missingSymsInRow L Kᶜ i) ≤
      ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))

/-- Definitional unfolding of `RyserRowPosCond4`. -/
lemma ryserRowPosCond4_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond4 r s n ρ L a = (∀ K : Finset (Fin k),
      ∑ i : Fin r, ((n - s) - missingSymsInRow L Kᶜ i) ≤
        ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))) := (rfl)

/-- Characterization of `RyserRowPosCond4`. -/
@[simp, grind =]
lemma ryserRowPosCond4_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond4 r s n ρ L a ↔ ∀ K : Finset (Fin k),
      ∑ i : Fin r, ((n - s) - missingSymsInRow L Kᶜ i) ≤
        ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) := Iff.rfl

/-- Fifth `P_r`-free row condition (Remark 4.2, line 558). -/
def RyserRowPosCond5 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
    I.card * (n - s) ≤
      (∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))) + missingSymsRows L I Kᶜ

/-- Definitional unfolding of `RyserRowPosCond5`. -/
lemma ryserRowPosCond5_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond5 r s n ρ L a =
      (∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
        I.card * (n - s) ≤
          (∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))) + missingSymsRows L I Kᶜ) := (rfl)

/-- Characterization of `RyserRowPosCond5`. -/
@[simp, grind =]
lemma ryserRowPosCond5_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond5 r s n ρ L a ↔
      ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
        I.card * (n - s) ≤
          (∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))) + missingSymsRows L I Kᶜ := Iff.rfl

/-- Sixth `P_r`-free row condition (Remark 4.2, line 559). -/
def RyserRowPosCond6 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
    ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
      I.card * (n - s) + missingRowsSyms L Iᶜ K

/-- Definitional unfolding of `RyserRowPosCond6`. -/
lemma ryserRowPosCond6_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond6 r s n ρ L a =
      (∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
          I.card * (n - s) + missingRowsSyms L Iᶜ K) := (rfl)

/-- Characterization of `RyserRowPosCond6`. -/
@[simp, grind =]
lemma ryserRowPosCond6_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowPosCond6 r s n ρ L a ↔
      ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) ≤
          I.card * (n - s) + missingRowsSyms L Iᶜ K := Iff.rfl

/-- First `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin s), J.card * (n - r) ≤
    ∑ ℓ : Fin k, min (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) (missingColsForSym L J ℓ)

/-- Definitional unfolding of `RyserColPosCond1`. -/
lemma ryserColPosCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond1 r s n ρ L b = (∀ J : Finset (Fin s), J.card * (n - r) ≤
      ∑ ℓ : Fin k, min (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) (missingColsForSym L J ℓ)) := (rfl)

/-- Characterization of `RyserColPosCond1`. -/
@[simp, grind =]
lemma ryserColPosCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond1 r s n ρ L b ↔ ∀ J : Finset (Fin s), J.card * (n - r) ≤
      ∑ ℓ : Fin k, min (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) (missingColsForSym L J ℓ) := Iff.rfl

/-- Second `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k), ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
    ∑ j : Fin s, min (n - r) (missingSymsInCol L K j)

/-- Definitional unfolding of `RyserColPosCond2`. -/
lemma ryserColPosCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond2 r s n ρ L b = (∀ K : Finset (Fin k),
      ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
        ∑ j : Fin s, min (n - r) (missingSymsInCol L K j)) := (rfl)

/-- Characterization of `RyserColPosCond2`. -/
@[simp, grind =]
lemma ryserColPosCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond2 r s n ρ L b ↔ ∀ K : Finset (Fin k),
      ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
        ∑ j : Fin s, min (n - r) (missingSymsInCol L K j) := Iff.rfl

/-- Third `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond3 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin s),
    ∑ ℓ : Fin k, ((b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) - missingColsForSym L Jᶜ ℓ) ≤
      J.card * (n - r)

/-- Definitional unfolding of `RyserColPosCond3`. -/
lemma ryserColPosCond3_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond3 r s n ρ L b = (∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) - missingColsForSym L Jᶜ ℓ) ≤
        J.card * (n - r)) := (rfl)

/-- Characterization of `RyserColPosCond3`. -/
@[simp, grind =]
lemma ryserColPosCond3_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond3 r s n ρ L b ↔ ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) - missingColsForSym L Jᶜ ℓ) ≤
        J.card * (n - r) := Iff.rfl

/-- Fourth `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond4 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ j : Fin s, ((n - r) - missingSymsInCol L Kᶜ j) ≤
      ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))

/-- Definitional unfolding of `RyserColPosCond4`. -/
lemma ryserColPosCond4_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond4 r s n ρ L b = (∀ K : Finset (Fin k),
      ∑ j : Fin s, ((n - r) - missingSymsInCol L Kᶜ j) ≤
        ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))) := (rfl)

/-- Characterization of `RyserColPosCond4`. -/
@[simp, grind =]
lemma ryserColPosCond4_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond4 r s n ρ L b ↔ ∀ K : Finset (Fin k),
      ∑ j : Fin s, ((n - r) - missingSymsInCol L Kᶜ j) ≤
        ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) := Iff.rfl

/-- Fifth `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond5 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
    J.card * (n - r) ≤
      (∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))) + missingSymsCols L J Kᶜ

/-- Definitional unfolding of `RyserColPosCond5`. -/
lemma ryserColPosCond5_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond5 r s n ρ L b =
      (∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
        J.card * (n - r) ≤
          (∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))) + missingSymsCols L J Kᶜ) := (rfl)

/-- Characterization of `RyserColPosCond5`. -/
@[simp, grind =]
lemma ryserColPosCond5_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond5 r s n ρ L b ↔
      ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
        J.card * (n - r) ≤
          (∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))) + missingSymsCols L J Kᶜ := Iff.rfl

/-- Sixth `P_s`-free column condition (Remark 4.2, line 561). -/
def RyserColPosCond6 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
    ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
      J.card * (n - r) + missingColsSyms L Jᶜ K

/-- Definitional unfolding of `RyserColPosCond6`. -/
lemma ryserColPosCond6_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond6 r s n ρ L b =
      (∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
          J.card * (n - r) + missingColsSyms L Jᶜ K) := (rfl)

/-- Characterization of `RyserColPosCond6`. -/
@[simp, grind =]
lemma ryserColPosCond6_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColPosCond6 r s n ρ L b ↔
      ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) ≤
          J.card * (n - r) + missingColsSyms L Jᶜ K := Iff.rfl

/-- Indexed family of the six `P_r`-free row conditions (Remark 4.2). -/
def ryserRowPosCond : Fin 6 → (r s n : ℕ) → {k : ℕ} → (Fin k → ℕ) →
    (Fin r → Fin s → Fin k) → (Fin k → ℕ) → Prop
  | 0 => RyserRowPosCond1
  | 1 => RyserRowPosCond2
  | 2 => RyserRowPosCond3
  | 3 => RyserRowPosCond4
  | 4 => RyserRowPosCond5
  | 5 => RyserRowPosCond6

/-- Evaluation of `ryserRowPosCond` at index `0`. -/
lemma ryserRowPosCond_zero (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 0 r s n ρ L a = RyserRowPosCond1 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowPosCond` at index `1`. -/
lemma ryserRowPosCond_one (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 1 r s n ρ L a = RyserRowPosCond2 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowPosCond` at index `2`. -/
lemma ryserRowPosCond_two (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 2 r s n ρ L a = RyserRowPosCond3 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowPosCond` at index `3`. -/
lemma ryserRowPosCond_three (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 3 r s n ρ L a = RyserRowPosCond4 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowPosCond` at index `4`. -/
lemma ryserRowPosCond_four (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 4 r s n ρ L a = RyserRowPosCond5 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowPosCond` at index `5`. -/
lemma ryserRowPosCond_five (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowPosCond 5 r s n ρ L a = RyserRowPosCond6 r s n ρ L a := (rfl)

/-- Indexed family of the six `P_s`-free column conditions (Remark 4.2). -/
def ryserColPosCond : Fin 6 → (r s n : ℕ) → {k : ℕ} → (Fin k → ℕ) →
    (Fin r → Fin s → Fin k) → (Fin k → ℕ) → Prop
  | 0 => RyserColPosCond1
  | 1 => RyserColPosCond2
  | 2 => RyserColPosCond3
  | 3 => RyserColPosCond4
  | 4 => RyserColPosCond5
  | 5 => RyserColPosCond6

/-- Evaluation of `ryserColPosCond` at index `0`. -/
lemma ryserColPosCond_zero (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 0 r s n ρ L b = RyserColPosCond1 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColPosCond` at index `1`. -/
lemma ryserColPosCond_one (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 1 r s n ρ L b = RyserColPosCond2 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColPosCond` at index `2`. -/
lemma ryserColPosCond_two (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 2 r s n ρ L b = RyserColPosCond3 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColPosCond` at index `3`. -/
lemma ryserColPosCond_three (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 3 r s n ρ L b = RyserColPosCond4 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColPosCond` at index `4`. -/
lemma ryserColPosCond_four (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 4 r s n ρ L b = RyserColPosCond5 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColPosCond` at index `5`. -/
lemma ryserColPosCond_five (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColPosCond 5 r s n ρ L b = RyserColPosCond6 r s n ρ L b := (rfl)

private lemma sum_posPart_subset_int {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ) (K : Finset (Fin k)) :
    ((∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) : ℕ) : ℤ) =
      (∑ ℓ ∈ K, (a ℓ : ℤ)) + (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) -
        ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
  have hcast :
      ((∑ ℓ ∈ K, (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) : ℕ) : ℤ) =
        (∑ ℓ ∈ K, (a ℓ : ℤ)) + ∑ ℓ ∈ K, ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Nat.cast_add]
  have hsplit :
      ∑ ℓ ∈ K, ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) =
        (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) -
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not K (· ∈ overflowSet n r ρ L)]
    have hfilt : K.filter (· ∈ overflowSet n r ρ L) = K ∩ overflowSet n r ρ L := by
      ext ℓ; simp
    have hzero :
        ∑ ℓ ∈ K.filter (· ∉ overflowSet n r ρ L), ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_filter, mem_overflowSet_iff, not_lt] at hℓ
      have hsub : ρ ℓ - symbolOcc L ℓ + r - n = 0 := by omega
      simp [hsub]
    rw [hfilt, hzero, add_zero]
    have hterms :
        ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) =
          ∑ ℓ ∈ K ∩ overflowSet n r ρ L, (((ρ ℓ : ℤ) - symbolOcc L ℓ) - ((n : ℤ) - r)) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_inter, mem_overflowSet_iff] at hℓ
      have hocc := hL.symbolOcc_le_rho ℓ
      omega
    rw [hterms, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hcast, hsplit]
  omega

/-- Remark 4.2: every `P_r`-free row condition `ryserRowPosCond i` is equivalent to
`ryserRowCond i` (for all `i : Fin 6`). -/
theorem ryserRowPosCond_iff_ryserRowCond {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    (a : Fin k → ℕ) (i : Fin 6) :
    ryserRowPosCond i r s n ρ L a ↔ ryserRowCond i r s n ρ L a := by
  fin_cases i
  · change ryserRowPosCond 0 r s n ρ L a ↔ ryserRowCond 0 r s n ρ L a
    rw [ryserRowPosCond_zero, ryserRowCond_zero, ryserRowPosCond1_iff, ryserRowCond1_iff]
    refine forall_congr' fun I ↦ ?_
    have hsum :
        (∑ ℓ : Fin k, min (a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) (missingRowsForSym L I ℓ)) =
          (∑ ℓ ∈ overflowSet n r ρ L,
            min (a ℓ + (ρ ℓ - symbolOcc L ℓ) + r - n) (missingRowsForSym L I ℓ)) +
          ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, min (a ℓ) (missingRowsForSym L I ℓ) := by
      rw [← Finset.sum_add_sum_compl (overflowSet n r ρ L)]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [mem_overflowSet_iff] at hℓ; congr 1; omega
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_compl, mem_overflowSet_iff, not_lt] at hℓ; congr 1; omega
    rw [hsum]
  · change ryserRowPosCond 1 r s n ρ L a ↔ ryserRowCond 1 r s n ρ L a
    rw [ryserRowPosCond_one, ryserRowCond_one, ryserRowPosCond2_iff, ryserRowCond2_iff]
    refine forall_congr' fun K ↦ ?_
    have hmin :
        ((∑ i : Fin r, min (n - s) (missingSymsInRow L K i) : ℕ) : ℤ) =
          ∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_min, Nat.cast_sub hs]
    rw [← Nat.cast_le (α := ℤ), sum_posPart_subset_int hr hL a K, hmin]
    omega
  · change ryserRowPosCond 2 r s n ρ L a ↔ ryserRowCond 2 r s n ρ L a
    rw [ryserRowPosCond_two, ryserRowCond_two, ryserRowPosCond3_iff, ryserRowCond3_iff]
    refine forall_congr' fun I ↦ ?_
    have hsum :
        (∑ ℓ : Fin k, ((a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) - missingRowsForSym L Iᶜ ℓ)) =
          (∑ ℓ ∈ overflowSet n r ρ L, (a ℓ + ρ ℓ + missingRowsForSym L I ℓ - n)) +
          ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, (a ℓ - missingRowsForSym L Iᶜ ℓ) := by
      rw [← Finset.sum_add_sum_compl (overflowSet n r ρ L)]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [mem_overflowSet_iff] at hℓ
        have hcomp := missingRowsForSym_add_compl hL.isLatinRectangle I ℓ
        simp only [Fintype.card_fin] at hcomp
        have hocc := hL.symbolOcc_le_rho ℓ
        have hocc_r := symbolOcc_le_card_rows hL.isLatinRectangle ℓ
        simp only [Fintype.card_fin] at hocc_r
        omega
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_compl, mem_overflowSet_iff, not_lt] at hℓ
        have hzero : ρ ℓ - symbolOcc L ℓ + r - n = 0 := by omega
        simp [hzero]
    rw [hsum]
  · change ryserRowPosCond 3 r s n ρ L a ↔ ryserRowCond 3 r s n ρ L a
    rw [ryserRowPosCond_three, ryserRowCond_three, ryserRowPosCond4_iff, ryserRowCond4_iff]
    refine forall_congr' fun K ↦ ?_
    rw [← Nat.cast_le (α := ℤ), sum_posPart_subset_int hr hL a K, Nat.cast_sum]
    omega
  · change ryserRowPosCond 4 r s n ρ L a ↔ ryserRowCond 4 r s n ρ L a
    rw [ryserRowPosCond_four, ryserRowCond_four, ryserRowPosCond5_iff, ryserRowCond5_iff]
    refine forall_congr' fun I ↦ forall_congr' fun K ↦ ?_
    rw [← Nat.cast_le (α := ℤ), Nat.cast_mul, Nat.cast_sub hs, Nat.cast_add,
      sum_posPart_subset_int hr hL a K]
    omega
  · change ryserRowPosCond 5 r s n ρ L a ↔ ryserRowCond 5 r s n ρ L a
    rw [ryserRowPosCond_five, ryserRowCond_five, ryserRowPosCond6_iff, ryserRowCond6_iff]
    refine forall_congr' fun I ↦ forall_congr' fun K ↦ ?_
    rw [← Nat.cast_le (α := ℤ), Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs,
      sum_posPart_subset_int hr hL a K]
    omega

private lemma symbolOcc_transpose_eq {r s k : ℕ} (L : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    symbolOcc (fun j i ↦ L i j) ℓ = symbolOcc L ℓ := by
  rw [symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ hp ↦ Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1)
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2⟩, rfl⟩)

/-- Remark 4.2: every `P_s`-free column condition `ryserColPosCond j` is equivalent to
`ryserColCond j` (for all `j : Fin 6`). -/
theorem ryserColPosCond_iff_ryserColCond {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    (b : Fin k → ℕ) (j : Fin 6) :
    ryserColPosCond j r s n ρ L b ↔ ryserColCond j r s n ρ L b := by
  let Lt : Fin s → Fin r → Fin k := fun j' i' ↦ L i' j'
  have hocc : ∀ ℓ : Fin k, symbolOcc Lt ℓ = symbolOcc L ℓ := fun ℓ ↦ symbolOcc_transpose_eq L ℓ
  have hLT : IsRhoLatinRect ρ Lt :=
    isRhoLatinRect_iff.mpr ⟨⟨hL.isLatinRectangle.2, hL.isLatinRectangle.1⟩,
      fun ℓ ↦ by rw [hocc ℓ]; exact hL.symbolOcc_le_rho ℓ⟩
  have hov : overflowSet n s ρ Lt = overflowSet n s ρ L := by
    ext ℓ; simp [mem_overflowSet_iff, hocc]
  have h := ryserRowPosCond_iff_ryserRowCond hs hr hLT b j
  fin_cases j
  · change ryserColPosCond 0 r s n ρ L b ↔ ryserColCond 0 r s n ρ L b
    change ryserRowPosCond 0 s r n ρ Lt b ↔ ryserRowCond 0 s r n ρ Lt b at h
    rw [ryserColPosCond_zero, ryserColCond_zero, ryserColPosCond1_def, ryserColCond1_def]
    rw [ryserRowPosCond_zero, ryserRowCond_zero, ryserRowPosCond1_def, ryserRowCond1_def] at h
    simp only [hocc, hov] at h; exact h
  · change ryserColPosCond 1 r s n ρ L b ↔ ryserColCond 1 r s n ρ L b
    change ryserRowPosCond 1 s r n ρ Lt b ↔ ryserRowCond 1 s r n ρ Lt b at h
    rw [ryserColPosCond_one, ryserColCond_one, ryserColPosCond2_def, ryserColCond2_def]
    rw [ryserRowPosCond_one, ryserRowCond_one, ryserRowPosCond2_def, ryserRowCond2_def] at h
    simp only [hocc, hov] at h; exact h
  · change ryserColPosCond 2 r s n ρ L b ↔ ryserColCond 2 r s n ρ L b
    change ryserRowPosCond 2 s r n ρ Lt b ↔ ryserRowCond 2 s r n ρ Lt b at h
    rw [ryserColPosCond_two, ryserColCond_two, ryserColPosCond3_def, ryserColCond3_def]
    rw [ryserRowPosCond_two, ryserRowCond_two, ryserRowPosCond3_def, ryserRowCond3_def] at h
    simp only [hocc, hov] at h; exact h
  · change ryserColPosCond 3 r s n ρ L b ↔ ryserColCond 3 r s n ρ L b
    change ryserRowPosCond 3 s r n ρ Lt b ↔ ryserRowCond 3 s r n ρ Lt b at h
    rw [ryserColPosCond_three, ryserColCond_three, ryserColPosCond4_def, ryserColCond4_def]
    rw [ryserRowPosCond_three, ryserRowCond_three, ryserRowPosCond4_def, ryserRowCond4_def] at h
    simp only [hocc, hov] at h; exact h
  · change ryserColPosCond 4 r s n ρ L b ↔ ryserColCond 4 r s n ρ L b
    change ryserRowPosCond 4 s r n ρ Lt b ↔ ryserRowCond 4 s r n ρ Lt b at h
    rw [ryserColPosCond_four, ryserColCond_four, ryserColPosCond5_def, ryserColCond5_def]
    rw [ryserRowPosCond_four, ryserRowCond_four, ryserRowPosCond5_def, ryserRowCond5_def] at h
    simp only [hocc, hov] at h; exact h
  · change ryserColPosCond 5 r s n ρ L b ↔ ryserColCond 5 r s n ρ L b
    change ryserRowPosCond 5 s r n ρ Lt b ↔ ryserRowCond 5 s r n ρ Lt b at h
    rw [ryserColPosCond_five, ryserColCond_five, ryserColPosCond6_def, ryserColCond6_def]
    rw [ryserRowPosCond_five, ryserRowCond_five, ryserRowPosCond6_def, ryserRowCond6_def] at h
    simp only [hocc, hov] at h; exact h

/-- Remark 4.2 (Overflow-set-free restatement of Theorem 1.3): an `r × s` `ρ`-latin rectangle `L`
can be completed to an `n × n` `ρ`-latin square if and only if there exist `a, b : Fin k → ℕ`
satisfying the `P_r, P_s`-free fitting conditions together with `ryserRowPosCond i` and
`ryserColPosCond j` for any `i, j : Fin 6`. -/
theorem canCompleteRhoLatinFin_iff_ryserPos {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} (hρ : IsRhoMultiplicity n ρ)
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (i j : Fin 6) :
    CanCompleteRhoLatinFin hr hs ρ L ↔
      ∃ a b : Fin k → ℕ,
        (∑ ℓ : Fin k, a ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) = r * (n - s)) ∧
        (∑ ℓ : Fin k, b ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + s - n) = s * (n - r)) ∧
        (∀ ℓ : Fin k,
          a ℓ + b ℓ + (ρ ℓ - symbolOcc L ℓ + r - n) + (ρ ℓ - symbolOcc L ℓ + s - n) ≤
            ρ ℓ - symbolOcc L ℓ) ∧
        ryserRowPosCond i r s n ρ L a ∧ ryserColPosCond j r s n ρ L b := by
  rw [canCompleteRhoLatinFin_iff_ryser hr hs hρ hL i j]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [isFitting_iff_nat hr hs hL, ← ryserRowPosCond_iff_ryserRowCond hr hs hL a i,
    ← ryserColPosCond_iff_ryserColCond hr hs hL b j]
  tauto

end Remark42

end Papers.arxiv_2201_04793
