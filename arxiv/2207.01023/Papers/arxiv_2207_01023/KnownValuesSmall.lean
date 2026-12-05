module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.RowSupportAux

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Known Small-Parameter Values for `arXiv:2207.01023`

Exact formulas for $\mathrm{achr}(K_p \square K_q)$ when $p \in \{2, 3, 4\}$ and $q$ lies in
the corresponding threshold range from Mirko Horňák, *"On the achromatic number of the Cartesian
product of two complete graphs"* (`arXiv:2207.01023`), proved on canonical `SimpleGraph` and
`Finset` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.theorem_known_part1`: for `3 ≤ q`,
  `achrCompleteProd 2 q = q + 1`.
- `Papers.arxiv_2207_01023.theorem_known_part2`: for `4 ≤ q`,
  `achrCompleteProd 3 q = (3 * q) / 2`.
- `Papers.arxiv_2207_01023.theorem_known_part3`: for `25 ≤ q`,
  `achrCompleteProd 4 q = (5 * q) / 3`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Part 1: `theorem_known_part1`.
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Part 2: `theorem_known_part2`.
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Part 3: `theorem_known_part3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Exact Formula for $K_2 \square K_q$ ($q \ge 3$) -/

private theorem theorem_known_part1_upper {q : ℕ} (hq : 3 ≤ q) :
    achrCompleteProd 2 q ≤ q + 1 := by
  set a := achrCompleteProd 2 q
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 2) (q := q) (by omega) (by omega)
  change M ∈ MatClass 2 q (Finset.univ : Finset (Fin a)) at hM
  by_cases hsing : ∃ i : Fin 2, 0 < supportCount M {i}
  · obtain ⟨i, hi⟩ := hsing
    have hle := achrCompleteProd_le_of_supportCount_singleton_pos (by omega) (by omega) hM i hi
    omega
  · push Not at hsing
    have hzero : ∀ i : Fin 2, supportCount M {i} = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hsing i)
    have hempty : supportCount M ∅ = 0 := supportCount_empty (by omega) (by omega) hM
    have hcov : ∀ S : Finset (Fin 2), 0 < supportCount M S →
        ¬ Disjoint ({0} : Finset (Fin 2)) S := by
      intro S hpos hdisj
      have h0 : (0 : Fin 2) ∉ S := Finset.disjoint_singleton_left.mp hdisj
      have hne_empty : S ≠ ∅ := by
        rintro rfl
        omega
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
      have hi1 : i = 1 := by
        fin_cases i
        · exact False.elim (h0 hi)
        · rfl
      have hsub1 : S = {1} := by
        ext x
        fin_cases x
        · simp [h0]
        · simp [hi1 ▸ hi]
      rw [hsub1, hzero 1] at hpos
      omega
    have hle := card_le_card_mul_of_forall_not_disjoint hM ({0} : Finset (Fin 2)) hcov
    rw [Finset.card_singleton, one_mul] at hle
    omega

private def matrixTwo (q : ℕ) (hq : 3 ≤ q) : Fin 2 → Fin q → Fin (q + 1)
  | 0, j => ⟨j.1, by omega⟩
  | 1, j =>
      if j.1 = 0 then ⟨2, by omega⟩
      else if j.1 = 1 then ⟨q, by omega⟩
      else if j.1 = q - 1 then ⟨0, by omega⟩
      else ⟨j.1 + 1, by omega⟩

private lemma matrixTwo_zero {q : ℕ} (hq : 3 ≤ q) (j : Fin q) :
    (matrixTwo q hq 0 j).1 = j.1 :=
  rfl

private lemma matrixTwo_one {q : ℕ} (hq : 3 ≤ q) (j : Fin q) :
    (matrixTwo q hq 1 j).1 =
      if j.1 = 0 then 2
      else if j.1 = 1 then q
      else if j.1 = q - 1 then 0
      else j.1 + 1 := by
  dsimp [matrixTwo]
  split_ifs <;> rfl

private lemma matrixTwo_isProper {q : ℕ} (hq : 3 ≤ q) :
    SimpleGraph.IsProperBoxMatrix (matrixTwo q hq) := by
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
  · have hj1 : j₁.1 < q := j₁.isLt
    have hj2 : j₂.1 < q := j₂.isLt
    fin_cases i
    · have hval : (matrixTwo q hq 0 j₁).1 = (matrixTwo q hq 0 j₂).1 := congrArg Fin.val h
      rw [matrixTwo_zero, matrixTwo_zero] at hval
      exact Fin.ext hval
    · have hval : (matrixTwo q hq 1 j₁).1 = (matrixTwo q hq 1 j₂).1 := congrArg Fin.val h
      rw [matrixTwo_one, matrixTwo_one] at hval
      split_ifs at hval <;> exact Fin.ext (by omega)
  · have hj : j.1 < q := j.isLt
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · have hval : (matrixTwo q hq 0 j).1 = (matrixTwo q hq 1 j).1 := congrArg Fin.val h
      rw [matrixTwo_zero, matrixTwo_one] at hval
      split_ifs at hval <;> omega
    · have hval : (matrixTwo q hq 1 j).1 = (matrixTwo q hq 0 j).1 := congrArg Fin.val h
      rw [matrixTwo_one, matrixTwo_zero] at hval
      split_ifs at hval <;> omega
    · rfl

private lemma matrixTwo_row1_mem {q : ℕ} (hq : 3 ≤ q) (d : Fin (q + 1))
    (hdq : d.1 < q) (hd1 : d.1 ≠ 1) :
    ∃ j : Fin q, matrixTwo q hq 1 j = d := by
  by_cases hd0 : d.1 = 0
  · refine ⟨⟨q - 1, by omega⟩, Fin.ext ?_⟩
    rw [matrixTwo_one]
    dsimp
    split_ifs <;> omega
  · by_cases hd2 : d.1 = 2
    · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
      rw [matrixTwo_one]
      exact hd2.symm
    · refine ⟨⟨d.1 - 1, by omega⟩, Fin.ext ?_⟩
      rw [matrixTwo_one]
      dsimp
      split_ifs <;> omega

private lemma matrixTwo_isComplete {q : ℕ} (hq : 3 ≤ q) :
    SimpleGraph.IsCompleteBoxMatrix (matrixTwo q hq) := by
  have : Nonempty (Fin 2) := ⟨0⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨matrixTwo_isProper hq, fun c₁ c₂ hne ↦ ?_⟩
  by_cases hc1 : c₁.1 < q
  · by_cases hc2 : c₂.1 < q
    · exact Or.inl ⟨0, ⟨c₁.1, hc1⟩, ⟨c₂.1, hc2⟩, Fin.ext rfl, Fin.ext rfl⟩
    · have hc2lt : c₂.1 < q + 1 := c₂.isLt
      have hc2eq : c₂.1 = q := by omega
      by_cases hc1eq : c₁.1 = 1
      · refine Or.inr ⟨⟨1, by omega⟩, 0, 1, Fin.ext ?_, Fin.ext ?_⟩
        · rw [matrixTwo_zero]
          exact hc1eq.symm
        · rw [matrixTwo_one]
          exact hc2eq.symm
      · obtain ⟨j₁, hj₁⟩ := matrixTwo_row1_mem hq c₁ hc1 hc1eq
        refine Or.inl ⟨1, j₁, ⟨1, by omega⟩, hj₁, Fin.ext ?_⟩
        rw [matrixTwo_one]
        exact hc2eq.symm
  · have hc1lt : c₁.1 < q + 1 := c₁.isLt
    have hc1eq : c₁.1 = q := by omega
    have hc2 : c₂.1 < q := by omega
    by_cases hc2eq : c₂.1 = 1
    · refine Or.inr ⟨⟨1, by omega⟩, 1, 0, Fin.ext ?_, Fin.ext ?_⟩
      · rw [matrixTwo_one]
        exact hc1eq.symm
      · rw [matrixTwo_zero]
        exact hc2eq.symm
    · obtain ⟨j₂, hj₂⟩ := matrixTwo_row1_mem hq c₂ hc2 hc2eq
      refine Or.inl ⟨1, ⟨1, by omega⟩, j₂, Fin.ext ?_, hj₂⟩
      rw [matrixTwo_one]
      exact hc1eq.symm

private theorem theorem_known_part1_lower {q : ℕ} (hq : 3 ≤ q) :
    q + 1 ≤ achrCompleteProd 2 q := by
  have hle := le_achrCompleteProd_of_isCompleteBoxMatrix (matrixTwo_isComplete hq)
  simpa [Fintype.card_fin] using hle

/-- For `3 ≤ q`, `achrCompleteProd 2 q = q + 1`. -/
theorem theorem_known_part1 {q : ℕ} (hq : 3 ≤ q) : achrCompleteProd 2 q = q + 1 :=
  le_antisymm (theorem_known_part1_upper hq) (theorem_known_part1_lower hq)

/-! ### 2. Exact Formula for $K_3 \square K_q$ ($q \ge 4$) -/

private theorem theorem_known_part2_upper {q : ℕ} (hq : 4 ≤ q) :
    achrCompleteProd 3 q ≤ (3 * q) / 2 := by
  set a := achrCompleteProd 3 q
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 3) (q := q) (by omega) (by omega)
  change M ∈ MatClass 3 q (Finset.univ : Finset (Fin a)) at hM
  by_cases hsing : ∃ i : Fin 3, 0 < supportCount M {i}
  · obtain ⟨i, hi⟩ := hsing
    have hle := achrCompleteProd_le_of_supportCount_singleton_pos (by omega) (by omega) hM i hi
    omega
  · push Not at hsing
    have hzero : ∀ i : Fin 3, supportCount M {i} = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hsing i)
    have hempty : supportCount M ∅ = 0 := supportCount_empty (by omega) (by omega) hM
    have hterm : ∀ S : Finset (Fin 3),
        2 * supportCount M S ≤ S.card * supportCount M S := by
      intro S
      by_cases hS0 : S.card = 0
      · rw [Finset.card_eq_zero.mp hS0, hempty]
        omega
      · by_cases hS1 : S.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
          rw [hzero i]
          omega
        · have hS2 : 2 ≤ S.card := by omega
          exact Nat.mul_le_mul_right _ hS2
    have hsum :
        2 * a ≤ ∑ S : Finset (Fin 3), S.card * supportCount M S := by
      calc
        2 * a = 2 * ∑ S : Finset (Fin 3), supportCount M S := by rw [sum_supportCount_eq]
        _ = ∑ S : Finset (Fin 3), 2 * supportCount M S := by rw [Finset.mul_sum]
        _ ≤ ∑ S : Finset (Fin 3), S.card * supportCount M S :=
            Finset.sum_le_sum fun S _ ↦ hterm S
    rw [sum_rowSupport_card_eq_mul hM] at hsum
    omega

private def matrixThreeEven (k : ℕ) : Fin 3 → (Fin 2 × Fin k) → (Fin 3 × Fin k)
  | i, (b, x) => (if b = 0 then i + 1 else i + 2, x)

private lemma matrixThreeEven_isRowComplete {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.IsRowCompleteBoxMatrix (matrixThreeEven k) := by
  have : Nonempty (Fin 3) := ⟨0⟩
  have : Nonempty (Fin 2 × Fin k) := ⟨(0, ⟨0, by omega⟩)⟩
  rw [SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨⟨fun i ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h ↦ ?_, fun ⟨b, x⟩ i₁ i₂ h ↦ ?_⟩, ?_⟩
  · have hx : x₁ = x₂ := congrArg Prod.snd h
    have hb : b₁ = b₂ := by
      have hf := congrArg Prod.fst h
      dsimp [matrixThreeEven] at hf
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases i <;> simp_all
    exact Prod.ext hb hx
  · have hf := congrArg Prod.fst h
    dsimp [matrixThreeEven] at hf
    fin_cases b <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ _
    have hrow : ∃ i : Fin 3, (∃ b₁ : Fin 2, (if b₁ = 0 then i + 1 else i + 2) = r₁) ∧
        (∃ b₂ : Fin 2, (if b₂ = 0 then i + 1 else i + 2) = r₂) := by
      fin_cases r₁ <;> fin_cases r₂
      · exact ⟨1, ⟨1, rfl⟩, ⟨1, rfl⟩⟩
      · exact ⟨2, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      · exact ⟨1, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨2, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨0, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      · exact ⟨1, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      · exact ⟨0, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨0, ⟨1, rfl⟩, ⟨1, rfl⟩⟩
    obtain ⟨i, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := hrow
    exact ⟨i, (b₁, x₁), (b₂, x₂), Prod.ext hb₁ rfl, Prod.ext hb₂ rfl⟩

private def matrixThreeFive : Fin 3 → Fin 5 → Fin 7
  | 0, 0 => 6 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 1
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 6 | 2, 3 => 3 | 2, 4 => 5

private lemma matrixThreeFive_isComplete :
    SimpleGraph.IsCompleteBoxMatrix matrixThreeFive := by
  have : Nonempty (Fin 3) := ⟨0⟩
  have : Nonempty (Fin 5) := ⟨0⟩
  rw [SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · fin_cases i <;> intro j₁ j₂ h <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [matrixThreeFive]
  · fin_cases j <;> intro i₁ i₂ h <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [matrixThreeFive]
  · intro c₁ c₂ _
    have hrow : ∀ x y : Fin 7, ∃ i : Fin 3, ∃ j₁ j₂ : Fin 5,
        matrixThreeFive i j₁ = x ∧ matrixThreeFive i j₂ = y := by decide
    exact Or.inl (hrow c₁ c₂)

private theorem theorem_known_part2_lower {q : ℕ} (hq : 4 ≤ q) :
    (3 * q) / 2 ≤ achrCompleteProd 3 q := by
  set k := q / 2
  set r := q % 2
  have hqr : 2 * k + r = q := Nat.div_add_mod q 2
  have hr2 : r < 2 := Nat.mod_lt q (by omega)
  have hk2 : 2 ≤ k := by omega
  by_cases hr0 : r = 0
  · have hqeq : q = 2 * k := by omega
    have hlhs : (3 * q) / 2 = 3 * k := by omega
    rw [hlhs, hqeq]
    have hle := le_achrCompleteProd_of_isCompleteBoxMatrix
      (matrixThreeEven_isRowComplete (k := k) (by omega)).isCompleteBoxMatrix
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  · have hr1 : r = 1 := by omega
    have hqeq : q = 2 * k + 1 := by omega
    have hlhs : (3 * q) / 2 = 3 * k + 1 := by omega
    rw [hlhs, hqeq]
    by_cases hkeq : k = 2
    · rw [hkeq]
      have hle := le_achrCompleteProd_of_isCompleteBoxMatrix matrixThreeFive_isComplete
      simpa [Fintype.card_fin] using hle
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨C, hC, hM⟩ := matStarClass_nonempty_of_isRowCompleteBoxMatrix
        (matrixThreeEven_isRowComplete (k := k) (by omega))
      have hC' : C.card = 3 * k := by simpa [Fintype.card_prod, Fintype.card_fin] using hC
      have hcard_col : Fintype.card (Fin 2 × Fin k) = 2 * k := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [hcard_col] at hM
      have hle := le_achrCompleteProd_add_of_matStarClass (p := 3) (q := 2 * k)
        (by omega) (by omega) hM 1
      rwa [hC'] at hle

/-- For `4 ≤ q`, `achrCompleteProd 3 q = (3 * q) / 2`. -/
theorem theorem_known_part2 {q : ℕ} (hq : 4 ≤ q) : achrCompleteProd 3 q = (3 * q) / 2 :=
  le_antisymm (theorem_known_part2_upper hq) (theorem_known_part2_lower hq)

/-! ### 3. Exact Formula for $K_4 \square K_q$ ($q \ge 25$) -/

private lemma sum_erase_rowCount {p q a : ℕ} {M : Fin p → Fin q → Fin a}
    (hM : M ∈ MatClass p q Finset.univ) (v : Fin p) :
    (p - 1) * q = ∑ S : Finset (Fin p), (S.erase v).card * supportCount M S := by
  have h1 : (p - 1) * q = ∑ _u ∈ Finset.univ.erase v, q := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ _u ∈ Finset.univ.erase v, q =
      ∑ u ∈ Finset.univ.erase v,
        ∑ S : Finset (Fin p), if u ∈ S then supportCount M S else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    exact (sum_supportCount_mem_eq hM u).symm
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.erase v).filter (fun u ↦ u ∈ S) = S.erase v := by
    ext u
    simp [Finset.mem_erase, and_comm]
  rw [hfilt, Finset.sum_const, smul_eq_mul]

private lemma sum_filter_card_two_mem_eq {p q a : ℕ} (M : Fin p → Fin q → Fin a) (v : Fin p) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card = 2 ∧ v ∈ S), supportCount M S =
      ∑ u ∈ Finset.univ.erase v, supportCount M {v, u} := by
  refine Eq.symm (Finset.sum_bij (fun u _ ↦ ({v, u} : Finset (Fin p))) ?_ ?_ ?_ ?_)
  · intro u hu
    have huv : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
      Finset.mem_insert_self v {u}⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hu1v : u₁ ≠ v := (Finset.mem_erase.mp hu₁).1
    have hmem : u₁ ∈ ({v, u₂} : Finset (Fin p)) := by
      rw [← heq]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self u₁))
    rcases Finset.mem_insert.mp hmem with rfl | hmem2
    · exact False.elim (hu1v rfl)
    · exact Finset.mem_singleton.mp hmem2
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hcard, hvS⟩
    have hcard_erase : (S.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hvS, hcard]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hu_mem : u ∈ S.erase v := hu_eq ▸ Finset.mem_singleton_self u
    refine ⟨u, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_mem).1, Finset.mem_univ _⟩, ?_⟩
    have hins : insert v (S.erase v) = S := Finset.insert_erase hvS
    rw [hu_eq] at hins
    exact hins
  · intro _ _
    rfl

private lemma fin4_three_mul_card_le_four_mul {q a : ℕ} {M : Fin 4 → Fin q → Fin a}
    (hM : M ∈ MatClass 4 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 4, supportCount M {i} = 0) :
    3 * a ≤ 4 * q +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), supportCount M S := by
  have hterm : ∀ S : Finset (Fin 4),
      3 * supportCount M S ≤
        S.card * supportCount M S + if S.card = 2 then supportCount M S else 0 := by
    intro S
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, hempty]
      omega
    · by_cases hS1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
        rw [hsing i]
        omega
      · by_cases hS2 : S.card = 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hS2)), hS2]
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hS2 h))]
          have hS3 : 3 ≤ S.card := by omega
          exact Nat.mul_le_mul_right _ hS3
  calc
    3 * a = 3 * ∑ S : Finset (Fin 4), supportCount M S := by rw [sum_supportCount_eq]
    _ = ∑ S : Finset (Fin 4), 3 * supportCount M S := by rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Fin 4),
          (S.card * supportCount M S + if S.card = 2 then supportCount M S else 0) :=
        Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (∑ S : Finset (Fin 4), S.card * supportCount M S) +
          ∑ S : Finset (Fin 4), (if S.card = 2 then supportCount M S else 0) :=
        Finset.sum_add_distrib
    _ = 4 * q +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), supportCount M S := by
        rw [sum_rowSupport_card_eq_mul hM, ← Finset.sum_filter]

private lemma fin4_two_mul_card_le_three_mul_add_deg {q a : ℕ} {M : Fin 4 → Fin q → Fin a}
    (hM : M ∈ MatClass 4 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 4, supportCount M {i} = 0)
    (v : Fin 4) :
    2 * a ≤ 3 * q + ∑ u ∈ Finset.univ.erase v, supportCount M {v, u} := by
  have hterm : ∀ S : Finset (Fin 4),
      2 * supportCount M S ≤
        (S.erase v).card * supportCount M S +
          if S.card = 2 ∧ v ∈ S then supportCount M S else 0 := by
    intro S
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, hempty]
      omega
    · by_cases hS1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
        rw [hsing i]
        omega
      · by_cases hS2 : S.card = 2
        · by_cases hvS : v ∈ S
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hS2, hvS⟩)),
              Finset.card_erase_of_mem hvS, hS2]
            omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hvS h.2)),
              Finset.erase_eq_of_notMem hvS, hS2]
            omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hS2 h.1))]
          have hcard_ge : 2 ≤ (S.erase v).card := by
            by_cases hvS : v ∈ S
            · rw [Finset.card_erase_of_mem hvS]
              omega
            · rw [Finset.erase_eq_of_notMem hvS]
              omega
          have hle := Nat.mul_le_mul_right (supportCount M S) hcard_ge
          omega
  calc
    2 * a = 2 * ∑ S : Finset (Fin 4), supportCount M S := by rw [sum_supportCount_eq]
    _ = ∑ S : Finset (Fin 4), 2 * supportCount M S := by rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Fin 4),
          ((S.erase v).card * supportCount M S +
            if S.card = 2 ∧ v ∈ S then supportCount M S else 0) :=
        Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (∑ S : Finset (Fin 4), (S.erase v).card * supportCount M S) +
          ∑ S : Finset (Fin 4), (if S.card = 2 ∧ v ∈ S then supportCount M S else 0) :=
        Finset.sum_add_distrib
    _ = 3 * q + ∑ u ∈ Finset.univ.erase v, supportCount M {v, u} := by
        have h3 := (sum_erase_rowCount hM v).symm
        norm_num at h3
        rw [h3, ← Finset.sum_filter, sum_filter_card_two_mem_eq]

private lemma fin4_three_mul_card_le_five_mul_add_avoid {q a : ℕ} {M : Fin 4 → Fin q → Fin a}
    (hM : M ∈ MatClass 4 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 4, supportCount M {i} = 0)
    (v : Fin 4) :
    3 * a ≤ 5 * q +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2 ∧ v ∉ S),
        supportCount M S := by
  have h2q :
      2 * q = ∑ S : Finset (Fin 4), if v ∈ S then 2 * supportCount M S else 0 := by
    have hq := sum_supportCount_mem_eq hM v
    calc
      2 * q = 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ v ∈ S),
          supportCount M S := by rw [hq]
      _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ v ∈ S),
            2 * supportCount M S := by rw [Finset.mul_sum]
      _ = ∑ S : Finset (Fin 4), if v ∈ S then 2 * supportCount M S else 0 := by
          rw [Finset.sum_filter]
  have hterm : ∀ S : Finset (Fin 4),
      3 * supportCount M S ≤
        (if v ∈ S then 2 * supportCount M S else 0) +
          (S.erase v).card * supportCount M S +
          (if S.card = 2 ∧ v ∉ S then supportCount M S else 0) := by
    intro S
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, hempty]
      simp
    · by_cases hS1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
        rw [hsing i]
        simp
      · by_cases hvS : v ∈ S
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hvS)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 hvS)),
            Finset.card_erase_of_mem hvS]
          have hcard_pos : 1 ≤ S.card - 1 := by omega
          have hle := Nat.mul_le_mul_right (supportCount M S) hcard_pos
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hvS h)),
            Finset.erase_eq_of_notMem hvS]
          by_cases hS2 : S.card = 2
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hS2, hvS⟩)), hS2]
            omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hS2 h.1))]
            have hS3 : 3 ≤ S.card := by omega
            have hle := Nat.mul_le_mul_right (supportCount M S) hS3
            omega
  have h3 := (sum_erase_rowCount hM v).symm
  norm_num at h3
  calc
    3 * a = 3 * ∑ S : Finset (Fin 4), supportCount M S := by rw [sum_supportCount_eq]
    _ = ∑ S : Finset (Fin 4), 3 * supportCount M S := by rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Fin 4),
          ((if v ∈ S then 2 * supportCount M S else 0) +
            (S.erase v).card * supportCount M S +
            (if S.card = 2 ∧ v ∉ S then supportCount M S else 0)) :=
        Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (∑ S : Finset (Fin 4), if v ∈ S then 2 * supportCount M S else 0) +
          (∑ S : Finset (Fin 4), (S.erase v).card * supportCount M S) +
          ∑ S : Finset (Fin 4), if S.card = 2 ∧ v ∉ S then supportCount M S else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 5 * q +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2 ∧ v ∉ S),
            supportCount M S := by
        rw [← h2q, h3, ← Finset.sum_filter]
        omega

private lemma supportCount_disjoint_pair_zero {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 4 → Fin q → Fin a} (hM : M ∈ MatClass 4 q Finset.univ)
    {A B : Finset (Fin 4)} (hAB : Disjoint A B) (hA2 : A.card = 2) (hB2 : B.card = 2)
    (hA5 : 5 ≤ supportCount M A) :
    supportCount M B = 0 := by
  by_contra hne
  have hBpos : 0 < supportCount M B := Nat.pos_of_ne_zero hne
  have hsub := sum_supportCount_subset_le (p := 4) (q := q) (by omega) hq hM hAB.symm hBpos
  have hmem : A ∈ A.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  have hle : supportCount M A ≤ ∑ S ∈ A.powerset, supportCount M S :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  rw [hB2, hA2] at hsub
  omega

private lemma mem_pairs_fin4 {S : Finset (Fin 4)} (hS : S.card = 2) :
    S = {0, 1} ∨ S = {2, 3} ∨ S = {0, 2} ∨ S = {1, 3} ∨ S = {0, 3} ∨ S = {1, 2} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
  fin_cases u <;> fin_cases v
  · exact False.elim (huv rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (Finset.pair_comm 1 0)
  · exact False.elim (huv rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm 2 0)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm 2 1)))))
  · exact False.elim (huv rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm 3 0)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm 3 1))))
  · exact Or.inr (Or.inl (Finset.pair_comm 3 2))
  · exact False.elim (huv rfl)

private lemma sum_filter_card_two_fin4 (f : Finset (Fin 4) → ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), f S =
      f {0, 1} + f {2, 3} + f {0, 2} + f {1, 3} + f {0, 3} + f {1, 2} := by
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2)) =
      ({({0, 1} : Finset (Fin 4)), {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}} :
        Finset (Finset (Fin 4))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact mem_pairs_fin4
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [hfilt]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma star_contradiction {cd ac bd ad bc : ℕ}
    (hcd : cd = 0)
    (hac_imp : 5 ≤ ac → bd = 0)
    (had_imp : 5 ≤ ad → bc = 0)
    (hbc_imp : 5 ≤ bc → ad = 0)
    (hbd_imp : 5 ≤ bd → ac = 0)
    (hdeg_c : 9 ≤ ac + bc + cd)
    (hdeg_d : 9 ≤ ad + bd + cd)
    (havoid_a : 0 < cd + bd + bc)
    (havoid_b : 0 < cd + ad + ac) : False := by
  by_cases hac : 5 ≤ ac
  · have hbd0 := hac_imp hac
    have had5 : 5 ≤ ad := by omega
    have hbc0 := had_imp had5
    omega
  · have hbc5 : 5 ≤ bc := by omega
    have had0 := hbc_imp hbc5
    have hbd5 : 5 ≤ bd := by omega
    have hac0 := hbd_imp hbd5
    omega

private lemma six_var_contradiction {x01 x23 x02 x13 x03 x12 : ℕ}
    (h01 : 5 ≤ x01 → x23 = 0) (h23 : 5 ≤ x23 → x01 = 0)
    (h02 : 5 ≤ x02 → x13 = 0) (h13 : 5 ≤ x13 → x02 = 0)
    (h03 : 5 ≤ x03 → x12 = 0) (h12 : 5 ≤ x12 → x03 = 0)
    (hd0 : 9 ≤ x01 + x02 + x03) (hd1 : 9 ≤ x01 + x12 + x13)
    (hd2 : 9 ≤ x02 + x12 + x23) (hd3 : 9 ≤ x03 + x13 + x23)
    (ha0 : 0 < x23 + x13 + x12) (ha1 : 0 < x23 + x03 + x02)
    (ha2 : 0 < x01 + x13 + x03) (ha3 : 0 < x01 + x12 + x02)
    (hsum : 25 ≤ x01 + x23 + x02 + x13 + x03 + x12) : False := by
  by_cases hp1 : 9 ≤ x01 + x23
  · by_cases h5 : 5 ≤ x01
    · exact star_contradiction (h01 h5) h02 h03 h12 h13
        (by omega) (by omega) (by omega) (by omega)
    · have h5' : 5 ≤ x23 := by omega
      exact star_contradiction (h23 h5') h02 h12 h03 h13
        (by omega) (by omega) (by omega) (by omega)
  · by_cases hp2 : 9 ≤ x02 + x13
    · by_cases h5 : 5 ≤ x02
      · exact star_contradiction (h02 h5) h01 h03 h12 h23
          (by omega) (by omega) (by omega) (by omega)
      · have h5' : 5 ≤ x13 := by omega
        exact star_contradiction (h13 h5') h01 h12 h03 h23
          (by omega) (by omega) (by omega) (by omega)
    · have hp3 : 9 ≤ x03 + x12 := by omega
      by_cases h5 : 5 ≤ x03
      · exact star_contradiction (h03 h5) h01 h02 h13 h23
          (by omega) (by omega) (by omega) (by omega)
      · have h5' : 5 ≤ x12 := by omega
        exact star_contradiction (h12 h5') h01 h13 h02 h23
          (by omega) (by omega) (by omega) (by omega)

private theorem theorem_known_part3_upper {q : ℕ} (hq : 25 ≤ q) :
    achrCompleteProd 4 q ≤ (5 * q) / 3 := by
  set a := achrCompleteProd 4 q
  by_contra hlt
  have hdiv_lt : (5 * q) / 3 + 1 ≤ a := by omega
  have hmul_le : 3 * ((5 * q) / 3 + 1) ≤ 3 * a := Nat.mul_le_mul_left 3 hdiv_lt
  have hdiv_mod : 3 * ((5 * q) / 3) + (5 * q) % 3 = 5 * q := Nat.div_add_mod (5 * q) 3
  have hmod3 : (5 * q) % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt (5 * q) (by omega))
  have h5q1 : 5 * q + 1 ≤ 3 * a := by omega
  have h4q : 4 + q ≤ a := by omega
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 4) (q := q) (by omega) (by omega)
  change M ∈ MatClass 4 q (Finset.univ : Finset (Fin a)) at hM
  have hempty : supportCount M ∅ = 0 := supportCount_empty (by omega) (by omega) hM
  have hsing : ∀ i : Fin 4, supportCount M {i} = 0 :=
    fun i ↦ supportCount_singleton_eq_zero (by omega) (by omega) h4q hM i
  set x01 := supportCount M {0, 1}
  set x23 := supportCount M {2, 3}
  set x02 := supportCount M {0, 2}
  set x13 := supportCount M {1, 3}
  set x03 := supportCount M {0, 3}
  set x12 := supportCount M {1, 2}
  have h01 : 5 ≤ x01 → x23 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have h23 : 5 ≤ x23 → x01 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have h02 : 5 ≤ x02 → x13 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have h13 : 5 ≤ x13 → x02 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have h03 : 5 ≤ x03 → x12 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have h12 : 5 ≤ x12 → x03 = 0 :=
    supportCount_disjoint_pair_zero (by omega) hM (by decide) (by decide) (by decide)
  have hd_ge : ∀ v : Fin 4, 9 ≤ ∑ u ∈ Finset.univ.erase v, supportCount M {v, u} := by
    intro v
    have hle := fin4_two_mul_card_le_three_mul_add_deg hM hempty hsing v
    omega
  have hd0 : 9 ≤ x01 + x02 + x03 := by
    have h := hd_ge 0
    have he : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  have hd1 : 9 ≤ x01 + x12 + x13 := by
    have h := hd_ge 1
    have he : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.pair_comm (1 : Fin 4) 0] at h
    omega
  have hd2 : 9 ≤ x02 + x12 + x23 := by
    have h := hd_ge 2
    have he : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.pair_comm (2 : Fin 4) 0, Finset.pair_comm (2 : Fin 4) 1] at h
    omega
  have hd3 : 9 ≤ x03 + x13 + x23 := by
    have h := hd_ge 3
    have he : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.pair_comm (3 : Fin 4) 0, Finset.pair_comm (3 : Fin 4) 1,
      Finset.pair_comm (3 : Fin 4) 2] at h
    omega
  have hav_pos : ∀ v : Fin 4,
      ∃ S : Finset (Fin 4), S.card = 2 ∧ v ∉ S ∧ 0 < supportCount M S := by
    intro v
    have hle := fin4_three_mul_card_le_five_mul_add_avoid hM hempty hsing v
    have hpos : 0 < ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2 ∧ v ∉ S),
        supportCount M S := by omega
    obtain ⟨S, hS_mem, hS_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    rcases Finset.mem_filter.mp hS_mem with ⟨_, hcard, hvS⟩
    exact ⟨S, hcard, hvS, Nat.pos_of_ne_zero hS_pos⟩
  have ha0 : 0 < x23 + x13 + x12 := by
    obtain ⟨S, hcard, h0S, hpos⟩ := hav_pos 0
    rcases mem_pairs_fin4 hcard with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (h0S (by decide)) | omega
  have ha1 : 0 < x23 + x03 + x02 := by
    obtain ⟨S, hcard, h1S, hpos⟩ := hav_pos 1
    rcases mem_pairs_fin4 hcard with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (h1S (by decide)) | omega
  have ha2 : 0 < x01 + x13 + x03 := by
    obtain ⟨S, hcard, h2S, hpos⟩ := hav_pos 2
    rcases mem_pairs_fin4 hcard with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (h2S (by decide)) | omega
  have ha3 : 0 < x01 + x12 + x02 := by
    obtain ⟨S, hcard, h3S, hpos⟩ := hav_pos 3
    rcases mem_pairs_fin4 hcard with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (h3S (by decide)) | omega
  have hsum_le := fin4_three_mul_card_le_four_mul hM hempty hsing
  rw [sum_filter_card_two_fin4] at hsum_le
  have hsum25 : 25 ≤ x01 + x23 + x02 + x13 + x03 + x12 := by omega
  exact six_var_contradiction h01 h23 h02 h13 h03 h12 hd0 hd1 hd2 hd3 ha0 ha1 ha2 ha3 hsum25

private def templateFourThree : Fin 4 → Fin 3 → Fin 5
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 0
  | 1, 0 => 4 | 1, 1 => 1 | 1, 2 => 3
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1

private def templateFourFive : Fin 4 → Fin 5 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 6 | 2, 3 => 7 | 2, 4 => 1
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 7

private lemma templateFourThree_isProper :
    SimpleGraph.IsProperBoxMatrix templateFourThree := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> intro j₁ j₂ h <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [templateFourThree]
  · fin_cases j <;> intro i₁ i₂ h <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp_all [templateFourThree]

private lemma templateFourThree_pair (c₁ c₂ : Fin 5) :
    ∃ i : Fin 4, ∃ j₁ j₂ : Fin 3,
      templateFourThree i j₁ = c₁ ∧ templateFourThree i j₂ = c₂ := by
  revert c₁ c₂
  decide

private lemma templateFourFive_isProper :
    SimpleGraph.IsProperBoxMatrix templateFourFive := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> intro j₁ j₂ h <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [templateFourFive]
  · fin_cases j <;> intro i₁ i₂ h <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp_all [templateFourFive]

private lemma templateFourFive_pair (d₁ d₂ : Fin 8) :
    ∃ i : Fin 4, ∃ j₁ j₂ : Fin 5,
      templateFourFive i j₁ = d₁ ∧ templateFourFive i j₂ = d₂ := by
  revert d₁ d₂
  decide

private lemma templateFourThree_fourFive_pair (c : Fin 5) (d : Fin 8) :
    ∃ i : Fin 4, ∃ (j₁ : Fin 3) (j₂ : Fin 5),
      templateFourThree i j₁ = c ∧ templateFourFive i j₂ = d := by
  revert c d
  decide

private def matrixFourMult (k : ℕ) : Fin 4 → (Fin 3 × Fin k) → (Fin 5 × Fin k)
  | i, (j, x) => (templateFourThree i j, x)

private lemma matrixFourMult_isProper (k : ℕ) :
    SimpleGraph.IsProperBoxMatrix (matrixFourMult k) := by
  refine ⟨fun i ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ h ↦ ?_, fun ⟨j, x⟩ i₁ i₂ h ↦ ?_⟩
  · have hx : x₁ = x₂ := congrArg Prod.snd h
    have hj : j₁ = j₂ := templateFourThree_isProper.1 i (congrArg Prod.fst h)
    exact Prod.ext hj hx
  · exact templateFourThree_isProper.2 j (congrArg Prod.fst h)

private lemma matrixFourMult_isRowComplete {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.IsRowCompleteBoxMatrix (matrixFourMult k) := by
  have : Nonempty (Fin 4) := ⟨0⟩
  have : Nonempty (Fin 3 × Fin k) := ⟨(0, ⟨0, by omega⟩)⟩
  rw [SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨matrixFourMult_isProper k, fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ _ ↦ ?_⟩
  obtain ⟨i, j₁, j₂, h₁, h₂⟩ := templateFourThree_pair c₁ c₂
  exact ⟨i, (j₁, x₁), (j₂, x₂), Prod.ext h₁ rfl, Prod.ext h₂ rfl⟩

private def matrixFourRemTwo (k' : ℕ) :
    Fin 4 → (Fin 3 × Fin k') ⊕ Fin 5 → (Fin 5 × Fin k') ⊕ Fin 8 :=
  fun i ↦ Sum.map (matrixFourMult k' i) (templateFourFive i)

private lemma matrixFourRemTwo_isComplete (k' : ℕ) :
    SimpleGraph.IsCompleteBoxMatrix (matrixFourRemTwo k') := by
  have : Nonempty (Fin 4) := ⟨0⟩
  have : Nonempty ((Fin 3 × Fin k') ⊕ Fin 5) := ⟨Sum.inr 0⟩
  rw [SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨?_, ?_⟩
  · refine isProperBoxMatrix_sumElim ?_ ?_ ?_
    · refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
      · exact (matrixFourMult_isProper k').1 i (Sum.inl_injective h)
      · exact (matrixFourMult_isProper k').2 j (Sum.inl_injective h)
    · refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
      · exact templateFourFive_isProper.1 i (Sum.inr_injective h)
      · exact templateFourFive_isProper.2 j (Sum.inr_injective h)
    · intro _ _ _ _ h
      cases h
  · intro z₁ z₂ _
    rcases z₁ with ⟨c₁, x₁⟩ | d₁ <;> rcases z₂ with ⟨c₂, x₂⟩ | d₂
    · obtain ⟨i, j₁, j₂, h₁, h₂⟩ := templateFourThree_pair c₁ c₂
      exact Or.inl ⟨i, Sum.inl (j₁, x₁), Sum.inl (j₂, x₂),
        congrArg Sum.inl (Prod.ext h₁ rfl), congrArg Sum.inl (Prod.ext h₂ rfl)⟩
    · obtain ⟨i, j₁, j₂, h₁, h₂⟩ := templateFourThree_fourFive_pair c₁ d₂
      exact Or.inl ⟨i, Sum.inl (j₁, x₁), Sum.inr j₂,
        congrArg Sum.inl (Prod.ext h₁ rfl), congrArg Sum.inr h₂⟩
    · obtain ⟨i, j₂, j₁, h₂, h₁⟩ := templateFourThree_fourFive_pair c₂ d₁
      exact Or.inl ⟨i, Sum.inr j₁, Sum.inl (j₂, x₂),
        congrArg Sum.inr h₁, congrArg Sum.inl (Prod.ext h₂ rfl)⟩
    · obtain ⟨i, j₁, j₂, h₁, h₂⟩ := templateFourFive_pair d₁ d₂
      exact Or.inl ⟨i, Sum.inr j₁, Sum.inr j₂,
        congrArg Sum.inr h₁, congrArg Sum.inr h₂⟩

private theorem theorem_known_part3_lower {q : ℕ} (hq : 25 ≤ q) :
    (5 * q) / 3 ≤ achrCompleteProd 4 q := by
  set k := q / 3
  set r := q % 3
  have hqr : 3 * k + r = q := Nat.div_add_mod q 3
  have hr3 : r < 3 := Nat.mod_lt q (by omega)
  have hk8 : 8 ≤ k := by omega
  by_cases hr0 : r = 0
  · have hqeq : q = 3 * k := by omega
    have hlhs : (5 * q) / 3 = 5 * k := by omega
    rw [hlhs, hqeq]
    have hle := le_achrCompleteProd_of_isCompleteBoxMatrix
      (matrixFourMult_isRowComplete (k := k) (by omega)).isCompleteBoxMatrix
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  · by_cases hr1 : r = 1
    · have hqeq : q = 3 * k + 1 := by omega
      have hlhs : (5 * q) / 3 = 5 * k + 1 := by omega
      rw [hlhs, hqeq]
      obtain ⟨C, hC, hM⟩ := matStarClass_nonempty_of_isRowCompleteBoxMatrix
        (matrixFourMult_isRowComplete (k := k) (by omega))
      have hC' : C.card = 5 * k := by simpa [Fintype.card_prod, Fintype.card_fin] using hC
      have hcard_col : Fintype.card (Fin 3 × Fin k) = 3 * k := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [hcard_col] at hM
      have hle := le_achrCompleteProd_add_of_matStarClass (p := 4) (q := 3 * k)
        (by omega) (by omega) hM 1
      rwa [hC'] at hle
    · have hr2 : r = 2 := by omega
      have hqeq : q = 3 * (k - 1) + 5 := by omega
      have hlhs : (5 * q) / 3 = 5 * (k - 1) + 8 := by omega
      rw [hlhs, hqeq]
      have hle := le_achrCompleteProd_of_isCompleteBoxMatrix (matrixFourRemTwo_isComplete (k - 1))
      simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hle

/-- For `25 ≤ q`, `achrCompleteProd 4 q = (5 * q) / 3`. -/
theorem theorem_known_part3 {q : ℕ} (hq : 25 ≤ q) : achrCompleteProd 4 q = (5 * q) / 3 :=
  le_antisymm (theorem_known_part3_upper hq) (theorem_known_part3_lower hq)

end Papers.arxiv_2207_01023
