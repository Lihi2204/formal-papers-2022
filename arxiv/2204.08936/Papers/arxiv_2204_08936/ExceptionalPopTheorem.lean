module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.ExceptionalPopRecurrences

/-!
# Enumeration of the Exceptional Length-5 Complete Bipartite POPs

Main theorem and initial enumeration values for permutations avoiding the two exceptional complete
bipartite partially ordered patterns of length `5` — `({1, 4}, {2, 3, 5})` (`exceptionalPop14`)
and `({2, 5}, {1, 3, 4})` (`exceptionalPop25`) — from Section 2 (Theorem 2.4,
) of Sergey Kitaev and Artem Pyatkin, *On permutations avoiding partially
ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `exceptionalRecB`, `exceptionalRecB_eq_exceptionalCombB`: recursive sequence `b(n)` and proof
  that it equals `exceptionalCombB n`.
- `avoidCount_exceptionalPop14`, `avoidCount_exceptionalPop25`: piecewise recurrence for `n ≥ 5`
  and factorial values for `n ≤ 4`.
- `exceptionalRecB_init`, `avoidCount_exceptionalPop14_init`, `avoidCount_exceptionalPop25_init`,
  `witness_exceptionalPop14_and_25`: initial enumeration values
  `1, 1, 2, 6, 24, 108, 504, 2364, 11052, 51456` for `n = 0 .. 9` and non-degenerate witness.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2204.08936`), lines 274–303 and
393–409 (Theorem 2.4, , , ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section MainTheoremAndInitialCounts

/-- Self-contained auxiliary sequence `b(n)` in the recurrence for `exceptionalPop14`:
`b(0) = 0`, `b(1) = 0`, `b(2) = 1`, and
`b(n) = a(n - 2) + b(n - 1) + 2 * ∑ i ∈ Finset.Icc 2 (n - 2), b(i)` for `n ≥ 3`. -/
noncomputable def exceptionalRecB : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | m + 3 => exceptionalPop14.avoidCount (m + 1) + exceptionalRecB (m + 2) +
      2 * ∑ i ∈ (Finset.Icc 2 (m + 1)).attach, exceptionalRecB i.1
termination_by n => n
decreasing_by
  all_goals simp_wf
  · have := (Finset.mem_Icc.mp i.2).2; omega

/-- `exceptionalRecB 0 = 0`. -/
@[simp] theorem exceptionalRecB_zero : exceptionalRecB 0 = 0 := by rw [exceptionalRecB]

/-- `exceptionalRecB 1 = 0`. -/
@[simp] theorem exceptionalRecB_one : exceptionalRecB 1 = 0 := by rw [exceptionalRecB]

/-- `exceptionalRecB 2 = 1`. -/
@[simp] theorem exceptionalRecB_two : exceptionalRecB 2 = 1 := by rw [exceptionalRecB]

/-- Recurrence equation for `exceptionalRecB` when `n ≥ 3`. -/
theorem exceptionalRecB_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    exceptionalRecB n = exceptionalPop14.avoidCount (n - 2) + exceptionalRecB (n - 1) +
      2 * ∑ i ∈ Finset.Icc 2 (n - 2), exceptionalRecB i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hm; subst hm
  rw [exceptionalRecB]; simp only [Finset.sum_attach]; rfl

/-- Piecewise definitional characterization of `exceptionalRecB`. -/
theorem exceptionalRecB_def (n : ℕ) :
    exceptionalRecB n = if n ≤ 1 then 0 else if n = 2 then 1
      else exceptionalPop14.avoidCount (n - 2) + exceptionalRecB (n - 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n - 2), exceptionalRecB i := by
  match n with
  | 0 | 1 | 2 => simp
  | m + 3 => split_ifs <;> [omega; omega; exact exceptionalRecB_of_ge_three (by omega)]

/-- The recursively defined sequence `exceptionalRecB` equals the combinatorial sub-count
`exceptionalCombB` for every `n : ℕ`. -/
theorem exceptionalRecB_eq_exceptionalCombB (n : ℕ) :
    exceptionalRecB n = exceptionalCombB n := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  match k with
  | 0 | 1 => simp
  | 2 => rw [exceptionalRecB_two, exceptionalCombB_of_lt_five (by omega) (by omega)]; rfl
  | m + 3 =>
    rw [exceptionalRecB_of_ge_three (by omega), exceptionalCombB_rec (by omega),
      ih (m + 3 - 1) (by omega)]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ ih i (by have := (Finset.mem_Icc.mp hi).2; omega)

/-- Growth bound `12 * a(n - 2) ≤ 7 * a(n - 1)` for `n ≥ 3`, ensuring natural subtraction in the
main recurrence does not truncate. -/
theorem twelve_mul_avoidCount_le_seven_mul {n : ℕ} (hn : 3 ≤ n) :
    12 * exceptionalPop14.avoidCount (n - 2) ≤ 7 * exceptionalPop14.avoidCount (n - 1) := by
  have h2 := avoidCount_exceptionalPop14_eq_two_mul (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at h2; omega

/-- Integer recurrence for `exceptionalPop14.avoidCount n` (`n ≥ 5`) in terms of the combinatorial
sub-count `exceptionalCombB`. -/
theorem avoidCount_exceptionalPop14_int_combB_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (exceptionalPop14.avoidCount n : ℤ) =
      7 * exceptionalPop14.avoidCount (n - 1) - 12 * exceptionalPop14.avoidCount (n - 2) +
        4 * exceptionalPop14.avoidCount (n - 3) + 2 * exceptionalCombB (n - 2) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hr; subst hr
  have ha1 := avoidCount_exceptionalPop14_eq_two_mul (n := r + 5) (by omega)
  have hc1 := exceptionalCombC_eq (n := r + 5) (by omega)
  have ha2 := avoidCount_exceptionalPop14_eq_two_mul (n := r + 4) (by omega)
  have hc2 := exceptionalCombC_eq (n := r + 4) (by omega)
  have hd := exceptionalCombD_rec (n := r + 5) (by omega)
  have he := exceptionalCombE_rec (n := r + 5) (by omega)
  have hle1 := avoidCount_le_succ_exceptionalPop14 (r + 3)
  have hle2 := avoidCount_le_succ_exceptionalPop14 (r + 2)
  have hf := exceptionalCombF_eq (n := r + 3) (by omega)
  have hbf := exceptionalCombB_le_exceptionalCombF (r + 3)
  change exceptionalPop14.avoidCount (r + 5) = 2 * (exceptionalPop14.avoidCount (r + 4) +
    exceptionalCombC (r + 5) + exceptionalCombD (r + 5) + exceptionalCombE (r + 5)) at ha1
  change exceptionalCombC (r + 5) =
    exceptionalPop14.avoidCount (r + 4) - exceptionalPop14.avoidCount (r + 3) at hc1
  change exceptionalPop14.avoidCount (r + 4) = 2 * (exceptionalPop14.avoidCount (r + 3) +
    exceptionalCombC (r + 4) + exceptionalCombD (r + 4) + exceptionalCombE (r + 4)) at ha2
  change exceptionalCombC (r + 4) =
    exceptionalPop14.avoidCount (r + 3) - exceptionalPop14.avoidCount (r + 2) at hc2
  change exceptionalCombD (r + 5) = 2 * exceptionalCombB (r + 3) + exceptionalCombD (r + 4) at hd
  change exceptionalCombE (r + 5) = 3 * exceptionalCombE (r + 4) + 2 * exceptionalCombD (r + 4) +
    exceptionalPop14.avoidCount (r + 3) - exceptionalPop14.avoidCount (r + 2) -
    exceptionalCombB (r + 3) at he
  change exceptionalPop14.avoidCount (r + 3) ≤ exceptionalPop14.avoidCount (r + 4) at hle1
  change exceptionalPop14.avoidCount (r + 2) ≤ exceptionalPop14.avoidCount (r + 3) at hle2
  change exceptionalCombF (r + 3) =
    exceptionalPop14.avoidCount (r + 3) - exceptionalPop14.avoidCount (r + 2) at hf
  change (exceptionalPop14.avoidCount (r + 5) : ℤ) =
    7 * exceptionalPop14.avoidCount (r + 4) - 12 * exceptionalPop14.avoidCount (r + 3) +
      4 * exceptionalPop14.avoidCount (r + 2) + 2 * exceptionalCombB (r + 3)
  omega

/-- Integer recurrence for `exceptionalPop14.avoidCount n` (`n ≥ 5`) in terms of the recursive
sequence `exceptionalRecB`. -/
theorem avoidCount_exceptionalPop14_int_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (exceptionalPop14.avoidCount n : ℤ) =
      7 * exceptionalPop14.avoidCount (n - 1) - 12 * exceptionalPop14.avoidCount (n - 2) +
        4 * exceptionalPop14.avoidCount (n - 3) + 2 * exceptionalRecB (n - 2) := by
  rw [exceptionalRecB_eq_exceptionalCombB, avoidCount_exceptionalPop14_int_combB_of_ge_five hn]

/-- Natural-number recurrence for `exceptionalPop14.avoidCount n` when `n ≥ 5`. -/
theorem avoidCount_exceptionalPop14_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    exceptionalPop14.avoidCount n =
      7 * exceptionalPop14.avoidCount (n - 1) - 12 * exceptionalPop14.avoidCount (n - 2) +
        4 * exceptionalPop14.avoidCount (n - 3) + 2 * exceptionalRecB (n - 2) := by
  have := avoidCount_exceptionalPop14_int_of_ge_five hn
  have := twelve_mul_avoidCount_le_seven_mul (n := n) (by omega)
  omega

/-- Enumeration of permutations avoiding `exceptionalPop14`: `a(n) = n!` for `n ≤ 4`, and
`a(n) = 7 * a(n - 1) - 12 * a(n - 2) + 4 * a(n - 3) + 2 * b(n - 2)` for `n ≥ 5`. -/
theorem avoidCount_exceptionalPop14 (n : ℕ) :
    exceptionalPop14.avoidCount n = if n ≤ 4 then n.factorial
      else 7 * exceptionalPop14.avoidCount (n - 1) - 12 * exceptionalPop14.avoidCount (n - 2) +
        4 * exceptionalPop14.avoidCount (n - 3) + 2 * exceptionalRecB (n - 2) := by
  split_ifs with hn
  · exact avoidCount_exceptionalPop14_of_le_four hn
  · exact avoidCount_exceptionalPop14_of_ge_five (by omega)

/-- Piecewise enumeration of `exceptionalPop14.avoidCount` in terms of `exceptionalCombB`. -/
theorem avoidCount_exceptionalPop14_combB (n : ℕ) :
    exceptionalPop14.avoidCount n = if n ≤ 4 then n.factorial
      else 7 * exceptionalPop14.avoidCount (n - 1) - 12 * exceptionalPop14.avoidCount (n - 2) +
        4 * exceptionalPop14.avoidCount (n - 3) + 2 * exceptionalCombB (n - 2) := by
  rw [← exceptionalRecB_eq_exceptionalCombB]; exact avoidCount_exceptionalPop14 n

/-- Piecewise enumeration of permutations avoiding `exceptionalPop25`. -/
theorem avoidCount_exceptionalPop25 (n : ℕ) :
    exceptionalPop25.avoidCount n = if n ≤ 4 then n.factorial
      else 7 * exceptionalPop25.avoidCount (n - 1) - 12 * exceptionalPop25.avoidCount (n - 2) +
        4 * exceptionalPop25.avoidCount (n - 3) + 2 * exceptionalRecB (n - 2) := by
  simp only [avoidCount_exceptionalPop25_eq]; exact avoidCount_exceptionalPop14 n

/-- Integer recurrence for `exceptionalPop25.avoidCount n` when `n ≥ 5`. -/
theorem avoidCount_exceptionalPop25_int_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (exceptionalPop25.avoidCount n : ℤ) =
      7 * exceptionalPop25.avoidCount (n - 1) - 12 * exceptionalPop25.avoidCount (n - 2) +
        4 * exceptionalPop25.avoidCount (n - 3) + 2 * exceptionalRecB (n - 2) := by
  simp only [avoidCount_exceptionalPop25_eq]; exact avoidCount_exceptionalPop14_int_of_ge_five hn

/-- Initial values `0, 0, 1, 2, 6, 18, 60, 222` of `exceptionalRecB` for `n = 0 .. 7`. -/
theorem exceptionalRecB_init :
    exceptionalRecB 0 = 0 ∧ exceptionalRecB 1 = 0 ∧ exceptionalRecB 2 = 1 ∧
      exceptionalRecB 3 = 2 ∧ exceptionalRecB 4 = 6 ∧ exceptionalRecB 5 = 18 ∧
      exceptionalRecB 6 = 60 ∧ exceptionalRecB 7 = 222 := by
  have ha1 : exceptionalPop14.avoidCount 1 = 1 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha2 : exceptionalPop14.avoidCount 2 = 2 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha3 : exceptionalPop14.avoidCount 3 = 6 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha4 : exceptionalPop14.avoidCount 4 = 24 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have hb3 : exceptionalRecB 3 = 2 := by rw [exceptionalRecB_of_ge_three (by omega)]; simp [ha1]
  have hb4 : exceptionalRecB 4 = 6 := by
    rw [exceptionalRecB_of_ge_three (by omega), show Finset.Icc 2 (4 - 2) = {2} by decide]
    simp [ha2, hb3]
  have ha5 : exceptionalPop14.avoidCount 5 = 108 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha4, ha3, ha2, hb3]
  have hb5 : exceptionalRecB 5 = 18 := by
    rw [exceptionalRecB_of_ge_three (by omega), show Finset.Icc 2 (5 - 2) = {2, 3} by decide]
    simp [ha3, hb4, hb3]
  have hb6 : exceptionalRecB 6 = 60 := by
    rw [exceptionalRecB_of_ge_three (by omega), show Finset.Icc 2 (6 - 2) = {2, 3, 4} by decide]
    simp [ha4, hb5, hb4, hb3]
  have hb7 : exceptionalRecB 7 = 222 := by
    rw [exceptionalRecB_of_ge_three (by omega), show Finset.Icc 2 (7 - 2) = {2, 3, 4, 5} by decide]
    simp [ha5, hb6, hb5, hb4, hb3]
  exact ⟨exceptionalRecB_zero, exceptionalRecB_one, exceptionalRecB_two, hb3, hb4, hb5, hb6, hb7⟩

/-- Initial enumeration values `1, 1, 2, 6, 24, 108, 504, 2364, 11052, 51456` of
`exceptionalPop14.avoidCount` for `n = 0 .. 9`. -/
theorem avoidCount_exceptionalPop14_init :
    exceptionalPop14.avoidCount 0 = 1 ∧ exceptionalPop14.avoidCount 1 = 1 ∧
      exceptionalPop14.avoidCount 2 = 2 ∧ exceptionalPop14.avoidCount 3 = 6 ∧
      exceptionalPop14.avoidCount 4 = 24 ∧ exceptionalPop14.avoidCount 5 = 108 ∧
      exceptionalPop14.avoidCount 6 = 504 ∧ exceptionalPop14.avoidCount 7 = 2364 ∧
      exceptionalPop14.avoidCount 8 = 11052 ∧ exceptionalPop14.avoidCount 9 = 51456 := by
  obtain ⟨_, _, _, hb3, hb4, hb5, hb6, hb7⟩ := exceptionalRecB_init
  have ha0 : exceptionalPop14.avoidCount 0 = 1 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha1 : exceptionalPop14.avoidCount 1 = 1 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha2 : exceptionalPop14.avoidCount 2 = 2 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha3 : exceptionalPop14.avoidCount 3 = 6 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha4 : exceptionalPop14.avoidCount 4 = 24 := avoidCount_exceptionalPop14_of_le_four (by omega)
  have ha5 : exceptionalPop14.avoidCount 5 = 108 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha4, ha3, ha2, hb3]
  have ha6 : exceptionalPop14.avoidCount 6 = 504 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha5, ha4, ha3, hb4]
  have ha7 : exceptionalPop14.avoidCount 7 = 2364 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha6, ha5, ha4, hb5]
  have ha8 : exceptionalPop14.avoidCount 8 = 11052 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha7, ha6, ha5, hb6]
  have ha9 : exceptionalPop14.avoidCount 9 = 51456 := by
    rw [avoidCount_exceptionalPop14_of_ge_five (by omega)]; simp [ha8, ha7, ha6, hb7]
  exact ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩

/-- `exceptionalPop14` is avoided by `108` permutations of length `5`. -/
@[simp] theorem avoidCount_exceptionalPop14_five : exceptionalPop14.avoidCount 5 = 108 :=
  avoidCount_exceptionalPop14_init.2.2.2.2.2.1

/-- `exceptionalPop14` is avoided by `504` permutations of length `6`. -/
@[simp] theorem avoidCount_exceptionalPop14_six : exceptionalPop14.avoidCount 6 = 504 :=
  avoidCount_exceptionalPop14_init.2.2.2.2.2.2.1

/-- `exceptionalPop14` is avoided by `2364` permutations of length `7`. -/
@[simp] theorem avoidCount_exceptionalPop14_seven : exceptionalPop14.avoidCount 7 = 2364 :=
  avoidCount_exceptionalPop14_init.2.2.2.2.2.2.2.1

/-- Initial enumeration values `1, 1, 2, 6, 24, 108, 504, 2364, 11052, 51456` of
`exceptionalPop25.avoidCount` for `n = 0 .. 9`. -/
theorem avoidCount_exceptionalPop25_init :
    exceptionalPop25.avoidCount 0 = 1 ∧ exceptionalPop25.avoidCount 1 = 1 ∧
      exceptionalPop25.avoidCount 2 = 2 ∧ exceptionalPop25.avoidCount 3 = 6 ∧
      exceptionalPop25.avoidCount 4 = 24 ∧ exceptionalPop25.avoidCount 5 = 108 ∧
      exceptionalPop25.avoidCount 6 = 504 ∧ exceptionalPop25.avoidCount 7 = 2364 ∧
      exceptionalPop25.avoidCount 8 = 11052 ∧ exceptionalPop25.avoidCount 9 = 51456 := by
  simp only [avoidCount_exceptionalPop25_eq]; exact avoidCount_exceptionalPop14_init

/-- Non-degenerate intended-domain witness: `exceptionalPop14` and `exceptionalPop25` are distinct
Wilf-equivalent bipartite POPs of size `5`, both avoided by `1 : Equiv.Perm (Fin 5)` and contained
in concrete `5`-permutations, with `avoidCount 7 = 2364`. -/
theorem witness_exceptionalPop14_and_25 :
    exceptionalPop14 ≠ exceptionalPop25 ∧
      exceptionalPop14.IsBipartite ∧ exceptionalPop25.IsBipartite ∧
      exceptionalPop14.IsWilfEquivalent exceptionalPop25 ∧
      (1 : Equiv.Perm (Fin 5)).AvoidsPosetPattern exceptionalPop14 ∧
      (Equiv.swap (0 : Fin 5) 4).ContainsPosetPattern exceptionalPop14 ∧
      exceptionalPop14.avoidCount 7 = 2364 ∧ exceptionalPop25.avoidCount 7 = 2364 := by
  have hc14 : (Equiv.swap (0 : Fin 5) 4).ContainsPosetPattern exceptionalPop14 := by
    rw [containsPosetPattern_exceptionalPop14_iff]
    exact ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hne : exceptionalPop14 ≠ exceptionalPop25 := fun heq ↦ by
    obtain ⟨e, he⟩ := (Equiv.Perm.containsPosetPattern_completeBipartite_iff
      (by decide) ({1, 4} : Finset (Fin 5)) (Equiv.swap (0 : Fin 5) 4)).mp
      (exceptionalPop25_def ▸ heq ▸ hc14)
    have h01 : (e 0).val < (e 1).val := e.lt_iff_lt.mpr (by decide)
    have h12 : (e 1).val < (e 2).val := e.lt_iff_lt.mpr (by decide)
    have h23 : (e 2).val < (e 3).val := e.lt_iff_lt.mpr (by decide)
    have h34 : (e 3).val < (e 4).val := e.lt_iff_lt.mpr (by decide)
    have h := he 1 (by decide) 2 (by decide)
    rw [show e 1 = 1 from Fin.ext (by have := (e 4).isLt; omega),
      show e 2 = 2 from Fin.ext (by have := (e 4).isLt; omega)] at h
    exact absurd h (by decide)
  refine ⟨hne, isBipartite_exceptionalPop14, isBipartite_exceptionalPop25,
    isWilfEquivalent_exceptionalPop14_exceptionalPop25, ?_, hc14,
    avoidCount_exceptionalPop14_seven, ?_⟩
  · rw [avoidsPosetPattern_exceptionalPop14_iff]
    exact fun _ _ _ _ _ h01 _ _ _ ⟨h10, _⟩ ↦ absurd h10 (not_lt.mpr (le_of_lt h01))
  · rw [avoidCount_exceptionalPop25_eq]; exact avoidCount_exceptionalPop14_seven

end MainTheoremAndInitialCounts

end Papers.arxiv_2204_08936
