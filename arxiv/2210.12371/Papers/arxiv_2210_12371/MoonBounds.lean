module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.TournamentBasics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moon's Maximum 3-Cycle Bound, Regular and Almost Regular Tournaments (`arXiv:2210.12371v1`)

This module formalizes Section 2 (Part 1) of Matt Burnham, *Structure of singular and
nonsingular tournament matrices* (`arXiv:2210.12371v1`, `main.tex`),
recalling the canonical `PaperLib.LinearAlgebra.Matrix.TournamentMatrix` results for regular
and almost regular tournaments and Moon's upper bound and equality characterization for `C₃(D)`
(`prop:max3cycles`), together with the paper's arithmetic divisibility helpers, SCC size-`2`
exclusion, and exact `maxTournamentThreeCycleCount` evaluations.

## Main declarations

- `four_dvd_choose_three_two_mul_add_two`, `four_dvd_choose_three_of_even`: divisibility of
  `choose (2 * m + 2) 3` and `choose n 3` (for even `n`) by `4`.
- `two_ne_card_scc_of_isTournament`, `two_ne_ncard_scc_of_isTournament`: no strongly connected
  component of a finite tournament has cardinality `2`.
- `circulantTournament_def`, `circulantTournament_adj`,
  `isRegularTournament_circulantTournament`, `exists_isRegularTournament_odd`,
  `exists_isRegularTournament_of_odd`: canonical recalls for regular rotational tournaments of odd
  order.
- `IsRegularTournament.induce_ne_isAlmostRegularTournament`,
  `exists_isAlmostRegularTournament_even`, `exists_isAlmostRegularTournament_of_even`: canonical
  recalls for almost regular tournaments of positive even order.
- `four_mul_threeCycleCount_le_of_odd`, `threeCycleCount_le_rat_of_odd`,
  `four_mul_threeCycleCount_eq_iff_isRegularTournament`,
  `threeCycleCount_eq_rat_iff_isRegularTournament`, `threeCycleCount_le_of_even`,
  `threeCycleCount_eq_iff_isAlmostRegularTournament`, `four_mul_threeCycleCount_le_choose_add_one`,
  `four_mul_maxTournamentThreeCycleCount_odd`, `maxTournamentThreeCycleCount_odd`,
  `maxTournamentThreeCycleCount_odd_rat`, `maxTournamentThreeCycleCount_even`, and matrix forms
  `IsTournamentMatrix.four_mul_threeCycleCount_le_of_odd`,
  `IsTournamentMatrix.threeCycleCount_le_rat_of_odd`,
  `IsTournamentMatrix.threeCycleCount_le_of_even`: Moon's upper bound on `C₃(D)` with equality
  precisely for regular (odd order) and almost regular (even order) tournaments
  (`prop:max3cycles`, `main.tex`, lines 174–181).

## Source correspondence

- `main.tex`:
  - Section 2 (lines 174–181, `prop:max3cycles`): `four_mul_threeCycleCount_le_of_odd`,
    `threeCycleCount_le_of_even`, `four_mul_threeCycleCount_eq_iff_isRegularTournament`,
    `threeCycleCount_eq_iff_isAlmostRegularTournament`, `maxTournamentThreeCycleCount_odd`,
    `maxTournamentThreeCycleCount_even`, and the `IsTournamentMatrix` forms.

## Formalization notes

None. See `Papers/arxiv_2210_12371/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_12371

/-! ### 1. Arithmetic Divisibility and SCC Size-2 Exclusion -/

private lemma six_mul_choose_three (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ k =>
      have hd := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hd
      have hd' : k * ((k + 1) * (k + 2)) = 6 * (k + 2).choose 3 := by simpa using hd
      have hz : (6 : ℤ) * ((k + 2).choose 3 : ℤ) =
          (((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ)) := by
        exact_mod_cast (by linarith : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k)
      push_cast at hz ⊢; linarith

/-- For every `m : ℕ`, `4` divides `(2 * m + 2).choose 3`. -/
theorem four_dvd_choose_three_two_mul_add_two (m : ℕ) : 4 ∣ (2 * m + 2).choose 3 := by
  have h6 := six_mul_choose_three (2 * m + 2); push_cast at h6
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
  have ht_z : (m : ℤ) * ((m : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
  have h3 : 3 * (2 * m + 2).choose 3 = 4 * (t * (2 * m + 1)) := by
    exact_mod_cast (by nlinarith :
      (3 : ℤ) * ((2 * m + 2).choose 3 : ℤ) = 4 * ((t : ℤ) * (2 * (m : ℤ) + 1)))
  exact (by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_left ⟨t * (2 * m + 1), by linarith⟩

/-- For every even natural number `n`, `4` divides `n.choose 3`. -/
theorem four_dvd_choose_three_of_even {n : ℕ} (hn : Even n) : 4 ∣ n.choose 3 := by
  obtain ⟨m, rfl⟩ := hn
  rcases m with _ | k
  · simp
  · rw [show k + 1 + (k + 1) = 2 * k + 2 by omega]
    exact four_dvd_choose_three_two_mul_add_two k

/-- In any finite tournament, no strongly connected component has cardinality `2`. -/
theorem two_ne_card_scc_of_isTournament {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (K : D.SCC) : K.finset.card ≠ 2 := by
  classical
  intro hcard
  have hcomp : D.IsCompleteOn K.carrier := Digraph.isCompleteOn_of_card_finset_le_two hcard.le
  obtain ⟨u, v, huv, huv_set⟩ := Finset.card_eq_two.mp hcard
  have huK : u ∈ K.carrier := by rw [← K.coe_finset, huv_set]; simp
  have hvK : v ∈ K.carrier := by rw [← K.coe_finset, huv_set]; simp
  exact hD.isOriented.not_adj_symm (hcomp huK hvK huv) (hcomp hvK huK huv.symm)

/-- In any finite tournament, no strongly connected component carrier has `ncard = 2`. -/
theorem two_ne_ncard_scc_of_isTournament {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (K : D.SCC) : K.carrier.ncard ≠ 2 := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [← K.card_finset_eq_ncard]
  exact two_ne_card_scc_of_isTournament hD K

/-! ### 2. Regular and Almost Regular Tournaments (Canonical Recalls) -/

/-- Definitional unfolding of `circulantTournament` as `Digraph.rotationalTournament`. -/
theorem circulantTournament_def (m : ℕ) :
    circulantTournament m = Digraph.rotationalTournament m := by rfl

/-- Adjacency characterization for `circulantTournament`. -/
theorem circulantTournament_adj (m : ℕ) (i j : Fin (2 * m + 1)) :
    (circulantTournament m).Adj i j ↔
      1 ≤ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
        (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ m := by
  rw [circulantTournament_def, Digraph.rotationalTournament_adj]
  refine ⟨fun ⟨hne, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hge, hle⟩ ↦ ⟨?_, hle⟩⟩
  · have hij : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    have hi := i.2; have hj := j.2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [show j.1 + (2 * m + 1) - i.1 = (j.1 - i.1) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro heq; subst heq
    rw [show i.1 + (2 * m + 1) - i.1 = 2 * m + 1 by omega, Nat.mod_self] at hge
    omega

/-- The circulant tournament on `Fin (2 * m + 1)` is a regular tournament. -/
theorem isRegularTournament_circulantTournament (m : ℕ) :
    IsRegularTournament (circulantTournament m) :=
  Digraph.isRegularTournament_rotationalTournament m

/-- Every odd order `2 * m + 1` admits a regular tournament. -/
theorem exists_isRegularTournament_odd (m : ℕ) :
    ∃ D : Digraph (Fin (2 * m + 1)), IsRegularTournament D :=
  Digraph.exists_isRegularTournament_odd m

/-- Every odd order `n` admits a regular tournament. -/
theorem exists_isRegularTournament_of_odd {n : ℕ} (hn : Odd n) :
    ∃ D : Digraph (Fin n), IsRegularTournament D :=
  Digraph.exists_isRegularTournament_of_odd hn

/-- Deleting any vertex from a regular tournament of order `n ≥ 3` produces an almost regular
tournament. -/
theorem IsRegularTournament.induce_ne_isAlmostRegularTournament {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : IsRegularTournament D) (hn : 3 ≤ Fintype.card V)
    (v : V) : IsAlmostRegularTournament (D.induce {w : V | w ≠ v}) :=
  Digraph.IsRegularTournament.induce_ne_isAlmostRegularTournament hD hn v

/-- Every positive even order `2 * m` (`1 ≤ m`) admits an almost regular tournament. -/
theorem exists_isAlmostRegularTournament_even {m : ℕ} (hm : 1 ≤ m) :
    ∃ D : Digraph (Fin (2 * m)), IsAlmostRegularTournament D :=
  Digraph.exists_isAlmostRegularTournament_even hm

/-- Every even order `n ≥ 2` admits an almost regular tournament. -/
theorem exists_isAlmostRegularTournament_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ∃ D : Digraph (Fin n), IsAlmostRegularTournament D :=
  Digraph.exists_isAlmostRegularTournament_of_even hn hn2

/-! ### 3. Moon's Maximum 3-Cycle Bound (`prop:max3cycles`) -/

/-- **Moon's upper bound (odd order, integer form)**: for a tournament `D` of odd order `n`,
`4 * C₃(D) ≤ (n + 1).choose 3`. -/
theorem four_mul_threeCycleCount_le_of_odd {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    4 * threeCycleCount D ≤ (Fintype.card V + 1).choose 3 :=
  hD.four_mul_cyclicTriangleCount_le_of_odd hodd

/-- **Moon's upper bound (odd order, rational form)**: for a tournament `D` of odd order `n`,
`C₃(D) ≤ (1 / 4) * (n + 1).choose 3`. -/
theorem threeCycleCount_le_rat_of_odd {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    (threeCycleCount D : ℚ) ≤ ((Fintype.card V + 1).choose 3 : ℚ) / 4 :=
  hD.cyclicTriangleCount_le_rat_of_odd hodd

/-- **Moon's equality characterization (odd order, integer form)**: a tournament `D` of odd order
`n` achieves `4 * C₃(D) = (n + 1).choose 3` if and only if `D` is regular. -/
theorem four_mul_threeCycleCount_eq_iff_isRegularTournament {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    4 * threeCycleCount D = (Fintype.card V + 1).choose 3 ↔ IsRegularTournament D :=
  hD.four_mul_cyclicTriangleCount_eq_iff_isRegularTournament hodd

/-- **Moon's equality characterization (odd order, rational form)**: a tournament `D` of odd order
`n` achieves `C₃(D) = (1 / 4) * (n + 1).choose 3` if and only if `D` is regular. -/
theorem threeCycleCount_eq_rat_iff_isRegularTournament {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    (threeCycleCount D : ℚ) = ((Fintype.card V + 1).choose 3 : ℚ) / 4 ↔
      IsRegularTournament D :=
  hD.cyclicTriangleCount_eq_rat_iff_isRegularTournament hodd

/-- **Moon's upper bound (even order)**: for a tournament `D` of even order `n`,
`C₃(D) ≤ 2 * (n / 2 + 1).choose 3`. -/
theorem threeCycleCount_le_of_even {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (heven : Even (Fintype.card V)) :
    threeCycleCount D ≤ 2 * (Fintype.card V / 2 + 1).choose 3 :=
  hD.cyclicTriangleCount_le_of_even heven

/-- **Moon's equality characterization (even order)**: a nonempty tournament `D` of even order `n`
achieves `C₃(D) = 2 * (n / 2 + 1).choose 3` if and only if `D` is almost regular. -/
theorem threeCycleCount_eq_iff_isAlmostRegularTournament {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) (heven : Even (Fintype.card V)) :
    threeCycleCount D = 2 * (Fintype.card V / 2 + 1).choose 3 ↔ IsAlmostRegularTournament D :=
  hD.cyclicTriangleCount_eq_iff_isAlmostRegularTournament heven

/-- Universal Moon bound for every finite tournament `D` of order `n`:
`4 * C₃(D) ≤ (n + 1).choose 3`. -/
theorem four_mul_threeCycleCount_le_choose_add_one {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : 4 * threeCycleCount D ≤ (Fintype.card V + 1).choose 3 :=
  hD.four_mul_cyclicTriangleCount_le_choose_add_one

/-- Exact maximum number of `3`-cycles in odd-order tournaments (`4 * max = (2*m+2).choose 3`). -/
theorem four_mul_maxTournamentThreeCycleCount_odd (m : ℕ) :
    4 * maxTournamentThreeCycleCount (2 * m + 1) = (2 * m + 2).choose 3 := by
  have hodd : Odd (Fintype.card (Fin (2 * m + 1))) := ⟨m, Fintype.card_fin (2 * m + 1)⟩
  have hle : maxTournamentThreeCycleCount (2 * m + 1) ≤ (2 * m + 2).choose 3 / 4 := by
    rw [maxTournamentThreeCycleCount_def]
    refine csSup_le (nonempty_tournamentThreeCycleCount (2 * m + 1)) ?_
    rintro k ⟨D, hD, rfl⟩
    have h4 := four_mul_threeCycleCount_le_of_odd hD hodd
    rw [Fintype.card_fin, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h4; omega
  have hge : (2 * m + 2).choose 3 / 4 ≤ maxTournamentThreeCycleCount (2 * m + 1) := by
    have hreg := isRegularTournament_circulantTournament m
    have hT := hreg.isTournament
    have heq := (four_mul_threeCycleCount_eq_iff_isRegularTournament hT hodd).mpr hreg
    rw [Fintype.card_fin, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at heq
    have hdiv : threeCycleCount (circulantTournament m) = (2 * m + 2).choose 3 / 4 := by omega
    rw [← hdiv]; simpa using threeCycleCount_le_maxTournamentThreeCycleCount hT
  have h4dvd := four_dvd_choose_three_two_mul_add_two m; omega

/-- Exact maximum number of `3`-cycles in odd-order tournaments:
`maxTournamentThreeCycleCount (2 * m + 1) = (2 * m + 2).choose 3 / 4`. -/
theorem maxTournamentThreeCycleCount_odd (m : ℕ) :
    maxTournamentThreeCycleCount (2 * m + 1) = (2 * m + 2).choose 3 / 4 := by
  have h := four_mul_maxTournamentThreeCycleCount_odd m; omega

/-- Exact maximum number of `3`-cycles in odd-order tournaments over `ℚ`. -/
theorem maxTournamentThreeCycleCount_odd_rat (m : ℕ) :
    (maxTournamentThreeCycleCount (2 * m + 1) : ℚ) = ((2 * m + 2).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * (maxTournamentThreeCycleCount (2 * m + 1) : ℚ) =
      ((2 * m + 2).choose 3 : ℚ) := by exact_mod_cast four_mul_maxTournamentThreeCycleCount_odd m
  linarith

/-- Exact maximum number of `3`-cycles in even-order tournaments:
`maxTournamentThreeCycleCount (2 * m) = 2 * (m + 1).choose 3`. -/
theorem maxTournamentThreeCycleCount_even (m : ℕ) :
    maxTournamentThreeCycleCount (2 * m) = 2 * (m + 1).choose 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mul_zero, zero_add, Nat.choose_eq_zero_of_lt (by decide), mul_zero,
      maxTournamentThreeCycleCount_def]
    refine le_antisymm (csSup_le (nonempty_tournamentThreeCycleCount 0) ?_) (Nat.zero_le _)
    rintro k ⟨D, _, rfl⟩
    have hle := threeCycleCount_le_choose_three D
    rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt (by decide)] at hle
    exact hle
  · have hev : Even (Fintype.card (Fin (2 * m))) := ⟨m, by rw [Fintype.card_fin]; omega⟩
    apply le_antisymm
    · rw [maxTournamentThreeCycleCount_def]
      refine csSup_le (nonempty_tournamentThreeCycleCount (2 * m)) ?_
      rintro k ⟨D, hD, rfl⟩
      simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using threeCycleCount_le_of_even hD hev
    · obtain ⟨D, hD⟩ := exists_isAlmostRegularTournament_even hm
      have hT := hD.isTournament
      have _ : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.mp (by omega)
      have heq := (threeCycleCount_eq_iff_isAlmostRegularTournament hT hev).mpr hD
      rw [Fintype.card_fin, Nat.mul_div_right _ (by decide : 0 < 2)] at heq
      rw [← heq]; simpa using threeCycleCount_le_maxTournamentThreeCycleCount hT

/-- **Moon's upper bound for tournament matrices (odd order, integer form)** over any
characteristic-`0` field `K`. -/
theorem IsTournamentMatrix.four_mul_threeCycleCount_le_of_odd {V K : Type*} [Fintype V]
    [DecidableEq V] [Field K] [CharZero K] {M : Matrix V V K} (hM : IsTournamentMatrix M)
    (hodd : Odd (Fintype.card V)) :
    4 * threeCycleCount (matrixToDigraph M) ≤ (Fintype.card V + 1).choose 3 :=
  hM.four_mul_cyclicTriangleCount_le_of_odd (by norm_num : (2 : K) ≠ 0) hodd

/-- **Moon's upper bound and equality for tournament matrices (odd order, rational form)** over
any characteristic-`0` field `K`. -/
theorem IsTournamentMatrix.threeCycleCount_le_rat_of_odd {V K : Type*} [Fintype V]
    [DecidableEq V] [Field K] [CharZero K] {M : Matrix V V K} (hM : IsTournamentMatrix M)
    (hodd : Odd (Fintype.card V)) :
    (threeCycleCount (matrixToDigraph M) : ℚ) ≤ ((Fintype.card V + 1).choose 3 : ℚ) / 4 ∧
      ((threeCycleCount (matrixToDigraph M) : ℚ) = ((Fintype.card V + 1).choose 3 : ℚ) / 4 ↔
        IsRegularTournament (matrixToDigraph M)) :=
  hM.cyclicTriangleCount_le_rat_of_odd (by norm_num : (2 : K) ≠ 0) hodd

/-- **Moon's upper bound and equality for tournament matrices (even order)** over any
characteristic-`0` field `K`. -/
theorem IsTournamentMatrix.threeCycleCount_le_of_even {V K : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Field K] [CharZero K] {M : Matrix V V K} (hM : IsTournamentMatrix M)
    (heven : Even (Fintype.card V)) :
    threeCycleCount (matrixToDigraph M) ≤ 2 * (Fintype.card V / 2 + 1).choose 3 ∧
      (threeCycleCount (matrixToDigraph M) = 2 * (Fintype.card V / 2 + 1).choose 3 ↔
        IsAlmostRegularTournament (matrixToDigraph M)) :=
  hM.cyclicTriangleCount_le_of_even (by norm_num : (2 : K) ≠ 0) heven

end Papers.arxiv_2210_12371
