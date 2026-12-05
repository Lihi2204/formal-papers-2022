module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Optimal Even-Cycle Hamiltonian Permutation

Constructs the Hamiltonian cycle permutation `evenOptPerm` on `Fin (2 * k)` (`2 ≤ k`) underlying the
optimal even-`N` (`N = 2 * k`) straight-line cycle construction of Adam Dunajski, "Maximising the
number of regions when embedding a N-cycle graph" (`arXiv:2208.02324`), and characterizes the image
of the cycle edges of `SimpleGraph.cycleGraph (2 * k)` under `evenOptPerm`: starting from the
`2 * k` chords connecting each corner `c` to `(c + k - 1) mod (2 * k)` (forming `k` parallel pairs
on the regular `2 * k`-gon), replacing the parallel pair `s(0, k - 1)` and `s(k, 2 * k - 1)` with
the crossing splitter pair `s(0, k)` and `s(k - 1, 2 * k - 1)` produces a single Hamiltonian cycle
for both even and odd `k`.

## Main declarations

- `evenOptPerm`: explicit permutation `Equiv.Perm (Fin (2 * k))` realizing the swapped chord graph
  as the image of `SimpleGraph.cycleGraph (2 * k)`.
- `evenOptPerm_zero`, `evenOptPerm_one`, `evenOptPerm_apply_first`,
  `evenOptPerm_apply_second_even`, `evenOptPerm_apply_second_odd`: evaluation formulas for
  `evenOptPerm`.
- `evenOptPerm_symm_splitter_first`, `evenOptPerm_symm_splitter_second`: preimages of the two
  crossing splitter chords `s(0, k)` and `s(k - 1, 2 * k - 1)`.
- `isEvenOptChord`: predicate characterizing the `2 * k` chords on `Fin (2 * k)` obtained by
  replacing `s(0, k - 1)` and `s(k, 2 * k - 1)` with `s(0, k)` and `s(k - 1, 2 * k - 1)` in the
  step-`(k - 1)` chord family.
- `range_cycleEdge_map_evenOptPerm`, `mem_cycleGraph_edgeSet_iff_isEvenOptChord`,
  `sym2_map_injective`: exact identification of `(cycleGraph (2 * k)).edgeSet` with
  `isEvenOptChord k hk` via `evenOptPerm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`), Section "$N$ is
even." (lines 122–128): connecting each corner `c` to `(c + (N - 2) / 2) mod N` and replacing one
parallel pair `(1, N / 2)` and `(N / 2 + 1, N)` with the crossing pair `(1, N / 2 + 1)` and
`(N / 2, N)` to form a single `N`-cycle.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Function Set

/-! ### 1. Definition and Bijectivity of `evenOptPerm` -/

section EvenOptPerm

private def evenOptVal (k j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ k then (k + (j - 1) * (k + 1)) % (2 * k)
  else if k % 2 = 0 then (2 * k - 1 + (j - k - 1) * (k - 1)) % (2 * k)
  else (k - 1 + (j - k - 1) * (k - 1)) % (2 * k)

private def evenOptInvVal (k v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v < k then if v % 2 = 1 then v + 1 else 2 * k - v
  else if v % 2 = k % 2 then v - k + 1 else 3 * k - v

private lemma evenOptVal_lt {k j : ℕ} (hk : 2 ≤ k) : evenOptVal k j < 2 * k := by
  dsimp only [evenOptVal]
  split_ifs <;> first | omega | exact Nat.mod_lt _ (by omega)

private lemma evenOptInvVal_lt {k v : ℕ} (hk : 2 ≤ k) (hv : v < 2 * k) :
    evenOptInvVal k v < 2 * k := by
  dsimp only [evenOptInvVal]
  split_ifs with h0 hlt hodd hpar
  · omega
  · omega
  · omega
  · omega
  · have hne : v ≠ k := by
      intro heq
      rw [heq] at hpar
      exact hpar rfl
    omega

private lemma evenOptVal_first {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    evenOptVal k j = if (j - 1) % 2 = 0 then k + (j - 1) else j - 1 := by
  have hj0 : j ≠ 0 := by omega
  simp only [evenOptVal, hj0, ↓reduceIte, hjk]
  set r : ℕ := j - 1
  let m : ℕ := r / 2
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp only [hr]
  · have hm : r = 2 * m := by omega
    have heq : k + r * (k + 1) = (k + r) + m * (2 * k) := by rw [hm]; ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  · have hm : r = 2 * m + 1 := by omega
    have heq : k + r * (k + 1) = r + (m + 1) * (2 * k) := by rw [hm]; ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl

private lemma evenOptVal_second_even {k j : ℕ} (hk : 2 ≤ k) (hjk : k + 1 ≤ j)
    (hj2k : j < 2 * k) (heven : k % 2 = 0) :
    evenOptVal k j =
      if (j - k - 1) % 2 = 0 then 2 * k - 1 - (j - k - 1) else k - 1 - (j - k - 1) := by
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j ≤ k := by omega
  simp only [evenOptVal, hj0, ↓reduceIte, hnot, heven]
  set r : ℕ := j - k - 1
  let m : ℕ := r / 2
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp only [hr]
  · have hm : r = 2 * m := by omega
    have heq : 2 * k - 1 + r * (k - 1) = (2 * k - 1 - r) + m * (2 * k) := by
      rw [hm]
      zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega, show 2 * m ≤ 2 * k - 1 by omega]
      ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  · have hm : r = 2 * m + 1 := by omega
    have heq : 2 * k - 1 + r * (k - 1) = (k - 1 - r) + (m + 1) * (2 * k) := by
      rw [hm]
      zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega, show 2 * m + 1 ≤ k - 1 by omega]
      ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl

private lemma evenOptVal_second_odd {k j : ℕ} (hk : 2 ≤ k) (hjk : k + 1 ≤ j)
    (hj2k : j < 2 * k) (hodd : k % 2 = 1) :
    evenOptVal k j =
      if (j - k - 1) % 2 = 0 then k - 1 - (j - k - 1) else 2 * k - 1 - (j - k - 1) := by
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j ≤ k := by omega
  have hne : k % 2 ≠ 0 := by omega
  simp only [evenOptVal, hj0, ↓reduceIte, hnot, hne]
  set r : ℕ := j - k - 1
  let m : ℕ := r / 2
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp only [hr]
  · have hm : r = 2 * m := by omega
    have heq : k - 1 + r * (k - 1) = (k - 1 - r) + m * (2 * k) := by
      rw [hm]
      zify [show 1 ≤ k by omega, show 2 * m ≤ k - 1 by omega]
      ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  · have hm : r = 2 * m + 1 := by omega
    have heq : k - 1 + r * (k - 1) = (2 * k - 1 - r) + m * (2 * k) := by
      rw [hm]
      zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega, show 2 * m + 1 ≤ 2 * k - 1 by omega]
      ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl

private lemma evenOptInvVal_evenOptVal {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) :
    evenOptInvVal k (evenOptVal k j) = j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [evenOptVal, evenOptInvVal]
  · by_cases hjk : j ≤ k
    · rw [evenOptVal_first hk (by omega) hjk]
      rcases Nat.mod_two_eq_zero_or_one (j - 1) with hr | hr
      · simp only [hr, ↓reduceIte, evenOptInvVal]
        split_ifs <;> omega
      · simp only [hr, one_ne_zero, ↓reduceIte, evenOptInvVal]
        split_ifs <;> omega
    · rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
      · rw [evenOptVal_second_even hk (by omega) hj hkpar]
        rcases Nat.mod_two_eq_zero_or_one (j - k - 1) with hr | hr
        · simp only [hr, ↓reduceIte, evenOptInvVal]
          split_ifs <;> omega
        · simp only [hr, one_ne_zero, ↓reduceIte, evenOptInvVal]
          split_ifs <;> omega
      · rw [evenOptVal_second_odd hk (by omega) hj hkpar]
        rcases Nat.mod_two_eq_zero_or_one (j - k - 1) with hr | hr
        · simp only [hr, ↓reduceIte, evenOptInvVal]
          split_ifs <;> omega
        · simp only [hr, one_ne_zero, ↓reduceIte, evenOptInvVal]
          split_ifs <;> omega

private lemma evenOptVal_evenOptInvVal {k v : ℕ} (hk : 2 ≤ k) (hv : v < 2 * k) :
    evenOptVal k (evenOptInvVal k v) = v := by
  dsimp only [evenOptInvVal]
  split_ifs with h0 hlt hodd hpar
  · subst h0
    simp [evenOptVal]
  · rw [evenOptVal_first hk (by omega) (by omega)]
    split_ifs <;> omega
  · rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
    · rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
      split_ifs <;> omega
    · rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
      split_ifs <;> omega
  · rw [evenOptVal_first hk (by omega) (by omega)]
    split_ifs <;> omega
  · have hne : v ≠ k := by
      intro heq
      rw [heq] at hpar
      exact hpar rfl
    rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
    · rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
      split_ifs <;> omega
    · rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
      split_ifs <;> omega

/-- Hamiltonian cycle permutation on `Fin (2 * k)` (`2 ≤ k`) taking `0 ↦ 0`,
`1 ≤ j ≤ k` to `(k - (j - 1) * (k - 1)) mod 2k`, and `k + 1 ≤ j < 2k` to
`(2k - 1 + (j - k - 1) * (k - 1)) mod 2k` when `Even k` and
`(k - 1 + (j - k - 1) * (k - 1)) mod 2k` when `Odd k`. -/
def evenOptPerm (k : ℕ) (hk : 2 ≤ k) : Equiv.Perm (Fin (2 * k)) where
  toFun j := ⟨evenOptVal k j.val, evenOptVal_lt hk⟩
  invFun v := ⟨evenOptInvVal k v.val, evenOptInvVal_lt hk v.isLt⟩
  left_inv j := Fin.ext (evenOptInvVal_evenOptVal hk j.isLt)
  right_inv v := Fin.ext (evenOptVal_evenOptInvVal hk v.isLt)

/-- `evenOptPerm` fixes corner `0`. -/
theorem evenOptPerm_zero (k : ℕ) (hk : 2 ≤ k) :
    evenOptPerm k hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  simp [evenOptPerm, evenOptVal]

/-- `evenOptPerm` maps corner `1` to corner `k`. -/
theorem evenOptPerm_one (k : ℕ) (hk : 2 ≤ k) :
    evenOptPerm k hk ⟨1, by omega⟩ = ⟨k, by omega⟩ := by
  ext
  change evenOptVal k 1 = k
  rw [evenOptVal_first hk le_rfl (by omega)]
  simp

/-- Formula for `evenOptPerm k hk j` on `1 ≤ j.val ≤ k`. -/
theorem evenOptPerm_apply_first (k : ℕ) (hk : 2 ≤ k) {j : Fin (2 * k)}
    (hj1 : 1 ≤ j.val) (hjk : j.val ≤ k) :
    (evenOptPerm k hk j).val =
      ((k : ℤ) - ((j.val - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)).natMod (2 * k) := by
  change evenOptVal k j.val = _
  have hj0 : j.val ≠ 0 := by omega
  simp only [evenOptVal, hj0, ↓reduceIte, hjk]
  have hz : ((k : ℤ) - ((j.val - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) +
      ((j.val - 1 : ℕ) : ℤ) * (2 * (k : ℤ)) =
      ((k + (j.val - 1) * (k + 1) : ℕ) : ℤ) := by
    zify [show 1 ≤ k by omega]
    ring
  have hmod : ((k : ℤ) - ((j.val - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) % (2 * (k : ℤ)) =
      ((k + (j.val - 1) * (k + 1) : ℕ) : ℤ) % (2 * (k : ℤ)) := by
    rw [← hz, Int.add_mul_emod_self_right]
  rw [Int.natMod, hmod, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
    ← Int.natCast_emod, Int.toNat_natCast]

/-- Formula for `evenOptPerm k hk j` on `k + 1 ≤ j.val` when `Even k`. -/
theorem evenOptPerm_apply_second_even (k : ℕ) (hk : 2 ≤ k) (heven : Even k)
    {j : Fin (2 * k)} (hjk : k + 1 ≤ j.val) :
    (evenOptPerm k hk j).val = (2 * k - 1 + (j.val - k - 1) * (k - 1)) % (2 * k) := by
  change evenOptVal k j.val = _
  have hj0 : j.val ≠ 0 := by omega
  have hnot : ¬ j.val ≤ k := by omega
  have hk2 : k % 2 = 0 := Nat.even_iff.mp heven
  simp [evenOptVal, hj0, hnot, hk2]

/-- Formula for `evenOptPerm k hk j` on `k + 1 ≤ j.val` when `Odd k`. -/
theorem evenOptPerm_apply_second_odd (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k)
    {j : Fin (2 * k)} (hjk : k + 1 ≤ j.val) :
    (evenOptPerm k hk j).val = (k - 1 + (j.val - k - 1) * (k - 1)) % (2 * k) := by
  change evenOptVal k j.val = _
  have hj0 : j.val ≠ 0 := by omega
  have hnot : ¬ j.val ≤ k := by omega
  have hk2 : k % 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hodd; omega
  simp [evenOptVal, hj0, hnot, hk2]

private lemma evenOptPerm_k (k : ℕ) (hk : 2 ≤ k) :
    evenOptPerm k hk ⟨k, by omega⟩ =
      if Even k then ⟨k - 1, by omega⟩ else ⟨2 * k - 1, by omega⟩ := by
  ext
  change evenOptVal k k = _
  rw [evenOptVal_first hk (by omega) le_rfl]
  rcases Nat.even_or_odd k with he | ho
  · have hmod : (k - 1) % 2 = 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp [he, hmod]
  · have hmod : (k - 1) % 2 = 0 := by obtain ⟨m, rfl⟩ := ho; omega
    simp [Nat.not_even_iff_odd.mpr ho, hmod]
    omega

private lemma evenOptPerm_k_add_one (k : ℕ) (hk : 2 ≤ k) :
    evenOptPerm k hk ⟨k + 1, by omega⟩ =
      if Even k then ⟨2 * k - 1, by omega⟩ else ⟨k - 1, by omega⟩ := by
  ext
  change evenOptVal k (k + 1) = _
  rcases Nat.even_or_odd k with he | ho
  · have hk2 : k % 2 = 0 := Nat.even_iff.mp he
    rw [evenOptVal_second_even hk le_rfl (by omega) hk2]
    simp [he]
  · have hk2 : k % 2 = 1 := Nat.odd_iff.mp ho
    rw [evenOptVal_second_odd hk le_rfl (by omega) hk2]
    simp [Nat.not_even_iff_odd.mpr ho]

/-- Unordered preimage pair of the first splitter chord `s(0, k)` under `evenOptPerm`. -/
theorem evenOptPerm_symm_splitter_first (k : ℕ) (hk : 2 ≤ k) :
    s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩) =
      s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
  conv_lhs => rw [← evenOptPerm_zero k hk, ← evenOptPerm_one k hk]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Unordered preimage pair of the second splitter chord `s(k - 1, 2k - 1)` under `evenOptPerm`. -/
theorem evenOptPerm_symm_splitter_second (k : ℕ) (hk : 2 ≤ k) :
    s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
        (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩) =
      s(⟨k, by omega⟩, ⟨k + 1, by omega⟩) := by
  rcases Nat.even_or_odd k with he | ho
  · have h1 := evenOptPerm_k k hk
    have h2 := evenOptPerm_k_add_one k hk
    simp only [he, ↓reduceIte] at h1 h2
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · have hno : ¬ Even k := Nat.not_even_iff_odd.mpr ho
    have h1 := evenOptPerm_k k hk
    have h2 := evenOptPerm_k_add_one k hk
    simp only [hno, ↓reduceIte] at h1 h2
    rw [← h2, ← h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]

/-! ### 2. Exact Chord Characterization of `(cycleGraph (2 * k)).edgeSet` -/

private lemma val_add_one_fin {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.val + 1 < n) :
    (j + ⟨1, by omega⟩).val = j.val + 1 := by
  rw [Fin.val_add, Nat.mod_eq_of_lt hj]

private lemma sym2_mk_fin_eq {n : ℕ} {a b c d : Fin n} (h : a.val = c.val ∧ b.val = d.val) :
    s(a, b) = s(c, d) := by
  rw [Fin.ext h.1, Fin.ext h.2]

private lemma sym2_mk_fin_swap_eq {n : ℕ} {a b c d : Fin n} (h : a.val = d.val ∧ b.val = c.val) :
    s(a, b) = s(c, d) := by
  rw [Sym2.eq_swap, Fin.ext h.1, Fin.ext h.2]

/-- Predicate on unordered chords `f : Sym2 (Fin (2 * k))` (`2 ≤ k`) characterizing the swapped
step-`(k - 1)` chord family of `arXiv:2208.02324`: either one of the two crossing splitter chords
`s(0, k)` and `s(k - 1, 2 * k - 1)`, or a remaining step-`(k - 1)` chord (`b - a = k - 1` or
`b - a = k + 1` for `a < b`) other than the removed parallel pair `s(0, k - 1)` and
`s(k, 2 * k - 1)`. -/
def isEvenOptChord (k : ℕ) (hk : 2 ≤ k) (f : Sym2 (Fin (2 * k))) : Prop :=
  f = s(⟨0, by omega⟩, ⟨k, by omega⟩) ∨
  f = s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) ∨
  ∃ a b : Fin (2 * k), f = s(a, b) ∧ a < b ∧
    (b.val - a.val = k - 1 ∨ b.val - a.val = k + 1) ∧
    s(a, b) ≠ s(⟨0, by omega⟩, ⟨k - 1, by omega⟩) ∧
    s(a, b) ≠ s(⟨k, by omega⟩, ⟨2 * k - 1, by omega⟩)

/-- Definitional expansion of `isEvenOptChord`. -/
theorem isEvenOptChord_def (k : ℕ) (hk : 2 ≤ k) (f : Sym2 (Fin (2 * k))) :
    isEvenOptChord k hk f = (f = s(⟨0, by omega⟩, ⟨k, by omega⟩) ∨
      f = s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) ∨
      ∃ a b : Fin (2 * k), f = s(a, b) ∧ a < b ∧
        (b.val - a.val = k - 1 ∨ b.val - a.val = k + 1) ∧
        s(a, b) ≠ s(⟨0, by omega⟩, ⟨k - 1, by omega⟩) ∧
        s(a, b) ≠ s(⟨k, by omega⟩, ⟨2 * k - 1, by omega⟩)) := by
  rfl

/-- Logical characterization of `isEvenOptChord`. -/
@[simp, grind =]
theorem isEvenOptChord_iff {k : ℕ} {hk : 2 ≤ k} {f : Sym2 (Fin (2 * k))} :
    isEvenOptChord k hk f ↔ (f = s(⟨0, by omega⟩, ⟨k, by omega⟩) ∨
      f = s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) ∨
      ∃ a b : Fin (2 * k), f = s(a, b) ∧ a < b ∧
        (b.val - a.val = k - 1 ∨ b.val - a.val = k + 1) ∧
        s(a, b) ≠ s(⟨0, by omega⟩, ⟨k - 1, by omega⟩) ∧
        s(a, b) ≠ s(⟨k, by omega⟩, ⟨2 * k - 1, by omega⟩)) :=
  Iff.rfl

/-- Exact image of the cycle edges `s(j, j + 1)` under `evenOptPerm k hk` on `Fin (2 * k)`. -/
theorem range_cycleEdge_map_evenOptPerm (k : ℕ) (hk : 2 ≤ k) :
    range (fun j : Fin (2 * k) ↦
      s(evenOptPerm k hk j, evenOptPerm k hk (j + ⟨1, by omega⟩))) =
      {f : Sym2 (Fin (2 * k)) | isEvenOptChord k hk f} := by
  let oneF : Fin (2 * k) := ⟨1, by omega⟩
  let zeroF : Fin (2 * k) := ⟨0, by omega⟩
  ext e
  simp only [mem_range, Set.mem_ofPred_eq, isEvenOptChord]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j = zeroF := Fin.ext hj0
      have hj1_eq : j + oneF = oneF := by
        apply Fin.ext
        rw [val_add_one_fin (by omega) (by omega), hj0, zero_add]
      rw [hj1_eq, hj_eq, evenOptPerm_zero, evenOptPerm_one]
      exact Or.inl rfl
    · by_cases hjk : j.val < k
      · have hj1 : j + oneF = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (val_add_one_fin (by omega) (by omega))
        have hlt1 : (evenOptPerm k hk j).val =
            if (j.val - 1) % 2 = 0 then k + (j.val - 1) else j.val - 1 :=
          evenOptVal_first hk (by omega) (by omega)
        have hlt2 : (evenOptPerm k hk (j + oneF)).val =
            if j.val % 2 = 0 then k + j.val else j.val := by
          rw [hj1]
          change evenOptVal k (j.val + 1) = _
          rw [evenOptVal_first hk (by omega) (by omega), Nat.add_sub_cancel]
        right; right
        rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hr | hr
        · have hr2 : j.val % 2 = 1 := by omega
          simp only [hr, ↓reduceIte] at hlt1
          simp only [hr2, one_ne_zero, ↓reduceIte] at hlt2
          refine ⟨evenOptPerm k hk (j + oneF), evenOptPerm k hk j, Sym2.eq_swap,
            ?_, ?_, ?_, ?_⟩
          · rw [Fin.lt_def, hlt2, hlt1]; omega
          · rw [hlt1, hlt2]; omega
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · have := congrArg Fin.val h1; rw [hlt2] at this; change j.val = 0 at this; omega
            · have := congrArg Fin.val h2; rw [hlt1] at this
              change k + (j.val - 1) = 0 at this; omega
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val h1; rw [hlt2] at this; change j.val = k at this; omega
            · have := congrArg Fin.val h1; rw [hlt2] at this
              change j.val = 2 * k - 1 at this; omega
        · have hr2 : j.val % 2 = 0 := by omega
          simp only [hr, one_ne_zero, ↓reduceIte] at hlt1
          simp only [hr2, ↓reduceIte] at hlt2
          refine ⟨evenOptPerm k hk j, evenOptPerm k hk (j + oneF), rfl, ?_, ?_, ?_, ?_⟩
          · rw [Fin.lt_def, hlt1, hlt2]; omega
          · rw [hlt1, hlt2]; omega
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val h2; rw [hlt2] at this
              change k + j.val = k - 1 at this; omega
            · have := congrArg Fin.val h1; rw [hlt1] at this
              change j.val - 1 = k - 1 at this; omega
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val h1; rw [hlt1] at this
              change j.val - 1 = k at this; omega
            · have := congrArg Fin.val h1; rw [hlt1] at this
              change j.val - 1 = 2 * k - 1 at this; omega
      · by_cases hjk_eq : j.val = k
        · have hk1_lt : k + 1 < 2 * k := by omega
          have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk_eq
          have hj1_eq : j + oneF = ⟨k + 1, hk1_lt⟩ :=
            Fin.ext (by rw [val_add_one_fin (by omega) (by omega), hjk_eq])
          rw [hj1_eq, hj_eq, evenOptPerm_k, evenOptPerm_k_add_one]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
        · have hj_gt_k : k < j.val := by omega
          have hj_lt : j.val < 2 * k := j.isLt
          by_cases hj_last : j.val = 2 * k - 1
          · have hj1_eq : j + oneF = zeroF := by
              apply Fin.ext
              change (j.val + 1) % (2 * k) = 0
              rw [hj_last, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
            have hj_val : (evenOptPerm k hk j).val = k + 1 := by
              change evenOptVal k j.val = k + 1
              rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
              · rw [evenOptVal_second_even hk (by omega) j.isLt hkpar]
                have hr : (j.val - k - 1) % 2 = 0 := by omega
                simp only [hr, ↓reduceIte]; omega
              · rw [evenOptVal_second_odd hk (by omega) j.isLt hkpar]
                have hr : (j.val - k - 1) % 2 = 1 := by omega
                simp only [hr, one_ne_zero, ↓reduceIte]; omega
            rw [hj1_eq, evenOptPerm_zero]
            right; right
            refine ⟨zeroF, evenOptPerm k hk j, Sym2.eq_swap, ?_, ?_, ?_, ?_⟩
            · rw [Fin.lt_def, hj_val]; change 0 < k + 1; omega
            · rw [hj_val]; change k + 1 - 0 = k - 1 ∨ k + 1 - 0 = k + 1; omega
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val h2; rw [hj_val] at this
                change k + 1 = k - 1 at this; omega
              · have := congrArg Fin.val h1; change 0 = k - 1 at this; omega
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val h1; change 0 = k at this; omega
              · have := congrArg Fin.val h1; change 0 = 2 * k - 1 at this; omega
          · have hj1 : j + oneF = ⟨j.val + 1, by omega⟩ :=
              Fin.ext (val_add_one_fin (by omega) (by omega))
            right; right
            rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
            · have hv1 : (evenOptPerm k hk j).val =
                  if (j.val - k - 1) % 2 = 0 then 2 * k - 1 - (j.val - k - 1)
                  else k - 1 - (j.val - k - 1) :=
                evenOptVal_second_even hk (by omega) j.isLt hkpar
              have hv2 : (evenOptPerm k hk (j + oneF)).val =
                  if (j.val - k) % 2 = 0 then 2 * k - 1 - (j.val - k)
                  else k - 1 - (j.val - k) := by
                rw [hj1]
                change evenOptVal k (j.val + 1) = _
                rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
                have hsub : j.val + 1 - k - 1 = j.val - k := by omega
                rw [hsub]
              rcases Nat.mod_two_eq_zero_or_one (j.val - k - 1) with hr | hr
              · have hr2 : (j.val - k) % 2 = 1 := by omega
                simp only [hr, ↓reduceIte] at hv1
                simp only [hr2, one_ne_zero, ↓reduceIte] at hv2
                refine ⟨evenOptPerm k hk (j + oneF), evenOptPerm k hk j, Sym2.eq_swap,
                  ?_, ?_, ?_, ?_⟩
                · rw [Fin.lt_def, hv2, hv1]; omega
                · rw [hv1, hv2]; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = 0 at this; omega
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = k - 1 at this; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = k at this; omega
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = 2 * k - 1 at this; omega
              · have hr2 : (j.val - k) % 2 = 0 := by omega
                simp only [hr, one_ne_zero, ↓reduceIte] at hv1
                simp only [hr2, ↓reduceIte] at hv2
                refine ⟨evenOptPerm k hk j, evenOptPerm k hk (j + oneF), rfl,
                  ?_, ?_, ?_, ?_⟩
                · rw [Fin.lt_def, hv1, hv2]; omega
                · rw [hv1, hv2]; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = 0 at this; omega
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = k - 1 at this; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = k at this; omega
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = 2 * k - 1 at this; omega
            · have hv1 : (evenOptPerm k hk j).val =
                  if (j.val - k - 1) % 2 = 0 then k - 1 - (j.val - k - 1)
                  else 2 * k - 1 - (j.val - k - 1) :=
                evenOptVal_second_odd hk (by omega) j.isLt hkpar
              have hv2 : (evenOptPerm k hk (j + oneF)).val =
                  if (j.val - k) % 2 = 0 then k - 1 - (j.val - k)
                  else 2 * k - 1 - (j.val - k) := by
                rw [hj1]
                change evenOptVal k (j.val + 1) = _
                rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
                have hsub : j.val + 1 - k - 1 = j.val - k := by omega
                rw [hsub]
              rcases Nat.mod_two_eq_zero_or_one (j.val - k - 1) with hr | hr
              · have hr2 : (j.val - k) % 2 = 1 := by omega
                simp only [hr, ↓reduceIte] at hv1
                simp only [hr2, one_ne_zero, ↓reduceIte] at hv2
                refine ⟨evenOptPerm k hk j, evenOptPerm k hk (j + oneF), rfl,
                  ?_, ?_, ?_, ?_⟩
                · rw [Fin.lt_def, hv1, hv2]; omega
                · rw [hv1, hv2]; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = 0 at this; omega
                  · have := congrArg Fin.val h2; rw [hv2] at this
                    change 2 * k - 1 - (j.val - k) = 0 at this; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
                  · have := congrArg Fin.val h1; rw [hv1] at this
                    change k - 1 - (j.val - k - 1) = k at this; omega
                  · have v1 := congrArg Fin.val h1
                    have v2 := congrArg Fin.val h2
                    rw [hv1] at v1; rw [hv2] at v2
                    change k - 1 - (j.val - k - 1) = 2 * k - 1 at v1
                    change 2 * k - 1 - (j.val - k) = k at v2
                    omega
              · have hr2 : (j.val - k) % 2 = 0 := by omega
                simp only [hr, one_ne_zero, ↓reduceIte] at hv1
                simp only [hr2, ↓reduceIte] at hv2
                refine ⟨evenOptPerm k hk (j + oneF), evenOptPerm k hk j, Sym2.eq_swap,
                  ?_, ?_, ?_, ?_⟩
                · rw [Fin.lt_def, hv2, hv1]; omega
                · rw [hv1, hv2]; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = 0 at this; omega
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = k - 1 at this; omega
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = k at this; omega
                  · have := congrArg Fin.val h1; rw [hv2] at this
                    change k - 1 - (j.val - k) = 2 * k - 1 at this; omega
  · rintro (rfl | rfl | ⟨a, b, rfl, hab, hdiff, hne1, hne2⟩)
    · refine ⟨zeroF, ?_⟩
      have h1 : zeroF + oneF = oneF :=
        Fin.ext (by change (0 + 1) % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega))
      rw [h1, evenOptPerm_zero, evenOptPerm_one]
    · refine ⟨⟨k, by omega⟩, ?_⟩
      have h1 : (⟨k, by omega⟩ : Fin (2 * k)) + oneF = ⟨k + 1, by omega⟩ :=
        Fin.ext (by change (k + 1) % (2 * k) = k + 1; exact Nat.mod_eq_of_lt (by omega))
      rw [h1, evenOptPerm_k, evenOptPerm_k_add_one]
      split_ifs
      · rfl
      · exact Sym2.eq_swap
    · have ha_lt : a.val < 2 * k := a.isLt
      have hb_lt : b.val < 2 * k := b.isLt
      have hab_val : a.val < b.val := Fin.lt_def.mp hab
      rcases hdiff with hd | hd
      · have ha_ne0 : a.val ≠ 0 := fun ha0 ↦
          hne1 (sym2_mk_fin_eq ⟨ha0, by change b.val = k - 1; omega⟩)
        have ha_nek : a.val ≠ k := fun hak ↦
          hne2 (sym2_mk_fin_eq ⟨hak, by change b.val = 2 * k - 1; omega⟩)
        have ha_range : 1 ≤ a.val ∧ a.val ≤ k - 1 := by omega
        rcases Nat.mod_two_eq_zero_or_one a.val with ha_even | ha_odd
        · refine ⟨⟨2 * k - a.val, by omega⟩, ?_⟩
          have hj1 : (⟨2 * k - a.val, by omega⟩ : Fin (2 * k)) + oneF =
              ⟨2 * k - a.val + 1, by omega⟩ :=
            Fin.ext (by
              change (2 * k - a.val + 1) % (2 * k) = 2 * k - a.val + 1
              exact Nat.mod_eq_of_lt (by omega))
          rw [hj1]
          rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
          · have hv1 : (evenOptPerm k hk ⟨2 * k - a.val, by omega⟩).val = a.val := by
              change evenOptVal k (2 * k - a.val) = a.val
              rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
              have hr : (2 * k - a.val - k - 1) % 2 = 1 := by omega
              simp only [hr, one_ne_zero, ↓reduceIte]; omega
            have hv2 : (evenOptPerm k hk ⟨2 * k - a.val + 1, by omega⟩).val = b.val := by
              change evenOptVal k (2 * k - a.val + 1) = b.val
              rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
              have hr : (2 * k - a.val + 1 - k - 1) % 2 = 0 := by omega
              simp only [hr, ↓reduceIte]; omega
            exact sym2_mk_fin_eq ⟨hv1, hv2⟩
          · have hv1 : (evenOptPerm k hk ⟨2 * k - a.val, by omega⟩).val = a.val := by
              change evenOptVal k (2 * k - a.val) = a.val
              rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
              have hr : (2 * k - a.val - k - 1) % 2 = 0 := by omega
              simp only [hr, ↓reduceIte]; omega
            have hv2 : (evenOptPerm k hk ⟨2 * k - a.val + 1, by omega⟩).val = b.val := by
              change evenOptVal k (2 * k - a.val + 1) = b.val
              rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
              have hr : (2 * k - a.val + 1 - k - 1) % 2 = 1 := by omega
              simp only [hr, one_ne_zero, ↓reduceIte]; omega
            exact sym2_mk_fin_eq ⟨hv1, hv2⟩
        · refine ⟨⟨a.val, by omega⟩, ?_⟩
          have hj1 : (⟨a.val, by omega⟩ : Fin (2 * k)) + oneF = ⟨a.val + 1, by omega⟩ :=
            Fin.ext (by
              change (a.val + 1) % (2 * k) = a.val + 1
              exact Nat.mod_eq_of_lt (by omega))
          rw [hj1]
          have hv1 : (evenOptPerm k hk ⟨a.val, by omega⟩).val = b.val := by
            change evenOptVal k a.val = b.val
            rw [evenOptVal_first hk (by omega) (by omega)]
            have hr : (a.val - 1) % 2 = 0 := by omega
            simp only [hr, ↓reduceIte]; omega
          have hv2 : (evenOptPerm k hk ⟨a.val + 1, by omega⟩).val = a.val := by
            change evenOptVal k (a.val + 1) = a.val
            rw [evenOptVal_first hk (by omega) (by omega)]
            have hr : (a.val + 1 - 1) % 2 = 1 := by omega
            simp only [hr, one_ne_zero, ↓reduceIte]; omega
          exact sym2_mk_fin_swap_eq ⟨hv1, hv2⟩
      · have ha_range : a.val ≤ k - 2 := by omega
        rcases eq_or_ne a.val 0 with ha0 | ha_pos
        · refine ⟨⟨2 * k - 1, by omega⟩, ?_⟩
          have hj1 : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) + oneF = zeroF := by
            apply Fin.ext
            change (2 * k - 1 + 1) % (2 * k) = 0
            rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
          rw [hj1, evenOptPerm_zero]
          have hv1 : (evenOptPerm k hk ⟨2 * k - 1, by omega⟩).val = b.val := by
            change evenOptVal k (2 * k - 1) = b.val
            rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
            · rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
              have hr : (2 * k - 1 - k - 1) % 2 = 0 := by omega
              simp only [hr, ↓reduceIte]; omega
            · rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
              have hr : (2 * k - 1 - k - 1) % 2 = 1 := by omega
              simp only [hr, one_ne_zero, ↓reduceIte]; omega
          exact sym2_mk_fin_swap_eq ⟨hv1, ha0.symm⟩
        · rcases Nat.mod_two_eq_zero_or_one a.val with ha_even | ha_odd
          · refine ⟨⟨2 * k - 1 - a.val, by omega⟩, ?_⟩
            have hj1 : (⟨2 * k - 1 - a.val, by omega⟩ : Fin (2 * k)) + oneF =
                ⟨2 * k - a.val, by omega⟩ :=
              Fin.ext (by
                change (2 * k - 1 - a.val + 1) % (2 * k) = 2 * k - a.val
                rw [show 2 * k - 1 - a.val + 1 = 2 * k - a.val by omega]
                exact Nat.mod_eq_of_lt (by omega))
            rw [hj1]
            rcases Nat.mod_two_eq_zero_or_one k with hkpar | hkpar
            · have hv1 : (evenOptPerm k hk ⟨2 * k - 1 - a.val, by omega⟩).val = b.val := by
                change evenOptVal k (2 * k - 1 - a.val) = b.val
                rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
                have hr : (2 * k - 1 - a.val - k - 1) % 2 = 0 := by omega
                simp only [hr, ↓reduceIte]; omega
              have hv2 : (evenOptPerm k hk ⟨2 * k - a.val, by omega⟩).val = a.val := by
                change evenOptVal k (2 * k - a.val) = a.val
                rw [evenOptVal_second_even hk (by omega) (by omega) hkpar]
                have hr : (2 * k - a.val - k - 1) % 2 = 1 := by omega
                simp only [hr, one_ne_zero, ↓reduceIte]; omega
              exact sym2_mk_fin_swap_eq ⟨hv1, hv2⟩
            · have hv1 : (evenOptPerm k hk ⟨2 * k - 1 - a.val, by omega⟩).val = b.val := by
                change evenOptVal k (2 * k - 1 - a.val) = b.val
                rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
                have hr : (2 * k - 1 - a.val - k - 1) % 2 = 1 := by omega
                simp only [hr, one_ne_zero, ↓reduceIte]; omega
              have hv2 : (evenOptPerm k hk ⟨2 * k - a.val, by omega⟩).val = a.val := by
                change evenOptVal k (2 * k - a.val) = a.val
                rw [evenOptVal_second_odd hk (by omega) (by omega) hkpar]
                have hr : (2 * k - a.val - k - 1) % 2 = 0 := by omega
                simp only [hr, ↓reduceIte]; omega
              exact sym2_mk_fin_swap_eq ⟨hv1, hv2⟩
          · refine ⟨⟨a.val + 1, by omega⟩, ?_⟩
            have hj1 : (⟨a.val + 1, by omega⟩ : Fin (2 * k)) + oneF =
                ⟨a.val + 2, by omega⟩ :=
              Fin.ext (by
                change (a.val + 1 + 1) % (2 * k) = a.val + 2
                exact Nat.mod_eq_of_lt (by omega))
            rw [hj1]
            have hv1 : (evenOptPerm k hk ⟨a.val + 1, by omega⟩).val = a.val := by
              change evenOptVal k (a.val + 1) = a.val
              rw [evenOptVal_first hk (by omega) (by omega)]
              have hr : (a.val + 1 - 1) % 2 = 1 := by omega
              simp only [hr, one_ne_zero, ↓reduceIte]; omega
            have hv2 : (evenOptPerm k hk ⟨a.val + 2, by omega⟩).val = b.val := by
              change evenOptVal k (a.val + 2) = b.val
              rw [evenOptVal_first hk (by omega) (by omega)]
              have hr : (a.val + 2 - 1) % 2 = 0 := by omega
              simp only [hr, ↓reduceIte]; omega
            exact sym2_mk_fin_eq ⟨hv1, hv2⟩

private lemma mem_cycleGraph_edgeSet_even (k : ℕ) (hk : 2 ≤ k) {e : Sym2 (Fin (2 * k))} :
    e ∈ (cycleGraph (2 * k)).edgeSet ↔ ∃ j : Fin (2 * k), e = s(j, j + ⟨1, by omega⟩) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hone : (1 : Fin (2 * k)) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < 2 * k))
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet]
  constructor
  · intro huv
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact ⟨u, by rw [hone]⟩
    · exact ⟨v, by rw [hone, Sym2.eq_swap]⟩
  · rintro ⟨j, hj⟩
    have hadj : (cycleGraph (2 * k)).Adj j (j + ⟨1, by omega⟩) := by
      rw [← hone]
      exact TauCeti.cycleGraph_adj_add_one (by omega) j
    rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hadj
    · rw [h1, h2]; exact hadj.symm

/-- `Sym2.map` preserves injectivity. -/
theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Injective f) :
    Injective (Sym2.map f) := by
  intro x y hxy
  induction x using Sym2.ind with | _ a b =>
  induction y using Sym2.ind with | _ c d =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hf h1, hf h2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hf h1, hf h2⟩)

/-- An unordered pair `e` belongs to `(cycleGraph (2 * k)).edgeSet` iff its image under
`evenOptPerm k hk` belongs to `isEvenOptChord k hk`. -/
theorem mem_cycleGraph_edgeSet_iff_isEvenOptChord (k : ℕ) (hk : 2 ≤ k)
    {e : Sym2 (Fin (2 * k))} :
    e ∈ (cycleGraph (2 * k)).edgeSet ↔
      isEvenOptChord k hk (Sym2.map (evenOptPerm k hk) e) := by
  have hrange := range_cycleEdge_map_evenOptPerm k hk
  rw [mem_cycleGraph_edgeSet_even k hk]
  constructor
  · rintro ⟨j, rfl⟩
    have hmem : s(evenOptPerm k hk j, evenOptPerm k hk (j + ⟨1, by omega⟩)) ∈
        range (fun i : Fin (2 * k) ↦
          s(evenOptPerm k hk i, evenOptPerm k hk (i + ⟨1, by omega⟩))) :=
      ⟨j, rfl⟩
    rw [hrange] at hmem
    simpa only [Set.mem_ofPred_eq, Sym2.map_mk] using hmem
  · intro hmem
    have hmem' : Sym2.map (evenOptPerm k hk) e ∈
        range (fun i : Fin (2 * k) ↦
          s(evenOptPerm k hk i, evenOptPerm k hk (i + ⟨1, by omega⟩))) := by
      rw [hrange]
      exact hmem
    obtain ⟨j, hj⟩ := hmem'
    refine ⟨j, ?_⟩
    dsimp only at hj
    rw [← Sym2.map_mk] at hj
    exact sym2_map_injective (evenOptPerm k hk).injective hj.symm

end EvenOptPerm

end Papers.arxiv_2208_02324

end
