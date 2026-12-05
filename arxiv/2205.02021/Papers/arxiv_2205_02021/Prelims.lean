module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwanath R. Singireddy, Manjanna Basappa,
   "Max-Min $k$-Dispersion on a Convex Polygon", arXiv:2205.02021,
   https://arxiv.org/abs/2205.02021. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02021.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries: Observations 3.1 and 3.2

This module formalizes Section 3 (`Preliminaries`) of Singireddy and Basappa,
*"Max-Min $k$-Dispersion on a Convex Polygon"* (`arXiv:2205.02021`, `main.tex:571-603`):

* **Observation 3.1** (, `main.tex:582-584`): for a `k`-vertex inscribed
  polygon `Δ` whose vertices coincide with vertices of `P` (`2 ≤ k ≤ n`), the maximum packing
  radius satisfies `r_max = δ(Δ) / 2` if and only if `δ(Δ)` is maximized over all `k`-vertex
  inscribed vertex subsets of `P`.
* **Observation 3.2** (, `main.tex:596-598`): `2 * r_max ∈ C'`,
  `|C| = n * (n - 2)` (for `n ≥ 3`), and `|C'| ≤ |C| = O(n²)`.
* **Source note witness (`observation_3_2_literal_eq_false`)**: the literal equality `|C| = |C'|`
  stated in `main.tex:597` fails whenever pairwise distances repeat; on the strictly convex unit
  square (`n = 4`), `|C| = 8` while `|C'| = 2`.

## Main results

* `observation_3_1`: Observation 3.1.
* `observation_3_2_mem`: `2 * rMax P k ∈ distSet P` for `2 ≤ k ≤ n` and `3 ≤ n`.
* `edgeChordPairs_card`: `(edgeChordPairs n).card = n * (n - 2)` for `3 ≤ n`.
* `observation_3_2_card_le`: `(distSet P).card ≤ (edgeChordPairs n).card` and
  `(distSet P).card ≤ n * (n - 2)`.
* `observation_3_2_literal_eq_false`: concrete refutation of literal `|C| = |C'|` on
  `unitSquarePolygon`.
-/

public section

namespace Papers.arxiv_2205_02021

/-- **Observation 3.1** (, `main.tex:582-584`):
given a convex `n`-gon `P`, an integer `k` with `2 ≤ k ≤ n`, and a `k`-element vertex subset `S`
(representing the inscribed `k`-gon `Δ`), we have `rMax P k = minPairDist P S / 2` if and only if
`S` maximizes `minPairDist P` among all `k`-element vertex subsets of `P`. -/
theorem observation_3_1 {n k : ℕ} (P : Polygon Plane n) (_hk : 2 ≤ k) (hkn : k ≤ n)
    (S : Finset (Fin n)) (hS : S.card = k) :
    rMax P k = minPairDist P S / 2 ↔
      ∀ T : Finset (Fin n), T.card = k → minPairDist P T ≤ minPairDist P S := by
  constructor
  · intro heq T hT
    have hle : minPairDist P T / 2 ≤ rMax P k := minPairDist_div_two_le_rMax P hT
    linarith
  · intro hmax
    have hle1 : minPairDist P S / 2 ≤ rMax P k := minPairDist_div_two_le_rMax P hS
    obtain ⟨T, hTcard, hTopt⟩ := exists_optimal_subset P hkn
    have hle2 : minPairDist P T ≤ minPairDist P S := hmax T hTcard
    linarith

/-- **Observation 3.2 (membership)** (, `main.tex:596-598`):
for any `n`-gon `P` with `3 ≤ n` and `2 ≤ k ≤ n`, the optimal dispersion distance `2 * rMax P k`
belongs to the set `C' = distSet P` of distinct pairwise distances of edges and chords. -/
theorem observation_3_2_mem {n k : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    2 * rMax P k ∈ distSet P := by
  obtain ⟨S, hScard, hSopt⟩ := exists_optimal_subset P hkn
  have h2r : 2 * rMax P k = minPairDist P S := by linarith
  rw [h2r]
  have hmem := minPairDist_mem_pairDists P (by omega : 2 ≤ S.card)
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
  obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hp
  rw [← hpeq]
  exact dist_mem_distSet P hn hne

/-- The cardinality of the edge-and-chord set `C = edgeChordPairs n` is `n * (n - 2)` for `3 ≤ n`
(`main.tex:594`). -/
theorem edgeChordPairs_card {n : ℕ} (hn : 3 ≤ n) :
    (edgeChordPairs n).card = n * (n - 2) := by
  have hfiber : ∀ i : Fin n,
      ((edgeChordPairs n).filter fun p => p.1 = i).card = n - 2 := by
    intro i
    set prev : Fin n := ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hprev_ne : prev ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      change ((i : ℕ) + n - 1) % n = (i : ℕ) at hval
      have hi := i.isLt
      by_cases hi0 : (i : ℕ) = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have h1 : (i : ℕ) + n - 1 = ((i : ℕ) - 1) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hbij : ((edgeChordPairs n).filter fun p => p.1 = i).card =
        ((Finset.univ : Finset (Fin n)) \ {i, prev}).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, mem_edgeChordPairs] at hp
        obtain ⟨hp_cond, hp1⟩ := hp
        rw [hp1] at hp_cond
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        have hi := i.isLt
        have hj := p.2.isLt
        have hprev_val : (prev : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
          change ((i : ℕ) + n - 1) % n = _
          split_ifs with h0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          · have h1 : (i : ℕ) + n - 1 = ((i : ℕ) - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hne_i : ¬ p.2 = i ↔ (p.2 : ℕ) ≠ (i : ℕ) :=
          ⟨fun h hv => h (Fin.ext hv), fun h he => h (congrArg Fin.val he)⟩
        have hne_prev : ¬ p.2 = prev ↔ (p.2 : ℕ) ≠ (prev : ℕ) :=
          ⟨fun h hv => h (Fin.ext hv), fun h he => h (congrArg Fin.val he)⟩
        rw [hne_i, hne_prev, hprev_val]
        by_cases hi0 : (i : ℕ) = 0
        · simp only [hi0, ↓reduceIte, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < n)] at hp_cond ⊢
          rcases hp_cond with ⟨h1, h2⟩ | h3 <;> omega
        · simp only [hi0, ↓reduceIte]
          by_cases hilast : (i : ℕ) = n - 1
          · have hmod : ((i : ℕ) + 1) % n = 0 := by
              rw [hilast, Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [hmod] at hp_cond
            rcases hp_cond with ⟨h1, h2⟩ | h3 <;> omega
          · have hmod : ((i : ℕ) + 1) % n = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hp_cond
            rcases hp_cond with ⟨h1, h2⟩ | h3 <;> omega
      · intro p1 hp1 p2 hp2 h2
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h2
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hj
        refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_edgeChordPairs, and_true]
        have hi := i.isLt
        have hjlt := j.isLt
        have hne_i : (j : ℕ) ≠ (i : ℕ) := fun hv => hj.1 (Fin.ext hv)
        have hne_prev : (j : ℕ) ≠ (prev : ℕ) := fun hv => hj.2 (Fin.ext hv)
        have hprev_val : (prev : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
          change ((i : ℕ) + n - 1) % n = _
          split_ifs with h0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          · have h1 : (i : ℕ) + n - 1 = ((i : ℕ) - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev_val] at hne_prev
        by_cases hi0 : (i : ℕ) = 0
        · simp only [hi0, ↓reduceIte] at hne_prev ⊢
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
          by_cases hj1 : (j : ℕ) = 1
          · exact Or.inr hj1
          · exact Or.inl (by omega)
        · simp only [hi0, ↓reduceIte] at hne_prev
          by_cases hilast : (i : ℕ) = n - 1
          · have hmod : ((i : ℕ) + 1) % n = 0 := by
              rw [hilast, Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [hmod]
            by_cases hj0 : (j : ℕ) = 0
            · exact Or.inr hj0
            · exact Or.inl (by omega)
          · have hmod : ((i : ℕ) + 1) % n = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            by_cases hjsucc : (j : ℕ) = (i : ℕ) + 1
            · exact Or.inr hjsucc
            · exact Or.inl (by omega)
    rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hprev_ne.symm]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset (Fin n)))
    (fun _ _ => Finset.mem_univ _)]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Observation 3.2 (sharp cardinality bound)** (, `main.tex:596-598`):
the set `C' = distSet P` of distinct pairwise distances has size at most `|C| = n * (n - 2)`
(hence `O(n²)`). -/
theorem observation_3_2_card_le {n : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n) :
    (distSet P).card ≤ (edgeChordPairs n).card ∧ (distSet P).card ≤ n * (n - 2) := by
  have h1 : (distSet P).card ≤ (edgeChordPairs n).card := Finset.card_image_le
  exact ⟨h1, by rwa [edgeChordPairs_card hn] at h1⟩

/-- **Source note witness for Observation 3.2 (`main.tex:597`)**:
the literal equality `|C| = |C'|` fails on the strictly convex unit square (`n = 4`), where
`|C| = 8` while `|C'| = 2` (the only distinct distances are `1` and `√2`). -/
theorem observation_3_2_literal_eq_false :
    ∃ (P : Polygon Plane 4), IsStrictlyConvexCW P ∧
      (edgeChordPairs 4).card = 8 ∧ (distSet P).card = 2 ∧
      (edgeChordPairs 4).card ≠ (distSet P).card := by
  have h8 : (edgeChordPairs 4).card = 8 := edgeChordPairs_card (n := 4) (by decide)
  have hcard2 : (distSet unitSquarePolygon).card = 2 := by
    have hset : distSet unitSquarePolygon = {1, Real.sqrt 2} := by
      ext d
      rw [mem_distSet]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, j⟩, hp, rfl⟩
        rw [mem_edgeChordPairs] at hp
        have hne : i ≠ j := by
          intro h; subst h; simp at hp; omega
        exact unitSquarePolygon_dist_eq_one_or_sqrt_two hne
      · rintro (rfl | rfl)
        · refine ⟨(0, 1), mem_edgeChordPairs.mpr (by decide), unitSquarePolygon_dist_zero_one⟩
        · refine ⟨(0, 2), mem_edgeChordPairs.mpr (by decide), unitSquarePolygon_dist_zero_two⟩
    rw [hset, Finset.card_pair]
    intro h
    have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨unitSquarePolygon, unitSquarePolygon_isStrictlyConvexCW, h8, hcard2, by omega⟩

end Papers.arxiv_2205_02021
