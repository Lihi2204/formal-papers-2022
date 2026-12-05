module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import CslibFrontier.Computability.Communication.Randomized
import Papers.arxiv_2208_00029.QuantumOps
import Papers.arxiv_2208_00029.QuantumRepeat
import Papers.arxiv_2208_00029.QuantumVerify
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision-to-Search Reduction from `BiCol_N` to `BiPHP^{2N}_N` (Theorem 10)

This module formalizes Theorem 10 (`thm:reduction2search`, `collision.tex:341-359`) together with
its entanglement-assisted quantum counterparts and 0-qubit/0-bit lower bounds:

1. **Planted-shuffle symmetry (`plantedShuffle_oneToOne_le`, `plantedShuffle_twoToOne_ge`)**:
   Appending `N = 2 ^ (2 * m)` planted half-numbers ranging bijectively over `{0, 1}^{2m}` and
   applying a uniform random permutation `π : Equiv.Perm (Fin (2 * N))` maps 1-to-1 inputs to
   inputs with zero original-original collisions and maps 2-to-1 inputs to inputs where every
   colliding value has a 3-element fiber (2 original, 1 planted). By cyclic 3-cycle symmetry on
   each fiber, conditioned on any valid collision, both indices are original with probability `1/3`.
2. **Classical Theorem 10 (`biCol_rand_le_biPHP`)**:
   `R_{1/3}(BiCol_N) ≤ 5 * R_{1/3}(BiPHP^{2N}_N) + 10` (literal `O(d)` cost via 2-bit verification
   and 5-trial OR repetition).
3. **Quantum Theorem 10 at error `1 / 5` (`biCol_quantum_le_biPHP_one_fifth`)**:
   `Q*_{1/3}(BiCol_N) ≤ 750 * (Q*_{1/5}(BiPHP^{2N}_N) + 1)` (pure `O(q)` cost via 0-qubit
   `comapMixMap` and 750-trial threshold repetition).
4. **Unconditional `ε = 1 / 3` quantum search reduction (`biCol_quantum_le_biPHP_one_third`)**:
   `Q*_{1/3}(BiCol_N) ≤ 5 * Q*_{1/3}(BiPHP^{2N}_N) + 40 * m + 40` (using `verifyPred` to eliminate
   false positives, followed by planted shuffle and 5-trial OR repetition).
5. **Non-triviality (`one_le_biPHP_quantum_ecomplexity`, `one_le_biCol_rand_ecomplexity`,
   `one_le_biCol_quantum_ecomplexity`)**: for all `m ≥ 1`, `BiPHP^{2N}_N` and `BiCol_N` require at
   least 1 bit/qubit of communication at error `1 / 3`.

## Main results

* `Papers.arxiv_2208_00029.biCol_rand_le_biPHP`: classical Theorem 10
  (`R_{1/3}(BiCol) ≤ 5 * R_{1/3}(BiPHP) + 10`).
* `Papers.arxiv_2208_00029.biCol_quantum_le_biPHP_one_fifth`: quantum Theorem 10 at error `1 / 5`.
* `Papers.arxiv_2208_00029.biCol_quantum_le_biPHP_one_third`: unconditional `ε = 1 / 3` quantum
  reduction used to deduce Theorem 2 at error `1 / 3`.
* `Papers.arxiv_2208_00029.one_le_biPHP_quantum_ecomplexity`: 0-qubit impossibility for `BiPHP`.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Cslib.Probability Finset

/-- Decidability of the bipartite pigeonhole collision predicate `biPHPRel`. -/
private local instance instDecidableBiPHPRel {N m : ℕ} {x y : Fin N → BitString m}
    {p : Fin N × Fin N} : Decidable (biPHPRel N m x y p) :=
  inferInstanceAs (Decidable (p.1 ≠ p.2 ∧ concatHalf x y p.1 = concatHalf x y p.2))

/-! ### Part 1: Planted-shuffle construction and 3-cycle symmetry -/

/-- The `k`-th planted Alice half-number in `collision.tex:348`, ranging bijectively (together with
`plantedB`) over all `2m`-bit strings. -/
@[expose] def plantedA (m : ℕ) (k : Fin (2 ^ (2 * m))) : BitString m :=
  BitString.fstBits ((BitString.equivFin (m + m)).symm (k.cast (by rw [two_mul])))

/-- The `k`-th planted Bob half-number in `collision.tex:348`. -/
@[expose] def plantedB (m : ℕ) (k : Fin (2 ^ (2 * m))) : BitString m :=
  BitString.sndBits ((BitString.equivFin (m + m)).symm (k.cast (by rw [two_mul])))

/-- Concatenating `plantedA` and `plantedB` yields a bijection
`Fin (2 ^ (2 * m)) → BitString (m + m)`. -/
private theorem concatHalf_planted_bijective (m : ℕ) :
    Function.Bijective (concatHalf (plantedA m) (plantedB m)) := by
  have heq : concatHalf (plantedA m) (plantedB m) =
      fun k => (BitString.equivFin (m + m)).symm (k.cast (by rw [two_mul])) := by
    funext k
    simp only [concatHalf_apply, plantedA, plantedB, BitString.append_fstBits_sndBits]
  rw [heq]
  exact (BitString.equivFin (m + m)).symm.bijective.comp
    (Fin.castOrderIso (by rw [two_mul])).bijective

/-- Alice's list of `2 * N` half-numbers obtained by appending the planted half-numbers to `x`. -/
@[expose] def appendPlantedA (m : ℕ) (x : Fin (2 ^ (2 * m)) → BitString m) :
    Fin (2 * 2 ^ (2 * m)) → BitString m :=
  fun i => if h : i.val < 2 ^ (2 * m) then x ⟨i.val, h⟩
    else plantedA m ⟨i.val - 2 ^ (2 * m), by omega⟩

/-- Bob's list of `2 * N` half-numbers obtained by appending the planted half-numbers to `y`. -/
@[expose] def appendPlantedB (m : ℕ) (y : Fin (2 ^ (2 * m)) → BitString m) :
    Fin (2 * 2 ^ (2 * m)) → BitString m :=
  fun i => if h : i.val < 2 ^ (2 * m) then y ⟨i.val, h⟩
    else plantedB m ⟨i.val - 2 ^ (2 * m), by omega⟩

/-- Alice's permuted input under `π : Equiv.Perm (Fin (2 * N))`. -/
@[expose] def shuffleA (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (x : Fin (2 ^ (2 * m)) → BitString m) : Fin (2 * 2 ^ (2 * m)) → BitString m :=
  fun i => appendPlantedA m x (π.symm i)

/-- Bob's permuted input under `π : Equiv.Perm (Fin (2 * N))`. -/
@[expose] def shuffleB (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (y : Fin (2 ^ (2 * m)) → BitString m) : Fin (2 * 2 ^ (2 * m)) → BitString m :=
  fun i => appendPlantedB m y (π.symm i)

/-- Predicate asserting that `p = (i, j)` is a pair of distinct shuffled indices both originating
from the original (unplanted) half of the input (`collision.tex:350-358`). -/
@[expose] def bothOrig (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (p : Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))) : Bool :=
  decide (p.1 ≠ p.2 ∧ (π.symm p.1).val < 2 ^ (2 * m) ∧ (π.symm p.2).val < 2 ^ (2 * m))

/-- On a 1-to-1 `BiCol_N` input, no pair of distinct original positions collides in the planted
shuffled list (`collision.tex:354`). -/
private theorem not_biPHPRel_of_isOneToOne_bothOrig {m : ℕ}
    {x y : Fin (2 ^ (2 * m)) → BitString m} (h1 : IsOneToOne (concatHalf x y))
    (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    {p : Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))} (hb : bothOrig m π p = true) :
    ¬biPHPRel (2 * 2 ^ (2 * m)) m (shuffleA m π x) (shuffleB m π y) p := by
  simp only [bothOrig, decide_eq_true_eq] at hb
  rcases hb with ⟨hne, hi, hj⟩
  rintro ⟨_, hcat⟩
  have hcat' : concatHalf x y ⟨(π.symm p.1).val, hi⟩ = concatHalf x y ⟨(π.symm p.2).val, hj⟩ := by
    simpa only [concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, hi, hj,
      ↓reduceDIte] using hcat
  have heq : (⟨(π.symm p.1).val, hi⟩ : Fin (2 ^ (2 * m))) = ⟨(π.symm p.2).val, hj⟩ :=
    isOneToOne_iff_injective.mp h1 hcat'
  have hval : (π.symm p.1).val = (π.symm p.2).val :=
    congrArg (Fin.val : Fin (2 ^ (2 * m)) → ℕ) heq
  exact hne (π.symm.injective (Fin.ext hval))

/-- Upper bound for any distribution family `prob` on 1-to-1 inputs: if every shuffled instance has
error at most `ε`, the average probability of outputting an original-original pair is
at most `ε`. -/
private theorem plantedShuffle_oneToOne_le {m : ℕ} {ε : ℝ}
    {x y : Fin (2 ^ (2 * m)) → BitString m} (h1 : IsOneToOne (concatHalf x y))
    (prob : (Fin (2 * 2 ^ (2 * m)) → BitString m) →
      (Fin (2 * 2 ^ (2 * m)) → BitString m) →
      (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))) → ℝ)
    (hnn : ∀ x' y' p, 0 ≤ prob x' y' p)
    (herr : ∀ x' y', ∑ p, (if biPHPRel (2 * 2 ^ (2 * m)) m x' y' p then 0 else prob x' y' p) ≤ ε) :
    (Fintype.card (Equiv.Perm (Fin (2 * 2 ^ (2 * m)))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))),
        ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
          prob (shuffleA m π x) (shuffleB m π y) p ≤ ε := by
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (2 * 2 ^ (2 * m)))) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))),
      ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
        prob (shuffleA m π x) (shuffleB m π y) p ≤ ε := by
    intro π
    calc ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
            prob (shuffleA m π x) (shuffleB m π y) p
        = ∑ p, (if bothOrig m π p = true then prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ p, (if biPHPRel (2 * 2 ^ (2 * m)) m (shuffleA m π x) (shuffleB m π y) p then 0
            else prob (shuffleA m π x) (shuffleB m π y) p) := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hb : bothOrig m π p = true
          · have hnot := not_biPHPRel_of_isOneToOne_bothOrig h1 π hb
            simp [hb, hnot]
          · simp only [eq_false hb, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact hnn _ _ _
      _ ≤ ε := herr _ _
  calc (Fintype.card (Equiv.Perm (Fin (2 * 2 ^ (2 * m)))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))),
          ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
            prob (shuffleA m π x) (shuffleB m π y) p
      ≤ (Fintype.card (Equiv.Perm (Fin (2 * 2 ^ (2 * m)))) : ℝ)⁻¹ *
        ∑ _π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))), ε := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hterm π) (by positivity)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Exact fiber structure of `appendPlanted` on a 2-to-1 `BiCol_N` input: every colliding pair
`(i, j)` in `(shuffleA m π x, shuffleB m π y)` has a unique third index `k ∉ {i, j}` with the same
concatenated value (`collision.tex:355`). -/
private theorem existsUnique_third_of_twoToOne {m : ℕ}
    {x y : Fin (2 ^ (2 * m)) → BitString m} (h2 : IsTwoToOne (concatHalf x y))
    (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    {i j : Fin (2 * 2 ^ (2 * m))} (hne : i ≠ j)
    (heq : concatHalf (shuffleA m π x) (shuffleB m π y) i =
      concatHalf (shuffleA m π x) (shuffleB m π y) j) :
    ∃! k : Fin (2 * 2 ^ (2 * m)),
      k ≠ i ∧ k ≠ j ∧
      concatHalf (shuffleA m π x) (shuffleB m π y) k =
        concatHalf (shuffleA m π x) (shuffleB m π y) i := by
  let N := 2 ^ (2 * m)
  let z₀ := concatHalf (appendPlantedA m x) (appendPlantedB m y)
  let v := z₀ (π.symm i)
  have hpi : z₀ (π.symm j) = v := heq.symm
  obtain ⟨kP, hkP⟩ := (concatHalf_planted_bijective m).2 v
  let idxP : Fin (2 * N) := ⟨N + kP.val, by omega⟩
  have hzP : z₀ idxP = v := by
    have hnot : ¬(N + kP.val < 2 ^ (2 * m)) := by omega
    have hsub : N + kP.val - 2 ^ (2 * m) = kP.val := by omega
    simp only [z₀, concatHalf_apply, appendPlantedA, appendPlantedB, idxP, hnot, ↓reduceDIte]
    simpa only [concatHalf_apply, hsub] using hkP
  have hplanted_unique : ∀ r : Fin (2 * N), ¬r.val < N → z₀ r = v → r = idxP := by
    intro r hr hzr
    have hr' : ¬r.val < 2 ^ (2 * m) := hr
    have hzr' : concatHalf (plantedA m) (plantedB m) ⟨r.val - 2 ^ (2 * m), by omega⟩ = v := by
      simpa only [z₀, concatHalf_apply, appendPlantedA, appendPlantedB, hr', ↓reduceDIte] using hzr
    have hkinj := (concatHalf_planted_bijective m).1 (hzr'.trans hkP.symm)
    have hval : r.val - 2 ^ (2 * m) = kP.val := congrArg (Fin.val : Fin (2 ^ (2 * m)) → ℕ) hkinj
    exact Fin.ext (by dsimp only [idxP, N] at hr ⊢; omega)
  have horig_ex : ∃ a : Fin N, concatHalf x y a = v := by
    by_cases hi : (π.symm i).val < N
    · have hi' : (π.symm i).val < 2 ^ (2 * m) := hi
      exact ⟨⟨(π.symm i).val, hi⟩, by
        simp only [v, z₀, concatHalf_apply, appendPlantedA, appendPlantedB, hi', ↓reduceDIte]⟩
    · by_cases hj : (π.symm j).val < N
      · have hj' : (π.symm j).val < 2 ^ (2 * m) := hj
        exact ⟨⟨(π.symm j).val, hj⟩, by
          simpa only [z₀, concatHalf_apply, appendPlantedA, appendPlantedB, hj', ↓reduceDIte] using
            hpi⟩
      · exfalso
        have h1 := hplanted_unique (π.symm i) hi rfl
        have h2' := hplanted_unique (π.symm j) hj hpi
        exact hne (π.symm.injective (h1.trans h2'.symm))
  obtain ⟨a₀, ha₀⟩ := horig_ex
  have hcard_orig : (Finset.univ.filter fun a : Fin N => concatHalf x y a = v).card = 2 := by
    rw [← ha₀]; exact h2 a₀
  have hcard_z₀ : (Finset.univ.filter fun r : Fin (2 * N) => z₀ r = v).card = 3 := by
    let F := Finset.univ.filter fun r : Fin (2 * N) => z₀ r = v
    have hsplit : F = insert idxP (F.filter fun r => r.val < N) := by
      ext r
      simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hzr
        by_cases hr : r.val < N
        · exact Or.inr ⟨hzr, hr⟩
        · exact Or.inl (hplanted_unique r hr hzr)
      · rintro (rfl | ⟨hzr, _⟩)
        · exact hzP
        · exact hzr
    have hnotmem : idxP ∉ F.filter fun r => r.val < N := by
      simp [idxP]
    have hbij : (F.filter fun r => r.val < N).card =
        (Finset.univ.filter fun a : Fin N => concatHalf x y a = v).card := by
      refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
      · intro r hr
        have ⟨hzr, hlt⟩ := Finset.mem_filter.mp hr
        have hzr' := (Finset.mem_filter.mp hzr).2
        have hlt' : r.val < 2 ^ (2 * m) := hlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa only [z₀, concatHalf_apply, appendPlantedA, appendPlantedB, hlt', ↓reduceDIte] using
          hzr'
      · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
      · intro a ha
        have hza := (Finset.mem_filter.mp ha).2
        have halt : a.val < 2 ^ (2 * m) := a.isLt
        refine ⟨⟨a.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, a.isLt, and_true]
        simpa only [z₀, concatHalf_apply, appendPlantedA, appendPlantedB, halt, ↓reduceDIte] using
          hza
    change F.card = 3
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, hbij, hcard_orig]
  let G := Finset.univ.filter fun r : Fin (2 * N) =>
    concatHalf (shuffleA m π x) (shuffleB m π y) r =
      concatHalf (shuffleA m π x) (shuffleB m π y) i
  have hcardG : G.card = 3 := by
    have hbij : G.card = (Finset.univ.filter fun r : Fin (2 * N) => z₀ r = v).card := by
      refine Finset.card_bij (fun r _ => π.symm r) ?_ ?_ ?_
      · intro r hr
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ h; exact π.symm.injective h
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨π r, ?_, π.symm_apply_apply r⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        change z₀ (π.symm (π r)) = v
        rwa [π.symm_apply_apply]
    rw [hbij, hcard_z₀]
  have hiG : i ∈ G := by simp [G]
  have hjG : j ∈ G := by simp [G, heq]
  have hcard_rem : ((G.erase i).erase j).card = 1 := by
    have hj_in : j ∈ G.erase i := Finset.mem_erase.mpr ⟨hne.symm, hjG⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hiG, hcardG]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_rem
  refine ⟨k, ?_, ?_⟩
  · have hmem : k ∈ (G.erase i).erase j := hk ▸ Finset.mem_singleton_self k
    rw [Finset.mem_erase, Finset.mem_erase] at hmem
    exact ⟨hmem.2.1, hmem.1, (Finset.mem_filter.mp hmem.2.2).2⟩
  · intro k' ⟨hk'i, hk'j, hk'eq⟩
    have hmem : k' ∈ (G.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hk'j, Finset.mem_erase.mpr ⟨hk'i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'eq⟩⟩⟩
    rw [hk, Finset.mem_singleton] at hmem
    exact hmem

/-- Among the 3 indices `{i, j, k}` of a colliding value fiber on a 2-to-1 input, exactly 1 is
planted (`≥ N`) and 2 are original (`< N`). -/
private theorem exactly_one_planted_of_triple {m : ℕ}
    {x y : Fin (2 ^ (2 * m)) → BitString m} (h2 : IsTwoToOne (concatHalf x y))
    (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    {i j k : Fin (2 * 2 ^ (2 * m))} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (heq_j : concatHalf (shuffleA m π x) (shuffleB m π y) j =
      concatHalf (shuffleA m π x) (shuffleB m π y) i)
    (heq_k : concatHalf (shuffleA m π x) (shuffleB m π y) k =
      concatHalf (shuffleA m π x) (shuffleB m π y) i) :
    ((π.symm i).val < 2 ^ (2 * m) ∧ (π.symm j).val < 2 ^ (2 * m) ∧ ¬(π.symm k).val < 2 ^ (2 * m)) ∨
    ((π.symm k).val < 2 ^ (2 * m) ∧ (π.symm i).val < 2 ^ (2 * m) ∧ ¬(π.symm j).val < 2 ^ (2 * m)) ∨
    ((π.symm j).val < 2 ^ (2 * m) ∧ (π.symm k).val < 2 ^ (2 * m) ∧
      ¬(π.symm i).val < 2 ^ (2 * m)) := by
  let N := 2 ^ (2 * m)
  let v := concatHalf (shuffleA m π x) (shuffleB m π y) i
  have hno_two_planted : ∀ r₁ r₂ : Fin (2 * N), r₁ ≠ r₂ →
      concatHalf (shuffleA m π x) (shuffleB m π y) r₁ = v →
      concatHalf (shuffleA m π x) (shuffleB m π y) r₂ = v →
      ¬(¬(π.symm r₁).val < N ∧ ¬(π.symm r₂).val < N) := by
    rintro r₁ r₂ hrne hr1 hr2 ⟨h1, h2'⟩
    have h1a : ¬(π.symm r₁).val < 2 ^ (2 * m) := h1
    have h2a : ¬(π.symm r₂).val < 2 ^ (2 * m) := h2'
    have h1' : concatHalf (plantedA m) (plantedB m) ⟨(π.symm r₁).val - 2 ^ (2 * m), by omega⟩ =
        v := by
      simpa only [concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, h1a,
        ↓reduceDIte] using hr1
    have h2'' : concatHalf (plantedA m) (plantedB m) ⟨(π.symm r₂).val - 2 ^ (2 * m), by omega⟩ =
        v := by
      simpa only [concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, h2a,
        ↓reduceDIte] using hr2
    have hkinj := (concatHalf_planted_bijective m).1 (h1'.trans h2''.symm)
    have hval : (π.symm r₁).val - 2 ^ (2 * m) = (π.symm r₂).val - 2 ^ (2 * m) :=
      congrArg (Fin.val : Fin (2 ^ (2 * m)) → ℕ) hkinj
    exact hrne (π.symm.injective (Fin.ext (by omega)))
  have hno_three_orig : ¬((π.symm i).val < N ∧ (π.symm j).val < N ∧ (π.symm k).val < N) := by
    rintro ⟨hi, hj, hk⟩
    have hi' : (π.symm i).val < 2 ^ (2 * m) := hi
    have hj' : (π.symm j).val < 2 ^ (2 * m) := hj
    have hk' : (π.symm k).val < 2 ^ (2 * m) := hk
    let ai : Fin N := ⟨(π.symm i).val, hi⟩
    let aj : Fin N := ⟨(π.symm j).val, hj⟩
    let ak : Fin N := ⟨(π.symm k).val, hk⟩
    have hvi : concatHalf x y ai = v := by
      simp only [v, ai, concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, hi',
        ↓reduceDIte]
    have hvj : concatHalf x y aj = v := by
      simpa only [v, aj, concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, hj',
        ↓reduceDIte] using heq_j
    have hvk : concatHalf x y ak = v := by
      simpa only [v, ak, concatHalf_apply, shuffleA, shuffleB, appendPlantedA, appendPlantedB, hk',
        ↓reduceDIte] using heq_k
    have haij : ai ≠ aj := fun h =>
      hij (π.symm.injective (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)))
    have haik : ai ≠ ak := fun h =>
      hki.symm (π.symm.injective (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)))
    have hajk : aj ≠ ak := fun h =>
      hkj.symm (π.symm.injective (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)))
    have hsub : ({ai, aj, ak} : Finset (Fin N)) ⊆
        Finset.univ.filter fun a => concatHalf x y a = concatHalf x y ai := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ha with rfl | rfl | rfl
      · rfl
      · exact hvj.trans hvi.symm
      · exact hvk.trans hvi.symm
    have hcard3 : ({ai, aj, ak} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [haij, haik]),
        Finset.card_insert_of_notMem (by simp [hajk]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, h2 ai] at hle
    omega
  by_cases hi : (π.symm i).val < N <;> by_cases hj : (π.symm j).val < N <;>
      by_cases hk : (π.symm k).val < N
  · exact absurd ⟨hi, hj, hk⟩ hno_three_orig
  · exact Or.inl ⟨hi, hj, hk⟩
  · exact Or.inr (Or.inl ⟨hk, hi, hj⟩)
  · exact absurd ⟨hj, hk⟩ (hno_two_planted j k hkj.symm heq_j heq_k)
  · exact Or.inr (Or.inr ⟨hj, hk, hi⟩)
  · exact absurd ⟨hi, hk⟩ (hno_two_planted i k hki.symm rfl heq_k)
  · exact absurd ⟨hi, hj⟩ (hno_two_planted i j hij rfl heq_j)
  · exact absurd ⟨hi, hj⟩ (hno_two_planted i j hij rfl heq_j)

/-- Helper 3-cycle `i ↦ j ↦ k ↦ i` fixing all other elements of `α`. -/
private def cycle3Perm {α : Type*} [DecidableEq α] (i j k : α) : Equiv.Perm α :=
  Equiv.swap i j * Equiv.swap j k

private theorem cycle3Perm_apply_of_distinct {α : Type*} [DecidableEq α] {i j k : α}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (cycle3Perm i j k).symm i = k ∧
    (cycle3Perm i j k).symm j = i ∧
    (cycle3Perm i j k).symm k = j ∧
    (∀ r, r ≠ i → r ≠ j → r ≠ k → (cycle3Perm i j k).symm r = r) := by
  have hsymm : (cycle3Perm i j k).symm = Equiv.swap j k * Equiv.swap i j := by
    simp [cycle3Perm, Equiv.Perm.mul_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsymm, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · rw [hsymm, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hki.symm]
  · rw [hsymm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_right]
  · intro r hri hrj hrk
    rw [hsymm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri hrj,
      Equiv.swap_apply_of_ne_of_ne hrj hrk]

private theorem cycle3Perm_cube {α : Type*} [DecidableEq α] {i j k : α}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    cycle3Perm i j k * (cycle3Perm i j k * cycle3Perm i j k) = 1 := by
  have ⟨h1, h2, h3, h4⟩ := cycle3Perm_apply_of_distinct hij hki hkj
  rw [← inv_inj, inv_one, mul_inv_rev, mul_inv_rev]
  ext r
  simp only [Equiv.Perm.inv_def, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hri : r = i
  · subst hri; simp [h1, h2, h3]
  · by_cases hrj : r = j
    · subst hrj; simp [h1, h2, h3]
    · by_cases hrk : r = k
      · subst hrk; simp [h1, h2, h3]
      · simp [h4 r hri hrj hrk]

/-- Key symmetry lower bound for 2-to-1 inputs (`collision.tex:355`): for ANY family of output
distributions `prob` solving `BiPHP^{2N}_N` with error at most `ε`, the uniform average over `π` of
the probability of outputting a valid original-original collision is at least `(1 - ε) / 3`. -/
private theorem plantedShuffle_twoToOne_ge {m : ℕ} {ε : ℝ}
    {x y : Fin (2 ^ (2 * m)) → BitString m} (h2 : IsTwoToOne (concatHalf x y))
    (prob : (Fin (2 * 2 ^ (2 * m)) → BitString m) →
      (Fin (2 * 2 ^ (2 * m)) → BitString m) →
      (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))) → ℝ)
    (hsum1 : ∀ x' y', ∑ p, prob x' y' p = 1)
    (herr : ∀ x' y', ∑ p, (if biPHPRel (2 * 2 ^ (2 * m)) m x' y' p then 0 else prob x' y' p) ≤ ε) :
    (1 - ε) / 3 ≤
      (Fintype.card (Equiv.Perm (Fin (2 * 2 ^ (2 * m)))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))),
          ∑ p, (if biPHPRel (2 * 2 ^ (2 * m)) m (shuffleA m π x) (shuffleB m π y) p ∧
              bothOrig m π p = true then prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
  classical
  let N := 2 ^ (2 * m)
  let Ω := Equiv.Perm (Fin (2 * N))
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  -- Core fiber-symmetry identity: for every fixed pair `p = (i, j)`,
  -- `3 * ∑ π, 1[valid ∧ bothOrig] * prob = ∑ π, 1[valid] * prob`.
  have hsym : ∀ p : Fin (2 * N) × Fin (2 * N),
      3 * ∑ π : Ω, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p ∧
          bothOrig m π p = true then prob (shuffleA m π x) (shuffleB m π y) p else 0) =
      ∑ π : Ω, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then
          prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hfalse : ∀ π : Ω, ¬biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) (i, i) :=
        fun _ ⟨h, _⟩ => h rfl
      simp [hfalse]
    · let V := Finset.univ.filter fun π : Ω =>
        biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) (i, j)
      have hV_third : ∀ π ∈ V, ∃! k : Fin (2 * N), k ≠ i ∧ k ≠ j ∧
          concatHalf (shuffleA m π x) (shuffleB m π y) k =
            concatHalf (shuffleA m π x) (shuffleB m π y) i := fun π hπ =>
        existsUnique_third_of_twoToOne h2 π hij (Finset.mem_filter.mp hπ).2.2
      let kOf (π : Ω) : Fin (2 * N) :=
        if hπ : π ∈ V then Classical.choose (hV_third π hπ) else i
      have hkOf_spec : ∀ π ∈ V, kOf π ≠ i ∧ kOf π ≠ j ∧
          concatHalf (shuffleA m π x) (shuffleB m π y) (kOf π) =
            concatHalf (shuffleA m π x) (shuffleB m π y) i := fun π hπ => by
        simp only [kOf, hπ, ↓reduceDIte]
        exact (Classical.choose_spec (hV_third π hπ)).1
      have hkOf_uniq : ∀ π ∈ V, ∀ k', k' ≠ i ∧ k' ≠ j ∧
          concatHalf (shuffleA m π x) (shuffleB m π y) k' =
            concatHalf (shuffleA m π x) (shuffleB m π y) i → k' = kOf π := fun π hπ k' hk' => by
        simp only [kOf, hπ, ↓reduceDIte]
        exact (Classical.choose_spec (hV_third π hπ)).2 k' hk'
      let step (π : Ω) : Ω := cycle3Perm i j (kOf π) * π
      have hpres_AB : ∀ π ∈ V,
          shuffleA m (step π) x = shuffleA m π x ∧ shuffleB m (step π) y = shuffleB m π y := by
        intro π hπ
        have ⟨hki, hkj, hkeq⟩ := hkOf_spec π hπ
        have hjeq : concatHalf (shuffleA m π x) (shuffleB m π y) j =
            concatHalf (shuffleA m π x) (shuffleB m π y) i :=
          (Finset.mem_filter.mp hπ).2.2.symm
        have ⟨h1, h2', h3, h4⟩ := cycle3Perm_apply_of_distinct hij hki hkj
        have hAB_j := (concatHalf_eq_iff _ _ j i).mp hjeq
        have hAB_k := (concatHalf_eq_iff _ _ (kOf π) i).mp hkeq
        have hsymm : ∀ r : Fin (2 * N),
            (step π).symm r = π.symm ((cycle3Perm i j (kOf π)).symm r) :=
          fun r => rfl
        constructor
        · funext r
          simp only [shuffleA, hsymm]
          by_cases hri : r = i
          · subst hri; rw [h1]; exact hAB_k.1
          · by_cases hrj : r = j
            · subst hrj; rw [h2']; exact hAB_j.1.symm
            · by_cases hrk : r = kOf π
              · subst hrk; rw [h3]; exact hAB_j.1.trans hAB_k.1.symm
              · rw [h4 r hri hrj hrk]
        · funext r
          simp only [shuffleB, hsymm]
          by_cases hri : r = i
          · subst hri; rw [h1]; exact hAB_k.2
          · by_cases hrj : r = j
            · subst hrj; rw [h2']; exact hAB_j.2.symm
            · by_cases hrk : r = kOf π
              · subst hrk; rw [h3]; exact hAB_j.2.trans hAB_k.2.symm
              · rw [h4 r hri hrj hrk]
      have hstep_mem : ∀ π ∈ V, step π ∈ V := by
        intro π hπ
        have ⟨hA, hB⟩ := hpres_AB π hπ
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, hA, hB]
        exact (Finset.mem_filter.mp hπ).2
      have hkOf_step : ∀ π ∈ V, kOf (step π) = kOf π := by
        intro π hπ
        have ⟨hA, hB⟩ := hpres_AB π hπ
        have ⟨hki, hkj, hkeq⟩ := hkOf_spec π hπ
        exact (hkOf_uniq (step π) (hstep_mem π hπ) (kOf π)
          ⟨hki, hkj, by simpa [hA, hB] using hkeq⟩).symm
      have hstep3 : ∀ π ∈ V, step (step (step π)) = π := by
        intro π hπ
        have h1 : step π ∈ V := hstep_mem π hπ
        have h2' : step (step π) ∈ V := hstep_mem (step π) h1
        have hk1 : kOf (step π) = kOf π := hkOf_step π hπ
        have hk2 : kOf (step (step π)) = kOf π := (hkOf_step (step π) h1).trans hk1
        have ⟨hki, hkj, _⟩ := hkOf_spec π hπ
        change cycle3Perm i j (kOf (step (step π))) *
            (cycle3Perm i j (kOf (step π)) * (cycle3Perm i j (kOf π) * π)) = π
        rw [hk2, hk1, ← mul_assoc (cycle3Perm i j (kOf π)) (cycle3Perm i j (kOf π)) π,
          ← mul_assoc (cycle3Perm i j (kOf π)) (cycle3Perm i j (kOf π) * cycle3Perm i j (kOf π)) π,
          cycle3Perm_cube hij hki hkj, one_mul]
      have hsum_step : ∀ F : Ω → ℝ,
          ∑ π ∈ V, F (step π) = ∑ π ∈ V, F π := fun F =>
        Finset.sum_bij (fun π _ => step π)
          (fun π hπ => hstep_mem π hπ)
          (fun π₁ hπ₁ π₂ hπ₂ h => by
            have h1 := congrArg (fun σ => step (step σ)) h
            rwa [hstep3 π₁ hπ₁, hstep3 π₂ hπ₂] at h1)
          (fun π hπ => ⟨step (step π), hstep_mem _ (hstep_mem π hπ), hstep3 π hπ⟩)
          (fun _ _ => rfl)
      have hrewL : ∑ π : Ω, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) (i, j) ∧
            bothOrig m π (i, j) = true then prob (shuffleA m π x) (shuffleB m π y) (i, j) else 0) =
          ∑ π ∈ V, (if bothOrig m π (i, j) = true then
            prob (shuffleA m π x) (shuffleB m π y) (i, j) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => by
          by_cases hv : biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) (i, j) <;> simp [hv]
      have hrewR : ∑ π : Ω, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) (i, j) then
            prob (shuffleA m π x) (shuffleB m π y) (i, j) else 0) =
          ∑ π ∈ V, prob (shuffleA m π x) (shuffleB m π y) (i, j) := by
        rw [Finset.sum_filter]
      rw [hrewL, hrewR]
      let G : Ω → ℝ := fun π =>
        if bothOrig m π (i, j) = true then prob (shuffleA m π x) (shuffleB m π y) (i, j) else 0
      have h3G : 3 * ∑ π ∈ V, G π =
          ∑ π ∈ V, (G π + G (step π) + G (step (step π))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_step (fun π => G (step π)),
          hsum_step G]
        ring
      rw [h3G]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hπ1 : step π ∈ V := hstep_mem π hπ
      have ⟨hA1, hB1⟩ := hpres_AB π hπ
      have ⟨hA2, hB2⟩ := hpres_AB (step π) hπ1
      have ⟨hki, hkj, hkeq⟩ := hkOf_spec π hπ
      have hjeq : concatHalf (shuffleA m π x) (shuffleB m π y) j =
          concatHalf (shuffleA m π x) (shuffleB m π y) i :=
        (Finset.mem_filter.mp hπ).2.2.symm
      have ⟨hc1, hc2, hc3, _⟩ := cycle3Perm_apply_of_distinct hij hki hkj
      have hk1 : kOf (step π) = kOf π := hkOf_step π hπ
      have hstep1_i : (step π).symm i = π.symm (kOf π) := by
        change π.symm ((cycle3Perm i j (kOf π)).symm i) = _; rw [hc1]
      have hstep1_j : (step π).symm j = π.symm i := by
        change π.symm ((cycle3Perm i j (kOf π)).symm j) = _; rw [hc2]
      have hstep2_i : (step (step π)).symm i = π.symm j := by
        change (step π).symm ((cycle3Perm i j (kOf (step π))).symm i) = _
        rw [hk1, hc1]
        change π.symm ((cycle3Perm i j (kOf π)).symm (kOf π)) = _
        rw [hc3]
      have hstep2_j : (step (step π)).symm j = π.symm (kOf π) := by
        change (step π).symm ((cycle3Perm i j (kOf (step π))).symm j) = _
        rw [hk1, hc2]
        exact hstep1_i
      have htri := exactly_one_planted_of_triple h2 π hij hki hkj hjeq hkeq
      simp only [G, hA2, hB2, hA1, hB1, bothOrig, hij, ne_eq, not_false_eq_true, true_and,
        hstep1_i, hstep1_j, hstep2_i, hstep2_j, decide_eq_true_eq]
      rcases htri with ⟨hi, hj, hk⟩ | ⟨hk, hi, hj⟩ | ⟨hj, hk, hi⟩
      · simp [hi, hj, hk]
      · simp [hi, hj, hk]
      · simp [hi, hj, hk]
  -- Sum `hsym` over all `p`, swap sums, and lower bound by `1 - ε`.
  have htot : 3 * ∑ π : Ω, ∑ p, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p ∧
        bothOrig m π p = true then prob (shuffleA m π x) (shuffleB m π y) p else 0) =
      ∑ π : Ω, ∑ p, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then
        prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hsym]
    rw [Finset.sum_comm]
  have hge_one : ∀ π : Ω, 1 - ε ≤
      ∑ p, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then
        prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
    intro π
    have hsplit : ∑ p, prob (shuffleA m π x) (shuffleB m π y) p =
        (∑ p, if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then
          prob (shuffleA m π x) (shuffleB m π y) p else 0) +
        (∑ p, if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then 0 else
          prob (shuffleA m π x) (shuffleB m π y) p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have h1 := hsum1 (shuffleA m π x) (shuffleB m π y)
    have he := herr (shuffleA m π x) (shuffleB m π y)
    linarith
  have hsum_ge : (Fintype.card Ω : ℝ) * (1 - ε) ≤
      ∑ π : Ω, ∑ p, (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p then
        prob (shuffleA m π x) (shuffleB m π y) p else 0) := by
    calc (Fintype.card Ω : ℝ) * (1 - ε) = ∑ _π : Ω, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun π _ => hge_one π
  rw [← htot] at hsum_ge
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul
  linarith

/-! ### Part 2: Classical Theorem 10 (`R_{1/3}(BiCol_N) ≤ 5 * R_{1/3}(BiPHP^{2N}_N) + 10`) -/

/-- One verified planted-shuffle deterministic trial from a `BiPHP^{2N}_N` protocol `p` and
permutation `π`: run `p` on `(shuffleA m π x, shuffleB m π y)` to obtain `(i, j)`; if `bothOrig`
holds, Alice and Bob spend 2 bits to verify `x'_i = x'_j` and `y'_i = y'_j`. -/
private def verTrial (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (p : Protocol (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m)))) :
    Protocol (Fin (2 ^ (2 * m)) → BitString m) (Fin (2 ^ (2 * m)) → BitString m) Bool :=
  (p.comap (shuffleA m π) (shuffleB m π)).bind fun q =>
    if bothOrig m π q = true then
      Protocol.alice (fun x => decide (shuffleA m π x q.1 = shuffleA m π x q.2))
        (Protocol.output false)
        (Protocol.bob (fun y => decide (shuffleB m π y q.1 = shuffleB m π y q.2))
          (Protocol.output false)
          (Protocol.output true))
    else Protocol.output false

private theorem depth_verTrial_le (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (p : Protocol (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m)))) :
    (verTrial m π p).depth ≤ p.depth + 2 := by
  unfold verTrial
  refine (Protocol.depth_bind_le (d := 2) fun q => ?_).trans_eq (by rw [Protocol.depth_comap])
  split_ifs <;> simp

private theorem run_verTrial (m : ℕ) (π : Equiv.Perm (Fin (2 * 2 ^ (2 * m))))
    (p : Protocol (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) → BitString m)
      (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))))
    (x y : Fin (2 ^ (2 * m)) → BitString m) :
    (verTrial m π p).run x y = true ↔
      biPHPRel (2 * 2 ^ (2 * m)) m (shuffleA m π x) (shuffleB m π y)
        (p.run (shuffleA m π x) (shuffleB m π y)) ∧
      bothOrig m π (p.run (shuffleA m π x) (shuffleB m π y)) = true := by
  simp only [verTrial, Protocol.run_bind, Protocol.run_comap]
  set q := p.run (shuffleA m π x) (shuffleB m π y)
  by_cases hb : bothOrig m π q = true
  · simp only [hb, ↓reduceIte, Protocol.run_alice, Protocol.run_bob, Protocol.run_output, and_true]
    have hne : q.1 ≠ q.2 := (decide_eq_true_eq.mp hb).1
    by_cases hx : shuffleA m π x q.1 = shuffleA m π x q.2
    · by_cases hy : shuffleB m π y q.1 = shuffleB m π y q.2
      · simp [hx, hy, biPHPRel_iff, concatHalf_eq_iff, hne]
      · simp [hx, hy, biPHPRel_iff, concatHalf_eq_iff]
    · simp [hx, biPHPRel_iff, concatHalf_eq_iff]
  · simp [hb]

/-- Repeat a public-coin Boolean protocol `k` independent times and output the logical OR. -/
private noncomputable def indepOr {X Y : Type*} : ℕ → PublicCoin X Y Bool → PublicCoin X Y Bool
  | 0, _ => PMF.pure (Protocol.output false)
  | k + 1, μ => (indepOr k μ).bind fun p => μ.map fun q =>
      p.bind fun b => if b then Protocol.output true else q

private theorem depth_indepOr_le {X Y : Type*} (k : ℕ) (μ : PublicCoin X Y Bool) {d : ℕ}
    (hμ : μ.depth ≤ d) : (indepOr k μ).depth ≤ (k * d : ℕ) := by
  induction k with
  | zero =>
    rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [indepOr, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp
  | succ k ih =>
    rw [PublicCoin.depth_le_iff]
    intro r hr
    simp only [indepOr, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    have hp_le : p.depth ≤ k * d := by
      have := PublicCoin.depth_le_iff.mp ih p hp
      exact_mod_cast this
    have hq_le : q.depth ≤ d := by
      have := PublicCoin.depth_le_iff.mp hμ q hq
      exact_mod_cast this
    have hbd : (p.bind fun b => if b then Protocol.output true else q).depth ≤ p.depth + q.depth :=
      Protocol.depth_bind_le fun b => by cases b <;> simp
    have hnat : (p.bind fun b => if b then Protocol.output true else q).depth ≤ (k + 1) * d := by
      rw [Nat.succ_mul]; omega
    exact_mod_cast hnat

private theorem prob_false_indepOr {X Y : Type*} (k : ℕ) (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    ((indepOr k μ).toOuterMeasure {p | p.run x y = false}).toReal =
      ((μ.toOuterMeasure {p | p.run x y = false}).toReal) ^ k := by
  induction k with
  | zero =>
    simp [indepOr, PMF.toOuterMeasure_pure_apply]
  | succ k ih =>
    simp only [indepOr, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    have hinner : ∀ p : Protocol X Y Bool,
        (μ.toOuterMeasure ((fun q : Protocol X Y Bool =>
            p.bind fun b => if b then Protocol.output true else q) ⁻¹' {r | r.run x y = false})) =
        if p.run x y = false then μ.toOuterMeasure {q | q.run x y = false} else 0 := by
      intro p
      by_cases hp : p.run x y = false
      · simp only [hp, ↓reduceIte]
        congr 1; ext q
        simp [Protocol.run_bind, hp]
      · simp only [eq_false hp, ↓reduceIte]
        have htrue : p.run x y = true := Bool.eq_true_of_not_eq_false hp
        have hempty : ((fun q : Protocol X Y Bool =>
            p.bind fun b => if b then Protocol.output true else q) ⁻¹' {r | r.run x y = false}) =
            ∅ := by
          ext q; simp [Protocol.run_bind, htrue]
        simp [hempty]
    simp_rw [hinner]
    have htsum : (∑' p : Protocol X Y Bool, (indepOr k μ) p *
          if p.run x y = false then μ.toOuterMeasure {q | q.run x y = false} else 0) =
        (indepOr k μ).toOuterMeasure {p | p.run x y = false} *
          μ.toOuterMeasure {q | q.run x y = false} := by
      rw [PMF.toOuterMeasure_apply (indepOr k μ), ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      by_cases hp : p.run x y = false
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp]
    rw [htsum, ENNReal.toReal_mul, ih, pow_succ]

/-- **Theorem 10** (`thm:reduction2search`, `collision.tex:341-359`): for every `m : ℕ`
(`N = 2 ^ (2 * m)`), any public-coin randomized protocol of depth `d` solving `BiPHP^{2N}_N` at
error `1 / 3` yields a public-coin randomized protocol of depth `≤ 5 * d + 10` solving `BiCol_N` at
error `1 / 3`. -/
theorem biCol_rand_le_biPHP (m : ℕ) :
    PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ ≤
      5 * PublicCoin.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) Set.univ Set.univ + 10 := by
  classical
  let N := 2 ^ (2 * m)
  let Ω := Equiv.Perm (Fin (2 * N))
  by_cases htop : PublicCoin.ecomplexity (1 / 3) (biPHPRel (2 * N) m) Set.univ Set.univ = ⊤
  · rw [htop]
    have hmul : (5 : ℕ∞) * ⊤ + 10 = ⊤ := by simp
    rw [hmul]; exact le_top
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨μ, hμ, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hd.ge
  let μ₁ : PublicCoin (Fin N → BitString m) (Fin N → BitString m) Bool :=
    (PMF.uniformOfFintype Ω).bind fun π => μ.map (verTrial m π)
  let μ₅ : PublicCoin (Fin N → BitString m) (Fin N → BitString m) Bool := indepOr 5 μ₁
  have hdepth₁ : μ₁.depth ≤ (d + 2 : ℕ) := by
    rw [PublicCoin.depth_le_iff]
    intro r hr
    simp only [μ₁, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨π, _, p, hp, rfl⟩ := hr
    have hp_le : p.depth ≤ d := by
      have := PublicCoin.depth_le_iff.mp hdepth p hp
      exact_mod_cast this
    have hbd : (verTrial m π p).depth ≤ d + 2 := (depth_verTrial_le m π p).trans (by omega)
    exact_mod_cast hbd
  have hdepth₅ : μ₅.depth ≤ (5 * (d + 2) : ℕ) := depth_indepOr_le 5 μ₁ hdepth₁
  -- Express `Pr[μ₁ = true]` via `prob x' y' q := Pr[μ runs to q on (x', y')]`.
  let prob (x' y' : Fin (2 * N) → BitString m) (q : Fin (2 * N) × Fin (2 * N)) : ℝ :=
    (μ.toOuterMeasure {p | p.run x' y' = q}).toReal
  have hprob_sum1 : ∀ x' y', ∑ q : Fin (2 * N) × Fin (2 * N), prob x' y' q = 1 := by
    intro x' y'
    have hpart : ∀ p : Protocol (Fin (2 * N) → BitString m) (Fin (2 * N) → BitString m)
        (Fin (2 * N) × Fin (2 * N)),
        ∑ q : Fin (2 * N) × Fin (2 * N),
          Set.indicator {p' | p'.run x' y' = q} (fun p' => (μ p').toReal) p = (μ p).toReal := by
      intro p
      rw [Finset.sum_eq_single (p.run x' y')]
      · simp [Set.indicator_of_mem]
      · intro q _ hne
        simp [Set.indicator_of_notMem, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprob_eq : ∀ q, prob x' y' q =
        ∑' p, Set.indicator {p' | p'.run x' y' = q} (fun p' => (μ p').toReal) p := by
      intro q
      simp only [prob, PMF.toOuterMeasure_apply]
      rw [ENNReal.tsum_toReal_eq fun p => by
        by_cases hp : p.run x' y' = q
        · simp [Set.indicator_of_mem, hp, μ.apply_ne_top]
        · simp [Set.indicator_of_notMem, hp]]
      refine tsum_congr fun p => by
        by_cases hp : p.run x' y' = q <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
    simp_rw [hprob_eq]
    rw [← Summable.tsum_finsetSum fun q _ =>
      (Cslib.Probability.PMF.summable_toReal μ).of_nonneg_of_le
        (fun p => by by_cases hp : p.run x' y' = q <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp, ENNReal.toReal_nonneg])
        (fun p => by by_cases hp : p.run x' y' = q <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp, ENNReal.toReal_nonneg])]
    simp_rw [hpart]
    exact Cslib.Probability.PMF.tsum_toReal μ
  have hprob_err : ∀ x' y',
      ∑ q, (if biPHPRel (2 * N) m x' y' q then 0 else prob x' y' q) ≤ 1 / 3 := by
    intro x' y'
    have hprob_eq : ∀ q, (if biPHPRel (2 * N) m x' y' q then (0 : ℝ) else prob x' y' q) =
        ∑' p, if ¬biPHPRel (2 * N) m x' y' q ∧ p.run x' y' = q then (μ p).toReal else 0 := by
      intro q
      by_cases hq : biPHPRel (2 * N) m x' y' q
      · simp [hq]
      · simp only [hq, ↓reduceIte, not_false_eq_true, true_and, prob, PMF.toOuterMeasure_apply]
        rw [ENNReal.tsum_toReal_eq fun p => by
          by_cases hp : p.run x' y' = q
          · simp [Set.indicator_of_mem, hp, μ.apply_ne_top]
          · simp [Set.indicator_of_notMem, hp]]
        refine tsum_congr fun p => by
          by_cases hp : p.run x' y' = q <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
    simp_rw [hprob_eq]
    rw [← Summable.tsum_finsetSum fun q _ =>
      (Cslib.Probability.PMF.summable_toReal μ).of_nonneg_of_le
        (fun p => by split_ifs <;> simp [ENNReal.toReal_nonneg])
        (fun p => by split_ifs <;> simp [ENNReal.toReal_nonneg])]
    have herr_eq : μ.errorProb (biPHPRel (2 * N) m) x' y' =
        ∑' p, ∑ q : Fin (2 * N) × Fin (2 * N),
          if ¬biPHPRel (2 * N) m x' y' q ∧ p.run x' y' = q then (μ p).toReal else 0 := by
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun p => by
        by_cases hp : ¬biPHPRel (2 * N) m x' y' (p.run x' y')
        · simp [Set.indicator_of_mem, hp, μ.apply_ne_top]
        · simp [Set.indicator_of_notMem, hp]]
      refine tsum_congr fun p => ?_
      rw [Finset.sum_eq_single (p.run x' y')]
      · by_cases hp : biPHPRel (2 * N) m x' y' (p.run x' y') <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
      · intro q _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← herr_eq]
    exact hμ x' trivial y' trivial
  have hμ₁_true : ∀ x y,
      (μ₁.toOuterMeasure {r | r.run x y = true}).toReal =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ π : Ω, ∑ q : Fin (2 * N) × Fin (2 * N),
          if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) q ∧ bothOrig m π q = true then
            prob (shuffleA m π x) (shuffleB m π y) q
          else 0 := by
    intro x y
    simp only [μ₁, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    rw [ENNReal.toReal_sum fun π _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ _]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hprob_eq : ∀ q,
        (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) q ∧ bothOrig m π q = true then
          prob (shuffleA m π x) (shuffleB m π y) q else 0) =
        ∑' p, if (biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) q ∧ bothOrig m π q = true) ∧
            p.run (shuffleA m π x) (shuffleB m π y) = q then (μ p).toReal else 0 := by
      intro q
      by_cases hq : biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) q ∧ bothOrig m π q = true
      · simp only [hq, ↓reduceIte, true_and, prob, PMF.toOuterMeasure_apply]
        rw [ENNReal.tsum_toReal_eq fun p => by
          by_cases hp : p.run (shuffleA m π x) (shuffleB m π y) = q
          · simp [Set.indicator_of_mem, hp, μ.apply_ne_top]
          · simp [Set.indicator_of_notMem, hp]]
        refine tsum_congr fun p => by
          by_cases hp : p.run (shuffleA m π x) (shuffleB m π y) = q <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
      · simp [hq]
    simp_rw [hprob_eq]
    rw [← Summable.tsum_finsetSum fun q _ =>
      (Cslib.Probability.PMF.summable_toReal μ).of_nonneg_of_le
        (fun p => by split_ifs <;> simp [ENNReal.toReal_nonneg])
        (fun p => by split_ifs <;> simp [ENNReal.toReal_nonneg])]
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun p => by
      by_cases hp : (verTrial m π p).run x y = true
      · rw [Set.indicator_of_mem (show p ∈ verTrial m π ⁻¹' {r | r.run x y = true} from hp)]
        exact μ.apply_ne_top p
      · rw [Set.indicator_of_notMem (show p ∉ verTrial m π ⁻¹' {r | r.run x y = true} from hp)]
        exact ENNReal.zero_ne_top]
    refine tsum_congr fun p => ?_
    rw [Finset.sum_eq_single (p.run (shuffleA m π x) (shuffleB m π y))]
    · by_cases hp : (verTrial m π p).run x y = true
      · have hmem : p ∈ verTrial m π ⁻¹' {r | r.run x y = true} := hp
        have hp' : biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y)
              (p.run (shuffleA m π x) (shuffleB m π y)) ∧
            bothOrig m π (p.run (shuffleA m π x) (shuffleB m π y)) = true :=
          (run_verTrial m π p x y).mp hp
        rw [Set.indicator_of_mem hmem]
        simp [hp'.1, hp'.2]
      · have hnot : p ∉ verTrial m π ⁻¹' {r | r.run x y = true} := hp
        have hp' : ¬(biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y)
              (p.run (shuffleA m π x) (shuffleB m π y)) ∧
              bothOrig m π (p.run (shuffleA m π x) (shuffleB m π y)) = true) :=
          fun h => hp ((run_verTrial m π p x y).mpr h)
        rw [Set.indicator_of_notMem hnot]
        simp [hp']
    · intro q _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbool_compl : ∀ (ν : PublicCoin (Fin N → BitString m) (Fin N → BitString m) Bool) x y,
      (ν.toOuterMeasure {r | r.run x y = true}).toReal +
        (ν.toOuterMeasure {r | r.run x y = false}).toReal = 1 := by
    intro ν x y
    have hcompl : {r : Protocol (Fin N → BitString m) (Fin N → BitString m) Bool |
        r.run x y = true}ᶜ = {r | r.run x y = false} := by
      ext r
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
    rw [← hcompl]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν _
  have hsolves : μ₅.Solves (1 / 3) (biColRel m) Set.univ Set.univ := by
    intro x _ y _
    cases hf : biColFn m x y with
    | none =>
      have hzero : μ₅.errorProb (biColRel m) x y = 0 := by
        unfold PublicCoin.errorProb Probability.PMF.errorProb
        have hempty : {p : Protocol (Fin N → BitString m) (Fin N → BitString m) Bool |
            ¬biColRel m x y (p.run x y)} = ∅ := by
          ext p; simp [biColRel_of_eq_none hf]
        simp [hempty]
      rw [hzero]; norm_num
    | some b =>
      cases b
      · have h1 : IsOneToOne (concatHalf x y) := colFn_eq_some_false_iff.mp hf
        have hzero₁ : (μ₁.toOuterMeasure {r | r.run x y = true}).toReal = 0 := by
          rw [hμ₁_true]
          have hsum0 : ∑ π : Ω, ∑ q : Fin (2 * N) × Fin (2 * N),
              (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) q ∧ bothOrig m π q = true
                then prob (shuffleA m π x) (shuffleB m π y) q else 0) = 0 := by
            refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun q _ => ?_
            split_ifs with hq
            · exact absurd hq.1 (not_biPHPRel_of_isOneToOne_bothOrig h1 π hq.2)
            · rfl
          rw [hsum0, mul_zero]
        have hfalse₁ : (μ₁.toOuterMeasure {r | r.run x y = false}).toReal = 1 := by
          linarith [hbool_compl μ₁ x y]
        have hfalse₅ : (μ₅.toOuterMeasure {r | r.run x y = false}).toReal = 1 := by
          rw [prob_false_indepOr, hfalse₁, one_pow]
        have htrue₅ : (μ₅.toOuterMeasure {r | r.run x y = true}).toReal = 0 := by
          linarith [hbool_compl μ₅ x y]
        have herr_eq : μ₅.errorProb (biColRel m) x y =
            (μ₅.toOuterMeasure {r | r.run x y = true}).toReal := by
          unfold PublicCoin.errorProb Probability.PMF.errorProb
          congr 2; ext r
          simp only [Set.mem_ofPred_eq, biColRel_of_eq_some_iff hf]
          cases r.run x y <;> simp
        rw [herr_eq, htrue₅]; norm_num
      · have h2 : IsTwoToOne (concatHalf x y) :=
          (@colFn_eq_some_true_iff _ _ _ ⟨⟨0, by positivity⟩⟩ _).mp hf
        have hge := plantedShuffle_twoToOne_ge h2 prob hprob_sum1 hprob_err
        rw [← hμ₁_true x y] at hge
        have hfalse₁ : (μ₁.toOuterMeasure {r | r.run x y = false}).toReal ≤ 7 / 9 := by
          linarith [hbool_compl μ₁ x y]
        have hfalse₅ : (μ₅.toOuterMeasure {r | r.run x y = false}).toReal ≤ (7 / 9 : ℝ) ^ 5 := by
          rw [prob_false_indepOr]
          exact pow_le_pow_left₀ ENNReal.toReal_nonneg hfalse₁ 5
        have herr_eq : μ₅.errorProb (biColRel m) x y =
            (μ₅.toOuterMeasure {r | r.run x y = false}).toReal := by
          unfold PublicCoin.errorProb Probability.PMF.errorProb
          congr 2; ext r
          simp only [Set.mem_ofPred_eq, biColRel_of_eq_some_iff hf]
          cases r.run x y <;> simp
        rw [herr_eq]
        exact hfalse₅.trans (by norm_num)
  refine (PublicCoin.ecomplexity_le_depth hsolves).trans ?_
  rw [← hd]
  calc μ₅.depth ≤ ((5 * (d + 2) : ℕ) : ℕ∞) := hdepth₅
    _ = 5 * (d : ℕ∞) + 10 := by push_cast; ring

/-! ### Part 3: Quantum Theorem 10 at error `1 / 5` (`O(q)` cost) -/

/-- **Quantum Theorem 10 at error `1 / 5`** (`collision.tex:341-359`): for every `m : ℕ`
(`N = 2 ^ (2 * m)`), any `q`-qubit quantum protocol solving `BiPHP^{2N}_N` at error `1 / 5` yields
a quantum protocol solving `BiCol_N` at error `1 / 3` using `750 * (q + 1)` qubits. -/
theorem biCol_quantum_le_biPHP_one_fifth (m : ℕ) :
    QuantumProtocol.ecomplexity (1 / 3) (biColRel m) ≤
      750 * (QuantumProtocol.ecomplexity (1 / 5) (biPHPRel (2 * 2 ^ (2 * m)) m) + 1) := by
  classical
  let N := 2 ^ (2 * m)
  let Ω := Equiv.Perm (Fin (2 * N))
  by_cases htop : QuantumProtocol.ecomplexity (1 / 5) (biPHPRel (2 * N) m) = ⊤
  · rw [htop]
    have hmul : (750 : ℕ∞) * (⊤ + 1) = ⊤ := by simp
    rw [hmul]; exact le_top
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨Q, hQ, hQq⟩ := QuantumProtocol.ecomplexity_le_iff.mp hq.ge
  let T : QuantumProtocol (Fin N → BitString m) (Fin N → BitString m) Bool :=
    Q.comapMixMap (shuffleA m) (shuffleB m) (bothOrig m)
  let agg : (Fin 750 → Bool) → Bool := fun v =>
    decide (175 ≤ (Finset.univ.filter fun j => v j = true).card)
  let R := T.repeatRun 750 agg
  have hQerr : ∀ x' y',
      ∑ p, (if biPHPRel (2 * N) m x' y' p then 0 else Q.outProb x' y' p) ≤ 1 / 5 := fun x' y' => by
    refine le_trans (le_of_eq ?_) (hQ x' y')
    rw [QuantumProtocol.errorProb_eq_sum]
    refine Finset.sum_congr rfl fun p _ => by
      by_cases hp : biPHPRel (2 * N) m x' y' p <;> simp [hp]
  have hT_true : ∀ x y, T.outProb x y true =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ π : Ω,
        ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
          Q.outProb (shuffleA m π x) (shuffleB m π y) p := fun x y =>
    QuantumProtocol.outProb_comapMixMap Q (shuffleA m) (shuffleB m) (bothOrig m) x y true
  have hsol : R.Solves (1 / 3) (biColRel m) := by
    intro x y
    have hp0 : 0 ≤ T.outProb x y true := T.outProb_nonneg x y true
    have hsumT : T.outProb x y false + T.outProb x y true = 1 := T.outProb_bool_add x y
    have hp1 : T.outProb x y true ≤ 1 := by linarith [T.outProb_nonneg x y false]
    have hprod_eq : ∀ v : Fin 750 → Bool,
        ∏ j : Fin 750, T.outProb x y (v j) =
          ∏ j : Fin 750, (if v j = true then T.outProb x y true else 1 - T.outProb x y true) := by
      intro v
      refine Finset.prod_congr rfl fun j _ => ?_
      cases v j
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp
    cases hf : biColFn m x y with
    | none =>
      have hzero : R.errorProb (biColRel m) x y = 0 := R.errorProb_bool_of_eq_none hf
      rw [hzero]; norm_num
    | some b =>
      cases b
      · have h1 : IsOneToOne (concatHalf x y) := colFn_eq_some_false_iff.mp hf
        have hle : T.outProb x y true ≤ 1 / 5 := by
          rw [hT_true]
          exact plantedShuffle_oneToOne_le h1 Q.outProb Q.outProb_nonneg hQerr
        have herr : R.errorProb (biColRel m) x y = R.outProb x y true :=
          R.errorProb_bool_of_eq_some_false hf
        rw [herr, QuantumProtocol.outProb_repeatRun]
        have hfilt : Finset.univ.filter (fun v : Fin 750 → Bool => agg v = true) =
            Finset.univ.filter (fun v : Fin 750 → Bool =>
              175 ≤ (Finset.univ.filter fun j => v j = true).card) := by
          ext v; simp [agg]
        rw [hfilt]
        simp_rw [hprod_eq]
        refine (QuantumProtocol.bernoulli_upper_tail_le (p := 1 / 5) (c := 6 / 5)
          hp0 hp1 hle (by norm_num)).trans ?_
        have hpow : (((6 / 5 : ℝ) ^ 175)⁻¹ * (1 / 5 * (6 / 5) + (1 - 1 / 5)) ^ 750) =
            ((5 / 6 : ℝ) ^ 7 * (26 / 25 : ℝ) ^ 30) ^ 25 := by
          have h1' : (1 / 5 * (6 / 5 : ℝ) + (1 - 1 / 5)) = 26 / 25 := by norm_num
          have h2' : ((6 / 5 : ℝ) ^ 175)⁻¹ = (5 / 6 : ℝ) ^ 175 := by
            rw [← inv_pow]; norm_num
          rw [h1', h2', mul_pow, ← pow_mul, ← pow_mul]
        rw [hpow]
        have hbase : (5 / 6 : ℝ) ^ 7 * (26 / 25 : ℝ) ^ 30 ≤ 93 / 100 := by norm_num
        exact (pow_le_pow_left₀ (by positivity) hbase 25).trans (by norm_num)
      · have h2 : IsTwoToOne (concatHalf x y) :=
          (@colFn_eq_some_true_iff _ _ _ ⟨⟨0, by positivity⟩⟩ _).mp hf
        have hge : (4 / 15 : ℝ) ≤ T.outProb x y true := by
          have hsym := plantedShuffle_twoToOne_ge h2 Q.outProb Q.sum_outProb_eq_one hQerr
          rw [hT_true]
          have hsub : (Fintype.card Ω : ℝ)⁻¹ * ∑ π : Ω, ∑ p,
                (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p ∧
                    bothOrig m π p = true then
                    Q.outProb (shuffleA m π x) (shuffleB m π y) p else 0) ≤
              (Fintype.card Ω : ℝ)⁻¹ * ∑ π : Ω,
                ∑ p ∈ Finset.univ.filter (fun p => bothOrig m π p = true),
                  Q.outProb (shuffleA m π x) (shuffleB m π y) p := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by positivity)
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hb : bothOrig m π p = true
            · by_cases hv : biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p
              · simp [hb, hv]
              · simp [hb, hv, Q.outProb_nonneg]
            · simp [hb]
          linarith
        have herr : R.errorProb (biColRel m) x y = R.outProb x y false :=
          R.errorProb_bool_of_eq_some_true hf
        rw [herr, QuantumProtocol.outProb_repeatRun]
        have hfilt : Finset.univ.filter (fun v : Fin 750 → Bool => agg v = false) =
            Finset.univ.filter (fun v : Fin 750 → Bool =>
              (Finset.univ.filter fun j => v j = true).card < 175) := by
          ext v; simp [agg]
        rw [hfilt]
        simp_rw [hprod_eq]
        refine (QuantumProtocol.bernoulli_lower_tail_le (p := 4 / 15) (c := 7 / 8)
          hp0 hp1 hge (by norm_num) (by norm_num)).trans ?_
        have hpow : (((7 / 8 : ℝ) ^ 175)⁻¹ * (4 / 15 * (7 / 8) + (1 - 4 / 15)) ^ 750) =
            ((8 / 7 : ℝ) ^ 7 * (29 / 30 : ℝ) ^ 30) ^ 25 := by
          have h1' : (4 / 15 * (7 / 8 : ℝ) + (1 - 4 / 15)) = 29 / 30 := by norm_num
          have h2' : ((7 / 8 : ℝ) ^ 175)⁻¹ = (8 / 7 : ℝ) ^ 175 := by
            rw [← inv_pow]; norm_num
          rw [h1', h2', mul_pow, ← pow_mul, ← pow_mul]
        rw [hpow]
        have hbase : (8 / 7 : ℝ) ^ 7 * (29 / 30 : ℝ) ^ 30 ≤ 93 / 100 := by norm_num
        exact (pow_le_pow_left₀ (by positivity) hbase 25).trans (by norm_num)
  refine (QuantumProtocol.ecomplexity_le_iff.mpr ⟨R, hsol, le_rfl⟩).trans ?_
  rw [← hq]
  have hqubits : R.qubits = 750 * (Q.qubits + 1) := by
    simp [R, T, QuantumProtocol.qubits_repeatRun, QuantumProtocol.qubits_comapMixMap]
  rw [hqubits]
  have hnat : 750 * (Q.qubits + 1) ≤ 750 * (q + 1) := by omega
  calc ((750 * (Q.qubits + 1) : ℕ) : ℕ∞) ≤ ((750 * (q + 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
    _ = 750 * ((q : ℕ∞) + 1) := by push_cast; rfl

/-! ### Part 4: Unconditional `ε = 1 / 3` quantum search reduction -/

/-- Exact `(4 * m + 2)`-bit bijection for output pairs of `BiPHP^{2N}_N` (`2N = 2^(2m+1)`). -/
private noncomputable def biPHPEncode (m : ℕ) :
    (Fin (2 * 2 ^ (2 * m)) × Fin (2 * 2 ^ (2 * m))) ≃ BitString (4 * m + 2) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, BitString.card, ← pow_succ', ← pow_add]
    congr 1; omega)

/-- **Unconditional `ε = 1 / 3` quantum search reduction** (`collision.tex:187-189, 341-359`):
using `QuantumProtocol.verifyPred` (`8 * m + 7` extra qubits) followed by planted shuffle and 5-run
OR repetition gives `Q*_{1/3}(BiCol_N) ≤ 5 * Q*_{1/3}(BiPHP^{2N}_N) + 40 * m + 40`. -/
theorem biCol_quantum_le_biPHP_one_third (m : ℕ) :
    QuantumProtocol.ecomplexity (1 / 3) (biColRel m) ≤
      5 * QuantumProtocol.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) +
        (40 * m + 40 : ℕ) := by
  classical
  let N := 2 ^ (2 * m)
  let Ω := Equiv.Perm (Fin (2 * N))
  by_cases htop : QuantumProtocol.ecomplexity (1 / 3) (biPHPRel (2 * N) m) = ⊤
  · rw [htop]
    have hmul : (5 : ℕ∞) * ⊤ + ((40 * m + 40 : ℕ) : ℕ∞) = ⊤ := by simp
    rw [hmul]; exact le_top
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨Q, hQ, hQq⟩ := QuantumProtocol.ecomplexity_le_iff.mp hq.ge
  let pA : (Fin (2 * N) → BitString m) → (Fin (2 * N) × Fin (2 * N)) → Bool :=
    fun x p => decide (x p.1 = x p.2)
  let pB : (Fin (2 * N) → BitString m) → (Fin (2 * N) × Fin (2 * N)) → Bool :=
    fun y p => decide (p.1 ≠ p.2 ∧ y p.1 = y p.2)
  have hpAB : ∀ x' y' p, (pA x' p = true ∧ pB y' p = true) ↔ biPHPRel (2 * N) m x' y' p := by
    intro x' y' p
    simp only [pA, pB, decide_eq_true_eq, biPHPRel_iff, concatHalf_eq_iff]
    tauto
  let Qver := Q.verifyPred (biPHPEncode m) pA pB
  let gOut : Ω → Option (Fin (2 * N) × Fin (2 * N)) → Bool := fun π o =>
    match o with
    | none => false
    | some p => bothOrig m π p
  let T := Qver.comapMixMap (shuffleA m) (shuffleB m) gOut
  let agg : (Fin 5 → Bool) → Bool := fun v => decide (∃ j : Fin 5, v j = true)
  let R := T.repeatRun 5 agg
  have hQerr : ∀ x' y',
      ∑ p, (if biPHPRel (2 * N) m x' y' p then 0 else Q.outProb x' y' p) ≤ 1 / 3 := fun x' y' => by
    refine le_trans (le_of_eq ?_) (hQ x' y')
    rw [QuantumProtocol.errorProb_eq_sum]
    refine Finset.sum_congr rfl fun p _ => by
      by_cases hp : biPHPRel (2 * N) m x' y' p <;> simp [hp]
  have hT_true : ∀ x y, T.outProb x y true =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ π : Ω, ∑ p : Fin (2 * N) × Fin (2 * N),
        if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p ∧ bothOrig m π p = true then
          Q.outProb (shuffleA m π x) (shuffleB m π y) p
        else 0 := by
    intro x y
    rw [QuantumProtocol.outProb_comapMixMap]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_filter, Fintype.sum_option]
    simp only [gOut, Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [QuantumProtocol.outProb_verifyPred_some]
    have hiff := hpAB (shuffleA m π x) (shuffleB m π y) p
    by_cases hv : biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p
    · have hp' : pA (shuffleA m π x) p = true ∧ pB (shuffleB m π y) p = true := hiff.mpr hv
      by_cases hb : bothOrig m π p = true <;> simp [hv, hb, hp']
    · have hp' : ¬(pA (shuffleA m π x) p = true ∧ pB (shuffleB m π y) p = true) := mt hiff.mp hv
      by_cases hb : bothOrig m π p = true <;> simp [hv, hb, hp']
  have hsol : R.Solves (1 / 3) (biColRel m) := by
    intro x y
    have hsumT : T.outProb x y false + T.outProb x y true = 1 := T.outProb_bool_add x y
    have hfalse_eq : R.outProb x y false = (T.outProb x y false) ^ 5 := by
      rw [QuantumProtocol.outProb_repeatRun]
      have hfilt : Finset.univ.filter (fun v : Fin 5 → Bool => agg v = false) =
          {fun _ => false} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, agg,
          decide_eq_false_iff_not, not_exists, funext_iff, Bool.not_eq_true]
      rw [hfilt, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    cases hf : biColFn m x y with
    | none =>
      have hzero : R.errorProb (biColRel m) x y = 0 := R.errorProb_bool_of_eq_none hf
      rw [hzero]; norm_num
    | some b =>
      cases b
      · have h1 : IsOneToOne (concatHalf x y) := colFn_eq_some_false_iff.mp hf
        have hzero : T.outProb x y true = 0 := by
          rw [hT_true]
          have hsum0 : ∑ π : Ω, ∑ p : Fin (2 * N) × Fin (2 * N),
              (if biPHPRel (2 * N) m (shuffleA m π x) (shuffleB m π y) p ∧ bothOrig m π p = true
                then Q.outProb (shuffleA m π x) (shuffleB m π y) p else 0) = 0 := by
            refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hq
            · exact absurd hq.1 (not_biPHPRel_of_isOneToOne_bothOrig h1 π hq.2)
            · rfl
          rw [hsum0, mul_zero]
        have hfalse1 : T.outProb x y false = 1 := by linarith
        have herr : R.errorProb (biColRel m) x y = R.outProb x y true :=
          R.errorProb_bool_of_eq_some_false hf
        have hRtrue : R.outProb x y true = 0 := by
          have := R.outProb_bool_add x y
          rw [hfalse_eq, hfalse1, one_pow] at this
          linarith
        rw [herr, hRtrue]; norm_num
      · have h2 : IsTwoToOne (concatHalf x y) :=
          (@colFn_eq_some_true_iff _ _ _ ⟨⟨0, by positivity⟩⟩ _).mp hf
        have hge := plantedShuffle_twoToOne_ge h2 Q.outProb Q.sum_outProb_eq_one hQerr
        rw [← hT_true x y] at hge
        have hfalse_le : T.outProb x y false ≤ 7 / 9 := by linarith
        have herr : R.errorProb (biColRel m) x y = R.outProb x y false :=
          R.errorProb_bool_of_eq_some_true hf
        rw [herr, hfalse_eq]
        exact (pow_le_pow_left₀ (T.outProb_nonneg x y false) hfalse_le 5).trans (by norm_num)
  refine (QuantumProtocol.ecomplexity_le_iff.mpr ⟨R, hsol, le_rfl⟩).trans ?_
  rw [← hq]
  have hqubits : R.qubits = 5 * (Q.qubits + 2 * (4 * m + 2) + 3 + 1) := by
    simp [R, T, Qver, QuantumProtocol.qubits_repeatRun, QuantumProtocol.qubits_comapMixMap,
      QuantumProtocol.qubits_verifyPred]
  rw [hqubits]
  have hnat : 5 * (Q.qubits + 2 * (4 * m + 2) + 3 + 1) ≤ 5 * q + (40 * m + 40) := by omega
  calc ((5 * (Q.qubits + 2 * (4 * m + 2) + 3 + 1) : ℕ) : ℕ∞)
      ≤ ((5 * q + (40 * m + 40) : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
    _ = 5 * (q : ℕ∞) + ((40 * m + 40 : ℕ) : ℕ∞) := by push_cast; rfl

/-! ### Part 5: 0-qubit impossibility for `BiPHP^{2N}_N` (`m ≥ 1`) -/

/-- Any 0-qubit quantum protocol produces an output distribution independent of Alice's input
`x`. -/
private theorem outProb_eq_of_qubits_eq_zero {X Y Z : Type*} [Fintype Z]
    (P : QuantumProtocol X Y Z) (hq : P.qubits = 0) (x₁ x₂ : X) (y : Y) (z : Z) :
    P.outProb x₁ y z = P.outProb x₂ y z := by
  have hst : P.finalState x₁ y = P.finalState x₂ y := by
    rw [QuantumProtocol.finalState_eq_stateAt, QuantumProtocol.finalState_eq_stateAt]
    have hcongr : ∀ x (k : ℕ) (hk : k = 0) (h1 : k ≤ P.qubits) (h2 : 0 ≤ P.qubits),
        P.stateAt x y k h1 = P.stateAt x y 0 h2 := by
      intro x k hk h1 h2; subst hk; rfl
    rw [hcongr x₁ P.qubits hq le_rfl (by omega), hcongr x₂ P.qubits hq le_rfl (by omega)]
    rfl
  rw [QuantumProtocol.outProb_eq_re_sum, QuantumProtocol.outProb_eq_re_sum, hst]

/-- For every `m ≥ 1`, `BiPHP^{2N}_N` (`N = 2 ^ (2 * m)`) cannot be solved by a 0-qubit quantum
protocol at error `1 / 3`, so `1 ≤ Q*_{1/3}(BiPHP^{2N}_N)`. -/
theorem one_le_biPHP_quantum_ecomplexity {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℕ∞) ≤ QuantumProtocol.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) := by
  classical
  let N := 2 ^ (2 * m)
  refine le_iInf fun ⟨P, hP⟩ => ?_
  by_contra hlt
  have hq0 : P.qubits = 0 := by
    have : P.qubits < 1 := by exact_mod_cast not_le.mp hlt
    omega
  -- Construct two Alice inputs `x₁, x₂` and a common Bob input `y` with NO shared valid collision.
  let e : Fin (2 * N) ≃ BitString m × BitString m × Bool :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, BitString.card, Fintype.card_bool]
      have : 2 * 2 ^ (2 * m) = 2 ^ m * (2 ^ m * 2) := by
        rw [two_mul m, pow_add]; ring
      exact this)
  let flip0 (b : BitString m) : BitString m :=
    fun j => if j = ⟨0, by omega⟩ then !b j else b j
  let y : Fin (2 * N) → BitString m := fun i => (e i).1
  let x₁ : Fin (2 * N) → BitString m := fun i => (e i).2.1
  let x₂ : Fin (2 * N) → BitString m := fun i =>
    if (e i).2.2 = false then (e i).2.1 else flip0 (e i).2.1
  have hdisj : ∀ p : Fin (2 * N) × Fin (2 * N),
      ¬(biPHPRel (2 * N) m x₁ y p ∧ biPHPRel (2 * N) m x₂ y p) := by
    rintro ⟨i, j⟩ ⟨⟨hij, h1⟩, ⟨_, h2⟩⟩
    have ⟨hx1, hy⟩ := (concatHalf_eq_iff x₁ y i j).mp h1
    have ⟨hx2, _⟩ := (concatHalf_eq_iff x₂ y i j).mp h2
    have ha : (e i).1 = (e j).1 := hy
    have hb : (e i).2.1 = (e j).2.1 := hx1
    have hc : (e i).2.2 = (e j).2.2 := by
      by_contra hne
      have hbit := congrFun hx2 ⟨0, by omega⟩
      cases hci : (e i).2.2 <;> cases hcj : (e j).2.2
      · exact hne (hci.trans hcj.symm)
      · simp only [x₂, hci, hcj, ↓reduceIte, Bool.true_eq_false, flip0, hb] at hbit
        cases h0 : (e j).2.1 ⟨0, by omega⟩ <;> simp [h0] at hbit
      · simp only [x₂, hci, hcj, ↓reduceIte, Bool.true_eq_false, flip0, hb] at hbit
        cases h0 : (e j).2.1 ⟨0, by omega⟩ <;> simp [h0] at hbit
      · exact hne (hci.trans hcj.symm)
    exact hij (e.injective (Prod.ext ha (Prod.ext hb hc)))
  have h1 := hP x₁ y
  have h2 := hP x₂ y
  have hsum : ∑ p : Fin (2 * N) × Fin (2 * N), P.outProb x₁ y p ≤
      P.errorProb (biPHPRel (2 * N) m) x₁ y + P.errorProb (biPHPRel (2 * N) m) x₂ y := by
    rw [QuantumProtocol.errorProb_eq_sum, QuantumProtocol.errorProb_eq_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [outProb_eq_of_qubits_eq_zero P hq0 x₂ x₁ y p]
    by_cases hp1 : biPHPRel (2 * N) m x₁ y p
    · have hp2 : ¬biPHPRel (2 * N) m x₂ y p := fun h => hdisj p ⟨hp1, h⟩
      simp [hp1, hp2]
    · simp only [hp1, ↓reduceIte]
      split_ifs
      · linarith
      · linarith [P.outProb_nonneg x₁ y p]
  rw [P.sum_outProb_eq_one x₁ y] at hsum
  linarith

end Papers.arxiv_2208_00029
