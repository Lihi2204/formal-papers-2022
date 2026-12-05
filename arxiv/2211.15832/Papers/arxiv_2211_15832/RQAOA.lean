module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunok Bae, Soojoon Lee, "Recursive QAOA
   outperforms the original QAOA for the MAX-CUT problem on complete graphs", arXiv:2211.15832,
   https://arxiv.org/abs/2211.15832, DOI: https://doi.org/10.1007/s11128-024-04286-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15832.Defs
public import Papers.arxiv_2211_15832.QuantumExpectation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactness of Level-1 RQAOA on Complete Graphs `K_{2n}`

This module formalizes Part 1 of Theorem 1 of Eunok Bae and Soojoon Lee, "Recursive QAOA
outperforms the original QAOA for the MAX-CUT problem on complete graphs" (`arXiv:2211.15832`,
`main.tex:189,199-282`):

- Exact classical maximum energy of any even clique-supported Ising Hamiltonian `cliqueOn A offset`
  (`offset + m / 2` when `|A| = 2m`) and `maxCutOpt (⊤ : SimpleGraph (Fin (2 * n))) = n ^ 2`.
- Exact cancellation under RQAOA anti-correlation elimination (`Z_k = -Z_l`): eliminating an active
  edge `(k, l)` in `cliqueOn A offset` produces `cliqueOn A' (offset + 1/2)` with `|A'| = |A| - 2`
  and leaves vertex `l` isolated (`main.tex:224-233`).
- Inductive proof that every valid `IsRQAOA1Output` on `cliqueOn A offset` (`|A| = 2m`) attains
  the exact maximum energy `offset + m / 2`, and that a valid execution always exists for every
  stopping threshold `nc : ℕ`.
- Specialization to `K_{2n}` (`n ≥ 2`): RQAOA₁ always exists and achieves exact approximation
  ratio `1`.
-/

public section

namespace Papers.arxiv_2211_15832

open Finset Cslib.BitString

section CliqueClassical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quadratic spin-sum identity on a clique-supported Hamiltonian `cliqueOn A offset`:
`E(b) = offset + |A| / 4 - (1 / 4) * (∑ u ∈ A, signVal (b u)) ^ 2`. -/
theorem classicalEnergy_cliqueOn_eq_sub_sq (A : Finset V) (offset : ℝ) (b : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy b =
      offset + (A.card : ℝ) / 4 - (1 / 4 : ℝ) * (∑ u ∈ A, signVal (b u)) ^ 2 := by
  rw [classicalEnergy_cliqueOn_eq]
  have hsq : (∑ u ∈ A, signVal (b u)) ^ 2 =
      (A.card : ℝ) + ∑ u ∈ A, ∑ v ∈ A.erase u, signVal (b u) * signVal (b v) := by
    rw [sq, Finset.sum_mul_sum]
    have hinner : ∀ u ∈ A, ∑ v ∈ A, signVal (b u) * signVal (b v) =
        1 + ∑ v ∈ A.erase u, signVal (b u) * signVal (b v) := by
      intro u hu
      rw [← Finset.add_sum_erase _ _ hu, signVal_mul_self]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  linarith

/-- Upper bound on the classical energy of `cliqueOn A offset` when `A.card = 2 * m`. -/
theorem classicalEnergy_cliqueOn_le (A : Finset V) (offset : ℝ) {m : ℕ} (hA : A.card = 2 * m)
    (b : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy b ≤ offset + (m : ℝ) / 2 := by
  rw [classicalEnergy_cliqueOn_eq_sub_sq, hA]
  push_cast
  nlinarith [sq_nonneg (∑ u ∈ A, signVal (b u))]

/-- Attainment of the classical maximum energy `offset + m / 2` on `cliqueOn A offset` when
`A.card = 2 * m`, by any balanced partition of `A` into `m` spins `+1` and `m` spins `-1`. -/
theorem exists_classicalEnergy_cliqueOn_eq (A : Finset V) (offset : ℝ) {m : ℕ}
    (hA : A.card = 2 * m) :
    ∃ b : V → Bool, (IsingHamiltonian.cliqueOn A offset).classicalEnergy b =
      offset + (m : ℝ) / 2 := by
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (show m ≤ A.card by omega)
  let b : V → Bool := fun v ↦ decide (v ∈ S)
  refine ⟨b, ?_⟩
  rw [classicalEnergy_cliqueOn_eq_sub_sq, hA]
  have hsum : ∑ u ∈ A, signVal (b u) = 0 := by
    rw [← Finset.sum_sdiff hSA]
    have h1 : ∑ u ∈ S, signVal (b u) = -(m : ℝ) := by
      have hterm : ∀ u ∈ S, signVal (b u) = -1 := fun u hu ↦ by simp [b, hu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hScard, nsmul_eq_mul]
      ring
    have h2 : ∑ u ∈ A \ S, signVal (b u) = (m : ℝ) := by
      have hterm : ∀ u ∈ A \ S, signVal (b u) = 1 := fun u hu ↦ by
        simp [b, (Finset.mem_sdiff.mp hu).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff_of_subset hSA,
        hA, hScard, nsmul_eq_mul, mul_one]
      have hsub : 2 * m - m = m := by omega
      rw [hsub]
    rw [h1, h2]
    ring
  rw [hsum]
  push_cast
  ring

/-- The maximum classical MAX-CUT value on the complete graph `K_{2n}` is `n ^ 2`
(`main.tex:279-280`, `main.tex:415`). -/
theorem maxCutOpt_complete_even (n : ℕ) :
    maxCutOpt (⊤ : SimpleGraph (Fin (2 * n))) = (n : ℝ) ^ 2 := by
  have hcard : (((⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card : ℝ)) =
      (n : ℝ) * (2 * (n : ℝ) - 1) := by
    rw [card_edgeFinset_top, Fintype.card_fin]
    push_cast
    ring
  have hoff : (((⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card : ℝ)) / 2 + (n : ℝ) / 2 =
      (n : ℝ) ^ 2 := by
    rw [hcard]
    ring
  apply le_antisymm
  · obtain ⟨b, hb⟩ := exists_maxCutCost_eq_maxCutOpt (⊤ : SimpleGraph (Fin (2 * n)))
    rw [← hb, maxCutCost_eq_classicalEnergy, maxCut_top_eq_cliqueOn]
    have hle := classicalEnergy_cliqueOn_le (Finset.univ : Finset (Fin (2 * n)))
      (((⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card : ℝ) / 2)
      (m := n) (by simp [Fintype.card_fin]) b
    linarith
  · obtain ⟨b, hb⟩ := exists_classicalEnergy_cliqueOn_eq (Finset.univ : Finset (Fin (2 * n)))
      (((⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card : ℝ) / 2)
      (m := n) (by simp [Fintype.card_fin])
    have hle := maxCutCost_le_maxCutOpt (⊤ : SimpleGraph (Fin (2 * n))) b
    rw [maxCutCost_eq_classicalEnergy, maxCut_top_eq_cliqueOn, hb] at hle
    linarith

/-! ### Exact RQAOA Elimination Step on Clique-Supported Hamiltonians -/

/-- The remaining active clique vertices in `{v : V // v ≠ k}` after eliminating `k` against `l`:
all vertices in `A \ {k, l}` (`main.tex:224-233`). -/
def reducedCliqueSet (A : Finset V) (k l : V) : Finset {v : V // v ≠ k} :=
  Finset.univ.filter (fun u : {v : V // v ≠ k} ↦ u.1 ∈ A ∧ u.1 ≠ l)

/-- Cardinality of `reducedCliqueSet A k l` drops by `2` when `k, l ∈ A` are distinct. -/
theorem card_reducedCliqueSet {A : Finset V} {k l : V} (hkl : k ≠ l)
    (hk : k ∈ A) (hl : l ∈ A) :
    (reducedCliqueSet A k l).card = A.card - 2 := by
  have hbij : (reducedCliqueSet A k l).card = ((A.erase k).erase l).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨hmem.2, Finset.mem_erase.mpr ⟨u.2, hmem.1⟩⟩
    · intro w hw
      have hwl : w ≠ l := (Finset.mem_erase.mp hw).1
      have hwk : w ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hwA : w ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
      exact ⟨⟨w, hwk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA, hwl⟩, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkl.symm, hl⟩),
    Finset.card_erase_of_mem hk]
  omega

/-- Exact edge cancellation under `Z_k = -Z_l` (`flip = true`, `main.tex:224-233`):
eliminating active edge `(k, l)` of `cliqueOn A offset` yields `cliqueOn (A \ {k, l})` with
shifted offset `offset + 1/2`, isolating vertex `l`. -/
theorem cliqueOn_eliminate_true {A : Finset V} (offset : ℝ) {k l : V} (hkl : k ≠ l)
    (hk : k ∈ A) (hl : l ∈ A) :
    (IsingHamiltonian.cliqueOn A offset).eliminate k l hkl true =
      IsingHamiltonian.cliqueOn (reducedCliqueSet A k l) (offset + 1 / 2) := by
  ext u v
  · by_cases huv : u = v
    · simp [IsingHamiltonian.eliminate_coupling, IsingHamiltonian.cliqueOn_coupling, huv]
    · by_cases hul : u.1 = l
      · have hvl : v.1 ≠ l := fun h ↦ huv (Subtype.ext (hul.trans h.symm))
        simp only [IsingHamiltonian.eliminate_coupling, IsingHamiltonian.cliqueOn_coupling, huv,
          hul, ↓reduceIte, signVal_true, reducedCliqueSet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hvA : v.1 ∈ A
        · simp [hl, hk, hvA, hvl.symm, v.2.symm]
        · simp [hvA]
      · by_cases hvl : v.1 = l
        · simp only [IsingHamiltonian.eliminate_coupling, IsingHamiltonian.cliqueOn_coupling, huv,
            hul, hvl, ↓reduceIte, signVal_true, reducedCliqueSet, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases huA : u.1 ∈ A
          · simp [hl, hk, huA, hul, u.2]
          · simp [huA]
        · simp only [IsingHamiltonian.eliminate_coupling, IsingHamiltonian.cliqueOn_coupling, huv,
            hul, hvl, ↓reduceIte, reducedCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, not_false_eq_true, and_true]
          have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
          simp [hne]
  · simp [IsingHamiltonian.eliminate_offset, IsingHamiltonian.cliqueOn_offset,
      IsingHamiltonian.cliqueOn_coupling, hk, hl, hkl]

end CliqueClassical

/-! ### Universal Exactness and Existence of Level-1 RQAOA on `K_{2n}` -/

/-- Every valid level-1 RQAOA execution on an even clique-supported Hamiltonian
`cliqueOn A offset` (`|A| = 2m`) achieves the exact classical maximum energy `offset + m / 2`
(`main.tex:259-282`). -/
theorem isRQAOA1Output_cliqueOn_even_energy :
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {H : IsingHamiltonian V} {nc : ℕ} {b : V → Bool},
      IsRQAOA1Output H nc b →
      ∀ (A : Finset V) (offset : ℝ) (m : ℕ),
        H = IsingHamiltonian.cliqueOn A offset → A.card = 2 * m →
        H.classicalEnergy b = offset + (m : ℝ) / 2 := by
  intro V _ _ H nc b hrun
  induction hrun with
  | @base V _ _ H nc _ b hmax =>
    intro A offset m hH hA
    subst hH
    apply le_antisymm
    · exact classicalEnergy_cliqueOn_le A offset hA b
    · obtain ⟨b₀, hb₀⟩ := exists_classicalEnergy_cliqueOn_eq A offset hA
      rw [← hb₀]
      exact hmax b₀
  | @step V _ _ H nc _ γ β hopt k l hkl hact _ _ b' hrec ih =>
    intro A offset m hH hA
    subst hH
    have hklA : k ∈ A ∧ l ∈ A := by
      by_contra hnot
      have h0 : (IsingHamiltonian.cliqueOn A offset).coupling k l = 0 := by
        simp only [IsingHamiltonian.cliqueOn_coupling]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hnot
        · rfl
      exact hact h0
    have hm1 : 1 ≤ m := by
      have h2 : 2 ≤ A.card := by
        have : ({k, l} : Finset V).card ≤ A.card :=
          Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [exact hklA.1; exact hklA.2])
        rw [Finset.card_pair hkl] at this
        exact this
      omega
    have hneg : qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0 :=
      qaoa1EdgeCorr_cliqueOn_even_neg_of_optimal A offset hm1 hA hopt hkl hklA.1 hklA.2
    have hflip : decide (qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0) = true :=
      decide_eq_true hneg
    rw [IsingHamiltonian.classicalEnergy_reconstructAssign]
    have hred : (IsingHamiltonian.cliqueOn A offset).eliminate k l hkl
        (decide (qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0)) =
        IsingHamiltonian.cliqueOn (reducedCliqueSet A k l) (offset + 1 / 2) := by
      rw [hflip]
      exact cliqueOn_eliminate_true offset hkl hklA.1 hklA.2
    have hcard' : (reducedCliqueSet A k l).card = 2 * (m - 1) := by
      rw [card_reducedCliqueSet hkl hklA.1 hklA.2, hA]
      omega
    have hih := ih (reducedCliqueSet A k l) (offset + 1 / 2) (m - 1) hred hcard'
    rw [hih, Nat.cast_sub hm1, Nat.cast_one]
    ring

/-- Existence (non-vacuity) of a valid level-1 RQAOA execution on any even clique-supported
Hamiltonian `cliqueOn A offset` (`|A| = 2m`) for every stopping threshold `nc : ℕ`. -/
theorem exists_isRQAOA1Output_cliqueOn_even :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (A : Finset V) (offset : ℝ) (nc : ℕ),
      A.card = 2 * m →
      ∃ b : V → Bool, IsRQAOA1Output (IsingHamiltonian.cliqueOn A offset) nc b := by
  intro m
  induction m with
  | zero =>
    intro V _ _ A offset nc hA
    have hAempty : A = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨b, hb⟩ := exists_classicalEnergy_cliqueOn_eq A offset hA
    refine ⟨b, IsRQAOA1Output.base (Or.inr fun i j ↦ ?_) fun b' ↦ ?_⟩
    · simp [IsingHamiltonian.cliqueOn_coupling, hAempty]
    · rw [hb]
      exact classicalEnergy_cliqueOn_le A offset hA b'
  | succ m ih =>
    intro V _ _ A offset nc hA
    by_cases hstop : Fintype.card V ≤ nc
    · obtain ⟨b, hb⟩ := exists_classicalEnergy_cliqueOn_eq A offset hA
      refine ⟨b, IsRQAOA1Output.base (Or.inl hstop) fun b' ↦ ?_⟩
      rw [hb]
      exact classicalEnergy_cliqueOn_le A offset hA b'
    · have hgt : nc < Fintype.card V := Nat.lt_of_not_le hstop
      have hcard2 : 1 < A.card := by omega
      obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hcard2
      obtain ⟨γ, β, hopt⟩ :=
        exists_isQAOA1Optimal_cliqueOn_even A offset (Nat.succ_pos m) hA
      have hneg : qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0 :=
        qaoa1EdgeCorr_cliqueOn_even_neg_of_optimal A offset (Nat.succ_pos m) hA hopt hkl hk hl
      have hflip : decide (qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0) =
          true := decide_eq_true hneg
      have hact : (IsingHamiltonian.cliqueOn A offset).coupling k l ≠ 0 := by
        simp [IsingHamiltonian.cliqueOn_coupling, hk, hl, hkl]
      have hmaxCorr : ∀ i j : V, (IsingHamiltonian.cliqueOn A offset).coupling i j ≠ 0 →
          |qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j| ≤
          |qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l| := by
        intro i j hij_act
        have hijA : i ∈ A ∧ j ∈ A ∧ i ≠ j := by
          by_contra hnot
          have : (IsingHamiltonian.cliqueOn A offset).coupling i j = 0 := by
            simp [IsingHamiltonian.cliqueOn_coupling, hnot]
          exact hij_act this
        rw [qaoa1EdgeCorr_cliqueOn_even_eq_neg_two_mul A offset hA γ β hijA.2.2 hijA.1 hijA.2.1,
          qaoa1EdgeCorr_cliqueOn_even_eq_neg_two_mul A offset hA γ β hkl hk hl]
      have hcard' : (reducedCliqueSet A k l).card = 2 * m := by
        rw [card_reducedCliqueSet hkl hk hl, hA]
        omega
      obtain ⟨b', hb'⟩ := ih (reducedCliqueSet A k l) (offset + 1 / 2) nc hcard'
      have hred : (IsingHamiltonian.cliqueOn A offset).eliminate k l hkl
          (decide (qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0)) =
          IsingHamiltonian.cliqueOn (reducedCliqueSet A k l) (offset + 1 / 2) := by
        rw [hflip]
        exact cliqueOn_eliminate_true offset hkl hk hl
      refine ⟨reconstructAssign k l hkl
        (decide (qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β k l < 0)) b', ?_⟩
      exact IsRQAOA1Output.step hgt γ β hopt k l hkl hact hmaxCorr hneg.ne (hred ▸ hb')

/-- Existence of a valid level-1 RQAOA execution for MAX-CUT on `K_{2n}` (`n ≥ 2`) for every
stopping threshold `nc : ℕ`. -/
theorem exists_isRQAOA1Output_complete_even (n : ℕ) (_hn : 2 ≤ n) (nc : ℕ) :
    ∃ b : Fin (2 * n) → Bool,
      IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) nc b := by
  rw [maxCut_top_eq_cliqueOn]
  exact exists_isRQAOA1Output_cliqueOn_even n Finset.univ _ nc (by simp [Fintype.card_fin])

/-- **Theorem 1, Part 1** (`main.tex:189`): For every `n ≥ 2` and every stopping threshold `nc`,
every valid level-1 RQAOA execution on the MAX-CUT Hamiltonian of `K_{2n}` achieves the exact
approximation ratio `1`. -/
theorem rqaoa1_approxRatio_eq_one (n : ℕ) (hn : 2 ≤ n) (nc : ℕ)
    {b : Fin (2 * n) → Bool}
    (hb : IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) nc b) :
    maxCutCost (⊤ : SimpleGraph (Fin (2 * n))) b /
      maxCutOpt (⊤ : SimpleGraph (Fin (2 * n))) = 1 := by
  have hcost : maxCutCost (⊤ : SimpleGraph (Fin (2 * n))) b = (n : ℝ) ^ 2 := by
    rw [maxCutCost_eq_classicalEnergy]
    have henergy := isRQAOA1Output_cliqueOn_even_energy hb Finset.univ
      (((⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card : ℝ) / 2) n
      maxCut_top_eq_cliqueOn (by simp [Fintype.card_fin])
    rw [henergy, card_edgeFinset_top, Fintype.card_fin]
    push_cast
    ring
  rw [hcost, maxCutOpt_complete_even]
  have hnpos : (n : ℝ) ^ 2 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  exact div_self hnpos

end Papers.arxiv_2211_15832
