module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v2),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Cycles
public import Papers.arxiv_2202_02633.DominatingVertex

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Tactic.FinCases
import Papers.arxiv_2202_02633.Bipartite

/-!
# Hollow Symmetric Matrices on Wheel Graphs

This module formalizes the wheels subsection of Section 4.1 of `arXiv:2202.02633v2`
(`main.tex`, lines 764--840) on `SimpleGraph.wheelGraph (n - 1)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Proposition 4.12 (`\label{wheel}`)**: `wheelGraph_maxHollowNullity_of_even`
  ($\mathrm{M}_0(W_n) = 1$ for even $n \ge 4$) and `wheelGraph_maxHollowNullity_of_odd`
  ($\mathrm{M}_0(W_n) = 3$ for odd $n \ge 7$).
- **Proposition 4.13 (`\label{W5-mro}`, `\label{ex:AinW5}`, `\label{q0-wheel}`)**:
  `wheelGraph_four_minHollowRank` ($\mathrm{mr}_0(W_5) = 3$),
  `wheelGraph_four_maxHollowNullity` ($\mathrm{M}_0(W_5) = 2$),
  `wheelGraph_four_maxHollowMultiplicity` ($\mathrm{MM}_0(W_5) = 3$),
  `wheelGraph_four_minHollowDistinctEigenvalues` ($q_0(W_5) = 3$),
  `wheelGraph_four_minDistinctEigenvalues` ($q(W_5) = 2$, `main.tex:805`), and
  `wheelGraph_four_minDistinctEigenvalues_lt_minHollowDistinctEigenvalues` ($q(W_5) < q_0(W_5)$).
- **Proposition 4.14 (`\label{oml-wheel}`)**:
  `wheelGraph_four_hollowOrderedMultiplicityLists`, establishing the exact 10-element
  characterization of $\mathbf{m}_0(W_5)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v2`), Section 4.1
(`Wheels`, lines 764--840).

## Source discrepancies and proof repairs

In `main.tex` (line 778, Proposition 4.12), the odd-$n \ge 7$ proof applies Lemma 2.14 to the
adjacency matrix $A(C_{n-1})$ claiming $\mathrm{rank}\, B = n - 3$. That step fails when
$n \equiv 3 \pmod 4$, since $(n - 1)/2$ is odd and $A(C_{n-1})$ has rank $n - 1$. The
proposition statement $\mathrm{M}_0(W_n) = 3$ remains true: when $4 \nmid (n - 1)$, applying
Lemma 2.14 to `flippedCycleAdj (n - 1)` at the nonzero half-integer eigenvalue
$2\cos(\pi / (n - 1))$ of multiplicity $2$ produces a realization in $\mathcal{S}_0(W_n)$ of rank
$n - 3$. Additionally, `main.tex` (line 802) cites `\ref{obs:bp_odd_zero}` where Theorem 3.2
(`\ref{t:bip-spec-sym}`) is meant. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 0. Shared Wheel Helpers -/

private lemma hollow_isSymm {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1

private lemma hollow_offDiag {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {i j : V} (hij : i ≠ j) : A i j ≠ 0 ↔ G.Adj i j :=
  (mem_hollowSymmPattern_iff.mp hA).1.2 i j hij

private lemma hollow_isHollow {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : IsHollow A := (mem_hollowSymmPattern_iff.mp hA).2

private def wheelJoinIso (m : ℕ) :
    (cycleGraph m).join (⊤ : SimpleGraph (Fin 1)) ≃g wheelGraph m where
  toFun := Sum.elim some (fun _ ↦ none)
  invFun x := Option.elim x (Sum.inr 0) Sum.inl
  left_inv x := by rcases x with i | i <;> [rfl; simp [Fin.eq_zero i]]
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · simp
    · simp
    · simp
    · simp [Fin.eq_zero i, Fin.eq_zero j]

private lemma submatrix_some_mem_hollowSymmPattern_cycleGraph {m : ℕ}
    {B : Matrix (Option (Fin m)) (Option (Fin m)) ℝ}
    (hB : B ∈ hollowSymmPattern (wheelGraph m) ℝ) :
    B.submatrix some some ∈ hollowSymmPattern (cycleGraph m) ℝ := by
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
  refine ⟨⟨(hollow_isSymm hB).submatrix some, fun i j hij ↦ ?_⟩,
    (hollow_isHollow hB).submatrix some⟩
  simpa [wheelGraph_adj_some_some] using hollow_offDiag hB (Option.some_injective _ |>.ne hij)

private lemma exists_add_smul_all_ne_zero {m : ℕ} (f g : Fin m → ℝ)
    (hfg : ∀ v : Fin m, f v ^ 2 + g v ^ 2 = 1) :
    ∃ t : ℝ, ∀ v : Fin m, (f + t • g) v ≠ 0 := by
  let bad : Finset ℝ :=
    Finset.univ.image fun v : Fin m ↦ if g v = 0 then 0 else -f v / g v
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun v hv ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
  by_cases hgv : g v = 0
  · rw [hgv, mul_zero, add_zero] at hv; have h1 := hfg v; rw [hv, hgv] at h1; norm_num at h1
  · have hteq : t = -f v / g v := eq_div_of_mul_eq hgv (by linarith)
    exact ht (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by simp [hgv, hteq]⟩)

private lemma exists_wheelGraph_rank_eq_of_join {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ hollowSymmPattern (cycleGraph m) ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hmul : 2 ≤ eigenvalueMultiplicity A lam) {w : Fin m → ℝ}
    (hw : A *ᵥ w = lam • w) (hw_ne : ∀ i, w i ≠ 0) :
    ∃ B ∈ hollowSymmPattern (wheelGraph m) ℝ, B.rank = A.rank := by
  obtain ⟨_, _, _, hB₀_mem, hB₀_rank⟩ :=
    exists_mulVec_dotProduct_eq_zero_join_top (hollow_isSymm hA) (hollow_isHollow hA)
      hlam hmul hw hw_ne
  rw [matrixGraph_eq_of_mem_hollowSymmPattern hA] at hB₀_mem
  refine ⟨_, (reindex_mem_hollowSymmPattern_iff ℝ (wheelJoinIso m)).mpr hB₀_mem, ?_⟩
  simpa using hB₀_rank

/-! ### 1. Proposition 4.12: Maximum Hollow Nullity of Wheels $W_n$ -/

section Proposition412

private lemma eq_pi_div_two_of_cos_eq_zero {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (hc : Real.cos θ = 0) : θ = Real.pi / 2 :=
  Real.strictAntiOn_cos.injOn ⟨h0, hπ⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    (hc.trans Real.cos_pi_div_two.symm)

/-- **Proposition 4.12 (`\label{wheel}`, even case)**: for even `n ≥ 4`,
$\mathrm{M}_0(W_n) = 1$. -/
theorem wheelGraph_maxHollowNullity_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    maxHollowNullity (wheelGraph (n - 1)) = 1 := by
  let m := n - 1
  have hm3 : 3 ≤ m := by omega
  have hmodd : Odd m := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
  have hcard : Fintype.card (Option (Fin m)) = n := by simp [m]; omega
  refine le_antisymm (maxHollowNullity_le_iff.mpr fun B hB ↦ ?_)
    (le_maxHollowNullity_iff.mpr ?_)
  · have hsub := submatrix_some_mem_hollowSymmPattern_cycleGraph hB
    have hrank_sub := cycleGraph_rank_eq_of_odd hm3 hmodd hsub
    have hrank_le : m ≤ B.rank := hrank_sub ▸ Matrix.rank_submatrix_le B some some
    rw [hcard]; omega
  · let A : Matrix (Fin m) (Fin m) ℝ := (cycleGraph m).adjMatrix ℝ
    have hA : A ∈ hollowSymmPattern (cycleGraph m) ℝ := adjMatrix_mem_hollowSymmPattern _ ℝ
    let lam : ℝ := 2 * Real.cos (2 * Real.pi / (m : ℝ))
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlam : lam ≠ 0 := fun h0 ↦ by
      dsimp [lam] at h0
      have harg_le : 2 * Real.pi / (m : ℝ) ≤ Real.pi := (div_le_iff₀ hm_pos).mpr (by
        have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        nlinarith [Real.pi_pos])
      have heq := eq_pi_div_two_of_cos_eq_zero (by positivity) harg_le (by linarith)
      have h1 : 4 * Real.pi = Real.pi * (m : ℝ) := by
        rw [div_eq_div_iff hm_pos.ne' two_ne_zero] at heq; linarith
      have hcast : (m : ℝ) = 4 :=
        mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * m = Real.pi * 4)
      have : m = 4 := by exact_mod_cast hcast
      obtain ⟨k, hk⟩ := hmodd; omega
    have hm_le : 2 * 1 ≤ m := by omega
    have hm_nle : ¬ 2 * (m - 1) ≤ m := by omega
    have hmul : 2 ≤ eigenvalueMultiplicity A lam := by
      rw [eigenvalueMultiplicity_def, symmSpectrum_adjMatrix_cycleGraph hm3]
      exact two_le_count_map_of_ne (a := (⟨1, by omega⟩ : Fin m)) (b := ⟨m - 1, by omega⟩)
        (by simp [Fin.ext_iff]; omega)
        (by rw [cycleFourierFreq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm_le h]
            simp [lam])
        (by rw [cycleFourierFreq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm_nle,
              show m - (m - 1) = 1 by omega]
            simp [lam])
    have hw : A *ᵥ cycleCosVec m 1 = lam • cycleCosVec m 1 := by
      simpa [A, lam] using adjMatrix_mulVec_cycleCosVec hm3 1
    have hw_ne : ∀ v : Fin m, cycleCosVec m 1 v ≠ 0 := fun v h0 ↦ by
      rw [cycleCosVec_apply, Nat.cast_one, mul_one] at h0
      have hv_lt := v.isLt
      have h4_eq : 4 * v.1 = m ∨ 4 * (m - v.1) = m := by
        rcases le_or_gt (2 * v.1) m with hvle | hvgt
        · left
          have hle : 2 * Real.pi * (v.1 : ℝ) / (m : ℝ) ≤ Real.pi := (div_le_iff₀ hm_pos).mpr (by
            have : 2 * (v.1 : ℝ) ≤ m := by exact_mod_cast hvle
            nlinarith [Real.pi_pos])
          have heq := eq_pi_div_two_of_cos_eq_zero (by positivity) hle h0
          have h1 : 4 * Real.pi * (v.1 : ℝ) = Real.pi * (m : ℝ) := by
            rw [div_eq_div_iff hm_pos.ne' two_ne_zero] at heq; linarith
          have hcast : 4 * (v.1 : ℝ) = m := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
          exact_mod_cast hcast
        · right
          have hle : 2 * Real.pi * ((m - v.1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.pi :=
            (div_le_iff₀ hm_pos).mpr (by
              have : 2 * ((m - v.1 : ℕ) : ℝ) ≤ m := by
                exact_mod_cast (by omega : 2 * (m - v.1) ≤ m)
              nlinarith [Real.pi_pos])
          have harg : 2 * Real.pi * ((m - v.1 : ℕ) : ℝ) / (m : ℝ) =
              2 * Real.pi - 2 * Real.pi * (v.1 : ℝ) / (m : ℝ) := by
            rw [Nat.cast_sub hv_lt.le]
            exact (div_eq_iff hm_pos.ne').mpr (by rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne']; ring)
          have h0' : Real.cos (2 * Real.pi * ((m - v.1 : ℕ) : ℝ) / (m : ℝ)) = 0 := by
            rw [harg, Real.cos_two_pi_sub, h0]
          have heq := eq_pi_div_two_of_cos_eq_zero (by positivity) hle h0'
          have h1 : 4 * Real.pi * ((m - v.1 : ℕ) : ℝ) = Real.pi * (m : ℝ) := by
            rw [div_eq_div_iff hm_pos.ne' two_ne_zero] at heq; linarith
          have hcast : 4 * ((m - v.1 : ℕ) : ℝ) = m :=
            mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
          exact_mod_cast hcast
      obtain ⟨k, hk⟩ := hmodd
      rcases h4_eq with h4 | h4 <;> omega
    obtain ⟨B, hB, hBrank⟩ := exists_wheelGraph_rank_eq_of_join hA hlam hmul hw hw_ne
    refine ⟨B, hB, ?_⟩
    have hArank : A.rank = m := cycleGraph_rank_eq_of_odd hm3 hmodd hA
    rw [hcard, hBrank, hArank]; omega

/-- **Proposition 4.12 (`\label{wheel}`, odd case)**: for odd `n ≥ 7`,
$\mathrm{M}_0(W_n) = 3$. -/
theorem wheelGraph_maxHollowNullity_of_odd {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    maxHollowNullity (wheelGraph (n - 1)) = 3 := by
  let m := n - 1
  have hm6 : 6 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hmeven : Even m := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hcard : Fintype.card (Option (Fin m)) = n := by simp [m]; omega
  refine le_antisymm (maxHollowNullity_le_iff.mpr fun B hB ↦ ?_)
    (le_maxHollowNullity_iff.mpr ?_)
  · have hsub := submatrix_some_mem_hollowSymmPattern_cycleGraph hB
    have hrank_sub := sub_two_le_rank_of_mem_hollowSymmPattern_cycleGraph hm3 hsub
    have hrank_le : m - 2 ≤ B.rank := hrank_sub.trans (Matrix.rank_submatrix_le B some some)
    rw [hcard]; omega
  · have hm_pos : (0 : ℝ) < m := by positivity
    by_cases hdvd : 4 ∣ m
    · let A : Matrix (Fin m) (Fin m) ℝ := (cycleGraph m).adjMatrix ℝ
      have hA : A ∈ hollowSymmPattern (cycleGraph m) ℝ := adjMatrix_mem_hollowSymmPattern _ ℝ
      let lam : ℝ := 2 * Real.cos (2 * Real.pi / (m : ℝ))
      have hlam_pos : 0 < lam := by
        have harg : 2 * Real.pi / (m : ℝ) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ hm_pos two_pos]
          have : (4 : ℝ) < m := by exact_mod_cast (by omega : 4 < m)
          nlinarith [Real.pi_pos]
        exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo
          ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans (by positivity), harg⟩)
      have hm_le : 2 * 1 ≤ m := by omega
      have hm_nle : ¬ 2 * (m - 1) ≤ m := by omega
      have hmul : 2 ≤ eigenvalueMultiplicity A lam := by
        rw [eigenvalueMultiplicity_def, symmSpectrum_adjMatrix_cycleGraph hm3]
        exact two_le_count_map_of_ne (a := (⟨1, by omega⟩ : Fin m)) (b := ⟨m - 1, by omega⟩)
          (by simp [Fin.ext_iff]; omega)
          (by rw [cycleFourierFreq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm_le h]
              simp [lam])
          (by rw [cycleFourierFreq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm_nle,
                show m - (m - 1) = 1 by omega]
              simp [lam])
      obtain ⟨t, ht⟩ := exists_add_smul_all_ne_zero (cycleCosVec m 1) (cycleSinVec m 1) fun v ↦ by
        simp [cycleCosVec_apply, cycleSinVec_apply, Real.cos_sq_add_sin_sq]
      let w : Fin m → ℝ := cycleCosVec m 1 + t • cycleSinVec m 1
      have hw : A *ᵥ w = lam • w := by
        dsimp [w, A, lam]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, adjMatrix_mulVec_cycleCosVec hm3 1,
          adjMatrix_mulVec_cycleSinVec hm3 1]
        simp only [Nat.cast_one, mul_one, smul_add, smul_comm t]
      obtain ⟨B, hB, hBrank⟩ := exists_wheelGraph_rank_eq_of_join hA hlam_pos.ne' hmul hw ht
      have hA_mul0 := two_le_eigenvalueMultiplicity_zero_adjMatrix_cycleGraph hm3 hdvd
      rw [eigenvalueMultiplicity_zero (hollow_isSymm hA), Fintype.card_fin] at hA_mul0
      have hArank_le : A.rank ≤ m - 2 := by
        have := A.rank_le_card_width; simp at this; omega
      refine ⟨B, hB, ?_⟩; rw [hcard, hBrank]; omega
    · let A : Matrix (Fin m) (Fin m) ℝ := flippedCycleAdj m
      have hA : A ∈ hollowSymmPattern (cycleGraph m) ℝ := flippedCycleAdj_mem_hollowSymmPattern m
      let lam : ℝ := 2 * Real.cos (Real.pi / (m : ℝ))
      have hlam_pos : 0 < lam := by
        have harg : Real.pi / (m : ℝ) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ hm_pos two_pos]
          have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
          nlinarith [Real.pi_pos]
        exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo
          ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans (by positivity), harg⟩)
      have hm_div : 0 < (m + 1) / 2 := by omega
      have hm_nlt : ¬ m - 1 < (m + 1) / 2 := by omega
      have hmul : 2 ≤ eigenvalueMultiplicity A lam := by
        rw [eigenvalueMultiplicity_def, symmSpectrum_flippedCycleAdj hm3]
        exact two_le_count_map_of_ne (a := (⟨0, by omega⟩ : Fin m)) (b := ⟨m - 1, by omega⟩)
          (by simp [Fin.ext_iff]; omega)
          (by dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_div h]; simp [lam])
          (by dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_nlt,
                show m - 1 - (m - 1) = 0 by omega]
              simp [lam])
      obtain ⟨w, hw, hw_ne⟩ := exists_flippedCycleAdj_eigenvector_cos_pi_div_all_ne_zero hm3
      obtain ⟨B, hB, hBrank⟩ := exists_wheelGraph_rank_eq_of_join hA hlam_pos.ne' hmul hw hw_ne
      have hA_mul0 := two_le_eigenvalueMultiplicity_zero_flippedCycleAdj hm3 hmeven hdvd
      rw [eigenvalueMultiplicity_zero (hollow_isSymm hA), Fintype.card_fin] at hA_mul0
      have hArank_le : A.rank ≤ m - 2 := by
        have := A.rank_le_card_width; simp at this; omega
      refine ⟨B, hB, ?_⟩; rw [hcard, hBrank]; omega

end Proposition412

/-! ### 2. Propositions 4.13 and 4.14: Spectral Invariants and Multiplicity Lists of $W_5$ -/

section WheelFive

private def optFin4Equiv : Fin 5 ≃ Option (Fin 4) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
    | 3 => some 3
    | 4 => none
  invFun
    | some 0 => 0
    | some 1 => 1
    | some 2 => 2
    | some 3 => 3
    | none => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with _ | i <;> [rfl; fin_cases i <;> rfl]

private lemma wheelGraph_four_adj_optFin4_iff (i j : Fin 5) :
    (wheelGraph 4).Adj (optFin4Equiv i) (optFin4Equiv j) ↔
      i ≠ j ∧ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma reindex_mem_hollowSymmPattern_wheel4 {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hM : M.IsSymm) (hhol : ∀ i : Fin 5, M i i = 0)
    (hoff : ∀ i j : Fin 5, i < j →
      (M i j ≠ 0 ↔ (wheelGraph 4).Adj (optFin4Equiv i) (optFin4Equiv j))) :
    M.reindex optFin4Equiv optFin4Equiv ∈ hollowSymmPattern (wheelGraph 4) ℝ := by
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff, isHollow_iff]
  refine ⟨⟨hM.submatrix _, fun x y hxy ↦ ?_⟩, fun x ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := optFin4Equiv.surjective x
    obtain ⟨j, rfl⟩ := optFin4Equiv.surjective y
    have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases hij.lt_or_gt with hlt | hlt
    · exact hoff i j hlt
    · rw [hM.apply j i, hoff j i hlt, (wheelGraph 4).adj_comm]
  · obtain ⟨i, rfl⟩ := optFin4Equiv.surjective x
    simp [Matrix.reindex_apply, hhol i]

private lemma oml_fin5_of_orth {M : Matrix (Fin 5) (Fin 5) ℝ} (hM : M.IsSymm)
    (v : Fin 5 → Fin 5 → ℝ) (μ : Fin 5 → ℝ) (hv_pos : ∀ k, 0 < v k ⬝ᵥ v k)
    (hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0) (hv_eig : ∀ k, M *ᵥ v k = μ k • v k)
    {q : ℕ} {μq : Fin q → ℝ} (hμq : StrictMono μq) {mq : Fin q → ℕ} (hmq : ∀ i, 0 < mq i)
    (hsum : Finset.univ.val.map μ = ∑ i : Fin q, Multiset.replicate (mq i) (μq i)) :
    symmSpectrum M = ∑ i : Fin q, Multiset.replicate (mq i) (μq i) ∧
      orderedMultiplicityList M = List.ofFn mq := by
  have horth : ∀ j k : Fin 5, v j ⬝ᵥ v k = if j = k then v j ⬝ᵥ v j else 0 := fun j k ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]; exact hv_orth j k hlt
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', dotProduct_comm]; exact hv_orth k j hgt
  have hsp := (symmSpectrum_of_orthogonal_eigenvectors (Equiv.refl (Fin 5)) hM v μ
    (fun k ↦ v k ⬝ᵥ v k) hv_pos horth hv_eig).trans hsum
  exact ⟨hsp, (orderedMultiplicityList_eq_of_symmSpectrum_eq hμq hmq hsp).2⟩

private lemma map_fin5_eq_singletons (μ : Fin 5 → ℝ) :
    Finset.univ.val.map μ =
      ({μ 0} : Multiset ℝ) + {μ 1} + {μ 2} + {μ 3} + {μ 4} := by
  have h : Finset.univ.val.map μ = ∑ i : Fin 5, ({μ i} : Multiset ℝ) := by
    rw [Finset.sum_eq_multiset_sum]
    calc Finset.univ.val.map μ
        = ((Finset.univ.val.map μ).map fun x ↦ ({x} : Multiset ℝ)).sum :=
          (Multiset.sum_map_singleton _).symm
      _ = (Finset.univ.val.map fun i ↦ ({μ i} : Multiset ℝ)).sum := by
          rw [Multiset.map_map]; rfl
  rw [h, Fin.sum_univ_five]

private lemma sum_fin3_replicates (μ3 : Fin 3 → ℝ) (m3 : Fin 3 → ℕ) :
    (∑ i : Fin 3, Multiset.replicate (m3 i) (μ3 i)) =
      Multiset.replicate (m3 0) (μ3 0) + Multiset.replicate (m3 1) (μ3 1) +
        Multiset.replicate (m3 2) (μ3 2) := by
  rw [Fin.sum_univ_three, add_assoc]

private lemma sum_fin4_replicates (μ4 : Fin 4 → ℝ) (m4 : Fin 4 → ℕ) :
    (∑ i : Fin 4, Multiset.replicate (m4 i) (μ4 i)) =
      Multiset.replicate (m4 0) (μ4 0) + Multiset.replicate (m4 1) (μ4 1) +
        Multiset.replicate (m4 2) (μ4 2) + Multiset.replicate (m4 3) (μ4 3) := by
  rw [Fin.sum_univ_four, add_assoc, add_assoc]

private lemma dot_self_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} {i : Fin n} (hi : w i ≠ 0) :
    0 < w ⬝ᵥ w :=
  Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma list_ofFn_eigenvaluesInc_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    (hspec : symmSpectrum A = Multiset.ofList L) :
    List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc = L := by
  have hperm : (List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc).Perm L := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← symmSpectrum_eq_map_eigenvaluesInc hA, hspec]
  exact hperm.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ (isHermitian_of_isSymm hA).eigenvaluesInc_mono hij.le) hL

private lemma exists_pair_of_length_eq_two {α : Type*} (l : List α) (hl : l.length = 2) :
    ∃ x y, l = [x, y] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> first | (simp at hl; done) | exact ⟨x, y, rfl⟩

private lemma exists_triple_of_length_eq_three {α : Type*} (l : List α) (hl : l.length = 3) :
    ∃ x y z, l = [x, y, z] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
    first | (simp at hl; done) | exact ⟨x, y, z, rfl⟩

private lemma eigenvaluesInc_idx_eq_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {L : List ℝ}
    (hlist : List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc = L)
    {k : ℕ} (hk : k < Fintype.card V) {x : ℝ} (hx : L[k]? = some x) :
    (isHermitian_of_isSymm hA).eigenvaluesInc ⟨k, hk⟩ = x := by
  have hlen : k < (List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc).length := by
    simpa using hk
  have hget := List.getElem?_eq_getElem hlen
  rw [List.getElem_ofFn] at hget
  exact Option.some.inj (hget.symm.trans (hlist ▸ hx))

private lemma wheelGraph_four_rank_ge_three {A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ}
    (hA : A ∈ hollowSymmPattern (wheelGraph 4) ℝ) : 3 ≤ A.rank := by
  let f : Fin 3 → Option (Fin 4)
    | 0 => some 0
    | 1 => some 1
    | 2 => none
  let B : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix f f
  have hsym := hollow_isSymm hA
  have hhol := isHollow_iff.mp (hollow_isHollow hA)
  have ha : A (some 0) (some 1) ≠ 0 := (hollow_offDiag hA (by decide)).mpr (by decide)
  have hb : A (some 0) none ≠ 0 := (hollow_offDiag hA (by decide)).mpr (by decide)
  have hc : A (some 1) none ≠ 0 := (hollow_offDiag hA (by decide)).mpr (by decide)
  have hdet : B.det ≠ 0 := by
    have hdet_eq : B.det = 2 * A (some 0) (some 1) * A (some 0) none * A (some 1) none := by
      rw [Matrix.det_fin_three]
      simp only [B, Matrix.submatrix_apply, f, hhol]
      rw [hsym.apply (some 0) (some 1), hsym.apply (some 0) none, hsym.apply (some 1) none]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hc
  have hBrank : B.rank = 3 := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact hBrank ▸ Matrix.rank_submatrix_le A f f

private lemma wheelGraph_four_adjMatrix_spec :
    symmSpectrum ((wheelGraph 4).adjMatrix ℝ) =
      Multiset.replicate 1 (-2 : ℝ) + Multiset.replicate 1 (1 - Real.sqrt 5) +
        Multiset.replicate 2 0 + Multiset.replicate 1 (1 + Real.sqrt 5) ∧
    orderedMultiplicityList ((wheelGraph 4).adjMatrix ℝ) = [1, 1, 2, 1] := by
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 1, 1; 1, 0, 1, 0, 1; 0, 1, 0, 1, 1; 1, 0, 1, 0, 1; 1, 1, 1, 1, 0]
  have hre : (wheelGraph 4).adjMatrix ℝ = M.reindex optFin4Equiv optFin4Equiv := by
    ext x y
    obtain ⟨i, rfl⟩ := optFin4Equiv.surjective x
    obtain ⟨j, rfl⟩ := optFin4Equiv.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      SimpleGraph.adjMatrix_apply, wheelGraph_four_adj_optFin4_iff]
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let v : Fin 5 → Fin 5 → ℝ
    | 0 => ![1, -1, 1, -1, 0]
    | 1 => ![1, 1, 1, 1, -1 - s5]
    | 2 => ![1, 0, -1, 0, 0]
    | 3 => ![0, 1, 0, -1, 0]
    | 4 => ![1, 1, 1, 1, -1 + s5]
  let μ : Fin 5 → ℝ := ![-2, 1 - s5, 0, 0, 1 + s5]
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    fin_cases k
    · exact dot_self_pos_of_ne_zero (i := 0) (by simp [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by simp [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by simp [v])
    · exact dot_self_pos_of_ne_zero (i := 1) (by simp [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by simp [v])
  have hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp at hjk <;>
      simp [v, dotProduct, Fin.sum_univ_five]; nlinarith [hs5]
  have hv_eig : ∀ k, M *ᵥ v k = μ k • v k := fun k ↦ by
    ext i; fin_cases k <;> fin_cases i <;>
      simp [M, v, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> nlinarith [hs5]
  have hs5_lo : 2 < s5 := by nlinarith [hs5, Real.sqrt_nonneg 5]
  have hs5_hi : s5 < 3 := by nlinarith [hs5, Real.sqrt_nonneg 5]
  let μ4 : Fin 4 → ℝ := ![-2, 1 - s5, 0, 1 + s5]
  let m4 : Fin 4 → ℕ := ![1, 1, 2, 1]
  have hsum : Finset.univ.val.map μ = ∑ i : Fin 4, Multiset.replicate (m4 i) (μ4 i) := by
    rw [map_fin5_eq_singletons, sum_fin4_replicates]
    simp [μ, μ4, m4, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl
  obtain ⟨hsp, homl⟩ := oml_fin5_of_orth hM v μ hv_pos hv_orth hv_eig
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> simp [μ4] <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [m4]) hsum
  rw [hre, symmSpectrum_reindex, orderedMultiplicityList_reindex]
  refine ⟨?_, by simpa [m4] using homl⟩
  rw [hsp, Fin.sum_univ_four]; simp [μ4, m4, s5]

private lemma wheelGraph_four_311_mem :
    [3, 1, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
  let R : Matrix (Fin 2) (Fin 5) ℝ :=
    !![1, 3 / 5, 0, -4 / 5, 5 / 13; 0, 4 / 5, 1, 3 / 5, 12 / 13]
  let M : Matrix (Fin 5) (Fin 5) ℝ := Rᵀ * R - 1
  have hM : M.IsSymm := by ext i j; simp [M, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hM_mem : M.reindex optFin4Equiv optFin4Equiv ∈ hollowSymmPattern (wheelGraph 4) ℝ :=
    reindex_mem_hollowSymmPattern_wheel4 hM
      (fun i ↦ by fin_cases i <;> norm_num [M, R, Matrix.mul_apply, Fin.sum_univ_two])
      (fun i j hlt ↦ by
        rw [wheelGraph_four_adj_optFin4_iff]
        fin_cases i <;> fin_cases j <;> simp at hlt <;>
          norm_num [M, R, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two])
  let v : Fin 5 → Fin 5 → ℝ
    | 0 => ![-3, 5, -4, 0, 0]
    | 1 => ![4, 0, -3, 5, 0]
    | 2 => ![-25, -63, -60, -16, 130]
    | 3 => ![-60, -16, 25, 63, 0]
    | 4 => ![25, 63, 60, 16, 65]
  let μ : Fin 5 → ℝ := ![-1, -1, -1, 1, 2]
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    fin_cases k <;> exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
  have hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp at hjk <;> norm_num [v, dotProduct, Fin.sum_univ_five]
  have hv_eig : ∀ k, M *ᵥ v k = μ k • v k := fun k ↦ by
    ext i; fin_cases k <;> fin_cases i <;>
      norm_num [M, R, v, μ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_two, Fin.sum_univ_five]
  let μ3 : Fin 3 → ℝ := ![-1, 1, 2]
  let m3 : Fin 3 → ℕ := ![3, 1, 1]
  have hsum : Finset.univ.val.map μ = ∑ i : Fin 3, Multiset.replicate (m3 i) (μ3 i) := by
    rw [map_fin5_eq_singletons, sum_fin3_replicates]
    simp [μ, μ3, m3, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl
  obtain ⟨_, homl⟩ := oml_fin5_of_orth hM v μ hv_pos hv_orth hv_eig
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [μ3])
    (fun i ↦ by fin_cases i <;> norm_num [m3]) hsum
  exact mem_hollowOrderedMultiplicityLists_iff.mpr
    ⟨_, hM_mem, by rw [orderedMultiplicityList_reindex]; simpa [m3] using homl⟩

/-- **Proposition 4.13 (part 1, `\label{W5-mro}`)**: $\mathrm{mr}_0(W_5) = 3$. -/
theorem wheelGraph_four_minHollowRank : minHollowRank (wheelGraph 4) = 3 := by
  refine le_antisymm ?_ (le_minHollowRank_iff.mpr fun _ hA ↦ wheelGraph_four_rank_ge_three hA)
  let A := (wheelGraph 4).adjMatrix ℝ
  have hA : A ∈ hollowSymmPattern (wheelGraph 4) ℝ := adjMatrix_mem_hollowSymmPattern _ ℝ
  have hm0 : eigenvalueMultiplicity A 0 = 2 := by
    rw [eigenvalueMultiplicity_def, wheelGraph_four_adjMatrix_spec.1]
    have hs5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have h1 : (-2 : ℝ) ≠ 0 := by norm_num
    have h2 : 1 - Real.sqrt 5 ≠ 0 := fun h ↦ by nlinarith
    have h3 : 1 + Real.sqrt 5 ≠ 0 := fun h ↦ by nlinarith [Real.sqrt_nonneg 5]
    simp only [Multiset.count_add, Multiset.count_replicate, h1, h2, h3, ↓reduceIte]
  rw [eigenvalueMultiplicity_zero (hollow_isSymm hA), Fintype.card_option, Fintype.card_fin] at hm0
  have hr : A.rank = 3 := by have := A.rank_le_card_width; simp at this; omega
  exact hr ▸ minHollowRank_le hA

/-- **Proposition 4.13 (part 2, `\label{W5-mro}`)**: $\mathrm{M}_0(W_5) = 2$. -/
theorem wheelGraph_four_maxHollowNullity : maxHollowNullity (wheelGraph 4) = 2 := by
  have h := minHollowRank_add_maxHollowNullity (wheelGraph 4)
  rw [wheelGraph_four_minHollowRank, Fintype.card_option, Fintype.card_fin] at h; omega

/-- **Proposition 4.13 (part 3, `\label{ex:AinW5}`)**: $\mathrm{MM}_0(W_5) = 3$. -/
theorem wheelGraph_four_maxHollowMultiplicity : maxHollowMultiplicity (wheelGraph 4) = 3 := by
  refine le_antisymm (maxHollowMultiplicity_le_iff.mpr fun A hA μ ↦ ?_) ?_
  · let f : Fin 2 → Option (Fin 4) := ![some 0, some 1]
    let g : Fin 2 → Option (Fin 4) := ![some 2, some 3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (A - μ • (1 : Matrix _ _ ℝ)).submatrix f g
    have h02 : A (some 0) (some 2) = 0 :=
      not_ne_iff.mp ((hollow_offDiag hA (by decide)).not.mpr (by decide))
    have h13 : A (some 1) (some 3) = 0 :=
      not_ne_iff.mp ((hollow_offDiag hA (by decide)).not.mpr (by decide))
    have h03 : A (some 0) (some 3) ≠ 0 := (hollow_offDiag hA (by decide)).mpr (by decide)
    have h12 : A (some 1) (some 2) ≠ 0 := (hollow_offDiag hA (by decide)).mpr (by decide)
    have hdet : B.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [B, f, g, h02, h13, Matrix.one_apply, show (some (0 : Fin 4) ≠ some 2) by decide,
        show (some (0 : Fin 4) ≠ some 3) by decide, show (some (1 : Fin 4) ≠ some 2) by decide,
        show (some (1 : Fin 4) ≠ some 3) by decide, mul_ne_zero h03 h12]
    have hBrank : B.rank = 2 := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    have hle := hBrank ▸ Matrix.rank_submatrix_le (A - μ • (1 : Matrix _ _ ℝ)) f g
    rw [eigenvalueMultiplicity_eq_sub_rank (hollow_isSymm hA) μ, Fintype.card_option,
      Fintype.card_fin]
    omega
  · obtain ⟨B, hB, hm⟩ := mem_hollowOrderedMultiplicityLists_iff.mp wheelGraph_four_311_mem
    have h3 : (3 : ℕ) ∈ orderedMultiplicityList B := by rw [hm]; simp
    rw [orderedMultiplicityList_def, List.mem_map] at h3
    obtain ⟨μ, _, hμ⟩ := h3
    exact hμ ▸ eigenvalueMultiplicity_le_maxHollowMultiplicity hB μ

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun i : Fin 4 ↦ (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (by decide)⟩

private lemma wheel4_submatrix_cycle4_interlace {A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ}
    (hA : A ∈ hollowSymmPattern (wheelGraph 4) ℝ) (i : Fin 4) :
    let hA_h := isHermitian_of_isSymm (hollow_isSymm hA)
    let hB_h := isHermitian_of_isSymm
      (hollow_isSymm (submatrix_some_mem_hollowSymmPattern_cycleGraph hA))
    hA_h.eigenvaluesInc i.castSucc ≤ hB_h.eigenvaluesInc i ∧
      hB_h.eigenvaluesInc i ≤ hA_h.eigenvaluesInc i.succ ∧
      hB_h.eigenvaluesInc (Fin.rev (Fin.cast (Fintype.card_fin 4).symm i)) =
        -hB_h.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm i) := by
  intro hA_h hB_h
  let emb : Fin 4 ↪ Option (Fin 4) := ⟨some, Option.some_injective _⟩
  have hinter := Interlaces.submatrix hA_h emb
  have hcongr : hB_h.eigenvaluesInc i = (hA_h.submatrix emb).eigenvaluesInc i :=
    congrFun (Matrix.IsHermitian.eigenvaluesInc_congr rfl hB_h (hA_h.submatrix emb)) i
  refine ⟨hcongr ▸ hinter.le_eigenvaluesInc i, hcongr ▸ hinter.eigenvaluesInc_le i, ?_⟩
  exact eigenvaluesInc_rev_of_isBipartite isBipartite_cycleGraph_four
    (submatrix_some_mem_hollowSymmPattern_cycleGraph hA)
    (Fin.cast (Fintype.card_fin 4).symm i)

/-- **Proposition 4.13 (part 4, `\label{q0-wheel}`)**: $q_0(W_5) = 3$. -/
theorem wheelGraph_four_minHollowDistinctEigenvalues :
    minHollowDistinctEigenvalues (wheelGraph 4) = 3 := by
  refine le_antisymm ?_ (le_minHollowDistinctEigenvalues_iff.mpr fun A hA ↦ ?_)
  · obtain ⟨B, hB, hm⟩ := mem_hollowOrderedMultiplicityLists_iff.mp wheelGraph_four_311_mem
    have hle := minHollowDistinctEigenvalues_le hB
    rwa [← length_orderedMultiplicityList, hm] at hle
  · by_contra! hlt
    have hne_bot : wheelGraph 4 ≠ ⊥ := fun hbot ↦ by
      have : (wheelGraph 4).Adj none (some 0) := wheelGraph_adj_none_some 4 0
      rw [hbot] at this; exact this
    have hpos : 0 < distinctEigenvalueCount A := distinctEigenvalueCount_pos (hollow_isSymm hA)
    have hne1 : distinctEigenvalueCount A ≠ 1 := fun h1 ↦ hne_bot
      (minHollowDistinctEigenvalues_eq_one_iff.mp (le_antisymm
        ((minHollowDistinctEigenvalues_le hA).trans_eq h1) (minHollowDistinctEigenvalues_pos _)))
    have hq2 : distinctEigenvalueCount A = 2 := by omega
    rcases hmA : orderedMultiplicityList A with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · have := length_orderedMultiplicityList A; simp [hmA, hq2] at this
    · have := length_orderedMultiplicityList A; simp [hmA, hq2] at this
    swap
    · have := length_orderedMultiplicityList A; simp [hmA, hq2] at this
    have hsum : a + b = 5 := by simpa [hmA] using sum_orderedMultiplicityList (hollow_isSymm hA)
    have ha_pos : 0 < a := pos_of_mem_orderedMultiplicityList (by rw [hmA]; simp)
    have hb_pos : 0 < b := pos_of_mem_orderedMultiplicityList (by rw [hmA]; simp)
    have hle3 : ∀ x ∈ orderedMultiplicityList A, x ≤ 3 := fun x hx ↦ by
      rw [orderedMultiplicityList_def, List.mem_map] at hx
      obtain ⟨μ, _, rfl⟩ := hx
      exact (eigenvalueMultiplicity_le_maxHollowMultiplicity hA μ).trans_eq
        wheelGraph_four_maxHollowMultiplicity
    have ha_le : a ≤ 3 := hle3 a (by rw [hmA]; simp)
    have hb_le : b ≤ 3 := hle3 b (by rw [hmA]; simp)
    obtain ⟨A', hA', hmA'⟩ : ∃ A' ∈ hollowSymmPattern (wheelGraph 4) ℝ,
        orderedMultiplicityList A' = [3, 2] := by
      rcases (by omega : a = 3 ∧ b = 2 ∨ a = 2 ∧ b = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨A, hA, hmA⟩
      · exact ⟨-A, neg_mem_hollowSymmPattern _ ℝ hA,
          by rw [orderedMultiplicityList_neg (hollow_isSymm hA), hmA]; rfl⟩
    obtain ⟨μ₁, μ₂, hdist⟩ : ∃ μ₁ μ₂, distinctEigenvalues A' = [μ₁, μ₂] := by
      have hl : (distinctEigenvalues A').length = 2 := by
        rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, hmA']; rfl
      exact exists_pair_of_length_eq_two (distinctEigenvalues A') hl
    have hμ_lt : μ₁ < μ₂ :=
      (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A')).1 μ₂ (by simp)
    have htr : 3 * μ₁ + 2 * μ₂ = 0 := by
      simpa [hmA', hdist] using sum_orderedMultiplicityList_mul_distinctEigenvalues_eq_zero
        (hollow_isSymm hA') (hollow_isHollow hA')
    have hspec : symmSpectrum A' = Multiset.ofList [μ₁, μ₁, μ₁, μ₂, μ₂] := by
      rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A', hmA', hdist]; simp
    have hlist := list_ofFn_eigenvaluesInc_eq (hollow_isSymm hA')
      (by simp [List.pairwise_cons, hμ_lt.le]) hspec
    have hA0 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA') hlist (k := 0) (by decide)
      (by rfl : [μ₁, μ₁, μ₁, μ₂, μ₂][0]? = some μ₁)
    have hA1 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA') hlist (k := 1) (by decide)
      (by rfl : [μ₁, μ₁, μ₁, μ₂, μ₂][1]? = some μ₁)
    have hA3 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA') hlist (k := 3) (by decide)
      (by rfl : [μ₁, μ₁, μ₁, μ₂, μ₂][3]? = some μ₂)
    have hA4 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA') hlist (k := 4) (by decide)
      (by rfl : [μ₁, μ₁, μ₁, μ₂, μ₂][4]? = some μ₂)
    obtain ⟨h0l, h0u, _⟩ := wheel4_submatrix_cycle4_interlace hA' 0
    obtain ⟨h3l, h3u, h3rev⟩ := wheel4_submatrix_cycle4_interlace hA' 3
    have hB0 : (isHermitian_of_isSymm (hollow_isSymm
        (submatrix_some_mem_hollowSymmPattern_cycleGraph hA'))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 4).symm 0) = μ₁ :=
      le_antisymm (h0u.trans_eq hA1) (hA0.symm.trans_le h0l)
    have hB3 : (isHermitian_of_isSymm (hollow_isSymm
        (submatrix_some_mem_hollowSymmPattern_cycleGraph hA'))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 4).symm 3) = μ₂ :=
      le_antisymm (h3u.trans_eq hA4) (hA3.symm.trans_le h3l)
    have hrev3 : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 3) =
        Fin.cast (Fintype.card_fin 4).symm 0 := by decide
    rw [hrev3, hB0, hB3] at h3rev
    linarith

/-- **Remark after Proposition 4.13 (`main.tex:805`)**: $q(W_5) = 2$, witnessed by a symmetric
matrix `M ∈ (wheelGraph 4).symmPattern ℝ` satisfying `M ^ 2 = 25 • 1`. -/
theorem wheelGraph_four_minDistinctEigenvalues : minDistinctEigenvalues (wheelGraph 4) = 2 := by
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![1, 4, 0, -2, 2; 4, -2, 1, 0, 2; 0, 1, -2, 4, 2; -2, 0, 4, 1, 2; 2, 2, 2, 2, -3]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_pat : M.reindex optFin4Equiv optFin4Equiv ∈ (wheelGraph 4).symmPattern ℝ := by
    rw [mem_symmPattern_iff]
    refine ⟨hM.submatrix _, fun x y hxy ↦ ?_⟩
    obtain ⟨i, rfl⟩ := optFin4Equiv.surjective x
    obtain ⟨j, rfl⟩ := optFin4Equiv.surjective y
    have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      wheelGraph_four_adj_optFin4_iff]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [M]
  have hM_sq : M ^ 2 = (25 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five]
  have hsub : (symmSpectrum M).toFinset ⊆ ({-5, 5} : Finset ℝ) := fun μ hμ ↦ by
    have hmem :=
      (symmSpectrum_sq hM) ▸ Multiset.mem_map.mpr ⟨μ, Multiset.mem_toFinset.mp hμ, rfl⟩
    rw [hM_sq, symmSpectrum_smul isSymm_one 25, symmSpectrum_one,
      Fintype.card_fin] at hmem
    simp only [Multiset.map_replicate, Multiset.mem_replicate] at hmem
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [hmem.2] : μ ^ 2 = 5 ^ 2) with
      rfl | rfl <;> simp
  have hq_le : distinctEigenvalueCount (M.reindex optFin4Equiv optFin4Equiv) ≤ 2 := by
    rw [distinctEigenvalueCount_reindex, distinctEigenvalueCount_def]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hne_bot : wheelGraph 4 ≠ ⊥ := fun hbot ↦ by
    have : (wheelGraph 4).Adj none (some 0) := wheelGraph_adj_none_some 4 0
    rw [hbot] at this; exact this
  have hpos := minDistinctEigenvalues_pos (wheelGraph 4)
  have hne1 : minDistinctEigenvalues (wheelGraph 4) ≠ 1 :=
    mt minDistinctEigenvalues_eq_one_iff.mp hne_bot
  have hle := (minDistinctEigenvalues_le hM_pat).trans hq_le
  omega

/-- **Remark after Proposition 4.13 (`main.tex:805`)**: $W_5$ is a connected graph with
$q(W_5) < q_0(W_5)$ (`2 < 3`). -/
theorem wheelGraph_four_minDistinctEigenvalues_lt_minHollowDistinctEigenvalues :
    minDistinctEigenvalues (wheelGraph 4) < minHollowDistinctEigenvalues (wheelGraph 4) := by
  rw [wheelGraph_four_minDistinctEigenvalues, wheelGraph_four_minHollowDistinctEigenvalues]
  decide

private lemma wheelGraph_four_212_mem :
    [2, 1, 2] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) ∧
      4 ≤ maxHollowRank (wheelGraph 4) := by
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, -1, 1; 1, 0, -1, 0, 1; 0, -1, 0, 1, 1; -1, 0, 1, 0, 1; 1, 1, 1, 1, 0]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_mem : M.reindex optFin4Equiv optFin4Equiv ∈ hollowSymmPattern (wheelGraph 4) ℝ :=
    reindex_mem_hollowSymmPattern_wheel4 hM (fun i ↦ by fin_cases i <;> simp [M])
      (fun i j hlt ↦ by
        rw [wheelGraph_four_adj_optFin4_iff]
        fin_cases i <;> fin_cases j <;> simp at hlt <;> simp [M])
  let v : Fin 5 → Fin 5 → ℝ
    | 0 => ![1, 1, 1, 1, -2]
    | 1 => ![1, -1, -1, 1, 0]
    | 2 => ![1, -1, 1, -1, 0]
    | 3 => ![1, 1, -1, -1, 0]
    | 4 => ![1, 1, 1, 1, 2]
  let μ : Fin 5 → ℝ := ![-2, -2, 0, 2, 2]
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    fin_cases k <;> exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
  have hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp at hjk <;> norm_num [v, dotProduct, Fin.sum_univ_five]
  have hv_eig : ∀ k, M *ᵥ v k = μ k • v k := fun k ↦ by
    ext i; fin_cases k <;> fin_cases i <;>
      norm_num [M, v, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  let μ3 : Fin 3 → ℝ := ![-2, 0, 2]
  let m3 : Fin 3 → ℕ := ![2, 1, 2]
  have hsum : Finset.univ.val.map μ = ∑ i : Fin 3, Multiset.replicate (m3 i) (μ3 i) := by
    rw [map_fin5_eq_singletons, sum_fin3_replicates]
    simp [μ, μ3, m3, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl
  obtain ⟨hsp, homl⟩ := oml_fin5_of_orth hM v μ hv_pos hv_orth hv_eig
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [μ3])
    (fun i ↦ by fin_cases i <;> norm_num [m3]) hsum
  have hm0 : eigenvalueMultiplicity M 0 = 1 := by
    rw [eigenvalueMultiplicity_def, hsp, Fin.sum_univ_three]
    simp [μ3, m3]
  rw [eigenvalueMultiplicity_zero hM, Fintype.card_fin] at hm0
  have hMrank : M.rank = 4 := by have := M.rank_le_card_width; simp at this; omega
  refine ⟨mem_hollowOrderedMultiplicityLists_iff.mpr
      ⟨_, hM_mem, by rw [orderedMultiplicityList_reindex]; simpa [m3] using homl⟩,
    ?_⟩
  have hBrank : (M.reindex optFin4Equiv optFin4Equiv).rank = 4 := by simpa using hMrank
  exact hBrank.symm.trans_le (rank_le_maxHollowRank hM_mem)

private lemma wheelGraph_four_221_mem :
    [2, 2, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
  let s2 := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := by positivity
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 1, s2; 1, 0, 1, 0, s2; 0, 1, 0, 1, s2; 1, 0, 1, 0, s2; s2, s2, s2, s2, 0]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_mem : M.reindex optFin4Equiv optFin4Equiv ∈ hollowSymmPattern (wheelGraph 4) ℝ :=
    reindex_mem_hollowSymmPattern_wheel4 hM (fun i ↦ by fin_cases i <;> simp [M])
      (fun i j hlt ↦ by
        rw [wheelGraph_four_adj_optFin4_iff]
        fin_cases i <;> fin_cases j <;> simp at hlt <;> simp [M, hs2_ne])
  let v : Fin 5 → Fin 5 → ℝ
    | 0 => ![1, -1, 1, -1, 0]
    | 1 => ![1, 1, 1, 1, -2 * s2]
    | 2 => ![1, 0, -1, 0, 0]
    | 3 => ![0, 1, 0, -1, 0]
    | 4 => ![1, 1, 1, 1, s2]
  let μ : Fin 5 → ℝ := ![-2, -2, 0, 0, 4]
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    fin_cases k
    · exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
    · exact dot_self_pos_of_ne_zero (i := 1) (by norm_num [v])
    · exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
  have hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp at hjk <;>
      simp [v, dotProduct, Fin.sum_univ_five]; nlinarith [hs2]
  have hv_eig : ∀ k, M *ᵥ v k = μ k • v k := fun k ↦ by
    ext i; fin_cases k <;> fin_cases i <;>
      simp [M, v, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> nlinarith [hs2]
  let μ3 : Fin 3 → ℝ := ![-2, 0, 4]
  let m3 : Fin 3 → ℕ := ![2, 2, 1]
  have hsum : Finset.univ.val.map μ = ∑ i : Fin 3, Multiset.replicate (m3 i) (μ3 i) := by
    rw [map_fin5_eq_singletons, sum_fin3_replicates]
    simp [μ, μ3, m3, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl
  obtain ⟨_, homl⟩ := oml_fin5_of_orth hM v μ hv_pos hv_orth hv_eig
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [μ3])
    (fun i ↦ by fin_cases i <;> norm_num [m3]) hsum
  exact mem_hollowOrderedMultiplicityLists_iff.mpr
    ⟨_, hM_mem, by rw [orderedMultiplicityList_reindex]; simpa [m3] using homl⟩

private lemma wheelGraph_four_2111_mem :
    [2, 1, 1, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
  let R : Matrix (Fin 3) (Fin 5) ℝ :=
    !![1, 2 / 3, 0, 2 / 3, -1 / 3; 0, 2 / 3, 1, -1 / 3, 2 / 3; 0, 1 / 3, 0, -2 / 3, 2 / 3]
  let M : Matrix (Fin 5) (Fin 5) ℝ := Rᵀ * R - 1
  have hM : M.IsSymm := by ext i j; simp [M, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hM_mem : M.reindex optFin4Equiv optFin4Equiv ∈ hollowSymmPattern (wheelGraph 4) ℝ :=
    reindex_mem_hollowSymmPattern_wheel4 hM
      (fun i ↦ by fin_cases i <;> norm_num [M, R, Matrix.mul_apply, Fin.sum_univ_three])
      (fun i j hlt ↦ by
        rw [wheelGraph_four_adj_optFin4_iff]
        fin_cases i <;> fin_cases j <;> simp at hlt <;>
          norm_num [M, R, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three])
  let s401 := Real.sqrt 401
  have hs401 : s401 ^ 2 = 401 := Real.sq_sqrt (by norm_num)
  let sm : ℝ := (-9 - s401) / 8
  let sp : ℝ := (-9 + s401) / 8
  have hsm_quad : 4 * sm ^ 2 + 9 * sm - 20 = 0 := by dsimp [sm]; linear_combination hs401 / 16
  have hsp_quad : 4 * sp ^ 2 + 9 * sp - 20 = 0 := by dsimp [sp]; linear_combination hs401 / 16
  have hs_sum : sm + sp = -9 / 4 := by dsimp [sm, sp]; ring
  have hs_prod : sm * sp = -5 := by dsimp [sm, sp]; linear_combination -hs401 / 64
  let v : Fin 5 → Fin 5 → ℝ
    | 0 => ![-2, 2, -1, 1, 0]
    | 1 => ![1, -6, -2, 12, 15]
    | 2 => ![-3, 2 + sm, 6, -4 - 2 * sm, 5 + 2 * sm]
    | 3 => ![2, 2, 1, 1, 0]
    | 4 => ![-3, 2 + sp, 6, -4 - 2 * sp, 5 + 2 * sp]
  let μ : Fin 5 → ℝ := ![-1, -1, 1 + 4 * sm / 9, 1, 1 + 4 * sp / 9]
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    fin_cases k <;> exact dot_self_pos_of_ne_zero (i := 0) (by norm_num [v])
  have h24 : 90 + sm * 20 + sm * sp * 9 + sp * 20 = 0 := by
    calc 90 + sm * 20 + sm * sp * 9 + sp * 20
        = 90 + 20 * (sm + sp) + 9 * (sm * sp) := by ring
      _ = 0 := by rw [hs_sum, hs_prod]; norm_num
  have hdot_eval (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
      (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → ℝ) ⬝ᵥ ![b₀, b₁, b₂, b₃, b₄] =
        a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ := by
    simp [dotProduct, Fin.sum_univ_five, add_assoc]
  have hv_orth : ∀ j k : Fin 5, j < k → v j ⬝ᵥ v k = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hjk (by decide)
      | (dsimp only [v]; rw [hdot_eval]; first | (ring; done) | (ring_nf; exact h24))
  have hM_eq : M = !![0, 2 / 3, 0, 2 / 3, -1 / 3; 2 / 3, 0, 2 / 3, 0, 4 / 9;
      0, 2 / 3, 0, -1 / 3, 2 / 3; 2 / 3, 0, -1 / 3, 0, -8 / 9;
      -1 / 3, 4 / 9, 2 / 3, -8 / 9, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, R, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  have heig_root (s : ℝ) (hs : 4 * s ^ 2 + 9 * s - 20 = 0) :
      M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] =
        (1 + 4 * s / 9) • ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] := by
    have hs_sq : s ^ 2 = (20 - 9 * s) / 4 := eq_div_of_mul_eq (by norm_num) (by linarith)
    have hr0 : (M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s]) 0 =
        (1 + 4 * s / 9) * (-3) := by
      rw [hM_eq]
      change ![0, 2 / 3, 0, 2 / 3, -1 / 3] ⬝ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] = _
      rw [hdot_eval]; ring
    have hr1 : (M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s]) 1 =
        (1 + 4 * s / 9) * (2 + s) := by
      rw [hM_eq]
      change ![2 / 3, 0, 2 / 3, 0, 4 / 9] ⬝ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] = _
      rw [hdot_eval]; ring_nf; rw [hs_sq]; ring
    have hr2 : (M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s]) 2 =
        (1 + 4 * s / 9) * 6 := by
      rw [hM_eq]
      change ![0, 2 / 3, 0, -1 / 3, 2 / 3] ⬝ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] = _
      rw [hdot_eval]; ring
    have hr3 : (M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s]) 3 =
        (1 + 4 * s / 9) * (-4 - 2 * s) := by
      rw [hM_eq]
      change ![2 / 3, 0, -1 / 3, 0, -8 / 9] ⬝ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] = _
      rw [hdot_eval]; ring_nf; rw [hs_sq]; ring
    have hr4 : (M *ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s]) 4 =
        (1 + 4 * s / 9) * (5 + 2 * s) := by
      rw [hM_eq]
      change ![-1 / 3, 4 / 9, 2 / 3, -8 / 9, 0] ⬝ᵥ ![-3, 2 + s, 6, -4 - 2 * s, 5 + 2 * s] = _
      rw [hdot_eval]; ring_nf; rw [hs_sq]; ring
    ext i; fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  have hv_eig : ∀ k, M *ᵥ v k = μ k • v k := fun k ↦ by
    fin_cases k
    · ext i; fin_cases i <;> norm_num [M, R, v, μ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_five]
    · ext i; fin_cases i <;> norm_num [M, R, v, μ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_five]
    · exact heig_root sm hsm_quad
    · ext i; fin_cases i <;> norm_num [M, R, v, μ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_five]
    · exact heig_root sp hsp_quad
  have hlam_m : 1 + 4 * sm / 9 = (9 - s401) / 18 := by dsimp [sm]; ring
  have hlam_p : 1 + 4 * sp / 9 = (9 + s401) / 18 := by dsimp [sp]; ring
  have hs401_lo : 9 < s401 := by nlinarith [hs401, Real.sqrt_nonneg 401]
  have hs401_hi : s401 < 27 := by nlinarith [hs401, Real.sqrt_nonneg 401]
  let μ4 : Fin 4 → ℝ := ![-1, (9 - s401) / 18, 1, (9 + s401) / 18]
  let m4 : Fin 4 → ℕ := ![2, 1, 1, 1]
  have hsum : Finset.univ.val.map μ = ∑ i : Fin 4, Multiset.replicate (m4 i) (μ4 i) := by
    rw [map_fin5_eq_singletons, sum_fin4_replicates]
    simp [μ, μ4, m4, hlam_m, hlam_p, Multiset.replicate_succ, ← Multiset.singleton_add]
  obtain ⟨_, homl⟩ := oml_fin5_of_orth hM v μ hv_pos hv_orth hv_eig
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> simp [μ4] <;> linarith)
    (fun i ↦ by fin_cases i <;> norm_num [m4]) hsum
  exact mem_hollowOrderedMultiplicityLists_iff.mpr
    ⟨_, hM_mem, by rw [orderedMultiplicityList_reindex]; simpa [m4] using homl⟩

private lemma not_mem_131_wheelGraph_four :
    [1, 3, 1] ∉ hollowOrderedMultiplicityLists (wheelGraph 4) := by
  rintro hmem
  obtain ⟨A, hA, hm⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  obtain ⟨α, β, γ, hdist⟩ : ∃ α β γ, distinctEigenvalues A = [α, β, γ] := by
    have hl : (distinctEigenvalues A).length = 3 := by
      rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, hm]; rfl
    exact exists_triple_of_length_eq_three (distinctEigenvalues A) hl
  have hpair := hdist ▸ pairwise_lt_distinctEigenvalues A
  have hαβ : α < β := (List.pairwise_cons.mp hpair).1 β (by simp)
  have hβγ : β < γ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 γ (by simp)
  have hspec : symmSpectrum A = Multiset.ofList [α, β, β, β, γ] := by
    rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A, hm, hdist]; simp
  have hlist := list_ofFn_eigenvaluesInc_eq (hollow_isSymm hA)
    (by simp [List.pairwise_cons, hαβ.le, hβγ.le, (hαβ.trans hβγ).le]) hspec
  have hA1 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA) hlist (k := 1) (by decide)
    (by rfl : [α, β, β, β, γ][1]? = some β)
  have hA2 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA) hlist (k := 2) (by decide)
    (by rfl : [α, β, β, β, γ][2]? = some β)
  have hA3 := eigenvaluesInc_idx_eq_of_list (hollow_isSymm hA) hlist (k := 3) (by decide)
    (by rfl : [α, β, β, β, γ][3]? = some β)
  obtain ⟨h1l, h1u, h1rev⟩ := wheel4_submatrix_cycle4_interlace hA 1
  obtain ⟨h2l, h2u, _⟩ := wheel4_submatrix_cycle4_interlace hA 2
  have hB1 : (isHermitian_of_isSymm (hollow_isSymm
      (submatrix_some_mem_hollowSymmPattern_cycleGraph hA))).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 4).symm 1) = β :=
    le_antisymm (h1u.trans_eq hA2) (hA1.symm.trans_le h1l)
  have hB2 : (isHermitian_of_isSymm (hollow_isSymm
      (submatrix_some_mem_hollowSymmPattern_cycleGraph hA))).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 4).symm 2) = β :=
    le_antisymm (h2u.trans_eq hA3) (hA2.symm.trans_le h2l)
  have hrev1 : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 1) =
      Fin.cast (Fintype.card_fin 4).symm 2 := by decide
  rw [hrev1, hB1, hB2] at h1rev
  have hβ0 : β = 0 := by linarith
  have hm0 : 3 ≤ eigenvalueMultiplicity A 0 := by
    rw [eigenvalueMultiplicity_def, hspec, hβ0]
    simp [Multiset.coe_count, List.count_cons]; omega
  rw [eigenvalueMultiplicity_zero (hollow_isSymm hA), Fintype.card_option, Fintype.card_fin] at hm0
  have hr := wheelGraph_four_rank_ge_three hA
  omega

/-- **Proposition 4.14 (`\label{oml-wheel}`)**: exact determination of
$\mathbf{m}_0(W_5)$. -/
theorem wheelGraph_four_hollowOrderedMultiplicityLists :
    hollowOrderedMultiplicityLists (wheelGraph 4) =
      { [3, 1, 1], [1, 1, 3], [2, 1, 2], [2, 2, 1], [1, 2, 2],
        [2, 1, 1, 1], [1, 1, 1, 2], [1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1] } := by
  ext m
  constructor
  · intro hm
    obtain ⟨A, hA, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
    have hsum : (orderedMultiplicityList A).sum = 5 := by
      simpa using sum_orderedMultiplicityList (hollow_isSymm hA)
    have hpos : ∀ x ∈ orderedMultiplicityList A, 0 < x :=
      fun _ hx ↦ pos_of_mem_orderedMultiplicityList hx
    have hle3 : ∀ x ∈ orderedMultiplicityList A, x ≤ 3 := fun x hx ↦ by
      rw [orderedMultiplicityList_def, List.mem_map] at hx
      obtain ⟨μ, _, rfl⟩ := hx
      exact (eigenvalueMultiplicity_le_maxHollowMultiplicity hA μ).trans_eq
        wheelGraph_four_maxHollowMultiplicity
    have hlen3 : 3 ≤ (orderedMultiplicityList A).length := by
      rw [length_orderedMultiplicityList, ← wheelGraph_four_minHollowDistinctEigenvalues]
      exact minHollowDistinctEigenvalues_le hA
    have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons y ys ih =>
        have := hl y (by simp); have := ih fun z hz ↦ hl z (by simp [hz]); simp; omega
    rcases hl : orderedMultiplicityList A with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    · simp [hl] at hlen3
    · simp [hl] at hlen3
    · simp [hl] at hlen3
    · rw [hl] at hsum hpos hle3
      have ha1 : 1 ≤ a := hpos a (by simp); have ha3 : a ≤ 3 := hle3 a (by simp)
      have hb1 : 1 ≤ b := hpos b (by simp); have hb3 : b ≤ 3 := hle3 b (by simp)
      have hc1 : 1 ≤ c := hpos c (by simp); have hc3 : c ≤ 3 := hle3 c (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      interval_cases a <;> interval_cases b <;> interval_cases c <;>
        first
        | omega
        | (simp; done)
        | exact False.elim (not_mem_131_wheelGraph_four
            (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, hl⟩))
    · rw [hl] at hsum hpos
      have ha1 : 1 ≤ a := hpos a (by simp); have hb1 : 1 ≤ b := hpos b (by simp)
      have hc1 : 1 ≤ c := hpos c (by simp); have hd1 : 1 ≤ d := hpos d (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha2 : a ≤ 2 := by omega
      have hb2 : b ≤ 2 := by omega
      have hc2 : c ≤ 2 := by omega
      have hd2 : d ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
        first | omega | simp
    · have hl_len := hlen_le_sum l (fun z hz ↦ hpos z (by rw [hl]; simp [hz]))
      rw [hl] at hsum hpos
      have ha : 1 ≤ a := hpos a (by simp); have hb : 1 ≤ b := hpos b (by simp)
      have hc : 1 ≤ c := hpos c (by simp); have hd : 1 ≤ d := hpos d (by simp)
      have he : 1 ≤ e := hpos e (by simp)
      simp only [List.sum_cons] at hsum
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0
      have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by simp at hsum; omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
  · intro hm
    have h311 := wheelGraph_four_311_mem
    have h113 : [1, 1, 3] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
      simpa using reverse_mem_hollowOrderedMultiplicityLists h311
    have h212 := wheelGraph_four_212_mem.1
    have h221 := wheelGraph_four_221_mem
    have h122 : [1, 2, 2] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
      simpa using reverse_mem_hollowOrderedMultiplicityLists h221
    have h2111 := wheelGraph_four_2111_mem
    have h1112 : [1, 1, 1, 2] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
      simpa using reverse_mem_hollowOrderedMultiplicityLists h2111
    have h1121 : [1, 1, 2, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) :=
      mem_hollowOrderedMultiplicityLists_iff.mpr
        ⟨(wheelGraph 4).adjMatrix ℝ, adjMatrix_mem_hollowSymmPattern _ ℝ,
          wheelGraph_four_adjMatrix_spec.2⟩
    have h1211 : [1, 2, 1, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
      simpa using reverse_mem_hollowOrderedMultiplicityLists h1121
    have h11111 : [1, 1, 1, 1, 1] ∈ hollowOrderedMultiplicityLists (wheelGraph 4) := by
      obtain ⟨B, hB, hBoml⟩ := exists_hollowSymmPattern_all_one_of_card_sub_one_le_maxHollowRank
        (G := wheelGraph 4) (by
          simp only [Fintype.card_option, Fintype.card_fin, Nat.reduceAdd, Nat.add_one_sub_one]
          exact wheelGraph_four_212_mem.2)
      exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨B, hB, by simpa using hBoml⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end WheelFive

end Papers.arxiv_2202_02633
