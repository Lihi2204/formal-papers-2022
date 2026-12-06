module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.FrobeniusWords
public import Papers.arxiv_2210_12982.Continuants

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius Continued Fractions, Fibonacci Segments, and Snake Diagrams

Formalization of Section 3.2 (Theorem 3.6 continuant matrices and continued fractions of `m / r`,
Example 3.7, Fibonacci segments, Corollary 3.8 reconstruction, and snake diagram combinatorics)
of Markus Perling, *Unfocused notes on the Markoff equation and T-Singularities*
(`arXiv:2210.12982v1`).

## Main declarations & source correspondence

- **Theorem 3.6**: `frobeniusCF_continuants`, `frobeniusS_continuant`,
  `cfNat_frobeniusCF`, `isCanonicalCF_frobeniusCF`, `frobeniusCF_eq_canonicalCFNat`,
  `frobenius_theorem`.
- **Example 3.7, Fibonacci segments, Corollary 3.8, & Snake**:
  `frobenius_example_8_5`, `frobenius_complement_witness_3_5`, `fibonacciSegment`,
  `cfNat_fibonacciSegment_even`, `frobeniusSegments`, `flatten_frobeniusSegments`,
  `frobenius_corollary`, `reconstruct_from_frobeniusCF`, `eq_of_div_rG_eq`, `snakeBoxes`,
  `snakeBoxLabel`, `snakeRowList`, `snakeRowList_eq_fibonacciSegment`, `snakeBoxes_card`,
  `snakeDiagram_eq_frobeniusCF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12982

/-! ### 1. Continuant Matrices and Continued Fraction of `m / r` -/
@[simp] private lemma sbLeft_left (S : SBTriple) : (sbLeft S).left = S.left := rfl
@[simp] private lemma sbLeft_right (S : SBTriple) : (sbLeft S).right = S.mid := rfl
@[simp] private lemma sbRight_left (S : SBTriple) : (sbRight S).left = S.mid := rfl
@[simp] private lemma sbRight_right (S : SBTriple) : (sbRight S).right = S.right := rfl
private lemma tail_two_append (l : List ℕ) : ([2] ++ l ++ [2]).tail = l ++ [2] := rfl
private lemma continuant_replicate_one_append_two (k : ℕ) :
    GenContFract.continuant (List.replicate k 1 ++ [2]) = Nat.fib (k + 3) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← continuant_append_one,
    show List.replicate k 1 ++ [1, 1] = List.replicate (k + 2) 1 by
      rw [List.replicate_add]; rfl, GenContFract.continuant_replicate_one]; simp
private lemma continuant_two_replicate_one_two (k : ℕ) :
    GenContFract.continuant ([2] ++ List.replicate k 1 ++ [2]) = Nat.fib (k + 5) := by
  cases k with
  | zero => rw [show [2] ++ List.replicate 0 (1 : ℕ) ++ [2] = [2, 2] from rfl, continuant_two]; rfl
  | succ k =>
    rw [show [2] ++ List.replicate (k + 1) (1 : ℕ) ++ [2] =
        2 :: 1 :: (List.replicate k 1 ++ [2]) from rfl, GenContFract.continuant_cons_cons,
      show (1 : ℕ) :: (List.replicate k 1 ++ [2]) = List.replicate (k + 1) 1 ++ [2] from rfl,
      continuant_replicate_one_append_two (k + 1), continuant_replicate_one_append_two k,
      show k + 1 + 5 = (k + 4) + 2 by omega, show k + 1 + 3 = k + 4 by omega,
      Nat.fib_add_two (n := k + 4), show (k + 4) + 1 = (k + 3) + 2 from rfl,
      Nat.fib_add_two (n := k + 3), show (k + 3) + 1 = k + 4 from rfl]; omega
private lemma continuant_replicate_two (k : ℕ) :
    GenContFract.continuant (List.replicate k 2) = pell (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp; rfl
  | more k ih0 ih1 =>
    rw [List.replicate_succ, List.replicate_succ, GenContFract.continuant_cons_cons,
      ← List.replicate_succ, ih0, ih1]; exact (pell_add_two (k + 1)).symm
private lemma eq_replicate_L_of_left_snd_zero {p : TreePath} (h : (sbAt p).left.2 = 0) :
    p = List.replicate p.length .L := by
  induction p using List.reverseRecOn with | nil => rfl | append_singleton q d ih =>
    cases d
    · simp only [sbAt_snoc_L, sbLeft_left] at h
      rw [List.length_append, List.length_singleton, List.replicate_succ', ← ih h]
    · simp only [sbAt_snoc_R, sbRight_left] at h; exact absurd h (sbAt_mid_pos q).2.ne'
private lemma eq_replicate_R_of_right_fst_zero {p : TreePath} (h : (sbAt p).right.1 = 0) :
    p = List.replicate p.length .R := by
  induction p using List.reverseRecOn with | nil => rfl | append_singleton q d ih =>
    cases d
    · simp only [sbAt_snoc_L, sbLeft_right] at h; exact absurd h (sbAt_mid_pos q).1.ne'
    · simp only [sbAt_snoc_R, sbRight_right] at h
      rw [List.length_append, List.length_singleton, List.replicate_succ', ← ih h]
private lemma dropLast_frobeniusCF (μ ν : ℕ) :
    (frobeniusCF μ ν).dropLast = 2 :: frobeniusS μ ν := by
  rw [frobeniusCF_def, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
    List.append_nil, List.singleton_append]
private lemma dropLast_frobeniusCF_eq_tail_reverse {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν)
    (hcop : Nat.Coprime μ ν) : (frobeniusCF μ ν).dropLast = (frobeniusCF μ ν).tail.reverse := by
  rw [dropLast_frobeniusCF, frobeniusCF_def, List.singleton_append, List.cons_append,
    List.tail_cons, List.reverse_append, frobeniusS_reverse hμ hν hcop]; rfl
private lemma frobeniusS_continuant_from_cf {μ ν : ℕ} {m r s : ℤ}
    (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) (hm : 0 < m) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hsq : r ^ 2 = -1 + s * m)
    (hK : GenContFract.continuant (frobeniusCF μ ν) = m.natAbs)
    (hKt : GenContFract.continuant (frobeniusCF μ ν).tail = r.natAbs) :
    GenContFract.continuant (frobeniusS μ ν) = s.natAbs := by
  let S := frobeniusS μ ν
  have hcas := continuant_cassini_special (2 : ℤ) (S.map Nat.cast) 2
  have hlen_even : (-1 : ℤ) ^ (S.map (Nat.cast : ℕ → ℤ)).length = 1 := by
    rw [List.length_map, frobeniusS_length hμ hν hcop]; simp [pow_mul]
  have hA : (2 : ℤ) :: S.map Nat.cast ++ [2] = (frobeniusCF μ ν).map Nat.cast := by
    simp [frobeniusCF_def, S]
  have hAt : S.map (Nat.cast : ℕ → ℤ) ++ [2] = (frobeniusCF μ ν).tail.map Nat.cast := by
    simp [frobeniusCF_def, S]
  have hAd : (2 : ℤ) :: S.map Nat.cast = (frobeniusCF μ ν).dropLast.map Nat.cast := by
    rw [dropLast_frobeniusCF]; simp [S]
  have hKdrop : GenContFract.continuant (frobeniusCF μ ν).dropLast = r.natAbs := by
    rw [dropLast_frobeniusCF_eq_tail_reverse hμ hν hcop, GenContFract.continuant_reverse, hKt]
  rw [hA, hAt, hAd, continuant_map_natCast, continuant_map_natCast, continuant_map_natCast,
    continuant_map_natCast, hlen_even, hK, hKt, hKdrop, Int.natAbs_of_nonneg hm.le,
    Int.natAbs_of_nonneg hr] at hcas
  have hs_eq : ((GenContFract.continuant S : ℕ) : ℤ) = s :=
    mul_left_cancel₀ hm.ne' (by linear_combination hcas + hsq)
  exact_mod_cast (hs_eq.trans (Int.natAbs_of_nonneg hs).symm)
private lemma continuantMatrix_frobeniusCF {μ ν : ℕ} {m r s : ℤ}
    (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) (hm : 0 < m) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hsq : r ^ 2 = -1 + s * m)
    (hK : GenContFract.continuant (frobeniusCF μ ν) = m.natAbs)
    (hKt : GenContFract.continuant (frobeniusCF μ ν).tail = r.natAbs) :
    GenContFract.continuantMatrix ((frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![m, r], ![r, s]] := by
  have hKs := frobeniusS_continuant_from_cf hμ hν hcop hm hr hs hsq hK hKt
  have hKdrop : GenContFract.continuant (frobeniusCF μ ν).dropLast = r.natAbs := by
    rw [dropLast_frobeniusCF_eq_tail_reverse hμ hν hcop, GenContFract.continuant_reverse, hKt]
  have h00 : GenContFract.continuantMatrix ((frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ)) 0 0 = m := by
    rw [GenContFract.continuantMatrix_zero_zero, continuant_map_natCast, hK,
      Int.natAbs_of_nonneg hm.le]
  have h01 : GenContFract.continuantMatrix ((frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ)) 0 1 = r := by
    rw [show (frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ) =
        ((frobeniusCF μ ν).dropLast.map (Nat.cast : ℕ → ℤ)) ++ [(2 : ℤ)] by
        rw [dropLast_frobeniusCF]; simp [frobeniusCF_def],
      GenContFract.continuantMatrix_zero_one, continuant_map_natCast, hKdrop,
      Int.natAbs_of_nonneg hr]
  have h10 : GenContFract.continuantMatrix ((frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ)) 1 0 = r := by
    rw [show (frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ) =
        (2 : ℤ) :: ((frobeniusCF μ ν).tail.map (Nat.cast : ℕ → ℤ)) by simp [frobeniusCF_def],
      GenContFract.continuantMatrix_one_zero, continuant_map_natCast, hKt, Int.natAbs_of_nonneg hr]
  have h11 : GenContFract.continuantMatrix ((frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ)) 1 1 = s := by
    rw [show (frobeniusCF μ ν).map (Nat.cast : ℕ → ℤ) =
        (2 : ℤ) :: ((frobeniusS μ ν).map (Nat.cast : ℕ → ℤ)) ++ [(2 : ℤ)] by
        simp [frobeniusCF_def],
      GenContFract.continuantMatrix_one_one, continuant_map_natCast, hKs, Int.natAbs_of_nonneg hs]
  ext i j; match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 1, 0 => exact h10 | 1, 1 => exact h11
private lemma continuantMatrix_B_word (C : List ℕ) (hC : ∃ S, C = [2] ++ S ++ [2]) :
    let B := [2, 1, 1] ++ C.tail
    GenContFract.continuantMatrix (B.map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![(3 : ℤ), -1], ![1, 0]] *
        GenContFract.continuantMatrix (C.map (Nat.cast : ℕ → ℤ)) := by
  obtain ⟨S, rfl⟩ := hC; dsimp only
  have h1 : List.map (Nat.cast : ℕ → ℤ) ([2, 1, 1] ++ ([2] ++ S ++ [2]).tail) =
      [(2 : ℤ), 1, 1] ++ List.map Nat.cast ([2] ++ S ++ [2]).tail := by simp
  have h2 : List.map (Nat.cast : ℕ → ℤ) ([2] ++ S ++ [2]) =
      [(2 : ℤ)] ++ List.map Nat.cast ([2] ++ S ++ [2]).tail := by simp
  rw [h1, h2, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append,
    ← Matrix.mul_assoc]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private def sbLeftInv (q : TreePath) : Prop :=
  ((sbAt q).left.2 = 0) ∨ (0 < (sbAt q).left.1 ∧ 0 < (sbAt q).left.2 ∧
    GenContFract.continuant (frobeniusCF (sbAt q).left.1 (sbAt q).left.2) =
      (markoffAt q).e.natAbs ∧
    GenContFract.continuant (frobeniusCF (sbAt q).left.1 (sbAt q).left.2).tail =
      (markoffAt q).rE.natAbs)
private def sbRightInv (q : TreePath) : Prop :=
  ((sbAt q).right.1 = 0) ∨ (0 < (sbAt q).right.1 ∧ 0 < (sbAt q).right.2 ∧
    GenContFract.continuant (frobeniusCF (sbAt q).right.1 (sbAt q).right.2) =
      (markoffAt q).f.natAbs ∧
    GenContFract.continuant (frobeniusCF (sbAt q).right.1 (sbAt q).right.2).tail =
      (markoffAt q).rF.natAbs)
private lemma tree_frobeniusCF_mid_step (q : TreePath) (hL : sbLeftInv q) (hR : sbRightInv q) :
    GenContFract.continuant (frobeniusCF (sbAt q).mid.1 (sbAt q).mid.2) = (markoffAt q).g.natAbs ∧
      GenContFract.continuant (frobeniusCF (sbAt q).mid.1 (sbAt q).mid.2).tail =
        (markoffAt q).rG.natAbs := by
  rcases hL with hl0 | ⟨hl1, hl2, hKe, hKte⟩
  · have hq := eq_replicate_L_of_left_snd_zero hl0; set k := q.length
    rw [hq, sbAt_replicate_L k]
    have hm := markoffAt_replicate_L k; have hw := markoffAt_replicate_L_weights k
    have hcf : frobeniusCF (k + 1) 1 = [2] ++ List.replicate (2 * k) 1 ++ [2] := by
      simp [frobeniusCF_def, frobeniusS_one_right]
    rw [hcf, hm.2.1, hw.2.1]; refine ⟨by simpa using continuant_two_replicate_one_two (2 * k), ?_⟩
    simpa using continuant_replicate_one_append_two (2 * k)
  · rcases hR with hr0 | ⟨hr1, hr2, hKf, hKtf⟩
    · have hq := eq_replicate_R_of_right_fst_zero hr0; set k := q.length
      rw [hq, sbAt_replicate_R k]
      have hm := markoffAt_replicate_R k; have hw := markoffAt_replicate_R_weights k
      have hcf : frobeniusCF 1 (k + 1) = List.replicate (2 * k + 2) 2 :=
        frobeniusCF_one_left (by omega : 0 < k + 1)
      rw [hcf, hm.2.1, hw.2.1]; simp only [Int.natAbs_natCast, List.replicate_succ, List.tail_cons]
      exact ⟨continuant_replicate_two (2 * k + 2), continuant_replicate_two (2 * k + 1)⟩
    · set T := markoffAt q; set S := sbAt q; have hadd := sbAt_mid_eq_add q
      have hμ_gt : 1 < S.mid.1 := by have := congrArg Prod.fst hadd; dsimp [S] at *; omega
      have hν_gt : 1 < S.mid.2 := by have := congrArg Prod.snd hadd; dsimp [S] at *; omega
      have hunim := sbAt_unimodular q
      have hcop_l : Nat.Coprime S.left.1 S.left.2 :=
        Nat.isCoprime_iff_coprime.mp ⟨S.mid.2, -S.mid.1, by linear_combination hunim.1⟩
      have hcop_r : Nat.Coprime S.right.1 S.right.2 :=
        Nat.isCoprime_iff_coprime.mp ⟨-S.mid.2, S.mid.1, by linear_combination hunim.2.1⟩
      have hsE_nn : 0 ≤ T.sE := by have := T.rE_sq; nlinarith [T.e_pos, sq_nonneg T.rE]
      have hsF_nn : 0 ≤ T.sF := by have := T.rF_sq; nlinarith [T.f_pos, sq_nonneg T.rF]
      let A := frobeniusCF S.left.1 S.left.2; let C := frobeniusCF S.right.1 S.right.2
      have hAB : frobeniusCF S.mid.1 S.mid.2 = A ++ ([2, 1, 1] ++ C.tail) := by
        obtain ⟨c1, _⟩ := frobeniusS_concat q hμ_gt hν_gt
        dsimp [A, C, frobeniusCF_def, S]; rw [c1]; simp [List.append_assoc]
      have hMA := continuantMatrix_frobeniusCF hl1 hl2 hcop_l T.e_pos T.rE_nonneg hsE_nn
        T.rE_sq hKe hKte
      have hMC := continuantMatrix_frobeniusCF hr1 hr2 hcop_r T.f_pos T.rF_nonneg hsF_nn
        T.rF_sq hKf hKtf
      have hMB := continuantMatrix_B_word C ⟨frobeniusS S.right.1 S.right.2, rfl⟩
      have hM : GenContFract.continuantMatrix ((frobeniusCF S.mid.1 S.mid.2).map
          (Nat.cast : ℕ → ℤ)) = Matrix.of ![![T.e, T.rE], ![T.rE, T.sE]] *
            (Matrix.of ![![(3 : ℤ), -1], ![1, 0]] *
              Matrix.of ![![T.f, T.rF], ![T.rF, T.sF]]) := by
        rw [hAB, List.map_append, GenContFract.continuantMatrix_append, hMA, hMB, hMC]
      have hg_entry : ((GenContFract.continuant (frobeniusCF S.mid.1 S.mid.2) : ℕ) : ℤ) =
          T.g := by
        have h00 := congrFun (congrFun hM 0) 0
        rw [GenContFract.continuantMatrix_zero_zero, continuant_map_natCast] at h00
        have hc3 := T.cofactor_e_rF_sub_f_rE; rw [RegularMarkoffTriple.parentG_def] at hc3
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00; linarith
      have hrg_entry : ((GenContFract.continuant (frobeniusCF S.mid.1 S.mid.2).tail : ℕ) : ℤ) =
          T.rG := by
        have h10 := congrFun (congrFun hM 1) 0
        have htail : ((frobeniusCF S.mid.1 S.mid.2).map (Nat.cast : ℕ → ℤ)) =
            (2 : ℤ) :: ((frobeniusCF S.mid.1 S.mid.2).tail.map Nat.cast) := by
          simp [frobeniusCF_def]
        rw [htail, GenContFract.continuantMatrix_one_zero, continuant_map_natCast] at h10
        have hc2 := T.cofactor_e_rG_sub_g_rE
        have hc3 := T.cofactor_e_rF_sub_f_rE; rw [RegularMarkoffTriple.parentG_def] at hc3
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
        exact mul_left_cancel₀ T.e_pos.ne'
          (by linear_combination T.e * h10 - T.f * T.rE_sq - T.rE * hc3 - hc2)
      exact ⟨by exact_mod_cast hg_entry.trans (Int.natAbs_of_nonneg T.g_pos.le).symm,
        by exact_mod_cast hrg_entry.trans (Int.natAbs_of_nonneg T.rG_nonneg).symm⟩
private lemma tree_frobeniusCF_invariant (p : TreePath) :
    sbLeftInv p ∧
    (GenContFract.continuant (frobeniusCF (sbAt p).mid.1 (sbAt p).mid.2) = (markoffAt p).g.natAbs ∧
      GenContFract.continuant (frobeniusCF (sbAt p).mid.1 (sbAt p).mid.2).tail =
        (markoffAt p).rG.natAbs) ∧
    sbRightInv p := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨Or.inl rfl, tree_frobeniusCF_mid_step [] (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩
  | append_singleton p d ih =>
    rcases ih with ⟨ihL, ihM, ihR⟩; obtain ⟨hm1, hm2⟩ := sbAt_mid_pos p
    cases d
    · have hL' : sbLeftInv (p ++ [.L]) := by
        dsimp only [sbLeftInv]
        simp only [sbAt_snoc_L, sbLeft_left, markoffAt_snoc_L, RegularMarkoffTriple.leftMut_e,
          (markoffAt p).leftMut_weights.1]; exact ihL
      have hR' : sbRightInv (p ++ [.L]) := by
        right; simp only [sbAt_snoc_L, sbLeft_right, markoffAt_snoc_L,
          RegularMarkoffTriple.leftMut_f, (markoffAt p).leftMut_weights.2.1]; exact ⟨hm1, hm2, ihM⟩
      exact ⟨hL', tree_frobeniusCF_mid_step (p ++ [.L]) hL' hR', hR'⟩
    · have hL' : sbLeftInv (p ++ [.R]) := by
        right; simp only [sbAt_snoc_R, sbRight_left, markoffAt_snoc_R,
          RegularMarkoffTriple.rightMut_e, (markoffAt p).rightMut_weights.2.1]
        exact ⟨hm1, hm2, ihM⟩
      have hR' : sbRightInv (p ++ [.R]) := by
        dsimp only [sbRightInv]
        simp only [sbAt_snoc_R, sbRight_right, markoffAt_snoc_R, RegularMarkoffTriple.rightMut_f,
          (markoffAt p).rightMut_weights.1]; exact ihR
      exact ⟨hL', tree_frobeniusCF_mid_step (p ++ [.R]) hL' hR', hR'⟩
/-- Continuant identities for `frobeniusCF` at `p : TreePath`. -/
theorem frobeniusCF_continuants (p : TreePath) :
    let T := markoffAt p; let μ := (sbAt p).mid.1; let ν := (sbAt p).mid.2
    GenContFract.continuant (frobeniusCF μ ν) = T.g.natAbs ∧
      GenContFract.continuant (frobeniusCF μ ν).tail = T.rG.natAbs :=
  (tree_frobeniusCF_invariant p).2.1
/-- Continuant of `S(μ, ν)` equals the coweight `s_g.natAbs`. -/
theorem frobeniusS_continuant (p : TreePath) :
    let T := markoffAt p; let μ := (sbAt p).mid.1; let ν := (sbAt p).mid.2
    GenContFract.continuant (frobeniusS μ ν) = T.sG.natAbs := by
  have hm := sbAt_mid_pos p; have hcop := sbAt_mid_coprime p; have hc := frobeniusCF_continuants p
  have hs_nn : 0 ≤ (markoffAt p).sG := by
    have := (markoffAt p).rG_sq; nlinarith [(markoffAt p).g_pos, sq_nonneg (markoffAt p).rG]
  exact frobeniusS_continuant_from_cf hm.1 hm.2 hcop (markoffAt p).g_pos (markoffAt p).rG_nonneg
    hs_nn (markoffAt p).rG_sq hc.1 hc.2
/-- Exact continued fraction evaluation `cfNat (frobeniusCF μ ν) = (T.g : ℚ) / T.rG`. -/
theorem cfNat_frobeniusCF (T : RegularMarkoffTriple) :
    let μ := (sbAt (pathOfTriple T)).mid.1; let ν := (sbAt (pathOfTriple T)).mid.2
    cfNat (frobeniusCF μ ν) = (T.g : ℚ) / T.rG := by
  obtain ⟨p, rfl⟩ := T.mem_range_markoffAt; dsimp only
  rw [pathOfTriple_markoffAt, cfNat_def, (frobeniusCF_continuants p).1,
    (frobeniusCF_continuants p).2, ← Int.cast_natCast (R := ℚ), ← Int.cast_natCast (R := ℚ),
    Int.natAbs_of_nonneg (markoffAt p).g_pos.le, Int.natAbs_of_nonneg (markoffAt p).rG_nonneg]
/-- `frobeniusCF μ ν` is a canonical finite continued fraction (`IsCanonicalCF`). -/
theorem isCanonicalCF_frobeniusCF (μ ν : ℕ) : IsCanonicalCF (frobeniusCF μ ν) := by
  refine ⟨by simp [frobeniusCF_def], fun x hx ↦ ?_, Or.inr fun _ ↦ ?_⟩
  · rcases frobeniusCF_mem hx with rfl | rfl <;> omega
  · simp [frobeniusCF_def, List.getLast_append_of_ne_nil]
private lemma canonicalCFNat_eq_of_isCanonicalCF :
    ∀ {l : List ℕ}, IsCanonicalCF l → canonicalCFNat (cfNat l) = l
  | [], h => absurd rfl h.1
  | [a], _ => by simp [canonicalCFNat_def, cfNat_singleton]
  | a :: b :: rest, h => by
    have hb : 0 < b := h.2.1 b (by simp)
    have htail := isCanonicalCF_tail_of_cons h
    have h1lt : 1 < cfNat (b :: rest) := by
      cases rest with
      | nil =>
        rcases h.2.2 with hlen | hlast <;> [simp at hlen;
          simpa using (by exact_mod_cast (by simpa using hlast (by simp) : 2 ≤ b) : (1 : ℚ) < b)]
      | cons c cs => exact one_lt_cfNat_of_two_le_length (by simp) htail.2.1
    have hcf_eq : cfNat (a :: b :: rest) = (a : ℚ) + (cfNat (b :: rest))⁻¹ :=
      cfNat_cons_cons_of_pos a hb fun x hx ↦ htail.2.1 x (by simp [hx])
    have hfl : ⌊cfNat (a :: b :: rest)⌋ = (a : ℤ) := by
      rw [hcf_eq, Int.floor_eq_iff]; constructor <;> push_cast
      · linarith [inv_pos.mpr (zero_lt_one.trans h1lt)]
      · linarith [(inv_lt_one₀ (zero_lt_one.trans h1lt)).mpr h1lt]
    have hsub : cfNat (a :: b :: rest) - (⌊cfNat (a :: b :: rest)⌋ : ℚ) =
        (cfNat (b :: rest))⁻¹ := by rw [hfl, hcf_eq]; push_cast; ring
    have hne : cfNat (a :: b :: rest) - (⌊cfNat (a :: b :: rest)⌋ : ℚ) ≠ 0 := by
      rw [hsub]; exact inv_ne_zero (zero_lt_one.trans h1lt).ne'
    rw [canonicalCFNat_def, ite_eq_right hne, hsub, inv_inv, hfl, Int.toNat_natCast,
      canonicalCFNat_eq_of_isCanonicalCF htail]
/-- `frobeniusCF μ ν` coincides with `canonicalCFNat ((T.g : ℚ) / T.rG)`. -/
theorem frobeniusCF_eq_canonicalCFNat (T : RegularMarkoffTriple) :
    let μ := (sbAt (pathOfTriple T)).mid.1; let ν := (sbAt (pathOfTriple T)).mid.2
    frobeniusCF μ ν = canonicalCFNat ((T.g : ℚ) / T.rG) := by
  dsimp only; rw [← cfNat_frobeniusCF T]
  exact (canonicalCFNat_eq_of_isCanonicalCF (isCanonicalCF_frobeniusCF _ _)).symm
/-- Frobenius continued-fraction structure of `(T.g : ℚ) / T.rG` (parity, palindrome symmetry,
boundary `2`s, Fibonacci branch, and concatenation) for every `RegularMarkoffTriple`. -/
theorem frobenius_theorem (T : RegularMarkoffTriple) :
    let p := pathOfTriple T; let S := sbAt p; let μ := S.mid.1; let ν := S.mid.2
    let cf := frobeniusCF μ ν
    cfNat cf = (T.g : ℚ) / T.rG ∧ cf = canonicalCFNat ((T.g : ℚ) / T.rG) ∧
    cf.length = 2 * (μ + ν - 1) ∧ cf.reverse = cf ∧ cf = [2] ++ frobeniusS μ ν ++ [2] ∧
    (ν = 1 → frobeniusS μ 1 = List.replicate (2 * μ - 2) 1 ∧
      (T.g : ℚ) / T.rG = (Nat.fib (2 * μ + 3) : ℚ) / Nat.fib (2 * μ + 1)) ∧
    (1 < μ → 1 < ν →
      frobeniusS μ ν = frobeniusS S.left.1 S.left.2 ++ [2, 2, 1, 1] ++
        frobeniusS S.right.1 S.right.2 ∧
      frobeniusS μ ν = frobeniusS S.right.1 S.right.2 ++ [1, 1, 2, 2] ++
        frobeniusS S.left.1 S.left.2) := by
  dsimp only; set p := pathOfTriple T; set S := sbAt p
  refine ⟨cfNat_frobeniusCF T, frobeniusCF_eq_canonicalCFNat T,
    frobeniusCF_length (sbAt_mid_pos p).1 (sbAt_mid_pos p).2 (sbAt_mid_coprime p),
    frobeniusCF_reverse (sbAt_mid_pos p).1 (sbAt_mid_pos p).2 (sbAt_mid_coprime p), rfl,
    fun hν1 ↦ ?_, fun hμ hν ↦ frobeniusS_concat p hμ hν⟩
  have hS : frobeniusS S.mid.1 1 = List.replicate (2 * S.mid.1 - 2) 1 := by
    simp [frobeniusS_one_right, show 2 * (S.mid.1 - 1) = 2 * S.mid.1 - 2 by omega]
  have hcf1 : frobeniusCF S.mid.1 1 = [2] ++ List.replicate (2 * (S.mid.1 - 1)) 1 ++ [2] := by
    simp [frobeniusCF_def, frobeniusS_one_right]
  have hrat := cfNat_frobeniusCF T; dsimp only at hrat; rw [hν1, hcf1] at hrat
  have hm1 : 0 < S.mid.1 := (sbAt_mid_pos p).1
  rw [cfNat_def, continuant_two_replicate_one_two (2 * (S.mid.1 - 1)), tail_two_append,
    continuant_replicate_one_append_two (2 * (S.mid.1 - 1)),
    show 2 * (S.mid.1 - 1) + 5 = 2 * S.mid.1 + 3 by omega,
    show 2 * (S.mid.1 - 1) + 3 = 2 * S.mid.1 + 1 by omega] at hrat
  exact ⟨hS, hrat.symm⟩

/-! ### 2. Concrete Examples, Fibonacci Segments, Reconstruction, and Snake Diagrams -/
/-- Concrete Frobenius continued-fraction evaluation for `8 / 5`, `5 / 3`, and `3 / 2`, yielding
the regular Markoff triple `(7561, 4400489, 194)`. -/
theorem frobenius_example_8_5 :
    let p := pathOfPair 8 5
    p = [.L, .R, .L, .R] ∧ (sbAt p).mid = (8, 5) ∧ (sbAt p).left = (5, 3) ∧
    (sbAt p).right = (3, 2) ∧ (markoffAt p).e = 7561 ∧ (markoffAt p).g = 4400489 ∧
    (markoffAt p).f = 194 ∧ (markoffAt p).rE = 2923 ∧ (markoffAt p).rG = 1701181 ∧
    (markoffAt p).rF = 75 ∧ (markoffAt p).sE = 1130 ∧ (markoffAt p).sG = 657658 ∧
    (markoffAt p).sF = 29 ∧
    frobeniusCF 8 5 = [2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2] ∧
    cfNat (frobeniusCF 8 5) = 4400489 / 1701181 ∧ cfNat (frobeniusCF 5 3) = 7561 / 2923 ∧
    cfNat (frobeniusCF 3 2) = 194 / 75 := by
  let p₀ : TreePath := [.L, .R, .L, .R]
  have hp : pathOfPair 8 5 = p₀ := sbEquiv.injective (Subtype.ext (by
    rw [sbEquiv_apply, sbAt_pathOfPair_mid (by decide) (by decide) (by decide), sbEquiv_apply,
      show (sbAt p₀).mid = (8, 5) by decide]))
  dsimp only; rw [hp]
  have he : (markoffAt p₀).e = 7561 := by decide
  have hg : (markoffAt p₀).g = 4400489 := by decide
  have hf : (markoffAt p₀).f = 194 := by decide
  have hrE : (markoffAt p₀).rE = 2923 := by
    rw [RegularMarkoffTriple.rE_def]
    exact (eq_modInvMul_of_modEq (markoffAt p₀).e_pos
      (markoffAt p₀).isCoprime_ef.symm (by norm_num) (by rw [he]; norm_num)
      (by rw [hf, hg, he]; decide)).symm
  have hrG : (markoffAt p₀).rG = 1701181 := by
    rw [RegularMarkoffTriple.rG_def]
    exact (eq_modInvMul_of_modEq (markoffAt p₀).g_pos
      (markoffAt p₀).isCoprime_eg (by norm_num) (by rw [hg]; norm_num)
      (by rw [he, hf, hg]; decide)).symm
  have hrF : (markoffAt p₀).rF = 75 := by
    rw [RegularMarkoffTriple.rF_def]
    exact (eq_modInvMul_of_modEq (markoffAt p₀).f_pos
      (markoffAt p₀).isCoprime_gf (by norm_num) (by rw [hf]; norm_num)
      (by rw [hg, he, hf]; decide)).symm
  have hsE : (markoffAt p₀).sE = 1130 := by have h := (markoffAt p₀).rE_sq; rw [hrE, he] at h; omega
  have hsG : (markoffAt p₀).sG = 657658 := by
    have h := (markoffAt p₀).rG_sq; rw [hrG, hg] at h; omega
  have hsF : (markoffAt p₀).sF = 29 := by have h := (markoffAt p₀).rF_sq; rw [hrF, hf] at h; omega
  have hc85 := cfNat_frobeniusCF (markoffAt p₀)
  rw [pathOfTriple_markoffAt, show (sbAt p₀).mid = (8, 5) by decide, hg, hrG] at hc85
  have hc53 := cfNat_frobeniusCF (markoffAt [.L, .R, .L])
  have hr53 : (markoffAt [.L, .R, .L]).rG = 2923 :=
    (markoffAt [.L, .R, .L]).rightMut_weights.2.1.symm.trans hrE
  rw [pathOfTriple_markoffAt, show (sbAt [.L, .R, .L]).mid = (5, 3) by decide,
    show (markoffAt [.L, .R, .L]).g = 7561 by decide, hr53] at hc53
  have hc32 := cfNat_frobeniusCF (markoffAt [.L, .R])
  have hr32 : (markoffAt [.L, .R]).rG = 75 :=
    (markoffAt [.L, .R]).leftMut_weights.2.1.symm.trans
      ((markoffAt [.L, .R, .L]).rightMut_weights.1.symm.trans hrF)
  rw [pathOfTriple_markoffAt, show (sbAt [.L, .R]).mid = (3, 2) by decide,
    show (markoffAt [.L, .R]).g = 194 by decide, hr32] at hc32
  exact ⟨rfl, by decide, by decide, by decide, he, hg, hf, hrE, hrG, hrF, hsE, hsG, hsF,
    by decide, by norm_num at hc85; exact hc85, by norm_num at hc53; exact hc53,
    by norm_num at hc32; exact hc32⟩
/-- Concrete complement continued-fraction evaluation for `(3, 5)` with
`m_{3/5} / r_{3/5} = 37666 / 15571`. -/
theorem frobenius_complement_witness_3_5 :
    let p := pathOfPair 3 5
    p = [.R, .L, .R] ∧ (markoffAt p).g = 37666 ∧ (markoffAt p).rG = 15571 ∧
    frobeniusCF 3 5 = [2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 2] ∧
    cfNat (frobeniusCF 3 5) = 37666 / 15571 ∧ frobeniusS 3 5 = (frobeniusS 5 3).map (3 - ·) := by
  let p₀ : TreePath := [.R, .L, .R]
  have hp : pathOfPair 3 5 = p₀ := sbEquiv.injective (Subtype.ext (by
    rw [sbEquiv_apply, sbAt_pathOfPair_mid (by decide) (by decide) (by decide), sbEquiv_apply,
      show (sbAt p₀).mid = (3, 5) by decide]))
  dsimp only; rw [hp]
  have he : (markoffAt p₀).e = 433 := by decide
  have hg : (markoffAt p₀).g = 37666 := by decide
  have hf : (markoffAt p₀).f = 29 := by decide
  have hrG : (markoffAt p₀).rG = 15571 := by
    rw [RegularMarkoffTriple.rG_def]
    exact (eq_modInvMul_of_modEq (markoffAt p₀).g_pos
      (markoffAt p₀).isCoprime_eg (by norm_num) (by rw [hg]; norm_num)
      (by rw [he, hf, hg]; decide)).symm
  have hc35 := cfNat_frobeniusCF (markoffAt p₀)
  rw [pathOfTriple_markoffAt, show (sbAt p₀).mid = (3, 5) by decide, hg, hrG] at hc35
  exact ⟨rfl, hg, hrG, by decide, by norm_num at hc35; exact hc35,
    frobeniusS_swap (by decide) (by decide) (by decide)⟩
/-- Fibonacci segment `[2, 1_k, 2]`. -/
def fibonacciSegment (k : ℕ) : List ℕ := [2] ++ List.replicate k 1 ++ [2]
/-- Evaluation `[2, 1_{2k}, 2] = F_{2k+5} / F_{2k+3}`. -/
theorem cfNat_fibonacciSegment_even (k : ℕ) :
    cfNat (fibonacciSegment (2 * k)) = (Nat.fib (2 * k + 5) : ℚ) / Nat.fib (2 * k + 3) := by
  rw [fibonacciSegment, cfNat_def, continuant_two_replicate_one_two (2 * k), tail_two_append,
    continuant_replicate_one_append_two (2 * k)]
/-- Decomposition of `frobeniusCF μ ν` into `ν` Fibonacci segments. -/
def frobeniusSegments (μ ν : ℕ) : List (List ℕ) :=
  if ν ≤ 1 then [fibonacciSegment (2 * (μ - 1))]
  else (List.range (ν - 1)).map (fun j ↦ fibonacciSegment (2 * frobeniusKappa μ ν (j + 1))) ++
    [fibonacciSegment (2 * frobeniusKappa μ ν 1)]
private lemma flatten_fibonacciSegments_aux (f : ℕ → ℕ) (g : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      ((List.range m).map (fun j ↦ fibonacciSegment (f j)) ++ [fibonacciSegment g]).flatten =
        [2] ++ (List.range m).flatMap (fun j ↦ List.replicate (f j) 1 ++ [2, 2]) ++
          List.replicate g 1 ++ [2]
  | 0, hm => by omega
  | 1, _ => by simp [fibonacciSegment, List.append_assoc]
  | m + 2, _ => by
    have ih := flatten_fibonacciSegments_aux f (f (m + 1)) (m + 1) (by omega)
    rw [List.range_succ (n := m + 1), List.map_append, List.map_singleton,
      List.flatten_append, ih, List.flatten_singleton, List.flatMap_append, List.flatMap_singleton]
    simp [fibonacciSegment, List.append_assoc]
/-- The `ν` Fibonacci segments concatenate to `frobeniusCF μ ν` for `0 < ν`. -/
theorem flatten_frobeniusSegments {μ ν : ℕ} (hν : 0 < ν) :
    (frobeniusSegments μ ν).flatten = frobeniusCF μ ν ∧ (frobeniusSegments μ ν).length = ν := by
  dsimp [frobeniusSegments]; split_ifs with hν1
  · obtain rfl : ν = 1 := by omega
    simp [frobeniusCF_def, frobeniusS_def, fibonacciSegment]
  · refine ⟨?_, by simp; omega⟩
    rw [flatten_fibonacciSegments_aux _ _ (ν - 1) (by omega)]
    simp [frobeniusCF_def, frobeniusS_def, ite_eq_right hν1, List.append_assoc]
/-- Total length, Fibonacci segment decomposition, and exact `1` and `2` counts of
`frobeniusCF μ ν`. -/
theorem frobenius_corollary {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusCF μ ν).length = 2 * (μ + ν - 1) ∧
    (frobeniusSegments μ ν).length = ν ∧ (frobeniusSegments μ ν).flatten = frobeniusCF μ ν ∧
    (frobeniusCF μ ν).count 1 = 2 * (μ - 1) ∧ (frobeniusCF μ ν).count 2 = 2 * ν := by
  obtain ⟨hflat, hseg⟩ := flatten_frobeniusSegments (μ := μ) hν
  have hlen := frobeniusCF_length hμ hν hcop
  have hcnt2 : (frobeniusCF μ ν).count 2 = 2 * ν := by
    rw [← hflat, List.count_flatten]
    have hmap : ((frobeniusSegments μ ν).map (List.count 2)) = List.replicate ν 2 := by
      refine List.eq_replicate_iff.mpr ⟨by simp [hseg], fun c hc ↦ ?_⟩
      obtain ⟨seg, hsm, rfl⟩ := List.mem_map.mp hc
      dsimp [frobeniusSegments] at hsm; split_ifs at hsm
      · rw [List.mem_singleton.mp hsm]; simp [fibonacciSegment, List.count_replicate]
      · rcases List.mem_append.mp hsm with h1 | h2
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h1; simp [fibonacciSegment, List.count_replicate]
        · rw [List.mem_singleton.mp h2]; simp [fibonacciSegment, List.count_replicate]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hsum : ∀ l : List ℕ, (∀ x ∈ l, x = 1 ∨ x = 2) → l.count 1 + l.count 2 = l.length := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      rcases hl x List.mem_cons_self with rfl | rfl <;>
        simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
          List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), List.length_cons] <;> omega
  have h12 := hsum (frobeniusCF μ ν) (fun _ hx ↦ frobeniusCF_mem hx)
  exact ⟨hlen, hseg, hflat, by omega, hcnt2⟩
/-- Unique reconstruction of `(μ, ν)` and `T` from
`frobeniusCF μ ν = canonicalCFNat (T.g / T.rG)`. -/
theorem reconstruct_from_frobeniusCF (T : RegularMarkoffTriple) :
    let cf := canonicalCFNat ((T.g : ℚ) / T.rG)
    (cf.count 1 / 2 + 1, cf.count 2 / 2) = (sbAt (pathOfTriple T)).mid ∧
    markoffAt (pathOfPair (cf.count 1 / 2 + 1) (cf.count 2 / 2)) = T := by
  dsimp only; rw [← frobeniusCF_eq_canonicalCFNat T]
  set p := pathOfTriple T; obtain ⟨hm1, hm2⟩ := sbAt_mid_pos p; have hcop := sbAt_mid_coprime p
  obtain ⟨_, _, _, hc1, hc2⟩ := frobenius_corollary hm1 hm2 hcop
  have hmid : ((frobeniusCF (sbAt p).mid.1 (sbAt p).mid.2).count 1 / 2 + 1,
      (frobeniusCF (sbAt p).mid.1 (sbAt p).mid.2).count 2 / 2) = (sbAt p).mid := by
    rw [hc1, hc2]; ext <;> simp; omega
  refine ⟨hmid, ?_⟩
  have heq : pathOfPair ((sbAt p).mid.1) ((sbAt p).mid.2) = p :=
    sbEquiv.injective (Subtype.ext (by
      rw [sbEquiv_apply, sbAt_pathOfPair_mid hm1 hm2 hcop, sbEquiv_apply]))
  rw [(Prod.mk.inj hmid).1, (Prod.mk.inj hmid).2]
  exact (congrArg markoffAt heq).trans (markoffAt_pathOfTriple T)
/-- Injectivity of `(T.g : ℚ) / T.rG` across regular Markoff triples. -/
theorem eq_of_div_rG_eq {T₁ T₂ : RegularMarkoffTriple}
    (h : (T₁.g : ℚ) / T₁.rG = (T₂.g : ℚ) / T₂.rG) : T₁ = T₂ := by
  have h1 := (reconstruct_from_frobeniusCF T₁).2; have h2 := (reconstruct_from_frobeniusCF T₂).2
  rw [h] at h1; exact h1.symm.trans h2
/-- Boxes `(x, y)` in `[0, μ + ν) × [0, ν)` touching the diagonal `(0,0) - (μ + ν, ν)`. -/
def snakeBoxes (μ ν : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (μ + ν) ×ˢ Finset.range ν).filter fun b ↦
    ν * b.1 ≤ (μ + ν) * (b.2 + 1) ∧ (μ + ν) * b.2 ≤ ν * (b.1 + 1)
/-- Label of box `b = (x, y)` in the snake diagram: `[2]` on endpoints/corners, `[1, 1]` inside. -/
def snakeBoxLabel (μ ν : ℕ) (b : ℕ × ℕ) : List ℕ :=
  if (b = (0, 0)) ∨ (b = (μ + ν - 1, ν - 1)) ∨ (b.1, b.2 + 1) ∈ snakeBoxes μ ν ∨
      (0 < b.2 ∧ (b.1, b.2 - 1) ∈ snakeBoxes μ ν) then [2] else [1, 1]
/-- Concatenated labels read left-to-right across row `y` of the snake diagram. -/
def snakeRowList (μ ν y : ℕ) : List ℕ :=
  ((List.range (μ + ν)).filter (fun x ↦ (x, y) ∈ snakeBoxes μ ν)).flatMap
    fun x ↦ snakeBoxLabel μ ν (x, y)
private lemma mem_snakeBoxes_iff {μ ν x y : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (x, y) ∈ snakeBoxes μ ν ↔
      x < μ + ν ∧ y < ν ∧ y + (y * μ) / ν ≤ x ∧
        x ≤ if y + 1 = ν then μ + ν - 1 else (y + 1) + ((y + 1) * μ) / ν := by
  simp only [snakeBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hcop' : Nat.Coprime (μ + ν) ν := Nat.coprime_add_self_left.mpr hcop
  have hdiv_eq : ∀ m, ((μ + ν) * m) / ν = m + (m * μ) / ν := fun m ↦ by
    rw [add_mul, Nat.add_mul_div_left _ _ hν, add_comm, mul_comm μ m]
  have h1 : ∀ m, 0 < m → m < ν →
      ((μ + ν) * m ≤ ν * (x + 1) ↔ m + (m * μ) / ν ≤ x) := fun m hm1 _ ↦ by
    have hnd : ¬ ν ∣ (μ + ν) * m := fun hd ↦ by
      have := Nat.le_of_dvd hm1 (hcop'.symm.dvd_of_dvd_mul_left hd); omega
    have hlt_eq := Nat.div_add_mod ((μ + ν) * m) ν
    have hrem : 1 ≤ ((μ + ν) * m) % ν := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hnd)
    have hrm : ((μ + ν) * m) % ν < ν := Nat.mod_lt _ hν
    rw [← hdiv_eq m]; constructor <;> intro h <;> nlinarith
  have h2 : ∀ m, 0 < m → m < ν →
      (ν * x ≤ (μ + ν) * m ↔ x ≤ m + (m * μ) / ν) := fun m _ _ ↦ by
    rw [← hdiv_eq m, Nat.le_div_iff_mul_le hν, mul_comm x ν]
  refine ⟨fun ⟨⟨hx, hy⟩, hup, hlo⟩ ↦ ⟨hx, hy, ?_, ?_⟩, fun ⟨hx, hy, hlo, hup⟩ ↦ ⟨⟨hx, hy⟩, ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0 <;> [simp; exact (h1 y hy0 hy).mp hlo]
  · split_ifs with hlast <;> [omega; exact (h2 (y + 1) (by omega) (by omega)).mp hup]
  · split_ifs at hup with hlast <;>
      [(rw [hlast]; nlinarith); exact (h2 (y + 1) (by omega) (by omega)).mpr hup]
  · rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0 <;> [simp; exact (h1 y hy0 hy).mpr hlo]
private lemma snake_row_bounds {μ ν y : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν)
    (hy : y < ν) :
    let a := y + (y * μ) / ν
    let b := if y + 1 = ν then μ + ν - 1 else (y + 1) + ((y + 1) * μ) / ν
    a < b ∧ b < μ + ν ∧
      b - a - 1 = (if ν ≤ 1 then μ - 1 else
        if y + 1 = ν then frobeniusKappa μ ν 1 else frobeniusKappa μ ν (y + 1)) := by
  dsimp only; split_ifs with hlast hν1 hν1'
  · obtain rfl : y = 0 := by omega
    obtain rfl : ν = 1 := by omega
    simp; omega
  · have hsym := coprime_div_symm hcop (m := 1) (by omega) (by omega)
    obtain rfl : y = ν - 1 := by omega
    rw [frobeniusKappa_def, Nat.sub_self, zero_mul, Nat.zero_div, Nat.sub_zero]
    generalize ((ν - 1) * μ) / ν = q2 at hsym ⊢
    generalize (1 * μ) / ν = q1 at hsym ⊢
    omega
  · omega
  · have hle : (y * μ) / ν ≤ ((y + 1) * μ) / ν :=
      Nat.div_le_div_right (Nat.mul_le_mul_right μ (by omega))
    have hlt : ((y + 1) * μ) / ν < μ := (Nat.div_lt_iff_lt_mul hν).mpr
      (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right (by omega : y + 1 < ν) hμ)
    rw [frobeniusKappa_def, Nat.add_sub_cancel]; omega
private lemma filter_range_icc (a b n : ℕ) :
    ((List.range n).filter fun x ↦ decide (a ≤ x ∧ x ≤ b)) =
      (List.range (min n (b + 1) - a)).map (a + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hna : n < a
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_nil,
        show min (n + 1) (b + 1) - a = 0 by omega, show min n (b + 1) - a = 0 by omega]; simp
    · by_cases hnb : n ≤ b
      · rw [List.filter_cons_of_pos (by simp; omega), List.filter_nil,
          show min (n + 1) (b + 1) - a = (n - a) + 1 by omega,
          show min n (b + 1) - a = n - a by omega, List.range_succ, List.map_append,
          List.map_singleton, show a + (n - a) = n by omega]
      · rw [List.filter_cons_of_neg (by simp; omega), List.filter_nil, List.append_nil,
          show min (n + 1) (b + 1) - a = b + 1 - a by omega,
          show min n (b + 1) - a = b + 1 - a by omega]
/-- Row `y < ν` of the snake diagram produces one Fibonacci segment. -/
theorem snakeRowList_eq_fibonacciSegment {μ ν y : ℕ} (hμ : 0 < μ) (hν : 0 < ν)
    (hcop : Nat.Coprime μ ν) (hy : y < ν) :
    snakeRowList μ ν y = fibonacciSegment (2 * (if ν ≤ 1 then μ - 1 else
      if y + 1 = ν then frobeniusKappa μ ν 1 else frobeniusKappa μ ν (y + 1))) := by
  obtain ⟨hab, hb_lt, hdiff⟩ := snake_row_bounds hμ hν hcop hy
  set a := y + (y * μ) / ν; set b := if y + 1 = ν then μ + ν - 1 else (y + 1) + ((y + 1) * μ) / ν
  have hfilt : (List.range (μ + ν)).filter (fun x ↦ (x, y) ∈ snakeBoxes μ ν) =
      (List.range (b - a + 1)).map (a + ·) := by
    have hcongr : (List.range (μ + ν)).filter (fun x ↦ (x, y) ∈ snakeBoxes μ ν) =
        (List.range (μ + ν)).filter (fun x ↦ decide (a ≤ x ∧ x ≤ b)) :=
      List.filter_congr fun x hx ↦ by
        simp [mem_snakeBoxes_iff hμ hν hcop, List.mem_range.mp hx, hy, a, b]
    rw [hcongr, filter_range_icc, show min (μ + ν) (b + 1) - a = b - a + 1 by omega]
  have hlab : ∀ x, a ≤ x → x ≤ b → snakeBoxLabel μ ν (x, y) =
      if x = a ∨ x = b then [2] else [1, 1] := fun x hxa hxb ↦ by
    have h00 : (x, y) = (0, 0) ↔ x = a ∧ y = 0 := by
      simp only [Prod.mk.injEq, a]
      exact ⟨fun ⟨hx, hy0⟩ ↦ by subst hx hy0; simp, fun ⟨hx, hy0⟩ ↦ by subst hy0; simpa using hx⟩
    have hlast : (x, y) = (μ + ν - 1, ν - 1) ↔ x = b ∧ y + 1 = ν := by
      simp only [Prod.mk.injEq, b]; constructor
      · rintro ⟨hx', hy'⟩; exact ⟨by rw [ite_eq_left (by omega)]; exact hx', by omega⟩
      · rintro ⟨hx', hy'⟩; rw [ite_eq_left hy'] at hx'; exact ⟨hx', by omega⟩
    have hdn : (x, y + 1) ∈ snakeBoxes μ ν ↔ x = b ∧ y + 1 < ν := by
      rw [mem_snakeBoxes_iff hμ hν hcop]
      by_cases hy1 : y + 1 = ν
      · simp [hy1]
      · have hb_eq : b = (y + 1) + ((y + 1) * μ) / ν := by simp [b, hy1]
        rw [← hb_eq]; constructor
        · rintro ⟨_, _, h1, _⟩; exact ⟨by omega, by omega⟩
        · rintro ⟨rfl, hy2⟩
          refine ⟨by omega, hy2, le_rfl, ?_⟩
          split_ifs with h2
          · omega
          · have : ((y + 1) * μ) / ν ≤ ((y + 1 + 1) * μ) / ν :=
              Nat.div_le_div_right (Nat.mul_le_mul_right μ (by omega))
            omega
    have hup : (0 < y ∧ (x, y - 1) ∈ snakeBoxes μ ν) ↔ x = a ∧ 0 < y := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [mem_snakeBoxes_iff hμ hν hcop]
        have ha_eq : a = (y - 1 + 1) + ((y - 1 + 1) * μ) / ν := by
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)]
        rw [ite_eq_right (show y - 1 + 1 ≠ ν by omega), ← ha_eq]; constructor
        · rintro ⟨_, _, _, _, h2⟩; exact ⟨by omega, by omega⟩
        · rintro ⟨rfl, hy_pos⟩
          have : ((y - 1) * μ) / ν ≤ (y * μ) / ν :=
            Nat.div_le_div_right (Nat.mul_le_mul_right μ (by omega))
          exact ⟨hy_pos, by omega, by omega, by omega, le_rfl⟩
    have heq_if : ((x, y) = (0, 0) ∨ (x, y) = (μ + ν - 1, ν - 1) ∨ (x, y + 1) ∈ snakeBoxes μ ν ∨
        (0 < y ∧ (x, y - 1) ∈ snakeBoxes μ ν)) ↔ x = a ∨ x = b := by
      rw [h00, hlast, hdn, hup]; omega
    dsimp only [snakeBoxLabel]
    by_cases hcond : x = a ∨ x = b
    · rw [ite_eq_left (heq_if.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (heq_if.not.mpr hcond), ite_eq_right hcond]
  rw [snakeRowList, hfilt, List.flatMap_map]
  have hrange_eq :
      List.range (b - a + 1) = [0] ++ ((List.range (b - a - 1)).map (1 + ·)) ++ [b - a] := by
    rw [show b - a + 1 = 1 + (b - a - 1) + 1 by omega, List.range_add, List.range_add]
    simp [List.range_one, show 1 + (b - a - 1) = b - a by omega]
  have hmid : ∀ n ≤ b - a - 1, ((List.range n).map (1 + ·)).flatMap
      (fun k ↦ snakeBoxLabel μ ν (a + k, y)) = List.replicate (2 * n) 1 := by
    intro n hn; induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, ih (by omega), hlab (a + (1 + m)) (by omega) (by omega),
        ite_eq_right (by omega), show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
        List.replicate_succ', List.replicate_succ', List.append_assoc]; rfl
  rw [hrange_eq, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.flatMap_singleton, hlab (a + 0) (by omega) (by omega), ite_eq_left (Or.inl (by omega)),
    hlab (a + (b - a)) (by omega) (by omega), ite_eq_left (Or.inr (by omega)),
    hmid (b - a - 1) le_rfl, hdiff]; rfl
/-- Total number of boxes in the snake diagram equals `(μ - 1) + 2 * ν` for coprime `μ, ν ≥ 1`. -/
theorem snakeBoxes_card {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (snakeBoxes μ ν).card = (μ - 1) + 2 * ν := by
  let f (y : ℕ) : ℕ := if y = ν then μ + ν - 1 else y + (y * μ) / ν
  have hbij : snakeBoxes μ ν = (Finset.range ν).biUnion
      (fun y ↦ (Finset.Icc (f y) (f (y + 1))).image (fun x ↦ (x, y))) := by
    ext ⟨x, y⟩; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc,
      Prod.mk.injEq, mem_snakeBoxes_iff hμ hν hcop, f]
    refine ⟨fun ⟨_, hy, h1, h2⟩ ↦ ⟨y, hy, x, ⟨by rw [ite_eq_right hy.ne]; exact h1, h2⟩, rfl, rfl⟩,
      fun ⟨y', hy', x', ⟨h1, h2⟩, hx', hy''⟩ ↦ ?_⟩
    subst hx' hy''; rw [ite_eq_right hy'.ne] at h1
    have hb_lt := (snake_row_bounds hμ hν hcop hy').2.1
    exact ⟨by omega, hy', h1, h2⟩
  rw [hbij, Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp hp2
    exact hne (Prod.mk.inj heq).2.symm)]
  have hrow : ∀ y ∈ Finset.range ν,
      ((Finset.Icc (f y) (f (y + 1))).image (fun x ↦ (x, y))).card = f (y + 1) - f y + 1 := by
    intro y hy; have hy_lt := Finset.mem_range.mp hy
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
    have hab := (snake_row_bounds hμ hν hcop hy_lt).1
    dsimp only [f]; rw [ite_eq_right hy_lt.ne]; omega
  rw [Finset.sum_congr rfl hrow]
  have htel : ∀ m ≤ ν, ∑ y ∈ Finset.range m, (f (y + 1) - f y + 1) = f m + m := by
    intro m hm; induction m with
    | zero => dsimp only [f]; rw [ite_eq_right hν.ne]; simp
    | succ m ih =>
      have hm_lt : m < ν := hm
      have hab : f m < f (m + 1) := by
        simpa [f, hm_lt.ne] using (snake_row_bounds hμ hν hcop hm_lt).1
      rw [Finset.sum_range_succ, ih hm_lt.le]; omega
  rw [htel ν le_rfl]; simp [f]; omega
/-- Reading the snake diagram row-by-row left-to-right produces `frobeniusCF μ ν`. -/
theorem snakeDiagram_eq_frobeniusCF {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    ((List.range ν).flatMap (snakeRowList μ ν)) = frobeniusCF μ ν := by
  have h1 : (List.range ν).map (snakeRowList μ ν) = frobeniusSegments μ ν := by
    by_cases hν1 : ν ≤ 1
    · obtain rfl : ν = 1 := by omega
      rw [frobeniusSegments, ite_eq_left le_rfl, List.range_one, List.map_singleton,
        snakeRowList_eq_fibonacciSegment hμ hν hcop zero_lt_one, ite_eq_left le_rfl]
    · rw [frobeniusSegments, ite_eq_right hν1, show ν = (ν - 1) + 1 by omega, List.range_succ,
        ← show ν = (ν - 1) + 1 by omega, List.map_append, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun y hy ↦ ?_
        have hy_lt : y < ν - 1 := List.mem_range.mp hy
        rw [snakeRowList_eq_fibonacciSegment hμ hν hcop (by omega), ite_eq_right hν1,
          ite_eq_right (by omega)]
      · rw [snakeRowList_eq_fibonacciSegment hμ hν hcop (by omega), ite_eq_right hν1,
          ite_eq_left (by omega)]
  change ((List.range ν).map (snakeRowList μ ν)).flatten = frobeniusCF μ ν
  rw [h1, (flatten_frobeniusSegments hν).1]

end Papers.arxiv_2210_12982
