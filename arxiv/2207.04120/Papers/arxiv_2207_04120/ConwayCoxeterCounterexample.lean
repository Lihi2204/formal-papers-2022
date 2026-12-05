module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v1),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04120.ConwayCoxeterCorollary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-8 Integer Frieze Counterexample and Intended-Domain Witnesses

Counterexample of minimal order `8` showing that finite integer frieze patterns can have vanishing
off-diagonal entries and fail `det M_F = -(-2)^(k - 2)` when positivity / off-diagonal
non-vanishing is omitted, explicit universal refutations of the unguarded determinant identity, and
positive intended-domain witnesses via `Combinatorics.ClassicalFrieze`, proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2207_04120

open PaperLib

/-! ### Order-8 Integer Frieze Counterexample -/

private def orderEightBase (i : ℤ) (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => if i % 2 = 0 then -1 else -2
  | 5 => -1
  | 6 => 0
  | _ => 1

private def orderEightVal (i : ℤ) (d : ℕ) : ℤ :=
  (-1 : ℤ) ^ (d / 8) * orderEightBase i (d % 8)

private theorem orderEightVal_add_eight (i : ℤ) (d : ℕ) :
    orderEightVal i (d + 8) = -orderEightVal i d := by
  have hdiv : (d + 8) / 8 = d / 8 + 1 := Nat.add_div_right d (by omega)
  have hmod : (d + 8) % 8 = d % 8 := Nat.add_mod_right d 8
  unfold orderEightVal
  rw [hdiv, hmod, pow_succ]
  ring

private theorem orderEightVal_diamond (i : ℤ) :
    ∀ d : ℕ, 1 ≤ d →
      orderEightVal i d * orderEightVal (i + 1) d -
        orderEightVal (i + 1) (d - 1) * orderEightVal i (d + 1) = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro hd1
      by_cases hd8 : d ≤ 8
      · interval_cases d
        all_goals
          by_cases hpar : i % 2 = 0
          · have hpar1 : (i + 1) % 2 ≠ 0 := by omega
            simp [orderEightVal, orderEightBase, hpar, hpar1]
          · have hpar1 : (i + 1) % 2 = 0 := by omega
            simp [orderEightVal, orderEightBase, hpar, hpar1]
      · let d' : ℕ := d - 8
        have hd'1 : 1 ≤ d' := by omega
        have eq_d : d = d' + 8 := by omega
        have eq_dm1 : d - 1 = (d' - 1) + 8 := by omega
        have eq_dp1 : d + 1 = (d' + 1) + 8 := by omega
        rw [eq_dm1, eq_dp1, eq_d, orderEightVal_add_eight, orderEightVal_add_eight,
          orderEightVal_add_eight, orderEightVal_add_eight]
        have step := ih d' (by omega) hd'1
        linear_combination step

/-- An `8`-periodic Conway–Coxeter integer frieze pattern of minimal order `8` (`≥ 3`) with
vanishing quiddity row `f_{i, i+2} = 0`, providing a counterexample when positivity / off-diagonal
non-vanishing is omitted. -/
def counterexampleOrderEightFrieze : ConwayCoxeterFrieze where
  toFun p := orderEightVal p.1.1 (p.1.2 - p.1.1).toNat
  diag_zero_aux i := by simp [orderEightVal, orderEightBase]
  superdiag_one_aux i := by simp [orderEightVal, orderEightBase]
  diamond_aux i j hij := by
    let d : ℕ := (j - i).toNat
    have hd1 : 1 ≤ d := by omega
    have h1 : (j + 1 - (i + 1)).toNat = d := by omega
    have h2 : (j - (i + 1)).toNat = d - 1 := by omega
    have h3 : (j + 1 - i).toNat = d + 1 := by omega
    change orderEightVal i (j - i).toNat * orderEightVal (i + 1) (j + 1 - (i + 1)).toNat -
      orderEightVal (i + 1) (j - (i + 1)).toNat * orderEightVal i (j + 1 - i).toNat = 1
    rw [h1, h2, h3]
    exact orderEightVal_diamond i d hd1

private theorem counterexampleOrderEightFrieze_entry (i j : ℤ) (h : i ≤ j) :
    counterexampleOrderEightFrieze.entry i j h = orderEightVal i (j - i).toNat :=
  ConwayCoxeterFrieze.entry_mk _ _ _ _ i j h

/-- `counterexampleOrderEightFrieze` is finite of order `8`. -/
theorem counterexampleOrderEightFrieze_hasOrder : counterexampleOrderEightFrieze.HasOrder 8 := by
  rw [ConwayCoxeterFrieze.hasOrder_iff]
  refine ⟨by omega, fun i ↦ ?_⟩
  rw [counterexampleOrderEightFrieze_entry]
  have hsub : (i + ((8 - 1 : ℕ) : ℤ) - i).toNat = 7 := by omega
  rw [hsub]
  simp [orderEightVal, orderEightBase]

/-- `counterexampleOrderEightFrieze` is globally `8`-periodic. -/
theorem counterexampleOrderEightFrieze_hasPeriod : counterexampleOrderEightFrieze.HasPeriod 8 := by
  rw [ConwayCoxeterFrieze.hasPeriod_iff]
  refine ⟨by omega, fun i j hij ↦ ?_⟩
  rw [counterexampleOrderEightFrieze_entry, counterexampleOrderEightFrieze_entry]
  have hsub : (j + (8 : ℕ) - (i + (8 : ℕ))).toNat = (j - i).toNat := by omega
  have hpar : (i + (8 : ℕ)) % 2 = i % 2 := by omega
  rw [hsub]
  unfold orderEightVal orderEightBase
  simp only [hpar]

/-- No `k` with `3 ≤ k < 8` is an order of `counterexampleOrderEightFrieze`; thus `8` is its
minimal non-trivial order (`≥ 3`). -/
theorem counterexampleOrderEightFrieze_not_hasOrder_lt (k : ℕ) (hk3 : 3 ≤ k) (hk8 : k < 8) :
    ¬ counterexampleOrderEightFrieze.HasOrder k := by
  intro h
  rw [ConwayCoxeterFrieze.hasOrder_iff] at h
  have h0 := h.2 0
  rw [counterexampleOrderEightFrieze_entry] at h0
  interval_cases k <;> simp [orderEightVal, orderEightBase] at h0

/-- The mapped `8 × 8` fundamental matrix of `counterexampleOrderEightFrieze` is not a frieze
matrix because off-diagonal entries on the quiddity superdiagonal vanish. -/
theorem not_isFriezeMatrix_counterexampleOrderEight :
    ¬ IsFriezeMatrix ((counterexampleOrderEightFrieze.fundamentalMatrix 8).map
      (algebraMap ℤ (FractionRing ℤ))) := by
  rw [isFriezeMatrix_map_iff_of_injective (IsFractionRing.injective ℤ (FractionRing ℤ))]
  intro hM
  have hne : (0 : Fin 8) ≠ (2 : Fin 8) := by decide
  refine hM.ne_zero_of_ne hne ?_
  rw [counterexampleOrderEightFrieze.fundamentalMatrix_apply_of_le (by decide),
    counterexampleOrderEightFrieze_entry]
  simp [orderEightVal, orderEightBase]

private def counterexampleLowerElim : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![ 1,  0,  0, 0,  0,  0, 0, 0],
              ![ 0,  1,  0, 0,  0,  0, 0, 0],
              ![ 1,  0,  1, 0,  0,  0, 0, 0],
              ![ 0,  0,  1, 1,  0,  0, 0, 0],
              ![ 0, -1,  2, 2,  1,  0, 0, 0],
              ![ 1,  0,  1, 0,  1,  1, 0, 0],
              ![-1,  0, -1, 1, -1, -2, 1, 0],
              ![ 0, -1,  2, 4,  1, -1, 0, 1]]

private def counterexampleUpperTri : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![1, 0, 1,  0, -1, -1, -1,  0],
              ![0, 1, 0, -1, -2, -1,  0,  1],
              ![0, 0, 2,  0,  0, -1, -2, -1],
              ![0, 0, 0, -1,  0,  0,  0, -1],
              ![0, 0, 0,  0,  2,  0, -2, -4],
              ![0, 0, 0,  0,  0, -1, -4, -1],
              ![0, 0, 0,  0,  0,  0,  6,  0],
              ![0, 0, 0,  0,  0,  0,  0, -6]]

private def counterexampleRowPerm : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 7 * Equiv.swap 7 4 * Equiv.swap 5 6

/-- The `8 × 8` fundamental matrix of `counterexampleOrderEightFrieze` has determinant `144`. -/
theorem det_fundamentalMatrix_counterexampleOrderEight :
    (counterexampleOrderEightFrieze.fundamentalMatrix 8).det = 144 := by
  let M := counterexampleOrderEightFrieze.fundamentalMatrix 8
  let σ := counterexampleRowPerm
  let L := counterexampleLowerElim
  let U := counterexampleUpperTri
  have hLU : L * M.submatrix σ id = U := by
    dsimp only [M]
    rw [ConwayCoxeterFrieze.fundamentalMatrix_def]
    simp only [counterexampleOrderEightFrieze_entry]
    decide
  have hL_tri : L.IsLowerTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hU_tri : U.IsUpperTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    decide
  have hU_det : U.det = -144 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide
  have hσ_sign : Equiv.Perm.sign σ = -1 := by
    dsimp [σ, counterexampleRowPerm]
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 7),
      Equiv.Perm.sign_swap (by decide : (7 : Fin 8) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (5 : Fin 8) ≠ 6)]
  have hMσ_det : (M.submatrix σ id).det = -M.det := by
    rw [Matrix.det_permute, hσ_sign]
    simp
  have hdet_eq : L.det * (M.submatrix σ id).det = U.det := by
    rw [← Matrix.det_mul, hLU]
  rw [hL_det, one_mul, hMσ_det, hU_det] at hdet_eq
  dsimp only [M] at hdet_eq
  omega

/-- The determinant of `counterexampleOrderEightFrieze.fundamentalMatrix 8` differs from
`-((-2) ^ (8 - 2)) = -64`. -/
theorem det_fundamentalMatrix_counterexampleOrderEight_ne :
    (counterexampleOrderEightFrieze.fundamentalMatrix 8).det ≠ -((-2 : ℤ) ^ (8 - 2)) := by
  rw [det_fundamentalMatrix_counterexampleOrderEight]
  norm_num

/-! ### Universal Refutation of the Unguarded Determinant Identity -/

/-- The literal universal determinant identity for finite integer frieze patterns fails without
positivity or off-diagonal non-vanishing. -/
theorem not_forall_hasOrder_det_fundamentalMatrix :
    ¬ ∀ (F : ConwayCoxeterFrieze) (k : ℕ),
      F.HasOrder k → (F.fundamentalMatrix k).det = -((-2 : ℤ) ^ (k - 2)) := by
  intro h
  exact det_fundamentalMatrix_counterexampleOrderEight_ne
    (h counterexampleOrderEightFrieze 8 counterexampleOrderEightFrieze_hasOrder)

/-- Even when restricted to globally `k`-periodic finite integer frieze patterns of order `k ≥ 3`,
the determinant identity fails without positivity or off-diagonal non-vanishing. -/
theorem not_forall_hasOrder_hasPeriod_det_fundamentalMatrix :
    ¬ ∀ (F : ConwayCoxeterFrieze) (k : ℕ),
      3 ≤ k → F.HasOrder k → F.HasPeriod k →
        (F.fundamentalMatrix k).det = -((-2 : ℤ) ^ (k - 2)) := by
  intro h
  exact det_fundamentalMatrix_counterexampleOrderEight_ne
    (h counterexampleOrderEightFrieze 8 (by omega)
      counterexampleOrderEightFrieze_hasOrder counterexampleOrderEightFrieze_hasPeriod)

/-! ### Positive Intended-Domain Frieze Witnesses -/

/-- The positive Conway–Coxeter integer frieze pattern of order `4` with quiddity `(1, 2, 1, 2)`
obtained by extending `Combinatorics.ClassicalFrieze.quadFriezeZero`. -/
@[expose] def squareConwayCoxeterFrieze : ConwayCoxeterFrieze :=
  classicalFriezeToConwayCoxeter Combinatorics.ClassicalFrieze.quadFriezeZero

/-- Definitional unfolding of `squareConwayCoxeterFrieze`. -/
theorem squareConwayCoxeterFrieze_def :
    squareConwayCoxeterFrieze =
      classicalFriezeToConwayCoxeter Combinatorics.ClassicalFrieze.quadFriezeZero := rfl

/-- `squareConwayCoxeterFrieze` is a finite positive integer frieze pattern of order `4`. -/
theorem squareConwayCoxeterFrieze_isPositiveOfOrder :
    squareConwayCoxeterFrieze.IsPositiveOfOrder 4 :=
  isPositiveOfOrder_classicalFriezeToConwayCoxeter _

/-- `squareConwayCoxeterFrieze` is globally `4`-periodic. -/
theorem squareConwayCoxeterFrieze_hasPeriod : squareConwayCoxeterFrieze.HasPeriod 4 :=
  hasPeriod_classicalFriezeToConwayCoxeter _

/-- All strict upper-triangular entries of the `4 × 4` fundamental region of
`squareConwayCoxeterFrieze` are non-zero. -/
theorem squareConwayCoxeterFrieze_ne_zero (i j : Fin 4) (hij : i < j) :
    squareConwayCoxeterFrieze.entry ((i : ℕ) + 1) ((j : ℕ) + 1)
      (by have : (i : ℕ) < (j : ℕ) := hij; omega) ≠ 0 := by
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  have hpos := (ConwayCoxeterFrieze.isPositiveOfOrder_iff _ _).mp
    squareConwayCoxeterFrieze_isPositiveOfOrder
  exact ne_of_gt (hpos.2 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega))

/-- The `4 × 4` fundamental matrix of `squareConwayCoxeterFrieze` has determinant `-4`. -/
theorem det_fundamentalMatrix_squareConwayCoxeterFrieze :
    (squareConwayCoxeterFrieze.fundamentalMatrix 4).det = -4 := by
  have hord := ((ConwayCoxeterFrieze.isPositiveOfOrder_iff _ _).mp
    squareConwayCoxeterFrieze_isPositiveOfOrder).1
  rw [det_fundamentalMatrix_of_ne_zero hord squareConwayCoxeterFrieze_ne_zero]
  norm_num

/-- The `3 × 3` fundamental matrix of the canonical triangle frieze (`m = 0`) has determinant
`2`. -/
theorem det_classicalFundamentalMatrix_triangleFrieze :
    (classicalFundamentalMatrix Combinatorics.ClassicalFrieze.triangleFrieze).det = 2 := by
  rw [det_classicalFundamentalMatrix Combinatorics.ClassicalFrieze.triangleFrieze]
  norm_num

/-- The `4 × 4` fundamental matrix of the canonical square frieze (`m = 1`) has determinant
`-4`. -/
theorem det_classicalFundamentalMatrix_quadFriezeZero :
    (classicalFundamentalMatrix Combinatorics.ClassicalFrieze.quadFriezeZero).det = -4 := by
  rw [det_classicalFundamentalMatrix Combinatorics.ClassicalFrieze.quadFriezeZero]
  norm_num

/-- The `5 × 5` fundamental matrix of the canonical pentagon frieze (`m = 2`) has determinant
`8`. -/
theorem det_classicalFundamentalMatrix_pentagonFrieze :
    (classicalFundamentalMatrix Combinatorics.ClassicalFrieze.pentagonFrieze).det = 8 := by
  rw [det_classicalFundamentalMatrix Combinatorics.ClassicalFrieze.pentagonFrieze]
  norm_num

end Papers.arxiv_2207_04120
