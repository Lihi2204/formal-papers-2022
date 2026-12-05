module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.MatrixTreeTheorems
public import Papers.arxiv_2207_07214.SingularityRemarks

/-!
# Worked Examples (1.1 and 1.2) and Joint Non-Vacuity Witnesses

Formalizes Section 1's worked Examples 1.1 and 1.2 (Figures 1–2 and Remarks, line 533) together
with joint non-vacuity witnesses for the main hypotheses (`SP` and all-`Ψ₄` connected mixed
graphs) of `arXiv:2207.07214`.

## Main declarations

- **Example 1.1 (Figure 1, lines 84–113)**: `ex11G`, `ex11M'`, `ex11M''`,
  `ex11M'_underlyingGraph`, `ex11M''_underlyingGraph`, `ex11G_connected`, `isSP_ex11M'`,
  `hermitianLapSecond_ex11M'_eq`, `hermitianLapSecond_ex11M''_eq`, `ex11G_spanningTreeCount`,
  `norm_cofactor_ex11M'_eq_eight`, `ex11M''_cofactor_ne`
- **Example 1.2 (Figure 2, lines 139–163)**: `ex12G`, `ex12M'`, `ex12M''`,
  `ex12M'_underlyingGraph`, `ex12M''_underlyingGraph`, `ex12G_connected`,
  `hermitianQuasiLapSecond_ex12M'_eq`, `hermitianQuasiLapSecond_ex12M''_eq`,
  `forall_cycle_psi4_ex12M'`, `ex12G_spanningTreeCount`, `norm_cofactor_ex12M'_eq_four`,
  `ex12M''_cofactor_ne`
- **Joint non-vacuity witnesses**: `nonvacuity_isSP_connected`, `nonvacuity_psi4_connected`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Example 1.1 (lines 84–113, Figure 1).
  - Example 1.2 (lines 139–163, Figure 2).
  - Remarks (line 533).

## Formalization Notes

None for Examples 1.1 and 1.2.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Complex and Matrix Determinant Helpers -/

section Helpers

private lemma omega2_add_star : omega2 + star omega2 = 1 := by
  apply Complex.ext <;> simp; norm_num

private lemma star_omega2_sq : (star omega2) ^ 2 = -omega2 := by
  calc (star omega2) ^ 2 = star (omega2 ^ 2) := by rw [star_pow]
    _ = star (-star omega2) := by rw [omega2_sq]
    _ = -omega2 := by simp

private lemma det_fin3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_succ_row_zero]
  have h10 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    neg_mul, Fin.val_two, pow_two, neg_neg, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_fin_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h10, h11, h20, h21]
  ring

private lemma cofactor_fin4_00 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.cofactor 0 0 =
      A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
      A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
      A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [det_fin3]
  rfl

private lemma cofactor_fin4_11 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.cofactor 1 1 =
      A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
      A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det]
  have hsgn : (-1 : ℂ) ^ ((1 : ℕ) + 1) = 1 := by norm_num
  simp only [Fin.val_one, hsgn, one_mul]
  rw [det_fin3]
  rfl

private lemma cofactor_fin4_01 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.cofactor 0 1 =
      -(A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_mul]
  rw [det_fin3]
  rfl

end Helpers

/-! ### 2. Example 1.1 (Figure 1, Lines 84–113) -/

section Example11

/-- The 4-vertex underlying simple graph `G` of Example 1.1 (Figure 1(a)). -/
@[expose] def ex11G : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u == 0 && v == 3) || (u == 3 && v == 0) ||
     (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 0 && v == 2) || (u == 2 && v == 0) ||
     (u == 3 && v == 2) || (u == 2 && v == 3)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Mixed graph `M'_G` of Example 1.1 (Figure 1(b)): digons `0 ↔ 3, 1 ↔ 2` and arcs
`0 → 1, 0 → 2, 3 → 2`. -/
@[expose] def ex11M' : MixedGraph (Fin 4) where
  digon :=
    { Adj := fun u v ↦
        ((u == 0 && v == 3) || (u == 3 && v == 0) ||
         (u == 1 && v == 2) || (u == 2 && v == 1)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := ((u == 0 && v == 1) || (u == 0 && v == 2) || (u == 3 && v == 2)) = true
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Mixed graph `M''_G` of Example 1.1 (Figure 1(c)): digons `0 ↔ 3, 1 ↔ 2` and arcs
`0 → 1, 2 → 0, 3 → 2`. -/
@[expose] def ex11M'' : MixedGraph (Fin 4) where
  digon :=
    { Adj := fun u v ↦
        ((u == 0 && v == 3) || (u == 3 && v == 0) ||
         (u == 1 && v == 2) || (u == 2 && v == 1)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := ((u == 0 && v == 1) || (u == 2 && v == 0) || (u == 3 && v == 2)) = true
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidable adjacency for `ex11G`. -/
local instance instDecEx11GAdj : DecidableRel ex11G.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable digon adjacency for `ex11M'`. -/
local instance instDecEx11M'Dig : DecidableRel ex11M'.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `ex11M'`. -/
local instance instDecEx11M'Arc : DecidableRel ex11M'.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable digon adjacency for `ex11M''`. -/
local instance instDecEx11M''Dig : DecidableRel ex11M''.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `ex11M''`. -/
local instance instDecEx11M''Arc : DecidableRel ex11M''.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem ex11M'_underlyingGraph : ex11M'.underlyingGraph = ex11G := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

theorem ex11M''_underlyingGraph : ex11M''.underlyingGraph = ex11G := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

theorem ex11G_connected : ex11G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : ex11G.Adj 0 1 := by decide
  have h02 : ex11G.Adj 0 2 := by decide
  have h03 : ex11G.Adj 0 3 := by decide
  have h0 : ∀ w : Fin 4, ex11G.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
  exact (h0 u).symm.trans (h0 v)

/-- `M'_G` in Example 1.1 is `SP` via `V₁ = {0, 3}`, `V₂ = {1, 2}` (Remarks, line 533). -/
theorem isSP_ex11M' : IsSP ex11M' := by
  refine (isSP_iff ex11M').mpr ⟨![0, 1, 1, 0], ?_, ?_⟩
  · intro u v h; fin_cases u <;> fin_cases v <;> (try exact absurd h (by decide)) <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> (try exact absurd h (by decide)) <;> decide

private lemma ex11M'_digon_iff (u v : Fin 4) :
    ex11M'.digon.Adj u v ↔
      ((u == 0 && v == 3) || (u == 3 && v == 0) ||
       (u == 1 && v == 2) || (u == 2 && v == 1)) = true := Iff.rfl

private lemma ex11M'_arc_iff (u v : Fin 4) :
    ex11M'.arc u v ↔ ((u == 0 && v == 1) || (u == 0 && v == 2) || (u == 3 && v == 2)) = true :=
  Iff.rfl

private lemma ex11M''_digon_iff (u v : Fin 4) :
    ex11M''.digon.Adj u v ↔
      ((u == 0 && v == 3) || (u == 3 && v == 0) ||
       (u == 1 && v == 2) || (u == 2 && v == 1)) = true := Iff.rfl

private lemma ex11M''_arc_iff (u v : Fin 4) :
    ex11M''.arc u v ↔ ((u == 0 && v == 1) || (u == 2 && v == 0) || (u == 3 && v == 2)) = true :=
  Iff.rfl

/-- Exact matrix `L(M'_G)` displayed in Example 1.1 (lines 97–102). -/
theorem hermitianLapSecond_ex11M'_eq :
    hermitianLapSecond ex11M' =
      Matrix.of
        ![![3, -omega2, -omega2, -1],
          ![-star omega2, 2, -1, 0],
          ![-star omega2, -1, 3, -star omega2],
          ![-1, 0, -omega2, 2]] := by
  have hdeg : ∀ v : Fin 4, ex11M'.underlyingGraph.degree v = ![3, 2, 3, 2] v := fun v ↦ by
    fin_cases v <;> (rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide)
  ext i j
  rw [hermitianLapSecond_apply, hermitianAdjSecond_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hdeg, ex11M'_digon_iff, ex11M'_arc_iff]

/-- Exact matrix `L(M''_G)` displayed in Example 1.1 (lines 106–111). -/
theorem hermitianLapSecond_ex11M''_eq :
    hermitianLapSecond ex11M'' =
      Matrix.of
        ![![3, -omega2, -star omega2, -1],
          ![-star omega2, 2, -1, 0],
          ![-omega2, -1, 3, -star omega2],
          ![-1, 0, -omega2, 2]] := by
  have hdeg : ∀ v : Fin 4, ex11M''.underlyingGraph.degree v = ![3, 2, 3, 2] v := fun v ↦ by
    fin_cases v <;> (rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide)
  ext i j
  rw [hermitianLapSecond_apply, hermitianAdjSecond_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hdeg, ex11M''_digon_iff, ex11M''_arc_iff]

private lemma cofactor_ex11M'_00 : (hermitianLapSecond ex11M').cofactor 0 0 = 8 := by
  rw [cofactor_fin4_00, hermitianLapSecond_ex11M'_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (2 : ℂ) * (3 * 2 - -star omega2 * -omega2) - -1 * (-1 * 2 - -star omega2 * 0) +
        0 * (-1 * -omega2 - 3 * 0)
      = 12 - 2 * (star omega2 * omega2) - 2 := by ring
    _ = 8 := by rw [star_mul_omega2]; ring

/-- `G` in Example 1.1 has `8` spanning trees (lines 93, 104). -/
theorem ex11G_spanningTreeCount : ex11G.spanningTreeCount = 8 := by
  have hc := cofactor_hermitianLapSecond_diag_eq_spanningTreeCount ex11M' isSP_ex11M' 0
  rw [ex11M'_underlyingGraph, cofactor_ex11M'_00] at hc
  exact_mod_cast hc.symm

/-- Every cofactor of `L(M'_G)` in Example 1.1 has modulus `8` (lines 104, 533 via Theorem 3.7). -/
theorem norm_cofactor_ex11M'_eq_eight (i j : Fin 4) :
    ‖(hermitianLapSecond ex11M').cofactor i j‖ = 8 := by
  have h := norm_cofactor_hermitianLapSecond_eq_spanningTreeCount ex11M' isSP_ex11M' i j
  rwa [ex11M'_underlyingGraph, ex11G_spanningTreeCount] at h

/-- In Example 1.1, `L(M''_G)` has unequal cofactor moduli (`8` vs `11`, line 113). -/
theorem ex11M''_cofactor_ne :
    ‖(hermitianLapSecond ex11M'').cofactor 0 0‖ ≠
      ‖(hermitianLapSecond ex11M'').cofactor 1 1‖ := by
  have h00 : (hermitianLapSecond ex11M'').cofactor 0 0 = 8 := by
    rw [cofactor_fin4_00, hermitianLapSecond_ex11M''_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (2 : ℂ) * (3 * 2 - -star omega2 * -omega2) - -1 * (-1 * 2 - -star omega2 * 0) +
          0 * (-1 * -omega2 - 3 * 0)
        = 12 - 2 * (star omega2 * omega2) - 2 := by ring
      _ = 8 := by rw [star_mul_omega2]; ring
  have h11 : (hermitianLapSecond ex11M'').cofactor 1 1 = 11 := by
    rw [cofactor_fin4_11, hermitianLapSecond_ex11M''_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val]
    have hsq : omega2 ^ 2 + (star omega2) ^ 2 = -1 := by
      rw [omega2_sq, star_omega2_sq]
      calc -star omega2 + -omega2 = -(omega2 + star omega2) := by ring
        _ = -1 := by rw [omega2_add_star]
    calc (3 : ℂ) * (3 * 2 - -star omega2 * -omega2) -
          -star omega2 * (-omega2 * 2 - -star omega2 * -1) +
          -1 * (-omega2 * -omega2 - 3 * -1)
        = 18 - 5 * (star omega2 * omega2) - (omega2 ^ 2 + (star omega2) ^ 2) - 3 := by ring
      _ = 11 := by rw [star_mul_omega2, hsq]; ring
  rw [h00, h11]
  norm_num

end Example11

/-! ### 3. Example 1.2 (Figure 2, Lines 139–163) -/

section Example12

/-- The 4-cycle `G` of Example 1.2 (Figure 2(a)). -/
@[expose] def ex12G : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u == 2 && v == 3) || (u == 3 && v == 2) ||
     (u == 3 && v == 0) || (u == 0 && v == 3) ||
     (u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 2 && v == 1) || (u == 1 && v == 2)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Mixed graph `M'_G` of Example 1.2 (Figure 2(b)): digons `2 ↔ 3, 3 ↔ 0` and arcs
`0 → 1, 2 → 1`. -/
@[expose] def ex12M' : MixedGraph (Fin 4) where
  digon :=
    { Adj := fun u v ↦
        ((u == 2 && v == 3) || (u == 3 && v == 2) ||
         (u == 3 && v == 0) || (u == 0 && v == 3)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := ((u == 0 && v == 1) || (u == 2 && v == 1)) = true
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Mixed graph `M''_G` of Example 1.2 (Figure 2(c)): digons `2 ↔ 3, 3 ↔ 0` and arcs
`0 → 1, 1 → 2`. -/
@[expose] def ex12M'' : MixedGraph (Fin 4) where
  digon :=
    { Adj := fun u v ↦
        ((u == 2 && v == 3) || (u == 3 && v == 2) ||
         (u == 3 && v == 0) || (u == 0 && v == 3)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := ((u == 0 && v == 1) || (u == 1 && v == 2)) = true
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidable adjacency for `ex12G`. -/
local instance instDecEx12GAdj : DecidableRel ex12G.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable digon adjacency for `ex12M'`. -/
local instance instDecEx12M'Dig : DecidableRel ex12M'.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `ex12M'`. -/
local instance instDecEx12M'Arc : DecidableRel ex12M'.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable digon adjacency for `ex12M''`. -/
local instance instDecEx12M''Dig : DecidableRel ex12M''.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `ex12M''`. -/
local instance instDecEx12M''Arc : DecidableRel ex12M''.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem ex12M'_underlyingGraph : ex12M'.underlyingGraph = ex12G := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

theorem ex12M''_underlyingGraph : ex12M''.underlyingGraph = ex12G := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

theorem ex12G_connected : ex12G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : ex12G.Adj 0 1 := by decide
  have h12 : ex12G.Adj 1 2 := by decide
  have h03 : ex12G.Adj 0 3 := by decide
  have h0 : ∀ w : Fin 4, ex12G.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma ex12M'_digon_iff (u v : Fin 4) :
    ex12M'.digon.Adj u v ↔
      ((u == 2 && v == 3) || (u == 3 && v == 2) ||
       (u == 3 && v == 0) || (u == 0 && v == 3)) = true := Iff.rfl

private lemma ex12M'_arc_iff (u v : Fin 4) :
    ex12M'.arc u v ↔ ((u == 0 && v == 1) || (u == 2 && v == 1)) = true := Iff.rfl

/-- Exact matrix `Q(M'_G)` displayed in Example 1.2 (lines 143–150). -/
theorem hermitianQuasiLapSecond_ex12M'_eq :
    hermitianQuasiLapSecond ex12M' =
      Matrix.of
        ![![2, omega2, 0, 1],
          ![star omega2, 2, star omega2, 0],
          ![0, omega2, 2, 1],
          ![1, 0, 1, 2]] := by
  have hdeg : ∀ v : Fin 4, ex12M'.underlyingGraph.degree v = 2 := fun v ↦ by
    fin_cases v <;> (rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide)
  ext i j
  rw [hermitianQuasiLapSecond_apply, hermitianAdjSecond_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hdeg, ex12M'_digon_iff, ex12M'_arc_iff]

private lemma ex12M''_digon_iff (u v : Fin 4) :
    ex12M''.digon.Adj u v ↔
      ((u == 2 && v == 3) || (u == 3 && v == 2) ||
       (u == 3 && v == 0) || (u == 0 && v == 3)) = true := Iff.rfl

private lemma ex12M''_arc_iff (u v : Fin 4) :
    ex12M''.arc u v ↔ ((u == 0 && v == 1) || (u == 1 && v == 2)) = true := Iff.rfl

/-- Exact matrix `Q(M''_G)` displayed in Example 1.2 (lines 154–160). -/
theorem hermitianQuasiLapSecond_ex12M''_eq :
    hermitianQuasiLapSecond ex12M'' =
      Matrix.of
        ![![2, omega2, 0, 1],
          ![star omega2, 2, omega2, 0],
          ![0, star omega2, 2, 1],
          ![1, 0, 1, 2]] := by
  have hdeg : ∀ v : Fin 4, ex12M''.underlyingGraph.degree v = 2 := fun v ↦ by
    fin_cases v <;> (rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide)
  ext i j
  rw [hermitianQuasiLapSecond_apply, hermitianAdjSecond_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hdeg, ex12M''_digon_iff, ex12M''_arc_iff]

/-- Every cycle of `M'_G` in Example 1.2 belongs to `Ψ₄` (Remarks, line 533). -/
theorem forall_cycle_psi4_ex12M' :
    ∀ ⦃w : Fin 4⦄ (p : ex12M'.underlyingGraph.Walk w w),
      p.IsCycle → walkPsiClass ex12M' p = .psi4 := by
  have hconn : ex12M'.underlyingGraph.Connected := ex12M'_underlyingGraph ▸ ex12G_connected
  have hdet0 : (hermitianQuasiLapSecond ex12M').det = 0 := by
    let ξ : Fin 4 → ℂ := ![1, -star omega2, 1, -1]
    have hξ0 : ξ ≠ 0 := fun h ↦ by
      have := congrFun h 0
      simp [ξ] at this
    have hmul : hermitianQuasiLapSecond ex12M' *ᵥ ξ = 0 := by
      rw [hermitianQuasiLapSecond_ex12M'_eq]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ξ] <;>
        ring
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨ξ, hξ0, hmul⟩
  exact fun _ p hp ↦ (det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4 ex12M' hconn).mp
    hdet0 _ p hp

private lemma cofactor_ex12M'_00 : (hermitianQuasiLapSecond ex12M').cofactor 0 0 = 4 := by
  rw [cofactor_fin4_00, hermitianQuasiLapSecond_ex12M'_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (2 : ℂ) * (2 * 2 - 1 * 1) - star omega2 * (omega2 * 2 - 1 * 0) +
        0 * (omega2 * 1 - 2 * 0)
      = 6 - 2 * (star omega2 * omega2) := by ring
    _ = 4 := by rw [star_mul_omega2]; ring

/-- `G` in Example 1.2 has `4` spanning trees (line 139). -/
theorem ex12G_spanningTreeCount : ex12G.spanningTreeCount = 4 := by
  have hc := cofactor_hermitianQuasiLapSecond_diag_eq_spanningTreeCount ex12M'
    forall_cycle_psi4_ex12M' 0
  rw [ex12M'_underlyingGraph, cofactor_ex12M'_00] at hc
  exact_mod_cast hc.symm

/-- Every cofactor of `Q(M'_G)` in Example 1.2 has modulus `4` (lines 152, 533 via Theorem 3.8). -/
theorem norm_cofactor_ex12M'_eq_four (i j : Fin 4) :
    ‖(hermitianQuasiLapSecond ex12M').cofactor i j‖ = 4 := by
  have h := norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount ex12M'
    forall_cycle_psi4_ex12M' i j
  rwa [ex12M'_underlyingGraph, ex12G_spanningTreeCount] at h

/-- In Example 1.2, `Q(M''_G)` has unequal cofactor moduli (`4` vs `√7`, line 163). -/
theorem ex12M''_cofactor_ne :
    ‖(hermitianQuasiLapSecond ex12M'').cofactor 0 0‖ ≠
      ‖(hermitianQuasiLapSecond ex12M'').cofactor 0 1‖ := by
  have h00 : (hermitianQuasiLapSecond ex12M'').cofactor 0 0 = 4 := by
    rw [cofactor_fin4_00, hermitianQuasiLapSecond_ex12M''_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (2 : ℂ) * (2 * 2 - 1 * 1) - omega2 * (star omega2 * 2 - 1 * 0) +
          0 * (star omega2 * 1 - 2 * 0)
        = 6 - 2 * (omega2 * star omega2) := by ring
      _ = 4 := by rw [omega2_mul_star]; ring
  have h01 : (hermitianQuasiLapSecond ex12M'').cofactor 0 1 = -(3 * star omega2 + omega2) := by
    rw [cofactor_fin4_01, hermitianQuasiLapSecond_ex12M''_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsq : ‖(hermitianQuasiLapSecond ex12M'').cofactor 0 1‖ ^ 2 = 7 := by
    rw [h01, norm_neg, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, omega2_re, omega2_im, star_omega2_re, star_omega2_im,
      zero_mul, sub_zero, add_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  intro heq
  rw [h00] at heq
  have h4 : ‖(4 : ℂ)‖ ^ 2 = 16 := by norm_num
  have hsq' : ‖(4 : ℂ)‖ ^ 2 = ‖(hermitianQuasiLapSecond ex12M'').cofactor 0 1‖ ^ 2 :=
    congrArg (fun x : ℝ ↦ x ^ 2) heq
  linarith

end Example12

/-! ### 4. Joint Non-Vacuity Witnesses for Main Theorems -/

section NonVacuity

private local instance instDecEx11M'DigNV : DecidableRel ex11M'.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private local instance instDecEx11M'ArcNV : DecidableRel ex11M'.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Joint non-vacuity for Theorems 2.10, 2.11, and 3.7: a connected `SP` mixed graph with both
digons and arcs exists (`ex11M'`). -/
theorem nonvacuity_isSP_connected :
    ∃ (X : MixedGraph (Fin 4)), X.underlyingGraph.Connected ∧
      (∃ u v, X.digon.Adj u v) ∧ (∃ u v, X.arc u v) ∧ IsSP X :=
  ⟨ex11M', ex11M'_underlyingGraph ▸ ex11G_connected,
    ⟨0, 3, by decide⟩, ⟨0, 1, by decide⟩, isSP_ex11M'⟩

private local instance instDecEx12M'DigNV : DecidableRel ex12M'.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private local instance instDecEx12M'ArcNV : DecidableRel ex12M'.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Joint non-vacuity for Theorem 3.8: a connected mixed graph with both digons and arcs whose
cycles all lie in `Ψ₄` exists (`ex12M'`). -/
theorem nonvacuity_psi4_connected :
    ∃ (X : MixedGraph (Fin 4)) (_ : DecidableRel X.digon.Adj) (_ : DecidableRel X.arc),
      X.underlyingGraph.Connected ∧
      (∃ u v, X.digon.Adj u v) ∧ (∃ u v, X.arc u v) ∧
      (∀ ⦃w : Fin 4⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle →
        walkPsiClass X p = PsiClass.psi4) := by
  classical
  refine ⟨ex12M', instDecEx12M'DigNV, instDecEx12M'ArcNV,
    ex12M'_underlyingGraph ▸ ex12G_connected,
    ⟨2, 3, by decide⟩, ⟨0, 1, by decide⟩, fun w p hp ↦ ?_⟩
  convert forall_cycle_psi4_ex12M' p hp

end NonVacuity

end Papers.arxiv_2207_07214
