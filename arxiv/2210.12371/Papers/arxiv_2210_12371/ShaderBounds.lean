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

public import Papers.arxiv_2210_12371.MoonBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shader's Inequality, Singular Extremal Bounds, and Section 1 Determinant Results

This module formalizes Section 2 (Part 2) and the Section 1 prose determinant results of Matt
Burnham, *Structure of singular and nonsingular tournament matrices* (`arXiv:2210.12371v1`,
`main.tex`),
covering the sink-vertex embedding, Shader's inequality (`lem:Max`), extremal `3`-cycle counts
over singular tournament matrices (`prop:singularextreme`), the exact value at order `7`, and
singularity/nonsingularity of transitive, regular, and almost regular tournament matrices.

## Main declarations

- `addSinkVertex`, `addSinkVertex_def`, `addSinkVertex_adj`, `isTournament_addSinkVertex`,
  `det_adjMatrix_addSinkVertex`, `threeCycleCount_addSinkVertex`,
  `maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ`: adding a sink vertex embeds
  `T_n` into `S_{n+1}` preserving `C₃` (`lem:maxSing>=maxPrevTourn`, `main.tex`, lines 185–190).
- `four_mul_threeCycleCount_le_of_det_eq_zero`, `threeCycleCount_le_rat_of_det_eq_zero`,
  `IsTournamentMatrix.four_mul_threeCycleCount_le_of_det_eq_zero`,
  `IsTournamentMatrix.threeCycleCount_le_rat_of_det_eq_zero`: Shader's inequality
  `C₃(M) ≤ (1 / 4) * choose n 3` for singular tournament matrices
  (`lem:Max`, `main.tex`, lines 194–196).
- `four_mul_maxSingularThreeCycleCount_even`, `maxSingularThreeCycleCount_even`,
  `maxSingularThreeCycleCount_even_rat`, `maxSingularThreeCycleCount_odd_bounds`,
  `maxSingularThreeCycleCount_odd_rat_bounds`, `maxSingularThreeCycleCount_seven`: exact maximum
  of `C₃` over `S_n` for even `n`, sharp bounds for odd `n`
  (`prop:singularextreme`, `main.tex`, lines 159–165, 200–207), and exact value `8` at `n = 7`.
- `det_adjMatrix_eq_zero_of_isTrans`, `IsTournamentMatrix.det_eq_zero_of_isTrans`,
  `IsRegularTournament.det_adjMatrix_ne_zero`,
  `IsTournamentMatrix.det_ne_zero_of_isRegularTournament`,
  `IsAlmostRegularTournament.det_adjMatrix_ne_zero`,
  `IsTournamentMatrix.det_ne_zero_of_isAlmostRegularTournament`: Section 1 prose determinant
  properties (`main.tex`, line 121): transitive tournament matrices (`n ≥ 1`) are singular, and
  regular and almost regular tournament matrices (`n ≥ 3`) are nonsingular over any
  characteristic-`0` commutative ring.

## Source correspondence

- `main.tex`:
  - Section 1 (line 121): `det_adjMatrix_eq_zero_of_isTrans`,
    `IsTournamentMatrix.det_eq_zero_of_isTrans`, `IsRegularTournament.det_adjMatrix_ne_zero`,
    `IsTournamentMatrix.det_ne_zero_of_isRegularTournament`,
    `IsAlmostRegularTournament.det_adjMatrix_ne_zero`,
    `IsTournamentMatrix.det_ne_zero_of_isAlmostRegularTournament`.
  - Section 2 (lines 159–165, 185–207): `addSinkVertex`,
    `maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ` (`lem:maxSing>=maxPrevTourn`),
    `four_mul_threeCycleCount_le_of_det_eq_zero`, `threeCycleCount_le_rat_of_det_eq_zero`
    (`lem:Max`), `four_mul_maxSingularThreeCycleCount_even`, `maxSingularThreeCycleCount_even`,
    `maxSingularThreeCycleCount_even_rat`, `maxSingularThreeCycleCount_odd_bounds`,
    `maxSingularThreeCycleCount_odd_rat_bounds` (`prop:singularextreme`), and
    `maxSingularThreeCycleCount_seven`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Arithmetic and Determinant Helpers -/

private lemma two_mul_choose_two_rat (n : ℕ) :
    (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => simp
  | succ k =>
    have hz : (2 : ℚ) * ((k + 1).choose 2 : ℚ) = ((k + 1 : ℕ) : ℚ) * ((k : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hz ⊢; linarith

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

private lemma sum_outDegree_int {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    (2 : ℤ) * ∑ v : V, (D.outDegree v : ℤ) =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  have hs : ∑ v : V, D.outDegree v = (Fintype.card V).choose 2 := by
    rw [D.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two]
  have hsz : ∑ v : V, (D.outDegree v : ℤ) = ((Fintype.card V).choose 2 : ℤ) := by
    exact_mod_cast hs
  have hnat : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]
  cases hn : Fintype.card V with
  | zero => simp [hn] at hs hsz ⊢; simp [hsz]
  | succ k =>
    have h1 : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa [hn] using hnat
    have hz : (2 : ℤ) * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [hsz, hn]
    push_cast at hz ⊢; linarith

private lemma det_adjMatrix_eq_zero_of_outDegree_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {D : Digraph V} {v : V} (hv : D.outDegree v = 0) : (D.adjMatrix R).det = 0 := by
  classical
  refine Matrix.det_eq_zero_of_row_eq_zero v fun j ↦ ?_
  rw [Digraph.adjMatrix_apply]
  simp [Digraph.outDegree_eq_zero_iff.mp hv j]

/-! ### 2. Adding a Sink, Shader's Inequality, and Singular Extremes -/

/-- Adds a sink vertex `none` beaten by every vertex `some u` of `D`. -/
def addSinkVertex {V : Type*} (D : Digraph V) : Digraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => D.Adj a b
    | some _, none => True
    | none, _ => False

/-- Definitional unfolding of `addSinkVertex`. -/
theorem addSinkVertex_def {V : Type*} (D : Digraph V) :
    addSinkVertex D = ⟨fun x y ↦ match x, y with
      | some a, some b => D.Adj a b
      | some _, none => True
      | none, _ => False⟩ := by rfl

/-- Adjacency characterization for `addSinkVertex`. -/
@[simp, grind =]
theorem addSinkVertex_adj {V : Type*} (D : Digraph V) (x y : Option V) :
    (addSinkVertex D).Adj x y ↔ match x, y with
      | some a, some b => D.Adj a b
      | some _, none => True
      | none, _ => False := by exact Iff.rfl

/-- Adding a sink vertex to a tournament produces a tournament. -/
theorem isTournament_addSinkVertex {V : Type*} {D : Digraph V} (hD : D.IsTournament) :
    (addSinkVertex D).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · cases x with | none => simp at hx | some a => exact hD.isLoopless.not_adj_self a hx
  · cases x <;> cases y
    · exact absurd rfl hxy
    · simp only [addSinkVertex_adj, not_true_eq_false]
    · simp only [addSinkVertex_adj, not_false_eq_true]
    · simp only [addSinkVertex_adj]; exact hD.adj_iff_not_adj (fun h ↦ hxy (congrArg some h))

/-- The adjacency matrix of `addSinkVertex D` is singular (row `none` is zero). -/
theorem det_adjMatrix_addSinkVertex {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ((addSinkVertex D).adjMatrix ℤ).det = 0 := by
  refine det_adjMatrix_eq_zero_of_outDegree_eq_zero (v := none) ?_
  rw [Digraph.outDegree_eq_zero_iff]; intro w; simp

/-- Adding a sink vertex preserves `threeCycleCount`. -/
theorem threeCycleCount_addSinkVertex {V : Type*} [Fintype V] (D : Digraph V) :
    threeCycleCount (addSinkVertex D) = threeCycleCount D := by
  classical
  have hK : ((addSinkVertex D).toSCC none).carrier = {none} := by
    ext w; rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hnw⟩ ↦ ?_, by rintro rfl; exact ⟨.refl, .refl⟩⟩
    rcases Relation.ReflTransGen.cases_head hnw with rfl | ⟨y, hy, _⟩
    · rfl
    · simp at hy
  have hdel := threeCycleCount_delete_order_one_scc (addSinkVertex D) hK
  let φ : D.Iso ((addSinkVertex D).induce {w : Option V | w ≠ none}) :=
    { toFun := fun x ↦ ⟨some x, Option.some_ne_none x⟩
      invFun := fun y ↦ match y with | ⟨some a, _⟩ => a | ⟨none, h⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact absurd rfl hx | some _ => rfl
      map_rel_iff' := by intro a b; simp }
  rw [← hdel, iso_threeCycleCount_eq φ]

/-- Lower bound on `maxSingularThreeCycleCount (n + 1)` via adding a sink vertex to a tournament
of order `n` (`lem:maxSing>=maxPrevTourn`, `main.tex`, lines 185–190). -/
theorem maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ (n : ℕ) :
    maxTournamentThreeCycleCount n ≤ maxSingularThreeCycleCount (n + 1) := by
  rw [maxTournamentThreeCycleCount_def]
  refine csSup_le (nonempty_tournamentThreeCycleCount n) ?_
  rintro k ⟨D, hD, rfl⟩
  have hle := threeCycleCount_le_maxSingularThreeCycleCount
    (isTournament_addSinkVertex hD) (det_adjMatrix_addSinkVertex D)
  rwa [threeCycleCount_addSinkVertex, Fintype.card_option, Fintype.card_fin] at hle

/-- **Shader's Inequality** (`lem:Max`, `main.tex`, lines 194–196, integer form): any singular
tournament `D` satisfies `4 * C₃(D) ≤ n.choose 3`. -/
theorem four_mul_threeCycleCount_le_of_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) (hsing : (D.adjMatrix ℤ).det = 0) :
    4 * threeCycleCount D ≤ (Fintype.card V).choose 3 := by
  set n : ℕ := Fintype.card V
  by_cases hn : n ≤ 1
  · have hle := threeCycleCount_le_choose_three D
    have h0 : n.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    change threeCycleCount D ≤ n.choose 3 at hle
    rw [h0] at hle ⊢; omega
  have hcard_q : (Fintype.card V : ℚ) = (n : ℚ) := rfl
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  let M : Matrix V V ℚ := D.adjMatrix ℚ
  have hM : IsTournamentMatrix M := isTournamentMatrix_adjMatrix hD
  obtain ⟨v, hv0, hMv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr ((det_adjMatrix_map_eq_zero_iff D).mpr hsing)
  let α : ℚ := ∑ i : V, v i
  let β : ℚ := ∑ i : V, v i ^ 2
  have hMrow : ∀ i : V, ∑ j : V, M i j * v j = 0 := fun i ↦ by
    simpa [M, Matrix.mulVec, dotProduct] using congrFun hMv i
  have hsum_ij : ∑ i : V, ∑ j : V, M i j * (v i * v j) = 0 := by
    have : ∀ i : V, ∑ j : V, M i j * (v i * v j) = v i * ∑ j : V, M i j * v j := fun i ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [this, hMrow, mul_zero, Finset.sum_const_zero]
  have hsum_ji : ∑ i : V, ∑ j : V, M j i * (v i * v j) = 0 := by
    rw [Finset.sum_comm]; simpa [mul_comm (v _) (v _)] using hsum_ij
  have hMsum : ∀ i j : V, M i j + M j i = if i = j then 0 else 1 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [hM.diag_eq_zero (by norm_num : (2 : ℚ) ≠ 0)]
    · simp [hij, hM.add_symm_eq_one hij]
  have hαβ : α ^ 2 = β := by
    have hadd : ∑ i : V, ∑ j : V, (M i j + M j i) * (v i * v j) = 0 := by
      simp_rw [add_mul, Finset.sum_add_distrib]; rw [hsum_ij, hsum_ji, add_zero]
    have hsub : ∑ i : V, ∑ j : V, (M i j + M j i) * (v i * v j) = α ^ 2 - β := by
      calc ∑ i : V, ∑ j : V, (M i j + M j i) * (v i * v j)
          = ∑ i : V, ∑ j : V, (v i * v j - if i = j then v i ^ 2 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hMsum i j]; split_ifs with hij <;> [subst hij; skip] <;> ring
        _ = (∑ i : V, ∑ j : V, v i * v j) - ∑ i : V, ∑ j : V, if i = j then v i ^ 2 else 0 := by
            simp_rw [Finset.sum_sub_distrib]
        _ = α ^ 2 - β := by
            have h1 : ∑ i : V, ∑ j : V, v i * v j = α ^ 2 := by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
            have h2 : (∑ i : V, ∑ j : V, if i = j then v i ^ 2 else 0) = β :=
              Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq, Finset.mem_univ]
            rw [h1, h2]
    linarith
  have hβ_pos : 0 < β := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, sq, mul_zero] at hαβ; linarith
  let s : V → ℚ := fun i ↦ (D.outDegree i : ℚ)
  let d : V → ℚ := fun i ↦ 2 * s i - ((n : ℚ) - 1)
  let w : V → ℚ := fun i ↦ (n : ℚ) * v i - α
  have hs_sum : 2 * ∑ i : V, s i = (n : ℚ) * ((n : ℚ) - 1) := by
    have hq := congrArg (Int.cast (R := ℚ)) (sum_outDegree_int hD)
    push_cast at hq; simpa [s, n] using hq
  have hd_sum : ∑ i : V, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard_q]; linarith [hs_sum]
  have hd_eq : ∀ i : V, d i = ∑ j : V, (M i j - M j i) := fun i ↦ by
    have hdeg_q : s i + (D.inDegree i : ℚ) = (n : ℚ) - 1 := by
      have hq : ((D.outDegree i + D.inDegree i : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by
        exact_mod_cast hD.outDegree_add_inDegree i
      rw [Nat.cast_add, Nat.cast_sub (by omega)] at hq; simpa [s] using hq
    rw [Finset.sum_sub_distrib, D.sum_adjMatrix_row ℚ i, D.sum_adjMatrix_col ℚ i]
    dsimp [d]; linarith
  have hdv : ∑ i : V, d i * v i = ((n : ℚ) - 1) * α := by
    have h1 : ∑ i : V, d i * v i =
        (∑ i : V, ∑ j : V, M i j * v i) - ∑ i : V, ∑ j : V, M j i * v i := by
      simp_rw [hd_eq, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ i : V, ∑ j : V, M j i * v i = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ hMrow j
    have hterm : ∀ j : V, ∑ i : V, M i j * v i = α - v j := fun j ↦ by
      have haddj : ∑ i : V, (M i j + M j i) * v i = α - v j := by
        calc ∑ i : V, (M i j + M j i) * v i
            = ∑ i : V, (v i - if i = j then v i else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [hMsum i j]; split_ifs with hij <;> [subst hij; skip] <;> ring
          _ = (∑ i : V, v i) - ∑ i : V, if i = j then v i else 0 := by
              simp_rw [Finset.sum_sub_distrib]
          _ = α - v j := by simp [α]
      have hsum_add : ∑ i : V, (M i j + M j i) * v i =
          (∑ i : V, M i j * v i) + ∑ i : V, M j i * v i := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hMrow j, add_zero] at hsum_add; linarith
    have h3 : ∑ i : V, ∑ j : V, M i j * v i = ((n : ℚ) - 1) * α := by
      rw [Finset.sum_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_q]
      change (n : ℚ) * α - α = ((n : ℚ) - 1) * α; ring
    rw [h1, h2, h3, sub_zero]
  have hdw : ∑ i : V, d i * w i = (n : ℚ) * ((n : ℚ) - 1) * α := by
    calc ∑ i : V, d i * w i
        = ∑ i : V, ((n : ℚ) * (d i * v i) - α * d i) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
      _ = (n : ℚ) * ∑ i : V, d i * v i - α * ∑ i : V, d i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (n : ℚ) * ((n : ℚ) - 1) * α := by rw [hdv, hd_sum, mul_zero, sub_zero]; ring
  have hw2 : ∑ i : V, w i ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * α ^ 2 := by
    calc ∑ i : V, w i ^ 2
        = ∑ i : V, ((n : ℚ) ^ 2 * v i ^ 2 - 2 * (n : ℚ) * α * v i + α ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
      _ = (n : ℚ) ^ 2 * β - 2 * (n : ℚ) * α * α + (n : ℚ) * α ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]
      _ = (n : ℚ) * ((n : ℚ) - 1) * α ^ 2 := by rw [← hαβ]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) d w
  rw [hdw, hw2] at hcs
  have hden_pos : 0 < (n : ℚ) * ((n : ℚ) - 1) * α ^ 2 :=
    mul_pos (mul_pos hnq_pos hnm1_pos) (sq_pos_of_ne_zero hα_ne)
  have hd_lb : (n : ℚ) * ((n : ℚ) - 1) ≤ ∑ i : V, d i ^ 2 :=
    le_of_mul_le_mul_right (by linarith [hcs, show ((n : ℚ) * ((n : ℚ) - 1) * α) ^ 2 =
      ((n : ℚ) * ((n : ℚ) - 1)) * ((n : ℚ) * ((n : ℚ) - 1) * α ^ 2) by ring]) hden_pos
  have hd2_eq : ∑ i : V, d i ^ 2 = 4 * ∑ i : V, s i ^ 2 - (n : ℚ) * ((n : ℚ) - 1) ^ 2 := by
    calc ∑ i : V, d i ^ 2
        = ∑ i : V, (4 * s i ^ 2 - 4 * ((n : ℚ) - 1) * s i + ((n : ℚ) - 1) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring
      _ = 4 * ∑ i : V, s i ^ 2 - 4 * ((n : ℚ) - 1) * ∑ i : V, s i +
            (n : ℚ) * ((n : ℚ) - 1) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]
      _ = 4 * ∑ i : V, s i ^ 2 - (n : ℚ) * ((n : ℚ) - 1) ^ 2 := by nlinarith [hs_sum]
  have hs2_lb : (n : ℚ) ^ 2 * ((n : ℚ) - 1) ≤ 4 * ∑ i : V, s i ^ 2 := by
    linarith [hd_lb, hd2_eq, show (n : ℚ) * ((n : ℚ) - 1) + (n : ℚ) * ((n : ℚ) - 1) ^ 2 =
      (n : ℚ) ^ 2 * ((n : ℚ) - 1) by ring]
  have hadd_q : (threeCycleCount D : ℚ) + ∑ i : V, ((D.outDegree i).choose 2 : ℚ) =
      (n.choose 3 : ℚ) := by exact_mod_cast threeCycleCount_add_sum_choose_two hD
  have hch_eq : (8 : ℚ) * ∑ i : V, ((D.outDegree i).choose 2 : ℚ) =
      4 * ∑ i : V, s i ^ 2 - 2 * (n : ℚ) * ((n : ℚ) - 1) := by
    have hpt : ∀ i : V, (8 : ℚ) * ((D.outDegree i).choose 2 : ℚ) = 4 * s i ^ 2 - 4 * s i :=
      fun i ↦ by
        have hq := two_mul_choose_two_rat (D.outDegree i); dsimp [s]; push_cast at hq; linarith
    rw [Finset.mul_sum]; simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith [hs_sum]
  have h6n3 : (6 : ℚ) * (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    exact_mod_cast six_mul_choose_three n
  exact_mod_cast (by nlinarith : (4 : ℚ) * (threeCycleCount D : ℚ) ≤ (n.choose 3 : ℚ))

/-- **Shader's Inequality** (`lem:Max`, `main.tex`, lines 194–196, rational form): any singular
tournament `D` satisfies `C₃(D) ≤ (1 / 4) * n.choose 3`. -/
theorem threeCycleCount_le_rat_of_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) (hsing : (D.adjMatrix ℤ).det = 0) :
    (threeCycleCount D : ℚ) ≤ ((Fintype.card V).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * (threeCycleCount D : ℚ) ≤ ((Fintype.card V).choose 3 : ℚ) := by
    exact_mod_cast four_mul_threeCycleCount_le_of_det_eq_zero hD hsing
  linarith

/-- **Shader's Inequality for singular tournament matrices** over any characteristic-`0`
commutative ring `R` (integer form). -/
theorem IsTournamentMatrix.four_mul_threeCycleCount_le_of_det_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (hsing : M.det = 0) :
    4 * threeCycleCount (matrixToDigraph M) ≤ (Fintype.card V).choose 3 := by
  have h2 : (2 : R) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0)
  have hdet : ((matrixToDigraph M).adjMatrix ℤ).det = 0 := by
    rw [← det_adjMatrix_map_eq_zero_iff (matrixToDigraph M) (R := R),
      hM.adjMatrix_toDigraph]
    exact hsing
  exact Papers.arxiv_2210_12371.four_mul_threeCycleCount_le_of_det_eq_zero
    (hM.isTournament_toDigraph h2) hdet

/-- **Shader's Inequality for singular tournament matrices** over any characteristic-`0`
commutative ring `R` (rational form). -/
theorem IsTournamentMatrix.threeCycleCount_le_rat_of_det_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (hsing : M.det = 0) :
    (threeCycleCount (matrixToDigraph M) : ℚ) ≤ ((Fintype.card V).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * (threeCycleCount (matrixToDigraph M) : ℚ) ≤
      ((Fintype.card V).choose 3 : ℚ) := by
    exact_mod_cast hM.four_mul_threeCycleCount_le_of_det_eq_zero hsing
  linarith

/-- For every even order `n`, `4 * maxSingularThreeCycleCount n = n.choose 3`
(`prop:singularextreme`, `main.tex`, lines 161–162). -/
theorem four_mul_maxSingularThreeCycleCount_even {n : ℕ} (hn : Even n) :
    4 * maxSingularThreeCycleCount n = n.choose 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hemp : {k : ℕ | ∃ D : Digraph (Fin 0),
        D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧ threeCycleCount D = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨D, _, hdet, _⟩; have h1 : (D.adjMatrix ℤ).det = 1 := Matrix.det_fin_zero; omega
    rw [maxSingularThreeCycleCount_def, hemp]; simp
  · obtain ⟨m, hm⟩ := hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 2 := ⟨m - 1, by omega⟩
    have hlb : (2 * k + 2).choose 3 / 4 ≤ maxSingularThreeCycleCount (2 * k + 2) :=
      (maxTournamentThreeCycleCount_odd k).symm.trans_le
        (maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ (2 * k + 1))
    have hub : maxSingularThreeCycleCount (2 * k + 2) ≤ (2 * k + 2).choose 3 / 4 := by
      rw [maxSingularThreeCycleCount_def]
      refine csSup_le (nonempty_singularThreeCycleCount (by omega)) ?_
      rintro c ⟨D, hD, hsing, rfl⟩
      have h4 := four_mul_threeCycleCount_le_of_det_eq_zero hD hsing
      rw [Fintype.card_fin] at h4; omega
    have h4dvd := four_dvd_choose_three_two_mul_add_two k; rw [hk]; omega

/-- For every even order `n`, `maxSingularThreeCycleCount n = n.choose 3 / 4`
(`prop:singularextreme`, `main.tex`, lines 161–162). -/
theorem maxSingularThreeCycleCount_even {n : ℕ} (hn : Even n) :
    maxSingularThreeCycleCount n = n.choose 3 / 4 := by
  have h := four_mul_maxSingularThreeCycleCount_even hn; omega

/-- For every even order `n`, `(maxSingularThreeCycleCount n : ℚ) = (n.choose 3 : ℚ) / 4`
(`prop:singularextreme`, `main.tex`, lines 161–162). -/
theorem maxSingularThreeCycleCount_even_rat {n : ℕ} (hn : Even n) :
    (maxSingularThreeCycleCount n : ℚ) = (n.choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * (maxSingularThreeCycleCount n : ℚ) = (n.choose 3 : ℚ) := by
    exact_mod_cast four_mul_maxSingularThreeCycleCount_even hn
  linarith

/-- For every odd order `n`, `2 * ((n + 1) / 2).choose 3 ≤ maxSingularThreeCycleCount n` and
`4 * maxSingularThreeCycleCount n ≤ n.choose 3` (`prop:singularextreme`, lines 163–164). -/
theorem maxSingularThreeCycleCount_odd_bounds {n : ℕ} (hn : Odd n) :
    2 * ((n + 1) / 2).choose 3 ≤ maxSingularThreeCycleCount n ∧
      4 * maxSingularThreeCycleCount n ≤ n.choose 3 := by
  obtain ⟨m, rfl⟩ := hn
  have hlb : 2 * (m + 1).choose 3 ≤ maxSingularThreeCycleCount (2 * m + 1) :=
    (maxTournamentThreeCycleCount_even m).symm.trans_le
      (maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ (2 * m))
  have hub : 4 * maxSingularThreeCycleCount (2 * m + 1) ≤ (2 * m + 1).choose 3 := by
    have hle : maxSingularThreeCycleCount (2 * m + 1) ≤ (2 * m + 1).choose 3 / 4 := by
      rw [maxSingularThreeCycleCount_def]
      refine csSup_le (nonempty_singularThreeCycleCount (by omega)) ?_
      rintro c ⟨D, hD, hsing, rfl⟩
      have h4 := four_mul_threeCycleCount_le_of_det_eq_zero hD hsing
      rw [Fintype.card_fin] at h4; omega
    omega
  simpa [show (2 * m + 1 + 1) / 2 = m + 1 by omega] using ⟨hlb, hub⟩

/-- Rational bounds for `maxSingularThreeCycleCount n` when `n` is odd
(`prop:singularextreme`, `main.tex`, lines 163–164). -/
theorem maxSingularThreeCycleCount_odd_rat_bounds {n : ℕ} (hn : Odd n) :
    (2 * ((n + 1) / 2).choose 3 : ℚ) ≤ (maxSingularThreeCycleCount n : ℚ) ∧
      (maxSingularThreeCycleCount n : ℚ) ≤ (n.choose 3 : ℚ) / 4 := by
  obtain ⟨h1, h2⟩ := maxSingularThreeCycleCount_odd_bounds hn
  have h1q : (2 * ((n + 1) / 2).choose 3 : ℚ) ≤ (maxSingularThreeCycleCount n : ℚ) := by
    exact_mod_cast h1
  have h2q : (4 : ℚ) * (maxSingularThreeCycleCount n : ℚ) ≤ (n.choose 3 : ℚ) := by
    exact_mod_cast h2
  exact ⟨h1q, by linarith⟩

/-- At order `7`, the maximum number of `3`-cycles in a singular tournament matrix is `8`. -/
theorem maxSingularThreeCycleCount_seven : maxSingularThreeCycleCount 7 = 8 := by
  obtain ⟨h1, h2⟩ := maxSingularThreeCycleCount_odd_bounds (n := 7) ⟨3, rfl⟩
  have h4 : 2 * ((7 + 1) / 2).choose 3 = 8 := by decide
  have h35 : (7 : ℕ).choose 3 = 35 := by decide
  omega

/-! ### 3. Section 1 Determinant Results for Transitive, Regular, and Almost Regular Tournaments -/

/-- Any transitive tournament of order `n ≥ 1` has singular adjacency matrix over every
commutative ring `R` (`main.tex`, line 121). -/
theorem det_adjMatrix_eq_zero_of_isTrans {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsTournament) (htrans : IsTrans V D.Adj)
    (hn : 1 ≤ Fintype.card V) : (D.adjMatrix R).det = 0 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v, hv⟩ := (hD.isTrans_iff_isAcyclic.mp htrans).exists_isSink
  exact det_adjMatrix_eq_zero_of_outDegree_eq_zero (Digraph.isSink_iff_outDegree_eq_zero.mp hv)

/-- Any transitive tournament matrix of order `n ≥ 1` is singular over every commutative ring `R`
with `2 ≠ 0` (`main.tex`, line 121). -/
theorem IsTournamentMatrix.det_eq_zero_of_isTrans {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (htrans : IsTrans V (matrixToDigraph M).Adj) (hn : 1 ≤ Fintype.card V) : M.det = 0 := by
  rw [← hM.adjMatrix_toDigraph]
  exact det_adjMatrix_eq_zero_of_isTrans (hM.isTournament_toDigraph h2) htrans hn

/-- Every regular tournament of order `n ≥ 3` has nonsingular adjacency matrix over every
characteristic-`0` commutative ring `R` (`main.tex`, line 121). -/
theorem IsRegularTournament.det_adjMatrix_ne_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CharZero R] {D : Digraph V} (hreg : IsRegularTournament D)
    (hn : 3 ≤ Fintype.card V) : (D.adjMatrix R).det ≠ 0 := by
  intro hsing
  have hsing_z : (D.adjMatrix ℤ).det = 0 := (det_adjMatrix_map_eq_zero_iff D).mp hsing
  have hT := hreg.isTournament
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hodd := hreg.odd_card
  have heq := (four_mul_threeCycleCount_eq_iff_isRegularTournament hT hodd).mpr hreg
  have hle := four_mul_threeCycleCount_le_of_det_eq_zero hT hsing_z
  have h1 := six_mul_choose_three (Fintype.card V + 1)
  have h2 := six_mul_choose_three (Fintype.card V)
  have hn_z : (3 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hn
  have hcmp : ((Fintype.card V).choose 3 : ℤ) < ((Fintype.card V + 1).choose 3 : ℤ) := by
    push_cast at h1 h2; nlinarith
  omega

/-- Every regular tournament matrix of order `n ≥ 3` is nonsingular over every characteristic-`0`
commutative ring `R` (`main.tex`, line 121). -/
theorem IsTournamentMatrix.det_ne_zero_of_isRegularTournament {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (hreg : IsRegularTournament (matrixToDigraph M)) (hn : 3 ≤ Fintype.card V) : M.det ≠ 0 := by
  rw [← hM.adjMatrix_toDigraph]
  exact hreg.det_adjMatrix_ne_zero hn

/-- Every almost regular tournament of order `n ≥ 3` has nonsingular adjacency matrix over every
characteristic-`0` commutative ring `R` (`main.tex`, line 121). -/
theorem IsAlmostRegularTournament.det_adjMatrix_ne_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CharZero R] {D : Digraph V} (halm : IsAlmostRegularTournament D)
    (hn : 3 ≤ Fintype.card V) : (D.adjMatrix R).det ≠ 0 := by
  intro hsing
  have hsing_z : (D.adjMatrix ℤ).det = 0 := (det_adjMatrix_map_eq_zero_iff D).mp hsing
  have hT := halm.isTournament
  obtain ⟨m, hm⟩ := halm.even_card
  have hm' : Fintype.card V = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have heq := (threeCycleCount_eq_iff_isAlmostRegularTournament hT ⟨m, hm⟩).mpr halm
  rw [hm', Nat.mul_div_right _ (by decide : 0 < 2)] at heq
  have hle := four_mul_threeCycleCount_le_of_det_eq_zero hT hsing_z
  rw [heq, hm'] at hle
  have h1 := six_mul_choose_three (m + 1)
  have h2 := six_mul_choose_three (2 * m)
  have hm2_z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
  have hle_z : (8 : ℤ) * ((m + 1).choose 3 : ℤ) ≤ ((2 * m).choose 3 : ℤ) := by
    exact_mod_cast (by omega : 8 * (m + 1).choose 3 ≤ (2 * m).choose 3)
  push_cast at h1 h2
  have hpos : (0 : ℤ) < 12 * (m : ℤ) * ((m : ℤ) - 1) :=
    mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  nlinarith

/-- Every almost regular tournament matrix of order `n ≥ 3` is nonsingular over every
characteristic-`0` commutative ring `R` (`main.tex`, line 121). -/
theorem IsTournamentMatrix.det_ne_zero_of_isAlmostRegularTournament {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (halm : IsAlmostRegularTournament (matrixToDigraph M)) (hn : 3 ≤ Fintype.card V) :
    M.det ≠ 0 := by
  rw [← hM.adjMatrix_toDigraph]
  exact halm.det_adjMatrix_ne_zero hn

end Papers.arxiv_2210_12371
