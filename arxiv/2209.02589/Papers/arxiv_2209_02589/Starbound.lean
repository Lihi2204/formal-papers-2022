module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.Lasserre
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Starbound Inequalities and Common-Neighbor Bounds (`arXiv:2209.02589`, Section 3 & Appendix B)

This module proves the monogamy-of-entanglement starbound inequalities for the level-2 Lasserre
SDP relaxation from Section 3 and Appendix B of Robbie King, *An Improved Approximation Algorithm
for Quantum Max-Cut* (`arXiv:2209.02589`):

- Edge-variable bounds `-1 ≤ x_{ij}, y_{ij} ≤ 1` and two-qubit benchmarks (`xVal_singlet`,
  `xVal_orth_singlet`, `xVal_ket01`).
- Lemma `starbound_lemma` (`starbound_xVal`, `starbound_yVal`, Parekh–Thompson Theorem 11) proved
  unconditionally via degree-2 sums of squares.
- Corollary `starbound_corollary` (`starbound_corollary_xVal_part1`,
  `starbound_corollary_xVal_part2`, and `yVal` counterparts, with the `1 - x_{ij}` typo fixed).
- Generalized starbound product inequality with common neighbors (`commonNeighborEvenProd_bounds`,
  `starbound_commonNeighbor_prod_ge`) needed to make the algorithm guarantees hold unconditionally
  on graphs with arbitrary triangles.
-/

public section

open Matrix Complex Finset
open scoped ComplexConjugate

namespace Papers.arxiv_2209_02589

/-! ### Bounds `-1 ≤ x_{ij}, y_{ij} ≤ 1` and Lemma `starbound_lemma` (`main.tex:190-201`) -/

section StarboundCore

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pauliLabel_X_mul_Y :
    PauliLabel.X.matrix * PauliLabel.Y.matrix = I • PauliLabel.Z.matrix := by
  rw [PauliLabel.matrix_X, PauliLabel.matrix_Y, PauliLabel.matrix_Z]
  exact pauliX_mul_pauliY

private theorem pauliLabel_Y_mul_Z :
    PauliLabel.Y.matrix * PauliLabel.Z.matrix = I • PauliLabel.X.matrix := by
  rw [PauliLabel.matrix_Y, PauliLabel.matrix_Z, PauliLabel.matrix_X]
  exact pauliY_mul_pauliZ

private theorem pauliLabel_Z_mul_X :
    PauliLabel.Z.matrix * PauliLabel.X.matrix = I • PauliLabel.Y.matrix := by
  rw [PauliLabel.matrix_Z, PauliLabel.matrix_X, PauliLabel.matrix_Y]
  exact pauliZ_mul_pauliX

private lemma single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A B : ι) :
    dotProduct (Pi.single A (1 : ℝ)) (M *ᵥ Pi.single B (1 : ℝ)) = M A B := by
  simp [dotProduct, mulVec, Pi.single_apply]

/-- Helper: `1 - sX M(I, XX) - sY M(I, YY) - sZ M(I, ZZ) ≥ 0` whenever `sX, sY, sZ ∈ {±1}` satisfy
`sX * sY * sZ = 1`. -/
private theorem signed_edge_sos {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) {sX sY sZ : ℝ}
    (hsX : sX ^ 2 = 1) (hsY : sY ^ 2 = 1) (hsZ : sZ ^ 2 = 1) (hprod : sX * sY * sZ = 1) :
    0 ≤ 1 - sX * M (pauliId V d) (pauliPair i j .X .X hd) -
      sY * M (pauliId V d) (pauliPair i j .Y .Y hd) -
      sZ * M (pauliId V d) (pauliPair i j .Z .Z hd) := by
  let pI := pauliId V d
  let pX := pauliPair i j .X .X hd
  let pY := pauliPair i j .Y .Y hd
  let pZ := pauliPair i j .Z .Z hd
  let v : PauliBasis V d → ℝ :=
    Pi.single pI 1 - sX • Pi.single pX 1 - sY • Pi.single pY 1 - sZ • Pi.single pZ 1
  have hXY : M pX pY = -M pI pZ :=
    hM.alg_neg pX pY pI pZ (pauliPair_toMatrix_mul_same hij .X .Y .Z pauliLabel_X_mul_Y hd)
  have hYZ : M pY pZ = -M pI pX :=
    hM.alg_neg pY pZ pI pX (pauliPair_toMatrix_mul_same hij .Y .Z .X pauliLabel_Y_mul_Z hd)
  have hZX : M pZ pX = -M pI pY :=
    hM.alg_neg pZ pX pI pY (pauliPair_toMatrix_mul_same hij .Z .X .Y pauliLabel_Z_mul_X hd)
  have hYX : M pY pX = -M pI pZ := by rw [hM.symm, hXY]
  have hZY : M pZ pY = -M pI pX := by rw [hM.symm, hYZ]
  have hXZ : M pX pZ = -M pI pY := by rw [hM.symm, hZX]
  have hsXY : sX * sY = sZ := by linear_combination sZ * hprod - sX * sY * hsZ
  have hsYZ : sY * sZ = sX := by linear_combination sX * hprod - sY * sZ * hsX
  have hsZX : sZ * sX = sY := by linear_combination sY * hprod - sZ * sX * hsY
  have hq : 0 ≤ dotProduct v (M *ᵥ v) := hM.quadForm_nonneg v
  have hexp : dotProduct v (M *ᵥ v) =
      4 * (1 - sX * M pI pX - sY * M pI pY - sZ * M pI pZ) := by
    simp only [v, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single,
      hM.diag_one, hM.symm pX pI, hM.symm pY pI, hM.symm pZ pI, hXY, hYZ, hZX, hYX, hZY, hXZ]
    linear_combination hsX + hsY + hsZ - 2 * M pI pZ * hsXY - 2 * M pI pX * hsYZ -
      2 * M pI pY * hsZX
  linarith

theorem xVal_ge_neg_one {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) : -1 ≤ xVal hd M i j := by
  have h := signed_edge_sos hd hM hij (sX := 1) (sY := 1) (sZ := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith [one_add_xVal hd M i j]

theorem xVal_le_one {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i j : V) :
    xVal hd M i j ≤ 1 := by
  have hx := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .X .X hd))
  have hy := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .Y .Y hd))
  have hz := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .Z .Z hd))
  linarith [one_add_xVal hd M i j]

theorem yVal_ge_neg_one {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) : -1 ≤ yVal hd M i j := by
  have h := signed_edge_sos hd hM hij (sX := -1) (sY := 1) (sZ := -1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith [one_add_yVal hd M i j]

theorem yVal_le_one {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i j : V) :
    yVal hd M i j ≤ 1 := by
  have hx := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .X .X hd))
  have hy := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .Y .Y hd))
  have hz := abs_le.mp (hM.abs_apply_le_one (pauliId V d) (pauliPair i j .Z .Z hd))
  linarith [one_add_yVal hd M i j]

/-- For distinct `i, j, k` and non-identity Paulis with `a * b = i c`, `(a_i a_j)(b_i b_k)` is
not Hermitian. -/
private theorem pauliPair_star_cross_not_herm {d : ℕ} (hd : 2 ≤ d) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : PauliLabel} (hab : a.matrix * b.matrix = I • c.matrix) :
    ¬ ((pauliPair i j a a hd).1.toMatrixᴴ * (pauliPair i k b b hd).1.toMatrix).IsHermitian := by
  have hprod : (pauliPair i j a a hd).1.toMatrixᴴ * (pauliPair i k b b hd).1.toMatrix =
      I • (singleQubitOp i c.matrix * singleQubitOp j a.matrix * singleQubitOp k b.matrix) := by
    rw [(pauliPair i j a a hd).1.toMatrix_isHermitian.eq, pauliPair_toMatrix hij,
      pauliPair_toMatrix hik, twoQubitOp_eq_mul, twoQubitOp_eq_mul]
    calc
      singleQubitOp i a.matrix * singleQubitOp j a.matrix *
          (singleQubitOp i b.matrix * singleQubitOp k b.matrix) =
          (singleQubitOp i a.matrix * singleQubitOp i b.matrix) *
          singleQubitOp j a.matrix * singleQubitOp k b.matrix := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j a.matrix), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc, ← mul_assoc]
      _ = singleQubitOp i (I • c.matrix) * singleQubitOp j a.matrix * singleQubitOp k b.matrix := by
        rw [singleQubitOp_mul_same, hab]
      _ = I • (singleQubitOp i c.matrix * singleQubitOp j a.matrix * singleQubitOp k b.matrix) := by
        rw [singleQubitOp_smul, Matrix.smul_mul, Matrix.smul_mul]
  let Q : PauliString V :=
    Function.update (Function.update (Function.update (fun _ ↦ .I) i c) j a) k b
  have hQ : Q.toMatrix =
      singleQubitOp i c.matrix * singleQubitOp j a.matrix * singleQubitOp k b.matrix := by
    rw [PauliString.toMatrix_eq_kronFamily, singleQubitOp_eq_kronFamily,
      singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily, kronFamily_mul, kronFamily_mul]
    congr 1
    funext q
    by_cases hqk : q = k
    · subst hqk
      simp [Q, Function.update_of_ne hik.symm, Function.update_of_ne hjk.symm]
    · by_cases hqj : q = j
      · subst hqj
        simp [Q, Function.update_of_ne hij.symm, Function.update_of_ne hjk]
      · by_cases hqi : q = i
        · subst hqi
          simp [Q, Function.update_of_ne hij, Function.update_of_ne hik]
        · simp [Q, Function.update_of_ne hqk, Function.update_of_ne hqj, Function.update_of_ne hqi,
            PauliLabel.matrix_I]
  intro hh
  have hEq : (I • Q.toMatrix)ᴴ = I • Q.toMatrix := by
    simpa [hprod, hQ] using hh.eq
  rw [Matrix.conjTranspose_smul, Complex.star_def, conj_I, Q.toMatrix_isHermitian.eq] at hEq
  have hmul : ((-I) • Q.toMatrix) * Q.toMatrix = (I • Q.toMatrix) * Q.toMatrix :=
    congrArg (· * Q.toMatrix) hEq
  rw [Matrix.smul_mul, Matrix.smul_mul, Q.toMatrix_mul_self] at hmul
  have h00 := congrFun (congrFun hmul (fun _ ↦ 0)) (fun _ ↦ 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- Unified degree-2 SOS starbound proof for both QMC (`s = (1, 1, 1)`) and EPR
(`s = (-1, 1, -1)`). -/
private theorem starbound_signed {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (i : V) (S : Finset V) (hi : i ∉ S) {sX sY sZ : ℝ}
    (hsX : sX ^ 2 = 1) (hsY : sY ^ 2 = 1) (hsZ : sZ ^ 2 = 1) (hprod : sX * sY * sZ = 1) :
    -(1 / 2 : ℝ) * ((S.card : ℝ) +
      ∑ j ∈ S, (sX * M (pauliId V d) (pauliPair i j .X .X hd) +
        sY * M (pauliId V d) (pauliPair i j .Y .Y hd) +
        sZ * M (pauliId V d) (pauliPair i j .Z .Z hd))) ≤ 1 := by
  let pI := pauliId V d
  let pX (j : V) := pauliPair i j .X .X hd
  let pY (j : V) := pauliPair i j .Y .Y hd
  let pZ (j : V) := pauliPair i j .Z .Z hd
  let uJ (j : V) : PauliBasis V d → ℝ :=
    sX • Pi.single (pX j) 1 + sY • Pi.single (pY j) 1 + sZ • Pi.single (pZ j) 1
  let u : PauliBasis V d → ℝ := ∑ j ∈ S, uJ j
  let t : ℝ := ∑ j ∈ S, (sX * M pI (pX j) + sY * M pI (pY j) + sZ * M pI (pZ j))
  let c : ℝ := (S.card : ℝ) + 2
  let w : PauliBasis V d → ℝ := c • Pi.single pI 1 + u
  have hsXY : sX * sY = sZ := by linear_combination sZ * hprod - sX * sY * hsZ
  have hsYZ : sY * sZ = sX := by linear_combination sX * hprod - sY * sZ * hsX
  have hsZX : sZ * sX = sY := by linear_combination sY * hprod - sZ * sX * hsY
  have hMuI : dotProduct (Pi.single pI (1 : ℝ)) (M *ᵥ u) = t := by
    simp only [u, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uJ, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      single_dotProduct_mulVec_single]
  have hIuM : dotProduct u (M *ᵥ Pi.single pI (1 : ℝ)) = t := by
    simp only [u, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uJ, add_dotProduct, smul_dotProduct, smul_eq_mul,
      single_dotProduct_mulVec_single, hM.symm _ pI]
  have hdiag (j : V) (hj : j ∈ S) :
      dotProduct (uJ j) (M *ᵥ uJ j) =
        3 - 2 * (sX * M pI (pX j) + sY * M pI (pY j) + sZ * M pI (pZ j)) := by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hXY : M (pX j) (pY j) = -M pI (pZ j) :=
      hM.alg_neg _ _ _ _ (pauliPair_toMatrix_mul_same hij .X .Y .Z pauliLabel_X_mul_Y hd)
    have hYZ : M (pY j) (pZ j) = -M pI (pX j) :=
      hM.alg_neg _ _ _ _ (pauliPair_toMatrix_mul_same hij .Y .Z .X pauliLabel_Y_mul_Z hd)
    have hZX : M (pZ j) (pX j) = -M pI (pY j) :=
      hM.alg_neg _ _ _ _ (pauliPair_toMatrix_mul_same hij .Z .X .Y pauliLabel_Z_mul_X hd)
    have hYX : M (pY j) (pX j) = -M pI (pZ j) := by rw [hM.symm, hXY]
    have hZY : M (pZ j) (pY j) = -M pI (pX j) := by rw [hM.symm, hYZ]
    have hXZ : M (pX j) (pZ j) = -M pI (pY j) := by rw [hM.symm, hZX]
    simp only [uJ, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single,
      hM.diag_one, hXY, hYZ, hZX, hYX, hZY, hXZ]
    linear_combination hsX + hsY + hsZ - 2 * M pI (pZ j) * hsXY - 2 * M pI (pX j) * hsYZ -
      2 * M pI (pY j) * hsZX
  have hoff (j k : V) (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
      dotProduct (uJ j) (M *ᵥ uJ k) ≤ 1 := by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
    have hsame (l : PauliLabel) :
        M (pauliPair i j l l hd) (pauliPair i k l l hd) = M pI (pauliPair j k l l hd) := by
      apply hM.alg_eq
      rw [(pauliPair i j l l hd).1.toMatrix_isHermitian.eq, pauliId_toMatrix, conjTranspose_one,
        one_mul, pauliPair_toMatrix hij, pauliPair_toMatrix hik, pauliPair_toMatrix hjk,
        twoQubitOp_eq_mul, twoQubitOp_eq_mul, twoQubitOp_eq_mul]
      calc
        singleQubitOp i l.matrix * singleQubitOp j l.matrix *
            (singleQubitOp i l.matrix * singleQubitOp k l.matrix) =
            (singleQubitOp i l.matrix * singleQubitOp i l.matrix) *
            (singleQubitOp j l.matrix * singleQubitOp k l.matrix) := by
          rw [mul_assoc, ← mul_assoc (singleQubitOp j l.matrix), singleQubitOp_comm hij.symm,
            mul_assoc, ← mul_assoc]
        _ = singleQubitOp j l.matrix * singleQubitOp k l.matrix := by
          rw [singleQubitOp_mul_same, l.matrix_mul_self, singleQubitOp_one, one_mul]
    have hXY : M (pX j) (pY k) = 0 :=
      hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hij hik hjk pauliLabel_X_mul_Y)
    have hYZ : M (pY j) (pZ k) = 0 :=
      hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hij hik hjk pauliLabel_Y_mul_Z)
    have hZX : M (pZ j) (pX k) = 0 :=
      hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hij hik hjk pauliLabel_Z_mul_X)
    have hYX : M (pY j) (pX k) = 0 := by
      rw [hM.symm]
      exact hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hik hij hjk.symm pauliLabel_X_mul_Y)
    have hZY : M (pZ j) (pY k) = 0 := by
      rw [hM.symm]
      exact hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hik hij hjk.symm pauliLabel_Y_mul_Z)
    have hXZ : M (pX j) (pZ k) = 0 := by
      rw [hM.symm]
      exact hM.not_herm _ _ (pauliPair_star_cross_not_herm hd hik hij hjk.symm pauliLabel_Z_mul_X)
    have hstep : dotProduct (uJ j) (M *ᵥ uJ k) =
        M pI (pauliPair j k .X .X hd) + M pI (pauliPair j k .Y .Y hd) +
          M pI (pauliPair j k .Z .Z hd) := by
      simp only [uJ, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single,
        hXY, hYZ, hZX, hYX, hZY, hXZ, mul_zero, add_zero, zero_add]
      have hXX := hsame .X
      have hYY := hsame .Y
      have hZZ := hsame .Z
      dsimp only [pX, pY, pZ]
      rw [hXX, hYY, hZZ]
      linear_combination M pI (pauliPair j k .X .X hd) * hsX +
        M pI (pauliPair j k .Y .Y hd) * hsY + M pI (pauliPair j k .Z .Z hd) * hsZ
    rw [hstep]
    linarith [xVal_ge_neg_one hd hM hjk, one_add_xVal hd M j k]
  have huMu : dotProduct u (M *ᵥ u) ≤ (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * t := by
    have hexp : dotProduct u (M *ᵥ u) = ∑ j ∈ S, ∑ k ∈ S, dotProduct (uJ j) (M *ᵥ uJ k) := by
      simp only [u, mulVec_sum, dotProduct_sum, sum_dotProduct]
      rw [Finset.sum_comm]
    rw [hexp]
    have hsplit : ∀ j ∈ S,
        ∑ k ∈ S, dotProduct (uJ j) (M *ᵥ uJ k) ≤
          (3 - 2 * (sX * M pI (pX j) + sY * M pI (pY j) + sZ * M pI (pZ j))) +
            ((S.card : ℝ) - 1) := by
      intro j hj
      rw [← Finset.add_sum_erase _ _ hj, hdiag j hj]
      have hrest : ∑ k ∈ S.erase j, dotProduct (uJ j) (M *ᵥ uJ k) ≤ ∑ _k ∈ S.erase j, (1 : ℝ) :=
        Finset.sum_le_sum fun k hk ↦
          hoff j k hj (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
      have hcard : (∑ _k ∈ S.erase j, (1 : ℝ)) = (S.card : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hj,
          Nat.cast_sub (Finset.one_le_card.mpr ⟨j, hj⟩), Nat.cast_one]
      linarith
    have hsum := Finset.sum_le_sum hsplit
    have hrhs : ∑ j ∈ S,
        ((3 - 2 * (sX * M pI (pX j) + sY * M pI (pY j) + sZ * M pI (pZ j))) +
          ((S.card : ℝ) - 1)) =
        (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * t := by
      dsimp only [t]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    linarith
  have hw : 0 ≤ dotProduct w (M *ᵥ w) := hM.quadForm_nonneg w
  have hw_exp : dotProduct w (M *ᵥ w) = c ^ 2 + 2 * c * t + dotProduct u (M *ᵥ u) := by
    simp only [w, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single,
      hM.diag_one, hMuI, hIuM]
    ring
  have hcomb : 0 ≤ 2 * ((S.card : ℝ) + 1) * ((S.card : ℝ) + 2 + t) := by
    have : 2 * ((S.card : ℝ) + 1) * ((S.card : ℝ) + 2 + t) =
        c ^ 2 + 2 * c * t + ((S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * t) := by
      dsimp only [c]; ring
    linarith
  have hpos : 0 < 2 * ((S.card : ℝ) + 1) := by positivity
  have hnonneg : 0 ≤ (S.card : ℝ) + 2 + t := by nlinarith
  dsimp only [t] at hnonneg
  linarith

/-- **Lemma `starbound_lemma` (`main.tex:199-201`, Parekh–Thompson Theorem 11, QMC)**:
for any vertex `i` and any finite set `S` not containing `i`, `∑_{j ∈ S} x_{ij} ≤ 1`. -/
theorem starbound_xVal {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (i : V) (S : Finset V) (hi : i ∉ S) :
    ∑ j ∈ S, xVal hd M i j ≤ 1 := by
  have h := starbound_signed hd hM i S hi (sX := 1) (sY := 1) (sZ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hterm : ∀ j : V, xVal hd M i j =
      -(1 / 2 : ℝ) * (1 + (1 * M (pauliId V d) (pauliPair i j .X .X hd) +
        1 * M (pauliId V d) (pauliPair i j .Y .Y hd) +
        1 * M (pauliId V d) (pauliPair i j .Z .Z hd))) := fun j ↦ by
    linarith [one_add_xVal hd M i j]
  have hsum : ∑ j ∈ S, xVal hd M i j =
      -(1 / 2 : ℝ) * ((S.card : ℝ) + ∑ j ∈ S, (1 * M (pauliId V d) (pauliPair i j .X .X hd) +
        1 * M (pauliId V d) (pauliPair i j .Y .Y hd) +
        1 * M (pauliId V d) (pauliPair i j .Z .Z hd))) := by
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  linarith

/-- **Lemma `starbound_lemma` (`main.tex:199-201`, Parekh–Thompson Theorem 11, EPR)**:
for any vertex `i` and any finite set `S` not containing `i`, `∑_{j ∈ S} y_{ij} ≤ 1`. -/
theorem starbound_yVal {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (i : V) (S : Finset V) (hi : i ∉ S) :
    ∑ j ∈ S, yVal hd M i j ≤ 1 := by
  have h := starbound_signed hd hM i S hi (sX := -1) (sY := 1) (sZ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hterm : ∀ j : V, yVal hd M i j =
      -(1 / 2 : ℝ) * (1 + ((-1) * M (pauliId V d) (pauliPair i j .X .X hd) +
        1 * M (pauliId V d) (pauliPair i j .Y .Y hd) +
        (-1) * M (pauliId V d) (pauliPair i j .Z .Z hd))) := fun j ↦ by
    linarith [one_add_yVal hd M i j]
  have hsum : ∑ j ∈ S, yVal hd M i j =
      -(1 / 2 : ℝ) * ((S.card : ℝ) + ∑ j ∈ S, ((-1) * M (pauliId V d) (pauliPair i j .X .X hd) +
        1 * M (pauliId V d) (pauliPair i j .Y .Y hd) +
        (-1) * M (pauliId V d) (pauliPair i j .Z .Z hd))) := by
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  linarith

end StarboundCore

/-! ### Benchmark values of `x_{ij}` on two-qubit states (`main.tex:191-194`) -/

section TwoQubitBenchmarks

private def finTwoArrowEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

private theorem sum_finTwoArrow {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ x : Fin 2 → Fin 2, f x = ∑ p : Fin 2 × Fin 2, f ![p.1, p.2] :=
  Fintype.sum_equiv finTwoArrowEquiv _ _ fun x ↦ by
    congr 1; ext i; fin_cases i <;> rfl

/-- Benchmark (`main.tex:191`): the singlet state has `x_{01} = 1`. -/
theorem xVal_singlet :
    xVal (V := Fin 2) (le_refl 2)
      (densityMatrixMoment 2 (Cslib.Quantum.pureState
        (WithLp.toLp 2 fun x : Fin 2 → Fin 2 ↦ singletKet.ofLp (x 0, x 1)))) 0 1 = 1 := by
  let ψ : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    WithLp.toLp 2 fun x : Fin 2 → Fin 2 ↦ singletKet.ofLp (x 0, x 1)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_finTwoArrow]
      have hcard : ∑ p : Fin 2 × Fin 2, ‖ψ ![p.1, p.2]‖ ^ 2 =
          ∑ p : Fin 2 × Fin 2, ‖singletKet p‖ ^ 2 := rfl
      rw [hcard, ← EuclideanSpace.norm_sq_eq, norm_singletKet, one_pow]
    nlinarith [norm_nonneg ψ]
  have h1 := one_add_xVal_densityMatrixMoment (le_refl 2)
    (Cslib.Quantum.isDensityMatrix_pureState hψ) (show (0 : Fin 2) ≠ 1 by decide)
  rw [← stateEnergy_eq_trace_pureState] at h1
  have he : stateEnergy (qmcTerm (0 : Fin 2) 1) ψ = 2 := by
    have hsum : star ψ.ofLp ⬝ᵥ (qmcTerm (0 : Fin 2) 1 *ᵥ ψ.ofLp) = 2 := by
      rw [dotProduct, sum_finTwoArrow]
      have hmv (a b : Fin 2) : (qmcTerm (0 : Fin 2) 1 *ᵥ ψ.ofLp) ![a, b] =
          ∑ p : Fin 2 × Fin 2, qmcTerm (0 : Fin 2) 1 ![a, b] ![p.1, p.2] * ψ.ofLp ![p.1, p.2] := by
        rw [mulVec, dotProduct, sum_finTwoArrow]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hmv]
      simp [qmcTerm_eq_pauli_comb, twoQubitOp_eq_mul, singleQubitOp_eq_kronFamily,
        kronFamily_mul, kronFamily_apply, Fin.prod_univ_two, pauliX_apply, pauliY_apply,
        pauliZ_apply, ψ, singletKet_apply]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linear_combination 4 * hsq
    rw [stateEnergy_eq_re, hsum]
    norm_num
  linarith

/-- Benchmark (`main.tex:192`): any unit state orthogonal to the singlet has `x_{01} = -1`. -/
theorem xVal_orth_singlet {ψ : EuclideanSpace ℂ (Fin 2 → Fin 2)} (hψ : ‖ψ‖ = 1)
    (horth : (∑ x : Fin 2 → Fin 2, star (singletKet.ofLp (x 0, x 1)) * ψ.ofLp x) = 0) :
    xVal (V := Fin 2) (le_refl 2)
      (densityMatrixMoment 2 (Cslib.Quantum.pureState ψ)) 0 1 = -1 := by
  have h1 := one_add_xVal_densityMatrixMoment (le_refl 2)
    (Cslib.Quantum.isDensityMatrix_pureState hψ) (show (0 : Fin 2) ≠ 1 by decide)
  rw [← stateEnergy_eq_trace_pureState] at h1
  have hrel : ψ.ofLp ![0, 1] = ψ.ofLp ![1, 0] := by
    have hsum : ∑ x : Fin 2 → Fin 2, star (singletKet.ofLp (x 0, x 1)) * ψ.ofLp x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp ![0, 1] - ψ.ofLp ![1, 0]) := by
      rw [sum_finTwoArrow]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, singletKet_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num [Complex.star_def]
      ring
    rw [hsum] at horth
    have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hpos))
    have hsub : ψ.ofLp ![0, 1] - ψ.ofLp ![1, 0] = 0 := (mul_eq_zero.mp horth).resolve_left hne
    exact sub_eq_zero.mp hsub
  have he : stateEnergy (qmcTerm (0 : Fin 2) 1) ψ = 0 := by
    have hsum : star ψ.ofLp ⬝ᵥ (qmcTerm (0 : Fin 2) 1 *ᵥ ψ.ofLp) = 0 := by
      rw [dotProduct, sum_finTwoArrow]
      have hmv (a b : Fin 2) : (qmcTerm (0 : Fin 2) 1 *ᵥ ψ.ofLp) ![a, b] =
          ∑ p : Fin 2 × Fin 2, qmcTerm (0 : Fin 2) 1 ![a, b] ![p.1, p.2] * ψ.ofLp ![p.1, p.2] := by
        rw [mulVec, dotProduct, sum_finTwoArrow]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hmv]
      simp [qmcTerm_eq_pauli_comb, twoQubitOp_eq_mul, singleQubitOp_eq_kronFamily,
        kronFamily_mul, kronFamily_apply, Fin.prod_univ_two, pauliX_apply, pauliY_apply,
        pauliZ_apply, hrel]
      ring
    rw [stateEnergy_eq_re, hsum]
    norm_num
  linarith

/-- Benchmark (`main.tex:193`): the product state `|01⟩` has `x_{01} = 0`. -/
theorem xVal_ket01 :
    xVal (V := Fin 2) (le_refl 2)
      (densityMatrixMoment 2 (Cslib.Quantum.pureState
        (productKet ![Cslib.Quantum.ket (0 : Fin 2), Cslib.Quantum.ket (1 : Fin 2)]))) 0 1 = 0 := by
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![Cslib.Quantum.ket (0 : Fin 2), Cslib.Quantum.ket (1 : Fin 2)]
  have hv : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    fin_cases k <;> simp [v, Cslib.Quantum.norm_ket]
  have hnorm : ‖productKet v‖ = 1 := by
    rw [norm_productKet]
    simp [hv]
  have h1 := one_add_xVal_densityMatrixMoment (le_refl 2)
    (Cslib.Quantum.isDensityMatrix_pureState hnorm) (show (0 : Fin 2) ≠ 1 by decide)
  rw [← stateEnergy_eq_trace_pureState,
    stateEnergy_qmcTerm_productKet hv (show (0 : Fin 2) ≠ 1 by decide)] at h1
  have hb0 : blochVec (v 0) = ![0, 0, 1] := by
    ext a
    fin_cases a
    · simp [v, blochVec_zero, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliX_apply,
        mulVec, dotProduct, Fin.sum_univ_two]
    · simp [v, blochVec_one, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliY_apply,
        mulVec, dotProduct, Fin.sum_univ_two]
    · simp [v, blochVec_two, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliZ_apply,
        mulVec, dotProduct]
  have hb1 : blochVec (v 1) = ![0, 0, -1] := by
    ext a
    fin_cases a
    · simp [v, blochVec_zero, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliX_apply,
        mulVec, dotProduct, Fin.sum_univ_two]
    · simp [v, blochVec_one, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliY_apply,
        mulVec, dotProduct, Fin.sum_univ_two]
    · simp [v, blochVec_two, stateEnergy_eq_re, Cslib.Quantum.ket_apply, pauliZ_apply,
        mulVec, dotProduct]
  rw [hb0, hb1] at h1
  norm_num [dotProduct, Fin.sum_univ_three] at h1
  linarith

end TwoQubitBenchmarks

/-! ### Corollary `starbound_corollary` (`main.tex:207-214, 798-803`) & Common-Neighbor Bound -/

section StarboundProducts

/-- Algebraic core of Corollary `starbound_corollary`: if `0 ≤ f k ≤ 1` on `S`, then
`1 - (∑ k ∈ S, f k)^2 ≤ ∏ k ∈ S, (1 - (f k)^2)`. -/
theorem one_sub_sq_sum_le_prod_one_sub_sq {α : Type*} (S : Finset α)
    (f : α → ℝ) (h0 : ∀ k ∈ S, 0 ≤ f k) (h1 : ∀ k ∈ S, f k ≤ 1) :
    1 - (∑ k ∈ S, f k) ^ 2 ≤ ∏ k ∈ S, (1 - (f k) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h1a : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have h0s : ∀ k ∈ s, 0 ≤ f k := fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk)
    have h1s : ∀ k ∈ s, f k ≤ 1 := fun k hk ↦ h1 k (Finset.mem_insert_of_mem hk)
    have hA0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg h0s
    have hfac0 : 0 ≤ 1 - (f a) ^ 2 := by nlinarith
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih h0s h1s
    have hmul : (1 - (f a) ^ 2) * (1 - (∑ k ∈ s, f k) ^ 2) ≤
        (1 - (f a) ^ 2) * ∏ k ∈ s, (1 - (f k) ^ 2) :=
      mul_le_mul_of_nonneg_left hih hfac0
    have halg : 1 - (f a + ∑ k ∈ s, f k) ^ 2 ≤ (1 - (f a) ^ 2) * (1 - (∑ k ∈ s, f k) ^ 2) := by
      have : (1 - (f a) ^ 2) * (1 - (∑ k ∈ s, f k) ^ 2) - (1 - (f a + ∑ k ∈ s, f k) ^ 2) =
          f a * (∑ k ∈ s, f k) * (2 + f a * ∑ k ∈ s, f k) := by ring
      nlinarith [mul_nonneg h0a hA0]
    linarith

/-- Square-root product lower bound: if `0 ≤ f k ≤ 1` on `S` and `∑ k ∈ S, f k ≤ B`,
then `√(1 - B^2) ≤ ∏ k ∈ S, √(1 - (f k)^2)`. -/
theorem sqrt_one_sub_sq_le_prod_sqrt {α : Type*} (S : Finset α)
    (f : α → ℝ) (B : ℝ) (h0 : ∀ k ∈ S, 0 ≤ f k) (h1 : ∀ k ∈ S, f k ≤ 1)
    (hsum : ∑ k ∈ S, f k ≤ B) :
    Real.sqrt (1 - B ^ 2) ≤ ∏ k ∈ S, Real.sqrt (1 - (f k) ^ 2) := by
  have hprod_nonneg : 0 ≤ ∏ k ∈ S, Real.sqrt (1 - (f k) ^ 2) :=
    Finset.prod_nonneg fun k _ ↦ Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨hprod_nonneg, ?_⟩
  rw [← Finset.prod_pow]
  have hsq : ∏ k ∈ S, Real.sqrt (1 - (f k) ^ 2) ^ 2 = ∏ k ∈ S, (1 - (f k) ^ 2) :=
    Finset.prod_congr rfl fun k hk ↦ Real.sq_sqrt (by nlinarith [h0 k hk, h1 k hk])
  rw [hsq]
  have hA0 : 0 ≤ ∑ k ∈ S, f k := Finset.sum_nonneg h0
  have hsq_le : (∑ k ∈ S, f k) ^ 2 ≤ B ^ 2 := by nlinarith
  linarith [one_sub_sq_sum_le_prod_one_sub_sq S f h0 h1]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Corollary `starbound_corollary`, Part (1) (`main.tex:210`, QMC)**. -/
theorem starbound_corollary_xVal_part1 {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.sqrt (1 - β ^ 2) ≤
      ∏ k ∈ (G.neighborFinset i).filter (fun k ↦ 0 ≤ xVal hd M i k),
        Real.sqrt (1 - β ^ 2 * (xVal hd M i k) ^ 2) := by
  let S := (G.neighborFinset i).filter (fun k ↦ 0 ≤ xVal hd M i k)
  have hi : i ∉ S := fun h ↦
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_filter.mp h).1)
  have h0 : ∀ k ∈ S, 0 ≤ β * xVal hd M i k := fun k hk ↦
    mul_nonneg hβ0 (Finset.mem_filter.mp hk).2
  have h1 : ∀ k ∈ S, β * xVal hd M i k ≤ 1 := fun k hk ↦ by
    have hxk0 : 0 ≤ xVal hd M i k := (Finset.mem_filter.mp hk).2
    have hxk1 : xVal hd M i k ≤ 1 := xVal_le_one hd hM i k
    nlinarith
  have hsum : ∑ k ∈ S, β * xVal hd M i k ≤ β := by
    rw [← Finset.mul_sum]
    nlinarith [starbound_xVal hd hM i S hi]
  simpa [mul_pow] using sqrt_one_sub_sq_le_prod_sqrt S (fun k ↦ β * xVal hd M i k) β h0 h1 hsum

/-- **Corollary `starbound_corollary`, Part (1) (`main.tex:210`, EPR)**. -/
theorem starbound_corollary_yVal_part1 {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.sqrt (1 - β ^ 2) ≤
      ∏ k ∈ (G.neighborFinset i).filter (fun k ↦ 0 ≤ yVal hd M i k),
        Real.sqrt (1 - β ^ 2 * (yVal hd M i k) ^ 2) := by
  let S := (G.neighborFinset i).filter (fun k ↦ 0 ≤ yVal hd M i k)
  have hi : i ∉ S := fun h ↦
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_filter.mp h).1)
  have h0 : ∀ k ∈ S, 0 ≤ β * yVal hd M i k := fun k hk ↦
    mul_nonneg hβ0 (Finset.mem_filter.mp hk).2
  have h1 : ∀ k ∈ S, β * yVal hd M i k ≤ 1 := fun k hk ↦ by
    have hyk0 : 0 ≤ yVal hd M i k := (Finset.mem_filter.mp hk).2
    have hyk1 : yVal hd M i k ≤ 1 := yVal_le_one hd hM i k
    nlinarith
  have hsum : ∑ k ∈ S, β * yVal hd M i k ≤ β := by
    rw [← Finset.mul_sum]
    nlinarith [starbound_yVal hd hM i S hi]
  simpa [mul_pow] using sqrt_one_sub_sq_le_prod_sqrt S (fun k ↦ β * yVal hd M i k) β h0 h1 hsum

/-- **Corollary `starbound_corollary`, Part (2) (`main.tex:211`, `main.tex:802`, QMC)**,
with the `1 - x_{ij}` typo fixed (`main.tex:211` wrote `1 - y_{ij}`). -/
theorem starbound_corollary_xVal_part2 {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hij : i ≠ j)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.sqrt (1 - β ^ 2 * (1 - xVal hd M i j) ^ 2) ≤
      ∏ k ∈ ((G.neighborFinset i).erase j).filter (fun k ↦ 0 ≤ xVal hd M i k),
        Real.sqrt (1 - β ^ 2 * (xVal hd M i k) ^ 2) := by
  let S := ((G.neighborFinset i).erase j).filter (fun k ↦ 0 ≤ xVal hd M i k)
  have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hiS : i ∉ insert j S := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | hS
    · exact hij rfl
    · exact G.loopless.irrefl i
        ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).2)
  have hsumX : ∑ k ∈ S, xVal hd M i k ≤ 1 - xVal hd M i j := by
    have h := starbound_xVal hd hM i (insert j S) hiS
    rw [Finset.sum_insert hjS] at h
    linarith
  have h0 : ∀ k ∈ S, 0 ≤ β * xVal hd M i k := fun k hk ↦
    mul_nonneg hβ0 (Finset.mem_filter.mp hk).2
  have h1 : ∀ k ∈ S, β * xVal hd M i k ≤ 1 := fun k hk ↦ by
    have hxk0 : 0 ≤ xVal hd M i k := (Finset.mem_filter.mp hk).2
    have hxk1 : xVal hd M i k ≤ 1 := xVal_le_one hd hM i k
    nlinarith
  have hsum : ∑ k ∈ S, β * xVal hd M i k ≤ β * (1 - xVal hd M i j) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsumX hβ0
  simpa [mul_pow] using
    sqrt_one_sub_sq_le_prod_sqrt S (fun k ↦ β * xVal hd M i k) (β * (1 - xVal hd M i j)) h0 h1 hsum

/-- **Corollary `starbound_corollary`, Part (2) (`main.tex:211`, EPR)**. -/
theorem starbound_corollary_yVal_part2 {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hij : i ≠ j)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.sqrt (1 - β ^ 2 * (1 - yVal hd M i j) ^ 2) ≤
      ∏ k ∈ ((G.neighborFinset i).erase j).filter (fun k ↦ 0 ≤ yVal hd M i k),
        Real.sqrt (1 - β ^ 2 * (yVal hd M i k) ^ 2) := by
  let S := ((G.neighborFinset i).erase j).filter (fun k ↦ 0 ≤ yVal hd M i k)
  have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hiS : i ∉ insert j S := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | hS
    · exact hij rfl
    · exact G.loopless.irrefl i
        ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).2)
  have hsumY : ∑ k ∈ S, yVal hd M i k ≤ 1 - yVal hd M i j := by
    have h := starbound_yVal hd hM i (insert j S) hiS
    rw [Finset.sum_insert hjS] at h
    linarith
  have h0 : ∀ k ∈ S, 0 ≤ β * yVal hd M i k := fun k hk ↦
    mul_nonneg hβ0 (Finset.mem_filter.mp hk).2
  have h1 : ∀ k ∈ S, β * yVal hd M i k ≤ 1 := fun k hk ↦ by
    have hyk0 : 0 ≤ yVal hd M i k := (Finset.mem_filter.mp hk).2
    have hyk1 : yVal hd M i k ≤ 1 := yVal_le_one hd hM i k
    nlinarith
  have hsum : ∑ k ∈ S, β * yVal hd M i k ≤ β * (1 - yVal hd M i j) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsumY hβ0
  simpa [mul_pow] using
    sqrt_one_sub_sq_le_prod_sqrt S (fun k ↦ β * yVal hd M i k) (β * (1 - yVal hd M i j)) h0 h1 hsum

/-- Even-parity common-neighbor product
`\frac{1}{2}(\prod_{w\in C}(c_w + s_w) + \prod_{w\in C}(c_w - s_w))` where
`c_w = \sqrt{1-a_w^2}\sqrt{1-b_w^2}` and `s_w = \tau_w a_w b_w`. -/
noncomputable def commonNeighborEvenProd {α : Type*} (C : Finset α)
    (a b τ : α → ℝ) : ℝ :=
  (∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) + τ w * a w * b w) +
   ∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) - τ w * a w * b w)) / 2

theorem commonNeighborEvenProd_eq {α : Type*} (C : Finset α) (a b τ : α → ℝ) :
    commonNeighborEvenProd C a b τ =
      (∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) + τ w * a w * b w) +
       ∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) - τ w * a w * b w)) / 2 := by
  rfl

/-- Odd-parity common-neighbor product
`\frac{1}{2}(\prod_{w\in C}(c_w + s_w) - \prod_{w\in C}(c_w - s_w))`. -/
noncomputable def commonNeighborOddProd {α : Type*} (C : Finset α)
    (a b τ : α → ℝ) : ℝ :=
  (∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) + τ w * a w * b w) -
   ∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) - τ w * a w * b w)) / 2

/-- Each factor `|c_w ± s_w| ≤ 1` when `a_w, b_w ∈ [0, 1]` and `|τ_w| ≤ 1`. -/
private theorem abs_cs_le_one {a b τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hτ : |τ| ≤ 1) :
    |Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + τ * a * b| ≤ 1 := by
  have hc0 : 0 ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : |τ * a * b| ≤ a * b := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    have hτ' : |τ| * a ≤ 1 * a := mul_le_mul_of_nonneg_right hτ ha0
    nlinarith [mul_nonneg ha0 hb0]
  have hcs : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b ≤ 1 := by
    have hsq : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b) ^ 2 ≤ 1 := by
      have ha' : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
      have hb' : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
      have hdiff : 1 - (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b) ^ 2 =
          (a * Real.sqrt (1 - b ^ 2) - b * Real.sqrt (1 - a ^ 2)) ^ 2 := by
        nlinarith [ha', hb']
      nlinarith [sq_nonneg (a * Real.sqrt (1 - b ^ 2) - b * Real.sqrt (1 - a ^ 2))]
    nlinarith [mul_nonneg ha0 hb0]
  have h1 := abs_add_le (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) (τ * a * b)
  rw [abs_of_nonneg hc0] at h1
  linarith

private theorem abs_prod_le_one {α : Type*} (C : Finset α) (g : α → ℝ)
    (hg : ∀ w ∈ C, |g w| ≤ 1) : |∏ w ∈ C, g w| ≤ 1 := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, abs_mul]
    have h1 := hg w (Finset.mem_insert_self w s)
    have h2 := ih fun u hu ↦ hg u (Finset.mem_insert_of_mem hu)
    nlinarith only [h1, h2, abs_nonneg (g w), abs_nonneg (∏ u ∈ s, g u)]

/-- For any `|λ| ≤ 1`, `|evenProd + λ * oddProd| ≤ 1` when `a_w, b_w ∈ [0, 1]` and `|τ_w| ≤ 1`. -/
theorem abs_commonNeighbor_combo_le_one {α : Type*} (C : Finset α)
    (a b τ : α → ℝ) (ha : ∀ w ∈ C, 0 ≤ a w ∧ a w ≤ 1)
    (hb : ∀ w ∈ C, 0 ≤ b w ∧ b w ≤ 1) (hτ : ∀ w ∈ C, |τ w| ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    |commonNeighborEvenProd C a b τ + lam * commonNeighborOddProd C a b τ| ≤ 1 := by
  let Ppos := ∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) + τ w * a w * b w)
  let Pneg := ∏ w ∈ C, (Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2) - τ w * a w * b w)
  have hPpos : |Ppos| ≤ 1 :=
    abs_prod_le_one C _ fun w hw ↦
      abs_cs_le_one (ha w hw).1 (ha w hw).2 (hb w hw).1 (hb w hw).2 (hτ w hw)
  have hPneg : |Pneg| ≤ 1 :=
    abs_prod_le_one C _ fun w hw ↦ by
      have hτ' : |-(τ w)| ≤ 1 := by simpa using hτ w hw
      simpa [sub_eq_add_neg, neg_mul] using
        abs_cs_le_one (ha w hw).1 (ha w hw).2 (hb w hw).1 (hb w hw).2 hτ'
  have hEq : commonNeighborEvenProd C a b τ + lam * commonNeighborOddProd C a b τ =
      ((1 + lam) / 2) * Ppos + ((1 - lam) / 2) * Pneg := by
    unfold commonNeighborEvenProd commonNeighborOddProd
    dsimp only [Ppos, Pneg]
    ring
  rw [hEq]
  have hlam' := abs_le.mp hlam
  have hc1 : 0 ≤ (1 + lam) / 2 := by linarith
  have hc2 : 0 ≤ (1 - lam) / 2 := by linarith
  calc
    |((1 + lam) / 2) * Ppos + ((1 - lam) / 2) * Pneg|
        ≤ |((1 + lam) / 2) * Ppos| + |((1 - lam) / 2) * Pneg| := abs_add_le _ _
    _ = ((1 + lam) / 2) * |Ppos| + ((1 - lam) / 2) * |Pneg| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
    _ ≤ ((1 + lam) / 2) * 1 + ((1 - lam) / 2) * 1 := by
        nlinarith only [hc1, hc2, hPpos, hPneg]
    _ = 1 := by ring

/-- **Generalized Starbound Product Inequality with Common Neighbors**:
under starbound sums `∑_{w ∈ C} a_w ≤ 1`, `∑_{w ∈ C} b_w ≤ 1` (`a_w, b_w ≥ 0`, `|τ_w| ≤ 1`),
`commonNeighborEvenProd C a b τ ≥ √(1 - (∑ a_w)^2) * √(1 - (∑ b_w)^2)`. -/
theorem commonNeighborEvenProd_bounds {α : Type*} (C : Finset α)
    (a b τ : α → ℝ)
    (ha0 : ∀ w ∈ C, 0 ≤ a w) (hb0 : ∀ w ∈ C, 0 ≤ b w) (hτ : ∀ w ∈ C, |τ w| ≤ 1)
    (hsumA : ∑ w ∈ C, a w ≤ 1) (hsumB : ∑ w ∈ C, b w ≤ 1) :
    Real.sqrt (1 - (∑ w ∈ C, a w) ^ 2) * Real.sqrt (1 - (∑ w ∈ C, b w) ^ 2) ≤
        commonNeighborEvenProd C a b τ ∧
      commonNeighborEvenProd C a b τ ≤ 1 ∧
      |commonNeighborOddProd C a b τ| ≤ (∑ w ∈ C, a w) * (∑ w ∈ C, b w) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    simp [commonNeighborEvenProd, commonNeighborOddProd]
  | insert w s hw ih =>
    have ha0w : 0 ≤ a w := ha0 w (Finset.mem_insert_self w s)
    have hb0w : 0 ≤ b w := hb0 w (Finset.mem_insert_self w s)
    have hτw : |τ w| ≤ 1 := hτ w (Finset.mem_insert_self w s)
    have ha0s : ∀ u ∈ s, 0 ≤ a u := fun u hu ↦ ha0 u (Finset.mem_insert_of_mem hu)
    have hb0s : ∀ u ∈ s, 0 ≤ b u := fun u hu ↦ hb0 u (Finset.mem_insert_of_mem hu)
    have hτs : ∀ u ∈ s, |τ u| ≤ 1 := fun u hu ↦ hτ u (Finset.mem_insert_of_mem hu)
    let A := ∑ u ∈ s, a u
    let B := ∑ u ∈ s, b u
    have hA0 : 0 ≤ A := Finset.sum_nonneg ha0s
    have hB0 : 0 ≤ B := Finset.sum_nonneg hb0s
    rw [Finset.sum_insert hw] at hsumA hsumB
    rw [Finset.sum_insert hw, Finset.sum_insert hw]
    have hAs1 : A ≤ 1 := by linarith
    have hBs1 : B ≤ 1 := by linarith
    have haw1 : a w ≤ 1 := by linarith
    have hbw1 : b w ≤ 1 := by linarith
    obtain ⟨hElo, hEhi, hOhi⟩ := ih ha0s hb0s hτs hAs1 hBs1
    have hE0 : 0 ≤ commonNeighborEvenProd s a b τ :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hElo
    let cw := Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - (b w) ^ 2)
    let sw := τ w * a w * b w
    have hcw0 : 0 ≤ cw := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hcw1 : cw ≤ 1 := by
      have ha' : Real.sqrt (1 - (a w) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith only [ha0w])
      have hb' : Real.sqrt (1 - (b w) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith only [hb0w])
      nlinarith only [ha', hb', Real.sqrt_nonneg (1 - (a w) ^ 2), Real.sqrt_nonneg (1 - (b w) ^ 2)]
    have hsw : |sw| ≤ a w * b w := by
      dsimp only [sw]
      rw [abs_mul, abs_mul, abs_of_nonneg ha0w, abs_of_nonneg hb0w]
      nlinarith only [hτw, ha0w, hb0w, mul_nonneg ha0w hb0w]
    have hE_rec : commonNeighborEvenProd (insert w s) a b τ =
        cw * commonNeighborEvenProd s a b τ + sw * commonNeighborOddProd s a b τ := by
      unfold commonNeighborEvenProd commonNeighborOddProd
      rw [Finset.prod_insert hw, Finset.prod_insert hw]
      dsimp only [cw, sw]; ring
    have hO_rec : commonNeighborOddProd (insert w s) a b τ =
        cw * commonNeighborOddProd s a b τ + sw * commonNeighborEvenProd s a b τ := by
      unfold commonNeighborEvenProd commonNeighborOddProd
      rw [Finset.prod_insert hw, Finset.prod_insert hw]
      dsimp only [cw, sw]; ring
    have ha_le1 : ∀ u ∈ insert w s, 0 ≤ a u ∧ a u ≤ 1 := fun u hu ↦ by
      refine ⟨ha0 u hu, ?_⟩
      have := Finset.single_le_sum (f := a) ha0 hu
      rw [Finset.sum_insert hw] at this
      linarith
    have hb_le1 : ∀ u ∈ insert w s, 0 ≤ b u ∧ b u ≤ 1 := fun u hu ↦ by
      refine ⟨hb0 u hu, ?_⟩
      have := Finset.single_le_sum (f := b) hb0 hu
      rw [Finset.sum_insert hw] at this
      linarith
    have hE_le_one : commonNeighborEvenProd (insert w s) a b τ ≤ 1 := by
      have h := abs_commonNeighbor_combo_le_one (insert w s) a b τ ha_le1 hb_le1 hτ
        (lam := 0) (by norm_num)
      simp only [zero_mul, add_zero] at h
      exact (abs_le.mp h).2
    have hO_bound : |commonNeighborOddProd (insert w s) a b τ| ≤ (a w + A) * (b w + B) := by
      rw [hO_rec]
      calc
        |cw * commonNeighborOddProd s a b τ + sw * commonNeighborEvenProd s a b τ|
            ≤ |cw * commonNeighborOddProd s a b τ| + |sw * commonNeighborEvenProd s a b τ| :=
          abs_add_le _ _
        _ = cw * |commonNeighborOddProd s a b τ| + |sw| * commonNeighborEvenProd s a b τ := by
          have h1 : |cw * commonNeighborOddProd s a b τ| =
              cw * |commonNeighborOddProd s a b τ| := by
            rw [abs_mul, abs_of_nonneg hcw0]
          have h2 : |sw * commonNeighborEvenProd s a b τ| =
              |sw| * commonNeighborEvenProd s a b τ := by
            rw [abs_mul, abs_of_nonneg hE0]
          rw [h1, h2]
        _ ≤ 1 * (A * B) + (a w * b w) * 1 := by
          have h1 : cw * |commonNeighborOddProd s a b τ| ≤ 1 * (A * B) :=
            mul_le_mul hcw1 hOhi (abs_nonneg _) zero_le_one
          have h2 : |sw| * commonNeighborEvenProd s a b τ ≤ (a w * b w) * 1 :=
            mul_le_mul hsw hEhi hE0 (mul_nonneg ha0w hb0w)
          linarith
        _ ≤ (a w + A) * (b w + B) := by
          nlinarith only [mul_nonneg ha0w hB0, mul_nonneg hA0 hb0w]
    have hE_lower :
        Real.sqrt (1 - (a w + A) ^ 2) * Real.sqrt (1 - (b w + B) ^ 2) ≤
          commonNeighborEvenProd (insert w s) a b τ := by
      rw [hE_rec]
      have hterm1 : cw * (Real.sqrt (1 - A ^ 2) * Real.sqrt (1 - B ^ 2)) ≤
          cw * commonNeighborEvenProd s a b τ :=
        mul_le_mul_of_nonneg_left hElo hcw0
      have hterm2 : -(a w * b w * (A * B)) ≤ sw * commonNeighborOddProd s a b τ := by
        have h := abs_le.mp (show |sw * commonNeighborOddProd s a b τ| ≤ a w * b w * (A * B) by
          rw [abs_mul]
          exact mul_le_mul hsw hOhi (abs_nonneg _) (mul_nonneg ha0w hb0w))
        exact h.1
      let x := Real.sqrt (1 - (a w) ^ 2) * Real.sqrt (1 - A ^ 2)
      let y := Real.sqrt (1 - (b w) ^ 2) * Real.sqrt (1 - B ^ 2)
      have hx0 : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hy0 : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hxy : cw * (Real.sqrt (1 - A ^ 2) * Real.sqrt (1 - B ^ 2)) = x * y := by
        dsimp only [cw, x, y]; ring
      have hxsq : (1 - (a w + A) ^ 2) + (a w * A) ^ 2 ≤ x ^ 2 := by
        have h1 : Real.sqrt (1 - (a w) ^ 2) ^ 2 = 1 - (a w) ^ 2 :=
          Real.sq_sqrt (by nlinarith only [ha0w, haw1])
        have h2 : Real.sqrt (1 - A ^ 2) ^ 2 = 1 - A ^ 2 :=
          Real.sq_sqrt (by nlinarith only [hA0, hAs1])
        have hxeq : x ^ 2 = (1 - (a w) ^ 2) * (1 - A ^ 2) := by
          dsimp only [x]; rw [mul_pow, h1, h2]
        nlinarith only [hxeq, mul_nonneg ha0w hA0]
      have hysq : (1 - (b w + B) ^ 2) + (b w * B) ^ 2 ≤ y ^ 2 := by
        have h1 : Real.sqrt (1 - (b w) ^ 2) ^ 2 = 1 - (b w) ^ 2 :=
          Real.sq_sqrt (by nlinarith only [hb0w, hbw1])
        have h2 : Real.sqrt (1 - B ^ 2) ^ 2 = 1 - B ^ 2 :=
          Real.sq_sqrt (by nlinarith only [hB0, hBs1])
        have hyeq : y ^ 2 = (1 - (b w) ^ 2) * (1 - B ^ 2) := by
          dsimp only [y]; rw [mul_pow, h1, h2]
        nlinarith only [hyeq, mul_nonneg hb0w hB0]
      let p := Real.sqrt (1 - (a w + A) ^ 2)
      let q := Real.sqrt (1 - (b w + B) ^ 2)
      have hp0 : 0 ≤ p := Real.sqrt_nonneg _
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hpsq : p ^ 2 = 1 - (a w + A) ^ 2 :=
        Real.sq_sqrt (by nlinarith only [ha0w, hA0, hsumA])
      have hqsq : q ^ 2 = 1 - (b w + B) ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hb0w, hB0, hsumB])
      have hCS : (p * q + (a w * A) * (b w * B)) ^ 2 ≤ (x * y) ^ 2 := by
        have h1 : (p ^ 2 + (a w * A) ^ 2) * (q ^ 2 + (b w * B) ^ 2) ≤ x ^ 2 * y ^ 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (sq_nonneg x)
        have h2 : (p * q + (a w * A) * (b w * B)) ^ 2 ≤
            (p ^ 2 + (a w * A) ^ 2) * (q ^ 2 + (b w * B) ^ 2) := by
          have hid : (p ^ 2 + (a w * A) ^ 2) * (q ^ 2 + (b w * B) ^ 2) -
              (p * q + (a w * A) * (b w * B)) ^ 2 =
              (p * (b w * B) - q * (a w * A)) ^ 2 := by ring
          linarith [sq_nonneg (p * (b w * B) - q * (a w * A))]
        rw [mul_pow]
        linarith
      have hxy_ge : p * q + a w * b w * (A * B) ≤ x * y := by
        have hnonneg : 0 ≤ p * q + (a w * A) * (b w * B) :=
          add_nonneg (mul_nonneg hp0 hq0) (mul_nonneg (mul_nonneg ha0w hA0) (mul_nonneg hb0w hB0))
        have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
        have : p * q + (a w * A) * (b w * B) ≤ x * y := by
          nlinarith only [hCS, hnonneg, hxy0]
        linarith
      dsimp only [p, q] at hxy_ge
      linarith
    exact ⟨hE_lower, hE_le_one, hO_bound⟩

/-- Combined neighbor product bound across disjoint sets `K_only`, `L_only`, and common neighbors
`C`: if `∑_{K_only ∪ C} a ≤ B_i ≤ 1` and `∑_{L_only ∪ C} b ≤ B_j ≤ 1`, then
`√(1 - B_i^2) * √(1 - B_j^2) ≤ (∏_{K_only} √(1 - a_k^2)) * (∏_{L_only} √(1 - b_l^2)) *
commonNeighborEvenProd C a b τ`. -/
theorem starbound_commonNeighbor_prod_ge {α : Type*}
    (K_only L_only C : Finset α) (a b τ : α → ℝ) (Bi Bj : ℝ)
    (haK : ∀ k ∈ K_only, 0 ≤ a k) (hbL : ∀ l ∈ L_only, 0 ≤ b l)
    (haC : ∀ w ∈ C, 0 ≤ a w) (hbC : ∀ w ∈ C, 0 ≤ b w) (hτ : ∀ w ∈ C, |τ w| ≤ 1)
    (hsumA : ∑ k ∈ K_only, a k + ∑ w ∈ C, a w ≤ Bi) (hBi1 : Bi ≤ 1)
    (hsumB : ∑ l ∈ L_only, b l + ∑ w ∈ C, b w ≤ Bj) (hBj1 : Bj ≤ 1) :
    Real.sqrt (1 - Bi ^ 2) * Real.sqrt (1 - Bj ^ 2) ≤
      (∏ k ∈ K_only, Real.sqrt (1 - (a k) ^ 2)) *
      (∏ l ∈ L_only, Real.sqrt (1 - (b l) ^ 2)) *
      commonNeighborEvenProd C a b τ := by
  let AK := ∑ k ∈ K_only, a k
  let AC := ∑ w ∈ C, a w
  let BL := ∑ l ∈ L_only, b l
  let BC := ∑ w ∈ C, b w
  have hAK0 : 0 ≤ AK := Finset.sum_nonneg haK
  have hAC0 : 0 ≤ AC := Finset.sum_nonneg haC
  have hBL0 : 0 ≤ BL := Finset.sum_nonneg hbL
  have hBC0 : 0 ≤ BC := Finset.sum_nonneg hbC
  have haK1 : ∀ k ∈ K_only, a k ≤ 1 := fun k hk ↦ by
    have := Finset.single_le_sum (f := a) haK hk
    linarith
  have hbL1 : ∀ l ∈ L_only, b l ≤ 1 := fun l hl ↦ by
    have := Finset.single_le_sum (f := b) hbL hl
    linarith
  have hPK : Real.sqrt (1 - AK ^ 2) ≤ ∏ k ∈ K_only, Real.sqrt (1 - (a k) ^ 2) :=
    sqrt_one_sub_sq_le_prod_sqrt K_only a AK haK haK1 le_rfl
  have hPL : Real.sqrt (1 - BL ^ 2) ≤ ∏ l ∈ L_only, Real.sqrt (1 - (b l) ^ 2) :=
    sqrt_one_sub_sq_le_prod_sqrt L_only b BL hbL hbL1 le_rfl
  have hE := (commonNeighborEvenProd_bounds C a b τ haC hbC hτ (by linarith) (by linarith)).1
  have hPK0 : 0 ≤ ∏ k ∈ K_only, Real.sqrt (1 - (a k) ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hPL0 : 0 ≤ ∏ l ∈ L_only, Real.sqrt (1 - (b l) ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hcombine : ∀ u v B : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ B → B ≤ 1 →
      Real.sqrt (1 - B ^ 2) ≤ Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) := by
    intro u v B hu hv huv hB1
    rw [← Real.sqrt_mul (by nlinarith)]
    apply Real.sqrt_le_sqrt
    have h1 : (u + v) ^ 2 ≤ B ^ 2 := by nlinarith
    have h2 : 1 - (u + v) ^ 2 ≤ (1 - u ^ 2) * (1 - v ^ 2) := by
      have : (1 - u ^ 2) * (1 - v ^ 2) - (1 - (u + v) ^ 2) = u * v * (2 + u * v) := by ring
      nlinarith [mul_nonneg hu hv]
    linarith
  have hA := hcombine AK AC Bi hAK0 hAC0 hsumA hBi1
  have hB := hcombine BL BC Bj hBL0 hBC0 hsumB hBj1
  have h1 : Real.sqrt (1 - AK ^ 2) * Real.sqrt (1 - BL ^ 2) ≤
      (∏ k ∈ K_only, Real.sqrt (1 - (a k) ^ 2)) *
      (∏ l ∈ L_only, Real.sqrt (1 - (b l) ^ 2)) :=
    mul_le_mul hPK hPL (Real.sqrt_nonneg _) hPK0
  have h2 : (Real.sqrt (1 - AK ^ 2) * Real.sqrt (1 - BL ^ 2)) *
      (Real.sqrt (1 - AC ^ 2) * Real.sqrt (1 - BC ^ 2)) ≤
      ((∏ k ∈ K_only, Real.sqrt (1 - (a k) ^ 2)) *
       (∏ l ∈ L_only, Real.sqrt (1 - (b l) ^ 2))) *
      commonNeighborEvenProd C a b τ :=
    mul_le_mul h1 hE (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hPK0 hPL0)
  have h3 : Real.sqrt (1 - Bi ^ 2) * Real.sqrt (1 - Bj ^ 2) ≤
      (Real.sqrt (1 - AK ^ 2) * Real.sqrt (1 - AC ^ 2)) *
      (Real.sqrt (1 - BL ^ 2) * Real.sqrt (1 - BC ^ 2)) :=
    mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

end StarboundProducts

end Papers.arxiv_2209_02589
