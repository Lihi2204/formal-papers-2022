module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2207_05016.TractabilityLinear

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Extreme Point Enumeration and Affine Optimality for Combinations 9–16 (`arXiv:2207.05016`)

Formalizes the extreme-point characterization and Table 3 (`tab: simplifiedcombs`) enumeration
of `thm: 9to16space` and `lem: 9to16extremepts` in Deshpande, Marla, Scheller-Wolf, and Singh
(`arXiv:2207.05016v1`): full-rank basis systems `LinBasis` (`1, 2, 2, 3, 1, 2, 2, 3` extreme points
for Combinations `9`–`16`), affine input-dependence `basisVecLinear` / `basisObjLinear`,
`basisVec_mem_extremePoints`, `mem_extremePoints_eq_basisVec`, and attainment of minima over
`combClosedPolytope` at `extPts9to16`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### Enumerated Bases for Table 3 (`1, 2, 2, 3, 1, 2, 2, 3`) and Linear Solvability -/

/-- The 16 enumerated active-basis extreme point labels for Combinations `9`–`16` (Table 3). -/
inductive LinBasis : Type
  | b9 | b10a | b10b | b11a | b11b | b12a | b12b | b12c
  | b13 | b14a | b14b | b15a | b15b | b16a | b16b | b16c
  deriving DecidableEq, Repr

namespace LinBasis
/-- Parent combination (`c9`–`c16`) of a `LinBasis`. -/
def comb : LinBasis → Combination
  | .b9 => .c9 | .b10a | .b10b => .c10 | .b11a | .b11b => .c11 | .b12a | .b12b | .b12c => .c12
  | .b13 => .c13 | .b14a | .b14b => .c14 | .b15a | .b15b => .c15 | .b16a | .b16b | .b16c => .c16
/-- The exact list of active bases for combination `c` (lengths `1, 2, 2, 3, 1, 2, 2, 3`). -/
def ofComb : Combination → List LinBasis
  | .c9 => [.b9] | .c10 => [.b10a, .b10b] | .c11 => [.b11a, .b11b]
  | .c12 => [.b12a, .b12b, .b12c] | .c13 => [.b13] | .c14 => [.b14a, .b14b]
  | .c15 => [.b15a, .b15b] | .c16 => [.b16a, .b16b, .b16c] | _ => []
/-- List of all 16 bases across Combinations `9`–`16`. -/
def all : List LinBasis :=
  [.b9, .b10a, .b10b, .b11a, .b11b, .b12a, .b12b, .b12c,
   .b13, .b14a, .b14b, .b15a, .b15b, .b16a, .b16b, .b16c]
lemma mem_ofComb_iff {b : LinBasis} {c : Combination} : b ∈ ofComb c ↔ b.comb = c := by
  cases b <;> cases c <;> simp [ofComb, comb]
lemma comb_isLinComb (b : LinBasis) : b.comb.IsLinComb := by cases b <;> simp [comb]
/-- Zeroed capacity coordinate placed in row `6` when `b.comb.isCFull = false`. -/
def row6Coord : LinBasis → Option (Fin 4)
  | .b10a | .b12a | .b14a | .b16a => some 2 | .b10b | .b12b | .b12c => some 1
  | .b14b | .b16b | .b16c => some 0 | _ => none
/-- Zeroed capacity coordinate placed in row `7` when `b.comb.isNFull = false`. -/
def row7Coord : LinBasis → Option (Fin 4)
  | .b11a | .b12a | .b12b | .b15a | .b16a | .b16b => some 3
  | .b11b => some 1 | .b12c | .b16c => some 2 | .b15b => some 0 | _ => none
lemma comb_def (b : LinBasis) :
    b.comb = match b with
      | .b9 => .c9 | .b10a | .b10b => .c10 | .b11a | .b11b => .c11
      | .b12a | .b12b | .b12c => .c12 | .b13 => .c13 | .b14a | .b14b => .c14
      | .b15a | .b15b => .c15 | .b16a | .b16b | .b16c => .c16 := by cases b <;> rfl
lemma ofComb_def (c : Combination) :
    ofComb c = match c with
      | .c9 => [.b9] | .c10 => [.b10a, .b10b] | .c11 => [.b11a, .b11b]
      | .c12 => [.b12a, .b12b, .b12c] | .c13 => [.b13] | .c14 => [.b14a, .b14b]
      | .c15 => [.b15a, .b15b] | .c16 => [.b16a, .b16b, .b16c] | _ => [] := by cases c <;> rfl
lemma all_def :
    all = [.b9, .b10a, .b10b, .b11a, .b11b, .b12a, .b12b, .b12c,
      .b13, .b14a, .b14b, .b15a, .b15b, .b16a, .b16b, .b16c] := by rfl
lemma mem_all (b : LinBasis) : b ∈ all := by cases b <;> simp [all]
lemma row6Coord_def (b : LinBasis) :
    b.row6Coord = match b with
      | .b10a | .b12a | .b14a | .b16a => some 2 | .b10b | .b12b | .b12c => some 1
      | .b14b | .b16b | .b16c => some 0 | _ => none := by cases b <;> rfl
lemma row7Coord_def (b : LinBasis) :
    b.row7Coord = match b with
      | .b11a | .b12a | .b12b | .b15a | .b16a | .b16b => some 3
      | .b11b => some 1 | .b12c | .b16c => some 2 | .b15b => some 0 | _ => none := by
  cases b <;> rfl
lemma ofComb_counts : (ofComb .c9).length = 1 ∧ (ofComb .c10).length = 2 ∧
    (ofComb .c11).length = 2 ∧ (ofComb .c12).length = 3 ∧ (ofComb .c13).length = 1 ∧
    (ofComb .c14).length = 2 ∧ (ofComb .c15).length = 2 ∧ (ofComb .c16).length = 3 := by
  simp [ofComb]
end LinBasis

/-- `8 × 8` linear system defining the unique basis point of `b : LinBasis`. -/
noncomputable def basisSysMap (P : HospitalParams) (b : LinBasis) :
    (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearMap.pi fun i ↦ match i with
    | 6 => match b.row6Coord with
      | some k => LinearMap.proj (k.castAdd 4) | none => combEqLin P b.comb 6
    | 7 => match b.row7Coord with
      | some k => LinearMap.proj (k.castAdd 4) | none => combEqLin P b.comb 7
    | _ => combEqLin P b.comb i

lemma basisSysMap_apply (P : HospitalParams) (b : LinBasis) (v : Fin 8 → ℝ) (i : Fin 8) :
    basisSysMap P b v i =
      match i with
      | 6 => match b.row6Coord with | some k => v (k.castAdd 4) | none => combEqLin P b.comb 6 v
      | 7 => match b.row7Coord with | some k => v (k.castAdd 4) | none => combEqLin P b.comb 7 v
      | _ => combEqLin P b.comb i v := by
  cases b <;> fin_cases i <;> simp [basisSysMap, LinBasis.row6Coord, LinBasis.row7Coord]

/-- Linear map sending `(lam1, lam2*pc, lam2*(1-pc), lam3, Gam) : Fin 5 → ℝ` to `b`'s RHS. -/
def basisRhsMap (b : LinBasis) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearMap.pi fun i ↦ match i with
    | 0 => LinearMap.proj 0 | 1 => LinearMap.proj 1 | 2 => LinearMap.proj 2
    | 3 => LinearMap.proj 3 | 4 => LinearMap.proj 4
    | 5 => if b.comb.isHpedFull then LinearMap.proj 0 else 0
    | 6 => if b.comb.isCFull then LinearMap.proj 1 else 0
    | 7 => if b.comb.isNFull then LinearMap.proj 2 else 0

lemma basisRhsMap_apply (b : LinBasis) (y : Fin 5 → ℝ) (i : Fin 8) :
    basisRhsMap b y i =
      match i with
      | 0 => y 0 | 1 => y 1 | 2 => y 2 | 3 => y 3 | 4 => y 4
      | 5 => if b.comb.isHpedFull then y 0 else 0
      | 6 => if b.comb.isCFull then y 1 else 0
      | 7 => if b.comb.isNFull then y 2 else 0 := by
  cases b <;> fin_cases i <;> simp [basisRhsMap, LinBasis.comb, Combination.isHpedFull_def,
    Combination.isCFull_def, Combination.isNFull_def]

/-- Input vector `(P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3, Gam) : Fin 5 → ℝ`. -/
def modelInputs (P : HospitalParams) (Gam : ℝ) : Fin 5 → ℝ :=
  ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3, Gam]

lemma modelInputs_def (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam = ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3, Gam] := by rfl
@[simp] lemma modelInputs_0 (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam 0 = P.lam1 := by rfl
@[simp] lemma modelInputs_1 (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam 1 = P.lam2 * P.pc := by rfl
@[simp] lemma modelInputs_2 (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam 2 = P.lam2 * (1 - P.pc) := by rfl
@[simp] lemma modelInputs_3 (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam 3 = P.lam3 := by rfl
@[simp] lemma modelInputs_4 (P : HospitalParams) (Gam : ℝ) :
    modelInputs P Gam 4 = Gam := by rfl

@[simp] lemma basisRhsMap_modelInputs (P : HospitalParams) (Gam : ℝ) (b : LinBasis) (i : Fin 8) :
    basisRhsMap b (modelInputs P Gam) i =
      match i with
      | 6 => if b.row6Coord.isSome then 0 else combEqRhs P Gam b.comb 6
      | 7 => if b.row7Coord.isSome then 0 else combEqRhs P Gam b.comb 7
      | _ => combEqRhs P Gam b.comb i := by
  cases b <;> fin_cases i <;>
    simp [basisRhsMap, modelInputs, LinBasis.comb, LinBasis.row6Coord, LinBasis.row7Coord,
      Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def]

private lemma abs_le_sum2 {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| :=
  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
private lemma abs_le_sum3 {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |a * x + b * y + c * z| ≤ a * |x| + b * |y| + c * |z| :=
  (abs_add_le _ _).trans (add_le_add (abs_le_sum2 ha hb) (by rw [abs_mul, abs_of_nonneg hc]))
private lemma mul_abs_eq_abs_mul {c x : ℝ} (hc : 0 < c) : c * |x| = |c * x| := by
  rw [abs_mul, abs_of_pos hc]

private lemma ker_of_eqs {P : HospitalParams} (hP : P.WellPosed)
    (w4 w5 w6 w7 p1 p2 d0 d1 d2 e01 e02 e10 e12 e20 e30 e31 e32 : ℝ)
    (h0 : (P.sig1 + P.d12 + P.d10 + d0) * w4 = (P.d21 + e01) * w5 + (P.d21 + e02) * w6)
    (h1 : (P.sig2 + P.d23 + P.d21 + d1) * w5 =
      (P.d12 * p1 + e10) * w4 + e12 * w6 + P.d32 * p1 * w7)
    (h2 : (P.sig2 + P.d23 + P.d21 + d2) * w6 = (P.d12 * p2 + e20) * w4 + P.d32 * p2 * w7)
    (h3 : (P.d32 + P.d34 + P.sig3) * w7 = e30 * w4 + (P.d23 + e31) * w5 + (P.d23 + e32) * w6)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp : p1 + p2 = 1)
    (hc0 : e10 + e20 + e30 ≤ d0) (hc1 : e01 + e31 ≤ d1) (hc2 : e02 + e12 + e32 ≤ d2)
    (he01 : 0 ≤ P.d21 + e01) (he02 : 0 ≤ P.d21 + e02) (he10 : 0 ≤ P.d12 * p1 + e10)
    (he12 : 0 ≤ e12) (he20 : 0 ≤ P.d12 * p2 + e20) (he30 : 0 ≤ e30)
    (he31 : 0 ≤ P.d23 + e31) (he32 : 0 ≤ P.d23 + e32) :
    w4 = 0 ∧ w5 = 0 ∧ w6 = 0 ∧ w7 = 0 := by
  have hd0 : 0 ≤ P.d12 + d0 := by
    have : P.d12 * p1 + P.d12 * p2 = P.d12 := by rw [← mul_add, hp, mul_one]
    linarith
  have hd1 : 0 ≤ P.d21 + P.d23 + d1 := by linarith
  have hd2 : 0 ≤ P.d21 + P.d23 + d2 := by linarith
  have hb0 : (P.sig1 + P.d12 + P.d10 + d0) * |w4| ≤
      (P.d21 + e01) * |w5| + (P.d21 + e02) * |w6| := by
    rw [mul_abs_eq_abs_mul (by linarith [hP.sig1_pos, hP.d10_nonneg]), h0]
    exact abs_le_sum2 he01 he02
  have hb1 : (P.sig2 + P.d23 + P.d21 + d1) * |w5| ≤
      (P.d12 * p1 + e10) * |w4| + e12 * |w6| + P.d32 * p1 * |w7| := by
    rw [mul_abs_eq_abs_mul (by linarith [hP.sig2_pos]), h1]
    exact abs_le_sum3 he10 he12 (mul_nonneg hP.d32_nonneg hp1)
  have hb2 : (P.sig2 + P.d23 + P.d21 + d2) * |w6| ≤
      (P.d12 * p2 + e20) * |w4| + P.d32 * p2 * |w7| := by
    rw [mul_abs_eq_abs_mul (by linarith [hP.sig2_pos]), h2]
    exact abs_le_sum2 he20 (mul_nonneg hP.d32_nonneg hp2)
  have hb3 : (P.d32 + P.d34 + P.sig3) * |w7| ≤
      e30 * |w4| + (P.d23 + e31) * |w5| + (P.d23 + e32) * |w6| := by
    rw [mul_abs_eq_abs_mul (by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]), h3]
    exact abs_le_sum3 he30 he31 he32
  have n0 := mul_nonneg (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10)
    (abs_nonneg w4)
  have n1 := mul_nonneg hP.sig2_pos.le (abs_nonneg w5)
  have n2 := mul_nonneg hP.sig2_pos.le (abs_nonneg w6)
  have n3 := mul_nonneg (by linarith [hP.d34_nonneg, hP.sig3_pos] : 0 ≤ P.d34 + P.sig3)
    (abs_nonneg w7)
  have m0 := mul_nonneg (by linarith : 0 ≤ d0 - e10 - e20 - e30) (abs_nonneg w4)
  have m1 := mul_nonneg (by linarith : 0 ≤ d1 - e01 - e31) (abs_nonneg w5)
  have m2 := mul_nonneg (by linarith : 0 ≤ d2 - e02 - e12 - e32) (abs_nonneg w6)
  have s12 : P.d12 * p1 * |w4| + P.d12 * p2 * |w4| = P.d12 * |w4| := by
    rw [show P.d12 * p1 * |w4| + P.d12 * p2 * |w4| = P.d12 * (p1 + p2) * |w4| by ring, hp, mul_one]
  have s32 : P.d32 * p1 * |w7| + P.d32 * p2 * |w7| = P.d32 * |w7| := by
    rw [show P.d32 * p1 * |w7| + P.d32 * p2 * |w7| = P.d32 * (p1 + p2) * |w7| by ring, hp, mul_one]
  exact ⟨abs_eq_zero.mp ((mul_eq_zero.mp (by linarith : (P.sig1 + P.d10) * |w4| = 0)).resolve_left
      (by linarith [hP.sig1_pos, hP.d10_nonneg])),
    abs_eq_zero.mp ((mul_eq_zero.mp (by linarith : P.sig2 * |w5| = 0)).resolve_left
      hP.sig2_pos.ne'),
    abs_eq_zero.mp ((mul_eq_zero.mp (by linarith : P.sig2 * |w6| = 0)).resolve_left
      hP.sig2_pos.ne'),
    abs_eq_zero.mp ((mul_eq_zero.mp (by linarith : (P.d34 + P.sig3) * |w7| = 0)).resolve_left
      (by linarith [hP.d34_nonneg, hP.sig3_pos]))⟩

private lemma ker_CN_aux {P : HospitalParams} (hP : P.WellPosed) {w4 w5 w6 w7 p1 p2 k c2 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp : p1 + p2 = 1) (hk : 1 ≤ k) (hc2 : 0 ≤ c2)
    (h0 : (P.sig1 + P.d12 + P.d10 + P.b1) * w4 = P.d21 * w5 + P.d21 * w6)
    (h1 : (P.sig2 + P.d23 + P.d21) * w5 =
      (P.d12 * p1 + P.b1 / k) * w4 + (c2 / k) * w6 + P.d32 * p1 * w7)
    (h2 : (P.sig2 + P.d23 + P.d21 + c2) * w6 = P.d12 * p2 * w4 + P.d32 * p2 * w7)
    (h3 : (P.d32 + P.d34 + P.sig3) * w7 = P.d23 * w5 + P.d23 * w6) :
    w4 = 0 ∧ w5 = 0 ∧ w6 = 0 ∧ w7 = 0 :=
  ker_of_eqs hP w4 w5 w6 w7 p1 p2 P.b1 0 c2 0 0 (P.b1 / k) (c2 / k) 0 0 0 0
    (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    hp1 hp2 hp (by linarith [div_le_self hP.b1_nonneg hk]) (by linarith)
    (by linarith [div_le_self hc2 hk]) (by linarith [hP.d21_nonneg]) (by linarith [hP.d21_nonneg])
    (add_nonneg (mul_nonneg hP.d12_nonneg hp1) (div_nonneg hP.b1_nonneg (by linarith)))
    (div_nonneg hc2 (by linarith)) (by simp [mul_nonneg hP.d12_nonneg hp2]) le_rfl
    (by linarith [hP.d23_nonneg]) (by linarith [hP.d23_nonneg])

private lemma b14b_15b_ker_zero {P : HospitalParams} (hP : P.WellPosed)
    {w4 w5 w6 w7 u tau : ℝ} (htau : 0 ≤ tau) {j : Fin 4} (hj : j = 1 ∨ j = 2)
    (v_a : Fin 4 → ℝ) (hv0 : v_a 0 = 0) (hv12 : v_a 1 + v_a 2 = 0) (hv3 : v_a 3 = 0)
    (hvj : v_a j = -1) (hu : ![w4, w5, w6, w7] j = u)
    (hm : repoMatrixFree P *ᵥ ![w4, w5, w6, w7] =
      (-(tau * P.d21 * P.b2 * u)) • ![1, 0, 0, 0] + (P.b2 * u) • v_a) : u = 0 := by
  set r : Fin 4 → ℝ := (repoMatrixFree P)⁻¹ *ᵥ ![1, 0, 0, 0]
  set a : Fin 4 → ℝ := (repoMatrixFree P)⁻¹ *ᵥ v_a
  have hMr : repoMatrixFree P *ᵥ r = ![1, 0, 0, 0] := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (repoMatrixFree_isUnit_det hP),
      Matrix.one_mulVec]
  have hMa : repoMatrixFree P *ᵥ a = v_a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (repoMatrixFree_isUnit_det hP),
      Matrix.one_mulVec]
  have ha_sum : a 0 = 0 ∧ a 1 + a 2 = 0 ∧ a 3 = 0 := by
    have avec : a = ![a 0, a 1, a 2, a 3] := by ext i; fin_cases i <;> rfl
    have h0 : (repoMatrixFree P *ᵥ ![a 0, a 1, a 2, a 3]) 0 = 0 := by
      rw [← avec]; simpa [hv0] using congrFun hMa 0
    have h12 : (repoMatrixFree P *ᵥ ![a 0, a 1, a 2, a 3]) 1 +
        (repoMatrixFree P *ᵥ ![a 0, a 1, a 2, a 3]) 2 = 0 := by
      rw [← avec]; simpa [hv12] using congrArg₂ (· + ·) (congrFun hMa 1) (congrFun hMa 2)
    have h3 : (repoMatrixFree P *ᵥ ![a 0, a 1, a 2, a 3]) 3 = 0 := by
      rw [← avec]; simpa [hv3] using congrFun hMa 3
    rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1, repoMulVec_vec_2] at h12
    rw [repoMulVec_vec_3] at h3
    exact (ker_of_eqs hP (a 0) (a 1 + a 2) 0 (a 3) 1 0 0 0 0 0 0 0 0 0 0 0 0
      (by linarith) (by simpa using (by linarith :
        (P.sig2 + P.d23 + P.d21) * (a 1 + a 2) = P.d12 * a 0 + P.d32 * a 3))
      (by simp) (by simpa using (by linarith :
        (P.d32 + P.d34 + P.sig3) * a 3 = P.d23 * (a 1 + a 2)))
      zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hP.d21_nonneg]) (by linarith [hP.d21_nonneg]) (by simpa using hP.d12_nonneg)
      le_rfl (by simp) le_rfl (by linarith [hP.d23_nonneg]) (by linarith [hP.d23_nonneg])).imp_right
      fun h ↦ ⟨h.1, h.2.2⟩
  have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  have haj : a j < 0 := by
    rcases hj with rfl | rfl <;> [have h := congrFun hMa 1; have h := congrFun hMa 2] <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repoMatrixFree_apply_10,
          repoMatrixFree_apply_11, repoMatrixFree_apply_12, repoMatrixFree_apply_13,
          repoMatrixFree_apply_20, repoMatrixFree_apply_21, repoMatrixFree_apply_22,
          repoMatrixFree_apply_23] at h
        rw [ha_sum.1, ha_sum.2.2, hvj] at h; nlinarith
  have hrj : 0 ≤ r j := by
    simpa [r, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      (repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg hP).2 j 0
  have hwH : ![w4, w5, w6, w7] = (-(tau * P.d21 * P.b2 * u)) • r + (P.b2 * u) • a := by
    have hmeq : repoMatrixFree P *ᵥ ![w4, w5, w6, w7] =
        repoMatrixFree P *ᵥ ((-(tau * P.d21 * P.b2 * u)) • r + (P.b2 * u) • a) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMr, hMa, hm]
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (repoMatrixFree_isUnit_det hP)]
      using congrArg ((repoMatrixFree P)⁻¹ *ᵥ ·) hmeq
  have hc : P.b2 * (-(tau * P.d21 * r j) + a j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    hP.b2_nonneg (by linarith [mul_nonneg (mul_nonneg htau hP.d21_nonneg) hrj])
  have hwj := congrFun hwH j; rw [hu] at hwj; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at hwj
  exact (mul_eq_zero.mp (by linarith :
    (1 - P.b2 * (-(tau * P.d21 * r j) + a j)) * u = 0)).resolve_left (by linarith)

private lemma basisSysMap_ker_eq_bot_aux {P : HospitalParams} (hP : P.WellPosed)
    (b : LinBasis) {w : Fin 8 → ℝ} (hw : basisSysMap P b w = 0) : w = 0 := by
  have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
  have h3 := congrFun hw 3; have h4 := congrFun hw 4; have h5 := congrFun hw 5
  have h6 := congrFun hw 6; have h7 := congrFun hw 7
  simp only [basisSysMap, LinearMap.pi_apply, Pi.zero_apply] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [combEqLin_0] at h0; rw [combEqLin_1] at h1; rw [combEqLin_2] at h2
  rw [combEqLin_3] at h3; rw [combEqLin_4] at h4; rw [combEqLin_5] at h5
  have e0 := repoMulVec_vec_0 P (w 4) (w 5) (w 6) (w 7)
  have e1 := repoMulVec_vec_1 P (w 4) (w 5) (w 6) (w 7)
  have e2 := repoMulVec_vec_2 P (w 4) (w 5) (w 6) (w 7)
  have e3 := repoMulVec_vec_3 P (w 4) (w 5) (w 6) (w 7)
  have hpc1 : 0 ≤ 1 - P.pc := sub_nonneg.mpr hP.pc_lt_one.le
  have h_inv : repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7] = ![0, 0, 0, 0] →
      w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := fun hm ↦ by
    have hz : repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7] = 0 := by
      rw [hm]; ext i; fin_cases i <;> rfl
    have hW := congrArg ((repoMatrixFree P)⁻¹ *ᵥ ·) hz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (repoMatrixFree_isUnit_det hP),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hW
    exact ⟨congrFun hW 0, congrFun hW 1, congrFun hW 2, congrFun hW 3⟩
  have caseE3 {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
      (hw0e : w 0 = P.b1 * w 4) (hw2e : w 2 = c1 * w 5) (hw3e : w 3 = c2 * w 6)
      (h_0 : P.b1 * w 4 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 0 = 0)
      (h_1 : w 2 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 1 = 0)
      (h_2 : w 3 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 2 = 0)
      (h_3 : w 1 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 3 = 0)
      (h_4 : w 0 + w 1 + w 2 + w 3 = 0) : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    rw [e0] at h_0; rw [e1, hw2e] at h_1; rw [e2, hw3e] at h_2
    rw [e3, show w 1 = -(P.b1 * w 4 + c1 * w 5 + c2 * w 6) by linarith] at h_3
    exact ker_of_eqs hP (w 4) (w 5) (w 6) (w 7) P.pc (1 - P.pc) P.b1 c1 c2 0 0 0 0 0 P.b1 c1 c2
      (by simpa using (by linarith : (P.sig1 + P.d12 + P.d10 + P.b1) * w 4 =
        P.d21 * w 5 + P.d21 * w 6))
      (by simpa using (by linarith : (P.sig2 + P.d23 + P.d21 + c1) * w 5 =
        P.d12 * P.pc * w 4 + P.d32 * P.pc * w 7))
      (by simpa using (by linarith : (P.sig2 + P.d23 + P.d21 + c2) * w 6 =
        P.d12 * (1 - P.pc) * w 4 + P.d32 * (1 - P.pc) * w 7))
      (by linarith) hP.pc_pos.le hpc1 (by ring) (by linarith) (by linarith) (by linarith)
      (by linarith [hP.d21_nonneg]) (by linarith [hP.d21_nonneg])
      (by simp [mul_nonneg hP.d12_nonneg hP.pc_pos.le]) le_rfl
      (by simp [mul_nonneg hP.d12_nonneg hpc1]) hP.b1_nonneg
      (add_nonneg hP.d23_nonneg hc1) (add_nonneg hP.d23_nonneg hc2)
  have caseE1 {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
      (hw1e : w 1 = 0) (hw2e : w 2 = c1 * w 5) (hw3e : w 3 = c2 * w 6)
      (h_0 : w 0 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 0 = 0)
      (h_1 : w 2 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 1 = 0)
      (h_2 : w 3 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 2 = 0)
      (h_3 : w 1 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 3 = 0)
      (h_4 : w 0 + w 1 + w 2 + w 3 = 0) : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    rw [e1, hw2e] at h_1; rw [e2, hw3e] at h_2; rw [e3, hw1e] at h_3
    rw [e0, show w 0 = -(c1 * w 5 + c2 * w 6) by linarith] at h_0
    exact ker_of_eqs hP (w 4) (w 5) (w 6) (w 7) P.pc (1 - P.pc) 0 c1 c2 c1 c2 0 0 0 0 0 0
      (by simpa using (by linarith : (P.sig1 + P.d12 + P.d10) * w 4 =
        (P.d21 + c1) * w 5 + (P.d21 + c2) * w 6))
      (by simpa using (by linarith : (P.sig2 + P.d23 + P.d21 + c1) * w 5 =
        P.d12 * P.pc * w 4 + P.d32 * P.pc * w 7))
      (by simpa using (by linarith : (P.sig2 + P.d23 + P.d21 + c2) * w 6 =
        P.d12 * (1 - P.pc) * w 4 + P.d32 * (1 - P.pc) * w 7))
      (by simpa using (by linarith : (P.d32 + P.d34 + P.sig3) * w 7 =
        P.d23 * w 5 + P.d23 * w 6)) hP.pc_pos.le hpc1 (by ring) (by linarith) (by linarith)
      (by linarith) (add_nonneg hP.d21_nonneg hc1) (add_nonneg hP.d21_nonneg hc2)
      (by simp [mul_nonneg hP.d12_nonneg hP.pc_pos.le]) le_rfl
      (by simp [mul_nonneg hP.d12_nonneg hpc1]) le_rfl (by linarith [hP.d23_nonneg])
      (by linarith [hP.d23_nonneg])
  have caseCNC {c2 : ℝ} (hc2 : 0 ≤ c2) (hw1e : w 1 = 0) (hw3e : w 3 = c2 * w 6)
      (h_0 : P.b1 * w 4 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 0 = 0)
      (h_1 : w 2 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 1 = 0)
      (h_2 : w 3 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 2 = 0)
      (h_3 : w 1 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 3 = 0)
      (h_5 : w 0 - P.tauC * P.d21 * w 2 - P.b1 * w 4 = 0)
      (h_4 : w 0 + w 1 + w 2 + w 3 = 0) : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    let kC := 1 + P.tauC * P.d21
    have hkC : 1 ≤ kC := by dsimp [kC]; linarith [mul_nonneg hP.tauC_pos.le hP.d21_nonneg]
    have hw2 : w 2 = -(P.b1 * w 4 + c2 * w 6) / kC := eq_div_of_mul_eq (by linarith)
      (by dsimp [kC]; linarith)
    rw [e0] at h_0; rw [e1, hw2] at h_1; rw [e2, hw3e] at h_2; rw [e3, hw1e] at h_3
    exact ker_CN_aux hP hP.pc_pos.le hpc1 (by ring) hkC hc2
      (by linarith) (by ring_nf at h_1 ⊢; linarith) (by linarith) (by linarith)
  have caseCNN {c1 : ℝ} (hc1 : 0 ≤ c1) (hw1e : w 1 = 0) (hw2e : w 2 = c1 * w 5)
      (h_0 : P.b1 * w 4 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 0 = 0)
      (h_1 : w 2 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 1 = 0)
      (h_2 : w 3 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 2 = 0)
      (h_3 : w 1 + (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) 3 = 0)
      (h_5 : w 0 - P.tauN * P.d21 * w 3 - P.b1 * w 4 = 0)
      (h_4 : w 0 + w 1 + w 2 + w 3 = 0) : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    let kN := 1 + P.tauN * P.d21
    have hkN : 1 ≤ kN := by dsimp [kN]; linarith [mul_nonneg (tauN_pos hP).le hP.d21_nonneg]
    have hw3 : w 3 = -(P.b1 * w 4 + c1 * w 5) / kN := eq_div_of_mul_eq (by linarith)
      (by dsimp [kN]; linarith)
    rw [e0] at h_0; rw [e1, hw2e] at h_1; rw [e2, hw3] at h_2; rw [e3, hw1e] at h_3
    have hs := ker_CN_aux hP (w4 := w 4) (w5 := w 6) (w6 := w 5) (w7 := w 7) hpc1
      hP.pc_pos.le (by ring) hkN hc1 (by linarith) (by ring_nf at h_2 ⊢; linarith)
      (by linarith) (by linarith)
    exact ⟨hs.1, hs.2.2.1, hs.2.1, hs.2.2.2⟩
  have h4567 : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    cases b <;> simp only [LinBasis.comb, LinBasis.row6Coord, LinBasis.row7Coord,
      Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
      Bool.false_eq_true, ↓reduceIte, LinearMap.proj_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    all_goals try rw [combEqLin_6] at h6
    all_goals try rw [combEqLin_7] at h7
    all_goals try simp only [Combination.isCFull_def, Combination.isNFull_def, ↓reduceIte] at h6 h7
    · exact caseE3 hP.b2_nonneg hP.b2_nonneg (by linarith) (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · change w 2 = 0 at h6; rw [h6] at h0 h5
      exact caseE3 le_rfl hP.b2_nonneg (by linarith) (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · exact caseCNC hP.b2_nonneg h6 (by linarith) (by linarith) h1 h2 h3 (by linarith) h4
    · change w 3 = 0 at h7; rw [h7] at h0 h5
      exact caseE3 hP.b2_nonneg le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · exact caseCNN hP.b2_nonneg h7 (by linarith) (by linarith) h1 h2 h3 (by linarith) h4
    · change w 2 = 0 at h6; change w 3 = 0 at h7; rw [h6, h7] at h0 h5
      exact caseE3 le_rfl le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · change w 3 = 0 at h7; rw [h7] at h0 h5
      exact caseCNC le_rfl h6 (by linarith) (by linarith) h1 h2 h3 (by linarith) h4
    · change w 2 = 0 at h7; rw [h7] at h0 h5
      exact caseCNN le_rfl h6 (by linarith) (by linarith) h1 h2 h3 (by linarith) h4
    · exact caseE1 hP.b2_nonneg hP.b2_nonneg h5 (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · change w 2 = 0 at h6; rw [h6] at h0
      exact caseE1 le_rfl hP.b2_nonneg h5 (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · change w 0 = 0 at h6; rw [h5] at h3 h4; rw [h6] at h0 h4
      have hw3 : w 3 = P.b2 * w 6 := by linarith
      have hw2 : w 2 = -(P.b2 * w 6) := by linarith
      rw [show -(P.tauC * P.d21) * w 2 = P.tauC * P.d21 * P.b2 * w 6 by rw [hw2]; ring] at h0
      have hm : repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7] =
          (-(P.tauC * P.d21 * P.b2 * w 6)) • ![1, 0, 0, 0] + (P.b2 * w 6) • ![0, 1, -1, 0] := by
        ext i; fin_cases i <;> simp <;> linarith
      have hu : w 6 = 0 := b14b_15b_ker_zero hP hP.tauC_pos.le (Or.inr rfl) ![0, 1, -1, 0]
        rfl (by simp) rfl rfl rfl hm
      exact h_inv (by rw [hm, hu]; ext i; fin_cases i <;> simp)
    · change w 3 = 0 at h7; rw [h7] at h0
      exact caseE1 hP.b2_nonneg le_rfl h5 (by linarith) (by linarith)
        (by linarith) h1 h2 h3 h4
    · change w 0 = 0 at h7; rw [h5] at h3 h4; rw [h7] at h0 h4
      have hw2 : w 2 = P.b2 * w 5 := by linarith
      have hw3 : w 3 = -(P.b2 * w 5) := by linarith
      rw [show -(P.tauN * P.d21) * w 3 = P.tauN * P.d21 * P.b2 * w 5 by rw [hw3]; ring] at h0
      have hm : repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7] =
          (-(P.tauN * P.d21 * P.b2 * w 5)) • ![1, 0, 0, 0] + (P.b2 * w 5) • ![0, -1, 1, 0] := by
        ext i; fin_cases i <;> simp <;> linarith
      have hu : w 5 = 0 := b14b_15b_ker_zero hP (tauN_pos hP).le (Or.inl rfl) ![0, -1, 1, 0]
        rfl (by simp) rfl rfl rfl hm
      exact h_inv (by rw [hm, hu]; ext i; fin_cases i <;> simp)
    · change w 2 = 0 at h6; change w 3 = 0 at h7; rw [h6, h7] at h0
      exact caseE1 le_rfl le_rfl h5 (by linarith) (by linarith) (by linarith) h1 h2 h3 h4
    · change w 0 = 0 at h6; change w 3 = 0 at h7; rw [h5] at h3 h4; rw [h6, h7] at h0 h4
      have hw2 : w 2 = 0 := by linarith
      rw [hw2] at h0 h1; exact h_inv (by ext i; fin_cases i <;> simp <;> linarith)
    · change w 0 = 0 at h6; change w 2 = 0 at h7; rw [h5] at h3 h4; rw [h6, h7] at h0 h4
      have hw3 : w 3 = 0 := by linarith
      rw [hw3] at h0 h2; exact h_inv (by ext i; fin_cases i <;> simp <;> linarith)
  rcases h4567 with ⟨hw4, hw5, hw6, hw7⟩
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have hw2 : w 2 = 0 := by rw [hw4, hw5, hw7] at h1; linarith
  have hw3 : w 3 = 0 := by rw [hw4, hw6, hw7] at h2; linarith
  have hw1 : w 1 = 0 := by rw [hw5, hw6, hw7] at h3; linarith
  have hw0 : w 0 = 0 := by
    rw [hw4, hw5, hw6, hw2, hw3] at h0; cases b.comb.isCFull <;> cases b.comb.isNFull <;> linarith
  ext i; fin_cases i <;> assumption

/-- Matrix representation of `basisSysMap P b`. -/
noncomputable def basisMatrix (P : HospitalParams) (b : LinBasis) : Matrix (Fin 8) (Fin 8) ℝ :=
  LinearMap.toMatrix' (basisSysMap P b)
/-- Unique `(mu, H)` solution vector for basis `b : LinBasis`. -/
noncomputable def basisVec (P : HospitalParams) (Gam : ℝ) (b : LinBasis) : Fin 8 → ℝ :=
  (basisMatrix P b)⁻¹ *ᵥ basisRhsMap b (modelInputs P Gam)
/-- Reconstructed `FluidState` at basis `b : LinBasis`. -/
noncomputable def basisState (P : HospitalParams) (Gam : ℝ) (b : LinBasis) : FluidState :=
  vecToState P b.comb (basisVec P Gam b)
lemma basisState_def (P : HospitalParams) (Gam : ℝ) (b : LinBasis) :
    basisState P Gam b = vecToState P b.comb (basisVec P Gam b) := by rfl
@[simp] lemma stateToVec_basisState (P : HospitalParams) (Gam : ℝ) (b : LinBasis) :
    stateToVec (basisState P Gam b) = basisVec P Gam b := stateToVec_vecToState P b.comb _
/-- The 16 enumerated extreme-point candidate `FluidState`s for Combinations `9`–`16`. -/
noncomputable def extPts9to16 (P : HospitalParams) (Gam : ℝ) : List FluidState :=
  LinBasis.all.map (basisState P Gam)
lemma extPts9to16_def (P : HospitalParams) (Gam : ℝ) :
    extPts9to16 P Gam = LinBasis.all.map (basisState P Gam) := by rfl
lemma mem_extPts9to16_iff {P : HospitalParams} {Gam : ℝ} {x : FluidState} :
    x ∈ extPts9to16 P Gam ↔ ∃ b : LinBasis, basisState P Gam b = x := by
  simp [extPts9to16, LinBasis.mem_all]

lemma basisMatrix_det_ne_zero {P : HospitalParams} (hP : P.WellPosed) (b : LinBasis) :
    (basisMatrix P b).det ≠ 0 := fun hdet ↦
  let ⟨_, hw0, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := basisMatrix P b)).mpr hdet
  hw0 (basisSysMap_ker_eq_bot_aux hP b (by simpa [basisMatrix, Matrix.toLin'_toMatrix'] using hmul))
lemma basisMatrix_isUnit_det {P : HospitalParams} (hP : P.WellPosed) (b : LinBasis) :
    IsUnit (basisMatrix P b).det := isUnit_iff_ne_zero.mpr (basisMatrix_det_ne_zero hP b)
lemma basisSysMap_basisVec {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) (b : LinBasis) :
    basisSysMap P b (basisVec P Gam b) = basisRhsMap b (modelInputs P Gam) := by
  have hmul : basisMatrix P b *ᵥ basisVec P Gam b = basisRhsMap b (modelInputs P Gam) := by
    rw [basisVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (basisMatrix_isUnit_det hP b),
      Matrix.one_mulVec]
  simpa [basisMatrix, Matrix.toLin'_toMatrix'] using hmul

theorem basisVec_unique {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {b : LinBasis}
    {v : Fin 8 → ℝ} (heq : ∀ i : Fin 8, combEqLin P b.comb i v = combEqRhs P Gam b.comb i)
    (h6 : ∀ k : Fin 4, b.row6Coord = some k → v (k.castAdd 4) = 0)
    (h7 : ∀ k : Fin 4, b.row7Coord = some k → v (k.castAdd 4) = 0) : v = basisVec P Gam b := by
  have hsys : basisSysMap P b v = basisRhsMap b (modelInputs P Gam) := by
    ext i; fin_cases i <;>
      simp only [basisSysMap, basisRhsMap_modelInputs, LinearMap.pi_apply, heq]
    · cases hc : b.row6Coord <;> [simp [heq 6]; simp [h6 _ hc]]
    · cases hc : b.row7Coord <;> [simp [heq 7]; simp [h7 _ hc]]
  exact sub_eq_zero.mp (basisSysMap_ker_eq_bot_aux hP b
    (by rw [map_sub, hsys, basisSysMap_basisVec hP, sub_self]))

lemma basisVec_combEqLin {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) (b : LinBasis)
    (i : Fin 8) : combEqLin P b.comb i (basisVec P Gam b) = combEqRhs P Gam b.comb i := by
  have hi := congrFun (basisSysMap_basisVec hP Gam b) i
  rw [basisSysMap_apply, basisRhsMap_modelInputs] at hi
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi ⊢
  · exact hi
  · exact hi
  · exact hi
  · exact hi
  · exact hi
  · exact hi
  · cases hcf : b.comb.isCFull
    · rw [combEqLin_6_eq_zero hcf, LinearMap.zero_apply, combEqRhs_6, hcf]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · have hc6 : b.row6Coord = none := by
        cases b <;> simp [LinBasis.comb_def, Combination.isCFull_def, LinBasis.row6Coord_def]
          at hcf ⊢
      simp only [hc6, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hi
      exact hi
  · cases hnf : b.comb.isNFull
    · rw [combEqLin_7_eq_zero hnf, LinearMap.zero_apply, combEqRhs_7, hnf]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · have hc7 : b.row7Coord = none := by
        cases b <;> simp [LinBasis.comb_def, Combination.isNFull_def, LinBasis.row7Coord_def]
          at hnf ⊢
      simp only [hc7, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hi
      exact hi

lemma basisVec_row6_eq_zero {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) {b : LinBasis}
    {k : Fin 4} (hk : b.row6Coord = some k) : basisVec P Gam b (k.castAdd 4) = 0 := by
  have hi := congrFun (basisSysMap_basisVec hP Gam b) 6
  rw [basisSysMap_apply, basisRhsMap_modelInputs, hk] at hi; exact hi

lemma basisVec_row7_eq_zero {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) {b : LinBasis}
    {k : Fin 4} (hk : b.row7Coord = some k) : basisVec P Gam b (k.castAdd 4) = 0 := by
  have hi := congrFun (basisSysMap_basisVec hP Gam b) 7
  rw [basisSysMap_apply, basisRhsMap_modelInputs, hk] at hi; exact hi

/-- Linear map expressing `basisVec P Gam b` in `(lam1, lam2*pc, lam2*(1-pc), lam3, Gam)`. -/
noncomputable def basisVecLinear (P : HospitalParams) (b : LinBasis) :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := (Matrix.toLin' (basisMatrix P b)⁻¹).comp (basisRhsMap b)
theorem basisVecLinear_apply (P : HospitalParams) (Gam : ℝ) (b : LinBasis) :
    basisVecLinear P b (modelInputs P Gam) = basisVec P Gam b := by
  simp [basisVecLinear, basisVec, Matrix.toLin'_apply]
lemma basisSysMap_basisVecLinear {P : HospitalParams} (hP : P.WellPosed) (b : LinBasis)
    (y : Fin 5 → ℝ) : basisSysMap P b (basisVecLinear P b y) = basisRhsMap b y := by
  have hmul : basisMatrix P b *ᵥ basisVecLinear P b y = basisRhsMap b y := by
    rw [basisVecLinear, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (basisMatrix_isUnit_det hP b), Matrix.one_mulVec]
  simpa [basisMatrix, Matrix.toLin'_toMatrix'] using hmul
lemma basisVecLinear_eq_of_basisSysMap {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    {y : Fin 5 → ℝ} {v : Fin 8 → ℝ} (h : basisSysMap P b v = basisRhsMap b y) :
    v = basisVecLinear P b y :=
  sub_eq_zero.mp (basisSysMap_ker_eq_bot_aux hP b
    (by rw [map_sub, h, basisSysMap_basisVecLinear hP, sub_self]))
/-- Linear map expressing `objective P (basisState P Gam b)` in the 5 inputs. -/
noncomputable def basisObjLinear (P : HospitalParams) (b : LinBasis) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  (objDual P).comp (basisVecLinear P b)
lemma basisObjLinear_eq_objDual (P : HospitalParams) (b : LinBasis) (y : Fin 5 → ℝ) :
    basisObjLinear P b y = objDual P (basisVecLinear P b y) := by rfl
theorem basisObjLinear_apply (P : HospitalParams) (Gam : ℝ) (b : LinBasis) :
    basisObjLinear P b (modelInputs P Gam) = objective P (basisState P Gam b) := by
  simp [basisObjLinear, basisVecLinear_apply, basisState, ← objDual_vecToState]
/-- Affine map expressing `basisVec P Gam b` as a function of `Gam` (`thm: 9to16space`). -/
noncomputable def basisVecAffineInCap (P : HospitalParams) (b : LinBasis) :
    ℝ →ᵃ[ℝ] (Fin 8 → ℝ) where
  toFun Gam := basisVec P Gam b
  linear := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (basisVecLinear P b ![0, 0, 0, 0, 1])
  map_vadd' p v := by
    change basisVec P (v + p) b = v • basisVecLinear P b ![0, 0, 0, 0, 1] + basisVec P p b
    have h_in : modelInputs P (v + p) = v • ![0, 0, 0, 0, 1] + modelInputs P p := by
      ext i; fin_cases i <;> simp [modelInputs]
    rw [← basisVecLinear_apply, ← basisVecLinear_apply, h_in, map_add, map_smul]
theorem basisVecAffineInCap_apply (P : HospitalParams) (b : LinBasis) (Gam : ℝ) :
    basisVecAffineInCap P b Gam = basisVec P Gam b := by rfl
/-- Affine map expressing `objective P (basisState P Gam b)` as a function of `Gam`. -/
noncomputable def basisObjAffineInCap (P : HospitalParams) (b : LinBasis) : ℝ →ᵃ[ℝ] ℝ :=
  (objDual P).toAffineMap.comp (basisVecAffineInCap P b)
theorem basisObjAffineInCap_apply (P : HospitalParams) (b : LinBasis) (Gam : ℝ) :
    basisObjAffineInCap P b Gam = objective P (basisState P Gam b) := by
  simp [basisObjAffineInCap, basisVecAffineInCap_apply, basisState, ← objDual_vecToState]

/-! ### Extreme Point Characterization & Optimality (`thm: 9to16space`, `lem: 9to16extremepts`) -/

private lemma ker_combEqLin_repo_zero {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {v w : Fin 8 → ℝ}
    (hv : v ∈ combPolytope P Gam c) (hw : ∀ i : Fin 8, combEqLin P c i w = 0)
    (i : Fin 4) (hzi : v (i.natAdd 4) = 0) : w (i.natAdd 4) = 0 := by
  rw [mem_combPolytope_iff] at hv; rcases hv with ⟨heq, hnn, hlt⟩
  let S : Finset (Fin 4) := Finset.univ.filter fun j ↦ v (j.natAdd 4) = 0
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
  have hrow_full (j : Fin 4) (hj : j ∈ S) :
      (j = 0 → c.isHpedFull = true) ∧ (j = 1 → c.isCFull = true) ∧
      (j = 2 → c.isNFull = true) ∧ j ≠ 3 := by
    have hvj : v (j.natAdd 4) = 0 := (Finset.mem_filter.mp hj).2
    refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_, fun hj2 ↦ ?_, fun hj3 ↦ ?_⟩
    · subst hj0; cases h : c.isHpedFull; swap; { rfl }; exfalso
      have hs0 := hlt 0; rw [combSlackLin_0, combSlackRhs_0] at hs0
      have he0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0] at he0; change v 4 = 0 at hvj
      rw [hvj] at hs0 he0
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [h, hcf, hnf, Bool.false_eq_true, ↓reduceIte, combEqRhs_0] at hs0 he0
      all_goals linarith only [hs0, he0, hP.lam1_pos,
        mul_nonneg hP.d21_nonneg (add_nonneg (hnn 5) (hnn 6))]
    · subst hj1; cases h : c.isCFull; swap; { rfl }; exfalso
      have hs1 := hlt 1; rw [combSlackLin_1, combSlackRhs_1] at hs1
      have he1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1] at he1
      simp only [h, Bool.false_eq_true, ↓reduceIte, combEqRhs_1] at hs1 he1; change v 5 = 0 at hvj
      rw [hvj] at hs1 he1
      linarith only [hs1, he1, mul_nonneg (add_nonneg (mul_nonneg hP.d12_nonneg (hnn 4))
        (mul_nonneg hP.d32_nonneg (hnn 7))) hP.pc_pos.le]
    · subst hj2; cases h : c.isNFull; swap; { rfl }; exfalso
      have hs2 := hlt 2; rw [combSlackLin_2, combSlackRhs_2] at hs2
      have he2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2] at he2
      simp only [h, Bool.false_eq_true, ↓reduceIte, combEqRhs_2] at hs2 he2; change v 6 = 0 at hvj
      rw [hvj] at hs2 he2
      linarith only [hs2, he2, mul_nonneg (add_nonneg (mul_nonneg hP.d12_nonneg (hnn 4))
        (mul_nonneg hP.d32_nonneg (hnn 7))) (sub_nonneg.mpr hP.pc_lt_one.le)]
    · subst hj3; have hs0 := hlt 0; rw [combSlackLin_0, combSlackRhs_0] at hs0
      have he3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3] at he3
      have he5 := heq 5; rw [combEqLin_5] at he5; change v 7 = 0 at hvj; rw [hvj] at hs0 he3
      cases h : c.isHpedFull <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, combEqRhs_3, combEqRhs_5] at hs0 he3 he5
      · simp only [mul_zero, add_zero] at he3
        linarith only [he3, he5, hP.lam3_pos,
          mul_nonneg hP.d23_nonneg (add_nonneg (hnn 5) (hnn 6))]
      · simp only [mul_zero, add_zero] at hs0 he3
        linarith only [hs0, he3, mul_nonneg hP.d23_nonneg (add_nonneg (hnn 5) (hnn 6))]
  have hv_mzero : ∀ j ∈ S, (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) j = 0 := by
    intro j hj; have hvj : v (j.natAdd 4) = 0 := (Finset.mem_filter.mp hj).2
    have hf := hrow_full j hj; fin_cases j <;> dsimp at hvj hf ⊢
    · have h := hf.1 rfl; have e0 := heq 0; have e5 := heq 5
      rw [combEqLin_0] at e0; rw [combEqLin_5] at e5
      simp only [h, ↓reduceIte, combEqRhs_0, combEqRhs_5] at e0 e5; rw [hvj] at e5
      linarith only [e0, e5]
    · have h := hf.2.1 rfl; have e1 := heq 1; have e6 := heq 6
      rw [combEqLin_1] at e1; rw [combEqLin_6] at e6
      simp only [h, ↓reduceIte, combEqRhs_1, combEqRhs_6] at e1 e6; rw [hvj] at e6
      linarith only [e1, e6]
    · have h := hf.2.2.1 rfl; have e2 := heq 2; have e7 := heq 7
      rw [combEqLin_2] at e2; rw [combEqLin_7] at e7
      simp only [h, ↓reduceIte, combEqRhs_2, combEqRhs_7] at e2 e7; rw [hvj] at e7
      linarith only [e2, e7]
    · exact False.elim (hf.2.2.2 rfl)
  have hZ := Matrix.isZMatrix_iff.mp (repoMatrixFree_isZMatrix hP)
  have hv_off (j k : Fin 4) (hj : j ∈ S) (hk : k ∉ S) : repoMatrixFree P j k = 0 := by
    have hvk_pos : 0 < v (k.natAdd 4) := lt_of_le_of_ne (hnn _)
      fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm⟩)
    have hvj : v (j.natAdd 4) = 0 := (Finset.mem_filter.mp hj).2
    have hsum : ∑ l ∈ Finset.univ.erase j, (-repoMatrixFree P j l) * v (l.natAdd 4) = 0 := by
      have hm := hv_mzero j hj; rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hm
      have hdiag : repoMatrixFree P j j * ![v 4, v 5, v 6, v 7] j = 0 := by
        have : ![v 4, v 5, v 6, v 7] j = v (j.natAdd 4) := by fin_cases j <;> rfl
        rw [this, hvj, mul_zero]
      have heq_s : ∑ l ∈ Finset.univ.erase j, repoMatrixFree P j l * ![v 4, v 5, v 6, v 7] l =
          -∑ l ∈ Finset.univ.erase j, (-repoMatrixFree P j l) * v (l.natAdd 4) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have : ![v 4, v 5, v 6, v 7] l = v (l.natAdd 4) := by fin_cases l <;> rfl
        rw [this]; ring
      linarith only [hm, hdiag, heq_s]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦
      mul_nonneg (neg_nonneg.mpr (hZ (Finset.mem_erase.mp hl).1.symm)) (hnn _)).mp hsum k
      (Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ hj), Finset.mem_univ k⟩)
    exact neg_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hvk_pos.ne')
  have hw_diag : ∀ j ∈ S, repoMatrixFree P j j * |w (j.natAdd 4)| ≤
      ∑ k ∈ S.erase j, (-repoMatrixFree P j k) * |w (k.natAdd 4)| := by
    intro j hj; have hf := hrow_full j hj
    have hw0 := hw 0; rw [combEqLin_0] at hw0; have hw1 := hw 1; rw [combEqLin_1] at hw1
    have hw2 := hw 2; rw [combEqLin_2] at hw2; have hw5 := hw 5; rw [combEqLin_5] at hw5
    have hw6 := hw 6; rw [combEqLin_6] at hw6; have hw7 := hw 7; rw [combEqLin_7] at hw7
    have hsum_all : (∑ k ∈ S.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4)) =
        ∑ k ∈ Finset.univ.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4) :=
      Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun k hk hkS ↦ by
        simp [hv_off j k hj fun h ↦ hkS (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, h⟩)]
    have hmul_erase : (repoMatrixFree P *ᵥ ![w 4, w 5, w 6, w 7]) j =
        repoMatrixFree P j j * w (j.natAdd 4) -
          ∑ k ∈ Finset.univ.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4) := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hwj : ![w 4, w 5, w 6, w 7] j = w (j.natAdd 4) := by fin_cases j <;> rfl
      rw [hwj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      have : ![w 4, w 5, w 6, w 7] k = w (k.natAdd 4) := by fin_cases k <;> rfl
      rw [this]; ring
    have hstep (b : ℝ) (hb : 0 ≤ b) (heq_j : (repoMatrixFree P j j + b) * w (j.natAdd 4) =
        ∑ k ∈ Finset.univ.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4)) :
        repoMatrixFree P j j * |w (j.natAdd 4)| ≤
          |∑ k ∈ S.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4)| := by
      calc repoMatrixFree P j j * |w (j.natAdd 4)|
          ≤ (repoMatrixFree P j j + b) * |w (j.natAdd 4)| := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right hb) (abs_nonneg _)
        _ = |(repoMatrixFree P j j + b) * w (j.natAdd 4)| :=
            mul_abs_eq_abs_mul (by linarith [repoMatrixFree_diag_pos hP j])
        _ = |∑ k ∈ S.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4)| := by
            rw [heq_j, hsum_all]
    have hdiag_le : repoMatrixFree P j j * |w (j.natAdd 4)| ≤
        |∑ k ∈ S.erase j, (-repoMatrixFree P j k) * w (k.natAdd 4)| := by
      fin_cases j <;> dsimp at hf
      · have h := hf.1 rfl; simp only [h, ↓reduceIte] at hw5
        exact hstep P.b1 hP.b1_nonneg
          (by dsimp at hmul_erase ⊢; linarith only [hw0, hw5, hmul_erase])
      · have h := hf.2.1 rfl; simp only [h, ↓reduceIte] at hw6
        exact hstep P.b2 hP.b2_nonneg
          (by dsimp at hmul_erase ⊢; linarith only [hw1, hw6, hmul_erase])
      · have h := hf.2.2.1 rfl; simp only [h, ↓reduceIte] at hw7
        exact hstep P.b2 hP.b2_nonneg
          (by dsimp at hmul_erase ⊢; linarith only [hw2, hw7, hmul_erase])
      · exact False.elim (hf.2.2.2 rfl)
    refine hdiag_le.trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
    rw [abs_mul, abs_of_nonneg (neg_nonneg.mpr (hZ (Finset.mem_erase.mp hk).1.symm))]
  let g (j k : Fin 4) : ℝ := if j = k then 0 else (-repoMatrixFree P j k) * |w (k.natAdd 4)|
  have hsum_le : ∑ j ∈ S, repoMatrixFree P j j * |w (j.natAdd 4)| ≤
      ∑ k ∈ S, (∑ j ∈ S.erase k, (-repoMatrixFree P j k)) * |w (k.natAdd 4)| :=
    calc ∑ j ∈ S, repoMatrixFree P j j * |w (j.natAdd 4)|
        ≤ ∑ j ∈ S, ∑ k ∈ S.erase j, (-repoMatrixFree P j k) * |w (k.natAdd 4)| :=
          Finset.sum_le_sum hw_diag
      _ = ∑ j ∈ S, ∑ k ∈ S, g j k := Finset.sum_congr rfl fun j hj ↦ by
          rw [← Finset.add_sum_erase S (g j) hj]; simp only [g, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_right (Finset.mem_erase.mp hk).1.symm).symm
      _ = ∑ k ∈ S, ∑ j ∈ S, g j k := Finset.sum_comm
      _ = ∑ k ∈ S, (∑ j ∈ S.erase k, (-repoMatrixFree P j k)) * |w (k.natAdd 4)| :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [← Finset.add_sum_erase S (fun j ↦ g j k) hk]
            simp only [g, ↓reduceIte, zero_add, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
  have hpos_coeff : ∀ k ∈ S,
      0 < repoMatrixFree P k k - ∑ j ∈ S.erase k, (-repoMatrixFree P j k) := fun k _ ↦ by
    have hdom := (Matrix.isStrictlyColDiagDominant_iff.mp
      (repoMatrixFree_isStrictlyColDiagDominant hP)) k
    rw [Matrix.offDiagColSum_def, Real.norm_of_nonneg (repoMatrixFree_diag_pos hP k).le] at hdom
    have hsub : ∑ j ∈ S.erase k, (-repoMatrixFree P j k) ≤
        ∑ j ∈ Finset.univ.erase k, ‖repoMatrixFree P j k‖ :=
      (Finset.sum_congr rfl fun j hj ↦
        (Real.norm_of_nonpos (hZ (Finset.mem_erase.mp hj).1)).symm).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun _ _ _ ↦ norm_nonneg _)
    linarith
  have hdiff_le : ∑ k ∈ S, (repoMatrixFree P k k - ∑ j ∈ S.erase k, (-repoMatrixFree P j k)) *
      |w (k.natAdd 4)| ≤ 0 := by simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
  have hdiff_eq : ∑ k ∈ S, (repoMatrixFree P k k - ∑ j ∈ S.erase k, (-repoMatrixFree P j k)) *
      |w (k.natAdd 4)| = 0 := le_antisymm hdiff_le (Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hpos_coeff k hk).le (abs_nonneg _))
  exact abs_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    mul_nonneg (hpos_coeff k hk).le (abs_nonneg _)).mp hdiff_eq i hiS)).resolve_left
    (hpos_coeff i hiS).ne')

private lemma exists_ker_of_finrank_le_seven (f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ)) :
    ∃ w : Fin 8 → ℝ, w ≠ 0 ∧ f w = 0 := by
  have hcard : Module.finrank ℝ (Fin 8 → ℝ) = 8 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 7 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hker : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have := LinearMap.finrank_range_add_finrank_ker f; omega
  have hne : LinearMap.ker f ≠ ⊥ := fun h ↦ by rw [h] at hker; simp at hker
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, hw0, LinearMap.mem_ker.mp hw⟩

theorem basisVec_mem_extremePoints {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {b : LinBasis} (hmem : basisVec P Gam b ∈ combClosedPolytope P Gam b.comb) :
    basisVec P Gam b ∈ Set.extremePoints ℝ (combClosedPolytope P Gam b.comb) := by
  rw [combClosedPolytope_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
  refine ⟨by rwa [← combClosedPolytope_eq_polyhedron], fun w hw ↦ ?_⟩
  rw [mem_combClosedPolytope_iff] at hmem
  have hrow (i : Fin 8) : combEqLin P b.comb i w = 0 := by
    simpa using hw (.inl (i, true)) (by simpa [TauCeti.mem_activeSet] using hmem.1 i)
  have hsys : basisSysMap P b w = 0 := by
    have hcoord (idx : Fin 8) (k : Fin 4) (hbi : basisSysMap P b w idx = w (k.castAdd 4))
        (hzero : basisVec P Gam b (k.castAdd 4) = 0) : basisSysMap P b w idx = 0 := by
      rw [hbi]; simpa using hw (.inr (.inl (k.castAdd 4)))
        (by simpa [TauCeti.mem_activeSet] using hzero)
    ext i; fin_cases i
    all_goals try first
      | exact hrow 0 | exact hrow 1 | exact hrow 2 | exact hrow 3 | exact hrow 4 | exact hrow 5
    · change basisSysMap P b w 6 = 0; cases hc : b.row6Coord with
      | none => simpa [basisSysMap, hc] using hrow 6
      | some k =>
        exact hcoord 6 k (by simp [basisSysMap, hc])
          (by simpa [basisSysMap, hc, basisRhsMap_modelInputs] using
            congrFun (basisSysMap_basisVec hP Gam b) 6)
    · change basisSysMap P b w 7 = 0; cases hc : b.row7Coord with
      | none => simpa [basisSysMap, hc] using hrow 7
      | some k =>
        exact hcoord 7 k (by simp [basisSysMap, hc])
          (by simpa [basisSysMap, hc, basisRhsMap_modelInputs] using
            congrFun (basisSysMap_basisVec hP Gam b) 7)
  exact basisSysMap_ker_eq_bot_aux hP b hsys

/-- **Lemma `lem: 9to16extremepts` (Table 3)**: every extreme point of
`combClosedPolytope P Gam c` where no slack efficiency hits `1` equals one of the exact
enumerated basis points (`1, 2, 2, 3, 1, 2, 2, 3` respectively for `c9`–`c16`). -/
theorem mem_extremePoints_eq_basisVec {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ} (hc : c.IsLinComb)
    (hext : v ∈ Set.extremePoints ℝ (combClosedPolytope P Gam c))
    (hsl : ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v) :
    ∃ b ∈ LinBasis.ofComb c, v = basisVec P Gam b := by
  rw [combClosedPolytope_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff] at hext
  rcases hext with ⟨hv_poly, hker⟩
  rw [← combClosedPolytope_eq_polyhedron, mem_combClosedPolytope_iff] at hv_poly
  have hv_strict : v ∈ combPolytope P Gam c :=
    mem_combPolytope_iff.mpr ⟨hv_poly.1, hv_poly.2.1, hsl⟩
  have hker_cap : ∀ w : Fin 8 → ℝ, (∀ i : Fin 8, combEqLin P c i w = 0) →
      (∀ k : Fin 4, v (k.castAdd 4) = 0 → w (k.castAdd 4) = 0) → w = 0 := by
    intro w hweq hwz; refine hker w fun j hj ↦ ?_; rw [TauCeti.mem_activeSet] at hj
    rcases j with ⟨i, false | true⟩ | i | k
    · simp [hweq i]
    · simpa using hweq i
    · rcases lt_or_ge i.1 4 with hi | hi
      · simpa [show Fin.castAdd 4 ⟨i.1, hi⟩ = i from Fin.ext rfl] using
          hwz ⟨i.1, hi⟩ (by simpa using hj)
      · have hi' : i = Fin.natAdd 4 (⟨i.1 - 4, by omega⟩ : Fin 4) := by simp [Fin.ext_iff]; omega
        rw [hi']; simp only [combPolyDual_inr_inl, LinearMap.proj_apply]
        exact ker_combEqLin_repo_zero hP hv_strict hweq ⟨i.1 - 4, by omega⟩
          (by rw [← hi']; simpa using hj)
    · rw [combPolyDual_inr_inr, combPolyRhs_inr_inr] at hj; exact absurd hj (hsl k).ne'
  have hv0_pos : c.isHpedFull = true → 0 < v 0 := fun hhf ↦ by
    have h5 := hv_poly.1 5; rw [combEqLin_5] at h5
    simp only [combEqRhs_5, hhf, ↓reduceIte] at h5
    cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
      simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h5 <;>
      linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg (hv_poly.2.1 4),
        mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) (hv_poly.2.1 2),
        mul_nonneg (mul_nonneg (tauN_pos hP).le hP.d21_nonneg) (hv_poly.2.1 3)]
  have hv2_pos : c.isCFull = true → 0 < v 2 := fun hcf ↦ by
    have h6 := hv_poly.1 6; rw [combEqLin_6] at h6
    simp only [combEqRhs_6, hcf, ↓reduceIte] at h6
    linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg (hv_poly.2.1 5)]
  have hv3_pos : c.isNFull = true → 0 < v 3 := fun hnf ↦ by
    have h7 := hv_poly.1 7; rw [combEqLin_7] at h7
    simp only [combEqRhs_7, hnf, ↓reduceIte] at h7
    linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
      mul_nonneg hP.b2_nonneg (hv_poly.2.1 6)]
  have sb (b : LinBasis) (hbc : b.comb = c)
      (h6 : b.row6Coord.elim True fun k ↦ v (k.castAdd 4) = 0)
      (h7 : b.row7Coord.elim True fun k ↦ v (k.castAdd 4) = 0) :
      ∃ b' ∈ LinBasis.ofComb c, v = basisVec P Gam b' :=
    ⟨b, LinBasis.mem_ofComb_iff.mpr hbc, basisVec_unique hP (hbc ▸ hv_poly.1)
      (fun k hk ↦ by rw [hk] at h6; exact h6) (fun k hk ↦ by rw [hk] at h7; exact h7)⟩
  have no_ker {c' : Combination} (hc' : c' = c) (r6 : Module.Dual ℝ (Fin 8 → ℝ))
      (hweq_of : ∀ w, (∀ i : Fin 8, i.1 < 6 → combEqLin P c' i w = 0) → r6 w = 0 →
        ∀ i : Fin 8, combEqLin P c' i w = 0)
      (hw0z : ∀ w, (∀ i : Fin 8, combEqLin P c' i w = 0) → r6 w = 0 → v 0 = 0 → w 0 = 0)
      (hw1z : ∀ w, (∀ i : Fin 8, combEqLin P c' i w = 0) → r6 w = 0 → v 1 = 0 → w 1 = 0)
      (hw2z : ∀ w, (∀ i : Fin 8, combEqLin P c' i w = 0) → r6 w = 0 → v 2 = 0 → w 2 = 0)
      (hw3z : ∀ w, (∀ i : Fin 8, combEqLin P c' i w = 0) → r6 w = 0 → v 3 = 0 → w 3 = 0) :
      ∃ b' ∈ LinBasis.ofComb c, v = basisVec P Gam b' := by
    subst hc'
    let g : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := LinearMap.pi fun i ↦
      if h : i.1 < 6 then combEqLin P c' ⟨i.1, by omega⟩ else r6
    obtain ⟨w, hw0, hgw⟩ := exists_ker_of_finrank_le_seven g
    have h05 : ∀ i : Fin 8, i.1 < 6 → combEqLin P c' i w = 0 := fun i hi ↦ by
      have := congrFun hgw ⟨i.1, by omega⟩
      have hi' : (⟨i.1, by omega⟩ : Fin 8) = i := Fin.ext rfl
      simpa [g, hi, hi'] using this
    have hr6 : r6 w = 0 := by simpa [g] using congrFun hgw 6
    have hweq := hweq_of w h05 hr6
    refine absurd (hker_cap w hweq fun k ↦ ?_) hw0
    fin_cases k <;> dsimp <;> [exact hw0z w hweq hr6; exact hw1z w hweq hr6;
      exact hw2z w hweq hr6; exact hw3z w hweq hr6]
  have no_ker67 {c' : Combination} (hc' : c' = c) (hc6 : c'.isCFull = false)
      (hc7 : c'.isNFull = false) (r6 : Module.Dual ℝ (Fin 8 → ℝ)) :=
    no_ker hc' r6 fun w h05 _ i ↦ by
      fin_cases i <;> dsimp <;> first | exact h05 _ (by decide) |
        simp [combEqLin_6_eq_zero hc6] | simp [combEqLin_7_eq_zero hc7]
  have hw1_hped (w : Fin 8 → ℝ) (hhf : c.isHpedFull = false)
      (hweq : ∀ i : Fin 8, combEqLin P c i w = 0) : w 1 = 0 := by
    have := hweq 5; rw [combEqLin_5] at this; simpa [hhf] using this
  rw [Combination.isLinComb_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sb .b9 rfl trivial trivial
  · by_cases hv2 : v 2 = 0
    · exact sb .b10a rfl hv2 trivial
    · by_cases hv1 : v 1 = 0
      · exact sb .b10b rfl hv1 trivial
      · exact no_ker rfl (combEqLin P .c10 7) (fun w h05 hr6 i ↦ by
            fin_cases i <;> dsimp <;> first | exact h05 _ (by decide) |
              simp [combEqLin_6_eq_zero (c := .c10) (by simp [Combination.isCFull_def])] |
              exact hr6)
          (fun _ _ _ h ↦ absurd h (hv0_pos (by simp [Combination.isHpedFull_def])).ne')
          (fun _ _ _ h ↦ absurd h hv1) (fun _ _ _ h ↦ absurd h hv2)
          (fun _ _ _ h ↦ absurd h (hv3_pos (by simp [Combination.isNFull_def])).ne')
  · by_cases hv3 : v 3 = 0
    · exact sb .b11a rfl trivial hv3
    · by_cases hv1 : v 1 = 0
      · exact sb .b11b rfl trivial hv1
      · exact no_ker rfl (combEqLin P .c11 6) (fun w h05 hr6 i ↦ by
            fin_cases i <;> dsimp <;> first | exact h05 _ (by decide) | exact hr6 |
              simp [combEqLin_7_eq_zero (c := .c11) (by simp [Combination.isNFull_def])])
          (fun _ _ _ h ↦ absurd h (hv0_pos (by simp [Combination.isHpedFull_def])).ne')
          (fun _ _ _ h ↦ absurd h hv1)
          (fun _ _ _ h ↦ absurd h (hv2_pos (by simp [Combination.isCFull_def])).ne')
          (fun _ _ _ h ↦ absurd h hv3)
  · by_cases hv23 : v 2 = 0 ∧ v 3 = 0
    · exact sb .b12a rfl hv23.1 hv23.2
    · by_cases hv12 : v 1 = 0 ∧ v 2 = 0
      · exact sb .b12c rfl hv12.1 hv12.2
      · by_cases hv13 : v 1 = 0 ∧ v 3 = 0
        · exact sb .b12b rfl hv13.1 hv13.2
        · let r6 : Module.Dual ℝ (Fin 8 → ℝ) := if v 1 = 0 then LinearMap.proj 1 else
            if v 2 = 0 then LinearMap.proj 2 else if v 3 = 0 then LinearMap.proj 3 else 0
          exact no_ker67 rfl (by simp [Combination.isCFull_def])
            (by simp [Combination.isNFull_def]) r6
            (fun _ _ _ h ↦ absurd h (hv0_pos (by simp [Combination.isHpedFull_def])).ne')
            (fun w _ hr6 h1 ↦ by simpa [r6, h1] using hr6)
            (fun w _ hr6 h2 ↦ by
              have h1 : v 1 ≠ 0 := fun h ↦ hv12 ⟨h, h2⟩; simpa [r6, h1, h2] using hr6)
            (fun w _ hr6 h3 ↦ by
              have h1 : v 1 ≠ 0 := fun h ↦ hv13 ⟨h, h3⟩
              have h2 : v 2 ≠ 0 := fun h2 ↦ hv23 ⟨h2, h3⟩; simpa [r6, h1, h2, h3] using hr6)
  · exact sb .b13 rfl trivial trivial
  · by_cases hv2 : v 2 = 0
    · exact sb .b14a rfl hv2 trivial
    · by_cases hv0 : v 0 = 0
      · exact sb .b14b rfl hv0 trivial
      · exact no_ker rfl (combEqLin P .c14 7) (fun w h05 hr6 i ↦ by
            fin_cases i <;> dsimp <;> first | exact h05 _ (by decide) |
              simp [combEqLin_6_eq_zero (c := .c14) (by simp [Combination.isCFull_def])] |
              exact hr6)
          (fun _ _ _ h ↦ absurd h hv0)
          (fun w hw _ _ ↦ hw1_hped w (by simp [Combination.isHpedFull_def]) hw)
          (fun _ _ _ h ↦ absurd h hv2)
          (fun _ _ _ h ↦ absurd h (hv3_pos (by simp [Combination.isNFull_def])).ne')
  · by_cases hv3 : v 3 = 0
    · exact sb .b15a rfl trivial hv3
    · by_cases hv0 : v 0 = 0
      · exact sb .b15b rfl trivial hv0
      · exact no_ker rfl (combEqLin P .c15 6) (fun w h05 hr6 i ↦ by
            fin_cases i <;> dsimp <;> first | exact h05 _ (by decide) | exact hr6 |
              simp [combEqLin_7_eq_zero (c := .c15) (by simp [Combination.isNFull_def])])
          (fun _ _ _ h ↦ absurd h hv0)
          (fun w hw _ _ ↦ hw1_hped w (by simp [Combination.isHpedFull_def]) hw)
          (fun _ _ _ h ↦ absurd h (hv2_pos (by simp [Combination.isCFull_def])).ne')
          (fun _ _ _ h ↦ absurd h hv3)
  · by_cases hv23 : v 2 = 0 ∧ v 3 = 0
    · exact sb .b16a rfl hv23.1 hv23.2
    · by_cases hv02 : v 0 = 0 ∧ v 2 = 0
      · exact sb .b16c rfl hv02.1 hv02.2
      · by_cases hv03 : v 0 = 0 ∧ v 3 = 0
        · exact sb .b16b rfl hv03.1 hv03.2
        · let r6 : Module.Dual ℝ (Fin 8 → ℝ) := if v 0 = 0 then LinearMap.proj 0 else
            if v 2 = 0 then LinearMap.proj 2 else if v 3 = 0 then LinearMap.proj 3 else 0
          exact no_ker67 rfl (by simp [Combination.isCFull_def])
            (by simp [Combination.isNFull_def]) r6
            (fun w _ hr6 h0 ↦ by simpa [r6, h0] using hr6)
            (fun w hw _ _ ↦ hw1_hped w (by simp [Combination.isHpedFull_def]) hw)
            (fun w _ hr6 h2 ↦ by
              have h0 : v 0 ≠ 0 := fun h ↦ hv02 ⟨h, h2⟩; simpa [r6, h0, h2] using hr6)
            (fun w _ hr6 h3 ↦ by
              have h0 : v 0 ≠ 0 := fun h ↦ hv03 ⟨h, h3⟩
              have h2 : v 2 ≠ 0 := fun h2 ↦ hv23 ⟨h2, h3⟩; simpa [r6, h0, h2, h3] using hr6)

/-- **Theorem `thm: 9to16space`**: any affine objective over a nonempty `combClosedPolytope`
attains its minimum at an extreme point in `Set.extremePoints ℝ`. -/
theorem exists_min_extremePoint_of_affine {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} (hne : (combClosedPolytope P Gam c).Nonempty)
    (L : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ v ∈ Set.extremePoints ℝ (combClosedPolytope P Gam c),
      ∀ y ∈ combClosedPolytope P Gam c, L v ≤ L y := by
  have hpoly : Convex.IsPolytope (combClosedPolytope P Gam c) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (combClosedPolytope_isCompactPolyhedron hP hne)).2
  have hhull := hpoly.convexHull_extremePoints
  have hext_ne : ((combClosedPolytope P Gam c).extremePoints ℝ).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, convexHull_empty] at hhull
    obtain ⟨x, hx⟩ := hne; rw [hhull] at hx; exact hx
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image _ L hpoly.extremePoints_finite hext_ne
  refine ⟨v, hv, fun y hy ↦ ?_⟩; rw [hhull] at hy
  exact convexHull_min (fun z hz ↦ hmin z hz) ((convex_Ici (L v)).affine_preimage L) hy

/-- Single-period `objective` attains its minimum on `combClosedPolytope P Gam c` at an
extreme point. -/
theorem exists_min_extremePoint_objective {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} (hne : (combClosedPolytope P Gam c).Nonempty) :
    ∃ v ∈ Set.extremePoints ℝ (combClosedPolytope P Gam c),
      ∀ y ∈ combClosedPolytope P Gam c, objDual P v ≤ objDual P y :=
  exists_min_extremePoint_of_affine hP hne (objDual P).toAffineMap

/-- If an extreme point of `combClosedPolytope P Gam c` has no slack efficiency hitting `1`,
then it equals a Table 3 basis state in `extPts9to16 P Gam`. -/
theorem exists_min_basisState_of_strict {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} (hc : c.IsLinComb)
    {v : Fin 8 → ℝ} (hv : v ∈ Set.extremePoints ℝ (combClosedPolytope P Gam c))
    (hsl : ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v) :
    ∃ b ∈ LinBasis.ofComb c, v = basisVec P Gam b ∧
      basisState P Gam b ∈ extPts9to16 P Gam ∧
      c.IsFeasibleIn P Gam (basisState P Gam b) ∧
      (basisState P Gam b).totalCap = Gam := by
  obtain ⟨b, hb, rfl⟩ := mem_extremePoints_eq_basisVec hP hc hv hsl
  have hbc : b.comb = c := LinBasis.mem_ofComb_iff.mp hb
  have hv_mem := extremePoints_subset hv
  rw [mem_combClosedPolytope_iff] at hv_mem
  have hfeas := vecToState_isFeasibleIn hP hc (mem_combPolytope_iff.mpr ⟨hv_mem.1, hv_mem.2.1, hsl⟩)
  refine ⟨b, hb, rfl, List.mem_map.mpr ⟨b, by cases b <;> simp [LinBasis.all], rfl⟩, ?_⟩
  exact ⟨by simpa [basisState, hbc] using hfeas.1, by simpa [basisState, hbc] using hfeas.2⟩

end

end Papers.arxiv_2207_05016
