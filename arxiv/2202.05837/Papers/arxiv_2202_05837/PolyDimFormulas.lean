module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Space Dimensions, 2D/3D/4D DoF Formulas, and the 4D Face-Tetrahedron Erratum

Formalizes the signed polynomial space dimension `dimPoly`, exact degree-of-freedom counting
identities in dimensions 2, 3, and 4, discrepancy analysis and repair for the 4D face-tetrahedron
polynomial formula, and `SimplexBaryIndex` in `arXiv:2202.05837`.

## Main declarations

* `Papers.arxiv_2202_05837.dimPoly`: signed polynomial space dimension $\dim P_d^{(n)}$, linked
  to `Module.polyFunSubmodule` via `finrank_polyFunSubmodule_eq_dimPoly`.
* `Papers.arxiv_2202_05837.dof2Vertex`, `dof2Edge`, `dof2Tri`, `dof2Total`,
  `dof2Total_eq_dimPoly`: 2D Bramble--Ženíšek counts and dimension match for $k \ge 4r + 1$.
* `Papers.arxiv_2202_05837.dof3Vertex`, `dof3Edge`, `dof3Face`, `dof3FaceNat`, `dof3Tet`,
  `dof3TetNat`, `dof3Total`, `dof3Total_eq_dimPoly`: 3D $C^m$-$P_k^{(3)}$ counts
  (`(2.1)`--`(2.5)`).
* `Papers.arxiv_2202_05837.dof4Vertex`, `dof4Edge`, `dof4FaceTri`, `dof4FaceTet`,
  `dof4Simplex`, `dof4Total`, `dof4Total_eq_dimPoly`, `dof4FaceTetPaperSum`,
  `dof4FaceTetPaperPoly`, `dof4TotalPaper`: 4D counts (`(3.1)`--`(3.6)`), repaired `(3.4)`, and
  counterexamples to the unedited `(3.4)` display and polynomial.
* `Papers.arxiv_2202_05837.SimplexBaryIndex`, `simplexBaryIndexEquivPrincipalLattice`,
  `card_simplexBaryIndex`: nonnegative barycentric multi-indices and `PrincipalLattice` bijection.

## Source correspondence

* `main.tex`:
  * Section 1 (lines 88--106): `dof2*`, `dof2Total_eq_dimPoly`.
  * Section 2, `(2.1)`--`(2.5)` (lines 220--271): `dof3*`, `dof3Total_eq_dimPoly`.
  * Section 3, `(3.1)`--`(3.6)` (lines 410--499): `dof4*`, `dof4Total_eq_dimPoly`.

## Formalization Notes

* Section 3, Eq. `(3.4)` (lines 457--461): the compiled sum prints `4 \dim P_{i-1}^{(3)}`
  instead of `4 \dim P_{2m + 2i - 3}^{(3)}` and omits `+ k_1` inside `(4m + 2 - j)`, while the
  polynomial writes `(546 m^2 - 105 m + 4) k_1 / 12` instead of `(534 m^2 - 93 m + 4) k_1 / 12`,
  overcounting by `(m - 1) m (m + 1) k_1` per face-tetrahedron (`5 (m - 1) m (m + 1) k_1`
  globally, e.g. `30` at `m = 2, k_1 = 1, k = 34`).
-/

public section

namespace Papers.arxiv_2202_05837


/-! ### 1. Signed Polynomial Space Dimension -/

/-- Dimension `(n + d).choose d` of degree-`≤ d` `n`-variable polynomials (`0` for `d < 0`). -/
@[nolint defsWithUnderscore]
def dimPoly (n : ℕ) (d : ℤ) : ℕ := if d < 0 then 0 else (n + d.toNat).choose d.toNat

theorem dimPoly_def (n : ℕ) (d : ℤ) :
    dimPoly n d = if d < 0 then 0 else (n + d.toNat).choose d.toNat := by rfl

@[simp, grind =]
theorem dimPoly_of_neg {n : ℕ} {d : ℤ} (hd : d < 0) : dimPoly n d = 0 := by
  rw [dimPoly_def, ite_eq_left_iff]; intro h; exact (h hd).elim

@[simp, grind =]
theorem dimPoly_natCast (n k : ℕ) : dimPoly n (k : ℤ) = (n + k).choose k := by
  rw [dimPoly_def]; split_ifs with h <;> [omega; simp]

theorem finrank_polyFunSubmodule_eq_dimPoly (d k : ℕ) :
    Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) = dimPoly d k := by
  rw [Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin, dimPoly_natCast]

theorem sum_range_dimPoly_natCast (n d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), dimPoly n i = dimPoly (n + 1) d := by
  induction d with
  | zero => simp [dimPoly_def]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, dimPoly_natCast, dimPoly_natCast, dimPoly_natCast,
      show n + 1 + d = n + d + 1 by omega, show n + (d + 1) = n + d + 1 by omega,
      show n + 1 + (d + 1) = n + d + 1 + 1 by omega, Nat.choose_succ_succ (n + d + 1) d, add_comm]

theorem dimPoly_zero_eq {d : ℤ} (hd : 0 ≤ d) : (dimPoly 0 d : ℤ) = 1 := by
  lift d to ℕ using hd; simp

theorem dimPoly_zero_nat (k : ℕ) : dimPoly 0 k = 1 := by simp

theorem dimPoly_one_eq {d : ℤ} (hd : -1 ≤ d) : (dimPoly 1 d : ℤ) = d + 1 := by
  by_cases hneg : d < 0
  · have hd1 : d = -1 := by omega
    subst hd1; simp
  · lift d to ℕ using (by omega)
    rw [dimPoly_natCast, show 1 + d = d + 1 by omega, Nat.choose_succ_self_right]; push_cast; ring

theorem dimPoly_one_nat (k : ℕ) : dimPoly 1 k = k + 1 := by
  have h := dimPoly_one_eq (d := (k : ℤ)) (by omega); omega

theorem two_mul_dimPoly_two {d : ℤ} (hd : -2 ≤ d) :
    2 * (dimPoly 2 d : ℤ) = (d + 1) * (d + 2) := by
  by_cases hneg : d < 0
  · rcases (by omega : d = -2 ∨ d = -1) with rfl | rfl <;> simp
  · lift d to ℕ using (by omega)
    have hd2 := Nat.descFactorial_eq_factorial_mul_choose (d + 2) 2
    rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one,
      show d + 2 - 1 = d + 1 by omega] at hd2
    rw [dimPoly_natCast, add_comm 2 d, Nat.choose_symm_add]; exact_mod_cast hd2.symm

theorem two_mul_dimPoly_two_nat (k : ℕ) : 2 * dimPoly 2 k = (k + 1) * (k + 2) := by
  exact_mod_cast two_mul_dimPoly_two (d := (k : ℤ)) (by omega)

theorem six_mul_dimPoly_three {d : ℤ} (hd : -3 ≤ d) :
    6 * (dimPoly 3 d : ℤ) = (d + 1) * (d + 2) * (d + 3) := by
  by_cases hneg : d < 0
  · rcases (by omega : d = -3 ∨ d = -2 ∨ d = -1) with rfl | rfl | rfl <;> simp
  · lift d to ℕ using (by omega)
    have hd3 := Nat.descFactorial_eq_factorial_mul_choose (d + 3) 3
    rw [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, show d + 3 - 2 = d + 1 by omega,
      show d + 3 - 1 = d + 2 by omega] at hd3
    rw [dimPoly_natCast, add_comm 3 d, Nat.choose_symm_add]
    exact_mod_cast (by linarith : 6 * (d + 3).choose 3 = (d + 1) * (d + 2) * (d + 3))

theorem six_mul_dimPoly_three_nat (k : ℕ) :
    6 * dimPoly 3 k = (k + 1) * (k + 2) * (k + 3) := by
  exact_mod_cast six_mul_dimPoly_three (d := (k : ℤ)) (by omega)

theorem twentyfour_mul_dimPoly_four {d : ℤ} (hd : -4 ≤ d) :
    24 * (dimPoly 4 d : ℤ) = (d + 1) * (d + 2) * (d + 3) * (d + 4) := by
  by_cases hneg : d < 0
  · rcases (by omega : d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1) with rfl | rfl | rfl | rfl <;> simp
  · lift d to ℕ using (by omega)
    have hd4 := Nat.descFactorial_eq_factorial_mul_choose (d + 4) 4
    rw [show (4 : ℕ).factorial = 24 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one, show d + 4 - 3 = d + 1 by omega,
      show d + 4 - 2 = d + 2 by omega, show d + 4 - 1 = d + 3 by omega] at hd4
    rw [dimPoly_natCast, add_comm 4 d, Nat.choose_symm_add]
    exact_mod_cast (by linarith : 24 * (d + 4).choose 4 = (d + 1) * (d + 2) * (d + 3) * (d + 4))

theorem twentyfour_mul_dimPoly_four_nat (k : ℕ) :
    24 * dimPoly 4 k = (k + 1) * (k + 2) * (k + 3) * (k + 4) := by
  exact_mod_cast twentyfour_mul_dimPoly_four (d := (k : ℤ)) (by omega)

/-! ### Private Power-Sum Helpers -/

private lemma sum_range_id_rat (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_rat (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℚ) ^ 2 = ((N : ℚ) - 1) * N * (2 * N - 1) / 6 := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cube_rat (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℚ) ^ 3 = ((N : ℚ) - 1) ^ 2 * (N : ℚ) ^ 2 / 4 := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cubic_rat (N : ℕ) (c₀ c₁ c₂ c₃ : ℚ) :
    ∑ i ∈ Finset.range N, (c₀ + c₁ * (i : ℚ) + c₂ * (i : ℚ) ^ 2 + c₃ * (i : ℚ) ^ 3) =
      N * c₀ + c₁ * ((N : ℚ) * (N - 1) / 2) +
        c₂ * (((N : ℚ) - 1) * N * (2 * N - 1) / 6) +
        c₃ * (((N : ℚ) - 1) ^ 2 * (N : ℚ) ^ 2 / 4) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_id_rat N, sum_range_sq_rat N, sum_range_cube_rat N]

private lemma sum_Icc_two_eq (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.Icc 2 m, f i = (∑ i ∈ Finset.range (m + 1), f i) - f 0 - f 1 := by
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring

private lemma sum_Icc_three_eq (m : ℕ) (hm : 2 ≤ m) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.Icc 3 m, f i = (∑ i ∈ Finset.range (m + 1), f i) - f 0 - f 1 - f 2 := by
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 m))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)]; ring

/-! ### 2. 2D Bramble--Ženíšek Degree-of-Freedom Count Identities -/

/-- Vertex degree-of-freedom count `\dim P_{2r}^{(2)}` for 2D $C^r$-$P_k^{(2)}$. -/
@[nolint defsWithUnderscore]
def dof2Vertex (r : ℕ) : ℕ := dimPoly 2 (2 * r)
/-- Edge degree-of-freedom count for 2D $C^r$-$P_k^{(2)}$. -/
@[nolint defsWithUnderscore]
def dof2Edge (r k : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), dimPoly 1 ((k : ℤ) - 4 * r - 2 + i)
/-- Interior triangle degree-of-freedom count `\dim P_{k - 3r - 3}^{(2)}`
for 2D $C^r$-$P_k^{(2)}$. -/
@[nolint defsWithUnderscore]
def dof2Tri (r k : ℕ) : ℕ := dimPoly 2 ((k : ℤ) - 3 * r - 3)
/-- Total degree-of-freedom count on a triangle for 2D $C^r$-$P_k^{(2)}$. -/
@[nolint defsWithUnderscore]
def dof2Total (r k : ℕ) : ℕ := 3 * dof2Vertex r + 3 * dof2Edge r k + dof2Tri r k
theorem dof2Vertex_def (r : ℕ) : dof2Vertex r = dimPoly 2 (2 * r) := by rfl
theorem dof2Edge_def (r k : ℕ) :
    dof2Edge r k = ∑ i ∈ Finset.range (r + 1), dimPoly 1 ((k : ℤ) - 4 * r - 2 + i) := by rfl
theorem dof2Tri_def (r k : ℕ) : dof2Tri r k = dimPoly 2 ((k : ℤ) - 3 * r - 3) := by rfl
theorem dof2Total_def (r k : ℕ) :
    dof2Total r k = 3 * dof2Vertex r + 3 * dof2Edge r k + dof2Tri r k := by rfl
theorem dof2Vertex_eq_sum (r : ℕ) : dof2Vertex r = ∑ i ∈ Finset.range (2 * r + 1), dimPoly 1 i :=
  (sum_range_dimPoly_natCast 1 (2 * r)).symm

theorem two_mul_dof2Edge (r k₁ : ℕ) :
    2 * (dof2Edge r (4 * r + 1 + k₁) : ℤ) = (r + 1) * (2 * k₁ + r) := by
  have hsum : (dof2Edge r (4 * r + 1 + k₁) : ℤ) = ∑ i ∈ Finset.range (r + 1), ((k₁ : ℤ) + i) := by
    unfold dof2Edge; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dimPoly_one_eq (by omega)]; ring
  have hq : ((dof2Edge r (4 * r + 1 + k₁) : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (r + 1), ((k₁ : ℚ) + 1 * (i : ℚ) + 0 * i ^ 2 + 0 * i ^ 3) := by
    simpa using congrArg (Int.cast : ℤ → ℚ) hsum
  exact_mod_cast (by rw [hq, sum_range_cubic_rat (r + 1)]; push_cast; ring :
    (2 * (dof2Edge r (4 * r + 1 + k₁) : ℤ) : ℚ) = (((r : ℤ) + 1) * (2 * k₁ + r) : ℚ))

theorem dof2Total_eq_dimPoly {r k : ℕ} (hk : 4 * r + 1 ≤ k) : dof2Total r k = dimPoly 2 k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hv : 2 * (dof2Vertex r : ℤ) = (2 * r + 1) * (2 * r + 2) := by
    unfold dof2Vertex; rw [two_mul_dimPoly_two (by omega)]
  have he := two_mul_dof2Edge r k₁
  have ht : 2 * (dof2Tri r (4 * r + 1 + k₁) : ℤ) = (r + k₁ - 1) * (r + k₁) := by
    unfold dof2Tri; rw [two_mul_dimPoly_two (by omega)]; push_cast; ring
  have hdim : 2 * (dimPoly 2 (4 * r + 1 + k₁) : ℤ) = (4 * r + k₁ + 2) * (4 * r + k₁ + 3) := by
    rw [two_mul_dimPoly_two (by omega)]; ring
  exact_mod_cast (by unfold dof2Total; push_cast; linarith :
    (dof2Total r (4 * r + 1 + k₁) : ℤ) = dimPoly 2 (4 * r + 1 + k₁))

theorem dof2Total_two_mul_eq_dimPoly {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    dof2Total (2 * m) k = dimPoly 2 k := dof2Total_eq_dimPoly (r := 2 * m) (by omega)

theorem dof2Edge_four_mul_add_two (m : ℕ) : dof2Edge m (4 * m + 2) = dimPoly 2 m := by
  have h2 := two_mul_dof2Edge m 1; rw [show 4 * m + 1 + 1 = 4 * m + 2 by omega] at h2
  have hd : 2 * (dimPoly 2 m : ℤ) = (m + 1) * (m + 2) := two_mul_dimPoly_two (by omega)
  have hmul : ((m : ℤ) + 1) * (2 * (1 : ℕ) + m) = (m + 1) * (m + 2) := by push_cast; ring
  exact_mod_cast (by linarith : (dof2Edge m (4 * m + 2) : ℤ) = dimPoly 2 m)

theorem dof2Tri_four_mul_add_two (m : ℕ) : dof2Tri m (4 * m + 2) = dimPoly 2 ((m : ℤ) - 1) := by
  unfold dof2Tri; congr 1; push_cast; ring

theorem dof2Tri_four_mul_add_two_of_pos {m : ℕ} (hm : 1 ≤ m) :
    dof2Tri m (4 * m + 2) = dimPoly 2 (m - 1) := by
  rw [dof2Tri_four_mul_add_two, show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, dimPoly_natCast]

/-! ### 3. 3D $C^m$-$P_k^{(3)}$ Degree-of-Freedom Formulas -/

/-- Vertex degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3Vertex (m : ℕ) : ℕ := ∑ i ∈ Finset.range (4 * m + 1), dimPoly 2 i
/-- Edge degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3Edge (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * m + 1), (1 + i) * dimPoly 1 ((k : ℤ) - 8 * m - 2 + i)
/-- Signed face-triangle degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3Face (m k : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (m + 1), (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * i) : ℤ)) -
    3 * (dimPoly 3 ((m : ℤ) - 2) : ℤ)
/-- Natural-number face-triangle degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3FaceNat (m k : ℕ) : ℕ := (dof3Face m k).toNat
/-- Signed interior tetrahedron degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3Tet (m k : ℕ) : ℤ :=
  (dimPoly 3 ((k : ℤ) - 4 * m - 4) : ℤ) - 4 * (dimPoly 3 ((m : ℤ) - 3) : ℤ)
/-- Natural-number interior tetrahedron degree-of-freedom count for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3TetNat (m k : ℕ) : ℕ := (dof3Tet m k).toNat
/-- Total degree-of-freedom count on a tetrahedron for 3D $C^m$-$P_k^{(3)}$. -/
@[nolint defsWithUnderscore]
def dof3Total (m k : ℕ) : ℕ :=
  4 * dof3Vertex m + 6 * dof3Edge m k + 4 * dof3FaceNat m k + dof3TetNat m k

theorem dof3Vertex_def (m : ℕ) : dof3Vertex m = ∑ i ∈ Finset.range (4 * m + 1), dimPoly 2 i := by
  rfl
theorem dof3Edge_def (m k : ℕ) :
    dof3Edge m k = ∑ i ∈ Finset.range (2 * m + 1), (1 + i) * dimPoly 1 ((k : ℤ) - 8 * m - 2 + i) :=
  by rfl
theorem dof3Face_def (m k : ℕ) :
    dof3Face m k = (∑ i ∈ Finset.range (m + 1), (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * i) : ℤ)) -
      3 * (dimPoly 3 ((m : ℤ) - 2) : ℤ) := by
  rfl
theorem dof3FaceNat_def (m k : ℕ) : dof3FaceNat m k = (dof3Face m k).toNat := by rfl
theorem dof3Tet_def (m k : ℕ) :
    dof3Tet m k = (dimPoly 3 ((k : ℤ) - 4 * m - 4) : ℤ) - 4 * (dimPoly 3 ((m : ℤ) - 3) : ℤ) := by
  rfl
theorem dof3TetNat_def (m k : ℕ) : dof3TetNat m k = (dof3Tet m k).toNat := by rfl
theorem dof3Total_def (m k : ℕ) :
    dof3Total m k = 4 * dof3Vertex m + 6 * dof3Edge m k + 4 * dof3FaceNat m k + dof3TetNat m k := by
  rfl

theorem dof3Vertex_eq_dimPoly (m : ℕ) : dof3Vertex m = dimPoly 3 (4 * m) :=
  sum_range_dimPoly_natCast 2 (4 * m)

theorem six_mul_dof3Vertex (m : ℕ) :
    6 * (dof3Vertex m : ℤ) = (4 * m + 1) * (4 * m + 2) * (4 * m + 3) := by
  rw [dof3Vertex_eq_dimPoly, six_mul_dimPoly_three (by omega)]

theorem six_mul_dof3Edge (m k₁ : ℕ) :
    6 * (dof3Edge m (8 * m + 1 + k₁) : ℤ) =
      3 * k₁ * ((2 * m + 1) ^ 2 + (2 * m + 1)) + 2 * ((2 * m + 1) ^ 3 - (2 * m + 1)) := by
  have hsum : (dof3Edge m (8 * m + 1 + k₁) : ℤ) =
      ∑ i ∈ Finset.range (2 * m + 1), ((k₁ : ℤ) + (k₁ + 1) * i + (i : ℤ) ^ 2) := by
    unfold dof3Edge; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dimPoly_one_eq (by omega)]; ring
  have hq : ((dof3Edge m (8 * m + 1 + k₁) : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (2 * m + 1), ((k₁ : ℚ) + (k₁ + 1) * i + 1 * i ^ 2 + 0 * i ^ 3) := by
    simpa using congrArg (Int.cast : ℤ → ℚ) hsum
  exact_mod_cast (by rw [hq, sum_range_cubic_rat (2 * m + 1)]; push_cast; ring :
    (6 * (dof3Edge m (8 * m + 1 + k₁) : ℤ) : ℚ) =
      (3 * k₁ * ((2 * m + 1) ^ 2 + (2 * m + 1)) + 2 * ((2 * m + 1) ^ 3 - (2 * m + 1)) : ℚ))

theorem six_mul_dof3Face_expanded (m k₁ : ℕ) :
    6 * dof3Face m (8 * m + 1 + k₁) =
      3 * (∑ i ∈ Finset.range (m + 1),
        (2 * (m : ℤ) - 1 + k₁ + 2 * i) * (2 * m + k₁ + 2 * i)) - 3 * (m - 1) * m * (m + 1) := by
  unfold dof3Face
  have hsum : 2 * ∑ i ∈ Finset.range (m + 1),
        (dimPoly 2 (((8 * m + 1 + k₁ : ℕ) : ℤ) - 6 * m - 3 + 2 * i) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), (2 * (m : ℤ) - 1 + k₁ + 2 * i) * (2 * m + k₁ + 2 * i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [two_mul_dimPoly_two (by omega)]; push_cast; ring
  have hcorner : 6 * (dimPoly 3 ((m : ℤ) - 2) : ℤ) = (m - 1) * m * (m + 1) := by
    rw [six_mul_dimPoly_three (by omega)]; ring
  linarith

theorem six_mul_dof3Face (m k₁ : ℕ) :
    6 * dof3Face m (8 * m + 1 + k₁) =
      (m + 1) * (3 * (k₁ : ℤ) ^ 2 + 3 * k₁ * (6 * m - 1) + 25 * m ^ 2 - 4 * m) := by
  have hexpq : (6 * dof3Face m (8 * m + 1 + k₁) : ℚ) =
      3 * (∑ i ∈ Finset.range (m + 1), ((2 * (m : ℚ) + k₁ - 1) * (2 * m + k₁) +
        (8 * m + 4 * k₁ - 2) * i + 4 * i ^ 2 + 0 * i ^ 3)) - 3 * (m - 1) * m * (m + 1) := by
    have h := congrArg (Int.cast : ℤ → ℚ) (six_mul_dof3Face_expanded m k₁)
    push_cast at h; rw [h]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact_mod_cast (by rw [hexpq, sum_range_cubic_rat (m + 1)]; push_cast; ring :
    (6 * dof3Face m (8 * m + 1 + k₁) : ℚ) =
      (((m : ℤ) + 1) * (3 * (k₁ : ℤ) ^ 2 + 3 * k₁ * (6 * m - 1) + 25 * m ^ 2 - 4 * m) : ℚ))

theorem dof3Face_nonneg {m k : ℕ} (hk : 8 * m + 1 ≤ k) : 0 ≤ dof3Face m k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk; have h := six_mul_dof3Face m k₁
  have hnonneg : 0 ≤ ((m : ℤ) + 1) *
      (3 * (k₁ : ℤ) ^ 2 + 3 * k₁ * (6 * m - 1) + 25 * m ^ 2 - 4 * m) := by
    rcases m with _ | m
    · rcases k₁ with _ | k₁ <;> [norm_num; (push_cast; nlinarith)]
    · push_cast; nlinarith
  omega

theorem dof3FaceNat_cast {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    (dof3FaceNat m k : ℤ) = dof3Face m k := Int.toNat_of_nonneg (dof3Face_nonneg hk)

theorem six_mul_dof3Tet (m k₁ : ℕ) :
    6 * dof3Tet m (8 * m + 1 + k₁) =
      (4 * m + k₁ - 2) * (4 * m + k₁ - 1) * (4 * m + k₁) - 4 * (m - 2) * (m - 1) * m := by
  unfold dof3Tet
  have h1 : 6 * (dimPoly 3 (((8 * m + 1 + k₁ : ℕ) : ℤ) - 4 * m - 4) : ℤ) =
      (4 * m + k₁ - 2) * (4 * m + k₁ - 1) * (4 * m + k₁) := by
    rw [six_mul_dimPoly_three (by omega)]; push_cast; ring
  have h2 : 6 * (dimPoly 3 ((m : ℤ) - 3) : ℤ) = (m - 2) * (m - 1) * m := by
    rw [six_mul_dimPoly_three (by omega)]; ring
  linarith

theorem dof3Tet_nonneg {m k : ℕ} (hk : 8 * m + 1 ≤ k) : 0 ≤ dof3Tet m k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk; have h := six_mul_dof3Tet m k₁
  have hnonneg : 0 ≤ (4 * (m : ℤ) + k₁ - 2) * (4 * m + k₁ - 1) * (4 * m + k₁) -
      4 * (m - 2) * (m - 1) * m := by
    rcases m with _ | m
    · rcases k₁ with _ | _ | _ | k₁ <;> [norm_num; norm_num; norm_num; (
        calc (0 : ℤ) ≤ ((k₁ : ℤ) + 1) * (k₁ + 2) * (k₁ + 3) := by positivity
          _ = _ := by push_cast; ring)]
    · calc (0 : ℤ) ≤ 24 + 108 * m + 144 * m ^ 2 + 60 * m ^ 3 +
            (26 + 72 * m + 48 * m ^ 2) * k₁ + (9 + 12 * m) * k₁ ^ 2 + k₁ ^ 3 := by positivity
        _ = _ := by push_cast; ring
  omega

theorem dof3TetNat_cast {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    (dof3TetNat m k : ℤ) = dof3Tet m k := Int.toNat_of_nonneg (dof3Tet_nonneg hk)

theorem dof3Total_eq_dimPoly {m k : ℕ} (hk : 8 * m + 1 ≤ k) : dof3Total m k = dimPoly 3 k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk' : 8 * m + 1 ≤ 8 * m + 1 + k₁ := by omega
  have hv := six_mul_dof3Vertex m; have he := six_mul_dof3Edge m k₁
  have hf := six_mul_dof3Face m k₁; have ht := six_mul_dof3Tet m k₁
  have hfc := dof3FaceNat_cast hk'; have htc := dof3TetNat_cast hk'
  have hdim : 6 * (dimPoly 3 (8 * m + 1 + k₁) : ℤ) =
      (8 * m + k₁ + 2) * (8 * m + k₁ + 3) * (8 * m + k₁ + 4) := by
    rw [six_mul_dimPoly_three (by omega)]; ring
  exact_mod_cast (by unfold dof3Total; push_cast; rw [hfc, htc]; linarith :
    (dof3Total m (8 * m + 1 + k₁) : ℤ) = dimPoly 3 (8 * m + 1 + k₁))

/-! ### 4. 4D $C^m$-$P_k^{(4)}$ Degree-of-Freedom Formulas and Errata Verification -/

/-- Vertex degree-of-freedom count `\dim P_{8m}^{(4)}` for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4Vertex (m : ℕ) : ℕ := dimPoly 4 (8 * m)
/-- Edge degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4Edge (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (4 * m + 1), dimPoly 1 ((k : ℤ) - 16 * m - 2 + i) * dimPoly 2 i
/-- Signed face-triangle degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4FaceTri (m k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * m + 1),
    ((dimPoly 1 i : ℤ) * dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * i) -
      3 * dimPoly 1 i * dimPoly 2 ((i : ℤ) - 2))
/-- Natural-number face-triangle degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4FaceTriNat (m k : ℕ) : ℕ := (dof4FaceTri m k).toNat
/-- Repaired signed face-tetrahedron degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4FaceTet (m k : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (m + 1),
    ((dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
      4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ))) -
    6 * ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i,
      ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1))
/-- Natural-number face-tetrahedron degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4FaceTetNat (m k : ℕ) : ℕ := (dof4FaceTet m k).toNat
/-- Signed interior 4-simplex degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4Simplex (m k : ℕ) : ℤ :=
  (dimPoly 4 ((k : ℤ) - 5 * m - 5) : ℤ) - 5 * (dimPoly 4 (4 * (m : ℤ) - 4) : ℤ) -
    10 * ∑ i ∈ Finset.Icc 3 m,
      (dimPoly 2 ((m : ℤ) - i) : ℤ) * (4 * m + ((k : ℤ) - 16 * m - 1) - i + 3)
/-- Natural-number interior 4-simplex degree-of-freedom count for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4SimplexNat (m k : ℕ) : ℕ := (dof4Simplex m k).toNat
/-- Total degree-of-freedom count on a 4-simplex for 4D $C^m$-$P_k^{(4)}$. -/
@[nolint defsWithUnderscore]
def dof4Total (m k : ℕ) : ℕ :=
  5 * dof4Vertex m + 10 * dof4Edge m k + 10 * dof4FaceTriNat m k +
    5 * dof4FaceTetNat m k + dof4SimplexNat m k

theorem dof4Vertex_def (m : ℕ) : dof4Vertex m = dimPoly 4 (8 * m) := by rfl
theorem dof4Edge_def (m k : ℕ) :
    dof4Edge m k =
      ∑ i ∈ Finset.range (4 * m + 1), dimPoly 1 ((k : ℤ) - 16 * m - 2 + i) * dimPoly 2 i := by
  rfl
theorem dof4FaceTri_def (m k : ℕ) :
    dof4FaceTri m k = ∑ i ∈ Finset.range (2 * m + 1),
      ((dimPoly 1 i : ℤ) * dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * i) -
        3 * dimPoly 1 i * dimPoly 2 ((i : ℤ) - 2)) := by
  rfl
theorem dof4FaceTriNat_def (m k : ℕ) : dof4FaceTriNat m k = (dof4FaceTri m k).toNat := by rfl
theorem dof4FaceTet_def (m k : ℕ) :
    dof4FaceTet m k = (∑ i ∈ Finset.range (m + 1),
      ((dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
        4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ))) -
      6 * ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i,
        ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) := by
  rfl
theorem dof4FaceTetNat_def (m k : ℕ) : dof4FaceTetNat m k = (dof4FaceTet m k).toNat := by rfl
theorem dof4Simplex_def (m k : ℕ) :
    dof4Simplex m k =
      (dimPoly 4 ((k : ℤ) - 5 * m - 5) : ℤ) - 5 * (dimPoly 4 (4 * (m : ℤ) - 4) : ℤ) -
        10 * ∑ i ∈ Finset.Icc 3 m,
          (dimPoly 2 ((m : ℤ) - i) : ℤ) * (4 * m + ((k : ℤ) - 16 * m - 1) - i + 3) := by
  rfl
theorem dof4SimplexNat_def (m k : ℕ) : dof4SimplexNat m k = (dof4Simplex m k).toNat := by rfl
theorem dof4Total_def (m k : ℕ) :
    dof4Total m k = 5 * dof4Vertex m + 10 * dof4Edge m k + 10 * dof4FaceTriNat m k +
      5 * dof4FaceTetNat m k + dof4SimplexNat m k := by
  rfl

/-- Unedited display sum for face-tetrahedron DOFs printed in the source paper. -/
@[nolint defsWithUnderscore]
def dof4FaceTetPaperSum (m k : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (m + 1),
    ((dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) : ℤ) - 4 * (dimPoly 3 ((i : ℤ) - 1) : ℤ))) -
    6 * ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i, ((i : ℤ) - j + 1) * (4 * m + 2 - j)

/-- Unedited face-tetrahedron closed-form polynomial printed in the source paper. -/
@[nolint defsWithUnderscore]
def dof4FaceTetPaperPoly (m k₁ : ℕ) : ℤ :=
  ((m + 1 : ℤ) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
    2 * (546 * m ^ 2 - 105 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3)) / 24

/-- Unedited total 4D DOF count obtained by substituting `dof4FaceTetPaperPoly`. -/
@[nolint defsWithUnderscore]
def dof4TotalPaper (m k₁ : ℕ) : ℤ :=
  5 * dof4Vertex m + 10 * dof4Edge m (16 * m + 1 + k₁) +
    10 * dof4FaceTri m (16 * m + 1 + k₁) + 5 * dof4FaceTetPaperPoly m k₁ +
    dof4Simplex m (16 * m + 1 + k₁)

theorem twentyfour_mul_dof4Vertex (m : ℕ) :
    24 * (dof4Vertex m : ℤ) = (8 * m + 1) * (8 * m + 2) * (8 * m + 3) * (8 * m + 4) := by
  unfold dof4Vertex; rw [twentyfour_mul_dimPoly_four (by omega)]

theorem dof4Edge_eq_of_le {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    dof4Edge m k = ∑ i ∈ Finset.range (4 * m + 1), (k - 16 * m - 1 + i) * dimPoly 2 i := by
  unfold dof4Edge; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz : (dimPoly 1 ((k : ℤ) - 16 * m - 2 + i) : ℤ) = ((k - 16 * m - 1 + i : ℕ) : ℤ) := by
    rw [dimPoly_one_eq (by omega)]; omega
  rw [(by exact_mod_cast hz : dimPoly 1 ((k : ℤ) - 16 * m - 2 + i) = k - 16 * m - 1 + i)]

theorem twentyfour_mul_dof4Edge (m k₁ : ℕ) :
    24 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) =
      4 * k₁ * (4 * m + 1) * (4 * m + 2) * (4 * m + 3) +
        3 * (4 * m) * (4 * m + 1) * (4 * m + 2) * (4 * m + 3) := by
  have hsum : 2 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) =
      ∑ i ∈ Finset.range (4 * m + 1),
        (2 * (k₁ : ℤ) + (3 * k₁ + 2) * i + (k₁ + 3) * i ^ 2 + (i : ℤ) ^ 3) := by
    unfold dof4Edge; push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (dimPoly 1 (16 * (m : ℤ) + 1 + k₁ - 16 * m - 2 + i) : ℤ) = (k₁ : ℤ) + i := by
      rw [dimPoly_one_eq (by omega)]; ring
    have h2 : 2 * (dimPoly 2 i : ℤ) = (i + 1 : ℤ) * (i + 2) := two_mul_dimPoly_two (by omega)
    calc 2 * ((dimPoly 1 _ : ℤ) * dimPoly 2 i) = (dimPoly 1 _ : ℤ) * (2 * dimPoly 2 i) := by ring
      _ = ((k₁ : ℤ) + i) * ((i + 1) * (i + 2)) := by rw [h1, h2]
      _ = _ := by ring
  have hq : (2 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (4 * m + 1),
        (2 * (k₁ : ℚ) + (3 * k₁ + 2) * i + (k₁ + 3) * i ^ 2 + 1 * i ^ 3) := by
    simpa using congrArg (Int.cast : ℤ → ℚ) hsum
  exact_mod_cast (by
    rw [show (24 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) : ℚ) =
      12 * (2 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) : ℚ) by ring, hq,
      sum_range_cubic_rat (4 * m + 1)]; push_cast; ring :
    (24 * (dof4Edge m (16 * m + 1 + k₁) : ℤ) : ℚ) =
      (4 * k₁ * (4 * m + 1) * (4 * m + 2) * (4 * m + 3) +
        3 * (4 * m) * (4 * m + 1) * (4 * m + 2) * (4 * m + 3) : ℚ))

theorem twentyfour_mul_dof4FaceTri (m k₁ : ℕ) :
    24 * dof4FaceTri m (16 * m + 1 + k₁) =
      4 * (m + 1) * (2 * m + 1) *
        (3 * (k₁ : ℤ) ^ 2 + 40 * k₁ * m + 118 * m ^ 2 - 3 * k₁ - 7 * m) := by
  have hsum : 2 * dof4FaceTri m (16 * m + 1 + k₁) =
      ∑ i ∈ Finset.range (2 * m + 1),
        (((i : ℤ) + 1) * ((4 * m + k₁ - 1 + 2 * i) * (4 * m + k₁ + 2 * i)) -
          3 * ((i : ℤ) + 1) * ((i - 1) * i)) := by
    unfold dof4FaceTri; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (dimPoly 1 (i : ℤ) : ℤ) = (i : ℤ) + 1 := dimPoly_one_eq (by omega)
    have h2 : 2 * (dimPoly 2 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 12 * m - 3 + 2 * i) : ℤ) =
        (4 * m + k₁ - 1 + 2 * i) * (4 * m + k₁ + 2 * i) := by
      rw [two_mul_dimPoly_two (by omega)]; push_cast; ring
    have h3 : 2 * (dimPoly 2 ((i : ℤ) - 2) : ℤ) = (i - 1) * i := by
      rw [two_mul_dimPoly_two (by omega)]; ring
    calc 2 * _ = (dimPoly 1 (i : ℤ) : ℤ) * (2 * dimPoly 2 _) -
            3 * (dimPoly 1 (i : ℤ) : ℤ) * (2 * dimPoly 2 ((i : ℤ) - 2)) := by ring
      _ = _ := by rw [h1, h2, h3]
  have hq : (2 * dof4FaceTri m (16 * m + 1 + k₁) : ℚ) =
      ∑ i ∈ Finset.range (2 * m + 1),
        ((4 * (m : ℚ) + k₁ - 1) * (4 * m + k₁) +
          ((4 * m + k₁ - 1) * (4 * m + k₁) + 16 * m + 4 * k₁ + 1) * i +
          (16 * m + 4 * k₁ + 2) * i ^ 2 + 1 * i ^ 3) := by
    have h := congrArg (Int.cast : ℤ → ℚ) hsum
    push_cast at h; rw [h]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact_mod_cast (by
    rw [show (24 * dof4FaceTri m (16 * m + 1 + k₁) : ℚ) =
      12 * (2 * dof4FaceTri m (16 * m + 1 + k₁) : ℚ) by ring, hq,
      sum_range_cubic_rat (2 * m + 1)]; push_cast; ring :
    (24 * dof4FaceTri m (16 * m + 1 + k₁) : ℚ) =
      (4 * (m + 1) * (2 * m + 1) *
        (3 * (k₁ : ℤ) ^ 2 + 40 * k₁ * m + 118 * m ^ 2 - 3 * k₁ - 7 * m) : ℚ))

theorem dof4FaceTri_nonneg {m k : ℕ} (hk : 16 * m + 1 ≤ k) : 0 ≤ dof4FaceTri m k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk; have h := twentyfour_mul_dof4FaceTri m k₁
  have hnonneg : 0 ≤ 4 * ((m : ℤ) + 1) * (2 * m + 1) *
      (3 * (k₁ : ℤ) ^ 2 + 40 * k₁ * m + 118 * m ^ 2 - 3 * k₁ - 7 * m) := by
    rcases m with _ | m
    · rcases k₁ with _ | k₁ <;> [norm_num; (push_cast; nlinarith)]
    · calc (0 : ℤ) ≤ 4 * ((m : ℤ) + 2) * (2 * m + 3) *
            (111 + 229 * m + 118 * m ^ 2 + (37 + 40 * m) * k₁ + 3 * k₁ ^ 2) := by positivity
        _ = _ := by push_cast; ring
  omega

theorem dof4FaceTriNat_cast {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    (dof4FaceTriNat m k : ℤ) = dof4FaceTri m k := Int.toNat_of_nonneg (dof4FaceTri_nonneg hk)

private lemma sum_Icc_two_wedge_rat (m k₁ : ℕ) :
    ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i, ((i : ℚ) - j + 1) * (4 * m + 2 - j + k₁) =
      (m - 1) * m * (m + 1) * (15 * m + 2 + 4 * k₁) / 24 := by
  have hinner : ∀ i : ℕ, 1 ≤ i →
      ∑ j ∈ Finset.Icc 2 i, ((i : ℚ) - j + 1) * (4 * m + 2 - j + k₁) =
        (i - 1 : ℚ) * i * (12 * m - i + 3 * k₁ + 2) / 6 := fun i hi ↦ by
    have hpoly : ∀ j : ℚ, ((i : ℚ) - j + 1) * (4 * m + 2 - j + k₁) =
        (i + 1) * (4 * m + 2 + k₁) - (4 * m + i + k₁ + 3) * j + j ^ 2 := fun j ↦ by ring
    simp_rw [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Finset.Icc 2 i).card : ℚ) = (i : ℚ) - 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : ((i + 1 - 2 : ℕ) : ℤ) = (i : ℤ) - 1)
    rw [hcard, sum_Icc_two_eq i hi (fun j ↦ (j : ℚ)),
      sum_Icc_two_eq i hi (fun j ↦ (j : ℚ) ^ 2), sum_range_id_rat (i + 1),
      sum_range_sq_rat (i + 1)]; push_cast; ring
  rcases m with _ | m
  · simp
  · have hsum_outer : ∑ i ∈ Finset.Icc 2 (m + 1),
        ∑ j ∈ Finset.Icc 2 i, ((i : ℚ) - j + 1) * (4 * (m + 1 : ℕ) + 2 - j + k₁) =
        ∑ i ∈ Finset.Icc 2 (m + 1),
          ((0 : ℚ) + (-(12 * (m + 1 : ℕ) + 3 * k₁ + 2) / 6) * i +
            ((12 * (m + 1 : ℕ) + 3 * k₁ + 3) / 6) * i ^ 2 + (-1 / 6) * i ^ 3) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hinner i (by rw [Finset.mem_Icc] at hi; omega)]; ring
    rw [hsum_outer, sum_Icc_two_eq (m + 1) (by omega), sum_range_cubic_rat (m + 2)]
    push_cast; ring

theorem twentyfour_mul_dof4FaceTet (m k₁ : ℕ) :
    24 * dof4FaceTet m (16 * m + 1 + k₁) =
      (m + 1) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
        2 * (534 * m ^ 2 - 93 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3) := by
  have hsum1 : 6 * ∑ i ∈ Finset.range (m + 1),
        ((dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
          4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ)) =
      ∑ i ∈ Finset.range (m + 1),
        ((8 * (m : ℤ) + k₁ - 2 + 3 * i) * (8 * m + k₁ - 1 + 3 * i) * (8 * m + k₁ + 3 * i) -
          4 * ((2 * m - 2 + 2 * i) * (2 * m - 1 + 2 * i) * (2 * m + 2 * i))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 6 * (dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) =
        (8 * m + k₁ - 2 + 3 * i) * (8 * m + k₁ - 1 + 3 * i) * (8 * m + k₁ + 3 * i) := by
      rw [six_mul_dimPoly_three (by omega)]; push_cast; ring
    have h2 : 6 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ) =
        (2 * m - 2 + 2 * i) * (2 * m - 1 + 2 * i) * (2 * m + 2 * i) := by
      rw [six_mul_dimPoly_three (by omega)]; ring
    linarith
  have hdef : 24 * dof4FaceTet m (16 * m + 1 + k₁) =
      4 * (6 * ∑ i ∈ Finset.range (m + 1),
        ((dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
          4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ))) -
        144 * ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i,
          ((i : ℤ) - j + 1) * (4 * m + 2 - j + k₁) := by
    unfold dof4FaceTet
    rw [show ((16 * m + 1 + k₁ : ℕ) : ℤ) - 16 * m - 1 = k₁ by push_cast; ring]; ring
  have hsum1q : (6 * ∑ i ∈ Finset.range (m + 1),
        ((dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
          4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ)) : ℚ) =
      ∑ i ∈ Finset.range (m + 1),
        (((8 * (m : ℚ) + k₁ - 2) * (8 * m + k₁ - 1) * (8 * m + k₁) -
            4 * (2 * m - 2) * (2 * m - 1) * (2 * m)) +
          (9 * (8 * m + k₁) ^ 2 - 18 * (8 * m + k₁) + 6 -
            8 * (3 * (2 * m) ^ 2 - 6 * (2 * m) + 2)) * i +
          (27 * (8 * m + k₁) - 27 - 16 * (3 * (2 * m) - 3)) * i ^ 2 + (-5) * i ^ 3) := by
    have h : (6 * ∑ i ∈ Finset.range (m + 1),
          ((dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
            4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ)) : ℚ) =
        ∑ i ∈ Finset.range (m + 1),
          ((8 * (m : ℚ) + k₁ - 2 + 3 * i) * (8 * m + k₁ - 1 + 3 * i) * (8 * m + k₁ + 3 * i) -
            4 * ((2 * m - 2 + 2 * i) * (2 * m - 1 + 2 * i) * (2 * m + 2 * i))) := by
      exact_mod_cast hsum1
    rw [h]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdefq : (24 * dof4FaceTet m (16 * m + 1 + k₁) : ℚ) =
      4 * (6 * ∑ i ∈ Finset.range (m + 1),
        ((dimPoly 3 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
          4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ)) : ℚ) -
        144 * ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i,
          ((i : ℚ) - j + 1) * (4 * m + 2 - j + k₁) := by exact_mod_cast hdef
  exact_mod_cast (by
    rw [hdefq, hsum1q, sum_Icc_two_wedge_rat m k₁, sum_range_cubic_rat (m + 1)]; push_cast; ring :
    (24 * dof4FaceTet m (16 * m + 1 + k₁) : ℚ) =
      (((m : ℤ) + 1) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
        2 * (534 * m ^ 2 - 93 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3) : ℚ))

theorem dof4FaceTet_nonneg {m k : ℕ} (hk : 16 * m + 1 ≤ k) : 0 ≤ dof4FaceTet m k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk; have h := twentyfour_mul_dof4FaceTet m k₁
  have hnonneg : 0 ≤ ((m : ℤ) + 1) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
      2 * (534 * m ^ 2 - 93 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3) := by
    rcases m with _ | m
    · rcases k₁ with _ | _ | k₁ <;> [norm_num; norm_num; (
        calc (0 : ℤ) ≤ 4 * ((k₁ : ℤ) + 2) * (k₁ + 1) * k₁ := by positivity
          _ = _ := by push_cast; ring)]
    · calc (0 : ℤ) ≤ ((m : ℤ) + 2) * ((m + 1) * (2460 + 5399 * m + 2945 * m ^ 2) +
            2 * (445 + 975 * m + 534 * m ^ 2) * k₁ + 6 * (17 + 19 * m) * k₁ ^ 2 +
            4 * k₁ ^ 3) := by positivity
        _ = _ := by push_cast; ring
  omega

theorem dof4FaceTetNat_cast {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    (dof4FaceTetNat m k : ℤ) = dof4FaceTet m k := Int.toNat_of_nonneg (dof4FaceTet_nonneg hk)

theorem dof4FaceTetPaperPoly_zero_eq (m : ℕ) :
    dof4FaceTetPaperPoly m 0 = dof4FaceTet m (16 * m + 1) := by
  have h1 := twentyfour_mul_dof4FaceTet m 0
  simp only [Nat.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), add_zero] at h1 ⊢
  unfold dof4FaceTetPaperPoly
  simp only [Nat.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), add_zero]
  rw [← h1, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem dof4FaceTetPaperSum_one_seventeen_ne :
    dof4FaceTetPaperSum 1 17 = 217 ∧ dof4FaceTet 1 17 = 205 ∧
      dof4FaceTetPaperSum 1 17 ≠ dof4FaceTet 1 17 := by
  have h : 24 * dof4FaceTet 1 17 = 24 * 205 := by
    have := twentyfour_mul_dof4FaceTet 1 0; norm_num at this ⊢; omega
  have hp : dof4FaceTetPaperSum 1 17 = 217 := by decide
  exact ⟨hp, by omega, by omega⟩

theorem dof4FaceTetPaperPoly_sub_dof4FaceTet (m k₁ : ℕ) :
    dof4FaceTetPaperPoly m k₁ - dof4FaceTet m (16 * m + 1 + k₁) =
      ((m : ℤ) - 1) * m * (m + 1) * k₁ := by
  have h1 := twentyfour_mul_dof4FaceTet m k₁
  have hnum : ((m + 1 : ℤ) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
      2 * (546 * m ^ 2 - 105 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3)) =
      24 * (dof4FaceTet m (16 * m + 1 + k₁) + ((m : ℤ) - 1) * m * (m + 1) * k₁) := by
    linarith [show ((m + 1 : ℤ) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
        2 * (546 * m ^ 2 - 105 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3)) =
        (m + 1) * (m * (2945 * (m : ℤ) ^ 2 - 491 * m + 6) +
          2 * (534 * m ^ 2 - 93 * m + 4) * k₁ + 6 * (19 * m - 2) * k₁ ^ 2 + 4 * k₁ ^ 3) +
          24 * (((m : ℤ) - 1) * m * (m + 1) * k₁) by ring]
  unfold dof4FaceTetPaperPoly; rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]; ring

theorem twentyfour_mul_dof4Simplex (m k₁ : ℕ) :
    24 * dof4Simplex m (16 * m + 1 + k₁) =
      (11 * m - 3 + k₁) * (11 * m - 2 + k₁) * (11 * m - 1 + k₁) * (11 * m + k₁) -
        5 * (4 * m - 3) * (4 * m - 2) * (4 * m - 1) * (4 * m) -
        10 * (m - 2) * (m - 1) * m * (4 * k₁ + 15 * m + 3) := by
  have h1 : 24 * (dimPoly 4 (((16 * m + 1 + k₁ : ℕ) : ℤ) - 5 * m - 5) : ℤ) =
      (11 * m - 3 + k₁) * (11 * m - 2 + k₁) * (11 * m - 1 + k₁) * (11 * m + k₁) := by
    rw [twentyfour_mul_dimPoly_four (by omega)]; push_cast; ring
  have h2 : 24 * (dimPoly 4 (4 * (m : ℤ) - 4) : ℤ) =
      (4 * m - 3) * (4 * m - 2) * (4 * m - 1) * (4 * m) := by
    rw [twentyfour_mul_dimPoly_four (by omega)]; ring
  have hwedge : 24 * ((∑ i ∈ Finset.Icc 3 m, (dimPoly 2 ((m : ℤ) - i) : ℤ) *
        (4 * m + (((16 * m + 1 + k₁ : ℕ) : ℤ) - 16 * m - 1) - i + 3) : ℤ) : ℚ) =
      ((m - 2 : ℤ) * (m - 1) * m * (4 * k₁ + 15 * m + 3) : ℚ) := by
    have hterm : ∀ i ∈ Finset.Icc 3 m, ((dimPoly 2 ((m : ℤ) - (i : ℤ)) : ℤ) *
          (4 * (m : ℤ) + (((16 * m + 1 + k₁ : ℕ) : ℤ) - 16 * m - 1) - i + 3) : ℚ) =
          (((m : ℚ) + 1) * (m + 2) * (4 * m + k₁ + 3) / 2 +
            (-((2 * m + 3) * (4 * m + k₁ + 3) + (m + 1) * (m + 2)) / 2) * i +
            ((6 * m + k₁ + 6) / 2) * i ^ 2 + (-1 / 2) * i ^ 3) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have h2m : (2 * (dimPoly 2 ((m : ℤ) - (i : ℤ)) : ℤ) : ℚ) =
          ((m : ℚ) - i + 1) * (m - i + 2) := by
        exact_mod_cast two_mul_dimPoly_two (by omega : (-2 : ℤ) ≤ (m : ℤ) - (i : ℤ))
      have hdimq : ((dimPoly 2 ((m : ℤ) - (i : ℤ)) : ℤ) : ℚ) =
          ((m : ℚ) - i + 1) * (m - i + 2) / 2 := by linarith
      rw [hdimq]; push_cast; ring
    rw [Int.cast_sum, Finset.sum_congr rfl fun i hi ↦ by simpa using hterm i hi]
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [sum_Icc_three_eq (m + 1 + 1) (by omega), sum_range_cubic_rat (m + 1 + 1 + 1)]
      push_cast; ring
  have hwedge_int : 24 * ∑ i ∈ Finset.Icc 3 m, (dimPoly 2 ((m : ℤ) - i) : ℤ) *
        (4 * m + (((16 * m + 1 + k₁ : ℕ) : ℤ) - 16 * m - 1) - i + 3) =
      (m - 2) * (m - 1) * m * (4 * k₁ + 15 * m + 3) := by exact_mod_cast hwedge
  unfold dof4Simplex; linarith

theorem dof4Simplex_nonneg {m k : ℕ} (hk : 16 * m + 1 ≤ k) : 0 ≤ dof4Simplex m k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk; have h := twentyfour_mul_dof4Simplex m k₁
  have hnonneg : 0 ≤ (11 * (m : ℤ) - 3 + k₁) * (11 * m - 2 + k₁) * (11 * m - 1 + k₁) *
      (11 * m + k₁) - 5 * (4 * m - 3) * (4 * m - 2) * (4 * m - 1) * (4 * m) -
      10 * (m - 2) * (m - 1) * m * (4 * k₁ + 15 * m + 3) := by
    rcases m with _ | m
    · rcases k₁ with _ | _ | _ | _ | k₁ <;> [norm_num; norm_num; norm_num; norm_num; (
        calc (0 : ℤ) ≤ ((k₁ : ℤ) + 1) * (k₁ + 2) * (k₁ + 3) * (k₁ + 4) := by positivity
          _ = _ := by push_cast; ring)]
    · calc (0 : ℤ) ≤ 7800 + 36382 * m + 62569 * m ^ 2 + 47198 * m ^ 3 + 13211 * m ^ 4 +
            (3382 + 11898 * m + 13794 * m ^ 2 + 5284 * m ^ 3) * k₁ +
            (539 + 1254 * m + 726 * m ^ 2) * k₁ ^ 2 + (38 + 44 * m) * k₁ ^ 3 +
            k₁ ^ 4 := by positivity
        _ = _ := by push_cast; ring
  omega

theorem dof4SimplexNat_cast {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    (dof4SimplexNat m k : ℤ) = dof4Simplex m k := Int.toNat_of_nonneg (dof4Simplex_nonneg hk)

theorem dof4Total_eq_dimPoly {m k : ℕ} (hk : 16 * m + 1 ≤ k) : dof4Total m k = dimPoly 4 k := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk' : 16 * m + 1 ≤ 16 * m + 1 + k₁ := by omega
  have hv := twentyfour_mul_dof4Vertex m; have he := twentyfour_mul_dof4Edge m k₁
  have hf := twentyfour_mul_dof4FaceTri m k₁; have ht := twentyfour_mul_dof4FaceTet m k₁
  have hs := twentyfour_mul_dof4Simplex m k₁
  have hfc := dof4FaceTriNat_cast hk'; have htc := dof4FaceTetNat_cast hk'
  have hsc := dof4SimplexNat_cast hk'
  have hdim : 24 * (dimPoly 4 (16 * m + 1 + k₁) : ℤ) =
      (16 * m + k₁ + 2) * (16 * m + k₁ + 3) * (16 * m + k₁ + 4) * (16 * m + k₁ + 5) := by
    rw [twentyfour_mul_dimPoly_four (by omega)]; ring
  exact_mod_cast (by unfold dof4Total; push_cast; rw [hfc, htc, hsc]; linarith :
    (dof4Total m (16 * m + 1 + k₁) : ℤ) = dimPoly 4 (16 * m + 1 + k₁))

theorem dof4TotalPaper_sub_dimPoly (m k₁ : ℕ) :
    dof4TotalPaper m k₁ - (dimPoly 4 (16 * m + 1 + k₁) : ℤ) =
      5 * ((m : ℤ) - 1) * m * (m + 1) * k₁ := by
  have hk : 16 * m + 1 ≤ 16 * m + 1 + k₁ := by omega
  have htot : (dof4Total m (16 * m + 1 + k₁) : ℤ) = dimPoly 4 (16 * m + 1 + k₁) :=
    congrArg Nat.cast (dof4Total_eq_dimPoly hk)
  have hdiff : dof4TotalPaper m k₁ - (dof4Total m (16 * m + 1 + k₁) : ℤ) =
      5 * (dof4FaceTetPaperPoly m k₁ - dof4FaceTet m (16 * m + 1 + k₁)) := by
    unfold dof4TotalPaper dof4Total; push_cast
    rw [dof4FaceTriNat_cast hk, dof4FaceTetNat_cast hk, dof4SimplexNat_cast hk]; ring
  rw [← htot, hdiff, dof4FaceTetPaperPoly_sub_dof4FaceTet]; ring

theorem dimPoly_lt_dof4TotalPaper {m k₁ : ℕ} (hm : 2 ≤ m) (hk₁ : 1 ≤ k₁) :
    (dimPoly 4 (16 * m + 1 + k₁) : ℤ) < dof4TotalPaper m k₁ := by
  have h := dof4TotalPaper_sub_dimPoly m k₁
  have h1 : (0 : ℤ) < (m : ℤ) - 1 := by omega
  have h2 : (0 : ℤ) < m := by omega
  have h3 : (0 : ℤ) < m + 1 := by omega
  have h4 : (0 : ℤ) < k₁ := by omega
  have hpos : 0 < 5 * ((m : ℤ) - 1) * m * (m + 1) * k₁ := by positivity
  omega

theorem dof4TotalPaper_two_one_excess :
    dof4TotalPaper 2 1 - (dimPoly 4 34 : ℤ) = 30 ∧
      (dimPoly 4 34 : ℤ) < dof4TotalPaper 2 1 := by
  have h := dof4TotalPaper_sub_dimPoly 2 1; norm_num at h
  exact ⟨h, dimPoly_lt_dof4TotalPaper (by omega) (by omega)⟩

/-! ### 5. General $n$-Dimensional Barycentric Nodal Index Partition -/

/-- Nonnegative integer barycentric multi-indices of total degree `k` on an `n`-simplex. -/
@[nolint defsWithUnderscore]
abbrev SimplexBaryIndex (n k : ℕ) : Type :=
  {c : Fin (n + 1) → ℕ // ∑ v : Fin (n + 1), c v = k}

/-- Finset of all nonnegative integer barycentric multi-indices of degree `k` on an `n`-simplex. -/
@[nolint defsWithUnderscore]
def simplexBaryIndexFinset (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  {c ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.range (k + 1)) |
    ∑ v : Fin (n + 1), c v = k}

theorem mem_simplexBaryIndexFinset_iff {n k : ℕ} {c : Fin (n + 1) → ℕ} :
    c ∈ simplexBaryIndexFinset n k ↔ ∑ v : Fin (n + 1), c v = k := by
  simp only [simplexBaryIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum v
  have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v) (f := c)
  omega

@[nolint defsWithUnderscore]
instance instFintypeSimplexBaryIndex (n k : ℕ) : Fintype (SimplexBaryIndex n k) :=
  Fintype.ofFinset (p := {c : Fin (n + 1) → ℕ | ∑ v : Fin (n + 1), c v = k})
    (simplexBaryIndexFinset n k) fun _ ↦ mem_simplexBaryIndexFinset_iff

/-- Canonical bijection between `SimplexBaryIndex n k` and `MvPolynomial.PrincipalLattice n k`. -/
@[nolint defsWithUnderscore]
def simplexBaryIndexEquivPrincipalLattice (n k : ℕ) :
    SimplexBaryIndex n k ≃ MvPolynomial.PrincipalLattice n k where
  toFun c := ⟨fun j ↦ c.1 j.castSucc, by
    have hs : ∑ j : Fin n, c.1 j.castSucc + c.1 (Fin.last n) = k := by
      simpa [Fin.sum_univ_castSucc] using c.2
    exact Nat.le.intro hs⟩
  invFun α := ⟨Fin.snoc α.1 (MvPolynomial.barycentricSlack α), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, MvPolynomial.barycentricSlack_def]
    exact Nat.add_sub_of_le α.2⟩
  left_inv c := Subtype.ext <| funext <| Fin.lastCases
    (by simp only [Fin.snoc_last, MvPolynomial.barycentricSlack_def]
        have hs : ∑ j : Fin n, c.1 j.castSucc + c.1 (Fin.last n) = k := by
          simpa [Fin.sum_univ_castSucc] using c.2
        omega)
    (fun j ↦ by simp [Fin.snoc_castSucc])
  right_inv α := Subtype.ext <| funext fun j ↦ by simp [Fin.snoc_castSucc]

theorem card_simplexBaryIndex (n k : ℕ) : Fintype.card (SimplexBaryIndex n k) = dimPoly n k := by
  rw [Fintype.card_congr (simplexBaryIndexEquivPrincipalLattice n k),
    MvPolynomial.card_principalLattice, dimPoly_natCast]

end Papers.arxiv_2202_05837

end
