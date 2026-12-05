module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2203_05017.JumpProjection

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Border Sets, Sylvester Resultant, and Analytical Border Loci

This module formalizes the theoretical core of Subsection 4.2 of Jan Kyzioł and
Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`, lines 444–521).

We define the fixed-size `(21, 20)` Sylvester resultant `R(J, J'; γ, ζ, F, F₀)` (`jumpResultant`)
and the parameter-space border set (`borderSet`, Eq. `(R1)`), prove agreement with the
default-degree resultant when `γ ≠ 0` and `ζ ≠ 0` (`jumpResultant_eq_resultant`), define the
literal descending-coefficient `41 × 41` Sylvester matrix printed in Eq. `(R2)`
(`jumpSylvesterMatrix`), and prove unconditionally that its determinant equals `jumpResultant`
(`jumpResultant_eq_det_jumpSylvesterMatrix`, `jumpResultant_eq_det_sylvester`). We connect real
multiple roots of `J(A₀)` unconditionally to `borderSet` (`mem_borderSet_of_double_root`), prove
the exact complex multiple-root characterization over `ℂ` when `γ ≠ 0` and `ζ ≠ 0`
(`mem_borderSet_iff_exists_complex_multiple_root`), and verify the analytical boundary border loci
`F₀^(1) = 0` (`mem_borderSet_F0_zero`) and `F^(1) = 0` (`mem_borderSet_F_zero`).

## Main declarations

* `Papers.arxiv_2203_05017.jumpResultant`, `Papers.arxiv_2203_05017.borderSet`,
  `Papers.arxiv_2203_05017.jumpResultant_eq_resultant`:
  Sylvester resultant `R(J, J'; γ, ζ, F, F₀)` and border set `(R1)`.
* `Papers.arxiv_2203_05017.jumpSylvesterMatrix`,
  `Papers.arxiv_2203_05017.jumpSylvesterMatrix_eq_submatrix_sylvester`,
  `Papers.arxiv_2203_05017.jumpResultant_eq_det_jumpSylvesterMatrix`,
  `Papers.arxiv_2203_05017.jumpResultant_eq_det_sylvester`:
  descending-coefficient `41 × 41` Sylvester matrix of Eq. `(R2)` and determinant identities.
* `Papers.arxiv_2203_05017.deriv_jumpFn_A0`,
  `Papers.arxiv_2203_05017.mem_borderSet_of_double_root`,
  `Papers.arxiv_2203_05017.mem_borderSet_iff_exists_complex_multiple_root`:
  real double-root sufficiency and exact complex multiple-root characterization.
* `Papers.arxiv_2203_05017.doubleRoot_jumpFn_F0_zero`,
  `Papers.arxiv_2203_05017.mem_borderSet_F0_zero`,
  `Papers.arxiv_2203_05017.doubleRoot_jumpFn_F_zero`,
  `Papers.arxiv_2203_05017.mem_borderSet_F_zero`:
  analytical border loci `F₀^(1) = 0` and `F^(1) = 0`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Subsection 4.1.1 (line 334, `F₀^(1) = 0`):
    `Papers.arxiv_2203_05017.doubleRoot_jumpFn_F0_zero`,
    `Papers.arxiv_2203_05017.mem_borderSet_F0_zero`.
  - Subsection 4.2 (, , , lines 444–518):
    `Papers.arxiv_2203_05017.jumpResultant`, `Papers.arxiv_2203_05017.borderSet`,
    `Papers.arxiv_2203_05017.jumpSylvesterMatrix`,
    `Papers.arxiv_2203_05017.jumpResultant_eq_det_jumpSylvesterMatrix`,
    `Papers.arxiv_2203_05017.mem_borderSet_of_double_root`,
    `Papers.arxiv_2203_05017.mem_borderSet_iff_exists_complex_multiple_root`,
    `Papers.arxiv_2203_05017.doubleRoot_jumpFn_F_zero`,
    `Papers.arxiv_2203_05017.mem_borderSet_F_zero`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Sylvester Resultant `(R1)`–`(R2)` and Multiple-Root Characterizations -/

/-- The fixed-size `(21, 20)` Sylvester resultant `R(J, J'; γ, ζ, F, F₀)` of `jumpPolyA0` and its
formal derivative with respect to `A₀`. -/
noncomputable def jumpResultant (γ ζ F F₀ : ℝ) : ℝ :=
  (jumpPolyA0 γ ζ F F₀).resultant (jumpPolyA0 γ ζ F F₀).derivative 21 20

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpResultant`. -/
theorem jumpResultant_def (γ ζ F F₀ : ℝ) :
    jumpResultant γ ζ F F₀ =
      (jumpPolyA0 γ ζ F F₀).resultant (jumpPolyA0 γ ζ F F₀).derivative 21 20 := by
  rfl

/-- Sum-of-monomials decomposition of `jumpPolyA0` matching the fourteen nonzero coefficients. -/
theorem jumpPolyA0_eq_monomial (γ ζ F F₀ : ℝ) :
    jumpPolyA0 γ ζ F F₀ =
      monomial 21 (4000 * γ ^ 7 * ζ ^ 2) +
        monomial 18 (-16000 * γ ^ 6 * ζ ^ 2 * F₀) +
        monomial 17 (600 * F ^ 2 * γ ^ 6) +
        monomial 15 (23880 * γ ^ 5 * ζ ^ 2 * F₀ ^ 2 - 480 * F ^ 2 * γ ^ 5 * ζ ^ 2) +
        monomial 14 (-1920 * F ^ 2 * γ ^ 5 * F₀) +
        monomial 12 (768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * F₀ - 15512 * γ ^ 4 * ζ ^ 2 * F₀ ^ 3) +
        monomial 11 (36 * F ^ 4 * γ ^ 4 + 2166 * F ^ 2 * γ ^ 4 * F₀ ^ 2) +
        monomial 9 (3248 * γ ^ 3 * ζ ^ 2 * F₀ ^ 4 - 72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * F₀ ^ 2) +
        monomial 8 (36 * F ^ 4 * γ ^ 3 * F₀ - 978 * F ^ 2 * γ ^ 3 * F₀ ^ 3) +
        monomial 6 (528 * γ ^ 2 * ζ ^ 2 * F₀ ^ 5 - 240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * F₀ ^ 3) +
        monomial 5 (9 * F ^ 4 * γ ^ 2 * F₀ ^ 2 + 138 * F ^ 2 * γ ^ 2 * F₀ ^ 4) +
        monomial 3 (24 * F ^ 2 * γ * ζ ^ 2 * F₀ ^ 4 - 152 * γ * ζ ^ 2 * F₀ ^ 6) +
        monomial 2 (-6 * F ^ 2 * γ * F₀ ^ 5) +
        monomial 0 (8 * ζ ^ 2 * F₀ ^ 7) := by
  rw [jumpPolyA0_def]
  simp only [← C_mul_X_pow_eq_monomial, pow_zero, mul_one]

/-- Unconditional upper degree bound `(jumpPolyA0 γ ζ F F₀).natDegree ≤ 21`. -/
theorem natDegree_jumpPolyA0_le (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).natDegree ≤ 21 := by
  rw [jumpPolyA0_eq_monomial]
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  exact (natDegree_monomial_le _).trans (by omega)

private lemma natDegree_jumpPolyA0_lt_of_degenerate {γ ζ F F₀ : ℝ} (h : γ = 0 ∨ ζ = 0) :
    (jumpPolyA0 γ ζ F F₀).natDegree < 21 := by
  have hc0 : 4000 * γ ^ 7 * ζ ^ 2 = 0 := by rcases h with rfl | rfl <;> ring
  have hle : (jumpPolyA0 γ ζ F F₀).natDegree ≤ 18 := by
    rw [jumpPolyA0_eq_monomial, hc0, monomial_zero_right, zero_add]
    repeat
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
    exact (natDegree_monomial_le _).trans (by omega)
  omega

/-- Whenever `γ ≠ 0` and `ζ ≠ 0`, the formal derivative `(jumpPolyA0 γ ζ F F₀).derivative` has
exact degree `20`. -/
theorem natDegree_derivative_jumpPolyA0 {γ ζ F F₀ : ℝ} (hγ : γ ≠ 0) (hζ : ζ ≠ 0) :
    (jumpPolyA0 γ ζ F F₀).derivative.natDegree = 20 := by
  rw [Polynomial.natDegree_derivative, natDegree_jumpPolyA0 hγ hζ]

/-- Whenever `γ ≠ 0` and `ζ ≠ 0`, the fixed-size `(21, 20)` resultant `jumpResultant` agrees with
the default-degree `Polynomial.resultant` of `jumpPolyA0` and its formal derivative. -/
theorem jumpResultant_eq_resultant {γ ζ F F₀ : ℝ} (hγ : γ ≠ 0) (hζ : ζ ≠ 0) :
    jumpResultant γ ζ F F₀ =
      (jumpPolyA0 γ ζ F F₀).resultant (jumpPolyA0 γ ζ F F₀).derivative := by
  rw [jumpResultant_def, natDegree_jumpPolyA0 hγ hζ, natDegree_derivative_jumpPolyA0 hγ hζ]

/-- The border set in four-dimensional parameter space `(γ, ζ, F, F₀)` cut out by vanishing of
`jumpResultant`. -/
def borderSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | jumpResultant q.1 q.2.1 q.2.2.1 q.2.2.2 = 0}

/-- Definitional expansion of `Papers.arxiv_2203_05017.borderSet`. -/
theorem borderSet_def :
    borderSet = {q : ℝ × ℝ × ℝ × ℝ | jumpResultant q.1 q.2.1 q.2.2.1 q.2.2.2 = 0} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2203_05017.borderSet`. -/
@[simp, grind =]
theorem mem_borderSet_iff (γ ζ F F₀ : ℝ) :
    (γ, ζ, F, F₀) ∈ borderSet ↔ jumpResultant γ ζ F F₀ = 0 := by
  rfl

/-- The explicit `41 × 41` descending-coefficient Sylvester matrix with `20` shifted rows of
coefficients `a₂₁, …, a₀` of `jumpPolyA0` on top and `21` shifted rows of coefficients
`b₂₀, …, b₀` of `(jumpPolyA0).derivative` on the bottom. -/
noncomputable def jumpSylvesterMatrix (γ ζ F F₀ : ℝ) : Matrix (Fin 41) (Fin 41) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 20 then
      if i.val ≤ j.val ∧ j.val ≤ i.val + 21 then
        (jumpPolyA0 γ ζ F F₀).coeff (21 - (j.val - i.val))
      else 0
    else
      if i.val - 20 ≤ j.val ∧ j.val ≤ (i.val - 20) + 20 then
        (jumpPolyA0 γ ζ F F₀).derivative.coeff (20 - (j.val - (i.val - 20)))
      else 0

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpSylvesterMatrix`. -/
theorem jumpSylvesterMatrix_def (γ ζ F F₀ : ℝ) :
    jumpSylvesterMatrix γ ζ F F₀ =
      Matrix.of fun i j ↦
        if i.val < 20 then
          if i.val ≤ j.val ∧ j.val ≤ i.val + 21 then
            (jumpPolyA0 γ ζ F F₀).coeff (21 - (j.val - i.val))
          else 0
        else
          if i.val - 20 ≤ j.val ∧ j.val ≤ (i.val - 20) + 20 then
            (jumpPolyA0 γ ζ F F₀).derivative.coeff (20 - (j.val - (i.val - 20)))
          else 0 := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2203_05017.jumpSylvesterMatrix`. -/
@[simp]
theorem jumpSylvesterMatrix_apply (γ ζ F F₀ : ℝ) (i j : Fin 41) :
    jumpSylvesterMatrix γ ζ F F₀ i j =
      if i.val < 20 then
        if i.val ≤ j.val ∧ j.val ≤ i.val + 21 then
          (jumpPolyA0 γ ζ F F₀).coeff (21 - (j.val - i.val))
        else 0
      else
        if i.val - 20 ≤ j.val ∧ j.val ≤ (i.val - 20) + 20 then
          (jumpPolyA0 γ ζ F F₀).derivative.coeff (20 - (j.val - (i.val - 20)))
        else 0 := by
  rfl

/-- The descending-coefficient `41 × 41` Sylvester matrix `jumpSylvesterMatrix` equals the
order-reversed transpose of Mathlib's ascending-column `Polynomial.sylvester` matrix of sizes
`21` and `20`. -/
theorem jumpSylvesterMatrix_eq_submatrix_sylvester (γ ζ F F₀ : ℝ) :
    jumpSylvesterMatrix γ ζ F F₀ =
      (((jumpPolyA0 γ ζ F F₀).sylvester
        (jumpPolyA0 γ ζ F F₀).derivative 21 20).transpose).submatrix Fin.rev Fin.rev := by
  ext i j
  have hi41 : i.val < 41 := i.isLt
  have hj41 : j.val < 41 := j.isLt
  rw [jumpSylvesterMatrix_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  by_cases hi : i.val < 20
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    have hrev : (Fin.rev i : Fin (21 + 20)) = Fin.natAdd 21 ⟨19 - i.val, by omega⟩ := by
      ext; simp only [Fin.val_rev, Fin.val_natAdd]; omega
    rw [hrev, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    simp only [Set.mem_Icc, Fin.val_rev]
    split_ifs with h₁ h₂ h₂
    · congr 1; omega
    · omega
    · omega
    · rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    have hrev : (Fin.rev i : Fin (21 + 20)) = Fin.castAdd 20 ⟨40 - i.val, by omega⟩ := by
      ext; simp only [Fin.val_rev, Fin.val_castAdd]; omega
    rw [hrev, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    simp only [Set.mem_Icc, Fin.val_rev]
    split_ifs with h₁ h₂ h₂
    · congr 1; omega
    · omega
    · omega
    · rfl

/-- Determinant representation of `jumpResultant` via `Polynomial.sylvester` of sizes `(21, 20)`. -/
theorem jumpResultant_eq_det_sylvester (γ ζ F F₀ : ℝ) :
    jumpResultant γ ζ F F₀ =
      ((jumpPolyA0 γ ζ F F₀).sylvester (jumpPolyA0 γ ζ F F₀).derivative 21 20).det := by
  rfl

/-- Unconditional determinant identity equating `jumpResultant` to the determinant of the
descending-coefficient `41 × 41` Sylvester matrix `jumpSylvesterMatrix`. -/
theorem jumpResultant_eq_det_jumpSylvesterMatrix (γ ζ F F₀ : ℝ) :
    jumpResultant γ ζ F F₀ = (jumpSylvesterMatrix γ ζ F F₀).det := by
  rw [jumpSylvesterMatrix_eq_submatrix_sylvester]
  change jumpResultant γ ζ F F₀ =
    (((jumpPolyA0 γ ζ F F₀).sylvester (jumpPolyA0 γ ζ F F₀).derivative 21 20).transpose.submatrix
      Fin.revPerm Fin.revPerm).det
  rw [Matrix.det_submatrix_equiv_self Fin.revPerm, Matrix.det_transpose,
    ← jumpResultant_eq_det_sylvester]

/-- The real derivative of `a ↦ jumpFn a γ ζ F F₀` at `A₀` equals evaluation of the formal
polynomial derivative `(jumpPolyA0 γ ζ F F₀).derivative` at `A₀`. -/
theorem deriv_jumpFn_A0 (A₀ γ ζ F F₀ : ℝ) :
    deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ =
      (jumpPolyA0 γ ζ F F₀).derivative.eval A₀ := by
  have hfun : (fun a ↦ jumpFn a γ ζ F F₀) = fun a ↦ (jumpPolyA0 γ ζ F F₀).eval a :=
    funext fun a ↦ jumpFn_def a γ ζ F F₀
  rw [hfun]
  exact ((jumpPolyA0 γ ζ F F₀).hasDerivAt A₀).deriv

/-- Every real multiple root `A₀` of `jumpFn` (`jumpFn = 0` and `∂jumpFn/∂A₀ = 0`) places
`(γ, ζ, F, F₀)` in `borderSet` unconditionally. -/
theorem mem_borderSet_of_double_root {A₀ γ ζ F F₀ : ℝ}
    (hJ : jumpFn A₀ γ ζ F F₀ = 0)
    (hdJ : deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ = 0) :
    (γ, ζ, F, F₀) ∈ borderSet := by
  rw [mem_borderSet_iff]
  by_cases hdeg : γ = 0 ∨ ζ = 0
  · rw [jumpResultant_def]
    have hlt1 : (jumpPolyA0 γ ζ F F₀).natDegree < 21 :=
      natDegree_jumpPolyA0_lt_of_degenerate hdeg
    have hlt2 : (jumpPolyA0 γ ζ F F₀).derivative.natDegree < 20 := by
      have hle := Polynomial.natDegree_derivative_le (jumpPolyA0 γ ζ F F₀)
      omega
    exact Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt1 hlt2
  · push Not at hdeg
    rcases hdeg with ⟨hγ, hζ⟩
    rw [jumpResultant_eq_resultant hγ hζ]
    have hP_ne : jumpPolyA0 γ ζ F F₀ ≠ 0 := by
      intro h0
      have hd := natDegree_jumpPolyA0 (F := F) (F₀ := F₀) hγ hζ
      rw [h0, natDegree_zero] at hd
      omega
    have hdvd1 : X - C A₀ ∣ jumpPolyA0 γ ζ F F₀ := by
      rw [dvd_iff_isRoot, IsRoot.def, ← jumpFn_def]; exact hJ
    have hdvd2 : X - C A₀ ∣ (jumpPolyA0 γ ζ F F₀).derivative := by
      rw [dvd_iff_isRoot, IsRoot.def, ← deriv_jumpFn_A0]; exact hdJ
    have hnotcop : ¬ IsCoprime (jumpPolyA0 γ ζ F F₀) (jumpPolyA0 γ ζ F F₀).derivative :=
      fun hcop ↦ not_isUnit_X_sub_C A₀ (hcop.isUnit_of_dvd' hdvd1 hdvd2)
    exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hP_ne, hnotcop⟩

/-- When `γ ≠ 0` and `ζ ≠ 0`, a parameter tuple `(γ, ζ, F, F₀)` lies in `borderSet` if and only if
`jumpPolyA0 γ ζ F F₀` and its formal derivative share a common complex root `z ∈ ℂ`. -/
theorem mem_borderSet_iff_exists_complex_multiple_root {γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hζ : ζ ≠ 0) :
    (γ, ζ, F, F₀) ∈ borderSet ↔
      ∃ z : ℂ, Polynomial.aeval z (jumpPolyA0 γ ζ F F₀) = 0 ∧
        Polynomial.aeval z (jumpPolyA0 γ ζ F F₀).derivative = 0 := by
  rw [mem_borderSet_iff, jumpResultant_def]
  let P : ℝ[X] := jumpPolyA0 γ ζ F F₀
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hφ_inj : Function.Injective φ := φ.injective
  have hdegP : (P.map φ).natDegree = 21 := by
    rw [natDegree_map_eq_of_injective hφ_inj, natDegree_jumpPolyA0 hγ hζ]
  have hdegP' : (P.map φ).derivative.natDegree = 20 := by
    rw [Polynomial.derivative_map, natDegree_map_eq_of_injective hφ_inj,
      natDegree_derivative_jumpPolyA0 hγ hζ]
  have hPℂ_ne : P.map φ ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdegP; omega
  have hres_map :
      P.resultant P.derivative 21 20 = 0 ↔ (P.map φ).resultant (P.map φ).derivative = 0 := by
    rw [← map_eq_zero_iff φ hφ_inj, ← Polynomial.resultant_map_map P P.derivative 21 20 φ,
      ← Polynomial.derivative_map]
    rw [Polynomial.resultant, Polynomial.resultant, hdegP, hdegP']
  change P.resultant P.derivative 21 20 = 0 ↔
    ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ Polynomial.aeval z P.derivative = 0
  rw [hres_map, Polynomial.resultant_eq_zero_iff]
  constructor
  · rintro ⟨-, hnotcop⟩
    classical
    let d : ℂ[X] := EuclideanDomain.gcd (P.map φ) (P.map φ).derivative
    have hd_dvd1 : d ∣ P.map φ := EuclideanDomain.gcd_dvd_left _ _
    have hd_dvd2 : d ∣ (P.map φ).derivative := EuclideanDomain.gcd_dvd_right _ _
    have hd_not_unit : ¬ IsUnit d := by
      rintro ⟨u, hu_eq⟩
      have hab : d = P.map φ * EuclideanDomain.gcdA (P.map φ) (P.map φ).derivative +
          (P.map φ).derivative * EuclideanDomain.gcdB (P.map φ) (P.map φ).derivative :=
        EuclideanDomain.gcd_eq_gcd_ab _ _
      apply hnotcop
      refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (P.map φ) (P.map φ).derivative,
        ↑u⁻¹ * EuclideanDomain.gcdB (P.map φ) (P.map φ).derivative, ?_⟩
      calc
        ↑u⁻¹ * EuclideanDomain.gcdA (P.map φ) (P.map φ).derivative * P.map φ +
            ↑u⁻¹ * EuclideanDomain.gcdB (P.map φ) (P.map φ).derivative * (P.map φ).derivative
            = ↑u⁻¹ * (P.map φ * EuclideanDomain.gcdA (P.map φ) (P.map φ).derivative +
                (P.map φ).derivative * EuclideanDomain.gcdB (P.map φ) (P.map φ).derivative) := by
              ring
        _ = ↑u⁻¹ * ↑u := by rw [← hab, ← hu_eq]
        _ = 1 := u.inv_mul
    have hd_deg : d.degree ≠ 0 :=
      fun h0 ↦ hd_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hd_deg
    refine ⟨z, ?_, ?_⟩
    · rw [← Polynomial.eval_map_algebraMap]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hd_dvd1 hz.eq_zero
    · rw [← Polynomial.eval_map_algebraMap]
      change (P.derivative.map φ).eval z = 0
      rw [← Polynomial.derivative_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hd_dvd2 hz.eq_zero
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨Or.inl hPℂ_ne, fun hcop ↦ ?_⟩
    have hdvd1 : X - C z ∣ P.map φ := by
      rw [dvd_iff_isRoot, IsRoot.def]
      exact (Polynomial.eval_map_algebraMap P z).trans hz1
    have hdvd2 : X - C z ∣ (P.map φ).derivative := by
      rw [dvd_iff_isRoot, IsRoot.def, Polynomial.derivative_map]
      exact (Polynomial.eval_map_algebraMap P.derivative z).trans hz2
    exact not_isUnit_X_sub_C z (hcop.isUnit_of_dvd' hdvd1 hdvd2)

/-! ### 2. Analytical Border Loci `F₀^(1) = 0` and `F^(1) = 0` -/

/-- At `F₀ = 0`, the origin `A₀ = 0` is a real multiple root of `jumpFn` for all `(γ, ζ, F)`. -/
theorem doubleRoot_jumpFn_F0_zero (γ ζ F : ℝ) :
    jumpFn 0 γ ζ F 0 = 0 ∧ deriv (fun a ↦ jumpFn a γ ζ F 0) 0 = 0 := by
  constructor
  · rw [jumpFn_def, jumpPolyA0_def]; simp
  · rw [deriv_jumpFn_A0, jumpPolyA0_def]; simp

/-- Every parameter tuple `(γ, ζ, F, 0)` with vanishing constant forcing `F₀ = 0` belongs to
`borderSet`. -/
theorem mem_borderSet_F0_zero (γ ζ F : ℝ) :
    (γ, ζ, F, 0) ∈ borderSet := by
  obtain ⟨hJ, hdJ⟩ := doubleRoot_jumpFn_F0_zero γ ζ F
  exact mem_borderSet_of_double_root hJ hdJ

/-- At `F = 0` with `γ ≠ 0`, the real cube-root amplitude `A₀ = Real.signedCbrt (F₀ / γ)` is a
real multiple root of `jumpFn`. -/
theorem doubleRoot_jumpFn_F_zero {γ : ℝ} (hγ : γ ≠ 0) (ζ F₀ : ℝ) :
    jumpFn (Real.signedCbrt (F₀ / γ)) γ ζ 0 F₀ = 0 ∧
      deriv (fun a ↦ jumpFn a γ ζ 0 F₀) (Real.signedCbrt (F₀ / γ)) = 0 := by
  set A₀ := Real.signedCbrt (F₀ / γ)
  have hcube : γ * A₀ ^ 3 - F₀ = 0 := by
    rw [Real.signedCbrt_pow_three (F₀ / γ), mul_div_cancel₀ F₀ hγ, sub_self]
  let u : ℝ → ℝ := fun a ↦ γ * a ^ 3 - F₀
  let G : ℝ → ℝ := fun a ↦
    8 * ζ ^ 2 * (γ * a ^ 3 - F₀) ^ 2 * (10 * γ * a ^ 3 - F₀) ^ 2 * (5 * γ * a ^ 3 + F₀)
  have hfac : ∀ a, jumpFn a γ ζ 0 F₀ = u a ^ 2 * G a := by
    intro a; rw [jumpFn_eq_factored]; dsimp only [u, G]; ring
  refine ⟨?_, ?_⟩
  · rw [hfac A₀]; dsimp only [u]; rw [hcube]; ring
  · have hfun : (fun a ↦ jumpFn a γ ζ 0 F₀) = ((fun a ↦ u a ^ 2) * G) := funext hfac
    have hu_diff : DifferentiableAt ℝ u A₀ := by dsimp only [u]; fun_prop
    have hG_diff : DifferentiableAt ℝ G A₀ := by dsimp only [G]; fun_prop
    have hd_u2 : HasDerivAt (fun a ↦ u a ^ 2) ((2 : ℕ) * u A₀ ^ (2 - 1) * deriv u A₀) A₀ := by
      simpa only [Function.comp_def] using (hasDerivAt_pow 2 (u A₀)).comp A₀ hu_diff.hasDerivAt
    have hd_prod := hd_u2.mul hG_diff.hasDerivAt
    rw [hfun, hd_prod.deriv]; dsimp only [u]; rw [hcube]; ring

/-- Every parameter tuple `(γ, ζ, 0, F₀)` with vanishing periodic forcing `F = 0` belongs to
`borderSet`. -/
theorem mem_borderSet_F_zero (γ ζ F₀ : ℝ) :
    (γ, ζ, 0, F₀) ∈ borderSet := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [mem_borderSet_iff, jumpResultant_def]
    have hlt1 : (jumpPolyA0 0 ζ 0 F₀).natDegree < 21 :=
      natDegree_jumpPolyA0_lt_of_degenerate (Or.inl rfl)
    have hlt2 : (jumpPolyA0 0 ζ 0 F₀).derivative.natDegree < 20 := by
      have hle := Polynomial.natDegree_derivative_le (jumpPolyA0 0 ζ 0 F₀)
      omega
    exact Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt1 hlt2
  · obtain ⟨hJ, hdJ⟩ := doubleRoot_jumpFn_F_zero hγ ζ F₀
    exact mem_borderSet_of_double_root hJ hdJ

end Papers.arxiv_2203_05017
