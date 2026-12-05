module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael D. Benguria, Edgardo Stockmeyer,
   Cristóbal Vallejos, Hanne Van Den Bosch, "A Block-diagonal form for four-component operators
   describing Graphene Quantum Dots", arXiv:2211.07568 (v1), https://arxiv.org/abs/2211.07568.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2211_07568.PauliKronecker

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Honeycomb Lattice Geometry, Tight-Binding Dirac Limit, and Zigzag Boundary Conditions

Formalization of the honeycomb Bravais and reciprocal lattice conventions, the continuum Dirac
limit of the nearest-neighbor tight-binding model, and zigzag boundary matrices for four-component
graphene Dirac operators from `arXiv:2211.07568v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_07568.latticeVec1`, `latticeVec2`, `unitCellCenter`, `siteAPos`,
  `siteBPos`: primitive Bravais vectors `a₁`, `a₂`, unit-cell centers `r_{nm}`, and sublattice
  positions (`paper.tex:316`, `513`, `538`, Figure 1).
* `Papers.arxiv_2211_07568.recipVec1`, `recipVec2`, `diracPointK`, `diracPointK'`: reciprocal
  lattice vectors `b₁`, `b₂` and non-equivalent Dirac points `K`, `K' = -K` (`paper.tex:321`,
  `523`, Figure 1).
* `Papers.arxiv_2211_07568.tbBlochFactor`, `tbHoppingA`, `tbHoppingB`, `valleyAnsatz`,
  `fermiVelocity`: tight-binding Bloch dispersion `f(k)`, nearest-neighbor hopping operators,
  two-valley ansatz, and Fermi velocity `v_F = √3 t a / 2` (`paper.tex:516-538`).
* `Papers.arxiv_2211_07568.gradCoeff_diracPointK_neg`, `gradCoeff_diracPointK_pos`,
  `toFourSpinor`, `toFourSpinor_effDirac_eq`: exact first-order gradient coefficients and
  four-spinor valley-isotropic Dirac Hamiltonian `H Ψ = -i v_F (σ₀ ⊗ (σ · ∇)) Ψ`
  (`paper.tex:294`, `535-545`).
* `Papers.arxiv_2211_07568.zigzagBoundaryMatA`, `zigzagBoundaryMatB`, `boundaryMatM`:
  zigzag boundary matrices `∓ (σ₃ ⊗ σ₃)`, their `+1`-eigenspace characterization, and membership
  in the parametric boundary matrix family `M_Γ` (`paper.tex:154-157`, `298-303`).

## Source correspondence

* `paper.tex` (`\label{sec:armchair}`,
  Figure 1 `lattice-conventions.pdf` & `Reciprocal_lattice.pdf`):
  * Lattice & reciprocal vectors (`paper.tex:316-326`, `513`, `538`): `latticeVec1`,
    `latticeVec2`, `unitCellCenter`, `siteAPos`, `siteBPos`, `recipVec1`, `recipVec2`,
    `diracPointK`, `diracPointK'`.
  * Tight-binding model & Dirac limit (`paper.tex:515-545`): `tbBlochFactor`, `tbHoppingA`,
    `tbHoppingB`, `valleyAnsatz`, `fermiVelocity`, `toFourSpinor`, `toFourSpinor_effDirac_eq`.
  * Zigzag edge boundary conditions (`paper.tex:298-303`): `zigzagBoundaryMatA`,
    `zigzagBoundaryMatB`, `zigzagBoundaryMatA_mem_boundaryMatM`,
    `zigzagBoundaryMatB_mem_boundaryMatM`.
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker Real

namespace Papers.arxiv_2211_07568

/-! ### Honeycomb Bravais lattice and sublattice positions -/

/-- First primitive Bravais lattice vector `a₁ = (a √3 / 2, a / 2)ᵀ` (`paper.tex:538`,
Figure 1). -/
noncomputable def latticeVec1 (a : ℝ) : Fin 2 → ℝ := ![a * Real.sqrt 3 / 2, a / 2]

/-- Second primitive Bravais lattice vector `a₂ = (a √3 / 2, -a / 2)ᵀ` (`paper.tex:538`,
Figure 1). -/
noncomputable def latticeVec2 (a : ℝ) : Fin 2 → ℝ := ![a * Real.sqrt 3 / 2, -(a / 2)]

@[simp]
theorem latticeVec1_zero (a : ℝ) : latticeVec1 a 0 = a * Real.sqrt 3 / 2 := rfl

@[simp]
theorem latticeVec1_one (a : ℝ) : latticeVec1 a 1 = a / 2 := rfl

@[simp]
theorem latticeVec2_zero (a : ℝ) : latticeVec2 a 0 = a * Real.sqrt 3 / 2 := rfl

@[simp]
theorem latticeVec2_one (a : ℝ) : latticeVec2 a 1 = -(a / 2) := rfl

theorem latticeVec1_dot_self (a : ℝ) : latticeVec1 a ⬝ᵥ latticeVec1 a = a ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem latticeVec2_dot_self (a : ℝ) : latticeVec2 a ⬝ᵥ latticeVec2 a = a ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem latticeVec1_dot_latticeVec2 (a : ℝ) : latticeVec1 a ⬝ᵥ latticeVec2 a = a ^ 2 / 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Center `r_{nm} = n a₁ + m a₂` of unit cell `(n, m)` (`paper.tex:316`, `513`, Figure 1). -/
noncomputable def unitCellCenter (a : ℝ) (n m : ℤ) : Fin 2 → ℝ :=
  (n : ℝ) • latticeVec1 a + (m : ℝ) • latticeVec2 a

@[simp]
theorem unitCellCenter_zero_zero (a : ℝ) : unitCellCenter a 0 0 = 0 := by
  simp [unitCellCenter]

theorem unitCellCenter_add (a : ℝ) (n₁ m₁ n₂ m₂ : ℤ) :
    unitCellCenter a (n₁ + n₂) (m₁ + m₂) =
      unitCellCenter a n₁ m₁ + unitCellCenter a n₂ m₂ := by
  simp only [unitCellCenter, Int.cast_add, add_smul]
  abel

/-- Displacement `(a / (2 √3), 0)ᵀ` from a unit-cell center to its `B`-site (`Figure 1`). -/
noncomputable def sublatticeOffset (a : ℝ) : Fin 2 → ℝ := ![a / (2 * Real.sqrt 3), 0]

/-- Position of the `A`-sublattice site in unit cell `(n, m)` (`Figure 1`). -/
noncomputable def siteAPos (a : ℝ) (n m : ℤ) : Fin 2 → ℝ :=
  unitCellCenter a n m - sublatticeOffset a

/-- Position of the `B`-sublattice site in unit cell `(n, m)` (`Figure 1`). -/
noncomputable def siteBPos (a : ℝ) (n m : ℤ) : Fin 2 → ℝ :=
  unitCellCenter a n m + sublatticeOffset a

theorem siteBPos_sub_latticeVec1 (a : ℝ) (n m : ℤ) :
    siteBPos a n m - latticeVec1 a = siteBPos a (n - 1) m := by
  simp only [siteBPos, unitCellCenter, Int.cast_sub, Int.cast_one, sub_smul, one_smul]
  abel

theorem siteBPos_sub_latticeVec2 (a : ℝ) (n m : ℤ) :
    siteBPos a n m - latticeVec2 a = siteBPos a n (m - 1) := by
  simp only [siteBPos, unitCellCenter, Int.cast_sub, Int.cast_one, sub_smul, one_smul]
  abel

theorem siteAPos_add_latticeVec1 (a : ℝ) (n m : ℤ) :
    siteAPos a n m + latticeVec1 a = siteAPos a (n + 1) m := by
  simp only [siteAPos, unitCellCenter, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

theorem siteAPos_add_latticeVec2 (a : ℝ) (n m : ℤ) :
    siteAPos a n m + latticeVec2 a = siteAPos a n (m + 1) := by
  simp only [siteAPos, unitCellCenter, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

theorem siteBPos_sub_siteAPos (a : ℝ) (n m : ℤ) :
    siteBPos a n m - siteAPos a n m = ![a / Real.sqrt 3, 0] := by
  have h3 := sqrt_three_ne_zero
  ext i; fin_cases i <;> simp [siteBPos, siteAPos, sublatticeOffset]; field_simp; ring

theorem siteBPos_pred_fst_sub_siteAPos (a : ℝ) (n m : ℤ) :
    siteBPos a (n - 1) m - siteAPos a n m = ![-(a / (2 * Real.sqrt 3)), -(a / 2)] := by
  have h3 := sqrt_three_ne_zero
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [siteBPos, siteAPos, unitCellCenter, sublatticeOffset, latticeVec1, latticeVec2,
      Int.cast_sub, sub_smul]
  field_simp
  linear_combination (-a) * hsq

theorem siteBPos_pred_snd_sub_siteAPos (a : ℝ) (n m : ℤ) :
    siteBPos a n (m - 1) - siteAPos a n m = ![-(a / (2 * Real.sqrt 3)), a / 2] := by
  have h3 := sqrt_three_ne_zero
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [siteBPos, siteAPos, unitCellCenter, sublatticeOffset, latticeVec1, latticeVec2,
      Int.cast_sub, sub_smul]
  field_simp
  linear_combination (-a) * hsq

/-! ### Reciprocal lattice and non-equivalent Dirac points -/

/-- First reciprocal primitive vector `b₁ = (2π / (a √3), 2π / a)ᵀ` (`Figure 1`,
`Reciprocal_lattice.pdf`). -/
noncomputable def recipVec1 (a : ℝ) : Fin 2 → ℝ :=
  ![2 * Real.pi / (a * Real.sqrt 3), 2 * Real.pi / a]

/-- Second reciprocal primitive vector `b₂ = (2π / (a √3), -2π / a)ᵀ` (`Figure 1`,
`Reciprocal_lattice.pdf`). -/
noncomputable def recipVec2 (a : ℝ) : Fin 2 → ℝ :=
  ![2 * Real.pi / (a * Real.sqrt 3), -(2 * Real.pi / a)]

theorem latticeVec1_dot_recipVec1 {a : ℝ} (ha : a ≠ 0) :
    latticeVec1 a ⬝ᵥ recipVec1 a = 2 * Real.pi := by
  have h3 := sqrt_three_ne_zero
  simp [dotProduct, Fin.sum_univ_two, recipVec1]
  field_simp
  ring

theorem latticeVec2_dot_recipVec2 {a : ℝ} (ha : a ≠ 0) :
    latticeVec2 a ⬝ᵥ recipVec2 a = 2 * Real.pi := by
  have h3 := sqrt_three_ne_zero
  simp [dotProduct, Fin.sum_univ_two, recipVec2]
  field_simp
  ring

theorem latticeVec1_dot_recipVec2 {a : ℝ} (ha : a ≠ 0) :
    latticeVec1 a ⬝ᵥ recipVec2 a = 0 := by
  have h3 := sqrt_three_ne_zero
  simp [dotProduct, Fin.sum_univ_two, recipVec2]
  field_simp
  ring

theorem latticeVec2_dot_recipVec1 {a : ℝ} (ha : a ≠ 0) :
    latticeVec2 a ⬝ᵥ recipVec1 a = 0 := by
  have h3 := sqrt_three_ne_zero
  simp [dotProduct, Fin.sum_univ_two, recipVec1]
  field_simp
  ring

/-- First non-equivalent Dirac point `K = (0, -4π / (3 a))ᵀ` (`Figure 1`, `paper.tex:321`,
`523`). -/
noncomputable def diracPointK (a : ℝ) : Fin 2 → ℝ := ![0, -(4 * Real.pi / (3 * a))]

/-- Second non-equivalent Dirac point `K' = -K = (0, 4π / (3 a))ᵀ` (`Figure 1`,
`paper.tex:321`, `523`). -/
noncomputable def diracPointK' (a : ℝ) : Fin 2 → ℝ := -diracPointK a

theorem diracPointK'_apply (a : ℝ) : diracPointK' a = ![0, 4 * Real.pi / (3 * a)] := by
  ext i; fin_cases i <;> simp [diracPointK', diracPointK]

/-- `K - K' = (2 / 3) (b₂ - b₁)` (`paper.tex:321`). -/
theorem diracPointK_sub_diracPointK' (a : ℝ) :
    diracPointK a - diracPointK' a = (2 / 3 : ℝ) • (recipVec2 a - recipVec1 a) := by
  ext i; fin_cases i <;> simp [diracPointK, diracPointK', recipVec1, recipVec2]; ring

theorem diracPointK'_sub_diracPointK (a : ℝ) :
    diracPointK' a - diracPointK a = (2 / 3 : ℝ) • (recipVec1 a - recipVec2 a) := by
  ext i; fin_cases i <;> simp [diracPointK, diracPointK', recipVec1, recipVec2]; ring

/-- Valley phase inner product `(K' - K) · r_{nm} = (4π / 3) (n - m)` (`paper.tex:319`, `326`;
note that `paper.tex:324` writes `m - n`, which equals `(K - K') · r_{nm}`). -/
theorem diracPointK'_sub_diracPointK_dot_unitCellCenter {a : ℝ} (ha : a ≠ 0) (n m : ℤ) :
    (diracPointK' a - diracPointK a) ⬝ᵥ unitCellCenter a n m =
      4 * Real.pi / 3 * ((n : ℝ) - (m : ℝ)) := by
  rw [diracPointK'_sub_diracPointK, unitCellCenter, smul_dotProduct, dotProduct_add,
    dotProduct_smul, dotProduct_smul, sub_dotProduct, sub_dotProduct,
    dotProduct_comm (recipVec1 a) (latticeVec1 a),
    dotProduct_comm (recipVec1 a) (latticeVec2 a),
    dotProduct_comm (recipVec2 a) (latticeVec1 a),
    dotProduct_comm (recipVec2 a) (latticeVec2 a),
    latticeVec1_dot_recipVec1 ha, latticeVec1_dot_recipVec2 ha,
    latticeVec2_dot_recipVec1 ha, latticeVec2_dot_recipVec2 ha]
  simp only [smul_eq_mul]
  ring

theorem exp_diracPoint_diff_dot_unitCellCenter {a : ℝ} (ha : a ≠ 0) (n m : ℤ) :
    Complex.exp (Complex.I * (((diracPointK' a - diracPointK a) ⬝ᵥ unitCellCenter a n m : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (4 * Real.pi / 3 * ((n : ℂ) - (m : ℂ)))) := by
  rw [diracPointK'_sub_diracPointK_dot_unitCellCenter ha]
  push_cast
  ring_nf

/-- Valley phase invariance along armchair edges where `n - m` is constant modulo `3`
(`paper.tex:326`). -/
theorem exp_diracPoint_diff_eq_of_sub_mod_three {a : ℝ} (ha : a ≠ 0) {n₁ m₁ n₂ m₂ : ℤ}
    (hmod : ∃ k : ℤ, (n₁ - m₁) - (n₂ - m₂) = 3 * k) :
    Complex.exp
        (Complex.I * (((diracPointK' a - diracPointK a) ⬝ᵥ unitCellCenter a n₁ m₁ : ℝ) : ℂ)) =
      Complex.exp
        (Complex.I * (((diracPointK' a - diracPointK a) ⬝ᵥ unitCellCenter a n₂ m₂ : ℝ) : ℂ)) := by
  rcases hmod with ⟨k, hk⟩
  rw [exp_diracPoint_diff_dot_unitCellCenter ha, exp_diracPoint_diff_dot_unitCellCenter ha]
  have hkC : ((n₁ : ℂ) - (m₁ : ℂ)) = ((n₂ : ℂ) - (m₂ : ℂ)) + 3 * (k : ℂ) := by
    have hZ : n₁ - m₁ = n₂ - m₂ + 3 * k := by omega
    exact_mod_cast hZ
  have hdiff :
      Complex.I * (4 * (Real.pi : ℂ) / 3 * ((n₁ : ℂ) - (m₁ : ℂ))) =
        Complex.I * (4 * (Real.pi : ℂ) / 3 * ((n₂ : ℂ) - (m₂ : ℂ))) +
          ((2 * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hkC]
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem diracPointK_dot_latticeVec1 {a : ℝ} (ha : a ≠ 0) :
    diracPointK a ⬝ᵥ latticeVec1 a = -(2 * Real.pi / 3) := by
  simp [diracPointK, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

theorem diracPointK_dot_latticeVec2 {a : ℝ} (ha : a ≠ 0) :
    diracPointK a ⬝ᵥ latticeVec2 a = 2 * Real.pi / 3 := by
  simp [diracPointK, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-! ### Tight-binding Bloch dispersion and two-valley expansion -/

/-- Tight-binding Bloch dispersion factor `f(k) = t (1 + e^{-i k · a₁} + e^{-i k · a₂})`
(`paper.tex:521`). -/
noncomputable def tbBlochFactor (t a : ℝ) (k : Fin 2 → ℝ) : ℂ :=
  (t : ℂ) * (1 + Complex.exp (-Complex.I * ((k ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) +
    Complex.exp (-Complex.I * ((k ⬝ᵥ latticeVec2 a : ℝ) : ℂ)))

private lemma exp_two_pi_div_three_val :
    Complex.exp (Complex.I * (2 * Real.pi / 3)) =
      -(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2) := by
  have h1 : Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

private lemma exp_neg_two_pi_div_three_val :
    Complex.exp (-Complex.I * (2 * Real.pi / 3)) =
      -(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2) := by
  have h1 : -Complex.I * (2 * (Real.pi : ℂ) / 3) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, hcos, hsin]
  push_cast
  ring

private lemma one_add_exp_two_pi_div_three_add_neg :
    1 + Complex.exp (Complex.I * (2 * Real.pi / 3)) +
      Complex.exp (-Complex.I * (2 * Real.pi / 3)) = 0 := by
  rw [exp_two_pi_div_three_val, exp_neg_two_pi_div_three_val]
  ring

/-- The tight-binding dispersion vanishes at `K` (`paper.tex:523`). -/
theorem tbBlochFactor_diracPointK (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    tbBlochFactor t a (diracPointK a) = 0 := by
  simp only [tbBlochFactor, diracPointK_dot_latticeVec1 ha, diracPointK_dot_latticeVec2 ha]
  push_cast
  have h1 : -Complex.I * -(2 * ↑Real.pi / 3) = Complex.I * (2 * ↑Real.pi / 3) := by ring
  rw [h1, one_add_exp_two_pi_div_three_add_neg, mul_zero]

/-- The tight-binding dispersion vanishes at `K' = -K` (`paper.tex:523`). -/
theorem tbBlochFactor_diracPointK' (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    tbBlochFactor t a (diracPointK' a) = 0 := by
  simp only [tbBlochFactor, diracPointK', neg_dotProduct, diracPointK_dot_latticeVec1 ha,
    diracPointK_dot_latticeVec2 ha]
  push_cast
  have h1 : -Complex.I * -(-(2 * ↑Real.pi / 3)) = -Complex.I * (2 * ↑Real.pi / 3) := by ring
  have h2 : -Complex.I * -(2 * ↑Real.pi / 3) = Complex.I * (2 * ↑Real.pi / 3) := by ring
  rw [h1, h2]
  linear_combination (t : ℂ) * one_add_exp_two_pi_div_three_add_neg

/-- Continuous-space nearest-neighbor tight-binding hopping at `A`-sites (`paper.tex:516-517`):
`(H_{t.b.} ψ)_A(r) = t (ψ_B(r) + ψ_B(r - a₁) + ψ_B(r - a₂))`. -/
noncomputable def tbHoppingA (t a : ℝ) (ψB : (Fin 2 → ℝ) → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  (t : ℂ) * (ψB r + ψB (r - latticeVec1 a) + ψB (r - latticeVec2 a))

/-- Continuous-space nearest-neighbor tight-binding hopping at `B`-sites (`paper.tex:518-520`):
`(H_{t.b.} ψ)_B(r) = t (ψ_A(r) + ψ_A(r + a₁) + ψ_A(r + a₂))` (using the three `A`-neighbors
`r`, `r + a₁`, `r + a₂` of `siteBPos a n m`). -/
noncomputable def tbHoppingB (t a : ℝ) (ψA : (Fin 2 → ℝ) → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  (t : ℂ) * (ψA r + ψA (r + latticeVec1 a) + ψA (r + latticeVec2 a))

/-- Two-valley envelope ansatz `ψ_X(r) = e^{i K · r} Ψ_X^+(r) + e^{-i K · r} Ψ_X^-(r)`
(`paper.tex:525`). -/
noncomputable def valleyAnsatz (a : ℝ) (ΨPlus ΨMinus : (Fin 2 → ℝ) → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) * ΨPlus r +
    Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) * ΨMinus r

private lemma exp_I_mul_sub (s x y : ℂ) :
    Complex.exp (s * (x - y)) = Complex.exp (s * x) * Complex.exp (-s * y) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma exp_I_mul_add (s x y : ℂ) :
    Complex.exp (s * (x + y)) = Complex.exp (s * x) * Complex.exp (s * y) := by
  rw [← Complex.exp_add]; congr 1; ring

theorem tbHoppingA_valleyAnsatz (t a : ℝ) (ΨBPlus ΨBMinus : (Fin 2 → ℝ) → ℂ) (r : Fin 2 → ℝ) :
    tbHoppingA t a (valleyAnsatz a ΨBPlus ΨBMinus) r =
      (t : ℂ) *
        (Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) *
          (ΨBPlus r +
            Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
              ΨBPlus (r - latticeVec1 a) +
            Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
              ΨBPlus (r - latticeVec2 a)) +
        Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) *
          (ΨBMinus r +
            Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
              ΨBMinus (r - latticeVec1 a) +
            Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
              ΨBMinus (r - latticeVec2 a))) := by
  simp only [tbHoppingA, valleyAnsatz, dotProduct_sub, ofReal_sub, exp_I_mul_sub, neg_neg]
  ring

theorem tbHoppingB_valleyAnsatz (t a : ℝ) (ΨAPlus ΨAMinus : (Fin 2 → ℝ) → ℂ) (r : Fin 2 → ℝ) :
    tbHoppingB t a (valleyAnsatz a ΨAPlus ΨAMinus) r =
      (t : ℂ) *
        (Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) *
          (ΨAPlus r +
            Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
              ΨAPlus (r + latticeVec1 a) +
            Complex.exp (Complex.I * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
              ΨAPlus (r + latticeVec2 a)) +
        Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ r : ℝ) : ℂ)) *
          (ΨAMinus r +
            Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
              ΨAMinus (r + latticeVec1 a) +
            Complex.exp (-Complex.I * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
              ΨAMinus (r + latticeVec2 a))) := by
  simp only [tbHoppingB, valleyAnsatz, dotProduct_add, ofReal_add, exp_I_mul_add]
  ring

/-! ### Fermi velocity, first-order gradient identities, and four-spinor Dirac operator -/

/-- Graphene Fermi velocity `v_F = √3 t a / 2` (`paper.tex:538`). -/
noncomputable def fermiVelocity (t a : ℝ) : ℝ := Real.sqrt 3 * t * a / 2

/-- First-order gradient coefficient at `K = (0, -4π / (3a))ᵀ` for `e^{-i ξ K · a_j}`
(`paper.tex:535-536`; with `K = (0, -4π / (3a))ᵀ` the prefactor is `+v_F`, whereas negating
the overall hopping sign `-t ↦ +t` or swapping `K` with `K' = -K` flips the sign). -/
theorem gradCoeff_diracPointK_neg (t : ℝ) {a : ℝ} (ha : a ≠ 0) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1)
    (g : Fin 2 → ℂ) :
    -(t : ℂ) *
        (Complex.exp (-Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec1 a i : ℂ)) ⬝ᵥ g) +
        Complex.exp (-Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec2 a i : ℂ)) ⬝ᵥ g)) =
      (fermiVelocity t a : ℂ) * (g 0 - (ξ : ℂ) * Complex.I * g 1) := by
  rw [diracPointK_dot_latticeVec1 ha, diracPointK_dot_latticeVec2 ha]
  simp only [dotProduct, Fin.sum_univ_two, latticeVec1_zero, latticeVec1_one,
    latticeVec2_zero, latticeVec2_one, fermiVelocity]
  push_cast
  rcases hξ with rfl | rfl
  · have e1 :
        -Complex.I * (1 : ℤ) * -(2 * ↑Real.pi / 3) = Complex.I * (2 * Real.pi / 3) := by
      push_cast; ring
    have e2 :
        -Complex.I * (1 : ℤ) * (2 * ↑Real.pi / 3) = -Complex.I * (2 * Real.pi / 3) := by
      push_cast; ring
    rw [e1, e2, exp_two_pi_div_three_val, exp_neg_two_pi_div_three_val]
    push_cast
    ring_nf
  · have e1 :
        -Complex.I * (-1 : ℤ) * -(2 * ↑Real.pi / 3) = -Complex.I * (2 * Real.pi / 3) := by
      push_cast; ring
    have e2 :
        -Complex.I * (-1 : ℤ) * (2 * ↑Real.pi / 3) = Complex.I * (2 * Real.pi / 3) := by
      push_cast; ring
    rw [e1, e2, exp_two_pi_div_three_val, exp_neg_two_pi_div_three_val]
    push_cast
    ring_nf

/-- First-order gradient coefficient at `K = (0, -4π / (3a))ᵀ` for `e^{i ξ K · a_j}`
(`paper.tex:540-541`). -/
theorem gradCoeff_diracPointK_pos (t : ℝ) {a : ℝ} (ha : a ≠ 0) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1)
    (g : Fin 2 → ℂ) :
    -(t : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec1 a i : ℂ)) ⬝ᵥ g) +
        Complex.exp (Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec2 a i : ℂ)) ⬝ᵥ g)) =
      (fermiVelocity t a : ℂ) * (g 0 + (ξ : ℂ) * Complex.I * g 1) := by
  have hneg : -ξ = 1 ∨ -ξ = -1 := by
    rcases hξ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h := gradCoeff_diracPointK_neg t ha hneg g
  simp only [Int.cast_neg, neg_mul, mul_neg, neg_neg] at h
  linear_combination h

/-- First-order gradient coefficient at `K' = -K = (0, 4π / (3a))ᵀ` for `e^{-i ξ K' · a_j}`
(swapping `K` and `K' = -K` negates the valley sign `ξ`). -/
theorem gradCoeff_diracPointK'_neg (t : ℝ) {a : ℝ} (ha : a ≠ 0) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1)
    (g : Fin 2 → ℂ) :
    -(t : ℂ) *
        (Complex.exp (-Complex.I * (ξ : ℂ) * ((diracPointK' a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec1 a i : ℂ)) ⬝ᵥ g) +
        Complex.exp (-Complex.I * (ξ : ℂ) * ((diracPointK' a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec2 a i : ℂ)) ⬝ᵥ g)) =
      (fermiVelocity t a : ℂ) * (g 0 + (ξ : ℂ) * Complex.I * g 1) := by
  have h := gradCoeff_diracPointK_pos t ha hξ g
  simp only [diracPointK', neg_dotProduct, ofReal_neg, mul_neg]
  have e1 : -(-Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) =
      Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ) := by ring
  have e2 : -(-Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) =
      Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ) := by ring
  rw [e1, e2]
  exact h

/-- First-order gradient coefficient at `K' = -K = (0, 4π / (3a))ᵀ` for `e^{i ξ K' · a_j}`. -/
theorem gradCoeff_diracPointK'_pos (t : ℝ) {a : ℝ} (ha : a ≠ 0) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1)
    (g : Fin 2 → ℂ) :
    -(t : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * ((diracPointK' a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec1 a i : ℂ)) ⬝ᵥ g) +
        Complex.exp (Complex.I * (ξ : ℂ) * ((diracPointK' a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) *
          ((fun i ↦ (latticeVec2 a i : ℂ)) ⬝ᵥ g)) =
      (fermiVelocity t a : ℂ) * (g 0 - (ξ : ℂ) * Complex.I * g 1) := by
  have h := gradCoeff_diracPointK_neg t ha hξ g
  simp only [diracPointK', neg_dotProduct, ofReal_neg, mul_neg]
  have e1 : -(Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ)) =
      -Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec1 a : ℝ) : ℂ) := by ring
  have e2 : -(Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ)) =
      -Complex.I * (ξ : ℂ) * ((diracPointK a ⬝ᵥ latticeVec2 a : ℝ) : ℂ) := by ring
  rw [e1, e2]
  exact h

/-- Valley-isotropic four-spinor `Ψ = (Ψ_A^+, -i Ψ_B^+, i Ψ_B^-, -Ψ_A^-)ᵀ`
(`paper.tex:294`, `543`). -/
def toFourSpinor (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => ΨAPlus
  | (0, 1) => -Complex.I * ΨBPlus
  | (1, 0) => Complex.I * ΨBMinus
  | (1, 1) => -ΨAMinus

@[simp]
theorem toFourSpinor_zero_zero (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus (0, 0) = ΨAPlus := rfl

@[simp]
theorem toFourSpinor_zero_one (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus (0, 1) = -Complex.I * ΨBPlus := rfl

@[simp]
theorem toFourSpinor_one_zero (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus (1, 0) = Complex.I * ΨBMinus := rfl

@[simp]
theorem toFourSpinor_one_one (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus (1, 1) = -ΨAMinus := rfl

/-- In the valley-isotropic basis `toFourSpinor`, the first-order sublattice-valley equations
`D_A^± = -v_F (∂₁ ∓ i ∂₂) Ψ_B^±` and `D_B^± = v_F (∂₁ ± i ∂₂) Ψ_A^±` (`paper.tex:536`, `541`)
equal the four-component Dirac expression `-i v_F ((σ₀ ⊗ σ₁) ∂₁Ψ + (σ₀ ⊗ σ₂) ∂₂Ψ)`
(`paper.tex:545`). -/
theorem toFourSpinor_effDirac_eq (t a : ℝ)
    (d1ΨAPlus d1ΨBPlus d1ΨAMinus d1ΨBMinus d2ΨAPlus d2ΨBPlus d2ΨAMinus d2ΨBMinus : ℂ) :
    toFourSpinor
        (-(fermiVelocity t a : ℂ) * (d1ΨBPlus - Complex.I * d2ΨBPlus))
        ((fermiVelocity t a : ℂ) * (d1ΨAPlus + Complex.I * d2ΨAPlus))
        (-(fermiVelocity t a : ℂ) * (d1ΨBMinus + Complex.I * d2ΨBMinus))
        ((fermiVelocity t a : ℂ) * (d1ΨAMinus - Complex.I * d2ΨAMinus)) =
      (-Complex.I * (fermiVelocity t a : ℂ)) •
        ((kron2 sigma0 sigma1).mulVec (toFourSpinor d1ΨAPlus d1ΨBPlus d1ΨAMinus d1ΨBMinus) +
          (kron2 sigma0 sigma2).mulVec (toFourSpinor d2ΨAPlus d2ΨBPlus d2ΨAMinus d2ΨBMinus)) := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · linear_combination (fermiVelocity t a : ℂ) * (d1ΨBPlus - Complex.I * d2ΨBPlus) * I_sq
  · ring
  · ring
  · linear_combination (fermiVelocity t a : ℂ) * (d1ΨBMinus + Complex.I * d2ΨBMinus) * I_sq

/-- Fréchet-derivative version of `toFourSpinor_effDirac_eq` for differentiable envelope fields
`Ψ_A^+, Ψ_B^+, Ψ_A^-, Ψ_B^- : (Fin 2 → ℝ) → ℂ` (`paper.tex:543-545`). -/
theorem fderiv_toFourSpinor_effDirac (t a : ℝ)
    {ΨAPlus ΨBPlus ΨAMinus ΨBMinus : (Fin 2 → ℝ) → ℂ} {r : Fin 2 → ℝ}
    (hAPlus : DifferentiableAt ℝ ΨAPlus r) (hBPlus : DifferentiableAt ℝ ΨBPlus r)
    (hAMinus : DifferentiableAt ℝ ΨAMinus r) (hBMinus : DifferentiableAt ℝ ΨBMinus r) :
    let Ψ : (Fin 2 → ℝ) → Fin 2 × Fin 2 → ℂ :=
      fun x ↦ toFourSpinor (ΨAPlus x) (ΨBPlus x) (ΨAMinus x) (ΨBMinus x)
    let d₁ : ((Fin 2 → ℝ) → ℂ) → ℂ := fun f ↦ fderiv ℝ f r (Pi.single 0 1)
    let d₂ : ((Fin 2 → ℝ) → ℂ) → ℂ := fun f ↦ fderiv ℝ f r (Pi.single 1 1)
    toFourSpinor
        (-(fermiVelocity t a : ℂ) * (d₁ ΨBPlus - Complex.I * d₂ ΨBPlus))
        ((fermiVelocity t a : ℂ) * (d₁ ΨAPlus + Complex.I * d₂ ΨAPlus))
        (-(fermiVelocity t a : ℂ) * (d₁ ΨBMinus + Complex.I * d₂ ΨBMinus))
        ((fermiVelocity t a : ℂ) * (d₁ ΨAMinus - Complex.I * d₂ ΨAMinus)) =
      (-Complex.I * (fermiVelocity t a : ℂ)) •
        ((kron2 sigma0 sigma1).mulVec (fderiv ℝ Ψ r (Pi.single 0 1)) +
          (kron2 sigma0 sigma2).mulVec (fderiv ℝ Ψ r (Pi.single 1 1))) := by
  intro Ψ d₁ d₂
  have hDiff : ∀ p : Fin 2 × Fin 2, DifferentiableAt ℝ (fun x ↦ Ψ x p) r := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact hAPlus
    · exact hBPlus.const_mul (-Complex.I)
    · exact hBMinus.const_mul Complex.I
    · exact hAMinus.neg
  have hfderiv : ∀ v : Fin 2 → ℝ,
      fderiv ℝ Ψ r v = toFourSpinor
        (fderiv ℝ ΨAPlus r v) (fderiv ℝ ΨBPlus r v)
        (fderiv ℝ ΨAMinus r v) (fderiv ℝ ΨBMinus r v) := by
    intro v
    ext ⟨i, j⟩
    rw [fderiv_pi hDiff, ContinuousLinearMap.pi_apply]
    fin_cases i <;> fin_cases j
    · rfl
    · change fderiv ℝ (fun x ↦ -Complex.I * ΨBPlus x) r v = _
      rw [fderiv_const_mul hBPlus]
      rfl
    · change fderiv ℝ (fun x ↦ Complex.I * ΨBMinus x) r v = _
      rw [fderiv_const_mul hBMinus]
      rfl
    · change fderiv ℝ (-ΨAMinus) r v = _
      rw [fderiv_neg]
      rfl
  rw [hfderiv (Pi.single 0 1), hfderiv (Pi.single 1 1)]
  exact toFourSpinor_effDirac_eq t a _ _ _ _ _ _ _ _

/-! ### Zigzag edge boundary conditions (`paper.tex:298-303`) -/

/-- Parametric four-component boundary matrix `M_Γ` of `paper.tex:154-157`, parameterized by
`Γ = (Λ, Θ, θ_ν, φ_ν)` and unit boundary tangent `t = (t₁, t₂)`. -/
noncomputable def boundaryMatM (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) : Mat4 :=
  let ν : Fin 3 → ℝ :=
    ![Real.cos φν * Real.cos θν, Real.sin φν * Real.cos θν, Real.sin θν]
  let n₁ : Fin 3 → ℝ := ![t 0 * Real.cos Θ, t 1 * Real.cos Θ, -Real.sin Θ]
  let n₂ : Fin 3 → ℝ := ![t 0 * Real.sin Θ, t 1 * Real.sin Θ, Real.cos Θ]
  (Real.sin Λ : ℂ) • kron2 sigma0 (pauli3D n₁) +
    (Real.cos Λ : ℂ) • kron2 (pauli3D ν) (pauli3D n₂)

/-- Zigzag boundary matrix `M_{\mathrm{zigzag}} = -\sigma_3 \otimes \sigma_3` for edges with
`A`-sites just outside the boundary (`paper.tex:298-302`). -/
noncomputable def zigzagBoundaryMatA : Mat4 := -kron2 sigma3 sigma3

/-- Zigzag boundary matrix `M_{\mathrm{zigzag}} = \sigma_3 \otimes \sigma_3` for edges with
`B`-sites just outside the boundary (`paper.tex:302`). -/
noncomputable def zigzagBoundaryMatB : Mat4 := kron2 sigma3 sigma3

theorem zigzagBoundaryMatA_mulVec_toFourSpinor (ΨBPlus ΨBMinus : ℂ) :
    zigzagBoundaryMatA.mulVec (toFourSpinor 0 ΨBPlus 0 ΨBMinus) =
      toFourSpinor 0 ΨBPlus 0 ΨBMinus := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [zigzagBoundaryMatA, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem zigzagBoundaryMatB_mulVec_toFourSpinor (ΨAPlus ΨAMinus : ℂ) :
    zigzagBoundaryMatB.mulVec (toFourSpinor ΨAPlus 0 ΨAMinus 0) =
      toFourSpinor ΨAPlus 0 ΨAMinus 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [zigzagBoundaryMatB, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem zigzagBoundaryMatA_mulVec_eq_self_iff (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    zigzagBoundaryMatA.mulVec (toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus) =
      toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus ↔ ΨAPlus = 0 ∧ ΨAMinus = 0 := by
  constructor
  · intro h
    have h00 := congr_fun h (0, 0)
    have h11 := congr_fun h (1, 1)
    simp [zigzagBoundaryMatA, mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h00 h11
    refine ⟨?_, ?_⟩
    · linear_combination -h00 / 2
    · linear_combination h11 / 2
  · rintro ⟨rfl, rfl⟩
    exact zigzagBoundaryMatA_mulVec_toFourSpinor ΨBPlus ΨBMinus

theorem zigzagBoundaryMatB_mulVec_eq_self_iff (ΨAPlus ΨBPlus ΨAMinus ΨBMinus : ℂ) :
    zigzagBoundaryMatB.mulVec (toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus) =
      toFourSpinor ΨAPlus ΨBPlus ΨAMinus ΨBMinus ↔ ΨBPlus = 0 ∧ ΨBMinus = 0 := by
  constructor
  · intro h
    have h01 := congr_fun h (0, 1)
    have h10 := congr_fun h (1, 0)
    simp [zigzagBoundaryMatB, mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      linear_combination h01 / 2
    · have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      linear_combination -h10 / 2
  · rintro ⟨rfl, rfl⟩
    exact zigzagBoundaryMatB_mulVec_toFourSpinor ΨAPlus ΨAMinus

/-- `zigzagBoundaryMatA` belongs to the `M_Γ` family with `Γ = (0, 0, -π/2, 0)` for every
tangent vector `t` (`paper.tex:154-157`, `302`). -/
theorem zigzagBoundaryMatA_eq_boundaryMatM (t : Fin 2 → ℝ) :
    zigzagBoundaryMatA = boundaryMatM 0 0 (-(Real.pi / 2)) 0 t := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [zigzagBoundaryMatA, boundaryMatM, pauli3D_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two]

/-- `zigzagBoundaryMatB` belongs to the `M_Γ` family with `Γ = (0, 0, π/2, 0)` for every
tangent vector `t` (`paper.tex:154-157`, `302`). -/
theorem zigzagBoundaryMatB_eq_boundaryMatM (t : Fin 2 → ℝ) :
    zigzagBoundaryMatB = boundaryMatM 0 0 (Real.pi / 2) 0 t := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [zigzagBoundaryMatB, boundaryMatM, pauli3D_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two]

theorem zigzagBoundaryMatA_mem_boundaryMatM :
    ∃ Λ Θ θν φν : ℝ, ∀ t : Fin 2 → ℝ, zigzagBoundaryMatA = boundaryMatM Λ Θ θν φν t :=
  ⟨0, 0, -(Real.pi / 2), 0, zigzagBoundaryMatA_eq_boundaryMatM⟩

theorem zigzagBoundaryMatB_mem_boundaryMatM :
    ∃ Λ Θ θν φν : ℝ, ∀ t : Fin 2 → ℝ, zigzagBoundaryMatB = boundaryMatM Λ Θ θν φν t :=
  ⟨0, 0, Real.pi / 2, 0, zigzagBoundaryMatB_eq_boundaryMatM⟩

end Papers.arxiv_2211_07568
