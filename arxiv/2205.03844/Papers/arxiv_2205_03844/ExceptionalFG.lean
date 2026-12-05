module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.EuclideanMatrixHelpers
public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exceptional Affine Toda Models and Coxeter Operators: `F₄⁽¹⁾` and `G₂⁽¹⁾`

This module formalizes Sections 3.5--3.6 and 5.2.4--5.2.5 of Gerdjikov, Grahovski, and Stefanov
(`arXiv:2205.03844v1`), covering the exceptional untwisted affine Kac--Moody algebras `F₄⁽¹⁾`
and `G₂⁽¹⁾`:

1. **`F₄⁽¹⁾` (`\label{ssec:F4-1}`, `\label{eq:f4roots}`--`\label{eq:PF4}`)**: admissible roots
   `α₀, α₁, α₂, α₃, α₄` in `EuclideanSpace ℝ (Fin 4)`, fundamental weights `ω₁, …, ω₄`,
   Kac--Moody marks `(n₁, n₂, n₃, n₄) = (2, 3, 4, 2)`, bipartite white/black partition
   `W_{F₄} = {α₀, α₂, α₄}` and `B_{F₄} = {α₁, α₃}`, dihedral Coxeter realization
   `Cox(F₄⁽¹⁾) = S₁ ∘ S₂`, `4 × 4` orthogonal Coxeter matrix `C_{F₄}`, `C_{F₄}^6 = -I₄`,
   `det C_{F₄} = 1`, characteristic polynomial `P_{F₄}(z) = z^4 - z^2 + 1`, and Cartan/Coxeter
   links to `TauCeti.DynkinType.F4`.
2. **`G₂⁽¹⁾` (`\label{ssec:G2-1}`, `\label{eq:g2roots}`--`\label{eq:PG2}`)**: admissible roots
   `α₀, α₁, α₂` in `EuclideanSpace ℝ (Fin 3)` orthogonal to `e₁ + e₂ + e₃` (using the corrected
   formula `α₂ = e₁ - 2e₂ + e₃` from `\label{eq:del0G2}`; see `README.md#formalization-notes`), 3D
   and 2D
   fundamental weights `ω₁, ω₂`, Kac--Moody marks `(n₁, n₂) = (3, 2)`, 2D reduced root datum on
   `{e₁ + e₂ + e₃}⊥` with basis `{ε₁, ε₂}`, bipartite white/black partition `W_{G₂} = {α₀, α₁}`
   and `B_{G₂} = {α₂}`, 3D Coxeter matrix `C_{G₂}` (`C_{G₂}^2`, `C_{G₂}^4`, `C_{G₂}^6 = I₃`,
   `P_{G₂}(z) = z^3 - 2z^2 + 2z - 1 = (z - 1)(z^2 - z + 1)`), 2D reduced Coxeter matrix
   `C'_{G₂} = !![0, 1; -1, 1]` (`(C'_{G₂})^3 = -I₂`, `det C'_{G₂} = 1`,
   `P'_{G₂}(z) = z^2 - z + 1`), and Cartan/Coxeter links to `TauCeti.DynkinType.G2`.

## Source correspondence

In `main.tex`:

* `\label{eq:f4roots}`, `\label{eq:weif4}`, `\label{eq:DCox-F4}`, `\label{eq:F4-RHF}`,
  `\label{eq:laF4}`: `f4AdmissibleRootDatum`, `f4FundWeight`, `f4_fundWeight_coroot_dual`,
  `f4BipartitePartition`, `f4_white_black_counts`, `f4_cartanMatrix_eq`, `f4_coxeterNumber_eq`.
* `\label{eq:CF4}`, `\label{eq:PF4}`: `matrixCF4`, `matrixCF4_eq_dihedralCoxeter`,
  `matrixCF4_orthogonal`, `matrixCF4_pow_six`, `matrixCF4_pow_twelve`, `matrixCF4_det`,
  `matrixCF4_charpoly`.
* `\label{eq:g2roots}`, `\label{eq:G2-RHF}`, `\label{eq:0G2}`, `\label{eq:1G2}`, `\label{eq:2G2}`:
  `g2Root3D`, `g2_root3D_perp`, `g2FundWeight3D`, `g2_fundWeight3D_coroot_dual`, `matrixCG2_3D`,
  `matrixCG2_3D_eq_dihedralCoxeter`, `matrixCG2_3D_pow_two`, `matrixCG2_3D_pow_four`,
  `matrixCG2_3D_pow_six`, `matrixCG2_3D_charpoly`.
* `\label{eq:del0G2}`, `\label{eq:laG2}`, `\label{eq:CG2}`, `\label{eq:PG2}`:
  `g2FundWeight2D`, `g2FundWeight2D_one_eq`, `g2_fundWeight2D_coroot_dual`,
  `g2AdmissibleRootDatum`, `g2BipartitePartition`, `g2_white_black_counts`, `matrixCG2_2D`,
  `matrixCG2_2D_eq_dihedralCoxeter`, `matrixCG2_2D_pow_three`, `matrixCG2_2D_pow_six`,
  `matrixCG2_2D_det`, `matrixCG2_2D_charpoly`, `g2_cartanMatrix_eq`, `g2_coxeterNumber_eq`.

## Notes

* In `main.tex`, `\label{eq:CF4}` omits the signs on `e₂` and `e₄`
  in the basis statement (`L1298`); `matrixCF4` realizes `S_{α₁} ∘ S_{α₃} ∘ S_{α₂} ∘ S_{α₄}`
  in the signed orthonormal basis `(e₁, -e₂, e₃, -e₄)` (see `Errata.lean`).
* In `main.tex`, `\label{eq:g2roots}` prints
  `\alpha_2 = -e_1 + e_2 + e_3` (and `\alpha_1 = e_1 - e_2`), whereas `\label{eq:del0G2}` gives
  `\alpha_1 = e_2 - e_1` and `\alpha_2 = e_1 - 2e_2 + e_3`, which satisfies
  `-\alpha_0 = 3\alpha_1 + 2\alpha_2` (`\label{eq:G2-RHF}`). We formalize the corrected root
  system `\label{eq:del0G2}`.
-/

namespace Papers.arxiv_2205_03844

public section

open Matrix Polynomial

/-! ### `F₄⁽¹⁾` Root System, Fundamental Weights, RHF, and Coxeter Matrix -/

section F4

/-- Simple roots `α₁, α₂, α₃, α₄` of `F₄` in `EuclideanSpace ℝ (Fin 4)` (`\label{eq:f4roots}`). -/
noncomputable def f4SimpleRoot : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => stdBasisVec 4 1 - stdBasisVec 4 2
  | 1 => stdBasisVec 4 2 - stdBasisVec 4 3
  | 2 => stdBasisVec 4 3
  | 3 => (1 / 2 : ℝ) • (stdBasisVec 4 0 - stdBasisVec 4 1 - stdBasisVec 4 2 - stdBasisVec 4 3)

theorem f4SimpleRoot_def :
    f4SimpleRoot = ![stdBasisVec 4 1 - stdBasisVec 4 2, stdBasisVec 4 2 - stdBasisVec 4 3,
      stdBasisVec 4 3, (1 / 2 : ℝ) •
        (stdBasisVec 4 0 - stdBasisVec 4 1 - stdBasisVec 4 2 - stdBasisVec 4 3)] := by
  ext k
  fin_cases k <;> rfl

/-- Minimal root `α₀ = -e₁ - e₂` of `F₄⁽¹⁾` (`\label{eq:f4roots}`). -/
noncomputable def f4MinimalRoot : EuclideanSpace ℝ (Fin 4) :=
  -stdBasisVec 4 0 - stdBasisVec 4 1

theorem f4MinimalRoot_def : f4MinimalRoot = -stdBasisVec 4 0 - stdBasisVec 4 1 := by rfl

/-- Kac--Moody marks `(n₁, n₂, n₃, n₄) = (2, 3, 4, 2)` of `F₄⁽¹⁾` (`\label{eq:F4-RHF}`). -/
@[expose] def f4Marks : Fin 4 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 2

theorem f4Marks_eq : f4Marks = ![2, 3, 4, 2] := by
  ext k
  fin_cases k <;> rfl

/-- The admissible root datum of `F₄⁽¹⁾` (`\label{eq:f4roots}`, `\label{eq:F4-RHF}`). -/
noncomputable def f4AdmissibleRootDatum : AdmissibleRootDatum 4 where
  simpleRoots := f4SimpleRoot
  minimalRoot := f4MinimalRoot
  marks := f4Marks
  marks_pos k := by fin_cases k <;> decide
  minimalRoot_eq := by
    rw [Fin.sum_univ_four]
    ext i
    fin_cases i <;> simp [f4MinimalRoot, f4Marks, f4SimpleRoot] <;> norm_num

@[simp]
theorem f4AdmissibleRootDatum_simpleRoots :
    f4AdmissibleRootDatum.simpleRoots = f4SimpleRoot := by rfl

@[simp]
theorem f4AdmissibleRootDatum_minimalRoot :
    f4AdmissibleRootDatum.minimalRoot = f4MinimalRoot := by rfl

@[simp]
theorem f4AdmissibleRootDatum_marks :
    f4AdmissibleRootDatum.marks = f4Marks := by rfl

theorem f4AdmissibleRootDatum_extRoot_zero :
    f4AdmissibleRootDatum.extRoot 0 = f4MinimalRoot := by
  rw [AdmissibleRootDatum.extRoot_zero]
  rfl

theorem f4AdmissibleRootDatum_extRoot_succ (k : Fin 4) :
    f4AdmissibleRootDatum.extRoot k.succ = f4SimpleRoot k := by
  rw [AdmissibleRootDatum.extRoot_succ]
  rfl

theorem f4AdmissibleRootDatum_extMark_zero :
    f4AdmissibleRootDatum.extMark 0 = 1 :=
  AdmissibleRootDatum.extMark_zero f4AdmissibleRootDatum

theorem f4AdmissibleRootDatum_extMark_succ (k : Fin 4) :
    f4AdmissibleRootDatum.extMark k.succ = f4Marks k := by
  rw [AdmissibleRootDatum.extMark_succ]
  rfl

private noncomputable def f4ExtRootVec : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => f4MinimalRoot
  | 1 => f4SimpleRoot 0
  | 2 => f4SimpleRoot 1
  | 3 => f4SimpleRoot 2
  | 4 => f4SimpleRoot 3

private theorem f4_extRoot_eq (j : Fin 5) :
    f4AdmissibleRootDatum.extRoot j = f4ExtRootVec j := by
  rw [AdmissibleRootDatum.extRoot_def]
  fin_cases j <;> rfl

/-- Fundamental weights `ω₁, ω₂, ω₃, ω₄` of `F₄` (`\label{eq:weif4}`). -/
noncomputable def f4FundWeight : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => stdBasisVec 4 0 + stdBasisVec 4 1
  | 1 => (2 : ℝ) • stdBasisVec 4 0 + stdBasisVec 4 1 + stdBasisVec 4 2
  | 2 => (1 / 2 : ℝ) • ((3 : ℝ) • stdBasisVec 4 0 + stdBasisVec 4 1 + stdBasisVec 4 2 +
      stdBasisVec 4 3)
  | 3 => stdBasisVec 4 0

theorem f4FundWeight_def :
    f4FundWeight = ![stdBasisVec 4 0 + stdBasisVec 4 1,
      (2 : ℝ) • stdBasisVec 4 0 + stdBasisVec 4 1 + stdBasisVec 4 2,
      (1 / 2 : ℝ) • ((3 : ℝ) • stdBasisVec 4 0 + stdBasisVec 4 1 + stdBasisVec 4 2 +
        stdBasisVec 4 3),
      stdBasisVec 4 0] := by
  ext k
  fin_cases k <;> rfl

/-- Fundamental weight duality `2 ⟪ω_i, α_j⟫ / ⟪α_j, α_j⟫ = δ_{ij}` for `F₄`. -/
theorem f4_fundWeight_coroot_dual (i j : Fin 4) :
    (2 * inner ℝ (f4FundWeight i) (f4SimpleRoot j)) /
        inner ℝ (f4SimpleRoot j) (f4SimpleRoot j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_four, f4FundWeight, f4SimpleRoot] <;>
    norm_num

/-- Bipartite white/black partition of `F₄⁽¹⁾`: `W_{F₄} = {α₀, α₂, α₄}` and
`B_{F₄} = {α₁, α₃}` (`\label{eq:DCox-F4}`, `\label{eq:F4-RHF}`, `\label{eq:laF4}`). -/
noncomputable def f4BipartitePartition : BipartiteRootPartition f4AdmissibleRootDatum where
  isWhite j := j = 0 || j = 2 || j = 4
  extRoot_ne_zero j := by
    rw [f4_extRoot_eq]
    intro h0
    have hinner : inner ℝ (f4ExtRootVec j) (f4ExtRootVec j) = 0 := by simp [h0]
    fin_cases j <;>
      simp [Fin.sum_univ_four, f4ExtRootVec, f4MinimalRoot, f4SimpleRoot] at hinner;
      norm_num at hinner
  white_orthogonal i j hi hj hij := by
    rw [f4_extRoot_eq, f4_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_four, f4ExtRootVec,
        f4MinimalRoot, f4SimpleRoot] at hi hj hij ⊢
  black_orthogonal i j hi hj hij := by
    rw [f4_extRoot_eq, f4_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, f4ExtRootVec, f4SimpleRoot] at hi hj hij ⊢

@[simp]
theorem f4BipartitePartition_isWhite_eq (j : Fin 5) :
    f4BipartitePartition.isWhite j = (j = 0 || j = 2 || j = 4) := by rfl

/-- White and black root counts of `F₄⁽¹⁾` are `3` and `2`, so the dual RHF is inequivalent. -/
theorem f4_white_black_counts :
    f4BipartitePartition.whiteCount = 3 ∧ f4BipartitePartition.blackCount = 2 := by
  rw [BipartiteRootPartition.whiteCount_def, BipartiteRootPartition.blackCount_def]
  simp only [f4BipartitePartition_isWhite_eq]
  decide

/-- The `4 × 4` Coxeter matrix `C_{F₄}` (`\label{eq:CF4}`). -/
noncomputable def matrixCF4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, -1, 1, -1; -1, -1, 1, 1; 1, -1, -1, 1; 1, 1, 1, 1]

theorem matrixCF4_def :
    matrixCF4 =
      (1 / 2 : ℝ) • !![1, -1, 1, -1; -1, -1, 1, 1; 1, -1, -1, 1; 1, 1, 1, 1] := by rfl

/-- Dihedral Coxeter operator `Cox(F₄⁽¹⁾) = S₁ ∘ S₂` (`S₁ = S_{α₁} ∘ S_{α₃}`,
`S₂ = S_{α₂} ∘ S_{α₄}`) in the signed orthonormal basis `(e₁, -e₂, e₃, -e₄)` equals
`matrixCF4` (`\label{eq:DCox-F4}`, `\label{eq:CF4}`; note that `\label{eq:CF4}` omits the signs on
`e₂` and `e₄`, whereas `matrixCF4` realizes `S_{α₁} ∘ S_{α₃} ∘ S_{α₂} ∘ S_{α₄}` in the signed
orthonormal basis `(e₁, -e₂, e₃, -e₄)`; see `Errata.lean`). -/
theorem matrixCF4_eq_dihedralCoxeter (i j : Fin 4) :
    let b : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
      ![stdBasisVec 4 0, -stdBasisVec 4 1, stdBasisVec 4 2, -stdBasisVec 4 3]
    let S₁ := (Submodule.reflection (ℝ ∙ f4SimpleRoot 0)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ f4SimpleRoot 2)ᗮ).toLinearMap
    let S₂ := (Submodule.reflection (ℝ ∙ f4SimpleRoot 1)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ f4SimpleRoot 3)ᗮ).toLinearMap
    inner ℝ (b i) ((S₁.comp S₂) (b j)) = matrixCF4 i j := by
  intro b S₁ S₂
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_four, b, S₁, S₂,
      reflection_orthogonal_singleton_apply, f4SimpleRoot, matrixCF4] <;>
    norm_num

/-- `C_{F₄}` is orthogonal (`C_{F₄} C_{F₄}ᵀ = I₄`). -/
theorem matrixCF4_orthogonal : matrixCF4 * matrixCF4ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixCF4, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

/-- `C_{F₄}^6 = -I₄` (`\label{eq:CF4}`). -/
theorem matrixCF4_pow_six : matrixCF4 ^ 6 = -1 := by
  have h2 : matrixCF4 ^ 2 = (1 / 2 : ℝ) •
      !![1, -1, -1, -1; 1, 1, -1, 1; 1, 1, 1, -1; 1, -1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixCF4, sq, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have h3 : matrixCF4 ^ 3 =
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0] := by
    have h3eq : matrixCF4 ^ 3 = matrixCF4 ^ 2 * matrixCF4 := pow_succ matrixCF4 2
    rw [h3eq, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixCF4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have h6 : (6 : ℕ) = 3 + 3 := rfl
  rw [h6, pow_add, h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `C_{F₄}^{12} = I₄` (`h(F₄) = 12`). -/
theorem matrixCF4_pow_twelve : matrixCF4 ^ 12 = 1 := by
  have h12 : (12 : ℕ) = 6 + 6 := rfl
  rw [h12, pow_add, matrixCF4_pow_six, neg_mul_neg, one_mul]

/-- `det C_{F₄} = 1` (`\label{eq:CF4}`). -/
theorem matrixCF4_det : matrixCF4.det = 1 := by
  rw [matrixCF4, Matrix.det_smul, Fintype.card_fin, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  norm_num

/-- Characteristic polynomial of `C_{F₄}`: `P_{F₄}(z) = z^4 - z^2 + 1` (`\label{eq:PF4}`). -/
theorem matrixCF4_charpoly :
    matrixCF4.charpoly = X ^ 4 - X ^ 2 + 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [matrixCF4, Matrix.charmatrix, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  ring_nf
  simp only [← Polynomial.C_pow]
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;>
    simp [Polynomial.coeff_one] <;>
    norm_num

/-- The coroot pairing matrix of `f4SimpleRoot` matches `TauCeti.DynkinType.F4.cartanMatrix`
(`\label{eq:f4roots}`). -/
theorem f4_cartanMatrix_eq (i j : Fin 4) :
    (2 * inner ℝ (f4SimpleRoot i) (f4SimpleRoot j)) /
        inner ℝ (f4SimpleRoot j) (f4SimpleRoot j) =
      (TauCeti.DynkinType.F4.cartanMatrix i j : ℝ) := by
  rw [TauCeti.DynkinType.cartanMatrix_F4, CartanMatrix.F₄]
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_four, f4SimpleRoot] <;>
    norm_num

/-- The Coxeter number `h(F₄) = 12` matches `TauCeti.DynkinType.F4.coxeterNumber`. -/
theorem f4_coxeterNumber_eq : TauCeti.DynkinType.F4.coxeterNumber = 12 :=
  TauCeti.DynkinType.coxeterNumber_F4

end F4

/-! ### `G₂⁽¹⁾` Root System (3D and 2D Projections), RHF, and Coxeter Matrices -/

section G2

/-- Admissible roots of `G₂⁽¹⁾` in `EuclideanSpace ℝ (Fin 3)` (`\label{eq:del0G2}`):
`α₀ = e₁ + e₂ - 2e₃`, `α₁ = e₂ - e₁`, `α₂ = e₁ - 2e₂ + e₃` (with `-α₀ = 3α₁ + 2α₂`). -/
noncomputable def g2Root3D : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => stdBasisVec 3 0 + stdBasisVec 3 1 - (2 : ℝ) • stdBasisVec 3 2
  | 1 => stdBasisVec 3 1 - stdBasisVec 3 0
  | 2 => stdBasisVec 3 0 - (2 : ℝ) • stdBasisVec 3 1 + stdBasisVec 3 2

theorem g2Root3D_def :
    g2Root3D = ![stdBasisVec 3 0 + stdBasisVec 3 1 - (2 : ℝ) • stdBasisVec 3 2,
      stdBasisVec 3 1 - stdBasisVec 3 0,
      stdBasisVec 3 0 - (2 : ℝ) • stdBasisVec 3 1 + stdBasisVec 3 2] := by
  ext k
  fin_cases k <;> rfl

theorem g2Root3D_ofLp_zero (k : Fin 3) :
    (g2Root3D k).ofLp 0 = ![1, -1, 1] k := by
  fin_cases k <;> simp [g2Root3D]

/-- Every 3D admissible root of `G₂⁽¹⁾` is orthogonal to `e₁ + e₂ + e₃` (`\label{ssec:G2-1}`,
`\label{eq:del0G2}`). -/
theorem g2_root3D_perp (k : Fin 3) :
    inner ℝ (g2Root3D k) (stdBasisVec 3 0 + stdBasisVec 3 1 + stdBasisVec 3 2) = 0 := by
  fin_cases k <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_three, g2Root3D] <;>
    norm_num

/-- Null-root relation `-α₀ = 3α₁ + 2α₂` in `G₂⁽¹⁾` (`\label{eq:G2-RHF}`, `\label{eq:del0G2}`). -/
theorem g2Root3D_null_relation :
    -g2Root3D 0 = (3 : ℝ) • g2Root3D 1 + (2 : ℝ) • g2Root3D 2 := by
  simp only [g2Root3D]
  ext i
  fin_cases i <;> simp <;> ring

/-- Fundamental weights `ω₁, ω₂` of `G₂` in `EuclideanSpace ℝ (Fin 3)` dual to `α₁ = e₂ - e₁`,
`α₂ = e₁ - 2e₂ + e₃` (`\label{eq:del0G2}`): `ω₁ = -e₁ + e₃`, `ω₂ = -e₁ - e₂ + 2e₃`
(note `\label{ssec:G2-1}` pairs `ω₁ = e₁ - e₂ + 2e₃`, `ω₂ = -e₁ - e₂ + 2e₃` with the
inconsistent roots `\label{eq:g2roots}`; see `README.md#formalization-notes`). -/
noncomputable def g2FundWeight3D : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => -stdBasisVec 3 0 + stdBasisVec 3 2
  | 1 => -stdBasisVec 3 0 - stdBasisVec 3 1 + (2 : ℝ) • stdBasisVec 3 2

theorem g2FundWeight3D_def :
    g2FundWeight3D = ![-stdBasisVec 3 0 + stdBasisVec 3 2,
      -stdBasisVec 3 0 - stdBasisVec 3 1 + (2 : ℝ) • stdBasisVec 3 2] := by
  ext k
  fin_cases k <;> rfl

/-- Fundamental weight duality `2 ⟪ω_i, α_j⟫ / ⟪α_j, α_j⟫ = δ_{ij}` for the corrected `G₂`
simple roots `α₁ = g2Root3D 1`, `α₂ = g2Root3D 2`. -/
theorem g2_fundWeight3D_coroot_dual (i j : Fin 2) :
    (2 * inner ℝ (g2FundWeight3D i) (g2Root3D (Fin.succ j))) /
        inner ℝ (g2Root3D (Fin.succ j)) (g2Root3D (Fin.succ j)) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_three, g2FundWeight3D, g2Root3D] <;>
    norm_num

/-- The `3 × 3` Coxeter matrix `C_{G₂}` on `𝔼³` (`\label{eq:0G2}`). -/
noncomputable def matrixCG2_3D : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![2, -1, 2; 2, 2, -1; -1, 2, 2]

theorem matrixCG2_3D_def :
    matrixCG2_3D = (1 / 3 : ℝ) • !![2, -1, 2; 2, 2, -1; -1, 2, 2] := by rfl

/-- Dihedral Coxeter operator `C_{G₂} = S_{α₁} ∘ S_{α₂}` on `𝔼³` equals `matrixCG2_3D`
(`\label{eq:0G2}`). -/
theorem matrixCG2_3D_eq_dihedralCoxeter (i j : Fin 3) :
    let C := (Submodule.reflection (ℝ ∙ g2Root3D 1)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ g2Root3D 2)ᗮ).toLinearMap
    inner ℝ (stdBasisVec 3 i) (C (stdBasisVec 3 j)) = matrixCG2_3D i j := by
  intro C
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_three, C,
      reflection_orthogonal_singleton_apply, g2Root3D, matrixCG2_3D] <;>
    norm_num

/-- `C_{G₂}^2` is the cyclic permutation matrix `!![0, 0, 1; 1, 0, 0; 0, 1, 0]`
(`\label{eq:1G2}`). -/
theorem matrixCG2_3D_pow_two :
    matrixCG2_3D ^ 2 = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixCG2_3D, sq, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- `C_{G₂}^4` is the inverse cyclic permutation matrix `!![0, 1, 0; 0, 0, 1; 1, 0, 0]`
(`\label{eq:1G2}`). -/
theorem matrixCG2_3D_pow_four :
    matrixCG2_3D ^ 4 = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  have h4 : (4 : ℕ) = 2 + 2 := rfl
  rw [h4, pow_add, matrixCG2_3D_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `C_{G₂}^6 = I₃` (`\label{eq:1G2}`, `h(G₂) = 6`). -/
theorem matrixCG2_3D_pow_six : matrixCG2_3D ^ 6 = 1 := by
  have h6 : (6 : ℕ) = 4 + 2 := rfl
  rw [h6, pow_add, matrixCG2_3D_pow_four, matrixCG2_3D_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Characteristic polynomial of `C_{G₂}` on `𝔼³`:
`P_{G₂}(z) = z^3 - 2z^2 + 2z - 1 = (z - 1)(z^2 - z + 1)` (`\label{eq:2G2}`). -/
theorem matrixCG2_3D_charpoly :
    matrixCG2_3D.charpoly = (X - 1) * (X ^ 2 - X + 1) := by
  have hC2 : (Polynomial.C (2 : ℝ)) ^ 2 = Polynomial.C 4 := by
    rw [← Polynomial.C_pow]
    norm_num
  have hC3 : (Polynomial.C (2 : ℝ)) ^ 3 = Polynomial.C 8 := by
    rw [← Polynomial.C_pow]
    norm_num
  have hC2_1 : Polynomial.C (1 / 3 : ℝ) * (Polynomial.C (2 : ℝ) * 3) = Polynomial.C 2 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_mul]
    norm_num
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [matrixCG2_3D, Matrix.charmatrix]
  ring_nf
  simp only [hC2, hC3, hC2_1, ← Polynomial.C_pow, mul_assoc]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [Polynomial.coeff_one, Polynomial.coeff_X] <;>
    norm_num

/-- Isometric embedding in `EuclideanSpace ℝ (Fin 2)` of the 2D basis
`{ε₁ = (e₂ - e₁)/√2, ε₂ = (e₃ - e₂)/√2}` (`⟪ε₁, ε₁⟫ = ⟪ε₂, ε₂⟫ = 1`, `⟪ε₁, ε₂⟫ = -1/2`,
`\label{eq:del0G2}`). -/
noncomputable def g2PlaneBasis2D : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => stdBasisVec 2 0
  | 1 => -(1 / 2 : ℝ) • stdBasisVec 2 0 + (Real.sqrt 3 / 2) • stdBasisVec 2 1

theorem g2PlaneBasis2D_def :
    g2PlaneBasis2D = ![stdBasisVec 2 0,
      -(1 / 2 : ℝ) • stdBasisVec 2 0 + (Real.sqrt 3 / 2) • stdBasisVec 2 1] := by
  ext k
  fin_cases k <;> rfl

/-- Simple roots `α₁ = √2 ε₁` and `α₂ = √2 (ε₂ - ε₁)` of `G₂` in `EuclideanSpace ℝ (Fin 2)`
(`\label{eq:del0G2}`). -/
noncomputable def g2SimpleRoot2D : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => Real.sqrt 2 • g2PlaneBasis2D 0
  | 1 => Real.sqrt 2 • (g2PlaneBasis2D 1 - g2PlaneBasis2D 0)

theorem g2SimpleRoot2D_def :
    g2SimpleRoot2D = ![Real.sqrt 2 • g2PlaneBasis2D 0,
      Real.sqrt 2 • (g2PlaneBasis2D 1 - g2PlaneBasis2D 0)] := by
  ext k
  fin_cases k <;> rfl

/-- Minimal root `α₀ = -√2 (ε₁ + 2ε₂)` of `G₂⁽¹⁾` in `EuclideanSpace ℝ (Fin 2)`
(`\label{eq:del0G2}`). -/
noncomputable def g2MinimalRoot2D : EuclideanSpace ℝ (Fin 2) :=
  -(Real.sqrt 2 • (g2PlaneBasis2D 0 + (2 : ℝ) • g2PlaneBasis2D 1))

theorem g2MinimalRoot2D_def :
    g2MinimalRoot2D =
      -(Real.sqrt 2 • (g2PlaneBasis2D 0 + (2 : ℝ) • g2PlaneBasis2D 1)) := by rfl

/-- Fundamental weights `ω₁, ω₂` of `G₂` in `EuclideanSpace ℝ (Fin 2)`:
`ω₁ = √2 (ε₁ + ε₂)` and `ω₂ = √2 (ε₁ + 2ε₂)` (`\label{eq:del0G2}`). -/
noncomputable def g2FundWeight2D : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => Real.sqrt 2 • (g2PlaneBasis2D 0 + g2PlaneBasis2D 1)
  | 1 => Real.sqrt 2 • (g2PlaneBasis2D 0 + (2 : ℝ) • g2PlaneBasis2D 1)

theorem g2FundWeight2D_def :
    g2FundWeight2D = ![Real.sqrt 2 • (g2PlaneBasis2D 0 + g2PlaneBasis2D 1),
      Real.sqrt 2 • (g2PlaneBasis2D 0 + (2 : ℝ) • g2PlaneBasis2D 1)] := by
  ext k
  fin_cases k <;> rfl

/-- The second 2D fundamental weight of `G₂` equals `-α₀` (`ω₂ = -α₀`). -/
theorem g2FundWeight2D_one_eq : g2FundWeight2D 1 = -g2MinimalRoot2D := by
  simp [g2FundWeight2D, g2MinimalRoot2D]

/-- Fundamental weight duality `2 ⟪ω_i, α_j⟫ / ⟪α_j, α_j⟫ = δ_{ij}` for `G₂` in `𝔼₂`. -/
theorem g2_fundWeight2D_coroot_dual (i j : Fin 2) :
    (2 * inner ℝ (g2FundWeight2D i) (g2SimpleRoot2D j)) /
        inner ℝ (g2SimpleRoot2D j) (g2SimpleRoot2D j) =
      if i = j then 1 else 0 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_two, g2FundWeight2D,
      g2SimpleRoot2D, g2PlaneBasis2D] <;>
    ring_nf <;> simp [hsq2, hsq3] <;> norm_num

/-- Kac--Moody marks `(n₁, n₂) = (3, 2)` of `G₂⁽¹⁾` (`\label{eq:G2-RHF}`). -/
def g2Marks : Fin 2 → ℕ
  | 0 => 3
  | 1 => 2

theorem g2Marks_eq : g2Marks = ![3, 2] := by
  ext k
  fin_cases k <;> rfl

/-- The rank-2 admissible root datum of `G₂⁽¹⁾` in `EuclideanSpace ℝ (Fin 2)`
(`\label{eq:del0G2}`). -/
noncomputable def g2AdmissibleRootDatum : AdmissibleRootDatum 2 where
  simpleRoots := g2SimpleRoot2D
  minimalRoot := g2MinimalRoot2D
  marks := g2Marks
  marks_pos k := by fin_cases k <;> decide
  minimalRoot_eq := by
    rw [Fin.sum_univ_two]
    ext i
    fin_cases i <;> simp [g2MinimalRoot2D, g2Marks, g2SimpleRoot2D, g2PlaneBasis2D] <;> ring

@[simp]
theorem g2AdmissibleRootDatum_simpleRoots :
    g2AdmissibleRootDatum.simpleRoots = g2SimpleRoot2D := by rfl

@[simp]
theorem g2AdmissibleRootDatum_minimalRoot :
    g2AdmissibleRootDatum.minimalRoot = g2MinimalRoot2D := by rfl

@[simp]
theorem g2AdmissibleRootDatum_marks :
    g2AdmissibleRootDatum.marks = g2Marks := by rfl

theorem g2AdmissibleRootDatum_extRoot_zero :
    g2AdmissibleRootDatum.extRoot 0 = g2MinimalRoot2D := by
  rw [AdmissibleRootDatum.extRoot_zero]
  rfl

theorem g2AdmissibleRootDatum_extRoot_succ (k : Fin 2) :
    g2AdmissibleRootDatum.extRoot k.succ = g2SimpleRoot2D k := by
  rw [AdmissibleRootDatum.extRoot_succ]
  rfl

theorem g2AdmissibleRootDatum_extMark_zero :
    g2AdmissibleRootDatum.extMark 0 = 1 :=
  AdmissibleRootDatum.extMark_zero g2AdmissibleRootDatum

theorem g2AdmissibleRootDatum_extMark_succ (k : Fin 2) :
    g2AdmissibleRootDatum.extMark k.succ = g2Marks k := by
  rw [AdmissibleRootDatum.extMark_succ]
  rfl

private noncomputable def g2ExtRoot2DVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => g2MinimalRoot2D
  | 1 => g2SimpleRoot2D 0
  | 2 => g2SimpleRoot2D 1

private theorem g2_extRoot2D_eq (j : Fin 3) :
    g2AdmissibleRootDatum.extRoot j = g2ExtRoot2DVec j := by
  rw [AdmissibleRootDatum.extRoot_def]
  fin_cases j <;> rfl

/-- Bipartite white/black partition of `G₂⁽¹⁾`: `W_{G₂} = {α₀, α₁}` and `B_{G₂} = {α₂}`
(`\label{eq:G2-RHF}`, `\label{eq:laG2}`). -/
noncomputable def g2BipartitePartition : BipartiteRootPartition g2AdmissibleRootDatum where
  isWhite j := j = 0 || j = 1
  extRoot_ne_zero j := by
    rw [g2_extRoot2D_eq]
    intro h0
    have hinner : inner ℝ (g2ExtRoot2DVec j) (g2ExtRoot2DVec j) = 0 := by simp [h0]
    fin_cases j <;>
      simp [Fin.sum_univ_two, g2ExtRoot2DVec, g2MinimalRoot2D,
        g2SimpleRoot2D, g2PlaneBasis2D] at hinner;
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
        Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  white_orthogonal i j hi hj hij := by
    rw [g2_extRoot2D_eq, g2_extRoot2D_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, g2ExtRoot2DVec,
        g2MinimalRoot2D, g2SimpleRoot2D, g2PlaneBasis2D] at hi hj hij ⊢
  black_orthogonal i j hi hj hij := by
    fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢

@[simp]
theorem g2BipartitePartition_isWhite_eq (j : Fin 3) :
    g2BipartitePartition.isWhite j = (j = 0 || j = 1) := by rfl

/-- White and black root counts of `G₂⁽¹⁾` are `2` and `1`, so the dual RHF is inequivalent. -/
theorem g2_white_black_counts :
    g2BipartitePartition.whiteCount = 2 ∧ g2BipartitePartition.blackCount = 1 := by
  rw [BipartiteRootPartition.whiteCount_def, BipartiteRootPartition.blackCount_def]
  simp only [g2BipartitePartition_isWhite_eq]
  decide

/-- The `2 × 2` reduced Coxeter matrix `C'_{G₂} = !![0, 1; -1, 1]` on `𝔼₂` (`\label{eq:CG2}`). -/
def matrixCG2_2D : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 1]

theorem matrixCG2_2D_def : matrixCG2_2D = !![0, 1; -1, 1] := by rfl

/-- Dihedral Coxeter operator `S_{α₂} ∘ S_{α₁}` on `𝔼₂` in the non-orthonormal basis `{ε₁, ε₂}`
equals `matrixCG2_2D` (`\label{eq:CG2}`; note this uses the inverse factor order `S_{α₂} ∘ S_{α₁}`
relative to `matrixCG2_3D_eq_dihedralCoxeter`, which uses `S_{α₁} ∘ S_{α₂}` per `\label{eq:0G2}`).
-/
theorem matrixCG2_2D_eq_dihedralCoxeter (j : Fin 2) :
    let C' := (Submodule.reflection (ℝ ∙ g2SimpleRoot2D 1)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ g2SimpleRoot2D 0)ᗮ).toLinearMap
    C' (g2PlaneBasis2D j) = ∑ i : Fin 2, matrixCG2_2D i j • g2PlaneBasis2D i := by
  intro C'
  have hsq2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext k
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, C', reflection_orthogonal_singleton_apply,
      g2SimpleRoot2D, g2PlaneBasis2D, matrixCG2_2D, euclidean_inner_eq_sum]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp [hsq2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  all_goals norm_num
  ring

/-- `(C'_{G₂})^3 = -I₂` (`\label{eq:CG2}`). -/
theorem matrixCG2_2D_pow_three : matrixCG2_2D ^ 3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixCG2_2D, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(C'_{G₂})^6 = I₂` (`h(G₂) = 6`). -/
theorem matrixCG2_2D_pow_six : matrixCG2_2D ^ 6 = 1 := by
  have h6 : (6 : ℕ) = 3 + 3 := rfl
  rw [h6, pow_add, matrixCG2_2D_pow_three, neg_mul_neg, one_mul]

/-- `det C'_{G₂} = 1` (`\label{eq:CG2}`). -/
theorem matrixCG2_2D_det : matrixCG2_2D.det = 1 := by
  rw [matrixCG2_2D, Matrix.det_fin_two]
  norm_num

/-- Characteristic polynomial of `C'_{G₂}`: `P'_{G₂}(z) = z^2 - z + 1` (`\label{eq:PG2}`). -/
theorem matrixCG2_2D_charpoly :
    matrixCG2_2D.charpoly = X ^ 2 - X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [matrixCG2_2D, Matrix.charmatrix]
  ring

/-- The coroot pairing matrix of `g2SimpleRoot2D` matches `TauCeti.DynkinType.G2.cartanMatrix`
(`\label{eq:del0G2}`). -/
theorem g2_cartanMatrix_eq (i j : Fin 2) :
    (2 * inner ℝ (g2SimpleRoot2D i) (g2SimpleRoot2D j)) /
        inner ℝ (g2SimpleRoot2D j) (g2SimpleRoot2D j) =
      (TauCeti.DynkinType.G2.cartanMatrix i j : ℝ) := by
  rw [TauCeti.DynkinType.cartanMatrix_G2, Matrix.transpose_apply, CartanMatrix.G₂]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_two, g2SimpleRoot2D, g2PlaneBasis2D] <;>
    ring_nf <;> simp [hsq2, hsq3] <;> norm_num

/-- The Coxeter number `h(G₂) = 6` matches `TauCeti.DynkinType.G2.coxeterNumber`. -/
theorem g2_coxeterNumber_eq : TauCeti.DynkinType.G2.coxeterNumber = 6 :=
  TauCeti.DynkinType.coxeterNumber_G2

end G2

end

end Papers.arxiv_2205_03844
