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
public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exceptional Affine Toda Model and Coxeter Operator: `E₇⁽¹⁾`

This module formalizes Section 3.3 (`\label{ssec:E7-1}`) and Section 5.2.2 (`\label{eq:del0}`--
`\label{eq:Pe7}`) of Gerdjikov, Grahovski, and Stefanov (`arXiv:2205.03844v1`) for the untwisted
affine Kac--Moody algebra `E₇⁽¹⁾`:

1. **Root system and fundamental weights (`e7SimpleRoot`, `e7MinimalRoot`, `e7FundWeight`)**:
   admissible roots `α₀, α₁, …, α₇` in `EuclideanSpace ℝ (Fin 8)` and dual fundamental weights
   `ω₁, …, ω₇` orthogonal to `e₇ + e₈`, together with the 7D subspace realization
   `e7SubspaceBasis`, `e7SimpleRoot7D`, `e7MinimalRoot7D`, and `e7AdmissibleRootDatum`.
2. **Real Hamiltonian form and Coxeter matrix (`e7BipartitePartition`, `matrixCE7`)**: Kac--Moody
   marks `(2, 2, 3, 4, 3, 2, 1)`, bipartite partition `W_{E₇} = {α₀, α₂, α₃, α₅, α₇}` and
   `B_{E₇} = {α₁, α₄, α₆}`, repaired `7 × 7` orthogonal Coxeter matrix `C_{E₇}` with
   `C_{E₇}^9 = -I₇`, `C_{E₇}^{18} = I₇`, `det C_{E₇} = -1`, and characteristic polynomial
   `P_{E₇}(z) = z^7 + z^6 - z^4 - z^3 + z + 1`.
3. **Cartan and Coxeter alignment (`e7_cartanMatrix_eq`, `e7_affineCartanMatrix_eq`)**: links to
   `TauCeti.DynkinType.E7` and `TauCeti.AffineDynkinType.E7` (Cartan matrices, Coxeter number
   `18`, node relabelling `e7AffineNodeEquiv`, and Kac--Moody marks).

## Source correspondence

In `main.tex`:

* `\label{eq:e7roots}`, `\label{eq:vec-q'}`, `\label{eq:DCox-E7}`, `\label{eq:eq:E7-rhf}`:
  `e7SimpleRoot`, `e7MinimalRoot`, `e7FundWeight`, `e7_fundWeight_perp`, `e7_fundWeight_dual`,
  `e7Marks`, `e7SubspaceBasis`, `e7AdmissibleRootDatum`, `e7BipartitePartition`,
  `e7_white_black_counts`.
* `\label{eq:del0}`, `\label{eq:laE7}`, `\label{eq:Ce7}`, `\label{eq:Pe7}`: `e7SimpleRoot7D`,
  `e7MinimalRoot7D`, `e7SimpleRoot_eq_embed`, `e7MinimalRoot_eq_embed`, `matrixCE7`,
  `matrixCE7_eq_dihedralCoxeter`, `matrixCE7_orthogonal`, `matrixCE7_pow_nine`,
  `matrixCE7_pow_eighteen`, `matrixCE7_charpoly`, `matrixCE7_det`.

## Notes

* `\label{eq:eq:E7-rhf}`: prints `n'_1 = n'_6 = 2, n'_4 = 4` and
  `n''_2 = 2, n''_3 = n''_5 = 3, n''_7 = 1` with the white (`n'`) and black (`n''`) prime labels
  swapped relative to the white sum `\{0, 2, 3, 5, 7\}` and black sum `\{1, 4, 6\}` in L511;
  the Kac--Moody marks themselves `(2, 2, 3, 4, 3, 2, 1)` (`e7Marks`) match L513.
* `\label{eq:del0}` (L1204--1205): prints `\alpha_2 = e_1 + e_2` twice (duplicate `\alpha_2`)
  and prints `\alpha_3 = e_6 - e_5` in place of `\alpha_7 = e_6 - e_5`.
* `\label{eq:Ce7}` and `\label{eq:Pe7}` (L1214--1223): the printed matrix `C_{E_7}` omits the
  sixth row (for `e_6`), transposes `(3, 2)`/`(3, 3)` (`-1, -3` for `-3, -1`), and prints
  `-\sqrt{2}` in the `e_2` entry of the bottom row instead of `+\sqrt{2}` for
  `(e₁, …, e₆, (e₇ - e₈)/√2)`; `P_{E_7}` prints degree-`8` `z^7 + z^8 - z^4 - z^3 + z + 1`
  instead of degree-`7` `z^7 + z^6 - z^4 - z^3 + z + 1`.
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix Polynomial

section E7

/-- Simple roots `α₁, …, α₇` of `E₇` in `EuclideanSpace ℝ (Fin 8)` (`\label{eq:e7roots}`). -/
noncomputable def e7SimpleRoot : Fin 7 → EuclideanSpace ℝ (Fin 8)
  | 0 => (1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
      stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)
  | 1 => stdBasisVec 8 0 + stdBasisVec 8 1
  | 2 => stdBasisVec 8 1 - stdBasisVec 8 0
  | 3 => stdBasisVec 8 2 - stdBasisVec 8 1
  | 4 => stdBasisVec 8 3 - stdBasisVec 8 2
  | 5 => stdBasisVec 8 4 - stdBasisVec 8 3
  | 6 => stdBasisVec 8 5 - stdBasisVec 8 4

theorem e7SimpleRoot_def :
    e7SimpleRoot = ![(1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
        stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7),
      stdBasisVec 8 0 + stdBasisVec 8 1, stdBasisVec 8 1 - stdBasisVec 8 0,
      stdBasisVec 8 2 - stdBasisVec 8 1, stdBasisVec 8 3 - stdBasisVec 8 2,
      stdBasisVec 8 4 - stdBasisVec 8 3, stdBasisVec 8 5 - stdBasisVec 8 4] := by
  ext k; fin_cases k <;> rfl

/-- Minimal root `α₀ = e₇ - e₈` of `E₇⁽¹⁾` (`\label{eq:e7roots}`). -/
noncomputable def e7MinimalRoot : EuclideanSpace ℝ (Fin 8) :=
  stdBasisVec 8 6 - stdBasisVec 8 7

theorem e7MinimalRoot_def : e7MinimalRoot = stdBasisVec 8 6 - stdBasisVec 8 7 := by rfl

/-- Fundamental weights `ω₁, …, ω₇` of `E₇` in `EuclideanSpace ℝ (Fin 8)` orthogonal to
`e₇ + e₈` (`\label{ssec:E7-1}`). -/
noncomputable def e7FundWeight : Fin 7 → EuclideanSpace ℝ (Fin 8)
  | 0 => stdBasisVec 8 7 - stdBasisVec 8 6
  | 1 => (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
      stdBasisVec 8 4 + stdBasisVec 8 5) - stdBasisVec 8 6 + stdBasisVec 8 7
  | 2 => (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
      stdBasisVec 8 4 + stdBasisVec 8 5) + (3 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6)
  | 3 => stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
      (2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6)
  | 4 => stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
      (3 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6)
  | 5 => stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 7 - stdBasisVec 8 6
  | 6 => stdBasisVec 8 5 + (1 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6)

theorem e7FundWeight_def :
    e7FundWeight = ![stdBasisVec 8 7 - stdBasisVec 8 6,
      (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
        stdBasisVec 8 4 + stdBasisVec 8 5) - stdBasisVec 8 6 + stdBasisVec 8 7,
      (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
        stdBasisVec 8 4 + stdBasisVec 8 5) + (3 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6),
      stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
        (2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6),
      stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
        (3 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6),
      stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 7 - stdBasisVec 8 6,
      stdBasisVec 8 5 + (1 / 2 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6)] := by
  ext k; fin_cases k <;> rfl

/-- Each `E₇` fundamental weight `ωᵢ` is orthogonal to `e₇ + e₈`. -/
theorem e7_fundWeight_perp (i : Fin 7) :
    inner ℝ (e7FundWeight i) (stdBasisVec 8 6 + stdBasisVec 8 7) = 0 := by
  fin_cases i <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7FundWeight]

/-- Fundamental weight duality `⟪ωᵢ, αⱼ⟫ = δᵢⱼ` for `E₇`. -/
theorem e7_fundWeight_dual (i j : Fin 7) :
    inner ℝ (e7FundWeight i) (e7SimpleRoot j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7FundWeight, e7SimpleRoot] <;>
    norm_num

/-- Kac--Moody marks `(2, 2, 3, 4, 3, 2, 1)` of `E₇⁽¹⁾` (`\label{eq:eq:E7-rhf}`). -/
@[expose] def e7Marks : Fin 7 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 1

theorem e7Marks_eq : e7Marks = ![2, 2, 3, 4, 3, 2, 1] := by
  ext k; fin_cases k <;> rfl

/-- Orthonormal basis `(e₁, …, e₆, -ε₇)` of `𝔼₇ ⊂ ℝ⁸` (`-ε₇ = (e₇ - e₈)/√2`). -/
noncomputable def e7SubspaceBasis : Fin 7 → EuclideanSpace ℝ (Fin 8)
  | 0 => stdBasisVec 8 0
  | 1 => stdBasisVec 8 1
  | 2 => stdBasisVec 8 2
  | 3 => stdBasisVec 8 3
  | 4 => stdBasisVec 8 4
  | 5 => stdBasisVec 8 5
  | 6 => (1 / Real.sqrt 2) • (stdBasisVec 8 6 - stdBasisVec 8 7)

theorem e7SubspaceBasis_def :
    e7SubspaceBasis = ![stdBasisVec 8 0, stdBasisVec 8 1, stdBasisVec 8 2, stdBasisVec 8 3,
      stdBasisVec 8 4, stdBasisVec 8 5,
      (1 / Real.sqrt 2) • (stdBasisVec 8 6 - stdBasisVec 8 7)] := by
  ext k; fin_cases k <;> rfl

/-- Projected simple roots `α₁, …, α₇` of `E₇` in `EuclideanSpace ℝ (Fin 7)` (`\label{eq:del0}`).
-/
noncomputable def e7SimpleRoot7D : Fin 7 → EuclideanSpace ℝ (Fin 7)
  | 0 => (1 / 2 : ℝ) • (stdBasisVec 7 0 - stdBasisVec 7 1 - stdBasisVec 7 2 -
      stdBasisVec 7 3 - stdBasisVec 7 4 - stdBasisVec 7 5 - Real.sqrt 2 • stdBasisVec 7 6)
  | 1 => stdBasisVec 7 0 + stdBasisVec 7 1
  | 2 => stdBasisVec 7 1 - stdBasisVec 7 0
  | 3 => stdBasisVec 7 2 - stdBasisVec 7 1
  | 4 => stdBasisVec 7 3 - stdBasisVec 7 2
  | 5 => stdBasisVec 7 4 - stdBasisVec 7 3
  | 6 => stdBasisVec 7 5 - stdBasisVec 7 4

theorem e7SimpleRoot7D_def :
    e7SimpleRoot7D = ![(1 / 2 : ℝ) • (stdBasisVec 7 0 - stdBasisVec 7 1 - stdBasisVec 7 2 -
        stdBasisVec 7 3 - stdBasisVec 7 4 - stdBasisVec 7 5 - Real.sqrt 2 • stdBasisVec 7 6),
      stdBasisVec 7 0 + stdBasisVec 7 1, stdBasisVec 7 1 - stdBasisVec 7 0,
      stdBasisVec 7 2 - stdBasisVec 7 1, stdBasisVec 7 3 - stdBasisVec 7 2,
      stdBasisVec 7 4 - stdBasisVec 7 3, stdBasisVec 7 5 - stdBasisVec 7 4] := by
  ext k; fin_cases k <;> rfl

/-- Coordinate `1` of the projected `E₇` simple roots `e7SimpleRoot7D`. -/
theorem e7SimpleRoot7D_ofLp_one (k : Fin 7) :
    (e7SimpleRoot7D k).ofLp 1 = ![-(1 / 2), 1, 1, -1, 0, 0, 0] k := by
  fin_cases k <;> simp [e7SimpleRoot7D]

/-- Projected minimal root `α₀ = √2 (-ε₇)` of `E₇⁽¹⁾` in `EuclideanSpace ℝ (Fin 7)`
(`\label{eq:del0}`). -/
noncomputable def e7MinimalRoot7D : EuclideanSpace ℝ (Fin 7) :=
  Real.sqrt 2 • stdBasisVec 7 6

theorem e7MinimalRoot7D_def : e7MinimalRoot7D = Real.sqrt 2 • stdBasisVec 7 6 := by rfl

/-- Coordinate `1` of the projected `E₇` minimal root `e7MinimalRoot7D` vanishes. -/
theorem e7MinimalRoot7D_ofLp_one : e7MinimalRoot7D.ofLp 1 = 0 := by
  simp [e7MinimalRoot7D]

/-- The 7D coordinates `e7SimpleRoot7D` reconstruct `e7SimpleRoot` in `e7SubspaceBasis`. -/
theorem e7SimpleRoot_eq_embed (j : Fin 7) :
    e7SimpleRoot j = ∑ k : Fin 7, (e7SimpleRoot7D j).ofLp k • e7SubspaceBasis k := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_seven, e7SimpleRoot, e7SimpleRoot7D, e7SubspaceBasis]

/-- The 7D coordinates `e7MinimalRoot7D` reconstruct `e7MinimalRoot` in `e7SubspaceBasis`. -/
theorem e7MinimalRoot_eq_embed :
    e7MinimalRoot = ∑ k : Fin 7, e7MinimalRoot7D.ofLp k • e7SubspaceBasis k := by
  ext i
  fin_cases i <;> simp [e7MinimalRoot, e7MinimalRoot7D, e7SubspaceBasis]

/-- The admissible root datum of `E₇⁽¹⁾` on `EuclideanSpace ℝ (Fin 7)` (`\label{eq:del0}`,
`\label{eq:eq:E7-rhf}`). -/
noncomputable def e7AdmissibleRootDatum : AdmissibleRootDatum 7 where
  simpleRoots := e7SimpleRoot7D
  minimalRoot := e7MinimalRoot7D
  marks := e7Marks
  marks_pos k := by fin_cases k <;> decide
  minimalRoot_eq := by
    rw [Fin.sum_univ_seven]
    ext i
    fin_cases i <;> simp [e7MinimalRoot7D, e7Marks, e7SimpleRoot7D] <;> ring

@[simp]
theorem e7AdmissibleRootDatum_simpleRoots :
    e7AdmissibleRootDatum.simpleRoots = e7SimpleRoot7D := by rfl

@[simp]
theorem e7AdmissibleRootDatum_minimalRoot :
    e7AdmissibleRootDatum.minimalRoot = e7MinimalRoot7D := by rfl

@[simp]
theorem e7AdmissibleRootDatum_marks :
    e7AdmissibleRootDatum.marks = e7Marks := by rfl

private noncomputable def e7ExtRoot7DVec : Fin 8 → EuclideanSpace ℝ (Fin 7)
  | 0 => e7MinimalRoot7D
  | 1 => e7SimpleRoot7D 0
  | 2 => e7SimpleRoot7D 1
  | 3 => e7SimpleRoot7D 2
  | 4 => e7SimpleRoot7D 3
  | 5 => e7SimpleRoot7D 4
  | 6 => e7SimpleRoot7D 5
  | 7 => e7SimpleRoot7D 6

private lemma e7_extRoot_eq (j : Fin 8) :
    e7AdmissibleRootDatum.extRoot j = e7ExtRoot7DVec j := by
  rw [AdmissibleRootDatum.extRoot_def]
  fin_cases j <;> rfl

/-- The Gram matrix of `e7SimpleRoot7D` matches `TauCeti.DynkinType.E7.cartanMatrix`. -/
theorem e7_cartanMatrix_eq (i j : Fin 7) :
    inner ℝ (e7SimpleRoot7D i) (e7SimpleRoot7D j) =
      (TauCeti.DynkinType.E7.cartanMatrix i j : ℝ) := by
  rw [TauCeti.DynkinType.cartanMatrix_E7, CartanMatrix.E_seven_eq]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_seven, e7SimpleRoot7D]
  · ring_nf
    simp only [hsq2]
    norm_num
  all_goals norm_num

/-- Both finite and affine `TauCeti` `E₇` Dynkin types have Coxeter number `18`. -/
theorem e7_coxeterNumber_eq :
    TauCeti.DynkinType.E7.coxeterNumber = 18 ∧
      TauCeti.AffineDynkinType.E7.coxeterNumber = 18 :=
  ⟨TauCeti.DynkinType.coxeterNumber_E7, TauCeti.AffineDynkinType.coxeterNumber_E7⟩

/-- Node relabelling between `Fin 8` (indexing `(α₀, α₁, …, α₇)`) and
`Fin TauCeti.AffineDynkinType.E7.nodes`. -/
def e7AffineNodeEquiv : Fin 8 ≃ Fin TauCeti.AffineDynkinType.E7.nodes where
  toFun := ![4, 3, 1, 2, 0, 5, 6, 7]
  invFun := ![4, 2, 3, 1, 0, 5, 6, 7]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma e7AffineNodeEquiv_val (j : Fin 8) :
    (e7AffineNodeEquiv j : ℕ) = (![4, 3, 1, 2, 0, 5, 6, 7] : Fin 8 → ℕ) j := by
  fin_cases j <;> rfl

private lemma e7_marks_tauCeti_eq :
    (fun j : Fin 8 ↦ TauCeti.AffineDynkinType.E7.marks (e7AffineNodeEquiv j)) =
      ![1, 2, 2, 3, 4, 3, 2, 1] := by
  rw [TauCeti.AffineDynkinType.marks_E7]
  ext j
  fin_cases j <;> rfl

/-- Extended marks of `e7AdmissibleRootDatum` match `TauCeti.AffineDynkinType.E7.marks` along
`e7AffineNodeEquiv`. -/
theorem e7_extMark_eq_tauCeti (j : Fin 8) :
    (e7AdmissibleRootDatum.extMark j : ℤ) =
      TauCeti.AffineDynkinType.E7.marks (e7AffineNodeEquiv j) := by
  rw [congr_fun e7_marks_tauCeti_eq j]
  cases j using Fin.cases with
  | zero => simp
  | succ k =>
    simp only [AdmissibleRootDatum.extMark_succ, e7AdmissibleRootDatum]
    fin_cases k <;> simp [e7Marks]

private def e7AffineCartanInt : Matrix (Fin 8) (Fin 8) ℤ :=
  intMat #[
    #[ 2, -1,  0,  0,  0,  0,  0,  0],
    #[-1,  2,  0, -1,  0,  0,  0,  0],
    #[ 0,  0,  2,  0, -1,  0,  0,  0],
    #[ 0, -1,  0,  2, -1,  0,  0,  0],
    #[ 0,  0, -1, -1,  2, -1,  0,  0],
    #[ 0,  0,  0,  0, -1,  2, -1,  0],
    #[ 0,  0,  0,  0,  0, -1,  2, -1],
    #[ 0,  0,  0,  0,  0,  0, -1,  2]]

private lemma e7_tauCetiAffineCartan_eq (i j : Fin 8) :
    TauCeti.AffineDynkinType.E7.cartanMatrix (e7AffineNodeEquiv i) (e7AffineNodeEquiv j) =
      e7AffineCartanInt i j := by
  rw [TauCeti.AffineDynkinType.cartanMatrix_apply TauCeti.AffineDynkinType.isGraphical_E7]
  simp only [TauCeti.AffineDynkinType.graph_E7_adj, e7AffineNodeEquiv.injective.eq_iff,
    e7AffineNodeEquiv_val]
  fin_cases i <;> fin_cases j <;> simp [e7AffineCartanInt, intMat_apply]

/-- The extended Gram matrix of `e7AdmissibleRootDatum` matches
`TauCeti.AffineDynkinType.E7.cartanMatrix` along `e7AffineNodeEquiv`. -/
theorem e7_affineCartanMatrix_eq (i j : Fin 8) :
    inner ℝ (e7AdmissibleRootDatum.extRoot i) (e7AdmissibleRootDatum.extRoot j) =
      (TauCeti.AffineDynkinType.E7.cartanMatrix
        (e7AffineNodeEquiv i) (e7AffineNodeEquiv j) : ℝ) := by
  rw [e7_tauCetiAffineCartan_eq]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp [e7AdmissibleRootDatum, e7MinimalRoot7D, e7AffineCartanInt, intMat_apply, hsq2]
    | succ l =>
      rw [AdmissibleRootDatum.extRoot_zero, AdmissibleRootDatum.extRoot_succ]
      fin_cases l <;>
        simp [e7AdmissibleRootDatum, euclidean_inner_eq_sum,
          e7MinimalRoot7D, e7SimpleRoot7D, e7AffineCartanInt, intMat_apply]
      ring_nf
      simp only [hsq2']
      norm_num
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      rw [AdmissibleRootDatum.extRoot_succ, AdmissibleRootDatum.extRoot_zero]
      fin_cases k <;>
        simp [e7AdmissibleRootDatum, euclidean_inner_eq_sum,
          e7MinimalRoot7D, e7SimpleRoot7D, e7AffineCartanInt, intMat_apply]
      ring_nf
      simp only [hsq2']
      norm_num
    | succ l =>
      rw [AdmissibleRootDatum.extRoot_succ, AdmissibleRootDatum.extRoot_succ]
      change inner ℝ (e7SimpleRoot7D k) (e7SimpleRoot7D l) =
        (e7AffineCartanInt k.succ l.succ : ℝ)
      rw [e7_cartanMatrix_eq, TauCeti.DynkinType.cartanMatrix_E7, CartanMatrix.E_seven_eq]
      norm_cast
      fin_cases k <;> fin_cases l <;> decide

/-- Bipartite white/black partition of `E₇⁽¹⁾`: `W_{E₇} = {α₀, α₂, α₃, α₅, α₇}` and
`B_{E₇} = {α₁, α₄, α₆}` (`\label{eq:DCox-E7}`, `\label{eq:laE7}`). -/
noncomputable def e7BipartitePartition : BipartiteRootPartition e7AdmissibleRootDatum where
  isWhite j := j = 0 || j = 2 || j = 3 || j = 5 || j = 7
  extRoot_ne_zero j := by
    rw [e7_extRoot_eq]
    intro h0
    have hinner : inner ℝ (e7ExtRoot7DVec j) (e7ExtRoot7DVec j) = 0 := by simp [h0]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    fin_cases j
    · simp [e7ExtRoot7DVec, e7MinimalRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
      linarith [hsq2]
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
    · simp [Fin.sum_univ_seven, e7ExtRoot7DVec, e7SimpleRoot7D] at hinner
  white_orthogonal i j hi hj hij := by
    rw [e7_extRoot_eq, e7_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_seven, e7ExtRoot7DVec,
        e7MinimalRoot7D, e7SimpleRoot7D] at hi hj hij ⊢
  black_orthogonal i j hi hj hij := by
    rw [e7_extRoot_eq, e7_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_seven, e7ExtRoot7DVec,
        e7SimpleRoot7D] at hi hj hij ⊢

/-- White and black root counts of `E₇⁽¹⁾` are `5` and `3`, so the dual RHF is inequivalent. -/
theorem e7_white_black_counts :
    e7BipartitePartition.whiteCount = 5 ∧ e7BipartitePartition.blackCount = 3 := by
  rw [BipartiteRootPartition.whiteCount_def, BipartiteRootPartition.blackCount_def]
  simp only [e7BipartitePartition]
  decide

@[simp]
theorem e7BipartitePartition_isWhite_eq (j : Fin 8) :
    e7BipartitePartition.isWhite j = (j = 0 || j = 2 || j = 3 || j = 5 || j = 7) := by rfl

/-- Integer real part of `4 C_{E₇}`. -/
@[expose] def e7MatA : Matrix (Fin 7) (Fin 7) ℤ :=
  intMat #[#[-3, -1, 1, 1, 1, 1, 0], #[-1, 1, -1, 3, -1, -1, 0],
    #[-1, -3, -1, -1, -1, -1, 0], #[-1, 1, -1, -1, -1, 3, 0],
    #[-1, 1, 3, -1, -1, -1, 0], #[-1, 1, -1, -1, 3, -1, 0], #[0, 0, 0, 0, 0, 0, 2]]

/-- Integer `√2` part of `4 C_{E₇}`. -/
@[expose] def e7MatB : Matrix (Fin 7) (Fin 7) ℤ :=
  intMat #[#[0, 0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, -1],
    #[-1, 1, -1, -1, -1, -1, 0]]

/-- The repaired `7 × 7` orthogonal Coxeter matrix `C_{E₇}` (`\label{eq:Ce7}`, restoring the
omitted sixth row for `e₆`, the transposed `(3, 2)`/`(3, 3)` entries, and matching signs for
`(e₁, …, e₆, (e₇ - e₈)/√2)`; see `README.md#formalization-notes`). -/
noncomputable def matrixCE7 : Matrix (Fin 7) (Fin 7) ℝ :=
  toRealMat (1 / 4 : ℝ) (Real.sqrt 2) e7MatA e7MatB

theorem matrixCE7_def :
    matrixCE7 = toRealMat (1 / 4 : ℝ) (Real.sqrt 2) e7MatA e7MatB := by rfl

/-- Dihedral Coxeter operator `S₂ ∘ S₁` (`S₁ = S_{α₂} ∘ S_{α₃} ∘ S_{α₅} ∘ S_{α₇}`,
`S₂ = S_{α₁} ∘ S_{α₄} ∘ S_{α₆}`) in `e7SubspaceBasis` equals `matrixCE7` (`\label{eq:Ce7}`). -/
theorem matrixCE7_eq_dihedralCoxeter (i j : Fin 7) :
    let S₁ := (Submodule.reflection (ℝ ∙ e7SimpleRoot 1)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e7SimpleRoot 2)ᗮ).toLinearMap.comp
        ((Submodule.reflection (ℝ ∙ e7SimpleRoot 4)ᗮ).toLinearMap.comp
          (Submodule.reflection (ℝ ∙ e7SimpleRoot 6)ᗮ).toLinearMap))
    let S₂ := (Submodule.reflection (ℝ ∙ e7SimpleRoot 0)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e7SimpleRoot 3)ᗮ).toLinearMap.comp
        (Submodule.reflection (ℝ ∙ e7SimpleRoot 5)ᗮ).toLinearMap)
    inner ℝ (e7SubspaceBasis i) ((S₂.comp S₁) (e7SubspaceBasis j)) = matrixCE7 i j := by
  intro S₁ S₂
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ∀ k : Fin 7, inner ℝ (e7SimpleRoot k) (e7SimpleRoot k) = 2 := fun k ↦ by
    fin_cases k <;>
      simp [Fin.sum_univ_eight, e7SimpleRoot] <;> norm_num
  have h12 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 2) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h14 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h16 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h24 : inner ℝ (e7SimpleRoot 2) (e7SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h26 : inner ℝ (e7SimpleRoot 2) (e7SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h46 : inner ℝ (e7SimpleRoot 4) (e7SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h03 : inner ℝ (e7SimpleRoot 0) (e7SimpleRoot 3) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h05 : inner ℝ (e7SimpleRoot 0) (e7SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have h35 : inner ℝ (e7SimpleRoot 3) (e7SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hS1 : ∀ v, S₁ v = v - inner ℝ v (e7SimpleRoot 1) • e7SimpleRoot 1 -
      inner ℝ v (e7SimpleRoot 2) • e7SimpleRoot 2 -
      inner ℝ v (e7SimpleRoot 4) • e7SimpleRoot 4 -
      inner ℝ v (e7SimpleRoot 6) • e7SimpleRoot 6 :=
    fun v ↦ refl_orth₄ (hn 1) (hn 2) (hn 4) (hn 6) h12 h14 h16 h24 h26 h46
  have hS2 : ∀ v, S₂ v = v - inner ℝ v (e7SimpleRoot 0) • e7SimpleRoot 0 -
      inner ℝ v (e7SimpleRoot 3) • e7SimpleRoot 3 -
      inner ℝ v (e7SimpleRoot 5) • e7SimpleRoot 5 :=
    fun v ↦ refl_orth₃ (hn 0) (hn 3) (hn 5) h03 h05 h35
  have hs0 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 0) =
      if k = 0 then 1 / 2 else if k = 6 then -(Real.sqrt 2 / 2) else -(1 / 2) := by
    intro k
    have h0' : inner ℝ (e7SubspaceBasis 0) (e7SimpleRoot 0) = 1 / 2 := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h1' : inner ℝ (e7SubspaceBasis 1) (e7SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h2' : inner ℝ (e7SubspaceBasis 2) (e7SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h3' : inner ℝ (e7SubspaceBasis 3) (e7SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h4' : inner ℝ (e7SubspaceBasis 4) (e7SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h5' : inner ℝ (e7SubspaceBasis 5) (e7SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e7SubspaceBasis, e7SimpleRoot]
    have h6' : inner ℝ (e7SubspaceBasis 6) (e7SimpleRoot 0) = -(Real.sqrt 2 / 2) := by
      simp only [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot,
        Fin.isValue, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
        stdBasisVec_ofLp]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      have hdiv : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff hne (by norm_num), one_mul, hsq2]
      norm_num [hdiv]
      ring
    fin_cases k
    · exact h0'
    · exact h1'
    · exact h2'
    · exact h3'
    · exact h4'
    · exact h5'
    · exact h6'
  have hs1 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 1) =
      if k = 0 ∨ k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hs2 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 2) =
      if k = 0 then -1 else if k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hs3 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 3) =
      if k = 1 then -1 else if k = 2 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hs4 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 4) =
      if k = 2 then -1 else if k = 3 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hs5 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 5) =
      if k = 3 then -1 else if k = 4 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hs6 : ∀ k : Fin 7, inner ℝ (e7SubspaceBasis k) (e7SimpleRoot 6) =
      if k = 4 then -1 else if k = 5 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, e7SimpleRoot]
  have hb : ∀ a b : Fin 7, inner ℝ (e7SubspaceBasis a) (e7SubspaceBasis b) =
      if a = b then 1 else 0 := fun a b ↦ by
    have h66 : inner ℝ (e7SubspaceBasis 6) (e7SubspaceBasis 6) = 1 := by
      simp only [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SubspaceBasis, PiLp.smul_apply,
        smul_eq_mul, PiLp.sub_apply, stdBasisVec_ofLp]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      have hdiv : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff hne (by norm_num), one_mul, hsq2]
      norm_num [hdiv]
      linarith [hsq2]
    fin_cases a <;> fin_cases b <;>
      first
      | exact h66
      | simp [euclidean_inner_eq_sum, e7SubspaceBasis]
  have hi10 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi13 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi15 : inner ℝ (e7SimpleRoot 1) (e7SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi20 : inner ℝ (e7SimpleRoot 2) (e7SimpleRoot 0) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]; norm_num
  have hi23 : inner ℝ (e7SimpleRoot 2) (e7SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi25 : inner ℝ (e7SimpleRoot 2) (e7SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi40 : inner ℝ (e7SimpleRoot 4) (e7SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi43 : inner ℝ (e7SimpleRoot 4) (e7SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi45 : inner ℝ (e7SimpleRoot 4) (e7SimpleRoot 5) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi60 : inner ℝ (e7SimpleRoot 6) (e7SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi63 : inner ℝ (e7SimpleRoot 6) (e7SimpleRoot 3) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  have hi65 : inner ℝ (e7SimpleRoot 6) (e7SimpleRoot 5) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e7SimpleRoot]
  simp only [LinearMap.comp_apply, hS2, hS1, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hi10, hi13, hi15, hi20,
    hi23, hi25, hi40, hi43, hi45, hi60, hi63, hi65, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hb,
    matrixCE7, toRealMat_apply, e7MatA, e7MatB, intMat_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  simp only [hsq2']
  norm_num

/-- `C_{E₇}` is orthogonal (`C_{E₇} C_{E₇}ᵀ = I₇`). -/
theorem matrixCE7_orthogonal : matrixCE7 * matrixCE7ᵀ = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [matrixCE7, toRealMat_transpose, toRealMat_mul (k := 2) hsq]
  refine toRealMat_eq_one (m := 16) (by norm_num) (by decide) (by decide)

/-- `C_{E₇}^9 = -I₇` (`\label{eq:Ce7}`, `h(E₇) = 18`). -/
theorem matrixCE7_pow_nine : matrixCE7 ^ 9 = -1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let m3a : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[1, -1, 1, 3, 1, -1, 0],
    #[-1, 1, -1, 1, 3, 1, 0], #[-3, -1, 1, -1, 1, -1, 0], #[-1, 1, 3, 1, -1, 1, 0],
    #[1, -1, 1, -1, 1, 3, 0], #[-1, -3, -1, 1, -1, 1, 0], #[0, 0, 0, 0, 0, 0, 2]]
  let m3b : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, 0, -1], #[-1, 1, -1, 1, -1, 1, 0]]
  have h3eq : matrixCE7 ^ 3 = (matrixCE7 * matrixCE7) * matrixCE7 := by
    simp only [pow_succ, pow_zero, one_mul]
  have h3 : matrixCE7 ^ 3 = toRealMat (1 / 4 : ℝ) (Real.sqrt 2) m3a m3b := by
    rw [h3eq, matrixCE7, toRealMat_mul (k := 2) hsq, toRealMat_mul (k := 2) hsq]
    exact toRealMat_eq_of_div (m := 16) (by norm_num) (by decide) (by decide)
  have h9eq : matrixCE7 ^ 9 = (matrixCE7 ^ 3 * matrixCE7 ^ 3) * matrixCE7 ^ 3 := by
    simp only [← pow_add]
  rw [h9eq, h3, toRealMat_mul (k := 2) hsq, toRealMat_mul (k := 2) hsq]
  exact toRealMat_eq_neg_one (m := 64) (by norm_num) (by decide) (by decide)

/-- `C_{E₇}^{18} = I₇` (`h(E₇) = 18`). -/
theorem matrixCE7_pow_eighteen : matrixCE7 ^ 18 = 1 := by
  have h18 : matrixCE7 ^ 18 = matrixCE7 ^ 9 * matrixCE7 ^ 9 := by rw [← pow_add]
  rw [h18, matrixCE7_pow_nine, neg_mul_neg, one_mul]

/-- Repaired degree-7 characteristic polynomial of `C_{E₇}`:
`P_{E₇}(z) = z^7 + z^6 - z^4 - z^3 + z + 1` (`\label{eq:Pe7}`; see
`README.md#formalization-notes`). -/
theorem matrixCE7_charpoly :
    matrixCE7.charpoly = X ^ 7 + X ^ 6 - X ^ 4 - X ^ 3 + X + 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let B7A : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[4, -3, 1, 1, -2, 2, -1],
    #[0, -1, 1, -1, 0, 0, 1], #[0, -1, 3, -3, 2, 0, -1], #[0, -1, 1, -1, 0, 2, -3],
    #[0, -1, 1, 1, -2, 2, -1], #[0, -1, 1, -1, 2, -2, 1], #[0, 0, 0, 0, 0, 0, 0]]
  let B7B : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, -1, 1, -1, 0, 0, -1]]
  let BiA : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[1, -1, 1, -1, -1, -1, 0],
    #[0, -2, 2, -2, 0, -2, 0], #[0, -2, 2, -2, 2, 0, 0], #[0, -2, 0, 0, 2, 2, 0],
    #[0, 0, 0, 2, 0, 2, 0], #[0, 2, 0, 2, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0]]
  let BiB : Matrix (Fin 7) (Fin 7) ℤ := intMat #[#[0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, -2], #[0, 0, 0, 0, 0, 0, -2], #[0, 0, 0, 0, 0, 0, -1]]
  let c7Z : Fin 7 → ℤ := ![1, 1, 0, -1, -1, 0, 1]
  let B7 := toRealMat (1 / 4 : ℝ) (Real.sqrt 2) B7A B7B
  let B7inv := toRealMat (1 : ℝ) (Real.sqrt 2) BiA BiB
  let c7 : Fin 7 → ℝ := fun i ↦ (c7Z i : ℝ)
  have hB : B7 * B7inv = 1 := by
    rw [show B7 = toRealMat (1 / 4 : ℝ) (Real.sqrt 2) B7A B7B from rfl,
      show B7inv = toRealMat (1 : ℝ) (Real.sqrt 2) BiA BiB from rfl,
      toRealMat_mul (k := 2) hsq]
    exact toRealMat_eq_one (m := 4) (by norm_num) (by decide) (by decide)
  have hMB : matrixCE7 * B7 = B7 * companionMat c7 := by
    rw [matrixCE7, show B7 = toRealMat (1 / 4 : ℝ) (Real.sqrt 2) B7A B7B from rfl,
      show c7 = fun i ↦ (c7Z i : ℝ) from rfl, companionMat_eq_toRealMat (Real.sqrt 2) c7Z,
      toRealMat_mul (k := 2) hsq, toRealMat_mul (k := 2) hsq]
    exact toRealMat_eq_of_div (m := 4) (by norm_num) (by decide) (by decide)
  rw [charpoly_eq_companionMat matrixCE7 B7 B7inv c7 hB hMB]
  repeat rw [companionMat_succ]
  rw [companionMat_zero]
  simp only [c7, c7Z]
  norm_num
  ring

/-- `det C_{E₇} = -1` (`\label{eq:Ce7}`). -/
theorem matrixCE7_det : matrixCE7.det = -1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, matrixCE7_charpoly]
  simp
  norm_num

end E7

end Papers.arxiv_2205_03844
