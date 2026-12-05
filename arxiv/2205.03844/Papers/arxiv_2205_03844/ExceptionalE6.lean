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
# Exceptional Affine Toda Model `E₆⁽¹⁾` and Coxeter Matrix `C_{E₆}`

This module formalizes Sections 3.2 and 5.2.1 of Gerdjikov, Grahovski, and Stefanov
(`arXiv:2205.03844v1`), covering the untwisted exceptional affine Kac--Moody algebra `E₆⁽¹⁾`:

1. **Root system, subspace projection, and fundamental weights**: admissible roots
   `α₀, α₁, …, α₆` in `EuclideanSpace ℝ (Fin 8)`, orthonormal subspace basis `(e₁, …, e₅, ε₆)`,
   projected 6D admissible root datum `e6AdmissibleRootDatum`, fundamental weights `ω₁, …, ω₆`,
   and Kac--Moody marks `(1, 2, 2, 3, 2, 1)`.
2. **Real Hamiltonian form**: bipartite partition `W_{E₆} = {α₀, α₁, α₄, α₆}` and
   `B_{E₆} = {α₂, α₃, α₅}` (`e6BipartitePartition`, `e6_white_black_counts`), together with an
   explicit nonzero RHF witness (`e6_nonzero_rhf_witness`).
3. **Dihedral Coxeter matrix `C_{E₆}`**: identification of `S₁ ∘ S₂` in `e6SubspaceBasis` with
   `matrixCE6`, orthogonality, order `12` (`matrixCE6_pow_twelve`), characteristic polynomial
   `z^6 + z^5 - z^3 + z + 1`, and `det C_{E₆} = 1`.
4. **Canonical `TauCeti` links**: exact Cartan matrix match with `TauCeti.DynkinType.E6`,
   Coxeter number `12`, node bijection `e6AffineNodeEquiv`, Kac--Moody marks, and affine Cartan
   matrix match with `TauCeti.AffineDynkinType.E6`.

## Source correspondence

In `main.tex`:

* `\label{eq:e6roots}`, `\label{eq:vec-q}`, `\label{eq:del0E6}`: `e6SimpleRoot`, `e6MinimalRoot`,
  `e6Marks`, `e6SubspaceBasis`, `e6SimpleRoot6D`, `e6MinimalRoot6D`, `e6SimpleRoot_eq_embed`,
  `e6MinimalRoot_eq_embed`, `e6AdmissibleRootDatum`, `e6FundWeight`, `e6_fundWeight_dual`.
* `\label{eq:DCox-E6}`, `\label{eq:E6-rhf}`, `\label{eq:laE6}`: `e6BipartitePartition`,
  `e6_white_black_counts`, `e6_nonzero_rhf_witness`.
* `\label{eq:Ce6}`, `\label{eq:Pe6}`: `matrixCE6`, `matrixCE6_eq_dihedralCoxeter`,
  `matrixCE6_orthogonal`, `matrixCE6_pow_twelve`, `matrixCE6_charpoly`, `matrixCE6_det`.

## Notes

* `\label{eq:del0E6}` prints `+\frac{1}{2}(e_1 + \cdots + e_5 + \sqrt{3}\varepsilon_6)`
  for `α₀`; the true minimal root carries the negative sign (`e6MinimalRoot6D`; see `Errata.lean`).
-/

namespace Papers.arxiv_2205_03844

public section

open Matrix Polynomial

/-! ### `E₆⁽¹⁾` Root System, Fundamental Weights, RHF, and Coxeter Matrix -/

section E6

/-- Simple roots `α₁, …, α₆` of `E₆` in `EuclideanSpace ℝ (Fin 8)` (`\label{eq:e6roots}`). -/
noncomputable def e6SimpleRoot : Fin 6 → EuclideanSpace ℝ (Fin 8)
  | 0 => (1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
      stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)
  | 1 => stdBasisVec 8 0 + stdBasisVec 8 1
  | 2 => stdBasisVec 8 1 - stdBasisVec 8 0
  | 3 => stdBasisVec 8 2 - stdBasisVec 8 1
  | 4 => stdBasisVec 8 3 - stdBasisVec 8 2
  | 5 => stdBasisVec 8 4 - stdBasisVec 8 3

theorem e6SimpleRoot_def :
    e6SimpleRoot = ![(1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
        stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7),
      stdBasisVec 8 0 + stdBasisVec 8 1, stdBasisVec 8 1 - stdBasisVec 8 0,
      stdBasisVec 8 2 - stdBasisVec 8 1, stdBasisVec 8 3 - stdBasisVec 8 2,
      stdBasisVec 8 4 - stdBasisVec 8 3] := by
  ext k; fin_cases k <;> rfl

/-- Minimal root `α₀` of `E₆⁽¹⁾` (`\label{eq:e6roots}`). -/
noncomputable def e6MinimalRoot : EuclideanSpace ℝ (Fin 8) :=
  -(1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
    stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)

theorem e6MinimalRoot_def :
    e6MinimalRoot = -(1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 +
      stdBasisVec 8 3 + stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 +
      stdBasisVec 8 7) := by rfl

/-- Kac--Moody marks `(1, 2, 2, 3, 2, 1)` of `E₆⁽¹⁾` (`\label{eq:E6-rhf}`). -/
@[expose] def e6Marks : Fin 6 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 1

theorem e6Marks_eq : e6Marks = ![1, 2, 2, 3, 2, 1] := by
  ext k
  fin_cases k <;> rfl

/-- Orthonormal basis `(e₁, …, e₅, ε₆)` of `𝔼₆ ⊂ ℝ⁸` (`ε₆ = (-e₆ - e₇ + e₈)/√3`). -/
noncomputable def e6SubspaceBasis : Fin 6 → EuclideanSpace ℝ (Fin 8)
  | 0 => stdBasisVec 8 0
  | 1 => stdBasisVec 8 1
  | 2 => stdBasisVec 8 2
  | 3 => stdBasisVec 8 3
  | 4 => stdBasisVec 8 4
  | 5 => -(1 / Real.sqrt 3) • (stdBasisVec 8 5 + stdBasisVec 8 6 - stdBasisVec 8 7)

theorem e6SubspaceBasis_def :
    e6SubspaceBasis = ![stdBasisVec 8 0, stdBasisVec 8 1, stdBasisVec 8 2, stdBasisVec 8 3,
      stdBasisVec 8 4,
      -(1 / Real.sqrt 3) • (stdBasisVec 8 5 + stdBasisVec 8 6 - stdBasisVec 8 7)] := by
  ext k; fin_cases k <;> rfl

/-- Projected simple roots `α₁, …, α₆` of `E₆` in `EuclideanSpace ℝ (Fin 6)`
(`\label{eq:del0E6}`). -/
noncomputable def e6SimpleRoot6D : Fin 6 → EuclideanSpace ℝ (Fin 6)
  | 0 => (1 / 2 : ℝ) • (stdBasisVec 6 0 - stdBasisVec 6 1 - stdBasisVec 6 2 -
      stdBasisVec 6 3 - stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5)
  | 1 => stdBasisVec 6 0 + stdBasisVec 6 1
  | 2 => stdBasisVec 6 1 - stdBasisVec 6 0
  | 3 => stdBasisVec 6 2 - stdBasisVec 6 1
  | 4 => stdBasisVec 6 3 - stdBasisVec 6 2
  | 5 => stdBasisVec 6 4 - stdBasisVec 6 3

theorem e6SimpleRoot6D_def :
    e6SimpleRoot6D = ![(1 / 2 : ℝ) • (stdBasisVec 6 0 - stdBasisVec 6 1 - stdBasisVec 6 2 -
        stdBasisVec 6 3 - stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5),
      stdBasisVec 6 0 + stdBasisVec 6 1, stdBasisVec 6 1 - stdBasisVec 6 0,
      stdBasisVec 6 2 - stdBasisVec 6 1, stdBasisVec 6 3 - stdBasisVec 6 2,
      stdBasisVec 6 4 - stdBasisVec 6 3] := by
  ext k; fin_cases k <;> rfl

theorem e6SimpleRoot6D_ofLp_zero (k : Fin 6) :
    (e6SimpleRoot6D k).ofLp 0 = ![1 / 2, 1, -1, 0, 0, 0] k := by
  fin_cases k <;> simp [e6SimpleRoot6D]

/-- Projected minimal root `α₀` of `E₆⁽¹⁾` in `EuclideanSpace ℝ (Fin 6)` (`\label{eq:del0E6}`). -/
noncomputable def e6MinimalRoot6D : EuclideanSpace ℝ (Fin 6) :=
  -(1 / 2 : ℝ) • (stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
    stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5)

theorem e6MinimalRoot6D_def :
    e6MinimalRoot6D = -(1 / 2 : ℝ) • (stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
      stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5) := by rfl

/-- The 6D coordinates `e6SimpleRoot6D` reconstruct `e6SimpleRoot` in `e6SubspaceBasis`. -/
theorem e6SimpleRoot_eq_embed (j : Fin 6) :
    e6SimpleRoot j = ∑ k : Fin 6, (e6SimpleRoot6D j).ofLp k • e6SubspaceBasis k := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_six, e6SimpleRoot, e6SimpleRoot6D, e6SubspaceBasis]

/-- The 6D coordinates `e6MinimalRoot6D` reconstruct `e6MinimalRoot` in `e6SubspaceBasis`. -/
theorem e6MinimalRoot_eq_embed :
    e6MinimalRoot = ∑ k : Fin 6, e6MinimalRoot6D.ofLp k • e6SubspaceBasis k := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_six, e6MinimalRoot, e6MinimalRoot6D, e6SubspaceBasis]

/-- The admissible root datum of `E₆⁽¹⁾` on `EuclideanSpace ℝ (Fin 6)` (`\label{eq:del0E6}`,
`\label{eq:E6-rhf}`). -/
noncomputable def e6AdmissibleRootDatum : AdmissibleRootDatum 6 where
  simpleRoots := e6SimpleRoot6D
  minimalRoot := e6MinimalRoot6D
  marks := e6Marks
  marks_pos k := by fin_cases k <;> decide
  minimalRoot_eq := by
    rw [Fin.sum_univ_six]
    ext i
    fin_cases i <;> simp [e6MinimalRoot6D, e6Marks, e6SimpleRoot6D] <;> ring

@[simp]
theorem e6AdmissibleRootDatum_simpleRoots :
    e6AdmissibleRootDatum.simpleRoots = e6SimpleRoot6D := by rfl

@[simp]
theorem e6AdmissibleRootDatum_minimalRoot :
    e6AdmissibleRootDatum.minimalRoot = e6MinimalRoot6D := by rfl

@[simp]
theorem e6AdmissibleRootDatum_marks :
    e6AdmissibleRootDatum.marks = e6Marks := by rfl

theorem e6AdmissibleRootDatum_extRoot_zero :
    e6AdmissibleRootDatum.extRoot 0 = e6MinimalRoot6D := by
  rw [AdmissibleRootDatum.extRoot_zero]
  rfl

theorem e6AdmissibleRootDatum_extRoot_succ (k : Fin 6) :
    e6AdmissibleRootDatum.extRoot k.succ = e6SimpleRoot6D k := by
  rw [AdmissibleRootDatum.extRoot_succ]
  rfl

theorem e6AdmissibleRootDatum_extMark_zero :
    e6AdmissibleRootDatum.extMark 0 = 1 :=
  AdmissibleRootDatum.extMark_zero e6AdmissibleRootDatum

theorem e6AdmissibleRootDatum_extMark_succ (k : Fin 6) :
    e6AdmissibleRootDatum.extMark k.succ = e6Marks k := by
  rw [AdmissibleRootDatum.extMark_succ]
  rfl

private noncomputable def e6ExtRoot6DVec : Fin 7 → EuclideanSpace ℝ (Fin 6)
  | 0 => e6MinimalRoot6D
  | 1 => e6SimpleRoot6D 0
  | 2 => e6SimpleRoot6D 1
  | 3 => e6SimpleRoot6D 2
  | 4 => e6SimpleRoot6D 3
  | 5 => e6SimpleRoot6D 4
  | 6 => e6SimpleRoot6D 5

private lemma e6_extRoot_eq (j : Fin 7) :
    e6AdmissibleRootDatum.extRoot j = e6ExtRoot6DVec j := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · exact e6AdmissibleRootDatum_extRoot_zero
  · rw [e6AdmissibleRootDatum_extRoot_succ]
    fin_cases k <;> rfl

/-- Fundamental weights `ω₁, …, ω₆` of `E₆` in `EuclideanSpace ℝ (Fin 8)` (`\label{ssec:E6-1}`). -/
noncomputable def e6FundWeight : Fin 6 → EuclideanSpace ℝ (Fin 8)
  | 0 => (2 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5)
  | 1 => (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
      stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)
  | 2 => (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 +
      stdBasisVec 8 3 + stdBasisVec 8 4) +
      (5 / 6 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5)
  | 3 => stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 - stdBasisVec 8 5 -
      stdBasisVec 8 6 + stdBasisVec 8 7
  | 4 => stdBasisVec 8 3 + stdBasisVec 8 4 +
      (2 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5)
  | 5 => stdBasisVec 8 4 + (1 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5)

theorem e6FundWeight_def :
    e6FundWeight = ![(2 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5),
      (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
        stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7),
      (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 +
        stdBasisVec 8 3 + stdBasisVec 8 4) +
        (5 / 6 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5),
      stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 - stdBasisVec 8 5 -
        stdBasisVec 8 6 + stdBasisVec 8 7,
      stdBasisVec 8 3 + stdBasisVec 8 4 +
        (2 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5),
      stdBasisVec 8 4 + (1 / 3 : ℝ) • (stdBasisVec 8 7 - stdBasisVec 8 6 - stdBasisVec 8 5)] := by
  ext k; fin_cases k <;> rfl

/-- Fundamental weight duality `⟪ω_i, α_j⟫ = δ_{ij}` for `E₆`. -/
theorem e6_fundWeight_dual (i j : Fin 6) :
    inner ℝ (e6FundWeight i) (e6SimpleRoot j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6FundWeight, e6SimpleRoot] <;>
    norm_num

/-- Bipartite white/black partition of `E₆⁽¹⁾`: `W_{E₆} = {α₀, α₁, α₄, α₆}` and
`B_{E₆} = {α₂, α₃, α₅}` (`\label{eq:DCox-E6}`, `\label{eq:E6-rhf}`, `\label{eq:laE6}`). -/
noncomputable def e6BipartitePartition : BipartiteRootPartition e6AdmissibleRootDatum where
  isWhite j := j = 0 || j = 1 || j = 4 || j = 6
  extRoot_ne_zero j := by
    rw [e6_extRoot_eq]
    intro h0
    have hinner : inner ℝ (e6ExtRoot6DVec j) (e6ExtRoot6DVec j) = 0 := by simp [h0]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases j <;>
      simp [Fin.sum_univ_six, e6ExtRoot6DVec, e6MinimalRoot6D, e6SimpleRoot6D] at hinner <;>
      linarith [hsq3]
  white_orthogonal i j hi hj hij := by
    rw [e6_extRoot_eq, e6_extRoot_eq]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6ExtRoot6DVec,
        e6MinimalRoot6D, e6SimpleRoot6D] at hi hj hij ⊢ <;>
      linarith [hsq3]
  black_orthogonal i j hi hj hij := by
    rw [e6_extRoot_eq, e6_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6ExtRoot6DVec,
        e6SimpleRoot6D] at hi hj hij ⊢

@[simp]
theorem e6BipartitePartition_isWhite_eq (j : Fin 7) :
    e6BipartitePartition.isWhite j = (j = 0 || j = 1 || j = 4 || j = 6) := by rfl

/-- White and black root counts of `E₆⁽¹⁾` are `4` and `3`, so the dual RHF is inequivalent. -/
theorem e6_white_black_counts :
    e6BipartitePartition.whiteCount = 4 ∧ e6BipartitePartition.blackCount = 3 := by
  rw [BipartiteRootPartition.whiteCount_def, BipartiteRootPartition.blackCount_def]
  simp only [e6BipartitePartition_isWhite_eq]
  decide

/-- Integer real part of `4 C_{E₆}`. -/
@[expose] def e6MatA : Matrix (Fin 6) (Fin 6) ℤ :=
  intMat #[#[-3, -1, -1, -1, -1, 0], #[-1, 1, -3, 1, 1, 0], #[1, -1, -1, -1, 3, 0],
    #[1, 3, -1, -1, -1, 0], #[1, -1, -1, 3, -1, 0], #[0, 0, 0, 0, 0, 1]]

/-- Integer `√3` part of `4 C_{E₆}`. -/
@[expose] def e6MatB : Matrix (Fin 6) (Fin 6) ℤ :=
  intMat #[#[0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, 1], #[-1, 1, 1, 1, 1, 0]]

/-- The `6 × 6` Coxeter matrix `C_{E₆}` (`\label{eq:Ce6}`). -/
noncomputable def matrixCE6 : Matrix (Fin 6) (Fin 6) ℝ :=
  toRealMat (1 / 4 : ℝ) (Real.sqrt 3) e6MatA e6MatB

theorem matrixCE6_def :
    matrixCE6 = toRealMat (1 / 4 : ℝ) (Real.sqrt 3) e6MatA e6MatB := by rfl

/-- Dihedral Coxeter operator `S₁ ∘ S₂` (`S₁ = S_{α₂} ∘ S_{α₃} ∘ S_{α₅}`,
`S₂ = S_{α₁} ∘ S_{α₄} ∘ S_{α₆}`) in `e6SubspaceBasis` equals `matrixCE6` (`\label{eq:Ce6}`). -/
theorem matrixCE6_eq_dihedralCoxeter (i j : Fin 6) :
    let S₁ := (Submodule.reflection (ℝ ∙ e6SimpleRoot 1)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e6SimpleRoot 2)ᗮ).toLinearMap.comp
        (Submodule.reflection (ℝ ∙ e6SimpleRoot 4)ᗮ).toLinearMap)
    let S₂ := (Submodule.reflection (ℝ ∙ e6SimpleRoot 0)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e6SimpleRoot 3)ᗮ).toLinearMap.comp
        (Submodule.reflection (ℝ ∙ e6SimpleRoot 5)ᗮ).toLinearMap)
    inner ℝ (e6SubspaceBasis i) ((S₁.comp S₂) (e6SubspaceBasis j)) = matrixCE6 i j := by
  intro S₁ S₂
  have hsq2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : ∀ k : Fin 6, inner ℝ (e6SimpleRoot k) (e6SimpleRoot k) = 2 := fun k ↦ by
    fin_cases k <;>
      simp [Fin.sum_univ_eight, e6SimpleRoot] <;> norm_num
  have h12 : inner ℝ (e6SimpleRoot 1) (e6SimpleRoot 2) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have h14 : inner ℝ (e6SimpleRoot 1) (e6SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have h24 : inner ℝ (e6SimpleRoot 2) (e6SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have h03 : inner ℝ (e6SimpleRoot 0) (e6SimpleRoot 3) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have h05 : inner ℝ (e6SimpleRoot 0) (e6SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have h35 : inner ℝ (e6SimpleRoot 3) (e6SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hS1 : ∀ v, S₁ v = v - inner ℝ v (e6SimpleRoot 1) • e6SimpleRoot 1 -
      inner ℝ v (e6SimpleRoot 2) • e6SimpleRoot 2 -
      inner ℝ v (e6SimpleRoot 4) • e6SimpleRoot 4 :=
    fun v ↦ refl_orth₃ (hn 1) (hn 2) (hn 4) h12 h14 h24
  have hS2 : ∀ v, S₂ v = v - inner ℝ v (e6SimpleRoot 0) • e6SimpleRoot 0 -
      inner ℝ v (e6SimpleRoot 3) • e6SimpleRoot 3 -
      inner ℝ v (e6SimpleRoot 5) • e6SimpleRoot 5 :=
    fun v ↦ refl_orth₃ (hn 0) (hn 3) (hn 5) h03 h05 h35
  have hs0 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 0) =
      if k = 0 then 1 / 2 else if k = 5 then Real.sqrt 3 / 2 else -(1 / 2) := by
    intro k
    have h0' : inner ℝ (e6SubspaceBasis 0) (e6SimpleRoot 0) = 1 / 2 := by
      simp [euclidean_inner_eq_sum, e6SubspaceBasis, e6SimpleRoot]
    have h1' : inner ℝ (e6SubspaceBasis 1) (e6SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e6SubspaceBasis, e6SimpleRoot]
    have h2' : inner ℝ (e6SubspaceBasis 2) (e6SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e6SubspaceBasis, e6SimpleRoot]
    have h3' : inner ℝ (e6SubspaceBasis 3) (e6SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e6SubspaceBasis, e6SimpleRoot]
    have h4' : inner ℝ (e6SubspaceBasis 4) (e6SimpleRoot 0) = -(1 / 2) := by
      simp [euclidean_inner_eq_sum, e6SubspaceBasis, e6SimpleRoot]
    have h5' : inner ℝ (e6SubspaceBasis 5) (e6SimpleRoot 0) = Real.sqrt 3 / 2 := by
      simp only [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
      simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
        PiLp.add_apply, stdBasisVec_ofLp]
      norm_num
      field_simp
      linarith [hsq2]
    fin_cases k
    · exact h0'
    · exact h1'
    · exact h2'
    · exact h3'
    · exact h4'
    · exact h5'
  have hs1 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 1) =
      if k = 0 ∨ k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
  have hs2 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 2) =
      if k = 0 then -1 else if k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
  have hs3 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 3) =
      if k = 1 then -1 else if k = 2 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
  have hs4 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 4) =
      if k = 2 then -1 else if k = 3 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
  have hs5 : ∀ k : Fin 6, inner ℝ (e6SubspaceBasis k) (e6SimpleRoot 5) =
      if k = 3 then -1 else if k = 4 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SubspaceBasis, e6SimpleRoot]
  have hb : ∀ a b : Fin 6, inner ℝ (e6SubspaceBasis a) (e6SubspaceBasis b) =
      if a = b then 1 else 0 := fun a b ↦ by
    have h55 : inner ℝ (e6SubspaceBasis 5) (e6SubspaceBasis 5) = 1 := by
      simp [Fin.sum_univ_eight, e6SubspaceBasis]
      field_simp
      norm_num [hsq2]
    fin_cases a <;> fin_cases b <;>
      first
      | exact h55
      | simp [euclidean_inner_eq_sum, e6SubspaceBasis]
  have hi01 : inner ℝ (e6SimpleRoot 0) (e6SimpleRoot 1) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi02 : inner ℝ (e6SimpleRoot 0) (e6SimpleRoot 2) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]; norm_num
  have hi04 : inner ℝ (e6SimpleRoot 0) (e6SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi31 : inner ℝ (e6SimpleRoot 3) (e6SimpleRoot 1) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi32 : inner ℝ (e6SimpleRoot 3) (e6SimpleRoot 2) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi34 : inner ℝ (e6SimpleRoot 3) (e6SimpleRoot 4) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi51 : inner ℝ (e6SimpleRoot 5) (e6SimpleRoot 1) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi52 : inner ℝ (e6SimpleRoot 5) (e6SimpleRoot 2) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  have hi54 : inner ℝ (e6SimpleRoot 5) (e6SimpleRoot 4) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e6SimpleRoot]
  simp only [LinearMap.comp_apply, hS1, hS2, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hi01, hi02, hi04, hi31, hi32,
    hi34, hi51, hi52, hi54, hs0, hs1, hs2, hs3, hs4, hs5, hb, matrixCE6_def, toRealMat_apply,
    e6MatA, e6MatB, intMat_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  simp
  norm_num

/-- `C_{E₆}` is orthogonal (`C_{E₆} C_{E₆}ᵀ = I₆`). -/
theorem matrixCE6_orthogonal : matrixCE6 * matrixCE6ᵀ = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [matrixCE6_def, toRealMat_transpose, toRealMat_mul (k := 3) hsq]
  refine toRealMat_eq_one (m := 16) (by norm_num) (by decide) (by decide)

/-- `C_{E₆}^{12} = I₆` (`\label{eq:Ce6}`, `h(E₆) = 12`). -/
theorem matrixCE6_pow_twelve : matrixCE6 ^ 12 = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let m6a : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[-1, -1, -1, 1, 0, 0],
    #[-1, -1, 1, -1, 0, 0], #[-1, 1, -1, -1, 0, 0], #[1, -1, -1, -1, 0, 0],
    #[0, 0, 0, 0, 1, 0], #[0, 0, 0, 0, 0, -1]]
  let m6b : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, -1, 0]]
  have h6eq : matrixCE6 ^ 6 =
      ((matrixCE6 * matrixCE6) * matrixCE6) * ((matrixCE6 * matrixCE6) * matrixCE6) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h6 : matrixCE6 ^ 6 = toRealMat (1 / 2 : ℝ) (Real.sqrt 3) m6a m6b := by
    rw [h6eq, matrixCE6_def, toRealMat_mul (k := 3) hsq, toRealMat_mul (k := 3) hsq,
      toRealMat_mul (k := 3) hsq]
    exact toRealMat_eq_of_div (m := 2048) (by norm_num) (by decide) (by decide)
  have h12eq : matrixCE6 ^ 12 = matrixCE6 ^ 6 * matrixCE6 ^ 6 := by
    rw [← pow_add]
  rw [h12eq, h6, toRealMat_mul (k := 3) hsq]
  exact toRealMat_eq_one (m := 4) (by norm_num) (by decide) (by decide)

/-- Characteristic polynomial of `C_{E₆}`: `P_{E₆}(z) = z^6 + z^5 - z^3 + z + 1`
(`\label{eq:Pe6}`). -/
theorem matrixCE6_charpoly :
    matrixCE6.charpoly = X ^ 6 + X ^ 5 - X ^ 3 + X + 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let B6A : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[4, -3, 1, 1, -2, 2], #[0, -1, 1, -1, 0, 2],
    #[0, 1, -1, 1, -2, 2], #[0, 1, -3, 3, -2, 0], #[0, 1, -1, -1, 2, -2], #[0, 0, 0, 0, 0, 0]]
  let B6B : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, -1, 1, -1, 0, 0]]
  let BiA : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[3, -3, 3, -3, 3, 0], #[0, -6, 6, -6, 0, 0],
    #[0, -6, 0, -6, -6, 0], #[0, 0, -6, 0, -6, 0], #[0, 6, -6, 0, 0, 0], #[0, 6, 0, 0, 0, 0]]
  let BiB : Matrix (Fin 6) (Fin 6) ℤ := intMat #[#[0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, -2],
    #[0, 0, 0, 0, 0, -2], #[0, 0, 0, 0, 0, -4], #[0, 0, 0, 0, 0, -4], #[0, 0, 0, 0, 0, -2]]
  let c6Z : Fin 6 → ℤ := ![1, 1, 0, -1, 0, 1]
  let B6 := toRealMat (1 / 4 : ℝ) (Real.sqrt 3) B6A B6B
  let B6inv := toRealMat (1 / 3 : ℝ) (Real.sqrt 3) BiA BiB
  let c6 : Fin 6 → ℝ := fun i ↦ (c6Z i : ℝ)
  have hB : B6 * B6inv = 1 := by
    rw [show B6 = toRealMat (1 / 4 : ℝ) (Real.sqrt 3) B6A B6B from rfl,
      show B6inv = toRealMat (1 / 3 : ℝ) (Real.sqrt 3) BiA BiB from rfl,
      toRealMat_mul (k := 3) hsq]
    exact toRealMat_eq_one (m := 12) (by norm_num) (by decide) (by decide)
  have hMB : matrixCE6 * B6 = B6 * companionMat c6 := by
    rw [matrixCE6_def, show B6 = toRealMat (1 / 4 : ℝ) (Real.sqrt 3) B6A B6B from rfl,
      show c6 = fun i ↦ (c6Z i : ℝ) from rfl, companionMat_eq_toRealMat (Real.sqrt 3) c6Z,
      toRealMat_mul (k := 3) hsq, toRealMat_mul (k := 3) hsq]
    exact toRealMat_eq_of_div (m := 4) (by norm_num) (by decide) (by decide)
  rw [charpoly_eq_companionMat matrixCE6 B6 B6inv c6 hB hMB]
  repeat rw [companionMat_succ]
  rw [companionMat_zero]
  simp only [c6, c6Z]
  norm_num
  ring

/-- `det C_{E₆} = 1` (`\label{eq:Ce6}`). -/
theorem matrixCE6_det : matrixCE6.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, matrixCE6_charpoly]
  simp
  norm_num

/-! ### `TauCeti` Root-System Links and Nonzero RHF Witness -/

/-- The inner-product matrix of `e6SimpleRoot6D` matches `TauCeti.DynkinType.E6.cartanMatrix`. -/
theorem e6_cartanMatrix_eq (i j : Fin 6) :
    inner ℝ (e6SimpleRoot6D i) (e6SimpleRoot6D j) =
      (TauCeti.DynkinType.E6.cartanMatrix i j : ℝ) := by
  rw [TauCeti.DynkinType.cartanMatrix_E6, CartanMatrix.E_six_eq]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6SimpleRoot6D] <;>
    linarith [hsq3]

/-- Both the finite and affine `TauCeti` `E₆` types have Coxeter number `12`. -/
theorem e6_coxeterNumber_eq :
    TauCeti.DynkinType.E6.coxeterNumber = 12 ∧
      TauCeti.AffineDynkinType.E6.coxeterNumber = 12 :=
  ⟨TauCeti.DynkinType.coxeterNumber_E6, TauCeti.AffineDynkinType.coxeterNumber_E6⟩

/-- Bijection between the extended admissible root indices `Fin 7` of `e6AdmissibleRootDatum`
and the nodes `Fin TauCeti.AffineDynkinType.E6.nodes` of `TauCeti.AffineDynkinType.E6`. -/
def e6AffineNodeEquiv : Fin 7 ≃ Fin TauCeti.AffineDynkinType.E6.nodes where
  toFun := ![2, 4, 1, 3, 0, 5, 6]
  invFun := ![4, 2, 0, 3, 1, 5, 6]
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem e6AffineNodeEquiv_apply (j : Fin 7) :
    e6AffineNodeEquiv j = ![2, 4, 1, 3, 0, 5, 6] j := by rfl

theorem e6AffineNodeEquiv_symm_apply (j : Fin TauCeti.AffineDynkinType.E6.nodes) :
    e6AffineNodeEquiv.symm j = ![4, 2, 0, 3, 1, 5, 6] j := by rfl

/-- The extended Kac--Moody marks of `e6AdmissibleRootDatum` match
`TauCeti.AffineDynkinType.E6.marks` along `e6AffineNodeEquiv`. -/
theorem e6_extMark_eq_tauCeti (j : Fin 7) :
    (e6AdmissibleRootDatum.extMark j : ℤ) =
      TauCeti.AffineDynkinType.E6.marks (e6AffineNodeEquiv j) := by
  rw [TauCeti.AffineDynkinType.marks_E6, e6AffineNodeEquiv_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [e6AdmissibleRootDatum_extMark_zero]
    decide
  · rw [e6AdmissibleRootDatum_extMark_succ]
    fin_cases k <;> decide

/-- The inner-product matrix of `e6AdmissibleRootDatum.extRoot` matches
`TauCeti.AffineDynkinType.E6.cartanMatrix` along `e6AffineNodeEquiv`. -/
theorem e6_affineCartanMatrix_eq (i j : Fin 7) :
    inner ℝ (e6AdmissibleRootDatum.extRoot i) (e6AdmissibleRootDatum.extRoot j) =
      (TauCeti.AffineDynkinType.E6.cartanMatrix
        (e6AffineNodeEquiv i) (e6AffineNodeEquiv j) : ℝ) := by
  have hRHS : ∀ a b : Fin 7,
      TauCeti.AffineDynkinType.E6.cartanMatrix (e6AffineNodeEquiv a) (e6AffineNodeEquiv b) =
        ![![2, 0, -1, 0, 0, 0, 0],
          ![0, 2, 0, -1, 0, 0, 0],
          ![-1, 0, 2, 0, -1, 0, 0],
          ![0, -1, 0, 2, -1, 0, 0],
          ![0, 0, -1, -1, 2, -1, 0],
          ![0, 0, 0, 0, -1, 2, -1],
          ![0, 0, 0, 0, 0, -1, 2]] a b := by
    intro a b
    rw [TauCeti.AffineDynkinType.cartanMatrix_apply TauCeti.AffineDynkinType.isGraphical_E6]
    simp only [TauCeti.AffineDynkinType.graph_E6_adj, e6AffineNodeEquiv_apply]
    fin_cases a <;> fin_cases b <;> decide
  rw [e6_extRoot_eq, e6_extRoot_eq, hRHS]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6ExtRoot6DVec, e6MinimalRoot6D,
      e6SimpleRoot6D] <;>
    linarith [hsq3]

/-- Nonzero RHF witness for `E₆⁽¹⁾`: `qPlus = e₃ + e₄ ∈ V_+` and
`qMinus = e₂ + e₃ - e₄ - e₅ ∈ W_{E₆}⊥ \ V_-` realize the RHF Hamiltonian reduction
`complexTodaHamiltonianDensity = rhfHamiltonianDensity` with `S_b(qMinus) ≠ -qMinus`. -/
theorem e6_nonzero_rhf_witness :
    let qPlus : EuclideanSpace ℝ (Fin 6) := stdBasisVec 6 2 + stdBasisVec 6 3
    let qMinus : EuclideanSpace ℝ (Fin 6) :=
      stdBasisVec 6 1 + stdBasisVec 6 2 - stdBasisVec 6 3 - stdBasisVec 6 4
    qPlus ≠ 0 ∧ qMinus ≠ 0 ∧ qPlus ∈ e6BipartitePartition.rhfPlusSubspace ∧
      (∀ j : Fin 7, e6BipartitePartition.isWhite j = true →
        inner ℝ qMinus (e6AdmissibleRootDatum.extRoot j) = 0) ∧
      (∀ pPlus pMinus,
        complexTodaHamiltonianDensity e6AdmissibleRootDatum qPlus qMinus pPlus pMinus =
          e6BipartitePartition.rhfHamiltonianDensity qPlus qMinus pPlus pMinus) ∧
      e6BipartitePartition.blackReflectionOp qMinus ≠ -qMinus := by
  intro qPlus qMinus
  have hqPlus_ne : qPlus ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 2) h0
    simp [qPlus] at hc
  have hqMinus_ne : qMinus ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 1) h0
    simp [qMinus] at hc
  have hqPlus_mem : qPlus ∈ e6BipartitePartition.rhfPlusSubspace := by
    rw [BipartiteRootPartition.mem_rhfPlusSubspace_iff_orthogonal_black]
    intro j hj
    rw [e6_extRoot_eq]
    fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_six, qPlus, e6ExtRoot6DVec,
        e6SimpleRoot6D] at hj ⊢
  have hqMinus_orth : ∀ j : Fin 7, e6BipartitePartition.isWhite j = true →
      inner ℝ qMinus (e6AdmissibleRootDatum.extRoot j) = 0 := by
    intro j hj
    rw [e6_extRoot_eq]
    fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_six, qMinus, e6ExtRoot6DVec,
        e6MinimalRoot6D, e6SimpleRoot6D] at hj ⊢
  have hham : ∀ pPlus pMinus,
      complexTodaHamiltonianDensity e6AdmissibleRootDatum qPlus qMinus pPlus pMinus =
        e6BipartitePartition.rhfHamiltonianDensity qPlus qMinus pPlus pMinus :=
    fun pPlus pMinus ↦
      e6BipartitePartition.complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity
        hqPlus_mem hqMinus_orth
  have hnotneg : e6BipartitePartition.blackReflectionOp qMinus ≠ -qMinus := by
    have he5_mem : stdBasisVec 6 4 ∈ e6BipartitePartition.rhfPlusSubspace := by
      rw [BipartiteRootPartition.mem_rhfPlusSubspace_iff_orthogonal_black]
      intro j hj
      rw [e6_extRoot_eq]
      fin_cases j <;>
        simp [euclidean_inner_eq_sum, e6ExtRoot6DVec, e6SimpleRoot6D] at hj ⊢
    have he5_fixed : e6BipartitePartition.blackReflectionOp (stdBasisVec 6 4) =
        stdBasisVec 6 4 := by
      have hfix := (e6BipartitePartition.rhfAntiInvolution_fixed_iff (stdBasisVec 6 4, 0)).mpr
        ⟨he5_mem, e6BipartitePartition.rhfMinusSubspace.zero_mem⟩
      rw [BipartiteRootPartition.rhfAntiInvolution_apply, Prod.ext_iff] at hfix
      exact hfix.1
    intro hneg
    have hinner := e6BipartitePartition.blackReflectionOp_inner qMinus (stdBasisVec 6 4)
    rw [hneg, he5_fixed, inner_neg_left] at hinner
    have hval : inner ℝ qMinus (stdBasisVec 6 4) = -1 := by
      simp [euclidean_inner_eq_sum, qMinus]
    linarith
  exact ⟨hqPlus_ne, hqMinus_ne, hqPlus_mem, hqMinus_orth, hham, hnotneg⟩

end E6

end

end Papers.arxiv_2205_03844
