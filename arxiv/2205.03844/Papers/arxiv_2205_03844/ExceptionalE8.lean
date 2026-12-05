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
# Exceptional Affine Toda Model and Coxeter Operator: `E₈⁽¹⁾`

This module formalizes Sections 3.4 and 5.2.3 of Gerdjikov, Grahovski, and Stefanov
(`arXiv:2205.03844v1`), covering the simply-laced exceptional untwisted affine Kac--Moody
algebra `E₈⁽¹⁾` and connecting it to `TauCeti.DynkinType.E8` and `TauCeti.AffineDynkinType.E8`:

1. **Admissible roots, weights, and marks (`\label{ssec:E8-1}`, `\label{eq:e8roots}`,
   `\label{eq:eq:E8-rhf}`)**: simple roots `α₁, …, α₈` and corrected minimal root
   `α₀ = -(e₇ + e₈)` in `EuclideanSpace ℝ (Fin 8)`, `e8AdmissibleRootDatum`, fundamental weights
   `ω₁, …, ω₈`, Kac--Moody marks `(2, 3, 4, 6, 5, 4, 3, 2)`, and bipartite white/black
   partition `W_{E₈} = {α₀, α₂, α₃, α₅, α₇}` and `B_{E₈} = {α₁, α₄, α₆, α₈}`.
2. **Coxeter matrix (`\label{eq:laE8}`, `\label{eq:CE8}`, `\label{eq:PE8}`)**: `8 × 8`
   orthogonal dihedral Coxeter matrix `C_{E₈}`, `C_{E₈}^{15} = -I₈`, `C_{E₈}^{30} = I₈`,
   characteristic polynomial `P_{E₈}(z) = z^8 + z^7 - z^5 - z^4 - z^3 + z + 1`, and
   `det C_{E₈} = 1`.
3. **Upstream `TauCeti` links**: finite Cartan matrix (`e8_cartanMatrix_eq`), Coxeter number
   `h(E₈) = 30` (`e8_coxeterNumber_eq`), node bijection `e8AffineNodeEquiv`, extended marks
   (`e8_extMark_eq_tauCeti`), and affine Cartan matrix (`e8_affineCartanMatrix_eq`).

## Source correspondence

In `main.tex` (`\label{ssec:E8-1}` and `\label{eq:laE8}`--
`\label{eq:PE8}`):

* `\label{eq:e8roots}`, `\label{eq:DCox-E8}`, `\label{eq:eq:E8-rhf}`, `\label{eq:laE8}`:
  `e8SimpleRoot`, `e8MinimalRoot`, `e8Marks`, `e8AdmissibleRootDatum`, `e8FundWeight`,
  `e8_fundWeight_dual`, `e8BipartitePartition`, `e8_white_black_counts`.
* `\label{eq:CE8}`, `\label{eq:PE8}`: `e8MatA`, `matrixCE8`, `matrixCE8_eq_dihedralCoxeter`,
  `matrixCE8_orthogonal`, `matrixCE8_pow_fifteen`, `matrixCE8_pow_thirty`, `matrixCE8_charpoly`,
  `matrixCE8_det`.

## Notes

* `\label{eq:e8roots}`: `\alpha_0` copy-pastes the `E₆` expression
  `\frac{1}{2}(e_1 + e_2 + e_3 + e_4 + e_5 - e_6 - e_7 + e_8)` in place of `-(e_7 + e_8)`,
  violating both `-\alpha_0 = \sum_{k=1}^8 n_k \alpha_k` and `\omega_8 = -\alpha_0` (`L543`).
* L1243 and L1261: copy-paste `\mathbb{E}_7` and `{e_1, \dots, e_6, \varepsilon_7}` in place
  of `\mathbb{E}_8` and `{e_1, \dots, e_8}` for `C_{E_8}` (`\label{eq:CE8}`).
* `\label{eq:CE8}` (L1258): prints `\det C_{E_8} = -1`, whereas `C_{E_8}` is a product of `8`
  reflections in `\mathbb{E}_8` and satisfies `\det C_{E_8} = 1` (`matrixCE8_det`).
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix Polynomial

/-! ### `E₈⁽¹⁾` Root System, Fundamental Weights, RHF, and Coxeter Matrix -/

section E8

/-- Simple roots `α₁, …, α₈` of `E₈` in `EuclideanSpace ℝ (Fin 8)` (`\label{eq:e8roots}`). -/
noncomputable def e8SimpleRoot : Fin 8 → EuclideanSpace ℝ (Fin 8)
  | 0 => (1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
      stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)
  | 1 => stdBasisVec 8 0 + stdBasisVec 8 1
  | 2 => stdBasisVec 8 1 - stdBasisVec 8 0
  | 3 => stdBasisVec 8 2 - stdBasisVec 8 1
  | 4 => stdBasisVec 8 3 - stdBasisVec 8 2
  | 5 => stdBasisVec 8 4 - stdBasisVec 8 3
  | 6 => stdBasisVec 8 5 - stdBasisVec 8 4
  | 7 => stdBasisVec 8 6 - stdBasisVec 8 5

theorem e8SimpleRoot_def :
    e8SimpleRoot = ![(1 / 2 : ℝ) • (stdBasisVec 8 0 - stdBasisVec 8 1 - stdBasisVec 8 2 -
        stdBasisVec 8 3 - stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7),
      stdBasisVec 8 0 + stdBasisVec 8 1, stdBasisVec 8 1 - stdBasisVec 8 0,
      stdBasisVec 8 2 - stdBasisVec 8 1, stdBasisVec 8 3 - stdBasisVec 8 2,
      stdBasisVec 8 4 - stdBasisVec 8 3, stdBasisVec 8 5 - stdBasisVec 8 4,
      stdBasisVec 8 6 - stdBasisVec 8 5] := by
  ext k; fin_cases k <;> rfl

theorem e8SimpleRoot_ofLp_zero (k : Fin 8) :
    (e8SimpleRoot k).ofLp 0 = ![1 / 2, 1, -1, 0, 0, 0, 0, 0] k := by
  fin_cases k <;> simp [e8SimpleRoot]

/-- Minimal root `α₀ = -(e₇ + e₈)` of `E₈⁽¹⁾` (`\label{eq:e8roots}`, corrected from the
copy-pasted `E₆` expression so `ω₈ = e₇ + e₈ = -α₀`; see `README.md#formalization-notes`). -/
noncomputable def e8MinimalRoot : EuclideanSpace ℝ (Fin 8) :=
  -(stdBasisVec 8 6 + stdBasisVec 8 7)

theorem e8MinimalRoot_def : e8MinimalRoot = -(stdBasisVec 8 6 + stdBasisVec 8 7) := by rfl

/-- Kac--Moody marks `(2, 3, 4, 6, 5, 4, 3, 2)` of `E₈⁽¹⁾` (`\label{eq:eq:E8-rhf}`). -/
@[expose] def e8Marks : Fin 8 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 2

theorem e8Marks_eq : e8Marks = ![2, 3, 4, 6, 5, 4, 3, 2] := by
  ext k
  fin_cases k <;> rfl

/-- The admissible root datum of `E₈⁽¹⁾` (`\label{eq:e8roots}`, `\label{eq:eq:E8-rhf}`). -/
noncomputable def e8AdmissibleRootDatum : AdmissibleRootDatum 8 where
  simpleRoots := e8SimpleRoot
  minimalRoot := e8MinimalRoot
  marks := e8Marks
  marks_pos k := by fin_cases k <;> decide
  minimalRoot_eq := by
    rw [Fin.sum_univ_eight]
    ext i
    fin_cases i <;> simp [e8MinimalRoot, e8Marks, e8SimpleRoot] <;> ring

@[simp]
theorem e8AdmissibleRootDatum_simpleRoots :
    e8AdmissibleRootDatum.simpleRoots = e8SimpleRoot := by rfl

@[simp]
theorem e8AdmissibleRootDatum_minimalRoot :
    e8AdmissibleRootDatum.minimalRoot = e8MinimalRoot := by rfl

@[simp]
theorem e8AdmissibleRootDatum_marks :
    e8AdmissibleRootDatum.marks = e8Marks := by rfl

private noncomputable def e8ExtRootVec : Fin 9 → EuclideanSpace ℝ (Fin 8)
  | 0 => e8MinimalRoot
  | 1 => e8SimpleRoot 0
  | 2 => e8SimpleRoot 1
  | 3 => e8SimpleRoot 2
  | 4 => e8SimpleRoot 3
  | 5 => e8SimpleRoot 4
  | 6 => e8SimpleRoot 5
  | 7 => e8SimpleRoot 6
  | 8 => e8SimpleRoot 7

private lemma e8_extRoot_eq (j : Fin 9) :
    e8AdmissibleRootDatum.extRoot j = e8ExtRootVec j := by
  rw [AdmissibleRootDatum.extRoot_def]
  fin_cases j <;> rfl

/-- Fundamental weights `ω₁, …, ω₈` of `E₈` (`\label{ssec:E8-1}`). -/
noncomputable def e8FundWeight : Fin 8 → EuclideanSpace ℝ (Fin 8)
  | 0 => (2 : ℝ) • stdBasisVec 8 7
  | 1 => (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
      stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 + (5 : ℝ) • stdBasisVec 8 7)
  | 2 => (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 +
      stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 +
      (7 : ℝ) • stdBasisVec 8 7)
  | 3 => stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
      stdBasisVec 8 6 + (5 : ℝ) • stdBasisVec 8 7
  | 4 => stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 +
      (4 : ℝ) • stdBasisVec 8 7
  | 5 => stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 + (3 : ℝ) • stdBasisVec 8 7
  | 6 => stdBasisVec 8 5 + stdBasisVec 8 6 + (2 : ℝ) • stdBasisVec 8 7
  | 7 => stdBasisVec 8 6 + stdBasisVec 8 7

theorem e8FundWeight_def :
    e8FundWeight = ![(2 : ℝ) • stdBasisVec 8 7,
      (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
        stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 + (5 : ℝ) • stdBasisVec 8 7),
      (1 / 2 : ℝ) • (-stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 +
        stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 +
        (7 : ℝ) • stdBasisVec 8 7),
      stdBasisVec 8 2 + stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 +
        stdBasisVec 8 6 + (5 : ℝ) • stdBasisVec 8 7,
      stdBasisVec 8 3 + stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 +
        (4 : ℝ) • stdBasisVec 8 7,
      stdBasisVec 8 4 + stdBasisVec 8 5 + stdBasisVec 8 6 + (3 : ℝ) • stdBasisVec 8 7,
      stdBasisVec 8 5 + stdBasisVec 8 6 + (2 : ℝ) • stdBasisVec 8 7,
      stdBasisVec 8 6 + stdBasisVec 8 7] := by
  ext k; fin_cases k <;> rfl

theorem e8FundWeight_seven_ofLp_seven : (e8FundWeight 7).ofLp 7 = 1 := by
  simp [e8FundWeight]

/-- Fundamental weight duality `⟪ω_i, α_j⟫ = δ_{ij}` for `E₈`. -/
theorem e8_fundWeight_dual (i j : Fin 8) :
    inner ℝ (e8FundWeight i) (e8SimpleRoot j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8FundWeight, e8SimpleRoot] <;>
    norm_num

/-- Bipartite white/black partition of `E₈⁽¹⁾`: `W_{E₈} = {α₀, α₂, α₃, α₅, α₇}` and
`B_{E₈} = {α₁, α₄, α₆, α₈}` (`\label{eq:DCox-E8}`, `\label{eq:laE8}`). -/
noncomputable def e8BipartitePartition : BipartiteRootPartition e8AdmissibleRootDatum where
  isWhite j := j = 0 || j = 2 || j = 3 || j = 5 || j = 7
  extRoot_ne_zero j := by
    rw [e8_extRoot_eq]
    intro h0
    have hinner : inner ℝ (e8ExtRootVec j) (e8ExtRootVec j) = 0 := by simp [h0]
    fin_cases j
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8MinimalRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
      norm_num at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
    · simp [Fin.sum_univ_eight, e8ExtRootVec, e8SimpleRoot] at hinner
  white_orthogonal i j hi hj hij := by
    rw [e8_extRoot_eq, e8_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8ExtRootVec,
        e8MinimalRoot, e8SimpleRoot] at hi hj hij ⊢
  black_orthogonal i j hi hj hij := by
    rw [e8_extRoot_eq, e8_extRoot_eq]
    fin_cases i <;> fin_cases j <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8ExtRootVec,
        e8SimpleRoot] at hi hj hij ⊢

/-- White and black root counts of `E₈⁽¹⁾` are `5` and `4`, so the dual RHF is inequivalent. -/
theorem e8_white_black_counts :
    e8BipartitePartition.whiteCount = 5 ∧ e8BipartitePartition.blackCount = 4 := by
  rw [BipartiteRootPartition.whiteCount_def, BipartiteRootPartition.blackCount_def]
  simp only [Nat.reduceAdd, e8BipartitePartition, Fin.isValue, Bool.or_eq_true,
    decide_eq_true_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  decide

@[simp]
theorem e8BipartitePartition_isWhite_eq (j : Fin 9) :
    e8BipartitePartition.isWhite j = (j = 0 || j = 2 || j = 3 || j = 5 || j = 7) := by rfl

/-- Integer matrix `4 C_{E₈}`. -/
@[expose] def e8MatA : Matrix (Fin 8) (Fin 8) ℤ :=
  intMat #[#[-3, -1, 1, 1, 1, 1, 1, -1],
    #[-1, 1, -1, 3, -1, -1, -1, 1],
    #[-1, -3, -1, -1, -1, -1, -1, 1],
    #[-1, 1, -1, -1, -1, 3, -1, 1],
    #[-1, 1, 3, -1, -1, -1, -1, 1],
    #[-1, 1, -1, -1, -1, -1, 3, 1],
    #[-1, 1, -1, -1, 3, -1, -1, 1],
    #[1, -1, 1, 1, 1, 1, 1, 3]]

/-- The `8 × 8` orthogonal Coxeter matrix `C_{E₈}` (`\label{eq:CE8}`). -/
noncomputable def matrixCE8 : Matrix (Fin 8) (Fin 8) ℝ :=
  toRealMat (1 / 4 : ℝ) (0 : ℝ) e8MatA 0

theorem matrixCE8_def : matrixCE8 = toRealMat (1 / 4 : ℝ) (0 : ℝ) e8MatA 0 := by rfl

/-- Dihedral Coxeter operator `S₂ ∘ S₁` (`S₁ = S_{α₂} ∘ S_{α₃} ∘ S_{α₅} ∘ S_{α₇}`,
`S₂ = S_{α₁} ∘ S_{α₄} ∘ S_{α₆} ∘ S_{α₈}`) in the standard orthonormal basis of `𝔼₈` equals
`matrixCE8` (`\label{eq:CE8}`). -/
theorem matrixCE8_eq_dihedralCoxeter (i j : Fin 8) :
    let S₁ := (Submodule.reflection (ℝ ∙ e8SimpleRoot 1)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e8SimpleRoot 2)ᗮ).toLinearMap.comp
        ((Submodule.reflection (ℝ ∙ e8SimpleRoot 4)ᗮ).toLinearMap.comp
          (Submodule.reflection (ℝ ∙ e8SimpleRoot 6)ᗮ).toLinearMap))
    let S₂ := (Submodule.reflection (ℝ ∙ e8SimpleRoot 0)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ e8SimpleRoot 3)ᗮ).toLinearMap.comp
        ((Submodule.reflection (ℝ ∙ e8SimpleRoot 5)ᗮ).toLinearMap.comp
          (Submodule.reflection (ℝ ∙ e8SimpleRoot 7)ᗮ).toLinearMap))
    inner ℝ (stdBasisVec 8 i) ((S₂.comp S₁) (stdBasisVec 8 j)) = matrixCE8 i j := by
  intro S₁ S₂
  have hn : ∀ k : Fin 8, inner ℝ (e8SimpleRoot k) (e8SimpleRoot k) = 2 := fun k ↦ by
    fin_cases k <;>
      simp [Fin.sum_univ_eight, e8SimpleRoot] <;> norm_num
  have h12 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 2) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h14 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h16 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h24 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 4) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h26 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h46 : inner ℝ (e8SimpleRoot 4) (e8SimpleRoot 6) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h03 : inner ℝ (e8SimpleRoot 0) (e8SimpleRoot 3) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h05 : inner ℝ (e8SimpleRoot 0) (e8SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h07 : inner ℝ (e8SimpleRoot 0) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h35 : inner ℝ (e8SimpleRoot 3) (e8SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h37 : inner ℝ (e8SimpleRoot 3) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have h57 : inner ℝ (e8SimpleRoot 5) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hS1 : ∀ v, S₁ v = v - inner ℝ v (e8SimpleRoot 1) • e8SimpleRoot 1 -
      inner ℝ v (e8SimpleRoot 2) • e8SimpleRoot 2 -
      inner ℝ v (e8SimpleRoot 4) • e8SimpleRoot 4 -
      inner ℝ v (e8SimpleRoot 6) • e8SimpleRoot 6 :=
    fun v ↦ refl_orth₄ (hn 1) (hn 2) (hn 4) (hn 6) h12 h14 h16 h24 h26 h46
  have hS2 : ∀ v, S₂ v = v - inner ℝ v (e8SimpleRoot 0) • e8SimpleRoot 0 -
      inner ℝ v (e8SimpleRoot 3) • e8SimpleRoot 3 -
      inner ℝ v (e8SimpleRoot 5) • e8SimpleRoot 5 -
      inner ℝ v (e8SimpleRoot 7) • e8SimpleRoot 7 :=
    fun v ↦ refl_orth₄ (hn 0) (hn 3) (hn 5) (hn 7) h03 h05 h07 h35 h37 h57
  have hs0 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 0) =
      if k = 0 ∨ k = 7 then 1 / 2 else -(1 / 2) := by
    intro k
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs1 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 1) =
      if k = 0 ∨ k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs2 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 2) =
      if k = 0 then -1 else if k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs3 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 3) =
      if k = 1 then -1 else if k = 2 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs4 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 4) =
      if k = 2 then -1 else if k = 3 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs5 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 5) =
      if k = 3 then -1 else if k = 4 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs6 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 6) =
      if k = 4 then -1 else if k = 5 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hs7 : ∀ k : Fin 8, inner ℝ (stdBasisVec 8 k) (e8SimpleRoot 7) =
      if k = 5 then -1 else if k = 6 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [euclidean_inner_eq_sum, e8SimpleRoot]
  have hi10 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi13 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi15 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi17 : inner ℝ (e8SimpleRoot 1) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi20 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 0) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]; norm_num
  have hi23 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi25 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 5) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi27 : inner ℝ (e8SimpleRoot 2) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi40 : inner ℝ (e8SimpleRoot 4) (e8SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi43 : inner ℝ (e8SimpleRoot 4) (e8SimpleRoot 3) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi45 : inner ℝ (e8SimpleRoot 4) (e8SimpleRoot 5) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi47 : inner ℝ (e8SimpleRoot 4) (e8SimpleRoot 7) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi60 : inner ℝ (e8SimpleRoot 6) (e8SimpleRoot 0) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi63 : inner ℝ (e8SimpleRoot 6) (e8SimpleRoot 3) = 0 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi65 : inner ℝ (e8SimpleRoot 6) (e8SimpleRoot 5) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  have hi67 : inner ℝ (e8SimpleRoot 6) (e8SimpleRoot 7) = -1 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot]
  simp only [LinearMap.comp_apply, hS2, hS1, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hi10, hi13, hi15, hi17,
    hi20, hi23, hi25, hi27, hi40, hi43, hi45, hi47, hi60, hi63, hi65, hi67,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    inner_stdBasisVec, matrixCE8, toRealMat_apply, e8MatA, intMat_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `C_{E₈}` is orthogonal (`C_{E₈} C_{E₈}ᵀ = I₈`). -/
theorem matrixCE8_orthogonal : matrixCE8 * matrixCE8ᵀ = 1 := by
  have hz : (0 : ℝ) * 0 = ((0 : ℤ) : ℝ) := by norm_num
  rw [matrixCE8, toRealMat_transpose, toRealMat_mul hz]
  refine toRealMat_eq_one (m := 16) (by norm_num) (by decide) (by decide)

/-- `C_{E₈}^{15} = -I₈` (`\label{eq:CE8}`, `h(E₈) = 30`). -/
theorem matrixCE8_pow_fifteen : matrixCE8 ^ 15 = -1 := by
  have hz : (0 : ℝ) * 0 = ((0 : ℤ) : ℝ) := by norm_num
  let m3 : Matrix (Fin 8) (Fin 8) ℤ := intMat #[
    #[1, -1, 1, 3, 1, -1, 1, -1], #[-1, 1, -1, 1, -1, 1, 3, 1],
    #[-3, -1, 1, -1, 1, -1, 1, -1], #[-1, 1, -1, 1, 3, 1, -1, 1],
    #[1, -1, 1, -1, 1, 3, 1, -1], #[-1, 1, 3, 1, -1, 1, -1, 1],
    #[-1, -3, -1, 1, -1, 1, -1, 1], #[1, -1, 1, -1, 1, -1, 1, 3]]
  let m5 : Matrix (Fin 8) (Fin 8) ℤ := intMat #[
    #[2, 0, 0, 0, -2, -2, 2, 0], #[0, 2, 2, 2, 0, 0, 0, 2],
    #[0, -2, 2, 2, 0, 0, 0, -2], #[0, -2, -2, 2, 0, 0, 0, 2],
    #[2, 0, 0, 0, 2, -2, -2, 0], #[2, 0, 0, 0, 2, 2, 2, 0],
    #[-2, 0, 0, 0, 2, -2, 2, 0], #[0, -2, 2, -2, 0, 0, 0, 2]]
  have h3eq : matrixCE8 ^ 3 = (matrixCE8 * matrixCE8) * matrixCE8 := by
    simp only [pow_succ, pow_zero, one_mul]
  have h3 : matrixCE8 ^ 3 = toRealMat (1 / 4 : ℝ) (0 : ℝ) m3 0 := by
    rw [h3eq, matrixCE8, toRealMat_mul hz, toRealMat_mul hz]
    exact toRealMat_eq_of_div (m := 16) (by norm_num) (by decide) (by decide)
  have h5eq : matrixCE8 ^ 5 = matrixCE8 ^ 3 * (matrixCE8 * matrixCE8) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h5 : matrixCE8 ^ 5 = toRealMat (1 / 4 : ℝ) (0 : ℝ) m5 0 := by
    rw [h5eq, h3, matrixCE8, toRealMat_mul hz, toRealMat_mul hz]
    exact toRealMat_eq_of_div (m := 16) (by norm_num) (by decide) (by decide)
  have h15eq : matrixCE8 ^ 15 = (matrixCE8 ^ 5 * matrixCE8 ^ 5) * matrixCE8 ^ 5 := by
    simp only [← pow_add]
  rw [h15eq, h5, toRealMat_mul hz, toRealMat_mul hz]
  exact toRealMat_eq_neg_one (m := 64) (by norm_num) (by decide) (by decide)

/-- `C_{E₈}^{30} = I₈` (`h(E₈) = 30`). -/
theorem matrixCE8_pow_thirty : matrixCE8 ^ 30 = 1 := by
  have h30 : matrixCE8 ^ 30 = matrixCE8 ^ 15 * matrixCE8 ^ 15 := by rw [← pow_add]
  rw [h30, matrixCE8_pow_fifteen, neg_mul_neg, one_mul]

/-- Characteristic polynomial of `C_{E₈}`:
`P_{E₈}(z) = z^8 + z^7 - z^5 - z^4 - z^3 + z + 1` (`\label{eq:PE8}`). -/
theorem matrixCE8_charpoly :
    matrixCE8.charpoly = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  have hz : (0 : ℝ) * 0 = ((0 : ℤ) : ℝ) := by norm_num
  let B8A : Matrix (Fin 8) (Fin 8) ℤ := intMat #[
    #[4, -3, 1, 1, -2, 2, -1, 0], #[0, -1, 1, -1, 0, 0, -1, 2],
    #[0, -1, 3, -3, 2, 0, -1, 2], #[0, -1, 1, -1, 0, 0, 1, -2],
    #[0, -1, 1, 1, -2, 2, -1, 0], #[0, -1, 1, -1, 0, 2, -3, 2],
    #[0, -1, 1, -1, 2, -2, 1, 0], #[0, 1, -1, 1, 0, 0, 1, 0]]
  let BiA : Matrix (Fin 8) (Fin 8) ℤ := intMat #[
    #[1, -1, 1, -1, -1, -1, -1, -1], #[0, -2, 2, -2, 0, -2, -2, -2],
    #[0, -2, 2, -2, 2, -2, 0, -2], #[0, -2, 0, -2, 2, 0, 2, 0],
    #[0, -2, 0, 0, 0, 2, 2, 2], #[0, 0, 0, 2, 0, 2, 0, 4],
    #[0, 2, 0, 2, 0, 0, 0, 4], #[0, 2, 0, 0, 0, 0, 0, 2]]
  let c8Z : Fin 8 → ℤ := ![1, 1, 0, -1, -1, -1, 0, 1]
  let B8 := toRealMat (1 / 4 : ℝ) (0 : ℝ) B8A 0
  let B8inv := toRealMat (1 : ℝ) (0 : ℝ) BiA 0
  let c8 : Fin 8 → ℝ := fun i ↦ (c8Z i : ℝ)
  have hB : B8 * B8inv = 1 := by
    rw [show B8 = toRealMat (1 / 4 : ℝ) (0 : ℝ) B8A 0 by rfl,
      show B8inv = toRealMat (1 : ℝ) (0 : ℝ) BiA 0 by rfl, toRealMat_mul hz]
    exact toRealMat_eq_one (m := 4) (by norm_num) (by decide) (by decide)
  have hMB : matrixCE8 * B8 = B8 * companionMat c8 := by
    rw [matrixCE8, show B8 = toRealMat (1 / 4 : ℝ) (0 : ℝ) B8A 0 by rfl,
      show c8 = fun i ↦ (c8Z i : ℝ) by rfl, companionMat_eq_toRealMat (0 : ℝ) c8Z,
      toRealMat_mul hz, toRealMat_mul hz]
    exact toRealMat_eq_of_div (m := 4) (by norm_num) (by decide) (by decide)
  rw [charpoly_eq_companionMat matrixCE8 B8 B8inv c8 hB hMB]
  repeat rw [companionMat_succ]
  rw [companionMat_zero]
  simp only [c8, c8Z]
  norm_num
  ring

/-- `det C_{E₈} = 1` (corrected from `\label{eq:CE8}`, which prints `-1`; see
`README.md#formalization-notes`). -/
theorem matrixCE8_det : matrixCE8.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, matrixCE8_charpoly]
  simp
  norm_num

/-! ### Links to Upstream `TauCeti` `E₈` Types -/

/-- The inner-product matrix of the simple roots `e8SimpleRoot` equals
`TauCeti.DynkinType.E8.cartanMatrix` (`\label{eq:e8roots}`). -/
theorem e8_cartanMatrix_eq (i j : Fin 8) :
    inner ℝ (e8SimpleRoot i) (e8SimpleRoot j) =
      (TauCeti.DynkinType.E8.cartanMatrix i j : ℝ) := by
  rw [TauCeti.DynkinType.cartanMatrix_E8, CartanMatrix.E_eight_eq]
  fin_cases i <;> fin_cases j <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8SimpleRoot] <;>
    norm_num

/-- The Coxeter number `h(E₈) = 30` agrees with both `TauCeti.DynkinType.E8.coxeterNumber` and
`TauCeti.AffineDynkinType.E8.coxeterNumber` (`\label{ssec:E8-1}`). -/
theorem e8_coxeterNumber_eq :
    TauCeti.DynkinType.E8.coxeterNumber = 30 ∧
      TauCeti.AffineDynkinType.E8.coxeterNumber = 30 := by
  exact ⟨TauCeti.DynkinType.coxeterNumber_E8, TauCeti.AffineDynkinType.coxeterNumber_E8⟩

/-- Bijection between the paper's `E₈⁽¹⁾` node order `(α₀, α₁, …, α₈)` and
`TauCeti.AffineDynkinType.E8`. -/
def e8AffineNodeEquiv : Fin 9 ≃ Fin TauCeti.AffineDynkinType.E8.nodes where
  toFun := ![8, 3, 1, 2, 0, 4, 5, 6, 7]
  invFun := ![4, 2, 3, 1, 5, 6, 7, 8, 0]
  left_inv j := by fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `e8AffineNodeEquiv`. -/
theorem e8AffineNodeEquiv_apply (j : Fin 9) :
    e8AffineNodeEquiv j = ![8, 3, 1, 2, 0, 4, 5, 6, 7] j := by rfl

/-- Evaluation of `e8AffineNodeEquiv.symm`. -/
theorem e8AffineNodeEquiv_symm_apply (i : Fin TauCeti.AffineDynkinType.E8.nodes) :
    e8AffineNodeEquiv.symm i = ![4, 2, 3, 1, 5, 6, 7, 8, 0] i := by rfl

/-- Under `e8AffineNodeEquiv`, the extended Kac--Moody marks of `e8AdmissibleRootDatum` match
`TauCeti.AffineDynkinType.E8.marks` (`\label{eq:eq:E8-rhf}`). -/
theorem e8_extMark_eq_tauCeti (j : Fin 9) :
    (e8AdmissibleRootDatum.extMark j : ℤ) =
      TauCeti.AffineDynkinType.E8.marks (e8AffineNodeEquiv j) := by
  rw [TauCeti.AffineDynkinType.marks_E8, e8AffineNodeEquiv_apply]
  induction j using Fin.cases with
  | zero =>
    rw [AdmissibleRootDatum.extMark_zero]
    rfl
  | succ k =>
    rw [AdmissibleRootDatum.extMark_succ]
    change (e8Marks k : ℤ) = _
    rw [e8Marks_eq]
    fin_cases k <;> rfl

/-- Under `e8AffineNodeEquiv`, the inner-product matrix of the extended admissible roots
`e8AdmissibleRootDatum.extRoot` matches `TauCeti.AffineDynkinType.E8.cartanMatrix`
(`\label{eq:e8roots}`). -/
theorem e8_affineCartanMatrix_eq (i j : Fin 9) :
    inner ℝ (e8AdmissibleRootDatum.extRoot i) (e8AdmissibleRootDatum.extRoot j) =
      (TauCeti.AffineDynkinType.E8.cartanMatrix
        (e8AffineNodeEquiv i) (e8AffineNodeEquiv j) : ℝ) := by
  have hmin_self : inner ℝ e8MinimalRoot e8MinimalRoot = 2 := by
    simp [Fin.sum_univ_eight, e8MinimalRoot]
    norm_num
  have hmin_simple : ∀ k : Fin 8,
      inner ℝ e8MinimalRoot (e8SimpleRoot k) = if k = 7 then -1 else 0 := by
    intro k
    fin_cases k <;>
      simp [euclidean_inner_eq_sum, Fin.sum_univ_eight, e8MinimalRoot, e8SimpleRoot]
  have h00 : TauCeti.AffineDynkinType.E8.cartanMatrix
      (e8AffineNodeEquiv 0) (e8AffineNodeEquiv 0) = 2 := by
    rw [TauCeti.AffineDynkinType.cartanMatrix_E8_eq_submatrix_cartanMatrix_E,
      e8AffineNodeEquiv_apply]
    decide
  have hrow0 : ∀ b : Fin 8, TauCeti.AffineDynkinType.E8.cartanMatrix
      (e8AffineNodeEquiv 0) (e8AffineNodeEquiv b.succ) = if b = 7 then -1 else 0 := by
    intro b
    rw [TauCeti.AffineDynkinType.cartanMatrix_E8_eq_submatrix_cartanMatrix_E,
      e8AffineNodeEquiv_apply, e8AffineNodeEquiv_apply]
    fin_cases b <;> decide
  have hsub : ∀ a b : Fin 8, TauCeti.AffineDynkinType.E8.cartanMatrix
      (e8AffineNodeEquiv a.succ) (e8AffineNodeEquiv b.succ) =
        TauCeti.DynkinType.E8.cartanMatrix a b := by
    intro a b
    rw [TauCeti.AffineDynkinType.cartanMatrix_E8_eq_submatrix_cartanMatrix_E,
      TauCeti.DynkinType.cartanMatrix_E8, e8AffineNodeEquiv_apply, e8AffineNodeEquiv_apply]
    fin_cases a <;> fin_cases b <;> decide
  rw [AdmissibleRootDatum.extRoot_def]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, e8AdmissibleRootDatum]
      rw [hmin_self, h00]
      norm_num
    | succ b =>
      simp only [Fin.cases_zero, Fin.cases_succ, e8AdmissibleRootDatum, hmin_simple, hrow0]
      split_ifs <;> norm_num
  | succ a =>
    induction j using Fin.cases with
    | zero =>
      have hsymm : TauCeti.AffineDynkinType.E8.cartanMatrix
          (e8AffineNodeEquiv a.succ) (e8AffineNodeEquiv 0) =
          TauCeti.AffineDynkinType.E8.cartanMatrix
            (e8AffineNodeEquiv 0) (e8AffineNodeEquiv a.succ) :=
        (TauCeti.AffineDynkinType.isSymm_cartanMatrix _).apply _ _
      simp only [Fin.cases_zero, Fin.cases_succ, e8AdmissibleRootDatum]
      rw [real_inner_comm, hmin_simple a, hsymm, hrow0 a]
      split_ifs <;> norm_num
    | succ b =>
      simp only [Fin.cases_succ, e8AdmissibleRootDatum]
      rw [e8_cartanMatrix_eq a b, hsub a b]

end E8

end Papers.arxiv_2205_03844
