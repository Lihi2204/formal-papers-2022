module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2210_09125.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrete Dirichlet Energy, Schur Complement Reduction, and SDMCE Existence

Variational energy models, Schur complement reduction, discrete maximum principle, compactness and
global existence theory, and a 5-vertex unit-disk triangulation witness from Sections 2, 2.1, 3,
3.1, and 5 of Zhong-Heng Tan and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy
for Disk Conformal Parameterization* (`arXiv:2210.09125v1`).

## Main declarations

* **Energies & comparisons**: `Papers.arxiv_2210_09125.dirichletEnergy`,
  `Papers.arxiv_2210_09125.discreteConformalEnergy`,
  `Papers.arxiv_2210_09125.ccemConformalEnergy`,
  `Papers.arxiv_2210_09125.areaDeviation`, `Papers.arxiv_2210_09125.areaPenalty`,
  `Papers.arxiv_2210_09125.diskAreaDeviation`, `Papers.arxiv_2210_09125.sdmceObj`,
  `Papers.arxiv_2210_09125.sdmceEstAreaObj`,
  `Papers.arxiv_2210_09125.ccemConformalEnergy_const_eq_zero`,
  `Papers.arxiv_2210_09125.degeneration_const_map`,
  `Papers.arxiv_2210_09125.sdmceObj_le_sdmceEstAreaObj`,
  `Papers.arxiv_2210_09125.sdmceObj_minimizer_chain`,
  `Papers.arxiv_2210_09125.sInf_sdmceObj_le_sInf_sdmceEstAreaObj`,
  `Papers.arxiv_2210_09125.sdmceObj_lt_const_unit_circle`.
* **Schur reduction & maximum principle**: `Papers.arxiv_2210_09125.harmonicExt`,
  `Papers.arxiv_2210_09125.schurMat`,
  `Papers.arxiv_2210_09125.frobInner_fromBlocks_mul_fromRows`,
  `Papers.arxiv_2210_09125.dirichletEnergy_fromBlocks_harmonicExt`,
  `Papers.arxiv_2210_09125.frobInner_fromBlocks_eq_schur_add`,
  `Papers.arxiv_2210_09125.dirichletEnergy_harmonicExt_le`,
  `Papers.arxiv_2210_09125.dirichletEnergy_harmonicExt_eq_iff`,
  `Papers.arxiv_2210_09125.schurMat_transpose`, `Papers.arxiv_2210_09125.posSemidef_schurMat`,
  `Papers.arxiv_2210_09125.schurMat_mulVec_one`,
  `Papers.arxiv_2210_09125.const_vecMul_schurMat`,
  `Papers.arxiv_2210_09125.schurMat_mul_eq_explicit`,
  `Papers.arxiv_2210_09125.schurMat_mul_eq_implicit`,
  `Papers.arxiv_2210_09125.harmonicExt_weights_nonneg_and_sum_one`,
  `Papers.arxiv_2210_09125.norm_harmonicExt_le_one`,
  `Papers.arxiv_2210_09125.norm_harmonicExt_lt_one`.
* **Existence & 5-vertex witness**: `Papers.arxiv_2210_09125.reducedSdmceObj`,
  `Papers.arxiv_2210_09125.fullDiskSdmceObj`,
  `Papers.arxiv_2210_09125.isMinOn_fullDiskSdmceObj_iff`,
  `Papers.arxiv_2210_09125.isLocalMinOn_fullDiskSdmceObj_iff`,
  `Papers.arxiv_2210_09125.isCompact_setOf_isUnitBoundary`,
  `Papers.arxiv_2210_09125.exists_minimizer_reducedSdmceObj`,
  `Papers.arxiv_2210_09125.exists_minimizer_fullDiskSdmceObj`,
  `Papers.arxiv_2210_09125.wheel4Laplacian`,
  `Papers.arxiv_2210_09125.wheel4Laplacian_posSemidef`,
  `Papers.arxiv_2210_09125.wheel4SchurMat_eq`,
  `Papers.arxiv_2210_09125.wheel4_harmonicExt_square_eq_zero`,
  `Papers.arxiv_2210_09125.wheel4_square_energy_and_area`,
  `Papers.arxiv_2210_09125.wheel4_square_dominates_collapsed`,
  `Papers.arxiv_2210_09125.sdmceEstAreaObj_unbound_arg_counterexample`.

## Source correspondence

* `SMDCE_R.tex` (`arXiv:2210.09125v1`):
  - Section 2 (, lines 111–122) & Section 5
    (, lines 750–758): `dirichletEnergy`, `discreteConformalEnergy`.
  - Section 2.1 (, ,
    lines 141–162): `areaDeviation`, `areaPenalty`, `sdmceObj`, `sdmceEstAreaObj`,
    `sdmceObj_le_sdmceEstAreaObj`, `sdmceObj_minimizer_chain`,
    `sInf_sdmceObj_le_sInf_sdmceEstAreaObj`, `sdmceObj_lt_const_unit_circle`,
    `sdmceEstAreaObj_unbound_arg_counterexample`.
  - Section 3 (, , lines 221–230): `ccemConformalEnergy`,
    `ccemConformalEnergy_const_eq_zero`, `degeneration_const_map`.
  - Section 3.1 (, , ,
    lines 253–313): `diskAreaDeviation`, `harmonicExt`, `schurMat`,
    `frobInner_fromBlocks_mul_fromRows`, `dirichletEnergy_fromBlocks_harmonicExt`,
    `frobInner_fromBlocks_eq_schur_add`, `dirichletEnergy_harmonicExt_le`, `schurMat_transpose`,
    `posSemidef_schurMat`, `schurMat_mulVec_one`, `const_vecMul_schurMat`,
    `schurMat_mul_eq_explicit`, `schurMat_mul_eq_implicit`, `norm_harmonicExt_le_one`,
    `norm_harmonicExt_lt_one`, `reducedSdmceObj`, `fullDiskSdmceObj`,
    `isMinOn_fullDiskSdmceObj_iff`, `isLocalMinOn_fullDiskSdmceObj_iff`,
    `exists_minimizer_reducedSdmceObj`, `exists_minimizer_fullDiskSdmceObj`.

## Formalization Notes

* In `SMDCE_R.tex` (`arXiv:2210.09125v1`), Section 2.1, line 160, the upper bound writes
  `+\mu \varepsilon_A(f)` with an unbound `f` rather than `+\mu \varepsilon_A(f^*)` at the
  minimizer $F^* = f^*$; `sdmceEstAreaObj_unbound_arg_counterexample` constructs a concrete
  counterexample on `wheel4Laplacian` at `μ = 2`, while `sdmceObj_minimizer_chain` and
  `sInf_sdmceEstAreaObj_le_of_mem` establish the sharp comparison chain with the penalty
  evaluated at `Fstar`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2210_09125

/-! ### Section 1: Discrete Dirichlet, Conformal, CCEM, and Penalized SDMCE Energies -/

section EnergyModels

variable {V : Type*} [Fintype V]

/-- Columnwise quadratic-form decomposition of `frobInner (A * X) X`. -/
theorem frobInner_mul_self_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (X : Matrix m n ℝ) :
    frobInner (A * X) X = ∑ j : n, (fun i ↦ X i j) ⬝ᵥ (A *ᵥ fun i ↦ X i j) := by
  rw [frobInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nonnegativity of `frobInner (A * X) X` for a positive semidefinite matrix `A`. -/
theorem frobInner_posSemidef_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (X : Matrix m n ℝ) : 0 ≤ frobInner (A * X) X := by
  rw [frobInner_mul_self_eq_sum_col]
  exact Finset.sum_nonneg fun j _ ↦ by simpa using hA.dotProduct_mulVec_nonneg (fun i ↦ X i j)

/-- Positive definiteness of `frobInner (A * X) X` for a positive definite matrix `A`. -/
@[simp, grind =]
theorem frobInner_posDef_mul_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (X : Matrix m n ℝ) : frobInner (A * X) X = 0 ↔ X = 0 := by
  constructor
  · intro h; rw [frobInner_mul_self_eq_sum_col] at h
    have hcol : ∀ j ∈ (Finset.univ : Finset n), (fun i ↦ X i j) ⬝ᵥ (A *ᵥ fun i ↦ X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ X i j)).mp h
    ext i j
    have hzero : (fun k ↦ X k j) = 0 := by
      by_contra hne
      have hpos := hA.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos; exact hpos.ne' (hcol j (Finset.mem_univ j))
    exact congr_fun hzero i
  · rintro rfl; rw [Matrix.mul_zero, frobInner_zero_left]

/-- Discrete Dirichlet energy $\mathcal{E}_D^d(f) = \frac{1}{2}\langle LF, F \rangle$. -/
noncomputable def dirichletEnergy (L : Matrix V V ℝ) (F : Matrix V (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobInner (L * F) F

/-- Definitional expansion of `dirichletEnergy`. -/
theorem dirichletEnergy_def (L : Matrix V V ℝ) (F : Matrix V (Fin 2) ℝ) :
    dirichletEnergy L F = (1 / 2 : ℝ) * frobInner (L * F) F := rfl

/-- Continuity of `dirichletEnergy L` in `F`. -/
@[continuity, fun_prop]
theorem continuous_dirichletEnergy (L : Matrix V V ℝ) : Continuous (dirichletEnergy L) := by
  rw [show dirichletEnergy L = fun F ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, (L * F) i j * F i j from
    funext fun F ↦ by rw [dirichletEnergy_def, frobInner_def]]
  refine Continuous.const_mul
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_) _
  exact ((continuous_const.matrix_mul continuous_id).matrix_elem i j).mul
    (continuous_id.matrix_elem i j)

/-- Nonnegativity of `dirichletEnergy L F` when `L.PosSemidef`. -/
theorem dirichletEnergy_nonneg {L : Matrix V V ℝ} (hL : L.PosSemidef) (F : Matrix V (Fin 2) ℝ) :
    0 ≤ dirichletEnergy L F := by
  rw [dirichletEnergy_def]
  exact mul_nonneg (by norm_num) (frobInner_posSemidef_mul_self_nonneg hL F)

private lemma mul_const_matrix_eq_zero_of_mulVec_one {m n : Type*} [Fintype m]
    {L : Matrix m m ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0) (c : n → ℝ) :
    L * Matrix.of (fun (_ : m) j ↦ c j) = 0 := by
  ext i j
  have hi : ∑ k : m, L i k = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hL i
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, ← Finset.sum_mul, hi, zero_mul]

/-- Vanishing of `dirichletEnergy L` on constant coordinate matrices when `L *ᵥ 1 = 0`. -/
@[simp]
theorem dirichletEnergy_const {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0) (c : Fin 2 → ℝ) :
    dirichletEnergy L (Matrix.of fun (_ : V) j ↦ c j) = 0 := by
  rw [dirichletEnergy_def, mul_const_matrix_eq_zero_of_mulVec_one hL c, frobInner_zero_left,
    mul_zero]

/-- Invariance of `dirichletEnergy L` under negating the second ($y$) coordinate column. -/
theorem dirichletEnergy_neg_y (L : Matrix V V ℝ) (F : Matrix V (Fin 2) ℝ) :
    dirichletEnergy L (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) =
      dirichletEnergy L F := by
  rw [dirichletEnergy_def, dirichletEnergy_def, frobInner_mul_self_eq_sum_col,
    frobInner_mul_self_eq_sum_col]
  congr 1; rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hx : (fun i ↦ (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) i 0) =
      fun i ↦ F i 0 := by ext i; simp
  have hy : (fun i ↦ (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) i 1) =
      -(fun i ↦ F i 1) := by ext i; simp
  rw [hx, hy, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Translation invariance of `dirichletEnergy L` when `Lᵀ = L` and `L *ᵥ (fun _ ↦ 1) = 0`. -/
theorem dirichletEnergy_add_const {L : Matrix V V ℝ} (hLsymm : Lᵀ = L)
    (hLrow : L *ᵥ (fun _ ↦ 1) = 0) (F : Matrix V (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    dirichletEnergy L (F + Matrix.of fun _ j ↦ c j) = dirichletEnergy L F := by
  have hLC := mul_const_matrix_eq_zero_of_mulVec_one hLrow c
  have hcross : frobInner (L * F) (Matrix.of fun (_ : V) j ↦ c j) = 0 := by
    rw [frobInner_mul_left, hLsymm, hLC, frobInner_zero_right]
  rw [dirichletEnergy_def, dirichletEnergy_def, Matrix.mul_add, hLC, add_zero, frobInner_add_right,
    hcross, add_zero]

/-- Discrete conformal energy $\mathcal{E}_C^d(f) = \mathcal{E}_D^d(f) - \mathcal{A}^*$. -/
noncomputable def discreteConformalEnergy (L : Matrix V V ℝ) (Astar : ℝ)
    (F : Matrix V (Fin 2) ℝ) : ℝ := dirichletEnergy L F - Astar

/-- Definitional expansion of `discreteConformalEnergy`. -/
theorem discreteConformalEnergy_def (L : Matrix V V ℝ) (Astar : ℝ) (F : Matrix V (Fin 2) ℝ) :
    discreteConformalEnergy L Astar F = dirichletEnergy L F - Astar := rfl

/-- Constant maps achieve discrete conformal energy `-Astar` when `L *ᵥ (fun _ ↦ 1) = 0`. -/
@[simp]
theorem discreteConformalEnergy_const {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0)
    (Astar : ℝ) (c : Fin 2 → ℝ) :
    discreteConformalEnergy L Astar (Matrix.of fun (_ : V) j ↦ c j) = -Astar := by
  rw [discreteConformalEnergy_def, dirichletEnergy_const hL c, zero_sub]

/-- Invariance of `discreteConformalEnergy` under negating the $y$-coordinate column. -/
theorem discreteConformalEnergy_neg_y (L : Matrix V V ℝ) (Astar : ℝ) (F : Matrix V (Fin 2) ℝ) :
    discreteConformalEnergy L Astar
        (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) =
      discreteConformalEnergy L Astar F := by
  rw [discreteConformalEnergy_def, discreteConformalEnergy_def, dirichletEnergy_neg_y]

/-- Translation invariance of `discreteConformalEnergy` when `Lᵀ = L` and `L *ᵥ 1 = 0`. -/
theorem discreteConformalEnergy_add_const {L : Matrix V V ℝ} (hLsymm : Lᵀ = L)
    (hLrow : L *ᵥ (fun _ ↦ 1) = 0) (Astar : ℝ) (F : Matrix V (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    discreteConformalEnergy L Astar (F + Matrix.of fun _ j ↦ c j) =
      discreteConformalEnergy L Astar F := by
  rw [discreteConformalEnergy_def, discreteConformalEnergy_def,
    dirichletEnergy_add_const hLsymm hLrow]

/-- CCEM conformal energy
$\widetilde{\mathcal{E}}_C^d(f) = \frac{1}{2}\langle LF, F \rangle - A(F)$. -/
noncomputable def ccemConformalEnergy (L : Matrix V V ℝ) (A : Matrix V (Fin 2) ℝ → ℝ)
    (F : Matrix V (Fin 2) ℝ) : ℝ := dirichletEnergy L F - A F

/-- Definitional expansion of `ccemConformalEnergy`. -/
theorem ccemConformalEnergy_def (L : Matrix V V ℝ) (A : Matrix V (Fin 2) ℝ → ℝ)
    (F : Matrix V (Fin 2) ℝ) : ccemConformalEnergy L A F = dirichletEnergy L F - A F := rfl

/-- Area deviation $\mathcal{A}^* - A$. -/
def areaDeviation (Astar A : ℝ) : ℝ := Astar - A

/-- Definitional expansion of `areaDeviation`. -/
theorem areaDeviation_def (Astar A : ℝ) : areaDeviation Astar A = Astar - A := rfl

/-- Quadratic area deviation penalty $\varepsilon_A = \frac{1}{2}(\mathcal{A}^* - A)^2$. -/
noncomputable def areaPenalty (Astar A : ℝ) : ℝ := (1 / 2 : ℝ) * (Astar - A) ^ 2

/-- Definitional expansion of `areaPenalty`. -/
theorem areaPenalty_def (Astar A : ℝ) : areaPenalty Astar A = (1 / 2 : ℝ) * (Astar - A) ^ 2 := rfl

/-- Representation of `areaPenalty` in terms of `areaDeviation`. -/
theorem areaPenalty_eq_half_areaDeviation_sq (Astar A : ℝ) :
    areaPenalty Astar A = (1 / 2 : ℝ) * (areaDeviation Astar A) ^ 2 := rfl

/-- Nonnegativity of `areaPenalty`. -/
theorem areaPenalty_nonneg (Astar A : ℝ) : 0 ≤ areaPenalty Astar A := by
  rw [areaPenalty_def]; positivity

/-- Unit-disk boundary area deviation $\eta(f_\Gamma) = \pi - A(f_\Gamma)$. -/
noncomputable def diskAreaDeviation {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  Real.pi - diskArea F

/-- Definitional expansion of `diskAreaDeviation`. -/
theorem diskAreaDeviation_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskAreaDeviation F = Real.pi - diskArea F := rfl

/-- `diskAreaDeviation F` equals `areaDeviation Real.pi (diskArea F)`. -/
theorem diskAreaDeviation_eq_areaDeviation {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskAreaDeviation F = areaDeviation Real.pi (diskArea F) := rfl

/-- A collapsed constant boundary map has `diskAreaDeviation` equal to `π`. -/
@[simp]
theorem diskAreaDeviation_const {n : ℕ} (c : Fin 2 → ℝ) :
    diskAreaDeviation (Matrix.of fun (_ : Fin n) j ↦ c j) = Real.pi := by
  rw [diskAreaDeviation_def, diskArea_const, sub_zero]

/-- Penalized SDMCE objective $\frac{1}{2}\langle LF, F \rangle - \mathcal{A}^* +
\frac{\mu}{2}(\mathcal{A}^* - A(F))^2$. -/
noncomputable def sdmceObj (L : Matrix V V ℝ) (Astar μ : ℝ) (A : Matrix V (Fin 2) ℝ → ℝ)
    (F : Matrix V (Fin 2) ℝ) : ℝ := dirichletEnergy L F - Astar + μ * areaPenalty Astar (A F)

/-- Definitional expansion of `sdmceObj`. -/
theorem sdmceObj_def (L : Matrix V V ℝ) (Astar μ : ℝ) (A : Matrix V (Fin 2) ℝ → ℝ)
    (F : Matrix V (Fin 2) ℝ) :
    sdmceObj L Astar μ A F = dirichletEnergy L F - Astar + μ * areaPenalty Astar (A F) := rfl

/-- Estimated-area SDMCE objective $\frac{1}{2}\langle LF, F \rangle - A(F) +
\frac{\mu}{2}(\mathcal{A}^* - A(F))^2$. -/
noncomputable def sdmceEstAreaObj (L : Matrix V V ℝ) (Astar μ : ℝ)
    (A : Matrix V (Fin 2) ℝ → ℝ) (F : Matrix V (Fin 2) ℝ) : ℝ :=
  dirichletEnergy L F - A F + μ * areaPenalty Astar (A F)

/-- Definitional expansion of `sdmceEstAreaObj`. -/
theorem sdmceEstAreaObj_def (L : Matrix V V ℝ) (Astar μ : ℝ) (A : Matrix V (Fin 2) ℝ → ℝ)
    (F : Matrix V (Fin 2) ℝ) :
    sdmceEstAreaObj L Astar μ A F = dirichletEnergy L F - A F + μ * areaPenalty Astar (A F) := rfl

/-- **Degeneration of CCEM**: when `L *ᵥ 1 = 0` and `A` vanishes on a constant map,
`ccemConformalEnergy L A` vanishes on that constant map. -/
theorem ccemConformalEnergy_const_eq_zero {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0)
    {A : Matrix V (Fin 2) ℝ → ℝ} {c : Fin 2 → ℝ} (hA : A (Matrix.of fun (_ : V) j ↦ c j) = 0) :
    ccemConformalEnergy L A (Matrix.of fun (_ : V) j ↦ c j) = 0 := by
  rw [ccemConformalEnergy_def, dirichletEnergy_const hL c, hA, sub_zero]

/-- Value of `sdmceObj` on a collapsed constant map when `L *ᵥ 1 = 0` and `A` vanishes on it. -/
theorem sdmceObj_const {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0) (Astar μ : ℝ)
    {A : Matrix V (Fin 2) ℝ → ℝ} {c : Fin 2 → ℝ} (hA : A (Matrix.of fun (_ : V) j ↦ c j) = 0) :
    sdmceObj L Astar μ A (Matrix.of fun (_ : V) j ↦ c j) = -Astar + (μ / 2) * Astar ^ 2 := by
  rw [sdmceObj_def, dirichletEnergy_const hL c, hA, areaPenalty_def, sub_zero, zero_sub]; ring

/-- Fourfold degeneration summary at a collapsed constant map when `L *ᵥ 1 = 0` and `A` vanishes
on it. -/
theorem degeneration_const_map {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0) (μ : ℝ)
    {A : Matrix V (Fin 2) ℝ → ℝ} {c : Fin 2 → ℝ} (hA : A (Matrix.of fun (_ : V) j ↦ c j) = 0) :
    let F := Matrix.of fun (_ : V) j ↦ c j
    ccemConformalEnergy L A F = 0 ∧ dirichletEnergy L F = 0 ∧
      discreteConformalEnergy L Real.pi F = -Real.pi ∧
      sdmceObj L Real.pi μ A F = -Real.pi + (μ / 2) * Real.pi ^ 2 :=
  ⟨ccemConformalEnergy_const_eq_zero hL hA, dirichletEnergy_const hL c,
    discreteConformalEnergy_const hL Real.pi c, sdmceObj_const hL Real.pi μ hA⟩

/-- Exact difference `sdmceEstAreaObj L Astar μ A F - sdmceObj L Astar μ A F = Astar - A F`. -/
theorem sdmceEstAreaObj_sub_sdmceObj (L : Matrix V V ℝ) (Astar μ : ℝ)
    (A : Matrix V (Fin 2) ℝ → ℝ) (F : Matrix V (Fin 2) ℝ) :
    sdmceEstAreaObj L Astar μ A F - sdmceObj L Astar μ A F = Astar - A F := by
  rw [sdmceEstAreaObj_def, sdmceObj_def]; ring

/-- Pointwise comparison: if `A F ≤ Astar`, then `sdmceObj L Astar μ A F ≤ sdmceEstAreaObj ...`.
-/
theorem sdmceObj_le_sdmceEstAreaObj {L : Matrix V V ℝ} {Astar μ : ℝ}
    {A : Matrix V (Fin 2) ℝ → ℝ} {F : Matrix V (Fin 2) ℝ} (hA : A F ≤ Astar) :
    sdmceObj L Astar μ A F ≤ sdmceEstAreaObj L Astar μ A F := by
  linarith [sdmceEstAreaObj_sub_sdmceObj L Astar μ A F]

/-- Minimizer comparison chain between `sdmceObj` and `sdmceEstAreaObj` on any feasible set `S`
where `∀ F ∈ S, A F ≤ Astar`. -/
theorem sdmceObj_minimizer_chain {L : Matrix V V ℝ} {Astar μ : ℝ}
    {A : Matrix V (Fin 2) ℝ → ℝ} {S : Set (Matrix V (Fin 2) ℝ)} {Fstar Fhat : Matrix V (Fin 2) ℝ}
    (hFstar_mem : Fstar ∈ S) (hFhat_mem : Fhat ∈ S)
    (hFstar_min : IsMinOn (sdmceObj L Astar μ A) S Fstar)
    (hFhat_min : IsMinOn (sdmceEstAreaObj L Astar μ A) S Fhat) (hA : ∀ F ∈ S, A F ≤ Astar) :
    sdmceObj L Astar μ A Fstar ≤ sdmceEstAreaObj L Astar μ A Fhat ∧
      sdmceEstAreaObj L Astar μ A Fhat ≤ sdmceEstAreaObj L Astar μ A Fstar ∧
      sdmceEstAreaObj L Astar μ A Fstar = sdmceObj L Astar μ A Fstar + (Astar - A Fstar) :=
  ⟨(hFstar_min hFhat_mem).trans (sdmceObj_le_sdmceEstAreaObj (hA Fhat hFhat_mem)),
    hFhat_min hFstar_mem, by linarith [sdmceEstAreaObj_sub_sdmceObj L Astar μ A Fstar]⟩

/-- Lower bound `-Astar` for `sdmceObj L Astar μ A '' S` when `L.PosSemidef` and `0 ≤ μ`. -/
theorem bddBelow_image_sdmceObj {L : Matrix V V ℝ} (hL : L.PosSemidef) {Astar μ : ℝ}
    (hμ : 0 ≤ μ) (A : Matrix V (Fin 2) ℝ → ℝ) (S : Set (Matrix V (Fin 2) ℝ)) :
    BddBelow (sdmceObj L Astar μ A '' S) := by
  refine ⟨-Astar, ?_⟩; rintro y ⟨F, _, rfl⟩; rw [sdmceObj_def]
  linarith [dirichletEnergy_nonneg hL F, mul_nonneg hμ (areaPenalty_nonneg Astar (A F))]

/-- Infimum comparison between `sdmceObj` and `sdmceEstAreaObj` on any nonempty `S` when
`L.PosSemidef`, `0 ≤ μ`, and `∀ F ∈ S, A F ≤ Astar`. -/
theorem sInf_sdmceObj_le_sInf_sdmceEstAreaObj {L : Matrix V V ℝ} (hL : L.PosSemidef)
    {Astar μ : ℝ} (hμ : 0 ≤ μ) {A : Matrix V (Fin 2) ℝ → ℝ}
    {S : Set (Matrix V (Fin 2) ℝ)} (hS : S.Nonempty) (hA : ∀ F ∈ S, A F ≤ Astar) :
    BddBelow (sdmceObj L Astar μ A '' S) ∧ BddBelow (sdmceEstAreaObj L Astar μ A '' S) ∧
      sInf (sdmceObj L Astar μ A '' S) ≤ sInf (sdmceEstAreaObj L Astar μ A '' S) := by
  have hbdd1 := bddBelow_image_sdmceObj (Astar := Astar) hL hμ A S
  have hbdd2 : BddBelow (sdmceEstAreaObj L Astar μ A '' S) := by
    refine ⟨-Astar, ?_⟩; rintro y ⟨F, hF, rfl⟩
    have hle := sdmceObj_le_sdmceEstAreaObj (L := L) (Astar := Astar) (μ := μ) (hA F hF)
    rw [sdmceObj_def] at hle
    linarith [dirichletEnergy_nonneg hL F, mul_nonneg hμ (areaPenalty_nonneg Astar (A F))]
  refine ⟨hbdd1, hbdd2, le_csInf (hS.image _) ?_⟩; rintro y ⟨F, hF, rfl⟩
  exact (csInf_le hbdd1 ⟨F, hF, rfl⟩).trans (sdmceObj_le_sdmceEstAreaObj (hA F hF))

/-- Upper bound on `sInf (sdmceEstAreaObj L Astar μ A '' S)` at any `Fstar ∈ S`. -/
theorem sInf_sdmceEstAreaObj_le_of_mem {L : Matrix V V ℝ} (hL : L.PosSemidef)
    {Astar μ : ℝ} (hμ : 0 ≤ μ) {A : Matrix V (Fin 2) ℝ → ℝ}
    {S : Set (Matrix V (Fin 2) ℝ)} {Fstar : Matrix V (Fin 2) ℝ}
    (hFstar : Fstar ∈ S) (hA : ∀ F ∈ S, A F ≤ Astar) :
    sInf (sdmceEstAreaObj L Astar μ A '' S) ≤ sdmceEstAreaObj L Astar μ A Fstar :=
  csInf_le (sInf_sdmceObj_le_sInf_sdmceEstAreaObj hL hμ ⟨Fstar, hFstar⟩ hA).2.1
    ⟨Fstar, hFstar, rfl⟩

/-- **Degenerate-point penalty avoidance threshold**: for `Fconst` constant at unit vector `u`,
when `L *ᵥ 1 = 0`, `A Fconst = 0`, and `0 < A F₀ ≤ π`, `sdmceObj L Real.pi μ A` at `F₀` is
strictly below `-π + (μ / 2) * π ^ 2` whenever
`μ > dirichletEnergy L F₀ / ((π ^ 2 - (π - A F₀) ^ 2) / 2)`. -/
theorem sdmceObj_lt_const_unit_circle {L : Matrix V V ℝ} (hL : L *ᵥ (fun _ ↦ 1) = 0)
    {A : Matrix V (Fin 2) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {F₀ : Matrix V (Fin 2) ℝ} {μ : ℝ} (hAc : A (Matrix.of fun (_ : V) j ↦ u j) = 0)
    (hA₀_pos : 0 < A F₀) (hA₀_le : A F₀ ≤ Real.pi)
    (hμ : dirichletEnergy L F₀ / ((Real.pi ^ 2 - (Real.pi - A F₀) ^ 2) / 2) < μ) :
    let Fconst : Matrix V (Fin 2) ℝ := Matrix.of fun _ j ↦ u j
    IsUnitBoundary Fconst ∧ sdmceObj L Real.pi μ A Fconst = -Real.pi + (μ / 2) * Real.pi ^ 2 ∧
      sdmceObj L Real.pi μ A F₀ < sdmceObj L Real.pi μ A Fconst := by
  dsimp only; set Fconst : Matrix V (Fin 2) ℝ := Matrix.of fun _ j ↦ u j
  have hbound : IsUnitBoundary Fconst := by
    rw [isUnitBoundary_iff_norm_eq_one]
    intro i; rw [show (WithLp.toLp 2 (Fconst i) : EuclideanSpace ℝ (Fin 2)) = u from rfl, hu]
  have hval := sdmceObj_const hL Real.pi μ hAc
  have hdenom : 0 < (Real.pi ^ 2 - (Real.pi - A F₀) ^ 2) / 2 := by
    rw [show (Real.pi ^ 2 - (Real.pi - A F₀) ^ 2) / 2 = A F₀ * (2 * Real.pi - A F₀) / 2 by ring]
    have : 0 < 2 * Real.pi - A F₀ := by linarith [Real.pi_pos]
    positivity
  have hmul : dirichletEnergy L F₀ < μ * ((Real.pi ^ 2 - (Real.pi - A F₀) ^ 2) / 2) :=
    (div_lt_iff₀ hdenom).mp hμ
  refine ⟨hbound, hval, ?_⟩; rw [hval, sdmceObj_def, areaPenalty_def]; linarith

end EnergyModels

/-! ### Section 2: 2×2 Block Partitioning, Harmonic Extension, and Schur Complement Reduction -/

section BlockMatrices

variable {Γ Γc : Type*}

/-- Frobenius inner product of row-partitioned matrices splits as the sum over blocks. -/
theorem frobInner_fromRows [Fintype Γ] [Fintype Γc] {n : Type*} [Fintype n]
    (A₁ B₁ : Matrix Γ n ℝ) (A₂ B₂ : Matrix Γc n ℝ) :
    frobInner (Matrix.fromRows A₁ A₂) (Matrix.fromRows B₁ B₂) =
      frobInner A₁ B₁ + frobInner A₂ B₂ := by
  simp only [frobInner_def, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]

/-- `2 × 2` block expansion of `frobInner (L * F) F` for `fromBlocks Lbb Lbi Lib Lii` and
`fromRows Fb Fi`. -/
theorem frobInner_fromBlocks_mul_fromRows [Fintype Γ] [Fintype Γc]
    (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ) (Lib : Matrix Γc Γ ℝ) (Lii : Matrix Γc Γc ℝ)
    (Fb : Matrix Γ (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) :
    frobInner (Matrix.fromBlocks Lbb Lbi Lib Lii * Matrix.fromRows Fb Fi)
        (Matrix.fromRows Fb Fi) =
      frobInner (Lbb * Fb + Lbi * Fi) Fb + frobInner (Lib * Fb + Lii * Fi) Fi := by
  rw [Matrix.fromBlocks_mul_fromRows, frobInner_fromRows]

variable [Fintype Γc] [DecidableEq Γc]

/-- Schur complement `S = Lbb - Lbi * Lii⁻¹ * Lib`. -/
noncomputable def schurMat (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    (Lib : Matrix Γc Γ ℝ) (Lii : Matrix Γc Γc ℝ) : Matrix Γ Γ ℝ := Lbb - Lbi * Lii⁻¹ * Lib

/-- Definitional expansion of `schurMat`. -/
theorem schurMat_def (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    (Lib : Matrix Γc Γ ℝ) (Lii : Matrix Γc Γc ℝ) :
    schurMat Lbb Lbi Lib Lii = Lbb - Lbi * Lii⁻¹ * Lib := rfl

/-- Symmetry of `schurMat` when `Lbbᵀ = Lbb`, `Liiᵀ = Lii`, and `Lib = Lbiᵀ`. -/
theorem schurMat_transpose {Lbb : Matrix Γ Γ ℝ} {Lbi : Matrix Γ Γc ℝ}
    {Lib : Matrix Γc Γ ℝ} {Lii : Matrix Γc Γc ℝ}
    (hLbb : Lbbᵀ = Lbb) (hLii : Liiᵀ = Lii) (hLib : Lib = Lbiᵀ) :
    (schurMat Lbb Lbi Lib Lii)ᵀ = schurMat Lbb Lbi Lib Lii := by
  rw [schurMat_def, hLib, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hLbb, hLii, Matrix.mul_assoc]

/-- Positive semidefiniteness equivalence for a symmetric `2 × 2` block matrix with `Lii.PosDef`.
-/
theorem posSemidef_schurMat_iff [Finite Γ] (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) :
    (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii).PosSemidef ↔ (schurMat Lbb Lbi Lbiᵀ Lii).PosSemidef := by
  let _ := hLii.isUnit.invertible
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, schurMat_def] using
    (Matrix.PosDef.fromBlocks₂₂ Lbb Lbi hLii)

/-- Positive semidefiniteness of `schurMat` inherited from
`(fromBlocks Lbb Lbi Lbiᵀ Lii).PosSemidef` and `Lii.PosDef`. -/
theorem posSemidef_schurMat [Finite Γ] {Lbb : Matrix Γ Γ ℝ} {Lbi : Matrix Γ Γc ℝ}
    {Lii : Matrix Γc Γc ℝ} (hL : (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii).PosSemidef)
    (hLii : Lii.PosDef) : (schurMat Lbb Lbi Lbiᵀ Lii).PosSemidef :=
  (posSemidef_schurMat_iff Lbb Lbi hLii).mp hL

end BlockMatrices

section SchurProperties

variable {Γ Γc : Type*} [Fintype Γ] [Fintype Γc] [DecidableEq Γc]

/-- Discrete harmonic extension `-(Lii⁻¹ * Lib * Fb)` of boundary coordinates `Fb` to `Γc`. -/
noncomputable def harmonicExt (Lii : Matrix Γc Γc ℝ) (Lib : Matrix Γc Γ ℝ)
    (Fb : Matrix Γ (Fin 2) ℝ) : Matrix Γc (Fin 2) ℝ := -(Lii⁻¹ * Lib * Fb)

/-- Definitional expansion of `harmonicExt`. -/
theorem harmonicExt_def (Lii : Matrix Γc Γc ℝ) (Lib : Matrix Γc Γ ℝ) (Fb : Matrix Γ (Fin 2) ℝ) :
    harmonicExt Lii Lib Fb = -(Lii⁻¹ * Lib * Fb) := rfl

/-- When `IsUnit Lii`, `harmonicExt Lii Lib Fb` solves `Lib * Fb + Lii * Fi = 0`. -/
theorem harmonicExt_satisfies_interior_eq {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    (Lib : Matrix Γc Γ ℝ) (Fb : Matrix Γ (Fin 2) ℝ) :
    Lib * Fb + Lii * harmonicExt Lii Lib Fb = 0 := by
  rw [harmonicExt_def, Matrix.mul_neg, Matrix.mul_assoc Lii⁻¹ Lib Fb,
    Matrix.mul_nonsing_inv_cancel_left Lii (Lib * Fb) ((Matrix.isUnit_iff_isUnit_det _).mp hLii),
    add_neg_cancel]

/-- Uniqueness of the interior harmonic lift: when `IsUnit Lii`,
`Lib * Fb + Lii * Fi = 0 ↔ Fi = harmonicExt Lii Lib Fb`. -/
theorem eq_harmonicExt_iff {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    (Lib : Matrix Γc Γ ℝ) (Fb : Matrix Γ (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) :
    Lib * Fb + Lii * Fi = 0 ↔ Fi = harmonicExt Lii Lib Fb := by
  constructor
  · intro h
    have h2 := congrArg (Lii⁻¹ * ·) (eq_neg_of_add_eq_zero_right h)
    rwa [Matrix.nonsing_inv_mul_cancel_left Lii Fi ((Matrix.isUnit_iff_isUnit_det _).mp hLii),
      Matrix.mul_neg, ← Matrix.mul_assoc, ← harmonicExt_def] at h2
  · rintro rfl; exact harmonicExt_satisfies_interior_eq hLii Lib Fb

/-- Schur quadratic identity on `frobInner`. -/
theorem frobInner_fromBlocks_harmonicExt (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    (Lib : Matrix Γc Γ ℝ) {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii) (Fb : Matrix Γ (Fin 2) ℝ) :
    frobInner (Matrix.fromBlocks Lbb Lbi Lib Lii * Matrix.fromRows Fb (harmonicExt Lii Lib Fb))
        (Matrix.fromRows Fb (harmonicExt Lii Lib Fb)) =
      frobInner (schurMat Lbb Lbi Lib Lii * Fb) Fb := by
  rw [frobInner_fromBlocks_mul_fromRows, harmonicExt_satisfies_interior_eq hLii,
    frobInner_zero_left, add_zero, harmonicExt_def, Matrix.mul_neg, ← sub_eq_add_neg,
    ← Matrix.mul_assoc Lbi, ← Matrix.mul_assoc Lbi, ← Matrix.sub_mul, schurMat_def]

/-- Schur quadratic identity for `dirichletEnergy`. -/
theorem dirichletEnergy_fromBlocks_harmonicExt (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    (Lib : Matrix Γc Γ ℝ) {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii) (Fb : Matrix Γ (Fin 2) ℝ) :
    dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lib Lii)
        (Matrix.fromRows Fb (harmonicExt Lii Lib Fb)) =
      dirichletEnergy (schurMat Lbb Lbi Lib Lii) Fb := by
  rw [dirichletEnergy_def, dirichletEnergy_def, frobInner_fromBlocks_harmonicExt _ _ _ hLii]

/-- **Exact variational completing-the-square identity** for symmetric `Lii` and `IsUnit Lii`. -/
theorem frobInner_fromBlocks_eq_schur_add (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii_symm : Liiᵀ = Lii) (hLii_unit : IsUnit Lii)
    (Fb : Matrix Γ (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) :
    let Δ := Fi - harmonicExt Lii Lbiᵀ Fb
    frobInner (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii * Matrix.fromRows Fb Fi)
        (Matrix.fromRows Fb Fi) =
      frobInner (schurMat Lbb Lbi Lbiᵀ Lii * Fb) Fb + frobInner (Lii * Δ) Δ := by
  dsimp only; set F₀ := harmonicExt Lii Lbiᵀ Fb; set Δ := Fi - F₀
  have hharm : Lbiᵀ * Fb + Lii * F₀ = 0 := harmonicExt_satisfies_interior_eq hLii_unit Lbiᵀ Fb
  have htop : Lbb * Fb + Lbi * F₀ = schurMat Lbb Lbi Lbiᵀ Lii * Fb := by
    dsimp only [F₀]
    rw [schurMat_def, Matrix.sub_mul, Matrix.mul_assoc (Lbi * Lii⁻¹), Matrix.mul_assoc Lbi Lii⁻¹,
      sub_eq_add_neg, harmonicExt_def, Matrix.mul_neg, Matrix.mul_assoc]
  have hcross : frobInner (Lbi * Δ) Fb + frobInner (Lii * Δ) F₀ = 0 := by
    rw [frobInner_mul_left Lbi Δ Fb, frobInner_mul_left Lii Δ F₀, hLii_symm,
      ← frobInner_add_right, hharm, frobInner_zero_right]
  rw [show Fi = F₀ + Δ from (add_sub_cancel F₀ Fi).symm, frobInner_fromBlocks_mul_fromRows,
    Matrix.mul_add Lbi F₀ Δ, ← add_assoc, htop, frobInner_add_left, Matrix.mul_add Lii F₀ Δ,
    ← add_assoc, hharm, zero_add, frobInner_add_right]
  linarith

/-- Completing-the-square identity for `dirichletEnergy`. -/
theorem dirichletEnergy_fromBlocks_eq_schur_add (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii_symm : Liiᵀ = Lii) (hLii_unit : IsUnit Lii)
    (Fb : Matrix Γ (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) :
    let Δ := Fi - harmonicExt Lii Lbiᵀ Fb
    dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) (Matrix.fromRows Fb Fi) =
      dirichletEnergy (schurMat Lbb Lbi Lbiᵀ Lii) Fb + (1 / 2 : ℝ) * frobInner (Lii * Δ) Δ := by
  dsimp only
  rw [dirichletEnergy_def, dirichletEnergy_def,
    frobInner_fromBlocks_eq_schur_add Lbb Lbi hLii_symm hLii_unit Fb Fi, mul_add]

/-- **Variational optimality of harmonic extension** when `Lii.PosDef`. -/
theorem dirichletEnergy_harmonicExt_le (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (Fb : Matrix Γ (Fin 2) ℝ)
    (Fi : Matrix Γc (Fin 2) ℝ) :
    dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii)
        (Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb)) ≤
      dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) (Matrix.fromRows Fb Fi) := by
  rw [dirichletEnergy_fromBlocks_harmonicExt _ _ _ hLii.isUnit,
    dirichletEnergy_fromBlocks_eq_schur_add _ _ hLii.isHermitian.isSymm.eq hLii.isUnit]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (frobInner_posSemidef_mul_self_nonneg hLii.posSemidef (Fi - harmonicExt Lii Lbiᵀ Fb))]

/-- **Uniqueness of variational harmonic lift** when `Lii.PosDef`. -/
theorem dirichletEnergy_harmonicExt_eq_iff (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (Fb : Matrix Γ (Fin 2) ℝ)
    (Fi : Matrix Γc (Fin 2) ℝ) :
    dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) (Matrix.fromRows Fb Fi) =
        dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii)
          (Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb)) ↔
      Fi = harmonicExt Lii Lbiᵀ Fb := by
  rw [dirichletEnergy_fromBlocks_eq_schur_add _ _ hLii.isHermitian.isSymm.eq hLii.isUnit,
    dirichletEnergy_fromBlocks_harmonicExt _ _ _ hLii.isUnit]
  simp only [add_eq_left, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    frobInner_posDef_mul_self_eq_zero_iff hLii, sub_eq_zero]

/-- Zero row sums of `schurMat` when the full block matrix has zero row sums and `IsUnit Lii`. -/
theorem schurMat_mulVec_one {Lbb : Matrix Γ Γ ℝ} {Lbi : Matrix Γ Γc ℝ}
    {Lib : Matrix Γc Γ ℝ} {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    (hrow1 : Lbb *ᵥ (fun _ ↦ 1) + Lbi *ᵥ (fun _ ↦ 1) = 0)
    (hrow2 : Lib *ᵥ (fun _ ↦ 1) + Lii *ᵥ (fun _ ↦ 1) = 0) :
    schurMat Lbb Lbi Lib Lii *ᵥ (fun _ ↦ 1) = 0 := by
  have h2 := congrArg (Lii⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_right hrow2)
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Lii ((Matrix.isUnit_iff_isUnit_det _).mp hLii), Matrix.one_mulVec,
    Matrix.mulVec_neg] at h2
  have hinv : (Lii⁻¹ * Lib) *ᵥ (fun _ ↦ 1) = -(fun _ ↦ 1) := by
    rw [← Matrix.mulVec_mulVec (fun _ ↦ 1) Lii⁻¹ Lib]
    exact (neg_neg _).symm.trans (congrArg Neg.neg h2.symm)
  rw [schurMat_def, Matrix.sub_mulVec, Matrix.mul_assoc Lbi,
    ← Matrix.mulVec_mulVec (fun _ ↦ 1) Lbi (Lii⁻¹ * Lib), hinv, Matrix.mulVec_neg, sub_neg_eq_add,
    hrow1]

/-- Zero column sums of a symmetric `schurMat`. -/
theorem const_vecMul_schurMat {Lbb : Matrix Γ Γ ℝ} {Lbi : Matrix Γ Γc ℝ}
    {Lib : Matrix Γc Γ ℝ} {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    (hsymm : (schurMat Lbb Lbi Lib Lii)ᵀ = schurMat Lbb Lbi Lib Lii)
    (hrow1 : Lbb *ᵥ (fun _ ↦ 1) + Lbi *ᵥ (fun _ ↦ 1) = 0)
    (hrow2 : Lib *ᵥ (fun _ ↦ 1) + Lii *ᵥ (fun _ ↦ 1) = 0) :
    (fun _ ↦ 1) ᵥ* schurMat Lbb Lbi Lib Lii = 0 := by
  rw [← Matrix.mulVec_transpose, hsymm]; exact schurMat_mulVec_one hLii hrow1 hrow2

/-- Explicit Schur product equivalence `(Lbb - Lbi * H) * Fb = schurMat Lbb Lbi Lib Lii * Fb`. -/
theorem schurMat_mul_eq_explicit (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lib : Matrix Γc Γ ℝ} {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    (H : Matrix Γc Γ ℝ) (hH : Lii * H = Lib) (Fb : Matrix Γ (Fin 2) ℝ) :
    (Lbb - Lbi * H) * Fb = schurMat Lbb Lbi Lib Lii * Fb := by
  have hH_eq : H = Lii⁻¹ * Lib := by
    have h := congrArg (Lii⁻¹ * ·) hH
    rwa [Matrix.nonsing_inv_mul_cancel_left Lii H ((Matrix.isUnit_iff_isUnit_det _).mp hLii)] at h
  rw [hH_eq, ← Matrix.mul_assoc Lbi, schurMat_def]

/-- Implicit Schur product equivalence `Lbb * Fb - Lbi * h = schurMat Lbb Lbi Lib Lii * Fb`. -/
theorem schurMat_mul_eq_implicit (Lbb : Matrix Γ Γ ℝ) (Lbi : Matrix Γ Γc ℝ)
    {Lib : Matrix Γc Γ ℝ} {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    {Fb : Matrix Γ (Fin 2) ℝ} (h : Matrix Γc (Fin 2) ℝ) (hh : Lii * h = Lib * Fb) :
    Lbb * Fb - Lbi * h = schurMat Lbb Lbi Lib Lii * Fb := by
  have hh_eq : h = Lii⁻¹ * (Lib * Fb) := by
    have h1 := congrArg (Lii⁻¹ * ·) hh
    rwa [Matrix.nonsing_inv_mul_cancel_left Lii h ((Matrix.isUnit_iff_isUnit_det _).mp hLii)] at h1
  rw [hh_eq, ← Matrix.mul_assoc Lbi, ← Matrix.mul_assoc (Lbi * Lii⁻¹), schurMat_def,
    Matrix.sub_mul]

/-- Barycentric matrix-product representation `harmonicExt Lii Lib Fb = -(Lii⁻¹ * Lib) * Fb`. -/
theorem harmonicExt_eq_weights_mul (Lii : Matrix Γc Γc ℝ) (Lib : Matrix Γc Γ ℝ)
    (Fb : Matrix Γ (Fin 2) ℝ) : harmonicExt Lii Lib Fb = -(Lii⁻¹ * Lib) * Fb := by
  rw [harmonicExt_def, Matrix.neg_mul]

/-- **Discrete maximum principle weights**: under `IsUnit Lii`, `0 ≤ Lii⁻¹ i j`, `Lib i b ≤ 0`,
and zero interior row sums, every row of `W := -(Lii⁻¹ * Lib)` is a convex weight vector. -/
theorem harmonicExt_weights_nonneg_and_sum_one {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    {Lib : Matrix Γc Γ ℝ} (hLii_inv : ∀ i j, 0 ≤ Lii⁻¹ i j) (hLib : ∀ i b, Lib i b ≤ 0)
    (hrow : ∀ i, ∑ b, Lib i b + ∑ j, Lii i j = 0) :
    let W := -(Lii⁻¹ * Lib)
    (∀ i b, 0 ≤ W i b) ∧ (∀ i, ∑ b, W i b = 1) := by
  dsimp only; constructor
  · intro i b
    simp only [Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hLii_inv i j) (neg_nonneg.mpr (hLib j b))
  · have hsum_vec : Lib *ᵥ (fun _ ↦ 1) + Lii *ᵥ (fun _ ↦ 1) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using hrow i
    have hW_vec : (-(Lii⁻¹ * Lib)) *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec (fun _ ↦ 1) Lii⁻¹ Lib,
        eq_neg_of_add_eq_zero_left hsum_vec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul Lii ((Matrix.isUnit_iff_isUnit_det _).mp hLii), Matrix.one_mulVec]
    intro i; simpa [Matrix.mulVec, dotProduct] using congr_fun hW_vec i

private lemma toLp_harmonicExt_eq_sum {Lii : Matrix Γc Γc ℝ} {Lib : Matrix Γc Γ ℝ}
    {Fb : Matrix Γ (Fin 2) ℝ} (i : Γc) :
    (WithLp.toLp 2 (harmonicExt Lii Lib Fb i) : EuclideanSpace ℝ (Fin 2)) =
      ∑ b : Γ, (-(Lii⁻¹ * Lib)) i b • (WithLp.toLp 2 (Fb b) : EuclideanSpace ℝ (Fin 2)) := by
  classical
  ext k
  have hsum : ∀ s : Finset Γ,
      (∑ b ∈ s, (-(Lii⁻¹ * Lib)) i b • (WithLp.toLp 2 (Fb b) : EuclideanSpace ℝ (Fin 2))) k =
        ∑ b ∈ s, (-(Lii⁻¹ * Lib)) i b * Fb b k := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih]
  rw [hsum Finset.univ, harmonicExt_eq_weights_mul]; rfl

/-- **Discrete maximum principle (closed unit disk)**: under the M-matrix hypotheses of
`harmonicExt_weights_nonneg_and_sum_one`, every unit-circle boundary `Fb` lifts inside `‖f_i‖ ≤ 1`.
-/
theorem norm_harmonicExt_le_one {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    {Lib : Matrix Γc Γ ℝ} (hLii_inv : ∀ i j, 0 ≤ Lii⁻¹ i j) (hLib : ∀ i b, Lib i b ≤ 0)
    (hrow : ∀ i, ∑ b, Lib i b + ∑ j, Lii i j = 0)
    {Fb : Matrix Γ (Fin 2) ℝ} (hFb : IsUnitBoundary Fb) (i : Γc) :
    ‖(WithLp.toLp 2 (harmonicExt Lii Lib Fb i) : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
  obtain ⟨hnonneg, hsum⟩ := harmonicExt_weights_nonneg_and_sum_one hLii hLii_inv hLib hrow
  have hnorm_b := (isUnitBoundary_iff_norm_eq_one Fb).mp hFb
  rw [toLp_harmonicExt_eq_sum]
  calc
    ‖∑ b : Γ, (-(Lii⁻¹ * Lib)) i b • (WithLp.toLp 2 (Fb b) : EuclideanSpace ℝ (Fin 2))‖
        ≤ ∑ b : Γ, ‖(-(Lii⁻¹ * Lib)) i b • (WithLp.toLp 2 (Fb b) : EuclideanSpace ℝ (Fin 2))‖ :=
          norm_sum_le _ _
    _ = ∑ b : Γ, (-(Lii⁻¹ * Lib)) i b := Finset.sum_congr rfl fun b _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hnonneg i b), hnorm_b b, mul_one]
    _ = 1 := hsum i

/-- **Discrete maximum principle (strict open unit disk)**: if row `i` of `W := -(Lii⁻¹ * Lib)`
assigns positive weight to two distinct boundary points `Fb b₁ ≠ Fb b₂`, then `‖f_i‖ < 1`. -/
theorem norm_harmonicExt_lt_one {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii)
    {Lib : Matrix Γc Γ ℝ} (hLii_inv : ∀ i j, 0 ≤ Lii⁻¹ i j) (hLib : ∀ i b, Lib i b ≤ 0)
    (hrow : ∀ i, ∑ b, Lib i b + ∑ j, Lii i j = 0)
    {Fb : Matrix Γ (Fin 2) ℝ} (hFb : IsUnitBoundary Fb) (i : Γc)
    (hsep : ∃ b₁ b₂ : Γ, 0 < (-(Lii⁻¹ * Lib)) i b₁ ∧ 0 < (-(Lii⁻¹ * Lib)) i b₂ ∧
      Fb b₁ ≠ Fb b₂) :
    ‖(WithLp.toLp 2 (harmonicExt Lii Lib Fb i) : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  obtain ⟨hnonneg, hsum⟩ := harmonicExt_weights_nonneg_and_sum_one hLii hLii_inv hLib hrow
  obtain ⟨b₁, b₂, hw₁, hw₂, hne⟩ := hsep
  have hnorm_b : ∀ b : Γ, ‖(WithLp.toLp 2 (Fb b) : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := fun b ↦
    ((isUnitBoundary_iff_norm_eq_one Fb).mp hFb b).le
  have hzne : (WithLp.toLp 2 (Fb b₁) : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 (Fb b₂) := by
    intro heq; apply hne; ext k; exact congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) heq
  rw [toLp_harmonicExt_eq_sum]
  exact norm_sum_lt_of_strictConvexSpace (fun b _ ↦ hnonneg i b) (hsum i)
    (Finset.mem_univ b₁) (Finset.mem_univ b₂) hzne hw₁.ne' hw₂.ne' (fun b _ ↦ hnorm_b b)

end SchurProperties

/-! ### Section 3: Reduced & Full Disk SDMCE Objectives, Compactness, Existence, and Witness -/

section ReducedAndExistence

/-- Reduced disk SDMCE objective $\frac{1}{2}\langle S F_b, F_b \rangle - \pi +
\frac{\mu}{2}(\pi - A(F_b))^2$. -/
noncomputable def reducedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  dirichletEnergy S Fb - Real.pi + (μ / 2) * (diskAreaDeviation Fb) ^ 2

/-- Definitional expansion of `reducedSdmceObj`. -/
theorem reducedSdmceObj_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    reducedSdmceObj S μ Fb =
      dirichletEnergy S Fb - Real.pi + (μ / 2) * (diskAreaDeviation Fb) ^ 2 := rfl

/-- Compatibility of `reducedSdmceObj` with `sdmceObj` at `Astar = π` and `A = diskArea`. -/
theorem reducedSdmceObj_eq_sdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    reducedSdmceObj S μ Fb = sdmceObj S Real.pi μ diskArea Fb := by
  rw [reducedSdmceObj_def, sdmceObj_def, areaPenalty_def, diskAreaDeviation_def]; ring

/-- Continuity of `diskArea` on `Matrix (Fin n) (Fin 2) ℝ`. -/
@[continuity, fun_prop]
theorem continuous_diskArea {n : ℕ} : Continuous (diskArea (n := n)) := by
  rw [show (diskArea (n := n)) = fun F ↦ (1 / 2 : ℝ) * ∑ i, (F i 1 * F ((finRotate n).symm i) 0 -
      F i 0 * F ((finRotate n).symm i) 1) from funext fun F ↦ diskArea_eq_half_sum_det F]
  refine Continuous.const_mul (continuous_finsetSum _ fun i _ ↦ ?_) _
  exact ((continuous_id.matrix_elem i 1).mul
      (continuous_id.matrix_elem ((finRotate n).symm i) 0)).sub
    ((continuous_id.matrix_elem i 0).mul (continuous_id.matrix_elem ((finRotate n).symm i) 1))

/-- Continuity of `reducedSdmceObj S μ` on `Matrix (Fin n) (Fin 2) ℝ`. -/
@[continuity, fun_prop]
theorem continuous_reducedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Continuous (reducedSdmceObj S μ) := by
  rw [show reducedSdmceObj S μ = fun Fb ↦
      dirichletEnergy S Fb - Real.pi + (μ / 2) * (Real.pi - diskArea Fb) ^ 2 from
    funext fun Fb ↦ by rw [reducedSdmceObj_def, diskAreaDeviation_def]]
  fun_prop

/-- Full disk SDMCE objective $\frac{1}{2}\langle LF, F \rangle - \pi +
\frac{\mu}{2}(\pi - A(F_\Gamma))^2$. -/
noncomputable def fullDiskSdmceObj {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) : ℝ :=
  dirichletEnergy L F - Real.pi + (μ / 2) * (diskAreaDeviation (F.submatrix Sum.inl id)) ^ 2

/-- Definitional expansion of `fullDiskSdmceObj`. -/
theorem fullDiskSdmceObj_def {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :
    fullDiskSdmceObj L μ F =
      dirichletEnergy L F - Real.pi +
        (μ / 2) * (diskAreaDeviation (F.submatrix Sum.inl id)) ^ 2 := rfl

/-- Compatibility of `fullDiskSdmceObj` with `sdmceObj` at `Astar = π`. -/
theorem fullDiskSdmceObj_eq_sdmceObj {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :
    fullDiskSdmceObj L μ F =
      sdmceObj L Real.pi μ (fun G ↦ diskArea (G.submatrix Sum.inl id)) F := by
  rw [fullDiskSdmceObj_def, sdmceObj_def, areaPenalty_def, diskAreaDeviation_def]; ring

private lemma submatrix_inl_fromRows {n : ℕ} {Γc : Type*}
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) :
    (Matrix.fromRows Fb Fi).submatrix Sum.inl id = Fb := rfl

private lemma fromRows_submatrix_split {n : ℕ} {Γc : Type*} (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :
    Matrix.fromRows (F.submatrix Sum.inl id) (F.submatrix Sum.inr id) = F := by
  ext (i | i) j <;> rfl

/-- Evaluation of `fullDiskSdmceObj` at a harmonic lift equals `reducedSdmceObj` of `schurMat`. -/
theorem fullDiskSdmceObj_fromRows_harmonicExt {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ) (Lib : Matrix Γc (Fin n) ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii) (μ : ℝ) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lib Lii) μ
        (Matrix.fromRows Fb (harmonicExt Lii Lib Fb)) =
      reducedSdmceObj (schurMat Lbb Lbi Lib Lii) μ Fb := by
  rw [fullDiskSdmceObj_def, reducedSdmceObj_def, submatrix_inl_fromRows,
    dirichletEnergy_fromBlocks_harmonicExt _ _ _ hLii]

/-- Lower bound relating `reducedSdmceObj` on the boundary restriction to `fullDiskSdmceObj` when
`Lii.PosDef`. -/
theorem reducedSdmceObj_le_fullDiskSdmceObj {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ) (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :
    reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ (F.submatrix Sum.inl id) ≤
      fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ F := by
  rw [← fullDiskSdmceObj_fromRows_harmonicExt Lbb Lbi Lbiᵀ hLii.isUnit μ (F.submatrix Sum.inl id),
    fullDiskSdmceObj_def, fullDiskSdmceObj_def, submatrix_inl_fromRows]
  have hle := dirichletEnergy_harmonicExt_le Lbb Lbi hLii (F.submatrix Sum.inl id)
    (F.submatrix Sum.inr id)
  rw [fromRows_submatrix_split] at hle; linarith

/-- Equality `fullDiskSdmceObj = reducedSdmceObj` holds iff `F.submatrix Sum.inr id` equals
`harmonicExt`. -/
theorem fullDiskSdmceObj_eq_reduced_iff {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ) (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :
    fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ F =
        reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ (F.submatrix Sum.inl id) ↔
      F.submatrix Sum.inr id = harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id) := by
  rw [← fullDiskSdmceObj_fromRows_harmonicExt Lbb Lbi Lbiᵀ hLii.isUnit μ (F.submatrix Sum.inl id),
    fullDiskSdmceObj_def, fullDiskSdmceObj_def, submatrix_inl_fromRows]
  have hiff := dirichletEnergy_harmonicExt_eq_iff Lbb Lbi hLii (F.submatrix Sum.inl id)
    (F.submatrix Sum.inr id)
  rw [fromRows_submatrix_split] at hiff
  exact ⟨fun heq ↦ hiff.mp (by linarith), fun heq ↦ by rw [hiff.mpr heq]⟩

/-- Equivalence of global minimizers at harmonic lifts between `fullDiskSdmceObj` and
`reducedSdmceObj`. -/
theorem isMinOn_fullDiskSdmceObj_iff_of_harmonicExt {n : ℕ} {Γc : Type*} [Fintype Γc]
    [DecidableEq Γc] (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    IsMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
        {F | IsUnitBoundary (F.submatrix Sum.inl id)}
        (Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb)) ↔
      IsMinOn (reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ) {Fb' | IsUnitBoundary Fb'} Fb := by
  constructor
  · intro hmin Fb' hFb'
    have hle : fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ
          (Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb)) ≤
        fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ
          (Matrix.fromRows Fb' (harmonicExt Lii Lbiᵀ Fb')) :=
      hmin (by simpa [submatrix_inl_fromRows] using hFb')
    rwa [fullDiskSdmceObj_fromRows_harmonicExt _ _ _ hLii.isUnit,
      fullDiskSdmceObj_fromRows_harmonicExt _ _ _ hLii.isUnit] at hle
  · intro hmin G hG; change fullDiskSdmceObj _ _ _ ≤ fullDiskSdmceObj _ _ _
    rw [fullDiskSdmceObj_fromRows_harmonicExt _ _ _ hLii.isUnit]
    exact (hmin hG).trans (reducedSdmceObj_le_fullDiskSdmceObj Lbb Lbi hLii μ G)

/-- Characterization of all global minimizers of `fullDiskSdmceObj` on
`{F | IsUnitBoundary (F.submatrix Sum.inl id)}`. -/
theorem isMinOn_fullDiskSdmceObj_iff {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ)
    {F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ} (hF : IsUnitBoundary (F.submatrix Sum.inl id)) :
    IsMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
        {G | IsUnitBoundary (G.submatrix Sum.inl id)} F ↔
      F.submatrix Sum.inr id = harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id) ∧
        IsMinOn (reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ)
          {Fb' | IsUnitBoundary Fb'} (F.submatrix Sum.inl id) := by
  constructor
  · intro hmin
    have h1 : fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ F ≤
        fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ
          (Matrix.fromRows (F.submatrix Sum.inl id)
            (harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id))) :=
      hmin (by simpa [submatrix_inl_fromRows] using hF)
    rw [fullDiskSdmceObj_fromRows_harmonicExt _ _ _ hLii.isUnit] at h1
    have heq := (fullDiskSdmceObj_eq_reduced_iff Lbb Lbi hLii μ F).mp
      (le_antisymm h1 (reducedSdmceObj_le_fullDiskSdmceObj Lbb Lbi hLii μ F))
    refine ⟨heq, ?_⟩
    rw [show F = Matrix.fromRows (F.submatrix Sum.inl id)
        (harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id)) from by
          rw [← heq, fromRows_submatrix_split]] at hmin
    exact (isMinOn_fullDiskSdmceObj_iff_of_harmonicExt Lbb Lbi hLii μ
      (F.submatrix Sum.inl id)).mp hmin
  · rintro ⟨heq, hmin⟩
    rw [show F = Matrix.fromRows (F.submatrix Sum.inl id)
        (harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id)) from by
          rw [← heq, fromRows_submatrix_split]]
    exact (isMinOn_fullDiskSdmceObj_iff_of_harmonicExt Lbb Lbi hLii μ
      (F.submatrix Sum.inl id)).mpr hmin

/-- Equivalence of local minimizers at harmonic lifts between `fullDiskSdmceObj` and
`reducedSdmceObj`. -/
theorem isLocalMinOn_fullDiskSdmceObj_iff_of_harmonicExt {n : ℕ} {Γc : Type*} [Fintype Γc]
    [DecidableEq Γc] (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    IsLocalMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
        {F | IsUnitBoundary (F.submatrix Sum.inl id)}
        (Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb)) ↔
      IsLocalMinOn (reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ)
        {Fb' | IsUnitBoundary Fb'} Fb := by
  let Sfull : Set (Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :=
    {F | IsUnitBoundary (F.submatrix Sum.inl id)}
  let Sred : Set (Matrix (Fin n) (Fin 2) ℝ) := {Fb' | IsUnitBoundary Fb'}
  let φ : Matrix (Fin n) (Fin 2) ℝ → Matrix (Fin n ⊕ Γc) (Fin 2) ℝ :=
    fun Gb ↦ Matrix.fromRows Gb (harmonicExt Lii Lbiᵀ Gb)
  let ψ : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ → Matrix (Fin n) (Fin 2) ℝ :=
    fun G ↦ G.submatrix Sum.inl id
  have hφ_cont : Continuous φ := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i
    · exact continuous_id.matrix_elem i j
    · simp only [φ, Matrix.fromRows_apply_inr, harmonicExt_eq_weights_mul]
      exact ((continuous_const (y := -(Lii⁻¹ * Lbiᵀ))).matrix_mul continuous_id).matrix_elem i j
  have hψ_cont : Continuous ψ := continuous_id.matrix_submatrix Sum.inl id
  constructor
  · intro hloc; rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hloc ⊢
    obtain ⟨U, hU, hUmin⟩ := hloc
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    refine ⟨φ ⁻¹' U, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨φ ⁻¹' V, hφ_cont.continuousAt.preimage_mem_nhds hV, fun Gb hGb ↦ hVU ⟨hGb.1, by
        have hGb' : IsUnitBoundary Gb := hGb.2
        change IsUnitBoundary ((φ Gb).submatrix Sum.inl id)
        rwa [submatrix_inl_fromRows]⟩⟩, fun Gb hGb ↦ ?_⟩
    simpa only [φ, fullDiskSdmceObj_fromRows_harmonicExt _ _ _ hLii.isUnit] using hUmin (φ Gb) hGb
  · intro hloc; rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hloc ⊢
    obtain ⟨U, hU, hUmin⟩ := hloc
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    refine ⟨ψ ⁻¹' U, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨ψ ⁻¹' V, ?_, fun G hG ↦ hVU ⟨hG.1, hG.2⟩⟩, fun G hG ↦ ?_⟩
    · simpa only [ψ, φ, submatrix_inl_fromRows] using hψ_cont.continuousAt.preimage_mem_nhds hV
    · rw [show fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ (φ Fb) =
          reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ Fb from
        fullDiskSdmceObj_fromRows_harmonicExt Lbb Lbi Lbiᵀ hLii.isUnit μ Fb]
      exact (hUmin (ψ G) hG).trans (reducedSdmceObj_le_fullDiskSdmceObj Lbb Lbi hLii μ G)

/-- Characterization of all local minimizers of `fullDiskSdmceObj` on
`{F | IsUnitBoundary (F.submatrix Sum.inl id)}`. -/
theorem isLocalMinOn_fullDiskSdmceObj_iff {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ)
    {F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ} (hF : IsUnitBoundary (F.submatrix Sum.inl id)) :
    IsLocalMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
        {G | IsUnitBoundary (G.submatrix Sum.inl id)} F ↔
      F.submatrix Sum.inr id = harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id) ∧
        IsLocalMinOn (reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ)
          {Fb' | IsUnitBoundary Fb'} (F.submatrix Sum.inl id) := by
  let Sfull : Set (Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) :=
    {G | IsUnitBoundary (G.submatrix Sum.inl id)}
  constructor
  · intro hloc
    set Fb := F.submatrix Sum.inl id; set Fi := F.submatrix Sum.inr id
    set F₀ := harmonicExt Lii Lbiᵀ Fb; set Δ := Fi - F₀
    have hΔ : Δ = 0 := by
      by_contra hΔ_ne
      have hpos : 0 < (1 / 2 : ℝ) * frobInner (Lii * Δ) Δ := by
        have hne0 : frobInner (Lii * Δ) Δ ≠ 0 := by
          simpa [frobInner_posDef_mul_self_eq_zero_iff hLii] using hΔ_ne
        linarith [lt_of_le_of_ne (frobInner_posSemidef_mul_self_nonneg hLii.posSemidef Δ) hne0.symm]
      let seg : ℝ → Matrix (Fin n ⊕ Γc) (Fin 2) ℝ :=
        fun t ↦ Matrix.fromRows Fb ((1 - t) • Fi + t • F₀)
      have hseg_cont : Continuous seg := by
        refine continuous_matrix fun i j ↦ ?_
        rcases i with i | i
        · simp [seg, continuous_const]
        · simp only [seg, Matrix.fromRows_apply_inr, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]; fun_prop
      have hseq : Tendsto (fun k : ℕ ↦ seg (1 / ((k : ℝ) + 1))) atTop (𝓝[Sfull] F) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · change Tendsto (seg ∘ fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 F)
          have h0 : seg 0 = F := by simp [seg, Fb, Fi, fromRows_submatrix_split]
          rw [← h0]
          exact hseg_cont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
        · exact Eventually.of_forall fun k ↦ by simpa [Sfull, seg, submatrix_inl_fromRows] using hF
      obtain ⟨k, hk_ge, hk⟩ := ((eventually_ge_atTop 1).and (hseq.eventually hloc)).exists
      set t : ℝ := 1 / ((k : ℝ) + 1)
      have hdiff_seg : (1 - t) • Fi + t • F₀ - F₀ = (1 - t) • Δ := by
        ext i j; simp only [Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hval_t : fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ (seg t) =
          reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ Fb +
            (1 - t) ^ 2 * ((1 / 2 : ℝ) * frobInner (Lii * Δ) Δ) := by
        rw [fullDiskSdmceObj_def, reducedSdmceObj_def, dirichletEnergy_fromBlocks_eq_schur_add
          Lbb Lbi hLii.isHermitian.isSymm.eq hLii.isUnit, hdiff_seg, Matrix.mul_smul,
          frobInner_smul_left, frobInner_smul_right, submatrix_inl_fromRows]; ring
      have hval_0 : fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ F =
          reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ Fb +
            (1 / 2 : ℝ) * frobInner (Lii * Δ) Δ := by
        rw [fullDiskSdmceObj_def, reducedSdmceObj_def]
        have hF_split := dirichletEnergy_fromBlocks_eq_schur_add Lbb Lbi
          hLii.isHermitian.isSymm.eq hLii.isUnit Fb Fi
        rw [fromRows_submatrix_split] at hF_split; rw [hF_split]; ring
      rw [hval_0, hval_t] at hk
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by
        dsimp [t]; rw [div_lt_one (by positivity)]
        linarith [(Nat.one_le_cast.mpr hk_ge : (1 : ℝ) ≤ k)]
      have hsq_lt : (1 - t) ^ 2 < 1 := by nlinarith
      nlinarith
    have heq : Fi = F₀ := sub_eq_zero.mp hΔ
    rw [show F = Matrix.fromRows Fb F₀ from by rw [← heq, fromRows_submatrix_split]] at hloc
    exact ⟨heq, (isLocalMinOn_fullDiskSdmceObj_iff_of_harmonicExt Lbb Lbi hLii μ Fb).mp hloc⟩
  · rintro ⟨heq, hloc⟩
    rw [show F = Matrix.fromRows (F.submatrix Sum.inl id)
        (harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id)) from by
          rw [← heq, fromRows_submatrix_split]]
    exact (isLocalMinOn_fullDiskSdmceObj_iff_of_harmonicExt Lbb Lbi hLii μ
      (F.submatrix Sum.inl id)).mpr hloc

/-- **Compactness of `{Fb : Matrix Γ (Fin 2) ℝ | IsUnitBoundary Fb}`**. -/
theorem isCompact_setOf_isUnitBoundary {Γ : Type*} :
    IsCompact {Fb : Matrix Γ (Fin 2) ℝ | IsUnitBoundary Fb} := by
  have hsub : {Fb : Matrix Γ (Fin 2) ℝ | IsUnitBoundary Fb} ⊆ (Set.Icc (-1 : ℝ) 1).matrix := by
    intro Fb hFb i j
    have hi : (Fb i 0) ^ 2 + (Fb i 1) ^ 2 = 1 :=
      (rdot_self_eq_one_iff Fb i).mp ((isUnitBoundary_iff Fb).mp hFb i)
    have hsq : (Fb i j) ^ 2 ≤ 1 := by
      fin_cases j
      · dsimp; linarith [sq_nonneg (Fb i 1)]
      · dsimp; linarith [sq_nonneg (Fb i 0)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed {Fb : Matrix Γ (Fin 2) ℝ | IsUnitBoundary Fb} := by
    have heq : {Fb : Matrix Γ (Fin 2) ℝ | IsUnitBoundary Fb} =
        ⋂ i : Γ, {Fb : Matrix Γ (Fin 2) ℝ | (Fb i 0) ^ 2 + (Fb i 1) ^ 2 = 1} := by
      ext Fb
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, isUnitBoundary_iff, rdot_self_eq_one_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    exact ((continuous_id.matrix_elem i 0).pow 2).add ((continuous_id.matrix_elem i 1).pow 2)
  exact isCompact_Icc.matrix.of_isClosed_subset hclosed hsub

/-- **Global existence for the reduced disk SDMCE problem**. -/
theorem exists_minimizer_reducedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    ∃ Fb : Matrix (Fin n) (Fin 2) ℝ,
      IsUnitBoundary Fb ∧ IsMinOn (reducedSdmceObj S μ) {Fb' | IsUnitBoundary Fb'} Fb :=
  isCompact_setOf_isUnitBoundary.exists_isMinOn
    ⟨angleMatrix (fun _ ↦ 0), isUnitBoundary_angleMatrix _⟩
    (continuous_reducedSdmceObj S μ).continuousOn

/-- **Global existence for the full disk SDMCE problem** when `Lii.PosDef`. -/
theorem exists_minimizer_fullDiskSdmceObj {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLii : Lii.PosDef) (μ : ℝ) :
    ∃ F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ,
      IsUnitBoundary (F.submatrix Sum.inl id) ∧
        F.submatrix Sum.inr id = harmonicExt Lii Lbiᵀ (F.submatrix Sum.inl id) ∧
        IsMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
          {F' | IsUnitBoundary (F'.submatrix Sum.inl id)} F := by
  obtain ⟨Fb, hFb, hmin⟩ := exists_minimizer_reducedSdmceObj (schurMat Lbb Lbi Lbiᵀ Lii) μ
  refine ⟨Matrix.fromRows Fb (harmonicExt Lii Lbiᵀ Fb), ?_, rfl, ?_⟩
  · simpa [submatrix_inl_fromRows] using hFb
  · exact (isMinOn_fullDiskSdmceObj_iff_of_harmonicExt Lbb Lbi hLii μ Fb).mpr hmin

/-! ### Section 3.1: Concrete 5-Vertex Unit-Disk Triangulation Witness (`Fin 4 ⊕ Fin 1`) -/

/-- Boundary `4 × 4` block `3I - A_{C_4}` of the unit-weight 5-vertex wheel graph Laplacian. -/
def wheel4Lbb : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 else if j = i + 2 then 0 else -1

/-- Boundary-interior coupling block `-1` of the 5-vertex wheel graph Laplacian. -/
def wheel4Lbi : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

/-- Interior-boundary coupling block `-1` of the 5-vertex wheel graph Laplacian. -/
def wheel4Lib : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ -1

/-- Interior `1 × 1` degree block `4` of the 5-vertex wheel graph Laplacian. -/
def wheel4Lii : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4

/-- Full `5 × 5` unit-weight graph Laplacian on `Fin 4 ⊕ Fin 1`. -/
def wheel4Laplacian : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii

/-- Symmetry relation `wheel4Lib = wheel4Lbiᵀ`. -/
theorem wheel4Lib_eq_transpose : wheel4Lib = wheel4Lbiᵀ := by ext i j; rfl

/-- Positive definiteness of `wheel4Lii`. -/
theorem wheel4Lii_posDef : wheel4Lii.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i; fin_cases j; rfl
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hval : star x ⬝ᵥ (wheel4Lii *ᵥ x) = 4 * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, wheel4Lii]; ring
    rw [hval]; positivity

/-- Explicit inverse `wheel4Lii⁻¹ = 1/4`. -/
theorem wheel4Lii_inv : wheel4Lii⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, wheel4Lii]

/-- Positive semidefiniteness of `wheel4Laplacian` via its edge-difference sum of squares. -/
theorem wheel4Laplacian_posSemidef : wheel4Laplacian.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, wheel4Laplacian, Matrix.fromBlocks_transpose]
    refine congr_arg₂ (fun A C ↦ Matrix.fromBlocks A wheel4Lbi C wheel4Lii) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [wheel4Lbb]
    · ext i j; rfl
  · have hquad : star x ⬝ᵥ (wheel4Laplacian *ᵥ x) =
        (x (Sum.inl 0) - x (Sum.inl 1)) ^ 2 + (x (Sum.inl 1) - x (Sum.inl 2)) ^ 2 +
          (x (Sum.inl 2) - x (Sum.inl 3)) ^ 2 + (x (Sum.inl 3) - x (Sum.inl 0)) ^ 2 +
          (x (Sum.inl 0) - x (Sum.inr 0)) ^ 2 + (x (Sum.inl 1) - x (Sum.inr 0)) ^ 2 +
          (x (Sum.inl 2) - x (Sum.inr 0)) ^ 2 + (x (Sum.inl 3) - x (Sum.inr 0)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_four,
        Fin.sum_univ_one, wheel4Laplacian, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, wheel4Lbb, wheel4Lbi, wheel4Lib,
        wheel4Lii, Matrix.of_apply]
      norm_num [Fin.ext_iff]; ring
    rw [hquad]; positivity

/-- Zero row sums `wheel4Laplacian *ᵥ (fun _ ↦ 1) = 0`. -/
theorem wheel4Laplacian_mulVec_one : wheel4Laplacian *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; rcases i with i | i
  · fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        wheel4Laplacian, wheel4Lbb, wheel4Lbi] <;> norm_num
  · fin_cases i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, wheel4Laplacian, wheel4Lib, wheel4Lii]

/-- Exact `4 × 4` Schur complement `schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii`. -/
theorem wheel4SchurMat_eq :
    schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii =
      Matrix.of fun i j : Fin 4 ↦
        if i = j then 11 / 4 else if j = i + 2 then -1 / 4 else -5 / 4 := by
  rw [schurMat_def, wheel4Lii_inv]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, wheel4Lbb, wheel4Lbi, wheel4Lib] <;>
    norm_num

private lemma angleMatrix_regularAngles_four_apply (i : Fin 4) (j : Fin 2) :
    angleMatrix (regularAngles 4) i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => -1 | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => -1 := by
  fin_cases i <;> fin_cases j <;> dsimp only
  · change angleMatrix (regularAngles 4) 0 0 = 1; simp [angleMatrix_apply_zero, regularAngles_apply]
  · change angleMatrix (regularAngles 4) 0 1 = 0; simp [angleMatrix_apply_one, regularAngles_apply]
  · change angleMatrix (regularAngles 4) 1 0 = 0
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
  · change angleMatrix (regularAngles 4) 1 1 = 1
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
      Real.sin_pi_div_two]
  · change angleMatrix (regularAngles 4) 2 0 = -1
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((2 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi by norm_num; ring,
      Real.cos_pi]
  · change angleMatrix (regularAngles 4) 2 1 = 0
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((2 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi by norm_num; ring,
      Real.sin_pi]
  · change angleMatrix (regularAngles 4) 3 0 = 0
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((3 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
        norm_num; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · change angleMatrix (regularAngles 4) 3 1 = -1
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((3 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
        norm_num; ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Vanishing of `harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4))`. -/
theorem wheel4_harmonicExt_square_eq_zero :
    harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)) = 0 := by
  rw [harmonicExt_def]
  have hprod : wheel4Lib * angleMatrix (regularAngles 4) = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four, wheel4Lib, Matrix.of_apply,
        Matrix.zero_apply, angleMatrix_regularAngles_four_apply] <;> norm_num
  rw [Matrix.mul_assoc, hprod, Matrix.mul_zero, neg_zero]

/-- Strict open-disk containment `‖f_center‖ < 1` on the 5-vertex square triangulation. -/
theorem wheel4_harmonicExt_square_norm_lt_one :
    ‖(WithLp.toLp 2 (harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)) 0) :
      EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  have hzero : (WithLp.toLp 2
      (harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)) 0) :
      EuclideanSpace ℝ (Fin 2)) = 0 := by ext k; simp [wheel4_harmonicExt_square_eq_zero]
  rw [hzero, norm_zero]; exact zero_lt_one

/-- Exact energy and area witness on the 5-vertex square triangulation: `IsUnitBoundary` holds,
full and reduced `dirichletEnergy` equal `6`, and `diskArea` equals `2`. -/
theorem wheel4_square_energy_and_area :
    let Fb := angleMatrix (regularAngles 4)
    let F := Matrix.fromRows Fb (harmonicExt wheel4Lii wheel4Lib Fb)
    IsUnitBoundary Fb ∧ dirichletEnergy wheel4Laplacian F = 6 ∧
      dirichletEnergy (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) Fb = 6 ∧
      diskArea Fb = 2 := by
  dsimp only; set Fb := angleMatrix (regularAngles 4)
  set F := Matrix.fromRows Fb (harmonicExt wheel4Lii wheel4Lib Fb)
  have hS : dirichletEnergy (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) Fb = 6 := by
    rw [dirichletEnergy_def, frobInner_def, wheel4SchurMat_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
      Fb, angleMatrix_regularAngles_four_apply]
    norm_num
  have hF : dirichletEnergy wheel4Laplacian F = 6 := by
    rw [wheel4Laplacian, dirichletEnergy_fromBlocks_harmonicExt _ _ _ wheel4Lii_posDef.isUnit]
    exact hS
  exact ⟨isUnitBoundary_angleMatrix _, hF, hS, diskArea_angleMatrix_regularAngles_four⟩

/-- **Strict dominance over collapsed unit-circle maps** on the 5-vertex triangulation for any
`μ > 3 / (Real.pi - 1)` (in particular `μ = 2`) in both `fullDiskSdmceObj` and `reducedSdmceObj`. -/
theorem wheel4_square_dominates_collapsed {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {μ : ℝ} (hμ : 3 / (Real.pi - 1) < μ) :
    let Fb := angleMatrix (regularAngles 4)
    let F := Matrix.fromRows Fb (harmonicExt wheel4Lii wheel4Lib Fb)
    let Fconst : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ u j
    fullDiskSdmceObj wheel4Laplacian μ F < fullDiskSdmceObj wheel4Laplacian μ Fconst ∧
      reducedSdmceObj (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) μ Fb <
        reducedSdmceObj (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) μ
          (Fconst.submatrix Sum.inl id) := by
  dsimp only; set Fb := angleMatrix (regularAngles 4)
  set F := Matrix.fromRows Fb (harmonicExt wheel4Lii wheel4Lib Fb)
  set Fconst : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ u j
  obtain ⟨_, hEfull, hEred, hA⟩ := wheel4_square_energy_and_area
  have hsimp : 6 / ((Real.pi ^ 2 - (Real.pi - 2) ^ 2) / 2) = 3 / (Real.pi - 1) := by
    have hne : Real.pi - 1 ≠ 0 := by linarith [Real.pi_gt_three]
    rw [show (Real.pi ^ 2 - (Real.pi - 2) ^ 2) / 2 = 2 * (Real.pi - 1) by ring]
    field_simp; norm_num
  have hthresh : dirichletEnergy wheel4Laplacian F /
      ((Real.pi ^ 2 - (Real.pi - diskArea (F.submatrix Sum.inl id)) ^ 2) / 2) < μ := by
    rw [hEfull, submatrix_inl_fromRows, hA, hsimp]; exact hμ
  have hdom_full := sdmceObj_lt_const_unit_circle wheel4Laplacian_mulVec_one hu
    (A := fun G : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ ↦ diskArea (G.submatrix Sum.inl id))
    (F₀ := F) (by
      have hsub : Fconst.submatrix Sum.inl id = Matrix.of fun (_ : Fin 4) j ↦ u j := rfl
      rw [hsub, diskArea_const])
    (by rw [submatrix_inl_fromRows, hA]; norm_num)
    (by rw [submatrix_inl_fromRows, hA]; linarith [Real.pi_gt_three]) hthresh
  dsimp only at hdom_full
  have hfull :
      fullDiskSdmceObj wheel4Laplacian μ F < fullDiskSdmceObj wheel4Laplacian μ Fconst := by
    rw [fullDiskSdmceObj_eq_sdmceObj, fullDiskSdmceObj_eq_sdmceObj]; exact hdom_full.2.2
  have hconst_red : dirichletEnergy (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii)
      (Fconst.submatrix Sum.inl id) = 0 := by
    apply dirichletEnergy_const
    exact schurMat_mulVec_one wheel4Lii_posDef.isUnit
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        wheel4Lbb, wheel4Lbi] <;> norm_num)
      (by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, wheel4Lib, wheel4Lii])
  have harea_c : diskAreaDeviation (Fconst.submatrix Sum.inl id) = Real.pi := by
    have hsub : Fconst.submatrix Sum.inl id = Matrix.of fun (_ : Fin 4) j ↦ u j := rfl
    rw [hsub, diskAreaDeviation_const]
  have hred : reducedSdmceObj (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) μ Fb <
      reducedSdmceObj (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) μ
        (Fconst.submatrix Sum.inl id) := by
    rw [reducedSdmceObj_def, reducedSdmceObj_def, hEred, hconst_red, harea_c, diskAreaDeviation_def,
      hA]
    have hdenom : 0 < (Real.pi ^ 2 - (Real.pi - 2) ^ 2) / 2 := by
      rw [show (Real.pi ^ 2 - (Real.pi - 2) ^ 2) / 2 = 2 * (Real.pi - 1) by ring]
      linarith [Real.pi_gt_three]
    have hmul : 6 < μ * ((Real.pi ^ 2 - (Real.pi - 2) ^ 2) / 2) :=
      (div_lt_iff₀ hdenom).mp (by linarith [hsimp, hμ])
    linarith
  exact ⟨hfull, hred⟩

/-- Concrete counterexample on the 5-vertex wheel triangulation `wheel4Laplacian` at `μ = 2`
showing that evaluating the area penalty at an unbound feasible map `f` rather than at `Fstar`
yields a value strictly below `sdmceEstAreaObj wheel4Laplacian Real.pi 2 A Fstar`. -/
theorem sdmceEstAreaObj_unbound_arg_counterexample :
    let A : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ → ℝ := fun G ↦ diskArea (G.submatrix Sum.inl id)
    let Fstar : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) j
    let f : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.fromRows (angleMatrix (regularAngles 4))
        (harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)))
    IsUnitBoundary (Fstar.submatrix Sum.inl id) ∧
      IsUnitBoundary (f.submatrix Sum.inl id) ∧
      dirichletEnergy wheel4Laplacian Fstar - A Fstar + 2 * areaPenalty Real.pi (A f) <
        sdmceEstAreaObj wheel4Laplacian Real.pi 2 A Fstar := by
  dsimp only
  set A : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ → ℝ := fun G ↦ diskArea (G.submatrix Sum.inl id)
  set Fstar : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) j
  set f : Matrix (Fin 4 ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.fromRows (angleMatrix (regularAngles 4))
      (harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)))
  have hFstar_unit : IsUnitBoundary (Fstar.submatrix Sum.inl id) := by
    rw [isUnitBoundary_iff_norm_eq_one]
    intro i
    have hrow : (WithLp.toLp 2 ((Fstar.submatrix Sum.inl id) i) : EuclideanSpace ℝ (Fin 2)) =
        !₂[(1 : ℝ), 0] := rfl
    rw [hrow, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hFstar_dir : dirichletEnergy wheel4Laplacian Fstar = 0 :=
    dirichletEnergy_const wheel4Laplacian_mulVec_one _
  have hFstar_area : A Fstar = 0 := by
    change diskArea (Fstar.submatrix Sum.inl id) = 0
    have hsub : Fstar.submatrix Sum.inl id =
        Matrix.of fun (_ : Fin 4) j ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) j := rfl
    rw [hsub, diskArea_const]
  have hf_area : A f = 2 := by
    change diskArea (f.submatrix Sum.inl id) = 2
    rw [submatrix_inl_fromRows, diskArea_angleMatrix_regularAngles_four]
  refine ⟨hFstar_unit, ?_, ?_⟩
  · simpa [f, submatrix_inl_fromRows] using isUnitBoundary_angleMatrix (regularAngles 4)
  · change dirichletEnergy wheel4Laplacian Fstar - A Fstar + 2 * areaPenalty Real.pi (A f) <
      dirichletEnergy wheel4Laplacian Fstar - A Fstar + 2 * areaPenalty Real.pi (A Fstar)
    rw [hFstar_dir, hFstar_area, hf_area, areaPenalty_def, areaPenalty_def]
    nlinarith [Real.pi_gt_three]

end ReducedAndExistence

end Papers.arxiv_2210_09125
