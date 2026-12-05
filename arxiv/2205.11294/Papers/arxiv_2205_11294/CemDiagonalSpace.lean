module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemBenchmarkHat
public import Papers.arxiv_2205_11294.CemOnlineScheme

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Single-Cell Diagonal Multiscale Space on the Unit Square

Constructs the coupled 1-dimensional 2-continuum CEM-GMsFEM subspace
`singleCellDiagMsSubmodule` on the $1 \times 1$ coarse mesh of $\Omega = (0, 1)^2$ with constant
conductivity $\kappa_i \equiv 10$ and symmetric constant mass exchange $Q_{il} \equiv 1$, proves
nonnegativity, and strict gradient positivity against `benchmarkFineHat` under standard Lean axioms,
supporting the Section 4.4 counterexamples in `arXiv:2205.11294v1`.

## Main declarations

- `Papers.arxiv_2205_11294.diagConstKappa`, `Papers.arxiv_2205_11294.diagConstExch`,
  `Papers.arxiv_2205_11294.diagZeroSamples`: constant symmetric data for the single-cell test.
- `Papers.arxiv_2205_11294.singleCellDiagAuxBasis`,
  `Papers.arxiv_2205_11294.singleCellDiagAuxBasis_ortho`: $R^{(j)}$-orthonormal auxiliary basis.
- `Papers.arxiv_2205_11294.singleCellDiagMsSubmodule`,
  `Papers.arxiv_2205_11294.finrank_singleCellDiagMsSubmodule`: coupled 1-dimensional space
  ($\dim = 1$) and its basis generator `Papers.arxiv_2205_11294.diagBasisFun`.
- `Papers.arxiv_2205_11294.inner_val_q1Hat_diagBasisFun_nonneg`,
  `Papers.arxiv_2205_11294.inner_grad_q1Hat_diagBasisFun_pos`: positivity pairings with
  `benchmarkFineHat`.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 4.3 and Section 4.4 (, lines 1061--1086).

## Formalization notes

- Supports the genuine-carrier witnesses in `Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean`
  and `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

section SingleCellDiagonalSpace

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma valueL_coeFn_eq {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : RichardsSpace D) (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.W1p0.valueL u : EuclideanSpace ℝ (Fin 2) → ℝ) x = TauCeti.W1p.value u.1 x :=
  congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) (TauCeti.W1p0.valueL_apply u)

private lemma valueL_zero (D : Opens (EuclideanSpace ℝ (Fin 2))) :
    (TauCeti.W1p0.valueL (mu := volume) (Omega := D) (p := 2) 0) = 0 :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := D) (p := 2)).map_zero

private lemma grid1_cells (r : Fin 2) :
    (unitSquareUniformGrid 1 Nat.one_pos).cells r = 1 := by
  rw [unitSquareUniformGrid_def, uniformCartesianBoxGrid_cells]

/-- Constant conductivity family $\kappa_i \equiv 10$ for the Section 4.4 counterexample space. -/
def diagConstKappa : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 10

/-- Definitional unfolding of `diagConstKappa`. -/
theorem diagConstKappa_def :
    diagConstKappa = fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦ (10 : ℝ) := by
  rfl

/-- Pointwise evaluation of `diagConstKappa`. -/
@[simp, grind =]
theorem diagConstKappa_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    diagConstKappa i x s = 10 := by
  rfl

/-- Constant symmetric exchange family $Q_{il} \equiv 1$ for the Section 4.4 counterexample
space. -/
def diagConstExch : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ _ _ ↦ 1

/-- Definitional unfolding of `diagConstExch`. -/
theorem diagConstExch_def :
    diagConstExch = fun (_ _ : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) (_ _ : ℝ) ↦ (1 : ℝ) := by
  rfl

/-- Pointwise evaluation of `diagConstExch`. -/
@[simp, grind =]
theorem diagConstExch_apply (i l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) :
    diagConstExch i l x s₁ s₂ = 1 := by
  rfl

/-- `diagConstKappa` satisfies `IsConductivityFamily` with bounds `[10, 10]`. -/
theorem isConductivityFamily_diagConstKappa : IsConductivityFamily diagConstKappa 10 10 :=
  isConductivityFamily_iff.mpr ⟨by norm_num, fun _ ↦ measurable_const,
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- `diagConstExch` satisfies `IsExchangeFamily` with bounds `[1, 1]`. -/
theorem isExchangeFamily_diagConstExch : IsExchangeFamily diagConstExch 1 1 :=
  isExchangeFamily_iff.mpr ⟨zero_lt_one, fun _ _ ↦ measurable_const,
    fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- `diagConstExch` satisfies `IsSymmetricExchange`. -/
theorem isSymmetricExchange_diagConstExch : IsSymmetricExchange diagConstExch :=
  isSymmetricExchange_iff.mpr fun _ _ _ _ _ ↦ rfl

/-- Zero snapshot sample family used to assemble `singleCellDiagMsSubmodule`. -/
def diagZeroSamples : Fin 1 → MultiContinuumSpace 2 unitSquareDomain := fun _ ↦ 0

/-- Definitional unfolding of `diagZeroSamples`. -/
theorem diagZeroSamples_def :
    diagZeroSamples = fun (_ : Fin 1) ↦ (0 : MultiContinuumSpace 2 unitSquareDomain) := by
  rfl

/-- Evaluation of `diagZeroSamples`. -/
@[simp, grind =]
theorem diagZeroSamples_apply (s : Fin 1) : diagZeroSamples s = 0 := by rfl

private lemma grid1_cell_eq_sub (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    unitSquareDomain ≤ (unitSquareUniformGrid 1 Nat.one_pos).cellBox j := by
  intro x hx
  rw [CartesianBoxGrid.mem_cellBox_iff]
  intro r
  have hx' := (mem_unitSquareDomain_iff.mp hx) r
  have hlt : (j r : ℕ) < 1 := lt_of_lt_of_eq (j r).isLt (grid1_cells r)
  have hjr : (j r : ℕ) = 0 := Nat.lt_one_iff.mp hlt
  have hcast : (j r).castSucc = 0 := Fin.ext (by simp [hjr])
  have hsucc : (j r).succ = Fin.last ((unitSquareUniformGrid 1 Nat.one_pos).cells r) :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last, hjr]; rw [grid1_cells])
  rw [hcast, (unitSquareUniformGrid 1 Nat.one_pos).knot_zero r,
    hsucc, (unitSquareUniformGrid 1 Nat.one_pos).knot_last r]
  exact ⟨hx'.1, hx'.2⟩

private lemma grid1_over_eq_sub :
    unitSquareDomain ≤
      (unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 :=
  (grid1_cell_eq_sub _).trans
    (((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_oversampledBox_iff _ _ 0).mpr
      ((unitSquareUniformGrid 1 Nat.one_pos).mem_oversampledIndices_self _ 0))

private lemma grid1_cellIndex_eq
    (j₁ j₂ : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) : j₁ = j₂ := by
  ext r
  have h1 : (j₁ r : ℕ) < 1 := lt_of_lt_of_eq (j₁ r).isLt (grid1_cells r)
  have h2 : (j₂ r : ℕ) < 1 := lt_of_lt_of_eq (j₂ r).isLt (grid1_cells r)
  omega

private lemma grid1_extend_cell_unit (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex)
    (u : RichardsSpace unitSquareDomain) :
    TauCeti.W1p0.extendByZeroL ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)
      (TauCeti.W1p0.extendByZeroL (grid1_cell_eq_sub j) u) = u :=
  (TauCeti.W1p0.extendByZeroL_extendByZeroL _ _ u).trans (TauCeti.W1p0.extendByZeroL_self u)

private lemma grid1_extend_over_unit (u : RichardsSpace unitSquareDomain) :
    TauCeti.W1p0.extendByZeroL
        ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0)
        (TauCeti.W1p0.extendByZeroL grid1_over_eq_sub u) = u :=
  (TauCeti.W1p0.extendByZeroL_extendByZeroL _ _ u).trans (TauCeti.W1p0.extendByZeroL_self u)

private def diagPair {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : RichardsSpace D) :
    MultiContinuumSpace 2 D := WithLp.toLp 2 fun _ ↦ u

@[simp] private lemma diagPair_apply {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : RichardsSpace D)
    (i : Fin 2) : diagPair u i = u := rfl

private def hatCell (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    LocalContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).cellBox j) :=
  WithLp.toLp 2 fun _ ↦
    (TauCeti.W1p0.extendByZeroL (grid1_cell_eq_sub j) benchmarkFineHat :
      TauCeti.W1p volume ((unitSquareUniformGrid 1 Nat.one_pos).cellBox j) 2)

private lemma hatCell_ext_l2 (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    extendMultiContinuumL2ByZeroL ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)
        (localMultiContinuumValueL (hatCell j)) =
      multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat) := by
  let w : MultiContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).cellBox j) :=
    diagPair (TauCeti.W1p0.extendByZeroL (grid1_cell_eq_sub j) benchmarkFineHat)
  have hloc :
      localMultiContinuumValueL (hatCell j) =
        multiContinuumValueL 2 ((unitSquareUniformGrid 1 Nat.one_pos).cellBox j) w := by
    refine PiLp.ext fun i ↦ ?_
    exact (localMultiContinuumValueL_apply (hatCell j) i).trans
      (multiContinuumValueL_apply w i).symm
  have hmc :
      extendMultiContinuumByZeroL ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j) w =
        diagPair benchmarkFineHat := by
    refine PiLp.ext fun i ↦ ?_
    exact (extendMultiContinuumByZeroL_apply
        ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j) w i).trans
      ((congrArg (TauCeti.W1p0.extendByZeroL _) (diagPair_apply _ i)).trans
        ((grid1_extend_cell_unit j benchmarkFineHat).trans
          (diagPair_apply benchmarkFineHat i).symm))
  exact (congrArg (extendMultiContinuumL2ByZeroL
      ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)) hloc).trans
    ((multiContinuumValueL_extendMultiContinuumByZeroL _ w).symm.trans
      (congrArg (multiContinuumValueL 2 unitSquareDomain) hmc))

private lemma localCoupledWeightForm_eq_l2_loc {d N : ℕ} {a b : Fin d → ℝ}
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (j : G.CellIndex) (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledWeightForm hκ G j u p v =
      localCoupledWeightL2Form hκ G j u
        (localMultiContinuumValueL p) (localMultiContinuumValueL v) := by
  rw [localCoupledWeightForm_apply, localCoupledWeightL2Form_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localSpectralWeightForm_apply, localMultiContinuumValueL_apply,
    localMultiContinuumValueL_apply]

private lemma hatCell_mass_eq_l2 (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    sampleLocalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
        (localMultiContinuumValueL (hatCell j)) (localMultiContinuumValueL (hatCell j)) =
      sampleLocalMassH1Form isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
        (hatCell j) (hatCell j) := by
  have hL := sampleLocalMassForm_apply isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
    (localMultiContinuumValueL (hatCell j)) (localMultiContinuumValueL (hatCell j))
  have hR := sampleLocalMassH1Form_apply isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
    (hatCell j) (hatCell j)
  refine hL.trans ((Finset.sum_congr rfl fun s _ ↦ congrArg (steadySampleWeight s * ·)
    (localCoupledWeightForm_eq_l2_loc isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) j
      (restrictMultiContinuumL ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)
        (diagZeroSamples s))
      (hatCell j) (hatCell j)).symm).trans hR.symm)

private lemma hatCell_l2_ne_zero (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    localMultiContinuumValueL (hatCell j) ≠ 0 := by
  intro h0
  have h0' : extendMultiContinuumL2ByZeroL
      ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)
      (localMultiContinuumValueL (hatCell j)) = 0 := by
    rw [h0]
    exact (extendMultiContinuumL2ByZeroL (N := 2)
      ((unitSquareUniformGrid 1 Nat.one_pos).cellBox_le_openBox j)).map_zero
  have h := congrArg (fun z : MultiContinuumL2 2 unitSquareDomain ↦ z 0)
    ((hatCell_ext_l2 j).symm.trans h0')
  rw [multiContinuumValueL_apply_eq_valueL, diagPair_apply, PiLp.zero_apply] at h
  exact benchmarkFineHat_ne_zero
    (w1p0_valueL_injective unitSquareDomain (h.trans (valueL_zero unitSquareDomain).symm))

private lemma hatCell_mass_pos (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    0 < sampleLocalMassH1Form isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
      (hatCell j) (hatCell j) := by
  obtain ⟨cR, hcR_pos, hcR⟩ := isCoercive_sampleLocalMassForm (by decide : 0 < 2) Nat.one_pos
    isConductivityFamily_diagConstKappa (unitSquareUniformGrid 1 Nat.one_pos) j
    diagZeroSamples steadySampleWeight_pos
  have hnorm_pos : 0 < ‖localMultiContinuumValueL (hatCell j)‖ :=
    norm_pos_iff.mpr (hatCell_l2_ne_zero j)
  have hle := hcR (localMultiContinuumValueL (hatCell j))
  exact (hatCell_mass_eq_l2 j) ▸
    lt_of_lt_of_le (mul_pos (mul_pos hcR_pos hnorm_pos) hnorm_pos) hle

private def hatNormFactor (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) : ℝ :=
  (Real.sqrt (sampleLocalMassH1Form isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
    (hatCell j) (hatCell j)))⁻¹

private lemma hatNormFactor_pos (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) :
    0 < hatNormFactor j :=
  inv_pos.mpr (Real.sqrt_pos.mpr (hatCell_mass_pos j))

/-- Diagonal single-mode auxiliary basis function on the $1 \times 1$ unit-square coarse mesh. -/
def singleCellDiagAuxBasis (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) (_ : Fin 1) :
    LocalContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).cellBox j) :=
  hatNormFactor j • hatCell j

private lemma inv_sqrt_mul_self {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1 := by
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']

/-- Orthonormality of `singleCellDiagAuxBasis` under `sampleLocalMassH1Form`. -/
theorem singleCellDiagAuxBasis_ortho (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex)
    (k l : Fin 1) :
    sampleLocalMassH1Form isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
      (singleCellDiagAuxBasis j k) (singleCellDiagAuxBasis j l) = if k = l then 1 else 0 := by
  rw [Subsingleton.elim k 0, Subsingleton.elim l 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  let B := sampleLocalMassH1Form isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) j diagZeroSamples steadySampleWeight
  change B (hatNormFactor j • hatCell j) (hatNormFactor j • hatCell j) = 1
  rw [B.map_smul₂, (B _).map_smul, smul_eq_mul, smul_eq_mul]
  exact inv_sqrt_mul_self (hatCell_mass_pos j)

/-- Coupled 1-dimensional 2-continuum `multiscaleSubmodule` on the $1 \times 1$ unit-square grid
with `diagConstKappa` and `diagConstExch`. -/
def singleCellDiagMsSubmodule : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain) :=
  multiscaleSubmodule (by decide) Nat.one_pos isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight_pos
    singleCellDiagAuxBasis_ortho 0

/-- Definitional unfolding of `singleCellDiagMsSubmodule`. -/
theorem singleCellDiagMsSubmodule_def :
    singleCellDiagMsSubmodule =
      multiscaleSubmodule (by decide) Nat.one_pos isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight_pos
        singleCellDiagAuxBasis_ortho 0 := by
  rfl

/-- Finite-dimensionality of `singleCellDiagMsSubmodule`. -/
instance instFiniteDimensionalSingleCellDiagMsSubmodule :
    FiniteDimensional ℝ singleCellDiagMsSubmodule := by
  rw [singleCellDiagMsSubmodule_def]
  exact inferInstance

/-- Completeness of `singleCellDiagMsSubmodule`. -/
instance instCompleteSpaceSingleCellDiagMsSubmodule :
    CompleteSpace singleCellDiagMsSubmodule :=
  (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

private def psiLoc :
    MultiContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) :=
  localCemBasisFun (by decide) Nat.one_pos isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight_pos
    singleCellDiagAuxBasis_ortho 0 (unitSquareUniformGrid 1 Nat.one_pos).originCell 0

/-- Unique global CEM-GMsFEM basis generator spanning `singleCellDiagMsSubmodule`. -/
def diagBasisFun : MultiContinuumSpace 2 unitSquareDomain :=
  globalCemBasisFun (by decide) Nat.one_pos isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight_pos
    singleCellDiagAuxBasis_ortho 0 (unitSquareUniformGrid 1 Nat.one_pos).originCell 0

private lemma diagBasisFun_eq_extend :
    diagBasisFun = extendMultiContinuumByZeroL
      ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) psiLoc := by
  rw [diagBasisFun, globalCemBasisFun_def]; rfl

private lemma extend_psiLoc_zero :
    TauCeti.W1p0.extendByZeroL
        ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) (psiLoc 0) = diagBasisFun 0 :=
  (extendMultiContinuumByZeroL_apply _ psiLoc 0).symm.trans
    (congrArg (fun z : MultiContinuumSpace 2 _ ↦ z 0) diagBasisFun_eq_extend.symm)

private lemma globalAuxBasis_diag_eq :
    globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 =
      hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell •
        multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat) := by
  rw [globalAuxBasisL2_def, singleCellDiagAuxBasis,
    (localMultiContinuumValueL (N := 2)).map_smul,
    (extendMultiContinuumL2ByZeroL _).map_smul, hatCell_ext_l2]

private lemma globalAuxBasis_diag_comp (i : Fin 2) :
    globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 i =
      hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell •
        TauCeti.W1p0.valueL benchmarkFineHat := by
  rw [globalAuxBasis_diag_eq, PiLp.smul_apply, multiContinuumValueL_apply_eq_valueL,
    diagPair_apply]

private lemma globalAuxBasis_diag_comp_eq
    (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) (k : Fin 1) :
    globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis j k 0 =
      globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis j k 1 := by
  rw [grid1_cellIndex_eq j (unitSquareUniformGrid 1 Nat.one_pos).originCell,
    Subsingleton.elim k 0, globalAuxBasis_diag_comp 0, globalAuxBasis_diag_comp 1]

private def swapMC {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : MultiContinuumSpace 2 D) :
    MultiContinuumSpace 2 D :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u 1 else u 0

private lemma swapMC_zero {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : MultiContinuumSpace 2 D) :
    swapMC u 0 = u 1 := rfl

private lemma swapMC_one {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : MultiContinuumSpace 2 D) :
    swapMC u 1 = u 0 := rfl

private lemma extend_swapMC {D Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hD : D ≤ Ω)
    (u : MultiContinuumSpace 2 D) :
    extendMultiContinuumByZeroL hD (swapMC u) = swapMC (extendMultiContinuumByZeroL hD u) := by
  refine PiLp.ext fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · exact (extendMultiContinuumByZeroL_apply hD (swapMC u) 0).trans
      ((congrArg (TauCeti.W1p0.extendByZeroL hD) (swapMC_zero u)).trans
        ((extendMultiContinuumByZeroL_apply hD u 1).symm.trans
          (swapMC_zero (extendMultiContinuumByZeroL hD u)).symm))
  · exact (extendMultiContinuumByZeroL_apply hD (swapMC u) 1).trans
      ((congrArg (TauCeti.W1p0.extendByZeroL hD) (swapMC_one u)).trans
        ((extendMultiContinuumByZeroL_apply hD u 0).symm.trans
          (swapMC_one (extendMultiContinuumByZeroL hD u)).symm))

private lemma massForm_swapMC (w : MultiContinuumSpace 2 unitSquareDomain)
    (j : (unitSquareUniformGrid 1 Nat.one_pos).CellIndex) (k : Fin 1) :
    sampleGlobalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
        (multiContinuumValueL 2 unitSquareDomain (swapMC w))
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis j k) =
      sampleGlobalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
        (multiContinuumValueL 2 unitSquareDomain w)
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis j k) := by
  simp only [sampleGlobalMassForm_apply, Fin.sum_univ_one, steadySampleWeight_apply, one_mul,
    globalCoupledWeightL2Form_apply, Fin.sum_univ_two, tildeConductivity_apply,
    diagConstKappa_apply, multiContinuumValueL_apply, swapMC_zero, swapMC_one,
    ← globalAuxBasis_diag_comp_eq j k]
  ring

private lemma exchange_swapMC (u w : MultiContinuumSpace 2 unitSquareDomain) (i : Fin 2) :
    richardsExchangeIntegral diagConstExch unitSquareDomain i u (swapMC w) (swapMC w i) =
      richardsExchangeIntegral diagConstExch unitSquareDomain (if i = 0 then 1 else 0) u w
        (w (if i = 0 then 1 else 0)) := by
  rcases fin2_cases i with rfl | rfl <;>
    · simp only [richardsExchangeIntegral_def, Fin.sum_univ_two, swapMC_zero, swapMC_one]
      exact add_comm _ _

private lemma kappa10_diffusionIntegral {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (i : Fin 2) (s u v : RichardsSpace Ω) :
    richardsDiffusionIntegral diagConstKappa Ω i s u v =
      10 * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ := by
  rw [richardsDiffusionIntegral_def]
  simp only [diagConstKappa_apply, integral_const_mul, ← L2.inner_def]

private lemma energyForm_swapMC (w : MultiContinuumSpace 2 unitSquareDomain) :
    sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight (swapMC w) (swapMC w) =
      sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight w w := by
  have h1 := (sampleGlobalEnergyForm_apply isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight (swapMC w) (swapMC w)).trans
    ((Fin.sum_univ_one _).trans ((congrArg (· * _) (steadySampleWeight_apply 0)).trans
      ((one_mul _).trans (coupledRichardsForm_apply isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain (diagZeroSamples 0)
        (swapMC w) (swapMC w)))))
  have h2 := (sampleGlobalEnergyForm_apply isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight w w).trans
    ((Fin.sum_univ_one _).trans ((congrArg (· * _) (steadySampleWeight_apply 0)).trans
      ((one_mul _).trans (coupledRichardsForm_apply isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain (diagZeroSamples 0) w w))))
  rw [h1, h2, Fin.sum_univ_two, Fin.sum_univ_two,
    exchange_swapMC (diagZeroSamples 0) w 0, exchange_swapMC (diagZeroSamples 0) w 1,
    kappa10_diffusionIntegral 0, kappa10_diffusionIntegral 1,
    kappa10_diffusionIntegral 0, kappa10_diffusionIntegral 1]
  have hs0 : swapMC w 0 = w 1 := rfl
  have hs1 : swapMC w 1 = w 0 := rfl
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hs0, hs1]
  ring

private lemma psiLoc_diag : psiLoc 0 = psiLoc 1 := by
  have hmin := localCemBasisFun_isLocalCemMinimizer (by decide) Nat.one_pos
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  have hmin' := (isLocalCemMinimizer_iff isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 psiLoc).mp hmin
  have hswap_min : IsLocalCemMinimizer isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
      steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 (swapMC psiLoc) := by
    refine (isLocalCemMinimizer_iff isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
      steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 (swapMC psiLoc)).mpr ⟨?_, ?_⟩
    · refine (isPhiOrthogonal_iff isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
        singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
        (extendMultiContinuumByZeroL
          ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
            (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) (swapMC psiLoc))).mpr
        fun j' k' ↦ ?_
      have ho := (isPhiOrthogonal_iff isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
        singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 _).mp
        hmin'.1 j' k'
      exact (congrArg (sampleGlobalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight ·
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis j' k'))
        (congrArg (multiContinuumValueL 2 unitSquareDomain)
          (extend_swapMC _ psiLoc))).trans
        ((massForm_swapMC (extendMultiContinuumByZeroL _ psiLoc) j' k').trans ho)
    · intro w hw
      have ho : IsPhiOrthogonal isConductivityFamily_diagConstKappa
          (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
          singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
          (extendMultiContinuumByZeroL _ w) := hw
      have hs := (congrArg (fun z ↦ sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight z z)
        (extend_swapMC ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) psiLoc)).trans
        (energyForm_swapMC (extendMultiContinuumByZeroL _ psiLoc))
      exact hs.trans_le (hmin'.2 w ho)
  have huniq := (existsUnique_localCemMinimizer (by decide) Nat.one_pos
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0).unique hswap_min hmin
  have h0 := congrArg (fun z : MultiContinuumSpace 2 _ ↦ z 0) huniq.symm
  exact h0.trans (swapMC_zero psiLoc)

/-- Equal-component symmetry `diagBasisFun 0 = diagBasisFun 1` in `singleCellDiagMsSubmodule`. -/
theorem diagBasisFun_diag : diagBasisFun 0 = diagBasisFun 1 := by
  rw [diagBasisFun_eq_extend,
    extendMultiContinuumByZeroL_apply
      ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) psiLoc 0,
    extendMultiContinuumByZeroL_apply
      ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) psiLoc 1,
    psiLoc_diag]

/-- Membership of `diagBasisFun` in `singleCellDiagMsSubmodule`. -/
theorem diagBasisFun_mem_singleCellDiagMsSubmodule : diagBasisFun ∈ singleCellDiagMsSubmodule := by
  rw [singleCellDiagMsSubmodule_def, multiscaleSubmodule_def]
  exact Submodule.subset_span ⟨(unitSquareUniformGrid 1 Nat.one_pos).originCell, 0, rfl⟩

/-- Every element of `singleCellDiagMsSubmodule` is a scalar multiple of `diagBasisFun`. -/
theorem mem_singleCellDiagMsSubmodule_iff (v : MultiContinuumSpace 2 unitSquareDomain) :
    v ∈ singleCellDiagMsSubmodule ↔ ∃ c : ℝ, c • diagBasisFun = v := by
  rw [singleCellDiagMsSubmodule_def, multiscaleSubmodule_def]
  have hset : {w | ∃ j k, w = globalCemBasisFun (by decide) Nat.one_pos
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
      steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0 j k} =
      ({diagBasisFun} : Set (MultiContinuumSpace 2 unitSquareDomain)) := by
    ext w; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; constructor
    · rintro ⟨j, k, rfl⟩
      rw [grid1_cellIndex_eq j (unitSquareUniformGrid 1 Nat.one_pos).originCell,
        Subsingleton.elim k 0]; rfl
    · rintro rfl; exact ⟨(unitSquareUniformGrid 1 Nat.one_pos).originCell, 0, rfl⟩
  rw [hset, Submodule.mem_span_singleton]

/-- Dimension $\dim(\mathbf{V}_{\mathrm{ms}}) = 1$ for `singleCellDiagMsSubmodule`. -/
theorem finrank_singleCellDiagMsSubmodule :
    Module.finrank ℝ singleCellDiagMsSubmodule = 1 := by
  rw [singleCellDiagMsSubmodule_def, finrank_multiscaleSubmodule]
  have hcard : Fintype.card (unitSquareUniformGrid 1 Nat.one_pos).CellIndex = 1 := by
    rw [CartesianBoxGrid.card_cellIndex, Fin.prod_univ_two, grid1_cells 0, grid1_cells 1, mul_one]
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, one_mul]

/-- Equal-component symmetry `v 0 = v 1` for every `v ∈ singleCellDiagMsSubmodule`. -/
theorem singleCellDiagMsSubmodule_eq_comps {v : MultiContinuumSpace 2 unitSquareDomain}
    (hv : v ∈ singleCellDiagMsSubmodule) : v 0 = v 1 := by
  obtain ⟨c, hc⟩ := (mem_singleCellDiagMsSubmodule_iff v).mp hv
  have hm0 : v 0 = c • diagBasisFun 0 :=
    congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z 0) hc.symm
  have hm1 : v 1 = c • diagBasisFun 1 :=
    congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z 1) hc.symm
  exact (hm0.trans (congrArg (c • ·) diagBasisFun_diag)).trans hm1.symm

/-- Nonvanishing of the $L^2((0, 1)^2)$ value of `diagBasisFun 0`. -/
theorem diagBasisFun_zero_val_ne_zero : TauCeti.W1p0.valueL (diagBasisFun 0) ≠ 0 := by
  have hproj := globalAuxProj_multiContinuumValueL_globalCemBasisFun (by decide) Nat.one_pos
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  change globalAuxProj isConductivityFamily_diagConstKappa (unitSquareUniformGrid 1 Nat.one_pos)
    diagZeroSamples steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis
    (multiContinuumValueL 2 unitSquareDomain diagBasisFun) =
    globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 at hproj
  intro h0
  have hv0 : multiContinuumValueL 2 unitSquareDomain diagBasisFun = 0 := by
    refine PiLp.ext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl
    · rw [multiContinuumValueL_apply_eq_valueL, h0, PiLp.zero_apply]
    · rw [multiContinuumValueL_apply_eq_valueL, ← diagBasisFun_diag, h0, PiLp.zero_apply]
  rw [hv0, (globalAuxProj isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
    singleCellDiagAuxBasis).map_zero] at hproj
  have hnorm := sampleGlobalMassForm_globalAuxBasisL2 isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
    singleCellDiagAuxBasis_ortho (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hnorm
  rw [← hproj, (sampleGlobalMassForm isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight).map_zero,
    zero_apply] at hnorm
  exact one_ne_zero hnorm.symm

/-- Nonvanishing `diagBasisFun 0 ≠ 0`. -/
theorem diagBasisFun_zero_ne_zero : diagBasisFun 0 ≠ 0 := fun h ↦
  diagBasisFun_zero_val_ne_zero
    ((congrArg TauCeti.W1p0.valueL h).trans (valueL_zero unitSquareDomain))

private lemma energyForm_diag_pair {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hle : D ≤ unitSquareDomain) (u v : RichardsSpace D) :
    sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight (extendMultiContinuumByZeroL hle (diagPair u))
        (extendMultiContinuumByZeroL hle (diagPair v)) =
      20 * ⟪TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hle u).1,
        TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hle v).1⟫_ℝ := by
  have hext : extendMultiContinuumByZeroL hle (diagPair u) 0 =
      extendMultiContinuumByZeroL hle (diagPair u) 1 :=
    (extendMultiContinuumByZeroL_apply hle (diagPair u) 0).trans
      (extendMultiContinuumByZeroL_apply hle (diagPair u) 1).symm
  have hex0 : ∀ (i : Fin 2) (w : RichardsSpace unitSquareDomain),
      richardsExchangeIntegral diagConstExch unitSquareDomain i
        (diagZeroSamples 0) (extendMultiContinuumByZeroL hle (diagPair u)) w = 0 := fun i w ↦ by
    rw [richardsExchangeIntegral_def, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> simp [hext]
  simp only [sampleGlobalEnergyForm_apply, Fin.sum_univ_one, steadySampleWeight_apply, one_mul,
    coupledRichardsForm_apply, Fin.sum_univ_two, hex0, add_zero,
    richardsDiffusionIntegral_def, diagConstKappa_apply, extendMultiContinuumByZeroL_apply,
    diagPair_apply, integral_const_mul, ← L2.inner_def]
  ring

private def posPartR {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : RichardsSpace D) :
    RichardsSpace D :=
  ⟨TauCeti.W1p.posPart (by norm_num) u.1, TauCeti.W1p.posPart_mem_w1p0Submodule (by norm_num) u.2⟩

private lemma value_posPartR_ae {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : RichardsSpace D) :
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (posPartR u).1 x = max (TauCeti.W1p.value u.1 x) 0 := by
  have h := TauCeti.W1p.value_posPartAbove_ae (mu := volume) (Omega := D) (p := 2)
    (by norm_num) le_rfl u.1
  rw [TauCeti.W1p.posPartAbove_zero] at h
  have hval : (posPartR u).1 = TauCeti.W1p.posPart (by norm_num) u.1 := rfl
  exact h.mono fun x hx ↦ by dsimp only at hx; rw [hval]; simpa only [sub_zero] using hx

private lemma value_extend_posPartR_ae {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hle : D ≤ unitSquareDomain) (hsub : unitSquareDomain ≤ D) (u : RichardsSpace D) :
    ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle (posPartR u)).1 x =
        max (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 x) 0 := by
  have hD1 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
    (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ D.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hle) (TauCeti.W1p.value (posPartR u).1))
  have hD2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
    (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ D.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hle) (TauCeti.W1p.value u.1))
  have hD3 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
    (value_posPartR_ae u)
  filter_upwards [hD1, hD2, hD3] with x h1 h2 h3
  rw [TauCeti.W1p0.value_extendByZeroL hle (posPartR u), TauCeti.W1p0.value_extendByZeroL hle u,
    h1, h2]
  exact h3

private lemma norm_grad_posPartR_le {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : RichardsSpace D) :
    ‖TauCeti.W1p.gradient (posPartR u).1‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (posPartR u).1,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.1]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Lp.memLp (TauCeti.W1p.gradient u.1)).norm.integrable_sq ?_
  filter_upwards [TauCeti.W1p.gradient_posPart_ae (mu := volume) (Omega := D) (p := 2)
    (by norm_num) u.1] with x hx
  change ‖TauCeti.W1p.gradient (posPartR u).1 x‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.1 x‖ ^ 2
  have hval : (posPartR u).1 = TauCeti.W1p.posPart (by norm_num) u.1 := rfl
  rw [hval, hx]
  by_cases hxp : x ∈ {y | 0 < TauCeti.W1p.value u.1 y}
  · rw [indicator_of_mem hxp]
  · rw [indicator_of_notMem hxp, norm_zero, sq, zero_mul]; exact sq_nonneg _

private lemma posPart_mass_ge_of_diag {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hle : D ≤ unitSquareDomain) (u uPos : RichardsSpace D)
    (hae : ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle uPos).1 x =
        max (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 x) 0) :
    sampleGlobalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
        (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle (diagPair u)))
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) ≤
      sampleGlobalMassForm isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
        (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle (diagPair uPos)))
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) := by
  let M := sampleGlobalMassForm isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
  let g0 := globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  let vPos := multiContinuumValueL 2 unitSquareDomain
    (extendMultiContinuumByZeroL hle (diagPair uPos))
  let vOrig := multiContinuumValueL 2 unitSquareDomain
    (extendMultiContinuumByZeroL hle (diagPair u))
  have hsub_eq : M vPos g0 - M vOrig g0 = M (vPos - vOrig) g0 := by
    rw [← sub_apply, ← M.map_sub]
  rw [← sub_nonneg]
  change 0 ≤ M vPos g0 - M vOrig g0
  rw [hsub_eq, sampleGlobalMassForm_apply, Fin.sum_univ_one, steadySampleWeight_apply, one_mul,
    globalCoupledWeightL2Form_apply]
  refine Finset.sum_nonneg fun i _ ↦ integral_nonneg_of_ae ?_
  have hc1 : extendMultiContinuumByZeroL hle (diagPair uPos) i =
      TauCeti.W1p0.extendByZeroL hle uPos :=
    (extendMultiContinuumByZeroL_apply hle (diagPair uPos) i).trans
      (congrArg (TauCeti.W1p0.extendByZeroL hle) (diagPair_apply uPos i))
  have hc2 : extendMultiContinuumByZeroL hle (diagPair u) i =
      TauCeti.W1p0.extendByZeroL hle u :=
    (extendMultiContinuumByZeroL_apply hle (diagPair u) i).trans
      (congrArg (TauCeti.W1p0.extendByZeroL hle) (diagPair_apply u i))
  have hpos_i : ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ (vPos - vOrig) i x := by
    have hv_sub : (vPos - vOrig) i =
        TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle uPos).1 -
          TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 := by
      have h1 : vPos i = TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle uPos).1 :=
        (multiContinuumValueL_apply _ i).trans
          (congrArg (fun z : RichardsSpace unitSquareDomain ↦ TauCeti.W1p.value z.1) hc1)
      have h2 : vOrig i = TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 :=
        (multiContinuumValueL_apply _ i).trans
          (congrArg (fun z : RichardsSpace unitSquareDomain ↦ TauCeti.W1p.value z.1) hc2)
      rw [← h1, ← h2]; rfl
    have hcoe_sub : ((vPos - vOrig) i : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
        (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle uPos).1 :
          EuclideanSpace ℝ (Fin 2) → ℝ) -
        (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 :
          EuclideanSpace ℝ (Fin 2) → ℝ) := by
      filter_upwards [Lp.coeFn_sub
        (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle uPos).1)
        (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1)] with x hx
      exact (congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) hv_sub).trans hx
    filter_upwards [hae, hcoe_sub] with x hmax hsub
    rw [hsub, Pi.sub_apply, hmax]
    linarith [le_max_left (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hle u).1 x) 0]
  have hg0_lp : g0 i =
      hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell •
        TauCeti.W1p0.valueL benchmarkFineHat :=
    globalAuxBasis_diag_comp i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Subset.rfl
      (ae_coarseGradLowerBound_le (by decide : 0 < 2) (unitSquareUniformGrid 1 Nat.one_pos)),
    hpos_i, value_benchmarkFineHat_nonneg_ae,
    Lp.coeFn_smul (hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell)
      (TauCeti.W1p0.valueL benchmarkFineHat)] with x hcg hdx hq hsm
  have hg0 : g0 i x =
      hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell *
        TauCeti.W1p.value benchmarkFineHat.1 x := by
    have harg := congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) hg0_lp
    refine harg.trans (hsm.trans ?_)
    change hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell *
      (TauCeti.W1p0.valueL benchmarkFineHat : EuclideanSpace ℝ (Fin 2) → ℝ) x = _
    rw [valueL_coeFn_eq]
  have htc : 0 ≤ tildeConductivity diagConstKappa (unitSquareUniformGrid 1 Nat.one_pos) i x
      (TauCeti.W1p.value (diagZeroSamples 0 i).1 x) := by
    rw [tildeConductivity_apply, diagConstKappa_apply]
    exact mul_nonneg (by norm_num) (coarseGradSumSq_nonneg _ x)
  have hfq : 0 ≤ g0 i x := hg0 ▸ mul_nonneg (hatNormFactor_pos _).le hq
  exact mul_nonneg (mul_nonneg htc hdx) hfq

private lemma one_le_mass_posPart_psiLoc :
    1 ≤ sampleGlobalMassForm isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
      (multiContinuumValueL 2 unitSquareDomain
        (extendMultiContinuumByZeroL
          ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
            (unitSquareUniformGrid 1 Nat.one_pos).originCell 0)
          (diagPair (posPartR (psiLoc 0)))))
      (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) := by
  have hmin := (isLocalCemMinimizer_iff isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 psiLoc).mp
    (localCemBasisFun_isLocalCemMinimizer (by decide) Nat.one_pos
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
      steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0)
  have hpsi_diag : psiLoc = diagPair (psiLoc 0) := by
    refine PiLp.ext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · rfl
    · exact psiLoc_diag.symm
  have h1_eq : sampleGlobalMassForm isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
      (multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL
        ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) (diagPair (psiLoc 0))))
      (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) = 1 := by
    rw [← hpsi_diag]
    have ho := (isPhiOrthogonal_iff isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
      singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 _).mp
      hmin.1 (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
    exact ho.trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  exact h1_eq.symm.trans_le (posPart_mass_ge_of_diag
    ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) (psiLoc 0) (posPartR (psiLoc 0))
    (value_extend_posPartR_ae ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) grid1_over_eq_sub (psiLoc 0)))

private lemma scale_diag_energyForm {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hle : D ≤ unitSquareDomain) (α : ℝ) (u : RichardsSpace D) :
    sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight (extendMultiContinuumByZeroL hle (α⁻¹ • diagPair u))
        (extendMultiContinuumByZeroL hle (α⁻¹ • diagPair u)) =
      α⁻¹ * (α⁻¹ * (20 * ‖TauCeti.W1p.gradient u.1‖ ^ 2)) := by
  have he1 : extendMultiContinuumByZeroL hle (α⁻¹ • diagPair u) =
      α⁻¹ • extendMultiContinuumByZeroL hle (diagPair u) :=
    (extendMultiContinuumByZeroL hle).map_smul α⁻¹ (diagPair u)
  let E := sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
  change E (extendMultiContinuumByZeroL hle (α⁻¹ • diagPair u))
    (extendMultiContinuumByZeroL hle (α⁻¹ • diagPair u)) = _
  rw [he1, E.map_smul₂, (E _).map_smul, smul_eq_mul, smul_eq_mul, energyForm_diag_pair hle u u,
    real_inner_self_eq_norm_sq, TauCeti.W1p0.norm_gradient_extendByZeroL]

private lemma unscaled_diag_energyForm {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hle : D ≤ unitSquareDomain) (u : RichardsSpace D) :
    sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight (extendMultiContinuumByZeroL hle (diagPair u))
        (extendMultiContinuumByZeroL hle (diagPair u)) =
      20 * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
  rw [energyForm_diag_pair hle u u, real_inner_self_eq_norm_sq,
    TauCeti.W1p0.norm_gradient_extendByZeroL]

private lemma value_smul_ae (c : ℝ) (u : RichardsSpace unitSquareDomain) :
    ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (c • u).1 x = c * TauCeti.W1p.value u.1 x := by
  have hsm1 : TauCeti.W1p0.valueL (c • u) = c • TauCeti.W1p0.valueL u :=
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitSquareDomain) (p := 2)).map_smul c u
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value u.1)] with x hsm
  have harg := congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) hsm1
  rw [valueL_coeFn_eq (c • u) x, TauCeti.W1p0.valueL_apply] at harg
  exact harg.trans hsm

private lemma value_psiLoc_nonneg_ae :
    ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value (diagBasisFun 0).1 x := by
  let hle : (unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 ≤ unitSquareDomain :=
    (unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  let u1 := psiLoc 0
  let uPos := posPartR u1
  let wPos : MultiContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) := diagPair uPos
  let g0 := globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  let α : ℝ := sampleGlobalMassForm isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
    (multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL hle wPos)) g0
  have h1_le_α : 1 ≤ α := one_le_mass_posPart_psiLoc
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one h1_le_α
  let w : MultiContinuumSpace 2 ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) := α⁻¹ • wPos
  have hphi_w : IsPhiOrthogonal isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
      singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
      (extendMultiContinuumByZeroL hle w) := by
    refine (isPhiOrthogonal_iff isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
      singleCellDiagAuxBasis (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 _).mpr
        fun j' k' ↦ ?_
    rw [grid1_cellIndex_eq j' (unitSquareUniformGrid 1 Nat.one_pos).originCell,
      Subsingleton.elim k' 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsm1 : extendMultiContinuumByZeroL hle w = α⁻¹ • extendMultiContinuumByZeroL hle wPos :=
      (extendMultiContinuumByZeroL hle).map_smul α⁻¹ wPos
    have hsm2 : multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL hle w) =
        α⁻¹ • multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL hle wPos) :=
      (congrArg (multiContinuumValueL 2 unitSquareDomain) hsm1).trans
        ((multiContinuumValueL 2 unitSquareDomain).map_smul α⁻¹ _)
    let M := sampleGlobalMassForm isConductivityFamily_diagConstKappa
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
    change M (multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL hle w)) g0 = 1
    rw [hsm2, M.map_smul₂, smul_eq_mul]
    exact inv_mul_cancel₀ hα_pos.ne'
  have hmin := localCemBasisFun_isLocalCemMinimizer (by decide) Nat.one_pos
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  have hmin' := (isLocalCemMinimizer_iff isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 psiLoc).mp hmin
  have henergy_le : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
      (extendMultiContinuumByZeroL hle w) (extendMultiContinuumByZeroL hle w) ≤
      sampleGlobalEnergyForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle psiLoc) (extendMultiContinuumByZeroL hle psiLoc) := by
    have hpsi_diag : psiLoc = diagPair u1 := by
      refine PiLp.ext fun i ↦ ?_
      rcases fin2_cases i with rfl | rfl
      · rfl
      · exact psiLoc_diag.symm
    have hL : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle w) (extendMultiContinuumByZeroL hle w) =
        α⁻¹ * (α⁻¹ * (20 * ‖TauCeti.W1p.gradient uPos.1‖ ^ 2)) :=
      scale_diag_energyForm hle α uPos
    have hR : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle psiLoc) (extendMultiContinuumByZeroL hle psiLoc) =
        20 * ‖TauCeti.W1p.gradient u1.1‖ ^ 2 :=
      (congrArg (fun z ↦ sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle z) (extendMultiContinuumByZeroL hle z))
        hpsi_diag).trans (unscaled_diag_energyForm hle u1)
    have hinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
    have hinv_le1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_α
    have hinv_sq : α⁻¹ * α⁻¹ ≤ 1 := by nlinarith only [hinv_nn, hinv_le1]
    have hmul : α⁻¹ * (α⁻¹ * (20 * ‖TauCeti.W1p.gradient uPos.1‖ ^ 2)) ≤
        α⁻¹ * (α⁻¹ * (20 * ‖TauCeti.W1p.gradient u1.1‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_grad_posPartR_le u1) (by norm_num)) hinv_nn) hinv_nn
    have hstep : α⁻¹ * (α⁻¹ * (20 * ‖TauCeti.W1p.gradient u1.1‖ ^ 2)) ≤
        20 * ‖TauCeti.W1p.gradient u1.1‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (sq_nonneg _)) hinv_sq
    exact hL.trans_le ((hmul.trans hstep).trans_eq hR.symm)
  have hw_min : IsLocalCemMinimizer isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
      steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 w :=
    (isLocalCemMinimizer_iff isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight (fun _ ↦ 1)
      singleCellDiagAuxBasis 0 (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 w).mpr
      ⟨hphi_w, fun z hz ↦ henergy_le.trans (hmin'.2 z hz)⟩
  have huniq : w = psiLoc :=
    (existsUnique_localCemMinimizer (by decide) Nat.one_pos isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch
      (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight_pos
      singleCellDiagAuxBasis_ortho 0 (unitSquareUniformGrid 1 Nat.one_pos).originCell 0).unique
      hw_min hmin
  have hv0_eq : diagBasisFun 0 = α⁻¹ • TauCeti.W1p0.extendByZeroL hle uPos := by
    have h0 := congrArg (fun z : MultiContinuumSpace 2 _ ↦ z 0) huniq.symm
    have h1 := congrArg (TauCeti.W1p0.extendByZeroL hle) h0
    exact extend_psiLoc_zero.symm.trans
      (h1.trans ((TauCeti.W1p0.extendByZeroL hle).map_smul α⁻¹ uPos))
  rw [hv0_eq]
  filter_upwards [value_extend_posPartR_ae hle grid1_over_eq_sub u1,
    value_smul_ae α⁻¹ (TauCeti.W1p0.extendByZeroL hle uPos)] with x hmax hsm
  rw [hsm, hmax]
  exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (le_max_right _ _)

/-- Nonnegative $L^2((0, 1)^2)$ pairing of `benchmarkFineHat` with `diagBasisFun 0`. -/
theorem inner_val_q1Hat_diagBasisFun_nonneg :
    0 ≤ ⟪TauCeti.W1p0.valueL benchmarkFineHat, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [value_benchmarkFineHat_nonneg_ae, value_psiLoc_nonneg_ae] with x hq hv
  rw [valueL_coeFn_eq benchmarkFineHat x, valueL_coeFn_eq (diagBasisFun 0) x, RCLike.inner_apply,
    conj_trivial]
  exact mul_nonneg hv hq

private lemma oversampledAux_grid1_mem_span
    (μ : oversampledAuxSubmodule (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis 0
      (unitSquareUniformGrid 1 Nat.one_pos).originCell) :
    ∃ c : ℝ, c • globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 = μ.1 := by
  obtain ⟨cFn, hcFn⟩ := (mem_oversampledAuxSubmodule_iff (unitSquareUniformGrid 1 Nat.one_pos)
    singleCellDiagAuxBasis 0 (unitSquareUniformGrid 1 Nat.one_pos).originCell).mp μ.2
  have hsub : (unitSquareUniformGrid 1 Nat.one_pos).oversampledIndices
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 =
      {(unitSquareUniformGrid 1 Nat.one_pos).originCell} := by
    ext z; simp only [Finset.mem_singleton]
    exact ⟨fun _ ↦ grid1_cellIndex_eq z (unitSquareUniformGrid 1 Nat.one_pos).originCell,
      fun hz ↦ hz ▸ (unitSquareUniformGrid 1 Nat.one_pos).mem_oversampledIndices_self _ 0⟩
  rw [hsub, Finset.sum_singleton, Fin.sum_univ_one] at hcFn
  exact ⟨cFn (unitSquareUniformGrid 1 Nat.one_pos).originCell 0, hcFn.symm⟩

/-- Strictly positive $H^1_0((0, 1)^2)$ gradient inner product of `benchmarkFineHat` with
`diagBasisFun 0`. -/
theorem inner_grad_q1Hat_diagBasisFun_pos :
    0 < ⟪TauCeti.W1p.gradient benchmarkFineHat.1, TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ := by
  let hle : (unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 ≤ unitSquareDomain :=
    (unitSquareUniformGrid 1 Nat.one_pos).oversampledBox_le_openBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  obtain ⟨μ, hsp⟩ := localCemBasisFun_isLocalCemSaddlePoint (by decide) Nat.one_pos
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos singleCellDiagAuxBasis_ortho 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
  have hsp' := (isLocalCemSaddlePoint_iff isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight (fun _ ↦ 1) singleCellDiagAuxBasis 0
    (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 psiLoc μ).mp hsp
  obtain ⟨c, hc⟩ := oversampledAux_grid1_mem_span μ
  let M := sampleGlobalMassForm isConductivityFamily_diagConstKappa
    (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
  have hc_neg : c < 0 := by
    have hsm : M (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle psiLoc)) μ.1 =
        c * M (multiContinuumValueL 2 unitSquareDomain (extendMultiContinuumByZeroL hle psiLoc))
          (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
            (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) := by
      rw [← hc]
      exact (M (multiContinuumValueL 2 unitSquareDomain
        (extendMultiContinuumByZeroL hle psiLoc))).map_smul c _
    have hmass : M (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle psiLoc))
        (globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) = 1 := by
      have hmem : globalAuxBasisL2 (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis
          (unitSquareUniformGrid 1 Nat.one_pos).originCell 0 ∈
          oversampledAuxSubmodule (unitSquareUniformGrid 1 Nat.one_pos) singleCellDiagAuxBasis 0
            (unitSquareUniformGrid 1 Nat.one_pos).originCell := by
        rw [oversampledAuxSubmodule_def]
        exact Submodule.subset_span ⟨(unitSquareUniformGrid 1 Nat.one_pos).originCell,
          (unitSquareUniformGrid 1 Nat.one_pos).mem_oversampledIndices_self _ 0, 0, rfl⟩
      have h0 := hsp'.2 _ hmem
      rw [map_sub, sub_apply, sub_eq_zero] at h0
      have hself := sampleGlobalMassForm_globalAuxBasisL2 isConductivityFamily_diagConstKappa
        (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples steadySampleWeight
        singleCellDiagAuxBasis_ortho (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
        (unitSquareUniformGrid 1 Nat.one_pos).originCell 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hself
      exact h0.trans hself
    obtain ⟨ce, hce_pos, hce⟩ := isCoercive_sampleGlobalEnergyForm (by decide : 0 < 2) Nat.one_pos
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      isSymmetricExchange_diagConstExch (fun _ ↦ by norm_num) diagZeroSamples steadySampleWeight_pos
    have hv0_ne : extendMultiContinuumByZeroL hle psiLoc ≠ 0 := by
      rw [← diagBasisFun_eq_extend]
      exact fun h ↦ diagBasisFun_zero_ne_zero
        (congrArg (fun z : MultiContinuumSpace 2 _ ↦ z 0) h)
    have hnorm_pos : 0 < ‖extendMultiContinuumByZeroL hle psiLoc‖ := norm_pos_iff.mpr hv0_ne
    have he_pos : 0 < sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle psiLoc) (extendMultiContinuumByZeroL hle psiLoc) :=
      lt_of_lt_of_le (mul_pos (mul_pos hce_pos hnorm_pos) hnorm_pos) (hce _)
    have hmul : M (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle psiLoc)) μ.1 = c :=
      (hsm.trans (congrArg (c * ·) hmass)).trans (mul_one c)
    have h1 : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle psiLoc) (extendMultiContinuumByZeroL hle psiLoc) + c =
        0 := (congrArg (_ + ·) hmul).symm.trans (hsp'.1 psiLoc)
    linarith only [he_pos, h1]
  let tentOver : RichardsSpace ((unitSquareUniformGrid 1 Nat.one_pos).oversampledBox
      (unitSquareUniformGrid 1 Nat.one_pos).originCell 0) :=
    TauCeti.W1p0.extendByZeroL grid1_over_eq_sub benchmarkFineHat
  have htent_eq : extendMultiContinuumByZeroL hle (diagPair tentOver) =
      diagPair benchmarkFineHat := by
    refine PiLp.ext fun i ↦ ?_
    exact (extendMultiContinuumByZeroL_apply hle (diagPair tentOver) i).trans
      ((congrArg (TauCeti.W1p0.extendByZeroL hle) (diagPair_apply tentOver i)).trans
        ((grid1_extend_over_unit benchmarkFineHat).trans
          (diagPair_apply benchmarkFineHat i).symm))
  have hpsi_diag : extendMultiContinuumByZeroL hle psiLoc =
      extendMultiContinuumByZeroL hle (diagPair (psiLoc 0)) := by
    congr 1; refine PiLp.ext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · rfl
    · exact psiLoc_diag.symm
  have he_eq : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
      (extendMultiContinuumByZeroL hle psiLoc)
      (extendMultiContinuumByZeroL hle (diagPair tentOver)) =
      20 * ⟪TauCeti.W1p.gradient (diagBasisFun 0).1,
        TauCeti.W1p.gradient benchmarkFineHat.1⟫_ℝ := by
    have he1 : sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
        (extendMultiContinuumByZeroL hle psiLoc)
        (extendMultiContinuumByZeroL hle (diagPair tentOver)) =
        sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight
          (extendMultiContinuumByZeroL hle (diagPair (psiLoc 0)))
          (extendMultiContinuumByZeroL hle (diagPair tentOver)) :=
      congrArg (fun z ↦ sampleGlobalEnergyForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch diagZeroSamples steadySampleWeight z
        (extendMultiContinuumByZeroL hle (diagPair tentOver))) hpsi_diag
    refine he1.trans ((energyForm_diag_pair hle (psiLoc 0) tentOver).trans ?_)
    exact congrArg₂ (fun a b : RichardsSpace unitSquareDomain ↦
        20 * ⟪TauCeti.W1p.gradient a.1, TauCeti.W1p.gradient b.1⟫_ℝ)
      extend_psiLoc_zero (grid1_extend_over_unit benchmarkFineHat)
  have hm_eq : M (multiContinuumValueL 2 unitSquareDomain
        (extendMultiContinuumByZeroL hle (diagPair tentOver))) μ.1 =
      c * hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell *
        M (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat))
          (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat)) := by
    have h1 : M (multiContinuumValueL 2 unitSquareDomain
          (extendMultiContinuumByZeroL hle (diagPair tentOver))) μ.1 =
        M (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat))
          ((c * hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell) •
            multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat)) :=
      congrArg₂ (fun a b ↦ M (multiContinuumValueL 2 unitSquareDomain a) b) htent_eq
        (hc.symm.trans ((congrArg (c • ·) globalAuxBasis_diag_eq).trans (smul_smul _ _ _)))
    exact h1.trans ((M (multiContinuumValueL 2 unitSquareDomain
      (diagPair benchmarkFineHat))).map_smul _ _)
  obtain ⟨cm, hcm_pos, hcm⟩ := isCoercive_sampleGlobalMassForm (by decide : 0 < 2) Nat.one_pos
    isConductivityFamily_diagConstKappa (unitSquareUniformGrid 1 Nat.one_pos) diagZeroSamples
    steadySampleWeight_pos
  have hval_ne : multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat) ≠ 0 :=
    fun h0 ↦ benchmarkFineHat_ne_zero (w1p0_valueL_injective unitSquareDomain
      ((multiContinuumValueL_apply_eq_valueL (diagPair benchmarkFineHat) 0).symm.trans
        ((congrArg (fun z : MultiContinuumL2 2 unitSquareDomain ↦ z 0) h0).trans
          (valueL_zero unitSquareDomain).symm)))
  have hm_pos : 0 < M (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat))
      (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat)) :=
    lt_of_lt_of_le (mul_pos (mul_pos hcm_pos (norm_pos_iff.mpr hval_ne))
      (norm_pos_iff.mpr hval_ne)) (hcm _)
  have h2' : 20 * ⟪TauCeti.W1p.gradient (diagBasisFun 0).1,
        TauCeti.W1p.gradient benchmarkFineHat.1⟫_ℝ +
      c * hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell *
        M (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat))
          (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat)) = 0 :=
    (congrArg₂ (· + ·) he_eq hm_eq).symm.trans (hsp'.1 (diagPair tentOver))
  have hprod_neg : c * hatNormFactor (unitSquareUniformGrid 1 Nat.one_pos).originCell *
      M (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat))
        (multiContinuumValueL 2 unitSquareDomain (diagPair benchmarkFineHat)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc_neg (hatNormFactor_pos _)) hm_pos
  rw [real_inner_comm]
  linarith only [h2', hprod_neg]

end SingleCellDiagonalSpace

end Papers.arxiv_2205_11294
