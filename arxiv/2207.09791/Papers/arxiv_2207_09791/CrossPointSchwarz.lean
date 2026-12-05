/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubstructuredSchwarz
public import Papers.arxiv_2207_09791.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Set.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Block LU Sweep Orderings and Cross-Point Checkerboard Patch Transmission

Three-by-three block LU sweep orderings (`example9dom.m`) and Section 4 checkerboard cross-point
patch transmission lemmas (Lemma 4.1, inductive Lemmas 4.6 and 4.8, 2D elliptic patch uniqueness,
Robin/Ventcell trace locality, and 9-direction superposition) from Sections 1 and 4 and Appendix A
of M. J. Gander and H. Zhang (2022), *Schwarz methods by domain truncation*
(`arXiv:2207.09791v1`), formalized under standard Lean axioms.

## Main declarations

* $3 \times 3$ block LU sweep orderings: `lexSweepPerm`, `lSweepPerm`, `dSweepPerm`,
  `lexSweep_blockLU_solve_eq`, `lSweep_blockLU_solve_eq`, `dSweep_blockLU_solve_eq`,
  `nineSubdomain_blockLU_unique`.
* Cross-point checkerboard patches, trace locality, elliptic uniqueness, inductive transmission
  lemmas, and 9-direction superposition: `gridCell`, `pmlSubdomain`, `leftPatch`, `pmlLeftPatch`,
  `bottomLeftPatch`, `hatGammaL`, `hatOmegaL`, `hatOmegaLOuterBdry`, `hatOmegaLR`, `hatOmegaLRB`,
  `hatOmegaLBT`, `dirSourceRegion`, `robinBottomOp`, `IsLocalTraceOn`,
  `isLocalTraceOn_robinLeftOp_hatOmegaLR`, `isLocalTraceOn_ventcellLeftOp_hatOmegaLR`,
  `isLocalTraceOn_robinLeftOp_hatOmegaLRB`, `isLocalTraceOn_robinBottomOp_hatOmegaLBT`,
  `ellipticOp_robin_outerDirichlet_eqOn`, `patchTransmission_eqOn_general`,
  `patchTransmission_left_eqOn`, `leftPatch_inductive_transmission`,
  `leftPatch_inductive_robin_ventcell_traces`, `bottomLeftPatch_inductive_transmission`,
  `bottomLeftPatch_inductive_traces`, `nineDirection_superposition_eqOn`,
  `threeByThree_nineDirection_superposition_eqOn`, `exists_leftPatch_elliptic_witness`,
  `exists_nonlocal_trace_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2207.09791v1`) and
`example9dom.m`:
* Sec. 1 (lines 577–705) & Appendix A (`example9dom.m`, lines 26–28): `lexSweepPerm`, `lSweepPerm`,
  `dSweepPerm`, block LU solve and uniqueness theorems.
* Sec. 4, `\label{lem4.1}`/`\label{lemtl}` (lines 4303–4333), Remarks 4.3–4.5 (lines 4342–4367),
  `\label{lemil}` (lines 4409–4430), `\label{lemibl}` & Remark 4.9 (lines 4441–4469), and
  9-component L-sweep superposition (line 4496): `patchTransmission_*`,
  `ellipticOp_robin_outerDirichlet_eqOn`, `leftPatch_inductive_transmission`,
  `leftPatch_inductive_robin_ventcell_traces`, `bottomLeftPatch_inductive_transmission`,
  `bottomLeftPatch_inductive_traces`, `nineDirection_superposition_eqOn`,
  `threeByThree_nineDirection_superposition_eqOn`.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open scoped Matrix

/-! ### 1. Three-by-Three Block LU Sweep Orderings -/

section NineSubdomainBlockLU

open Matrix Equiv.Perm

/-- Lexicographic `9`-subdomain sweep ordering `[0, 1, 2, 3, 4, 5, 6, 7, 8]` (identity). -/
def lexSweepPerm : Equiv.Perm (Fin 9) := Equiv.refl (Fin 9)
theorem lexSweepPerm_def : lexSweepPerm = Equiv.refl (Fin 9) := rfl
@[simp, grind =] theorem lexSweepPerm_apply (i : Fin 9) : lexSweepPerm i = i := rfl
@[simp, grind =] theorem lexSweepPerm_symm : lexSweepPerm.symm = lexSweepPerm := rfl
@[simp, grind =] theorem lexSweepPerm_inv : lexSweepPerm⁻¹ = lexSweepPerm := rfl

/-- L-sweep `9`-subdomain ordering `[0, 1, 2, 5, 8, 3, 4, 7, 6]`. -/
def lSweepPerm : Equiv.Perm (Fin 9) where
  toFun := ![0, 1, 2, 5, 8, 3, 4, 7, 6]
  invFun := ![0, 1, 2, 5, 6, 3, 8, 7, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
theorem lSweepPerm_apply (i : Fin 9) :
    lSweepPerm i = (![0, 1, 2, 5, 8, 3, 4, 7, 6] : Fin 9 → Fin 9) i := rfl
theorem lSweepPerm_symm_apply (i : Fin 9) :
    lSweepPerm.symm i = (![0, 1, 2, 5, 6, 3, 8, 7, 4] : Fin 9 → Fin 9) i := rfl
@[simp, grind =] theorem lSweepPerm_apply_0 : lSweepPerm 0 = 0 := rfl
@[simp, grind =] theorem lSweepPerm_apply_1 : lSweepPerm 1 = 1 := rfl
@[simp, grind =] theorem lSweepPerm_apply_2 : lSweepPerm 2 = 2 := rfl
@[simp, grind =] theorem lSweepPerm_apply_3 : lSweepPerm 3 = 5 := rfl
@[simp, grind =] theorem lSweepPerm_apply_4 : lSweepPerm 4 = 8 := rfl
@[simp, grind =] theorem lSweepPerm_apply_5 : lSweepPerm 5 = 3 := rfl
@[simp, grind =] theorem lSweepPerm_apply_6 : lSweepPerm 6 = 4 := rfl
@[simp, grind =] theorem lSweepPerm_apply_7 : lSweepPerm 7 = 7 := rfl
@[simp, grind =] theorem lSweepPerm_apply_8 : lSweepPerm 8 = 6 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_0 : lSweepPerm.symm 0 = 0 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_1 : lSweepPerm.symm 1 = 1 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_2 : lSweepPerm.symm 2 = 2 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_3 : lSweepPerm.symm 3 = 5 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_4 : lSweepPerm.symm 4 = 6 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_5 : lSweepPerm.symm 5 = 3 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_6 : lSweepPerm.symm 6 = 8 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_7 : lSweepPerm.symm 7 = 7 := rfl
@[simp, grind =] theorem lSweepPerm_symm_apply_8 : lSweepPerm.symm 8 = 4 := rfl

/-- Explicit values of `lSweepPerm` on `Fin 9`. -/
theorem lSweepPerm_values :
    (lSweepPerm 0, lSweepPerm 1, lSweepPerm 2, lSweepPerm 3, lSweepPerm 4,
      lSweepPerm 5, lSweepPerm 6, lSweepPerm 7, lSweepPerm 8) = (0, 1, 2, 5, 8, 3, 4, 7, 6) := rfl

/-- Diagonal (D-sweep) `9`-subdomain ordering `[0, 1, 3, 2, 4, 6, 5, 7, 8]`. -/
def dSweepPerm : Equiv.Perm (Fin 9) where
  toFun := ![0, 1, 3, 2, 4, 6, 5, 7, 8]
  invFun := ![0, 1, 3, 2, 4, 6, 5, 7, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
theorem dSweepPerm_apply (i : Fin 9) :
    dSweepPerm i = (![0, 1, 3, 2, 4, 6, 5, 7, 8] : Fin 9 → Fin 9) i := rfl
@[simp, grind =] theorem dSweepPerm_symm : dSweepPerm.symm = dSweepPerm := rfl
@[simp, grind =] theorem dSweepPerm_inv : dSweepPerm⁻¹ = dSweepPerm := rfl
@[simp, grind =] theorem dSweepPerm_mul_self : dSweepPerm * dSweepPerm = 1 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem dSweepPerm_apply_0 : dSweepPerm 0 = 0 := rfl
@[simp, grind =] theorem dSweepPerm_apply_1 : dSweepPerm 1 = 1 := rfl
@[simp, grind =] theorem dSweepPerm_apply_2 : dSweepPerm 2 = 3 := rfl
@[simp, grind =] theorem dSweepPerm_apply_3 : dSweepPerm 3 = 2 := rfl
@[simp, grind =] theorem dSweepPerm_apply_4 : dSweepPerm 4 = 4 := rfl
@[simp, grind =] theorem dSweepPerm_apply_5 : dSweepPerm 5 = 6 := rfl
@[simp, grind =] theorem dSweepPerm_apply_6 : dSweepPerm 6 = 5 := rfl
@[simp, grind =] theorem dSweepPerm_apply_7 : dSweepPerm 7 = 7 := rfl
@[simp, grind =] theorem dSweepPerm_apply_8 : dSweepPerm 8 = 8 := rfl

/-- Explicit values of `dSweepPerm` on `Fin 9`, involution property, and pairwise distinctness. -/
theorem dSweepPerm_props :
    (dSweepPerm 0, dSweepPerm 1, dSweepPerm 2, dSweepPerm 3, dSweepPerm 4,
      dSweepPerm 5, dSweepPerm 6, dSweepPerm 7, dSweepPerm 8) = (0, 1, 3, 2, 4, 6, 5, 7, 8) ∧
    dSweepPerm * dSweepPerm = 1 ∧
    lexSweepPerm ≠ lSweepPerm ∧ lSweepPerm ≠ dSweepPerm ∧ lexSweepPerm ≠ dSweepPerm :=
  ⟨rfl, dSweepPerm_mul_self, fun h ↦ by simpa using congr_arg (· 3) h,
    fun h ↦ by simpa using congr_arg (· 2) h, fun h ↦ by simpa using congr_arg (· 2) h⟩

section BlockLUSolves

variable {κ R : Type*} [Fintype κ] [DecidableEq κ]

/-- Exact one-double-sweep block LU solve under the lexicographic `9`-subdomain ordering. -/
theorem lexSweep_blockLU_solve_eq [Semiring R] {A L U : Matrix (Fin 9 × κ) (Fin 9 × κ) R}
    (hLU : IsBlockLU (permMatrix R (lexSweepPerm.prodCongr (Equiv.refl κ)) * A *
      (permMatrix R (lexSweepPerm.prodCongr (Equiv.refl κ)))ᵀ) L U) {uPerm v b : Fin 9 × κ → R}
    (hL : L *ᵥ v = permMatrix R (lexSweepPerm.prodCongr (Equiv.refl κ)) *ᵥ b)
    (hU : U *ᵥ uPerm = v) :
    A *ᵥ ((permMatrix R (lexSweepPerm.prodCongr (Equiv.refl κ)))ᵀ *ᵥ uPerm) = b :=
  hLU.perm_solve_eq lexSweepPerm hL hU

/-- Exact one-double-sweep block LU solve under the L-sweep `9`-subdomain ordering. -/
theorem lSweep_blockLU_solve_eq [Semiring R] {A L U : Matrix (Fin 9 × κ) (Fin 9 × κ) R}
    (hLU : IsBlockLU (permMatrix R (lSweepPerm.prodCongr (Equiv.refl κ)) * A *
      (permMatrix R (lSweepPerm.prodCongr (Equiv.refl κ)))ᵀ) L U) {uPerm v b : Fin 9 × κ → R}
    (hL : L *ᵥ v = permMatrix R (lSweepPerm.prodCongr (Equiv.refl κ)) *ᵥ b)
    (hU : U *ᵥ uPerm = v) :
    A *ᵥ ((permMatrix R (lSweepPerm.prodCongr (Equiv.refl κ)))ᵀ *ᵥ uPerm) = b :=
  hLU.perm_solve_eq lSweepPerm hL hU

/-- Exact one-double-sweep block LU solve under the diagonal (D-sweep) `9`-subdomain ordering. -/
theorem dSweep_blockLU_solve_eq [Semiring R] {A L U : Matrix (Fin 9 × κ) (Fin 9 × κ) R}
    (hLU : IsBlockLU (permMatrix R (dSweepPerm.prodCongr (Equiv.refl κ)) * A *
      (permMatrix R (dSweepPerm.prodCongr (Equiv.refl κ)))ᵀ) L U) {uPerm v b : Fin 9 × κ → R}
    (hL : L *ᵥ v = permMatrix R (dSweepPerm.prodCongr (Equiv.refl κ)) *ᵥ b)
    (hU : U *ᵥ uPerm = v) :
    A *ᵥ ((permMatrix R (dSweepPerm.prodCongr (Equiv.refl κ)))ᵀ *ᵥ uPerm) = b :=
  hLU.perm_solve_eq dSweepPerm hL hU

/-- Uniqueness of unit-upper block LU factorization on a `9`-subdomain reordered invertible matrix
over any commutative ring. -/
theorem nineSubdomain_blockLU_unique [CommRing R] (σ : Equiv.Perm (Fin 9))
    {A L₁ U₁ L₂ U₂ : Matrix (Fin 9 × κ) (Fin 9 × κ) R} (hA : IsUnit A)
    (h1 : IsBlockLU (permMatrix R (σ.prodCongr (Equiv.refl κ)) * A *
      (permMatrix R (σ.prodCongr (Equiv.refl κ)))ᵀ) L₁ U₁)
    (h2 : IsBlockLU (permMatrix R (σ.prodCongr (Equiv.refl κ)) * A *
      (permMatrix R (σ.prodCongr (Equiv.refl κ)))ᵀ) L₂ U₂)
    (hU₁ : IsUnitProdBlockUpperTriangular U₁) (hU₂ : IsUnitProdBlockUpperTriangular U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  let P : Matrix (Fin 9 × κ) (Fin 9 × κ) R := permMatrix R (σ.prodCongr (Equiv.refl κ))
  have hPPt : P * Pᵀ = 1 := by
    simp only [P, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hPtP : Pᵀ * P = 1 := by
    simp only [P, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  exact h1.unique_of_isUnit h2 hU₁ hU₂
    (IsUnit.mul (IsUnit.mul ⟨⟨P, Pᵀ, hPPt, hPtP⟩, rfl⟩ hA) ⟨⟨Pᵀ, P, hPtP, hPPt⟩, rfl⟩)

end BlockLUSolves

end NineSubdomainBlockLU

/-! ### 2. Cross-Point Patch Transmission and 9-Direction Exact L-Sweep Superposition -/

section CrossPointPatches

section PatchGeometry

variable (xGrid yGrid : ℕ → ℝ)

/-- Half-open checkerboard cell `[xGrid i, xGrid (i + 1)) × [yGrid j, yGrid (j + 1))`. -/
def gridCell (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1))
theorem gridCell_def (i j : ℕ) : gridCell xGrid yGrid i j =
    Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1)) := rfl
@[simp, grind =] theorem mem_gridCell_iff (i j : ℕ) (p : ℝ × ℝ) : p ∈ gridCell xGrid yGrid i j ↔
    (xGrid i ≤ p.1 ∧ p.1 < xGrid (i + 1)) ∧ (yGrid j ≤ p.2 ∧ p.2 < yGrid (j + 1)) := Iff.rfl

/-- PML-augmented subdomain `[xGrid i - D, xGrid (i+1) + D] × [yGrid j - D, yGrid (j+1) + D]`. -/
def pmlSubdomain (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (xGrid i - D) (xGrid (i + 1) + D) ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D)
theorem pmlSubdomain_def (D : ℝ) (i j : ℕ) : pmlSubdomain xGrid yGrid D i j =
    Set.Icc (xGrid i - D) (xGrid (i + 1) + D) ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D) := rfl

/-- Horizontal left patch `[xGrid 0, xGrid (i + 1)] × [yGrid j, yGrid (j + 1)]`. -/
def leftPatch (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (xGrid 0) (xGrid (i + 1)) ×ˢ Set.Icc (yGrid j) (yGrid (j + 1))
theorem leftPatch_def (i j : ℕ) : leftPatch xGrid yGrid i j =
    Set.Icc (xGrid 0) (xGrid (i + 1)) ×ˢ Set.Icc (yGrid j) (yGrid (j + 1)) := rfl

/-- PML-augmented horizontal left patch. -/
def pmlLeftPatch (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (xGrid 0 - D) (xGrid (i + 1) + D) ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D)
theorem pmlLeftPatch_def (D : ℝ) (i j : ℕ) : pmlLeftPatch xGrid yGrid D i j =
    Set.Icc (xGrid 0 - D) (xGrid (i + 1) + D) ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D) := rfl

/-- Bottom-left patch `[xGrid 0, xGrid (i + 1)] × [yGrid 0, yGrid (j + 1)]`. -/
def bottomLeftPatch (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (xGrid 0) (xGrid (i + 1)) ×ˢ Set.Icc (yGrid 0) (yGrid (j + 1))
theorem bottomLeftPatch_def (i j : ℕ) : bottomLeftPatch xGrid yGrid i j =
    Set.Icc (xGrid 0) (xGrid (i + 1)) ×ˢ Set.Icc (yGrid 0) (yGrid (j + 1)) := rfl

/-- Left transmission interface `pmlSubdomain ∩ {p | p.1 = xGrid i}`. -/
def hatGammaL (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | p.1 = xGrid i}
theorem hatGammaL_def (D : ℝ) (i j : ℕ) : hatGammaL xGrid yGrid D i j =
    pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | p.1 = xGrid i} := rfl

/-- Left-truncated PML subdomain `pmlSubdomain ∩ {p | xGrid i ≤ p.1}`. -/
def hatOmegaL (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | xGrid i ≤ p.1}
theorem hatOmegaL_def (D : ℝ) (i j : ℕ) : hatOmegaL xGrid yGrid D i j =
    pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | xGrid i ≤ p.1} := rfl

/-- Outer PML terminating boundary of `hatOmegaL` (top, bottom, and right terminating walls). -/
def hatOmegaLOuterBdry (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  (Set.Icc (xGrid i) (xGrid (i + 1) + D) ×ˢ {yGrid j - D, yGrid (j + 1) + D}) ∪
    ({xGrid (i + 1) + D} ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D))
theorem hatOmegaLOuterBdry_def (D : ℝ) (i j : ℕ) : hatOmegaLOuterBdry xGrid yGrid D i j =
    (Set.Icc (xGrid i) (xGrid (i + 1) + D) ×ˢ {yGrid j - D, yGrid (j + 1) + D}) ∪
      ({xGrid (i + 1) + D} ×ˢ Set.Icc (yGrid j - D) (yGrid (j + 1) + D)) := rfl

/-- Left-right truncated PML slab `pmlSubdomain ∩ {p | xGrid i ≤ p.1 ≤ xGrid (i + 1)}`. -/
def hatOmegaLR (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | xGrid i ≤ p.1 ∧ p.1 ≤ xGrid (i + 1)}
theorem hatOmegaLR_def (D : ℝ) (i j : ℕ) : hatOmegaLR xGrid yGrid D i j =
    pmlSubdomain xGrid yGrid D i j ∩ {p : ℝ × ℝ | xGrid i ≤ p.1 ∧ p.1 ≤ xGrid (i + 1)} := rfl

/-- Left-right-bottom truncated PML region for the left neighbor in bottom-left transmission. -/
def hatOmegaLRB (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  pmlSubdomain xGrid yGrid D i j ∩ {p | xGrid i ≤ p.1 ∧ p.1 ≤ xGrid (i + 1) ∧ yGrid j ≤ p.2}
theorem hatOmegaLRB_def (D : ℝ) (i j : ℕ) : hatOmegaLRB xGrid yGrid D i j =
    pmlSubdomain xGrid yGrid D i j ∩
      {p : ℝ × ℝ | xGrid i ≤ p.1 ∧ p.1 ≤ xGrid (i + 1) ∧ yGrid j ≤ p.2} := rfl

/-- Left-bottom-top truncated PML region for the bottom neighbor in bottom-left transmission. -/
def hatOmegaLBT (D : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  pmlSubdomain xGrid yGrid D i j ∩ {p | xGrid i ≤ p.1 ∧ yGrid j ≤ p.2 ∧ p.2 ≤ yGrid (j + 1)}
theorem hatOmegaLBT_def (D : ℝ) (i j : ℕ) : hatOmegaLBT xGrid yGrid D i j =
    pmlSubdomain xGrid yGrid D i j ∩
      {p : ℝ × ℝ | xGrid i ≤ p.1 ∧ yGrid j ≤ p.2 ∧ p.2 ≤ yGrid (j + 1)} := rfl

/-- The nine disjoint half-open directional source regions partitioning the `M × N` checkerboard
domain `[xGrid 0, xGrid M) × [yGrid 0, yGrid N)` around cell `(i, j)`. -/
def dirSourceRegion (M N i j : ℕ) : SweepDirection → Set (ℝ × ℝ)
  | .c => Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1))
  | .l => Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1))
  | .r => Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1))
  | .b => Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid 0) (yGrid j)
  | .t => Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N)
  | .bl => Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid 0) (yGrid j)
  | .br => Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid j)
  | .tl => Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N)
  | .tr => Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N)
@[simp, grind =] theorem dirSourceRegion_c (M N i j : ℕ) :
    dirSourceRegion xGrid yGrid M N i j .c = gridCell xGrid yGrid i j := rfl
@[simp, grind =] theorem dirSourceRegion_l (M N i j : ℕ) : dirSourceRegion xGrid yGrid M N i j .l =
    Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1)) := rfl
@[simp, grind =] theorem dirSourceRegion_r (M N i j : ℕ) : dirSourceRegion xGrid yGrid M N i j .r =
    Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid j) (yGrid (j + 1)) := rfl
@[simp, grind =] theorem dirSourceRegion_b (M N i j : ℕ) : dirSourceRegion xGrid yGrid M N i j .b =
    Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid 0) (yGrid j) := rfl
@[simp, grind =] theorem dirSourceRegion_t (M N i j : ℕ) : dirSourceRegion xGrid yGrid M N i j .t =
    Set.Ico (xGrid i) (xGrid (i + 1)) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N) := rfl
@[simp, grind =] theorem dirSourceRegion_bl (M N i j : ℕ) :
    dirSourceRegion xGrid yGrid M N i j .bl =
      Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid 0) (yGrid j) := rfl
@[simp, grind =] theorem dirSourceRegion_br (M N i j : ℕ) :
    dirSourceRegion xGrid yGrid M N i j .br =
      Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid j) := rfl
@[simp, grind =] theorem dirSourceRegion_tl (M N i j : ℕ) :
    dirSourceRegion xGrid yGrid M N i j .tl =
      Set.Ico (xGrid 0) (xGrid i) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N) := rfl
@[simp, grind =] theorem dirSourceRegion_tr (M N i j : ℕ) :
    dirSourceRegion xGrid yGrid M N i j .tr =
      Set.Ico (xGrid (i + 1)) (xGrid M) ×ˢ Set.Ico (yGrid (j + 1)) (yGrid N) := rfl

end PatchGeometry

/-- Geometric inclusion `hatOmegaLR ⊆ hatOmegaL`. -/
theorem hatOmegaLR_subset_hatOmegaL (xGrid yGrid : ℕ → ℝ) (D : ℝ) (i j : ℕ) :
    hatOmegaLR xGrid yGrid D i j ⊆ hatOmegaL xGrid yGrid D i j := fun _ ⟨hp, hx1, _⟩ ↦ ⟨hp, hx1⟩

/-- Geometric inclusion `hatOmegaL ⊆ pmlLeftPatch` whenever `xGrid 0 ≤ xGrid i`. -/
theorem hatOmegaL_subset_pmlLeftPatch {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid 0 ≤ xGrid i) : hatOmegaL xGrid yGrid D i j ⊆ pmlLeftPatch xGrid yGrid D i j := by
  rintro ⟨x, y⟩ ⟨⟨⟨hxlo, hxhi⟩, hy⟩, _⟩; exact ⟨⟨by linarith, hxhi⟩, hy⟩

/-- Geometric inclusion `hatGammaL (i + 1) j ⊆ hatOmegaLR i j`. -/
theorem hatGammaL_succ_subset_hatOmegaLR {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid i ≤ xGrid (i + 1)) (hD : 0 ≤ D) :
    hatGammaL xGrid yGrid D (i + 1) j ⊆ hatOmegaLR xGrid yGrid D i j := by
  rintro ⟨x, y⟩ ⟨⟨_, hy⟩, hxEq⟩
  have hx' : x = xGrid (i + 1) := hxEq
  exact ⟨⟨⟨by linarith, by linarith⟩, hy⟩, by linarith, by linarith⟩

/-- Outward-normal bottom Robin boundary operator `(-∂_y + p_b) u`. -/
noncomputable def robinBottomOp (p_b : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -partialY u p + p_b * u p

theorem robinBottomOp_def (p_b : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    robinBottomOp p_b u p = -partialY u p + p_b * u p := rfl

/-- Locality of a boundary trace operator `B` from a neighborhood `U` to an interface `Γ` on
`C²` functions (`ContDiff ℝ 2`). -/
def IsLocalTraceOn (B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) (U Γ : Set (ℝ × ℝ)) : Prop :=
  ∀ u₁ u₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
    Set.EqOn u₁ u₂ U → Set.EqOn (B u₁) (B u₂) Γ

theorem isLocalTraceOn_def (B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) (U Γ : Set (ℝ × ℝ)) :
    IsLocalTraceOn B U Γ ↔ ∀ u₁ u₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      Set.EqOn u₁ u₂ U → Set.EqOn (B u₁) (B u₂) Γ := Iff.rfl

@[simp, grind =] theorem isLocalTraceOn_iff (B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) (U Γ : Set (ℝ × ℝ)) :
    IsLocalTraceOn B U Γ ↔ ∀ u₁ u₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      Set.EqOn u₁ u₂ U → Set.EqOn (B u₁) (B u₂) Γ := Iff.rfl

private lemma deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) {g₁ g₂ : ℝ → E}
    (hg₁ : DifferentiableAt ℝ g₁ t₀) (hg₂ : DifferentiableAt ℝ g₂ t₀)
    (heq : Set.EqOn g₁ g₂ (Set.Icc a b)) : deriv g₁ t₀ = deriv g₂ t₀ := by
  have hUD := uniqueDiffOn_Icc hab t₀ ht₀
  calc deriv g₁ t₀
    _ = derivWithin g₁ (Set.Icc a b) t₀ := (hg₁.hasDerivAt.hasDerivWithinAt.derivWithin hUD).symm
    _ = derivWithin g₂ (Set.Icc a b) t₀ := derivWithin_congr heq (heq ht₀)
    _ = deriv g₂ t₀ := hg₂.hasDerivAt.hasDerivWithinAt.derivWithin hUD

private lemma contDiffAt_deriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (deriv f) t :=
  (((hf.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiffAt_const)).differentiableAt one_ne_zero

/-- The normal-derivative left Robin operator `robinLeftOp p_l = -∂_x + p_l` is local from
`hatOmegaLR i j` to the right interface `hatGammaL (i + 1) j` whenever `xGrid i < xGrid (i + 1)`
and `0 ≤ D`. -/
theorem isLocalTraceOn_robinLeftOp_hatOmegaLR {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid i < xGrid (i + 1)) (hD : 0 ≤ D) (p_l : ℂ) :
    IsLocalTraceOn (robinLeftOp p_l) (hatOmegaLR xGrid yGrid D i j)
      (hatGammaL xGrid yGrid D (i + 1) j) := by
  intro u₁ u₂ hu₁ hu₂ heq ⟨x₀, y₀⟩ hp
  have hx₀ : x₀ = xGrid (i + 1) := hp.2
  have hy₀ : y₀ ∈ Set.Icc (yGrid j - D) (yGrid (j + 1) + D) := hp.1.2
  have heq_s : Set.EqOn (fun x ↦ u₁ (x, y₀)) (fun x ↦ u₂ (x, y₀))
      (Set.Icc (xGrid i) (xGrid (i + 1))) := fun x hxs ↦
    heq ⟨⟨⟨by linarith [hxs.1], by linarith [hxs.2]⟩, hy₀⟩, hxs.1, hxs.2⟩
  have hdx : partialX u₁ (x₀, y₀) = partialX u₂ (x₀, y₀) :=
    deriv_eq_of_eqOn_Icc hx ⟨hx₀ ▸ hx.le, hx₀.le⟩
      ((hu₁.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x₀)
      ((hu₂.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x₀) heq_s
  have hval : u₁ (x₀, y₀) = u₂ (x₀, y₀) := heq (hatGammaL_succ_subset_hatOmegaLR hx.le hD hp)
  simp only [robinLeftOp_def, hdx, hval]

/-- The second-order Ventcell transmission operator `ventcellLeftOp p_v q_v = -∂_x + p_v - q_v ∂_yy`
is local from `hatOmegaLR i j` to `hatGammaL (i + 1) j` whenever `xGrid i < xGrid (i + 1)`,
`yGrid j < yGrid (j + 1)`, and `0 ≤ D`. -/
theorem isLocalTraceOn_ventcellLeftOp_hatOmegaLR {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid i < xGrid (i + 1)) (hy : yGrid j < yGrid (j + 1)) (hD : 0 ≤ D) (p_v q_v : ℂ) :
    IsLocalTraceOn (ventcellLeftOp p_v q_v) (hatOmegaLR xGrid yGrid D i j)
      (hatGammaL xGrid yGrid D (i + 1) j) := by
  intro u₁ u₂ hu₁ hu₂ heq ⟨x₀, y₀⟩ hp
  have hx₀ : x₀ = xGrid (i + 1) := hp.2
  have hy₀ : y₀ ∈ Set.Icc (yGrid j - D) (yGrid (j + 1) + D) := hp.1.2
  have hyD : yGrid j - D < yGrid (j + 1) + D := by linarith
  have hrob := isLocalTraceOn_robinLeftOp_hatOmegaLR hx hD p_v u₁ u₂ hu₁ hu₂ heq hp
  have heq_y : Set.EqOn (fun y ↦ u₁ (x₀, y)) (fun y ↦ u₂ (x₀, y))
      (Set.Icc (yGrid j - D) (yGrid (j + 1) + D)) := fun y hys ↦
    heq ⟨⟨⟨by linarith, by linarith⟩, hys⟩, by linarith, by linarith⟩
  have hf₁ : ContDiff ℝ 2 (fun y ↦ u₁ (x₀, y)) := hu₁.comp (contDiff_const.prodMk contDiff_id)
  have hf₂ : ContDiff ℝ 2 (fun y ↦ u₂ (x₀, y)) := hu₂.comp (contDiff_const.prodMk contDiff_id)
  have heq_dy : Set.EqOn (deriv fun y ↦ u₁ (x₀, y)) (deriv fun y ↦ u₂ (x₀, y))
      (Set.Icc (yGrid j - D) (yGrid (j + 1) + D)) := fun y hys ↦
    deriv_eq_of_eqOn_Icc hyD hys (hf₁.differentiable (by norm_num) y)
      (hf₂.differentiable (by norm_num) y) heq_y
  have hdyy : partialYY u₁ (x₀, y₀) = partialYY u₂ (x₀, y₀) :=
    deriv_eq_of_eqOn_Icc hyD hy₀ (contDiffAt_deriv_slice hf₁) (contDiffAt_deriv_slice hf₂) heq_dy
  rw [ventcellLeftOp_def, ventcellLeftOp_def, ← robinLeftOp_def, ← robinLeftOp_def, hrob, hdyy]

/-- Locality of `robinLeftOp p_l` from `hatOmegaLRB i (j + 1)` to the vertical bottom-left
interface `{xGrid (i + 1)} × [yGrid (j + 1), yGrid (j + 2) + D]`. -/
theorem isLocalTraceOn_robinLeftOp_hatOmegaLRB {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid i < xGrid (i + 1)) (hD : 0 ≤ D) (p_l : ℂ) :
    IsLocalTraceOn (robinLeftOp p_l) (hatOmegaLRB xGrid yGrid D i (j + 1))
      ({xGrid (i + 1)} ×ˢ Set.Icc (yGrid (j + 1)) (yGrid (j + 2) + D)) := by
  intro u₁ u₂ hu₁ hu₂ heq ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hxEq : x₀ = xGrid (i + 1) := hx₀
  have heq_s : Set.EqOn (fun x ↦ u₁ (x, y₀)) (fun x ↦ u₂ (x, y₀))
      (Set.Icc (xGrid i) (xGrid (i + 1))) := fun x hxs ↦
    heq ⟨⟨⟨by linarith [hxs.1], by linarith [hxs.2]⟩, ⟨by linarith [hy₀.1], hy₀.2⟩⟩,
      hxs.1, hxs.2, hy₀.1⟩
  have hdx : partialX u₁ (x₀, y₀) = partialX u₂ (x₀, y₀) :=
    deriv_eq_of_eqOn_Icc hx ⟨hxEq ▸ hx.le, hxEq.le⟩
      ((hu₁.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x₀)
      ((hu₂.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x₀) heq_s
  have hval : u₁ (x₀, y₀) = u₂ (x₀, y₀) := heq_s ⟨hxEq ▸ hx.le, hxEq.le⟩
  simp only [robinLeftOp_def, hdx, hval]

/-- Locality of `robinBottomOp p_b` from `hatOmegaLBT (i + 1) j` to the horizontal bottom-left
interface `[xGrid (i + 1), xGrid (i + 2) + D] × {yGrid (j + 1)}`. -/
theorem isLocalTraceOn_robinBottomOp_hatOmegaLBT {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hy : yGrid j < yGrid (j + 1)) (hD : 0 ≤ D) (p_b : ℂ) :
    IsLocalTraceOn (robinBottomOp p_b) (hatOmegaLBT xGrid yGrid D (i + 1) j)
      (Set.Icc (xGrid (i + 1)) (xGrid (i + 2) + D) ×ˢ {yGrid (j + 1)}) := by
  intro u₁ u₂ hu₁ hu₂ heq ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hyEq : y₀ = yGrid (j + 1) := hy₀
  have heq_s : Set.EqOn (fun y ↦ u₁ (x₀, y)) (fun y ↦ u₂ (x₀, y))
      (Set.Icc (yGrid j) (yGrid (j + 1))) := fun y hys ↦
    heq ⟨⟨⟨by linarith [hx₀.1], hx₀.2⟩, ⟨by linarith [hys.1], by linarith [hys.2]⟩⟩,
      hx₀.1, hys.1, hys.2⟩
  have hdy : partialY u₁ (x₀, y₀) = partialY u₂ (x₀, y₀) :=
    deriv_eq_of_eqOn_Icc hy ⟨hyEq ▸ hy.le, hyEq.le⟩
      ((hu₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y₀)
      ((hu₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y₀) heq_s
  have hval : u₁ (x₀, y₀) = u₂ (x₀, y₀) := heq_s ⟨hyEq ▸ hy.le, hyEq.le⟩
  simp only [robinBottomOp_def, hdy, hval]

private lemma clm_deriv {L : ℂ →L[ℝ] ℝ} {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ L (f s)) t = L (deriv f t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

private lemma clm_deriv_twice {L : ℂ →L[ℝ] ℝ} {f : ℝ → ℂ} {t : ℝ} (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun s ↦ L (f s))) t = L (deriv (deriv f) t) := by
  have hd : deriv (fun r ↦ L (f r)) = fun s ↦ L (deriv f s) :=
    funext fun s ↦ clm_deriv (hf.differentiable (by norm_num) s)
  rw [hd, clm_deriv (contDiffAt_deriv_slice hf)]

private lemma real_rect_nonpos_of_screenedLaplace {a b c d η p_l : ℝ}
    (hη : 0 < η) (hpl : 0 < p_l) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, screenedLaplaceOp η u p = 0)
    (hout : ∀ p ∈ (Set.Icc a b ×ˢ ({c, d} : Set ℝ)) ∪ ({b} ×ˢ Set.Icc c d), u p = 0)
    (hrob : ∀ y ∈ Set.Icc c d, -partialX u (a, y) + p_l * u (a, y) = 0) :
    ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, u p ≤ 0 := by
  by_cases hlt : a < b ∧ c < d
  · obtain ⟨hab, hcd⟩ := hlt
    let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
    have hK_ne : K.Nonempty := ⟨(a, c), ⟨Set.left_mem_Icc.mpr hab.le, Set.left_mem_Icc.mpr hcd.le⟩⟩
    obtain ⟨⟨x₀, y₀⟩, hp₀, hmax⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hu.continuous.continuousOn
    suffices hle : u (x₀, y₀) ≤ 0 from fun p hp ↦ (hmax hp).trans hle
    by_contra! hpos
    have hyc : y₀ ≠ c := fun h ↦ hpos.ne' (hout (x₀, y₀) (Or.inl ⟨hp₀.1, Or.inl h⟩))
    have hyd : y₀ ≠ d := fun h ↦ hpos.ne' (hout (x₀, y₀) (Or.inl ⟨hp₀.1, Or.inr h⟩))
    have hxb : x₀ ≠ b := fun h ↦ hpos.ne' (hout (x₀, y₀) (Or.inr ⟨h, hp₀.2⟩))
    rcases eq_or_lt_of_le hp₀.1.1 with rfl | hxa
    · let fx : ℝ → ℝ := fun x ↦ u (x, y₀)
      have hfx : ContDiff ℝ 2 fx := hu.comp (contDiff_id.prodMk contDiff_const)
      have hlocMax : IsLocalMaxOn fx (Set.Ici a) a := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with x hxb' hxa'
        exact hmax ⟨⟨hxa', hxb'.le⟩, hp₀.2⟩
      have hdx : partialX u (a, y₀) ≤ 0 := hlocMax.hasDerivWithinAt_Ici_nonpos
        (hfx.differentiable (by norm_num) a).hasDerivAt.hasDerivWithinAt
      linarith [hrob y₀ hp₀.2, mul_pos hpl hpos]
    · have hlocX : IsLocalMax (fun x ↦ u (x, y₀)) x₀ := by
        filter_upwards [Ioo_mem_nhds hxa (lt_of_le_of_ne hp₀.1.2 hxb)] with x hx
        exact hmax ⟨⟨hx.1.le, hx.2.le⟩, hp₀.2⟩
      have hlocY : IsLocalMax (fun y ↦ u (x₀, y)) y₀ := by
        filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hp₀.2.1 hyc.symm)
          (lt_of_le_of_ne hp₀.2.2 hyd)] with y hy
        exact hmax ⟨hp₀.1, ⟨hy.1.le, hy.2.le⟩⟩
      have hxx : partialXX u (x₀, y₀) ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
        (hu.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt hlocX
      have hyy : partialYY u (x₀, y₀) ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
        (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt hlocY
      have hpde0 := hpde (x₀, y₀) hp₀
      rw [screenedLaplaceOp_def, laplacian2D_def] at hpde0
      linarith [mul_pos hη hpos]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx1 : a ≤ x := hx.1; have hx2 : x ≤ b := hx.2
    have hy1 : c ≤ y := hy.1; have hy2 : y ≤ d := hy.2
    by_cases hab : a < b
    · have hdc : d ≤ c := le_of_not_gt fun hcd ↦ hlt ⟨hab, hcd⟩
      exact (hout (x, y) (Or.inl ⟨hx, Or.inl (by linarith)⟩)).le
    · exact (hout (x, y) (Or.inr
        ⟨Set.mem_singleton_iff.mpr (le_antisymm hx2 ((le_of_not_gt hab).trans hx1)), hy⟩)).le

private lemma clm_nonpos_on_hatOmegaL {xGrid yGrid : ℕ → ℝ} {D η p_l : ℝ} {i j : ℕ}
    (hD : 0 ≤ D) (hη : 0 < η) (hpl : 0 < p_l) (L : ℂ →L[ℝ] ℝ) {w : ℝ × ℝ → ℂ}
    (hw : ContDiff ℝ 2 w)
    (hpde : Set.EqOn (ellipticOp (η : ℂ) w) 0 (hatOmegaL xGrid yGrid D i j))
    (hout : Set.EqOn w 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hrob : Set.EqOn (robinLeftOp (p_l : ℂ) w) 0 (hatGammaL xGrid yGrid D i j)) :
    ∀ p ∈ hatOmegaL xGrid yGrid D i j, L (w p) ≤ 0 := by
  let a := xGrid i; let b := xGrid (i + 1) + D
  let c := yGrid j - D; let d := yGrid (j + 1) + D
  by_cases hab : a ≤ b
  · let u : ℝ × ℝ → ℝ := fun p ↦ L (w p)
    have hu : ContDiff ℝ 2 u := L.contDiff.comp hw
    have hrect_sub : Set.Icc a b ×ˢ Set.Icc c d ⊆ hatOmegaL xGrid yGrid D i j :=
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨⟨⟨by linarith [hx.1], hx.2⟩, hy⟩, hx.1⟩
    have hpde_u : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, screenedLaplaceOp η u p = 0 := fun p hp ↦ by
      have h0 := congrArg L (hpde (hrect_sub hp))
      have hwX : ContDiff ℝ 2 (fun x ↦ w (x, p.2)) :=
        hw.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))
      have hwY : ContDiff ℝ 2 (fun y ↦ w (p.1, y)) :=
        hw.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)
      have hxx := clm_deriv_twice (L := L) (t := p.1) hwX
      have hyy := clm_deriv_twice (L := L) (t := p.2) hwY
      simp only [Pi.zero_apply, map_zero, ellipticOp_def, laplacian2D_def, partialXX_def,
        partialYY_def, map_sub, map_add, ← Complex.real_smul, map_smul, smul_eq_mul] at h0
      rw [screenedLaplaceOp_def, laplacian2D_def, partialXX_def, partialYY_def]
      dsimp only [u]; rw [hxx, hyy]; exact h0
    have hout_u : ∀ p ∈ (Set.Icc a b ×ˢ ({c, d} : Set ℝ)) ∪ ({b} ×ˢ Set.Icc c d), u p = 0 :=
      fun p hp ↦ by simpa [u] using congrArg L (hout hp)
    have hrob_u : ∀ y ∈ Set.Icc c d, -partialX u (a, y) + p_l * u (a, y) = 0 := fun y hy ↦ by
      have hmem : (a, y) ∈ hatGammaL xGrid yGrid D i j := ⟨⟨⟨by linarith, hab⟩, hy⟩, rfl⟩
      have h0 := congrArg L (hrob hmem)
      have hwX : ContDiff ℝ 2 (fun x ↦ w (x, y)) :=
        hw.comp (contDiff_id.prodMk (contDiff_const (c := y)))
      have hdx := clm_deriv (L := L) (t := a) (hwX.differentiable (by norm_num) a)
      simp only [Pi.zero_apply, map_zero, robinLeftOp_def, partialX_def, map_add, map_neg,
        ← Complex.real_smul, map_smul, smul_eq_mul] at h0
      dsimp only [u] at hdx ⊢
      rw [partialX_def, hdx]; exact h0
    have hle := real_rect_nonpos_of_screenedLaplace hη hpl hu hpde_u hout_u hrob_u
    intro ⟨x, y⟩ ⟨⟨⟨_, hxb⟩, hy⟩, hxa⟩
    exact hle (x, y) ⟨⟨hxa, hxb⟩, hy⟩
  · rintro ⟨x, y⟩ ⟨⟨⟨_, hxb⟩, _⟩, hxa⟩
    exact absurd (hxa.trans hxb) hab

private lemma clm_eq_zero_on_hatOmegaL {xGrid yGrid : ℕ → ℝ} {D η p_l : ℝ} {i j : ℕ}
    (hD : 0 ≤ D) (hη : 0 < η) (hpl : 0 < p_l) (L : ℂ →L[ℝ] ℝ) {w : ℝ × ℝ → ℂ}
    (hw : ContDiff ℝ 2 w)
    (hpde : Set.EqOn (ellipticOp (η : ℂ) w) 0 (hatOmegaL xGrid yGrid D i j))
    (hout : Set.EqOn w 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hrob : Set.EqOn (robinLeftOp (p_l : ℂ) w) 0 (hatGammaL xGrid yGrid D i j))
    {p : ℝ × ℝ} (hp : p ∈ hatOmegaL xGrid yGrid D i j) : L (w p) = 0 :=
  le_antisymm (clm_nonpos_on_hatOmegaL hD hη hpl L hw hpde hout hrob p hp)
    (neg_nonpos.mp (clm_nonpos_on_hatOmegaL hD hη hpl (-L) hw hpde hout hrob p hp))

/-- Uniqueness of `C²` solutions to the left-truncated elliptic boundary-value problem Eq. (4.1) on
`hatOmegaL xGrid yGrid D i j` (`0 ≤ D`) for `ellipticOp (η : ℂ)` (`0 < η`), outer Dirichlet
termination `C = id`, and left Robin transmission `robinLeftOp (p_l : ℂ)` (`0 < p_l`), proved via
the 2D elliptic maximum principle and Hopf boundary derivative test. -/
theorem ellipticOp_robin_outerDirichlet_eqOn {xGrid yGrid : ℕ → ℝ} {D η p_l : ℝ} {i j : ℕ}
    (hD : 0 ≤ D) (hη : 0 < η) (hpl : 0 < p_l) {w₁ w₂ : ℝ × ℝ → ℂ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (h1_pde : Set.EqOn (ellipticOp (η : ℂ) w₁) 0 (hatOmegaL xGrid yGrid D i j))
    (h1_out : Set.EqOn w₁ 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (h2_pde : Set.EqOn (ellipticOp (η : ℂ) w₂) 0 (hatOmegaL xGrid yGrid D i j))
    (h2_out : Set.EqOn w₂ 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (htr : Set.EqOn (robinLeftOp (p_l : ℂ) w₁) (robinLeftOp (p_l : ℂ) w₂)
      (hatGammaL xGrid yGrid D i j)) :
    Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D i j) := by
  let w : ℝ × ℝ → ℂ := fun p ↦ w₁ p - w₂ p
  have hw : ContDiff ℝ 2 w := hw₁.sub hw₂
  have hpde : Set.EqOn (ellipticOp (η : ℂ) w) 0 (hatOmegaL xGrid yGrid D i j) := fun p hp ↦ by
    rw [ellipticOp_sub (η : ℂ) hw₁.contDiffAt hw₂.contDiffAt, h1_pde hp, h2_pde hp, sub_self]
    rfl
  have hout : Set.EqOn w 0 (hatOmegaLOuterBdry xGrid yGrid D i j) := fun p hp ↦ by
    dsimp only [w, Pi.zero_apply]; rw [h1_out hp, h2_out hp, sub_self]
  have hrob : Set.EqOn (robinLeftOp (p_l : ℂ) w) 0 (hatGammaL xGrid yGrid D i j) := fun p hp ↦ by
    rw [robinLeftOp_sub (p_l : ℂ) (hw₁.contDiffAt.of_le (by norm_num))
      (hw₂.contDiffAt.of_le (by norm_num)), htr hp, sub_self]; rfl
  intro p hp
  have hre := clm_eq_zero_on_hatOmegaL hD hη hpl Complex.reCLM hw hpde hout hrob hp
  have him := clm_eq_zero_on_hatOmegaL hD hη hpl Complex.imCLM hw hpde hout hrob hp
  exact sub_eq_zero.mp (Complex.ext hre him)

/-- General-shape patch transmission identity (Remark 4.5): on any `Ω_star ⊆ Ξ`, if `C²` solution
`v` solves `L v = f` on `Ξ` with `f = 0` on `Ω_star` and `C v = 0` on `Γ_out`, and `C²` solution `u`
is the unique `C²` solution on `Ω_star` of `L u = 0`, `C u = 0` on `Γ_out`, `B u = B v` on `Γ_tr`,
then `u = v` on `Ω_star`. -/
theorem patchTransmission_eqOn_general {Ξ Ω_star Γ_out Γ_tr : Set (ℝ × ℝ)} (hsub : Ω_star ⊆ Ξ)
    {L B C : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)} {f u v : ℝ × ℝ → ℂ}
    (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 2 v)
    (hv_pde : Set.EqOn (L v) f Ξ) (hf_zero : Set.EqOn f 0 Ω_star)
    (hv_outer : Set.EqOn (C v) 0 Γ_out) (hu_pde : Set.EqOn (L u) 0 Ω_star)
    (hu_outer : Set.EqOn (C u) 0 Γ_out) (hu_tr : Set.EqOn (B u) (B v) Γ_tr)
    (huniq : ∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
      Set.EqOn (L w₁) 0 Ω_star → Set.EqOn (C w₁) 0 Γ_out →
      Set.EqOn (L w₂) 0 Ω_star → Set.EqOn (C w₂) 0 Γ_out →
      Set.EqOn (B w₁) (B w₂) Γ_tr → Set.EqOn w₁ w₂ Ω_star) :
    Set.EqOn u v Ω_star :=
  huniq u v hu_reg hv_reg hu_pde hu_outer ((hv_pde.mono hsub).trans hf_zero) hv_outer hu_tr

/-- Horizontal-patch transmission identity (Lemma 4.1) on `hatOmegaL ⊆ pmlLeftPatch`. -/
theorem patchTransmission_left_eqOn {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid 0 ≤ xGrid i) {L B C : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)} {f u v : ℝ × ℝ → ℂ}
    (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 2 v)
    (hv_pde : Set.EqOn (L v) f (pmlLeftPatch xGrid yGrid D i j))
    (hf_zero : Set.EqOn f 0 (hatOmegaL xGrid yGrid D i j))
    (hv_outer : Set.EqOn (C v) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_pde : Set.EqOn (L u) 0 (hatOmegaL xGrid yGrid D i j))
    (hu_outer : Set.EqOn (C u) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_tr : Set.EqOn (B u) (B v) (hatGammaL xGrid yGrid D i j))
    (huniq : ∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
      Set.EqOn (L w₁) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₁) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (L w₂) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₂) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (B w₁) (B w₂) (hatGammaL xGrid yGrid D i j) →
      Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D i j)) :
    Set.EqOn u v (hatOmegaL xGrid yGrid D i j) :=
  patchTransmission_eqOn_general (hatOmegaL_subset_pmlLeftPatch hx)
    hu_reg hv_reg hv_pde hf_zero hv_outer hu_pde hu_outer hu_tr huniq

/-- Horizontal inductive transmission lemma (Lemma 4.6): yields `u_prev_l + u_prev_c = V_next_l f`
on `hatOmegaLR i j` and matching `B`-traces on `hatGammaL (i + 1) j` for every boundary operator
`B` local from `hatOmegaLR i j` to `hatGammaL (i + 1) j`. -/
theorem leftPatch_inductive_transmission {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : xGrid 0 ≤ xGrid i) {L B_prev C : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)}
    (V_next_l : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ)) {f u_prev_l u_prev_c v_prev_l : ℝ × ℝ → ℂ}
    (hu_l_reg : ContDiff ℝ 2 u_prev_l) (hu_c_reg : ContDiff ℝ 2 u_prev_c)
    (hv_prev_reg : ContDiff ℝ 2 v_prev_l) (hv_next_reg : ContDiff ℝ 2 (V_next_l f))
    (hv_pde : Set.EqOn (L v_prev_l) ((gridCell xGrid yGrid i j)ᶜ.indicator f)
      (pmlLeftPatch xGrid yGrid D i j))
    (hf_zero : Set.EqOn ((gridCell xGrid yGrid i j)ᶜ.indicator f) 0 (hatOmegaL xGrid yGrid D i j))
    (hv_outer : Set.EqOn (C v_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_pde : Set.EqOn (L u_prev_l) 0 (hatOmegaL xGrid yGrid D i j))
    (hu_outer : Set.EqOn (C u_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_tr : Set.EqOn (B_prev u_prev_l) (B_prev v_prev_l) (hatGammaL xGrid yGrid D i j))
    (huniq : ∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
      Set.EqOn (L w₁) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₁) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (L w₂) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₂) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (B_prev w₁) (B_prev w₂) (hatGammaL xGrid yGrid D i j) →
      Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D i j))
    (hpml_c : Set.EqOn u_prev_c (V_next_l ((gridCell xGrid yGrid i j).indicator f))
      (hatOmegaLR xGrid yGrid D i j))
    (hpml_l : Set.EqOn v_prev_l (V_next_l ((gridCell xGrid yGrid i j)ᶜ.indicator f))
      (hatOmegaLR xGrid yGrid D i j)) :
    Set.EqOn (u_prev_l + u_prev_c) (V_next_l f) (hatOmegaLR xGrid yGrid D i j) ∧
      ∀ B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ),
        IsLocalTraceOn B (hatOmegaLR xGrid yGrid D i j) (hatGammaL xGrid yGrid D (i + 1) j) →
        Set.EqOn (B (u_prev_l + u_prev_c)) (B (V_next_l f))
          (hatGammaL xGrid yGrid D (i + 1) j) := by
  have hprev : Set.EqOn u_prev_l v_prev_l (hatOmegaLR xGrid yGrid D i j) :=
    (patchTransmission_left_eqOn hx hu_l_reg hv_prev_reg hv_pde hf_zero hv_outer hu_pde hu_outer
      hu_tr huniq).mono (hatOmegaLR_subset_hatOmegaL xGrid yGrid D i j)
  have hsplit := (Set.indicator_self_add_compl (gridCell xGrid yGrid i j) f).symm
  have heq : Set.EqOn (u_prev_l + u_prev_c) (V_next_l f) (hatOmegaLR xGrid yGrid D i j) :=
    fun p hp ↦ calc
      (u_prev_l + u_prev_c) p = v_prev_l p + u_prev_c p := by rw [Pi.add_apply, hprev hp]
      _ = V_next_l ((gridCell xGrid yGrid i j)ᶜ.indicator f) p +
            V_next_l ((gridCell xGrid yGrid i j).indicator f) p := by rw [hpml_l hp, hpml_c hp]
      _ = (V_next_l ((gridCell xGrid yGrid i j).indicator f) +
            V_next_l ((gridCell xGrid yGrid i j)ᶜ.indicator f)) p := by rw [Pi.add_apply, add_comm]
      _ = V_next_l f p := by rw [← V_next_l.map_add, ← hsplit]
  exact ⟨heq, fun B hloc ↦ hloc _ _ (hu_l_reg.add hu_c_reg) hv_next_reg heq⟩

/-- Concrete Robin, Taylor, Després, and Ventcell interface-trace instantiation of Lemma 4.6 on a
strictly increasing checkerboard grid (`StrictMono xGrid`, `StrictMono yGrid`, `0 ≤ D`). -/
theorem leftPatch_inductive_robin_ventcell_traces {xGrid yGrid : ℕ → ℝ} {D : ℝ} {i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (hD : 0 ≤ D)
    {L B_prev C : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)}
    (V_next_l : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ)) {f u_prev_l u_prev_c v_prev_l : ℝ × ℝ → ℂ}
    (hu_l_reg : ContDiff ℝ 2 u_prev_l) (hu_c_reg : ContDiff ℝ 2 u_prev_c)
    (hv_prev_reg : ContDiff ℝ 2 v_prev_l) (hv_next_reg : ContDiff ℝ 2 (V_next_l f))
    (hv_pde : Set.EqOn (L v_prev_l) ((gridCell xGrid yGrid i j)ᶜ.indicator f)
      (pmlLeftPatch xGrid yGrid D i j))
    (hf_zero : Set.EqOn ((gridCell xGrid yGrid i j)ᶜ.indicator f) 0 (hatOmegaL xGrid yGrid D i j))
    (hv_outer : Set.EqOn (C v_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_pde : Set.EqOn (L u_prev_l) 0 (hatOmegaL xGrid yGrid D i j))
    (hu_outer : Set.EqOn (C u_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D i j))
    (hu_tr : Set.EqOn (B_prev u_prev_l) (B_prev v_prev_l) (hatGammaL xGrid yGrid D i j))
    (huniq : ∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
      Set.EqOn (L w₁) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₁) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (L w₂) 0 (hatOmegaL xGrid yGrid D i j) →
      Set.EqOn (C w₂) 0 (hatOmegaLOuterBdry xGrid yGrid D i j) →
      Set.EqOn (B_prev w₁) (B_prev w₂) (hatGammaL xGrid yGrid D i j) →
      Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D i j))
    (hpml_c : Set.EqOn u_prev_c (V_next_l ((gridCell xGrid yGrid i j).indicator f))
      (hatOmegaLR xGrid yGrid D i j))
    (hpml_l : Set.EqOn v_prev_l (V_next_l ((gridCell xGrid yGrid i j)ᶜ.indicator f))
      (hatOmegaLR xGrid yGrid D i j))
    (p_l p_v q_v : ℂ) :
    Set.EqOn (robinLeftOp p_l (u_prev_l + u_prev_c)) (robinLeftOp p_l (V_next_l f))
        (hatGammaL xGrid yGrid D (i + 1) j) ∧
      Set.EqOn (ventcellLeftOp p_v q_v (u_prev_l + u_prev_c))
        (ventcellLeftOp p_v q_v (V_next_l f)) (hatGammaL xGrid yGrid D (i + 1) j) := by
  have htr := (leftPatch_inductive_transmission (hx.monotone (Nat.zero_le i)) V_next_l hu_l_reg
    hu_c_reg hv_prev_reg hv_next_reg hv_pde hf_zero hv_outer hu_pde hu_outer hu_tr huniq hpml_c
    hpml_l).2
  exact ⟨htr _ (isLocalTraceOn_robinLeftOp_hatOmegaLR (hx (Nat.lt_succ_self i)) hD p_l),
    htr _ (isLocalTraceOn_ventcellLeftOp_hatOmegaLR (hx (Nat.lt_succ_self i))
      (hy (Nat.lt_succ_self j)) hD p_v q_v)⟩

private lemma ico_union_ico {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.Ico a c = Set.Ico a b ∪ Set.Ico b c ∧ Disjoint (Set.Ico a b) (Set.Ico b c) :=
  ⟨(Set.Ico_union_Ico_eq_Ico hab hbc).symm,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2⟩

private lemma blSource_split_left {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ} (hx : StrictMono xGrid) :
    dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl =
      dirSourceRegion xGrid yGrid M N i (j + 1) .b ∪
        dirSourceRegion xGrid yGrid M N i (j + 1) .bl ∧
    Disjoint (dirSourceRegion xGrid yGrid M N i (j + 1) .b)
      (dirSourceRegion xGrid yGrid M N i (j + 1) .bl) := by
  obtain ⟨hU, hD⟩ := ico_union_ico (hx.monotone (Nat.zero_le i)) (hx (Nat.lt_succ_self i)).le
  exact ⟨by simp only [dirSourceRegion_bl, dirSourceRegion_b, hU, Set.union_prod, Set.union_comm],
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hD h2.1 h1.1⟩

private lemma blSource_split_bot {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ} (hy : StrictMono yGrid) :
    dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl =
      dirSourceRegion xGrid yGrid M N (i + 1) j .l ∪
        dirSourceRegion xGrid yGrid M N (i + 1) j .bl ∧
    Disjoint (dirSourceRegion xGrid yGrid M N (i + 1) j .l)
      (dirSourceRegion xGrid yGrid M N (i + 1) j .bl) := by
  obtain ⟨hU, hD⟩ := ico_union_ico (hy.monotone (Nat.zero_le j)) (hy (Nat.lt_succ_self j)).le
  exact ⟨by simp only [dirSourceRegion_bl, dirSourceRegion_l, hU, Set.prod_union, Set.union_comm],
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hD h2.2 h1.2⟩

private lemma blSource_split_corner {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (f : ℝ × ℝ → ℂ) :
    (dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f =
      (dirSourceRegion xGrid yGrid M N i j .l).indicator f +
      (dirSourceRegion xGrid yGrid M N i j .b).indicator f +
      (dirSourceRegion xGrid yGrid M N i j .bl).indicator f +
      (dirSourceRegion xGrid yGrid M N i j .c).indicator f := by
  obtain ⟨hUL, hDL⟩ := blSource_split_left (yGrid := yGrid) (M := M) (N := N) (i := i) (j := j) hx
  obtain ⟨hUy, hDy⟩ := ico_union_ico (hy.monotone (Nat.zero_le j)) (hy (Nat.lt_succ_self j)).le
  have h1 : dirSourceRegion xGrid yGrid M N i (j + 1) .b =
      dirSourceRegion xGrid yGrid M N i j .b ∪ dirSourceRegion xGrid yGrid M N i j .c := by
    simp only [dirSourceRegion_b, dirSourceRegion_c, gridCell_def, hUy, Set.prod_union]
  have h2 : dirSourceRegion xGrid yGrid M N i (j + 1) .bl =
      dirSourceRegion xGrid yGrid M N i j .bl ∪ dirSourceRegion xGrid yGrid M N i j .l := by
    simp only [dirSourceRegion_bl, dirSourceRegion_l, hUy, Set.prod_union]
  have hd1 : Disjoint (dirSourceRegion xGrid yGrid M N i j .b)
      (dirSourceRegion xGrid yGrid M N i j .c) :=
    Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp hDy a.2 b.2
  have hd2 : Disjoint (dirSourceRegion xGrid yGrid M N i j .bl)
      (dirSourceRegion xGrid yGrid M N i j .l) :=
    Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp hDy a.2 b.2
  rw [hUL, Set.indicator_union_of_disjoint hDL f, h1, h2,
    Set.indicator_union_of_disjoint hd1 f, Set.indicator_union_of_disjoint hd2 f]
  ext p; simp only [Pi.add_apply]; abel

/-- Bottom-left corner inductive transmission lemma (Lemma 4.8): proves all three L-shaped block
restriction identities on `hatOmegaLRB i (j + 1)`, `hatOmegaLBT (i + 1) j`, and `gridCell i j`. -/
theorem bottomLeftPatch_inductive_transmission
    {xGrid yGrid : ℕ → ℝ} {D : ℝ} {M N i j : ℕ} (hx : StrictMono xGrid) (hy : StrictMono yGrid)
    (V_bl : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ))
    {f uL_b uL_bl uB_l uB_bl uC_l uC_b uC_bl uC_c : ℝ × ℝ → ℂ}
    (hL_b : Set.EqOn uL_b (V_bl ((dirSourceRegion xGrid yGrid M N i (j + 1) .b).indicator f))
      (hatOmegaLRB xGrid yGrid D i (j + 1)))
    (hL_bl : Set.EqOn uL_bl (V_bl ((dirSourceRegion xGrid yGrid M N i (j + 1) .bl).indicator f))
      (hatOmegaLRB xGrid yGrid D i (j + 1)))
    (hB_l : Set.EqOn uB_l (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) j .l).indicator f))
      (hatOmegaLBT xGrid yGrid D (i + 1) j))
    (hB_bl : Set.EqOn uB_bl (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) j .bl).indicator f))
      (hatOmegaLBT xGrid yGrid D (i + 1) j))
    (hC_l : Set.EqOn uC_l (V_bl ((dirSourceRegion xGrid yGrid M N i j .l).indicator f))
      (gridCell xGrid yGrid i j))
    (hC_b : Set.EqOn uC_b (V_bl ((dirSourceRegion xGrid yGrid M N i j .b).indicator f))
      (gridCell xGrid yGrid i j))
    (hC_bl : Set.EqOn uC_bl (V_bl ((dirSourceRegion xGrid yGrid M N i j .bl).indicator f))
      (gridCell xGrid yGrid i j))
    (hC_c : Set.EqOn uC_c (V_bl ((dirSourceRegion xGrid yGrid M N i j .c).indicator f))
      (gridCell xGrid yGrid i j)) :
    let v_bl := V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f)
    Set.EqOn (uL_b + uL_bl) v_bl (hatOmegaLRB xGrid yGrid D i (j + 1)) ∧
    Set.EqOn (uB_l + uB_bl) v_bl (hatOmegaLBT xGrid yGrid D (i + 1) j) ∧
    Set.EqOn (uC_l + uC_b + uC_bl + uC_c) v_bl (gridCell xGrid yGrid i j) := by
  dsimp only
  obtain ⟨hUL, hDL⟩ := blSource_split_left (yGrid := yGrid) (M := M) (N := N) (i := i) (j := j) hx
  obtain ⟨hUB, hDB⟩ := blSource_split_bot (xGrid := xGrid) (M := M) (N := N) (i := i) (j := j) hy
  have heqL : Set.EqOn (uL_b + uL_bl)
      (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f))
      (hatOmegaLRB xGrid yGrid D i (j + 1)) := fun p hp ↦ by
    rw [Pi.add_apply, hL_b hp, hL_bl hp, ← Pi.add_apply, ← V_bl.map_add, hUL,
      Set.indicator_union_of_disjoint hDL f]; rfl
  have heqB : Set.EqOn (uB_l + uB_bl)
      (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f))
      (hatOmegaLBT xGrid yGrid D (i + 1) j) := fun p hp ↦ by
    rw [Pi.add_apply, hB_l hp, hB_bl hp, ← Pi.add_apply, ← V_bl.map_add, hUB,
      Set.indicator_union_of_disjoint hDB f]; rfl
  have heqC : Set.EqOn (uC_l + uC_b + uC_bl + uC_c)
      (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f))
      (gridCell xGrid yGrid i j) := fun p hp ↦ by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hC_l hp, hC_b hp, hC_bl hp, hC_c hp,
      blSource_split_corner (M := M) (N := N) hx hy f, V_bl.map_add, V_bl.map_add, V_bl.map_add]
    simp only [Pi.add_apply]
  exact ⟨heqL, heqB, heqC⟩

/-- Remark 4.9 interface-trace evaluation on the vertical and horizontal legs of the bottom-left
corner interface `hatGammaBL` for `C²` solutions, instantiated on both general `IsLocalTraceOn`
operators and concrete normal-derivative `robinLeftOp` / `robinBottomOp` operators. -/
theorem bottomLeftPatch_inductive_traces
    {xGrid yGrid : ℕ → ℝ} {D : ℝ} {M N i j : ℕ} (hx : StrictMono xGrid) (hy : StrictMono yGrid)
    (hD : 0 ≤ D) (V_bl : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ))
    {f uL_b uL_bl uB_l uB_bl : ℝ × ℝ → ℂ}
    (huL_b : ContDiff ℝ 2 uL_b) (huL_bl : ContDiff ℝ 2 uL_bl)
    (huB_l : ContDiff ℝ 2 uB_l) (huB_bl : ContDiff ℝ 2 uB_bl)
    (hv_bl : ContDiff ℝ 2
      (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f)))
    (hL_b : Set.EqOn uL_b (V_bl ((dirSourceRegion xGrid yGrid M N i (j + 1) .b).indicator f))
      (hatOmegaLRB xGrid yGrid D i (j + 1)))
    (hL_bl : Set.EqOn uL_bl (V_bl ((dirSourceRegion xGrid yGrid M N i (j + 1) .bl).indicator f))
      (hatOmegaLRB xGrid yGrid D i (j + 1)))
    (hB_l : Set.EqOn uB_l (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) j .l).indicator f))
      (hatOmegaLBT xGrid yGrid D (i + 1) j))
    (hB_bl : Set.EqOn uB_bl (V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) j .bl).indicator f))
      (hatOmegaLBT xGrid yGrid D (i + 1) j))
    (p_l p_b : ℂ) :
    let v_bl := V_bl ((dirSourceRegion xGrid yGrid M N (i + 1) (j + 1) .bl).indicator f)
    (∀ (B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) (Γ : Set (ℝ × ℝ)),
      IsLocalTraceOn B (hatOmegaLRB xGrid yGrid D i (j + 1)) Γ →
      Set.EqOn (B (uL_b + uL_bl)) (B v_bl) Γ) ∧
    (∀ (B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) (Γ : Set (ℝ × ℝ)),
      IsLocalTraceOn B (hatOmegaLBT xGrid yGrid D (i + 1) j) Γ →
      Set.EqOn (B (uB_l + uB_bl)) (B v_bl) Γ) ∧
    Set.EqOn (robinLeftOp p_l (uL_b + uL_bl)) (robinLeftOp p_l v_bl)
      ({xGrid (i + 1)} ×ˢ Set.Icc (yGrid (j + 1)) (yGrid (j + 2) + D)) ∧
    Set.EqOn (robinBottomOp p_b (uB_l + uB_bl)) (robinBottomOp p_b v_bl)
      (Set.Icc (xGrid (i + 1)) (xGrid (i + 2) + D) ×ˢ {yGrid (j + 1)}) := by
  dsimp only
  have h3 := bottomLeftPatch_inductive_transmission (uC_l := V_bl
      ((dirSourceRegion xGrid yGrid M N i j .l).indicator f))
    (uC_b := V_bl ((dirSourceRegion xGrid yGrid M N i j .b).indicator f))
    (uC_bl := V_bl ((dirSourceRegion xGrid yGrid M N i j .bl).indicator f))
    (uC_c := V_bl ((dirSourceRegion xGrid yGrid M N i j .c).indicator f))
    hx hy V_bl hL_b hL_bl hB_l hB_bl
      (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
  exact ⟨fun B Γ hloc ↦ hloc _ _ (huL_b.add huL_bl) hv_bl h3.1,
    fun B Γ hloc ↦ hloc _ _ (huB_l.add huB_bl) hv_bl h3.2.1,
    isLocalTraceOn_robinLeftOp_hatOmegaLRB (hx (Nat.lt_succ_self i)) hD p_l _ _
      (huL_b.add huL_bl) hv_bl h3.1,
    isLocalTraceOn_robinBottomOp_hatOmegaLBT (hy (Nat.lt_succ_self j)) hD p_b _ _
      (huB_l.add huB_bl) hv_bl h3.2.1⟩

/-- Pairwise disjointness of the nine directional source regions around cell `(i, j)`. -/
theorem dirSourceRegion_pairwiseDisjoint {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) :
    Pairwise (Function.onFun Disjoint (dirSourceRegion xGrid yGrid M N i j)) := by
  have hxi := hx (Nat.lt_succ_self i); have hyj := hy (Nat.lt_succ_self j)
  intro d₁ d₂ hne; refine Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ ?_
  cases d₁ <;> cases d₂
  all_goals first
    | exact hne rfl
    | (simp only [dirSourceRegion, Set.mem_prod, Set.mem_Ico] at h1 h2; linarith)

/-- Exact partition identity: the union of the nine directional source regions around cell
`(i, j)` (`i < M`, `j < N`) equals `[xGrid 0, xGrid M) × [yGrid 0, yGrid N)`. -/
theorem iUnion_dirSourceRegion {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (hi : i < M) (hj : j < N) :
    (⋃ d : SweepDirection, dirSourceRegion xGrid yGrid M N i j d) =
      Set.Ico (xGrid 0) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid N) := by
  have hx0 := hx.monotone (Nat.zero_le i); have hxi := hx (Nat.lt_succ_self i)
  have hxM := hx.monotone hi; have hy0 := hy.monotone (Nat.zero_le j)
  have hyj := hy (Nat.lt_succ_self j); have hyN := hy.monotone hj
  ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨d, hd⟩
    cases d <;> simp only [dirSourceRegion, Set.mem_prod, Set.mem_Ico] at hd <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hxL, hxR⟩, ⟨hyL, hyR⟩⟩
    by_cases hx1 : x < xGrid i
    · by_cases hy1 : y < yGrid j; · exact ⟨.bl, ⟨hxL, hx1⟩, ⟨hyL, hy1⟩⟩
      by_cases hy2 : y < yGrid (j + 1); · exact ⟨.l, ⟨hxL, hx1⟩, ⟨le_of_not_gt hy1, hy2⟩⟩
      exact ⟨.tl, ⟨hxL, hx1⟩, ⟨le_of_not_gt hy2, hyR⟩⟩
    · by_cases hx2 : x < xGrid (i + 1)
      · by_cases hy1 : y < yGrid j; · exact ⟨.b, ⟨le_of_not_gt hx1, hx2⟩, ⟨hyL, hy1⟩⟩
        by_cases hy2 : y < yGrid (j + 1)
        · exact ⟨.c, ⟨le_of_not_gt hx1, hx2⟩, ⟨le_of_not_gt hy1, hy2⟩⟩
        exact ⟨.t, ⟨le_of_not_gt hx1, hx2⟩, ⟨le_of_not_gt hy2, hyR⟩⟩
      · by_cases hy1 : y < yGrid j; · exact ⟨.br, ⟨le_of_not_gt hx2, hxR⟩, ⟨hyL, hy1⟩⟩
        by_cases hy2 : y < yGrid (j + 1)
        · exact ⟨.r, ⟨le_of_not_gt hx2, hxR⟩, ⟨le_of_not_gt hy1, hy2⟩⟩
        exact ⟨.tr, ⟨le_of_not_gt hx2, hxR⟩, ⟨le_of_not_gt hy2, hyR⟩⟩

/-- Exact indicator sum over the nine directional source regions. -/
theorem sum_indicator_dirSourceRegion {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (hi : i < M) (hj : j < N) (f : ℝ × ℝ → ℂ) :
    (∑ d : SweepDirection, (dirSourceRegion xGrid yGrid M N i j d).indicator f) =
      (Set.Ico (xGrid 0) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid N)).indicator f := by
  have hdisj := dirSourceRegion_pairwiseDisjoint (M := M) (N := N) (i := i) (j := j) hx hy
  have hunion := iUnion_dirSourceRegion hx hy hi hj
  ext p; rw [Finset.sum_apply]
  by_cases hp : p ∈ Set.Ico (xGrid 0) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid N)
  · rw [Set.indicator_of_mem hp]
    obtain ⟨d₀, hd₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hp)
    rw [Finset.sum_eq_single d₀]
    · exact Set.indicator_of_mem hd₀ f
    · intro d _ hdne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hdne.symm) hd₀) f
    · intro h; exact absurd (Finset.mem_univ d₀) h
  · rw [Set.indicator_of_notMem hp]
    exact Finset.sum_eq_zero fun d _ ↦
      Set.indicator_of_notMem (fun hmem ↦ hp (hunion ▸ Set.mem_iUnion.mpr ⟨d, hmem⟩)) f

/-- Exact 9-direction L-sweep superposition on a general `M × N` checkerboard decomposition. -/
theorem nineDirection_superposition_eqOn {xGrid yGrid : ℕ → ℝ} {M N i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (hi : i < M) (hj : j < N)
    (U : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ)) (f : ℝ × ℝ → ℂ) (u_dir : SweepDirection → (ℝ × ℝ → ℂ))
    (hpml : ∀ d : SweepDirection,
      Set.EqOn (u_dir d) (U ((dirSourceRegion xGrid yGrid M N i j d).indicator f))
        (gridCell xGrid yGrid i j)) :
    Set.EqOn (fun p ↦ ∑ d : SweepDirection, u_dir d p)
      (U ((Set.Ico (xGrid 0) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid N)).indicator f))
      (gridCell xGrid yGrid i j) := fun p hp ↦ calc
  (∑ d : SweepDirection, u_dir d p)
      = ∑ d : SweepDirection, U ((dirSourceRegion xGrid yGrid M N i j d).indicator f) p :=
        Finset.sum_congr rfl fun d _ ↦ hpml d hp
  _ = (∑ d : SweepDirection, U ((dirSourceRegion xGrid yGrid M N i j d).indicator f)) p := by
        rw [Finset.sum_apply]
  _ = U (∑ d : SweepDirection, (dirSourceRegion xGrid yGrid M N i j d).indicator f) p := by
        rw [map_sum]
  _ = U ((Set.Ico (xGrid 0) (xGrid M) ×ˢ Set.Ico (yGrid 0) (yGrid N)).indicator f) p := by
        rw [sum_indicator_dirSourceRegion hx hy hi hj f]

/-- Exact 9-direction L-sweep superposition specialized to the `3 × 3` checkerboard grid. -/
theorem threeByThree_nineDirection_superposition_eqOn {xGrid yGrid : ℕ → ℝ} {i j : ℕ}
    (hx : StrictMono xGrid) (hy : StrictMono yGrid) (hi : i < 3) (hj : j < 3)
    (U : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ)) (f : ℝ × ℝ → ℂ) (u_dir : SweepDirection → (ℝ × ℝ → ℂ))
    (hpml : ∀ d : SweepDirection,
      Set.EqOn (u_dir d) (U ((dirSourceRegion xGrid yGrid 3 3 i j d).indicator f))
        (gridCell xGrid yGrid i j)) :
    Set.EqOn (fun p ↦ ∑ d : SweepDirection, u_dir d p)
      (U ((Set.Ico (xGrid 0) (xGrid 3) ×ˢ Set.Ico (yGrid 0) (yGrid 3)).indicator f))
      (gridCell xGrid yGrid i j) :=
  nineDirection_superposition_eqOn hx hy hi hj U f u_dir hpml

end CrossPointPatches

/-! ### 3. Intended-Domain Elliptic PDE Non-Vacuity & Locality Sharpness Witnesses -/

section Witnesses

open scoped Topology

private noncomputable def bump1D (t : ℝ) : ℝ := Real.smoothTransition (1 - t ^ 2)

private noncomputable def bump2D (xc yc : ℝ) (p : ℝ × ℝ) : ℝ :=
  bump1D (4 * (p.1 - xc)) * bump1D (4 * (p.2 - yc))

private noncomputable def bump2DC (xc yc : ℝ) (p : ℝ × ℝ) : ℂ := (bump2D xc yc p : ℂ)

private lemma contDiff_bump2D (xc yc : ℝ) : ContDiff ℝ 2 (bump2D xc yc) := by
  have hb1 : ContDiff ℝ 2 bump1D :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  exact (hb1.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))).mul
    (hb1.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const)))

private lemma contDiff_bump2DC (xc yc : ℝ) : ContDiff ℝ 2 (bump2DC xc yc) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_bump2D xc yc)

private lemma bump2DC_center_eq_one (xc yc : ℝ) : bump2DC xc yc (xc, yc) = 1 := by
  simp [bump2DC, bump2D, bump1D, Real.smoothTransition.one_of_one_le le_rfl]

private lemma bump2DC_ellipticOp_center_ne_zero (xc yc : ℝ) :
    ellipticOp 1 (bump2DC xc yc) (xc, yc) ≠ 0 := by
  have hle : ∀ p : ℝ × ℝ, bump2D xc yc p ≤ bump2D xc yc (xc, yc) := fun p ↦ by
    have h0 : bump2D xc yc (xc, yc) = 1 := by
      simp [bump2D, bump1D, Real.smoothTransition.one_of_one_le le_rfl]
    rw [h0]; dsimp only [bump2D, bump1D]
    nlinarith [Real.smoothTransition.le_one (1 - (4 * (p.1 - xc)) ^ 2),
      Real.smoothTransition.nonneg (1 - (4 * (p.2 - yc)) ^ 2),
      Real.smoothTransition.le_one (1 - (4 * (p.2 - yc)) ^ 2)]
  have hxx : partialXX (bump2D xc yc) (xc, yc) ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
    ((contDiff_bump2D xc yc).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt
    (Filter.Eventually.of_forall fun x ↦ hle (x, yc))
  have hyy : partialYY (bump2D xc yc) (xc, yc) ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
    ((contDiff_bump2D xc yc).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt
    (Filter.Eventually.of_forall fun y ↦ hle (xc, y))
  have hb0 : bump2D xc yc (xc, yc) = 1 := by
    simp [bump2D, bump1D, Real.smoothTransition.one_of_one_le le_rfl]
  have hpos : 0 < screenedLaplaceOp 1 (bump2D xc yc) (xc, yc) := by
    rw [screenedLaplaceOp_def, laplacian2D_def, hb0]; linarith
  have heq := ellipticOp_ofReal 1 (contDiff_bump2D xc yc).contDiffAt (p := (xc, yc))
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    show bump2DC xc yc = fun q ↦ (bump2D xc yc q : ℂ) from rfl]
  exact heq ▸ Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma bump2DC_vanish_of_outside {xc yc : ℝ} {p : ℝ × ℝ}
    (hp : 1 / 4 < |p.1 - xc| ∨ 1 / 4 < |p.2 - yc|) :
    bump2DC xc yc p = 0 ∧ robinLeftOp 1 (bump2DC xc yc) p = 0 ∧
      ellipticOp 1 (bump2DC xc yc) p = 0 := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 1 / 4 < |q.1 - xc| ∨ 1 / 4 < |q.2 - yc|}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))).union
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.sub continuous_const)))
  have hzero : ∀ q ∈ U, bump2DC xc yc q = 0 := fun q hq ↦ by
    rcases hq with hx | hy
    · have hsq : 1 - (4 * (q.1 - xc)) ^ 2 ≤ 0 := by
        have h1 : 1 < |4 * (q.1 - xc)| := by
          rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith
        nlinarith [sq_abs (4 * (q.1 - xc)), abs_nonneg (4 * (q.1 - xc))]
      simp [bump2DC, bump2D, bump1D, Real.smoothTransition.zero_of_nonpos hsq]
    · have hsq : 1 - (4 * (q.2 - yc)) ^ 2 ≤ 0 := by
        have h1 : 1 < |4 * (q.2 - yc)| := by
          rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith
        nlinarith [sq_abs (4 * (q.2 - yc)), abs_nonneg (4 * (q.2 - yc))]
      simp [bump2DC, bump2D, bump1D, Real.smoothTransition.zero_of_nonpos hsq]
  have hdx_zero : ∀ q ∈ U, partialX (bump2DC xc yc) q = 0 := fun q hq ↦ by
    have hev : (fun x ↦ bump2DC xc yc (x, q.2)) =ᶠ[𝓝 q.1] 0 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hq)] with x hx using hzero (x, q.2) hx
    rw [partialX_def, hev.deriv_eq]; simp
  have hdy_zero : ∀ q ∈ U, partialY (bump2DC xc yc) q = 0 := fun q hq ↦ by
    have hev : (fun y ↦ bump2DC xc yc (q.1, y)) =ᶠ[𝓝 q.2] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hq)] with y hy using hzero (q.1, y) hy
    rw [partialY_def, hev.deriv_eq]; simp
  have hxx : partialXX (bump2DC xc yc) p = 0 := by
    have hev : (fun x ↦ partialX (bump2DC xc yc) (x, p.2)) =ᶠ[𝓝 p.1] 0 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hp)] with x hx using hdx_zero (x, p.2) hx
    rw [show partialXX (bump2DC xc yc) p = deriv (fun x ↦ partialX (bump2DC xc yc) (x, p.2)) p.1
      from rfl, hev.deriv_eq]; simp
  have hyy : partialYY (bump2DC xc yc) p = 0 := by
    have hev : (fun y ↦ partialY (bump2DC xc yc) (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hp)] with y hy using hdy_zero (p.1, y) hy
    rw [show partialYY (bump2DC xc yc) p = deriv (fun y ↦ partialY (bump2DC xc yc) (p.1, y)) p.2
      from rfl, hev.deriv_eq]; simp
  exact ⟨hzero p hp,
    by simp [robinLeftOp_def, hdx_zero p hp, hzero p hp],
    by simp [ellipticOp_def, laplacian2D_def, hzero p hp, hxx, hyy]⟩

private noncomputable def witnessMu : ℝ := Real.sqrt (1 + (Real.pi / 2) ^ 2)

private noncomputable def witnessModeR (p : ℝ × ℝ) : ℝ :=
  Real.sinh (witnessMu * (5 / 2 - p.1)) * Real.sin (Real.pi * (p.2 - 1 / 2) / 2)

private noncomputable def witnessMode (p : ℝ × ℝ) : ℂ := (witnessModeR p : ℂ)

private lemma contDiff_witnessModeR : ContDiff ℝ 2 witnessModeR :=
  (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))).mul
    (Real.contDiff_sin.comp
      ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const 2))

private lemma contDiff_witnessMode : ContDiff ℝ 2 witnessMode :=
  Complex.ofRealCLM.contDiff.comp contDiff_witnessModeR

private lemma sinh_pos_of_pos_aux {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma witnessMode_pde (p : ℝ × ℝ) : ellipticOp 1 witnessMode p = 0 := by
  have hdx1 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sinh (witnessMu * (5 / 2 - t)))
      (-witnessMu * Real.cosh (witnessMu * (5 / 2 - x))) x := fun x ↦ by
    have hi : HasDerivAt (fun t : ℝ ↦ witnessMu * (5 / 2 - t)) (-witnessMu) x := by
      simpa using ((hasDerivAt_const x (5 / 2 : ℝ)).sub (hasDerivAt_id x)).const_mul witnessMu
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sinh (witnessMu * (5 / 2 - x))).comp x hi
  have hdx2 : HasDerivAt (fun x ↦ -witnessMu * Real.cosh (witnessMu * (5 / 2 - x)))
      (witnessMu ^ 2 * Real.sinh (witnessMu * (5 / 2 - p.1))) p.1 := by
    have hi : HasDerivAt (fun t : ℝ ↦ witnessMu * (5 / 2 - t)) (-witnessMu) p.1 := by
      simpa using ((hasDerivAt_const p.1 (5 / 2 : ℝ)).sub (hasDerivAt_id p.1)).const_mul witnessMu
    have hc : HasDerivAt (fun x ↦ Real.cosh (witnessMu * (5 / 2 - x)))
        (-witnessMu * Real.sinh (witnessMu * (5 / 2 - p.1))) p.1 := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cosh (witnessMu * (5 / 2 - p.1))).comp p.1 hi
    convert hc.const_mul (-witnessMu) using 1; ring
  have hdy1 : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.sin (Real.pi * (t - 1 / 2) / 2))
      ((Real.pi / 2) * Real.cos (Real.pi * (y - 1 / 2) / 2)) y := fun y ↦ by
    have hi : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 1 / 2) / 2) (Real.pi / 2) y := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id y).sub (hasDerivAt_const y (1 / 2 : ℝ))).const_mul Real.pi).div_const 2
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi * (y - 1 / 2) / 2)).comp y hi
  have hdy2 : HasDerivAt (fun y ↦ (Real.pi / 2) * Real.cos (Real.pi * (y - 1 / 2) / 2))
      (-(Real.pi / 2) ^ 2 * Real.sin (Real.pi * (p.2 - 1 / 2) / 2)) p.2 := by
    have hi : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 1 / 2) / 2) (Real.pi / 2) p.2 := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id p.2).sub (hasDerivAt_const p.2 (1 / 2 : ℝ))).const_mul Real.pi).div_const 2
    have hc : HasDerivAt (fun y ↦ Real.cos (Real.pi * (y - 1 / 2) / 2))
        (-(Real.pi / 2) * Real.sin (Real.pi * (p.2 - 1 / 2) / 2)) p.2 := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos (Real.pi * (p.2 - 1 / 2) / 2)).comp p.2 hi
    convert hc.const_mul (Real.pi / 2) using 1; ring
  have hxx : partialXX (E := ℝ) witnessModeR p = witnessMu ^ 2 * witnessModeR p := by
    let cy : ℝ := Real.sin (Real.pi * (p.2 - 1 / 2) / 2)
    have hd1 : ∀ x : ℝ, deriv (fun x' ↦ witnessModeR (x', p.2)) x =
        (-witnessMu * Real.cosh (witnessMu * (5 / 2 - x))) * cy := fun x ↦ by
      have h := ((hdx1 x).fun_mul (hasDerivAt_const x cy)).deriv
      dsimp only [witnessModeR]; rw [h]; ring
    have hd2 : deriv (fun x ↦ (-witnessMu * Real.cosh (witnessMu * (5 / 2 - x))) * cy) p.1 =
        (witnessMu ^ 2 * Real.sinh (witnessMu * (5 / 2 - p.1))) * cy := by
      have h := (hdx2.fun_mul (hasDerivAt_const p.1 cy)).deriv
      rw [h]; ring
    rw [partialXX_def, funext hd1, hd2]; dsimp only [witnessModeR, cy]; ring
  have hyy : partialYY (E := ℝ) witnessModeR p = -(Real.pi / 2) ^ 2 * witnessModeR p := by
    let cx : ℝ := Real.sinh (witnessMu * (5 / 2 - p.1))
    have hd1 : ∀ y : ℝ, deriv (fun y' ↦ witnessModeR (p.1, y')) y =
        cx * ((Real.pi / 2) * Real.cos (Real.pi * (y - 1 / 2) / 2)) := fun y ↦ by
      have h := ((hasDerivAt_const y cx).fun_mul (hdy1 y)).deriv
      dsimp only [witnessModeR]; rw [h]; ring
    have hd2 : deriv (fun y ↦ cx * ((Real.pi / 2) * Real.cos (Real.pi * (y - 1 / 2) / 2))) p.2 =
        cx * (-(Real.pi / 2) ^ 2 * Real.sin (Real.pi * (p.2 - 1 / 2) / 2)) := by
      have h := ((hasDerivAt_const p.2 cx).fun_mul hdy2).deriv
      rw [h]; ring
    rw [partialYY_def, funext hd1, hd2]; dsimp only [witnessModeR, cx]; ring
  have hmu_sq : witnessMu ^ 2 = 1 + (Real.pi / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hreal : screenedLaplaceOp 1 witnessModeR p = 0 := by
    rw [screenedLaplaceOp_def, laplacian2D_def, hxx, hyy, hmu_sq]; ring
  have heq := ellipticOp_ofReal 1 contDiff_witnessModeR.contDiffAt (p := p)
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    show witnessMode = fun q ↦ (witnessModeR q : ℂ) from rfl, heq, hreal, Complex.ofReal_zero]

private lemma witnessMode_outer_zero :
    Set.EqOn witnessMode 0
      (hatOmegaLOuterBdry (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) (1 / 2) 1 1) := by
  rintro ⟨x, y⟩ (⟨_, hy | hy⟩ | ⟨hx, _⟩)
  · have hy' : y = 1 / 2 := by linarith [show y = (1 : ℕ) - 1 / 2 from hy]
    simp [witnessMode, witnessModeR, hy']
  · have hy' : y = 5 / 2 := by linarith [show y = (1 + 1 : ℕ) + 1 / 2 from hy]
    dsimp only [witnessMode, witnessModeR, Pi.zero_apply]
    rw [hy', show Real.pi * (5 / 2 - 1 / 2) / 2 = Real.pi by ring, Real.sin_pi, mul_zero,
      Complex.ofReal_zero]
  · have hx' : x = 5 / 2 := by linarith [show x = (1 + 1 : ℕ) + 1 / 2 from hx]
    simp [witnessMode, witnessModeR, hx']

/-- Joint intended-domain non-vacuity witness for Section 4 (`patchTransmission_left_eqOn`,
`leftPatch_inductive_transmission`, and `leftPatch_inductive_robin_ventcell_traces`) on the `3 × 3`
unit checkerboard grid with `D = 1 / 2`, genuine 2D elliptic PDE `L = ellipticOp 1`, left Robin
transmission `B = robinLeftOp 1`, and outer Dirichlet termination `C = id`: exhibits non-zero `C²`
solutions `u_prev_l`, `u_prev_c`, `v_prev_l`, source `f` supported in both `Ω_{0,1}` and `Ω_{1,1}`,
and linear patch solver `V_next_l` satisfying every hypothesis simultaneously (with `huniq`
discharged by `ellipticOp_robin_outerDirichlet_eqOn`) and non-zero outgoing Robin trace on
`hatGammaL (1 / 2) 2 1`. -/
theorem exists_leftPatch_elliptic_witness :
    let xGrid : ℕ → ℝ := fun n ↦ (n : ℝ); let yGrid : ℕ → ℝ := fun n ↦ (n : ℝ)
    let D : ℝ := 1 / 2; let L := ellipticOp 1; let B := robinLeftOp 1; let C : (ℝ × ℝ → ℂ) → _ := id
    ∃ (V_next_l : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ)) (f u_prev_l u_prev_c v_prev_l : ℝ × ℝ → ℂ),
      ContDiff ℝ 2 u_prev_l ∧ ContDiff ℝ 2 u_prev_c ∧
      ContDiff ℝ 2 v_prev_l ∧ ContDiff ℝ 2 (V_next_l f) ∧
      u_prev_l (3 / 2, 3 / 2) ≠ 0 ∧ u_prev_c (3 / 2, 3 / 2) ≠ 0 ∧
      f (1 / 2, 3 / 2) ≠ 0 ∧ f (3 / 2, 3 / 2) ≠ 0 ∧
      Set.EqOn (L v_prev_l) ((gridCell xGrid yGrid 1 1)ᶜ.indicator f)
        (pmlLeftPatch xGrid yGrid D 1 1) ∧
      Set.EqOn ((gridCell xGrid yGrid 1 1)ᶜ.indicator f) 0 (hatOmegaL xGrid yGrid D 1 1) ∧
      Set.EqOn (C v_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) ∧
      Set.EqOn (L u_prev_l) 0 (hatOmegaL xGrid yGrid D 1 1) ∧
      Set.EqOn (C u_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) ∧
      Set.EqOn (B u_prev_l) (B v_prev_l) (hatGammaL xGrid yGrid D 1 1) ∧
      (∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
        Set.EqOn (L w₁) 0 (hatOmegaL xGrid yGrid D 1 1) →
        Set.EqOn (C w₁) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) →
        Set.EqOn (L w₂) 0 (hatOmegaL xGrid yGrid D 1 1) →
        Set.EqOn (C w₂) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) →
        Set.EqOn (B w₁) (B w₂) (hatGammaL xGrid yGrid D 1 1) →
        Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D 1 1)) ∧
      Set.EqOn u_prev_c (V_next_l ((gridCell xGrid yGrid 1 1).indicator f))
        (hatOmegaLR xGrid yGrid D 1 1) ∧
      Set.EqOn v_prev_l (V_next_l ((gridCell xGrid yGrid 1 1)ᶜ.indicator f))
        (hatOmegaLR xGrid yGrid D 1 1) ∧
      Set.EqOn (u_prev_l + u_prev_c) (V_next_l f) (hatOmegaLR xGrid yGrid D 1 1) ∧
      Set.EqOn (B (u_prev_l + u_prev_c)) (B (V_next_l f)) (hatGammaL xGrid yGrid D 2 1) ∧
      B (u_prev_l + u_prev_c) (2, 3 / 2) ≠ 0 := by
  intro xGrid yGrid D L B C
  let bL := bump2DC (1 / 2) (3 / 2); let bC := bump2DC (3 / 2) (3 / 2)
  let u_prev_l := witnessMode; let u_prev_c := bC
  let v_prev_l : ℝ × ℝ → ℂ := fun p ↦ witnessMode p + bL p
  let fL := L bL; let fC := L bC; let f : ℝ × ℝ → ℂ := fun p ↦ fL p + fC p
  let cL : ℂ := fL (1 / 2, 3 / 2); let cC : ℂ := fC (3 / 2, 3 / 2)
  have hcL : cL ≠ 0 := bump2DC_ellipticOp_center_ne_zero (1 / 2) (3 / 2)
  have hcC : cC ≠ 0 := bump2DC_ellipticOp_center_ne_zero (3 / 2) (3 / 2)
  let V_next_l : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ) :=
    { toFun := fun h p ↦ (h (1 / 2, 3 / 2) / cL) * v_prev_l p +
        (h (3 / 2, 3 / 2) / cC) * u_prev_c p
      map_add' := fun h₁ h₂ ↦ by ext p; simp only [Pi.add_apply]; ring
      map_smul' := fun r h ↦ by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hu_l_reg : ContDiff ℝ 2 u_prev_l := contDiff_witnessMode
  have hu_c_reg : ContDiff ℝ 2 u_prev_c := contDiff_bump2DC (3 / 2) (3 / 2)
  have hv_reg : ContDiff ℝ 2 v_prev_l := hu_l_reg.add (contDiff_bump2DC (1 / 2) (3 / 2))
  have hfL_out_cell : ∀ p ∈ gridCell xGrid yGrid 1 1, fL p = 0 := fun ⟨x, y⟩ hp ↦
    (bump2DC_vanish_of_outside (xc := 1 / 2) (yc := 3 / 2) (Or.inl (by
      have hx1 : (1 : ℝ) ≤ x := by simpa [xGrid] using hp.1.1
      rw [abs_of_pos (by linarith)]; linarith))).2.2
  have hfC_out_compl : ∀ p ∈ (gridCell xGrid yGrid 1 1)ᶜ, fC p = 0 := fun ⟨x, y⟩ hp ↦ by
    have hnot : ¬ ((1 ≤ x ∧ x < 2) ∧ (1 ≤ y ∧ y < 2)) := by
      simpa [gridCell_def, xGrid, yGrid] using hp
    refine (bump2DC_vanish_of_outside (xc := 3 / 2) (yc := 3 / 2) ?_).2.2
    by_cases hx1 : 1 ≤ x
    · by_cases hx2 : x < 2
      · by_cases hy1 : 1 ≤ y
        · have hy2 : 2 ≤ y := le_of_not_gt fun hlt ↦ hnot ⟨⟨hx1, hx2⟩, ⟨hy1, hlt⟩⟩
          exact Or.inr (by rw [abs_of_nonneg (by linarith)]; linarith)
        · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith)
    · exact Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
  have hind_compl : (gridCell xGrid yGrid 1 1)ᶜ.indicator f = fL := by
    ext p; by_cases hp : p ∈ gridCell xGrid yGrid 1 1
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), hfL_out_cell p hp]
    · rw [Set.indicator_of_mem hp]; dsimp only [f]; rw [hfC_out_compl p hp, add_zero]
  have hind_cell : (gridCell xGrid yGrid 1 1).indicator f = fC := by
    ext p; by_cases hp : p ∈ gridCell xGrid yGrid 1 1
    · rw [Set.indicator_of_mem hp]; dsimp only [f]; rw [hfL_out_cell p hp, zero_add]
    · rw [Set.indicator_of_notMem hp, hfC_out_compl p hp]
  have hfL_at_C : fL (3 / 2, 3 / 2) = 0 :=
    (bump2DC_vanish_of_outside (xc := 1 / 2) (yc := 3 / 2) (Or.inl (by norm_num))).2.2
  have hfC_at_L : fC (1 / 2, 3 / 2) = 0 :=
    (bump2DC_vanish_of_outside (xc := 3 / 2) (yc := 3 / 2) (Or.inl (by norm_num))).2.2
  have hV_fL : V_next_l fL = v_prev_l := by
    ext p; change (cL / cL) * v_prev_l p + (fL (3 / 2, 3 / 2) / cC) * u_prev_c p = v_prev_l p
    rw [div_self hcL, hfL_at_C, zero_div, one_mul, zero_mul, add_zero]
  have hV_fC : V_next_l fC = u_prev_c := by
    ext p; change (fC (1 / 2, 3 / 2) / cL) * v_prev_l p + (cC / cC) * u_prev_c p = u_prev_c p
    rw [hfC_at_L, zero_div, zero_mul, zero_add, div_self hcC, one_mul]
  have hV_f : V_next_l f = v_prev_l + u_prev_c := by
    rw [show f = fL + fC from rfl, V_next_l.map_add, hV_fL, hV_fC]
  have hv_pde : Set.EqOn (L v_prev_l) ((gridCell xGrid yGrid 1 1)ᶜ.indicator f)
      (pmlLeftPatch xGrid yGrid D 1 1) := fun p _ ↦ by
    rw [hind_compl]; dsimp only [L, v_prev_l, fL]
    rw [ellipticOp_add 1 contDiff_witnessMode.contDiffAt (contDiff_bump2DC _ _).contDiffAt,
      witnessMode_pde p, zero_add]
  have hf_zero : Set.EqOn ((gridCell xGrid yGrid 1 1)ᶜ.indicator f) 0
      (hatOmegaL xGrid yGrid D 1 1) := fun ⟨x, y⟩ ⟨_, hx1⟩ ↦ by
    have hx' : (1 : ℝ) ≤ x := by simpa [xGrid] using hx1
    rw [hind_compl]; exact (bump2DC_vanish_of_outside (xc := 1 / 2) (yc := 3 / 2)
      (Or.inl (by rw [abs_of_pos (by linarith)]; linarith))).2.2
  have hv_outer : Set.EqOn (C v_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) := by
    rintro ⟨x, y⟩ hp
    have hx1 : (1 : ℝ) ≤ x := by
      rcases hp with ⟨hxI, _⟩ | ⟨hxE, _⟩
      · simpa [xGrid] using hxI.1
      · have h52 : x = 5 / 2 := by linarith [show x = (1 + 1 : ℕ) + 1 / 2 from hxE]
        linarith
    have hb0 : bL (x, y) = 0 := (bump2DC_vanish_of_outside (xc := 1 / 2) (yc := 3 / 2)
      (p := (x, y)) (Or.inl (by rw [abs_of_pos (by linarith)]; linarith))).1
    dsimp only [C, id, v_prev_l, Pi.zero_apply]
    rw [witnessMode_outer_zero hp, Pi.zero_apply, hb0, add_zero]
  have hu_pde : Set.EqOn (L u_prev_l) 0 (hatOmegaL xGrid yGrid D 1 1) :=
    fun p _ ↦ witnessMode_pde p
  have hu_outer : Set.EqOn (C u_prev_l) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) :=
    witnessMode_outer_zero
  have hu_tr : Set.EqOn (B u_prev_l) (B v_prev_l) (hatGammaL xGrid yGrid D 1 1) := by
    rintro ⟨x, y⟩ ⟨_, hxEq⟩
    have hx1 : x = 1 := by simpa [xGrid] using hxEq
    have hb0 : robinLeftOp 1 bL (x, y) = 0 := (bump2DC_vanish_of_outside (xc := 1 / 2)
      (yc := 3 / 2) (p := (x, y)) (Or.inl (by rw [hx1]; norm_num))).2.1
    have hsub := robinLeftOp_sub 1 (u := v_prev_l) (v := u_prev_l) (p := (x, y))
      (hv_reg.contDiffAt.of_le (by norm_num)) (hu_l_reg.contDiffAt.of_le (by norm_num))
    have hdiff : (fun q ↦ v_prev_l q - u_prev_l q) = bL :=
      funext fun q ↦ by dsimp only [v_prev_l, u_prev_l]; ring
    rw [hdiff] at hsub; dsimp only [B]; linear_combination hsub - hb0
  have huniq : ∀ w₁ w₂ : ℝ × ℝ → ℂ, ContDiff ℝ 2 w₁ → ContDiff ℝ 2 w₂ →
      Set.EqOn (L w₁) 0 (hatOmegaL xGrid yGrid D 1 1) →
      Set.EqOn (C w₁) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) →
      Set.EqOn (L w₂) 0 (hatOmegaL xGrid yGrid D 1 1) →
      Set.EqOn (C w₂) 0 (hatOmegaLOuterBdry xGrid yGrid D 1 1) →
      Set.EqOn (B w₁) (B w₂) (hatGammaL xGrid yGrid D 1 1) →
      Set.EqOn w₁ w₂ (hatOmegaL xGrid yGrid D 1 1) := fun w₁ w₂ hw₁ hw₂ ↦ by
    simpa [L, B, C, D] using ellipticOp_robin_outerDirichlet_eqOn (xGrid := xGrid) (yGrid := yGrid)
      (D := 1 / 2) (η := 1) (p_l := 1) (i := 1) (j := 1) (by norm_num) one_pos one_pos hw₁ hw₂
  have hpml_c : Set.EqOn u_prev_c (V_next_l ((gridCell xGrid yGrid 1 1).indicator f))
      (hatOmegaLR xGrid yGrid D 1 1) := by rw [hind_cell, hV_fC]; exact Set.eqOn_refl _ _
  have hpml_l : Set.EqOn v_prev_l (V_next_l ((gridCell xGrid yGrid 1 1)ᶜ.indicator f))
      (hatOmegaLR xGrid yGrid D 1 1) := by rw [hind_compl, hV_fL]; exact Set.eqOn_refl _ _
  have hx_mono : StrictMono xGrid := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hy_mono : StrictMono yGrid := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hind_thm := leftPatch_inductive_transmission (hx_mono.monotone (Nat.zero_le 1)) V_next_l
    hu_l_reg hu_c_reg hv_reg (hV_f ▸ hv_reg.add hu_c_reg) hv_pde hf_zero hv_outer hu_pde hu_outer
    hu_tr huniq hpml_c hpml_l
  have htraces := leftPatch_inductive_robin_ventcell_traces hx_mono hy_mono
    (by norm_num : (0 : ℝ) ≤ D) V_next_l hu_l_reg hu_c_reg hv_reg (hV_f ▸ hv_reg.add hu_c_reg)
    hv_pde hf_zero hv_outer hu_pde hu_outer hu_tr huniq hpml_c hpml_l 1 1 0
  have hu_l_ne : u_prev_l (3 / 2, 3 / 2) ≠ 0 := by
    dsimp only [u_prev_l, witnessMode, witnessModeR]
    have hmu_pos : 0 < witnessMu := Real.sqrt_pos.mpr (by positivity)
    rw [show 5 / 2 - (3 / 2 : ℝ) = 1 by ring, mul_one,
      show Real.pi * (3 / 2 - 1 / 2) / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact Complex.ofReal_ne_zero.mpr (sinh_pos_of_pos_aux hmu_pos).ne'
  have hu_c_ne : u_prev_c (3 / 2, 3 / 2) ≠ 0 := by
    dsimp only [u_prev_c, bC]; rw [bump2DC_center_eq_one]; exact one_ne_zero
  have htrace_ne : B (u_prev_l + u_prev_c) (2, 3 / 2) ≠ 0 := by
    have hbC_zero : robinLeftOp 1 bC (2, 3 / 2) = 0 := (bump2DC_vanish_of_outside (xc := 3 / 2)
      (yc := 3 / 2) (p := (2, 3 / 2)) (Or.inl (by norm_num))).2.1
    have hadd : B (u_prev_l + u_prev_c) (2, 3 / 2) = B u_prev_l (2, 3 / 2) := by
      have hsub := robinLeftOp_sub 1 (u := u_prev_l + u_prev_c) (v := u_prev_l) (p := (2, 3 / 2))
        ((hu_l_reg.add hu_c_reg).contDiffAt.of_le (by norm_num))
        (hu_l_reg.contDiffAt.of_le (by norm_num))
      have hdiff : (fun q ↦ (u_prev_l + u_prev_c) q - u_prev_l q) = bC :=
        funext fun q ↦ by dsimp only [Pi.add_apply, u_prev_c]; ring
      rw [hdiff] at hsub; dsimp only [B]; linear_combination -hsub + hbC_zero
    rw [hadd]; dsimp only [B, u_prev_l]
    have hdx_mode : partialX (E := ℝ) witnessModeR (2, 3 / 2) =
        -witnessMu * Real.cosh (witnessMu / 2) := by
      have hi : HasDerivAt (fun t : ℝ ↦ witnessMu * (5 / 2 - t)) (-witnessMu) 2 := by
        simpa using ((hasDerivAt_const (2 : ℝ) (5 / 2 : ℝ)).sub (hasDerivAt_id 2)).const_mul
          witnessMu
      have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh (witnessMu * (5 / 2 - t)))
          (-witnessMu * Real.cosh (witnessMu * (5 / 2 - 2))) 2 := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sinh (witnessMu * (5 / 2 - 2))).comp 2 hi
      let cy : ℝ := Real.sin (Real.pi * ((3 / 2 : ℝ) - 1 / 2) / 2)
      have hs := (hsh.fun_mul (hasDerivAt_const 2 cy)).deriv
      rw [partialX_def, show (fun x ↦ witnessModeR (x, 3 / 2)) =
        fun x ↦ Real.sinh (witnessMu * (5 / 2 - x)) * cy from rfl]
      dsimp only; rw [hs]; dsimp only [cy]
      rw [show witnessMu * (5 / 2 - (2 : ℝ)) = witnessMu / 2 by ring,
        show Real.pi * ((3 / 2 : ℝ) - 1 / 2) / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      ring
    have hsliceR : DifferentiableAt ℝ (fun x ↦ witnessModeR (x, 3 / 2)) 2 :=
      ((contDiff_witnessModeR.comp
        (contDiff_id.prodMk (contDiff_const (c := (3 / 2 : ℝ))))).differentiable (by norm_num) 2)
    have hdxC : partialX witnessMode (2, 3 / 2) =
        (partialX (E := ℝ) witnessModeR (2, 3 / 2) : ℂ) := by
      simpa [partialX_def, witnessMode, Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.hasDerivAt.scomp (2 : ℝ) hsliceR.hasDerivAt).deriv
    have hmu_pos : 0 < witnessMu := Real.sqrt_pos.mpr (by positivity)
    have hpos : 0 < witnessMu * Real.cosh (witnessMu / 2) + Real.sinh (witnessMu / 2) :=
      add_pos (mul_pos hmu_pos (Real.cosh_pos _)) (sinh_pos_of_pos_aux (half_pos hmu_pos))
    rw [robinLeftOp_def, hdxC, hdx_mode]
    dsimp only [witnessMode, witnessModeR]
    rw [show witnessMu * (5 / 2 - (2 : ℝ)) = witnessMu / 2 by ring,
      show Real.pi * ((3 / 2 : ℝ) - 1 / 2) / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
      show -((-witnessMu * Real.cosh (witnessMu / 2) : ℝ) : ℂ) +
          1 * ((Real.sinh (witnessMu / 2) : ℝ) : ℂ) =
        ((witnessMu * Real.cosh (witnessMu / 2) + Real.sinh (witnessMu / 2) : ℝ) : ℂ) by
          push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨V_next_l, f, u_prev_l, u_prev_c, v_prev_l, hu_l_reg, hu_c_reg, hv_reg,
    hV_f ▸ hv_reg.add hu_c_reg, hu_l_ne, hu_c_ne,
    by dsimp only [f]; rw [hfC_at_L, add_zero]; exact hcL,
    by dsimp only [f]; rw [hfL_at_C, zero_add]; exact hcC,
    hv_pde, hf_zero, hv_outer, hu_pde, hu_outer, hu_tr, huniq, hpml_c, hpml_l,
    hind_thm.1, htraces.1, htrace_ne⟩

/-- Smooth (`C²`) negative witness for `IsLocalTraceOn`: the nonlocal shift operator
`u ↦ (fun _ ↦ u (-1, 0))` fails locality from `hatOmegaLR` to `hatGammaL` even on smooth
functions. -/
theorem exists_nonlocal_trace_witness :
    let xGrid : ℕ → ℝ := fun n ↦ (n : ℝ); let yGrid : ℕ → ℝ := fun n ↦ (n : ℝ)
    let B : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ) := fun u _ ↦ u (-1, 0)
    ¬ IsLocalTraceOn B (hatOmegaLR xGrid yGrid (1 / 2) 0 0)
        (hatGammaL xGrid yGrid (1 / 2) 1 0) := by
  dsimp only; intro hloc
  let u₁ : ℝ × ℝ → ℂ := fun _ ↦ 0
  let u₂ : ℝ × ℝ → ℂ := fun p ↦ (Real.smoothTransition (-p.1) : ℂ)
  have hu₁ : ContDiff ℝ 2 u₁ := contDiff_const
  have hu₂ : ContDiff ℝ 2 u₂ :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst.neg)
  have heq : Set.EqOn u₁ u₂
      (hatOmegaLR (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) (1 / 2) 0 0) :=
    fun ⟨x, _⟩ ⟨_, hx0, _⟩ ↦ by
      have hx0' : (0 : ℝ) ≤ x := by simpa using hx0
      simp [u₁, u₂, Real.smoothTransition.zero_of_nonpos (by linarith : -x ≤ 0)]
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈
      hatGammaL (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) (1 / 2) 1 0 :=
    ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
  have h01 := hloc u₁ u₂ hu₁ hu₂ heq hmem
  have hu₂_neg1 : u₂ (-1, 0) = 1 := by simp [u₂]
  simp [u₁, hu₂_neg1] at h01

end Witnesses

end Papers.arxiv_2207_09791
