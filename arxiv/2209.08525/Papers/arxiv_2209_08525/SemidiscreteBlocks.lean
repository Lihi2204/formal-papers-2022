module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2209_08525.SemidiscreteMatrix

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Semidiscrete Block Matrix Systems, Variational Equivalence, and Energy Dissipation

Formalizes under standard Lean axioms the block-matrix semidiscrete ODE systems from Section 2.2
(Eq. (11) and Eq. (12)) of Balázs Tóth, Zsombor Molnár,
and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined
theories of thermodynamics* (`arXiv:2209.08525v2`), together with their sign-flipped positive
energy forms and row-wise equivalence theorems.

## Main declarations

* Variational `omegaL2Inner` characterizations & basis-to-range equivalences:
  `gkVarEq1_eq_omegaL2Inner`, `gkVarEq2_eq_omegaL2Inner`, `mcvVarEq1_basis_iff_range`,
  `mcvVarEq2_basis_iff_range`.
* Boundary load vectors: `mcvLoadVec`, `gkFluxGradLoadVec`, `dotProduct_mcvLoadVec`.
* Block matrices & unfolding lemmas: `mcvBlockMatrixA`, `mcvBlockMatrixB`, `gkBlockMatrixA`,
  `gkBlockMatrixB`, `mcvPosBlockMatrixA`, `mcvDissBlockMatrixB`, `gkPosBlockMatrixA`,
  `gkDissBlockMatrixB`, and their `*_def` lemmas.
* Assembly & sign-flip equivalences: `mcv_matrix_eq_iff_variational`, `mcv_block_matrix_eq_iff`,
  `mcv_block_matrix_eq_iff_general`, `mcv_block_matrix_eq_iff_variational`,
  `mcv_pos_block_matrix_eq_iff`, `mcv_pos_block_matrix_eq_iff_block`,
  `gk_matrix_eq_iff_variational`, `gk_matrix_eq_homog_iff_variational`, `gk_block_matrix_eq_iff`,
  `gk_block_matrix_eq_iff_variational`, `gk_pos_block_matrix_eq_iff`,
  `gk_pos_block_matrix_eq_iff_block`.
* Symmetry, positive-definiteness, energy pairings & dissipation: `isSymm_mcvBlockMatrixA`,
  `isSymm_mcvBlockMatrixB`, `isSymm_gkBlockMatrixA`, `isSymm_gkBlockMatrixB`,
  `isSymm_mcvPosBlockMatrixA`, `isSymm_gkPosBlockMatrixA`, `posDef_mcvPosBlockMatrixA`,
  `posDef_gkPosBlockMatrixA`, `dotProduct_mcvPosBlockMatrixA_mulVec`,
  `dotProduct_gkPosBlockMatrixA_mulVec`, `dotProduct_mcvDissBlockMatrixB_mulVec`,
  `dotProduct_gkDissBlockMatrixB_mulVec`, `mcv_semidiscrete_energy_balance`,
  `mcv_semidiscrete_energy_dissipation`, `gk_semidiscrete_energy_balance`,
  `gk_semidiscrete_energy_dissipation`.

## Source correspondence

* Eq. (11): `mcvLoadVec`, `gkFluxGradLoadVec`,
  `mcv_matrix_eq_iff_variational`, `gk_matrix_eq_iff_variational`.
* Eq. (12): `mcvBlockMatrixA` .. `gkDissBlockMatrixB`,
  `mcv_block_matrix_eq_iff_variational`, `gk_block_matrix_eq_iff_variational`,
  `mcv_pos_block_matrix_eq_iff_block`, `gk_pos_block_matrix_eq_iff_block`,
  `isSymm_mcvBlockMatrixA` .. `posDef_gkPosBlockMatrixA`, `mcv_semidiscrete_energy_balance`,
  `gk_semidiscrete_energy_balance`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

section BlockSystems

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

private lemma omegaL2Inner_sum_right {ι : Type*} (s : Finset ι) (f : LebesgueL2 ℓ)
    (g : ι → LebesgueL2 ℓ) : omegaL2Inner f (∑ i ∈ s, g i) = ∑ i ∈ s, omegaL2Inner f (g i) := by
  simp only [omegaL2Inner_eq_inner, inner_sum]

private lemma posDef_of_symm_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hp : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs) fun w hw ↦ by
    rw [star_trivial]; exact hp w hw

/-- Reformulates `gkVarEq1` in terms of `omegaL2Inner`. -/
theorem gkVarEq1_eq_omegaL2Inner (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ)
    (q : SobolevH1 ℓ) (q_ell : ℝ) (u : SobolevH1 ℓ) : gkVarEq1 ρ cV hℓ T_dot q q_ell u ↔
      -(ρ * cV) * omegaL2Inner T_dot (TauCeti.W1p.value u) +
        omegaL2Inner (TauCeti.W1p.value q) (TauCeti.W1p.gradient u) = q_ell * rightTraceL hℓ u :=
  (gkVarEq1_iff_mcvVarEq1 ρ cV hℓ T_dot q q_ell u).trans
    (mcvVarEq1_eq_omegaL2Inner ρ cV hℓ T_dot (TauCeti.W1p.value q) q_ell u)

/-- Reformulates `gkVarEq2` in terms of `omegaL2Inner`. -/
theorem gkVarEq2_eq_omegaL2Inner (τ lam κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q_dot : LebesgueL2 ℓ)
    (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) :
    gkVarEq2 τ lam κ hℓ q_dot T q q'_zero q'_ell v ↔
      τ * omegaL2Inner q_dot (TauCeti.W1p.value v) +
          omegaL2Inner (TauCeti.W1p.value q) (TauCeti.W1p.value v) +
          lam * omegaL2Inner (TauCeti.W1p.gradient T) (TauCeti.W1p.value v) +
          κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient q) (TauCeti.W1p.gradient v) =
        κ ^ 2 * (q'_ell * rightTraceL hℓ v - q'_zero * leftTraceL hℓ v) := by
  rw [gkVarEq2_def, omegaL2Inner_def, omegaL2Inner_def, omegaL2Inner_def, omegaL2Inner_def]
  have hcm (c : ℝ) (f g : LebesgueL2 ℓ) : ∫ x in Set.Ioo 0 ℓ, c * f x * g x =
      c * ∫ x in Set.Ioo 0 ℓ, f x * g x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hcm τ q_dot _, hcm lam (TauCeti.W1p.gradient T) _, hcm (κ ^ 2) (TauCeti.W1p.gradient q) _]

/-- Consistent boundary Neumann load vector `d_i = \lambda \tilde{q}_\ell \phi_i(\ell)`. -/
@[expose]
def mcvLoadVec (lam : ℝ) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (q_ell : ℝ) : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ :=
  fun i ↦ lam * q_ell * rightTraceL (hmesh.lt_of_pos hn) (phiBasis hn hmesh p i)

@[simp] theorem mcvLoadVec_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (i : HpHomogLeftDOF n (fun _ ↦ p + 1)) : mcvLoadVec lam hn hmesh p q_ell i =
      lam * q_ell * rightTraceL (hmesh.lt_of_pos hn) (phiBasis hn hmesh p i) := rfl

/-- Boundary power pairing `t_vec ⬝ᵥ mcvLoadVec = \lambda \tilde{q}_\ell T_h(\ell)`. -/
theorem dotProduct_mcvLoadVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    t_vec ⬝ᵥ mcvLoadVec lam hn hmesh p q_ell = lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
      (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) := by
  rw [hpHomogLeftToSobolevH1_eq_sum_basis hn hmesh p t_vec, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [mcvLoadVec_apply, map_smul, smul_eq_mul]; ring

/-- Consistent GK boundary flux-gradient load `\kappa^2(q'(\ell)\psi_k(\ell)-q'(0)\psi_k(0))`. -/
@[expose] def gkFluxGradLoadVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q'_zero q'_ell : ℝ) :
    HpConformingDOF n (fun _ ↦ p + 1) → ℝ :=
  fun k ↦ κ ^ 2 * (q'_ell * rightTraceL (hmesh.lt_of_pos hn) (psiGKBasis hn hmesh p k) -
    q'_zero * leftTraceL (hmesh.lt_of_pos hn) (psiGKBasis hn hmesh p k))

@[simp] theorem gkFluxGradLoadVec_apply (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q'_zero q'_ell : ℝ)
    (k : HpConformingDOF n (fun _ ↦ p + 1)) : gkFluxGradLoadVec κ hn hmesh p q'_zero q'_ell k =
      κ ^ 2 * (q'_ell * rightTraceL (hmesh.lt_of_pos hn) (psiGKBasis hn hmesh p k) -
        q'_zero * leftTraceL (hmesh.lt_of_pos hn) (psiGKBasis hn hmesh p k)) := rfl
@[simp] theorem gkFluxGradLoadVec_zero (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkFluxGradLoadVec κ hn hmesh p 0 0 = 0 := by ext k; simp

/-- MCV block matrix `\mathcal{A}_{\mathrm{MCV}}` from Eq. (12). -/
@[expose] def mcvBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks (negSpecificHeatMatrix ρ cV lam hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p)

/-- Definitional unfolding lemma for `mcvBlockMatrixA`. -/
theorem mcvBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (negSpecificHeatMatrix ρ cV lam hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p) := rfl

/-- MCV block matrix `\mathcal{B}_{\mathrm{MCV}}` from Eq. (12). -/
@[expose] def mcvBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks 0 (mcvCouplingMatrix lam hn hmesh p)ᵀ
    (mcvCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p)

/-- Definitional unfolding lemma for `mcvBlockMatrixB`. -/
theorem mcvBlockMatrixB_def (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvBlockMatrixB lam hn hmesh p = Matrix.fromBlocks 0 (mcvCouplingMatrix lam hn hmesh p)ᵀ
      (mcvCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p) := rfl

/-- GK block matrix `\mathcal{A}_{\mathrm{GK}}` from Eq. (12). -/
@[expose] def gkBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks (negSpecificHeatMatrix ρ cV lam hn hmesh p) 0 0
    (gkRelaxationMatrix τ hn hmesh p)

/-- Definitional unfolding lemma for `gkBlockMatrixA`. -/
theorem gkBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (negSpecificHeatMatrix ρ cV lam hn hmesh p) 0 0 (gkRelaxationMatrix τ hn hmesh p) := rfl

/-- GK block matrix `\mathcal{B}_{\mathrm{GK}}` from Eq. (12). -/
@[expose] def gkBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks 0 (gkCouplingMatrix lam hn hmesh p)ᵀ
    (gkCouplingMatrix lam hn hmesh p) (gkConductivityMatrix κ hn hmesh p)

/-- Definitional unfolding lemma for `gkBlockMatrixB`. -/
theorem gkBlockMatrixB_def (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBlockMatrixB lam κ hn hmesh p = Matrix.fromBlocks 0 (gkCouplingMatrix lam hn hmesh p)ᵀ
      (gkCouplingMatrix lam hn hmesh p) (gkConductivityMatrix κ hn hmesh p) := rfl

/-- Sign-flipped positive-definite MCV energy matrix `\mathcal{A}_{\mathrm{MCV}}^+`. -/
@[expose] def mcvPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks (lam • specificHeatMatrix ρ cV hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p)

/-- Definitional unfolding lemma for `mcvPosBlockMatrixA`. -/
theorem mcvPosBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvPosBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (lam • specificHeatMatrix ρ cV hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p) := rfl

/-- Sign-flipped dissipative MCV block matrix `\mathcal{B}_{\mathrm{MCV}}^{\mathrm{diss}}`. -/
@[expose] def mcvDissBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks 0 (-(mcvCouplingMatrix lam hn hmesh p)ᵀ)
    (mcvCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p)

/-- Definitional unfolding lemma for `mcvDissBlockMatrixB`. -/
theorem mcvDissBlockMatrixB_def (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvDissBlockMatrixB lam hn hmesh p = Matrix.fromBlocks 0 (-(mcvCouplingMatrix lam hn hmesh p)ᵀ)
      (mcvCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p) := rfl

/-- Sign-flipped positive-definite GK energy matrix `\mathcal{A}_{\mathrm{GK}}^+`. -/
@[expose] def gkPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks (lam • specificHeatMatrix ρ cV hn hmesh p) 0 0
    (gkRelaxationMatrix τ hn hmesh p)

/-- Definitional unfolding lemma for `gkPosBlockMatrixA`. -/
theorem gkPosBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkPosBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (lam • specificHeatMatrix ρ cV hn hmesh p) 0 0 (gkRelaxationMatrix τ hn hmesh p) := rfl

/-- Sign-flipped dissipative GK block matrix `\mathcal{B}_{\mathrm{GK}}^{\mathrm{diss}}`. -/
@[expose] def gkDissBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks 0 (-(gkCouplingMatrix lam hn hmesh p)ᵀ)
    (gkCouplingMatrix lam hn hmesh p) (gkConductivityMatrix κ hn hmesh p)

/-- Definitional unfolding lemma for `gkDissBlockMatrixB`. -/
theorem gkDissBlockMatrixB_def (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkDissBlockMatrixB lam κ hn hmesh p = Matrix.fromBlocks 0
      (-(gkCouplingMatrix lam hn hmesh p)ᵀ) (gkCouplingMatrix lam hn hmesh p)
      (gkConductivityMatrix κ hn hmesh p) := rfl

private lemma row1_variational_iff {κ : Type*} [Fintype κ] (ρ cV : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (Q : Matrix κ (HpHomogLeftDOF n (fun _ ↦ p + 1)) ℝ) (q_L2 : LebesgueL2 ℓ) (q_vec : κ → ℝ)
    (hQ : ∀ j, (Qᵀ *ᵥ q_vec) j = lam * omegaL2Inner (TauCeti.W1p.gradient (phiBasis hn hmesh p j))
      q_L2) (t_dot : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (q_ell : ℝ) :
    negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot + Qᵀ *ᵥ q_vec =
        mcvLoadVec lam hn hmesh p q_ell ↔
      ∀ i, mcvVarEq1 ρ cV (hmesh.lt_of_pos hn)
        (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
        q_L2 q_ell (phiBasis hn hmesh p i) := by
  simp only [funext_iff, Pi.add_apply, negSpecificHeatMatrix_mulVec, hQ, mcvLoadVec_apply,
    mcvVarEq1_eq_omegaL2Inner]
  refine forall_congr' fun i ↦ ?_
  rw [omegaL2Inner_symm (TauCeti.W1p.value (phiBasis hn hmesh p i)),
    omegaL2Inner_symm (TauCeti.W1p.gradient (phiBasis hn hmesh p i))]
  exact ⟨fun hi ↦ mul_left_cancel₀ hlam (by linarith), fun hi ↦ by linarith [congrArg (lam * ·) hi]⟩

/-- Equivalence between the MCV two-equation matrix system and the Galerkin basis equations. -/
theorem mcv_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) (q_ell : ℝ) :
    let T_H1 := hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec
    let T_dot_L2 := TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot)
    let q_L2 := hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec
    let q_dot_L2 := hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_dot
    (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
        (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = mcvLoadVec lam hn hmesh p q_ell ∧
      mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
        mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) ↔
      ((∀ i, mcvVarEq1 ρ cV (hmesh.lt_of_pos hn) T_dot_L2 q_L2 q_ell (phiBasis hn hmesh p i)) ∧
       (∀ k, mcvVarEq2 τ lam q_dot_L2 q_L2 T_H1 (psiMCVBasis hmesh p k))) := by
  refine and_congr (row1_variational_iff ρ cV hlam hn hmesh p (mcvCouplingMatrix lam hn hmesh p)
      (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec) q_vec
      (mcvCouplingMatrix_transpose_mulVec lam hn hmesh p q_vec) t_dot q_ell) ?_
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, mcvRelaxationMatrix_mulVec,
    mcvCouplingMatrix_mulVec, mcvConductivityMatrix_mulVec, mcvVarEq2_eq_omegaL2Inner]
  refine forall_congr' fun k ↦ ?_
  rw [omegaL2Inner_symm (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh _ q_dot),
    omegaL2Inner_symm (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh _ q_vec)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Testing `mcvVarEq1` on `phiBasis` spans all test functions in the `V_h^0` range. -/
theorem mcvVarEq1_basis_iff_range (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (T_dot q : LebesgueL2 ℓ) (q_ell : ℝ) :
    (∀ i, mcvVarEq1 ρ cV (hmesh.lt_of_pos hn) T_dot q q_ell (phiBasis hn hmesh p i)) ↔
      (∀ u ∈ LinearMap.range (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1)),
        mcvVarEq1 ρ cV (hmesh.lt_of_pos hn) T_dot q q_ell u) := by
  refine ⟨fun h u ⟨c, hc⟩ ↦ ?_,
    fun h i ↦ h (phiBasis hn hmesh p i) ⟨Pi.single i 1, (phiBasis_def hn hmesh p i).symm⟩⟩
  rw [← hc, mcvVarEq1_eq_omegaL2Inner, hpHomogLeftToSobolevH1_eq_sum_basis hn hmesh p c,
    show TauCeti.W1p.value (∑ i, c i • phiBasis hn hmesh p i) =
      ∑ i, c i • TauCeti.W1p.value (phiBasis hn hmesh p i) by
      simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul],
    show TauCeti.W1p.gradient (∑ i, c i • phiBasis hn hmesh p i) =
      ∑ i, c i • TauCeti.W1p.gradient (phiBasis hn hmesh p i) by
      simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul],
    map_sum, omegaL2Inner_sum_right, omegaL2Inner_sum_right, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (mcvVarEq1_eq_omegaL2Inner ρ cV (hmesh.lt_of_pos hn) T_dot q q_ell
    (phiBasis hn hmesh p i)).mp (h i)
  simp only [omegaL2Inner_smul_right, map_smul, smul_eq_mul]; linarith [congrArg (c i * ·) hi]

/-- Testing `mcvVarEq2` on `psiMCVBasis` spans all test functions in the `Q_h` range. -/
theorem mcvVarEq2_basis_iff_range (τ lam : ℝ)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q_dot q : LebesgueL2 ℓ) (T : SobolevH1 ℓ) :
    (∀ k, mcvVarEq2 τ lam q_dot q T (psiMCVBasis hmesh p k)) ↔
      (∀ v ∈ LinearMap.range (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p)),
        mcvVarEq2 τ lam q_dot q T v) := by
  refine ⟨fun h v ⟨c, hc⟩ ↦ ?_,
    fun h k ↦ h (psiMCVBasis hmesh p k) ⟨Pi.single k 1, (psiMCVBasis_def hmesh p k).symm⟩⟩
  rw [← hc, mcvVarEq2_eq_omegaL2Inner, hpBrokenToLebesgueL2_eq_sum_basis hmesh p c]
  simp only [omegaL2Inner_sum_right, omegaL2Inner_smul_right, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := (mcvVarEq2_eq_omegaL2Inner τ lam q_dot q T (psiMCVBasis hmesh p k)).mp (h k)
  linarith [congrArg (c k * ·) hk]

private lemma sumElim_add_eq_iff {α β γ : Type*} [Add γ]
    (a₁ a₂ : α → γ) (b₁ b₂ : β → γ) (c : α → γ) (d : β → γ) :
    Sum.elim a₁ b₁ + Sum.elim a₂ b₂ = Sum.elim c d ↔ a₁ + a₂ = c ∧ b₁ + b₂ = d :=
  ⟨fun h ↦ ⟨funext fun x ↦ by simpa using congrFun h (Sum.inl x),
    funext fun y ↦ by simpa using congrFun h (Sum.inr y)⟩,
    fun ⟨ha, hb⟩ ↦ by ext x; rcases x with i | j <;> simp [← ha, ← hb]⟩

/-- Row-wise decomposition of the general MCV block matrix system with arbitrary flux load `d_q`.
-/
theorem mcv_block_matrix_eq_iff_general (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
          (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          mcvConductivityMatrix hmesh p *ᵥ q_vec = d_q) := by
  simp only [mcvBlockMatrixA_def, mcvBlockMatrixB_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_add_eq_iff, add_assoc]

/-- Row-wise decomposition of the MCV block matrix system Eq. (12). -/
theorem mcv_block_matrix_eq_iff (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d 0 ↔
      (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
          (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) :=
  mcv_block_matrix_eq_iff_general ρ cV τ lam hn hmesh p t_dot t_vec q_dot q_vec d 0

/-- Equivalence between the MCV block system Eq. (12) and the MCV variational equations. -/
theorem mcv_block_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) (q_ell : ℝ) :
    (mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec =
          Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0) ↔
      ((∀ i, mcvVarEq1 ρ cV (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec) q_ell (phiBasis hn hmesh p i)) ∧
       (∀ k, mcvVarEq2 τ lam (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_dot)
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec)
          (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) (psiMCVBasis hmesh p k))) :=
  (mcv_block_matrix_eq_iff ρ cV τ lam hn hmesh p t_dot t_vec q_dot q_vec _).trans
    (mcv_matrix_eq_iff_variational hlam hn hmesh p t_dot t_vec q_dot q_vec q_ell)

/-- Row-wise decomposition of the sign-flipped positive-energy MCV block system. -/
theorem mcv_pos_block_matrix_eq_iff (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvDissBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      ((lam • specificHeatMatrix ρ cV hn hmesh p) *ᵥ t_dot -
          (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          mcvConductivityMatrix hmesh p *ᵥ q_vec = d_q) := by
  simp only [mcvPosBlockMatrixA_def, mcvDissBlockMatrixB_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_add_eq_iff, add_assoc]
  rw [← sub_eq_add_neg]

/-- Equivalence between the GK matrix equations (with `gkFluxGradLoadVec`) and `gkVarEq1`/`2`. -/
theorem gk_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (κ : ℝ) (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (q_ell q'_zero q'_ell : ℝ) :
    let T_H1 := hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec
    let T_dot_L2 := TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot)
    let q_H1 := hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_vec
    let q_dot_L2 := TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot)
    (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
        (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = mcvLoadVec lam hn hmesh p q_ell ∧
      gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
        gkConductivityMatrix κ hn hmesh p *ᵥ q_vec =
        gkFluxGradLoadVec κ hn hmesh p q'_zero q'_ell) ↔
      ((∀ i, gkVarEq1 ρ cV (hmesh.lt_of_pos hn) T_dot_L2 q_H1 q_ell (phiBasis hn hmesh p i)) ∧
       (∀ k, gkVarEq2 τ lam κ (hmesh.lt_of_pos hn) q_dot_L2 T_H1 q_H1 q'_zero q'_ell
          (psiGKBasis hn hmesh p k))) := by
  intro T_H1 T_dot_L2 q_H1 q_dot_L2
  have h1 := row1_variational_iff ρ cV hlam hn hmesh p (gkCouplingMatrix lam hn hmesh p)
    (TauCeti.W1p.value q_H1) q_vec (gkCouplingMatrix_transpose_mulVec lam hn hmesh p q_vec) t_dot
    q_ell
  simp_rw [← gkVarEq1_iff_mcvVarEq1] at h1; refine and_congr h1 ?_
  simp only [funext_iff, Pi.add_apply, gkRelaxationMatrix_mulVec, gkCouplingMatrix_mulVec,
    gkConductivityMatrix_mulVec, gkFluxGradLoadVec_apply, gkVarEq2_eq_omegaL2Inner]
  refine forall_congr' fun k ↦ ?_; dsimp only [q_dot_L2, q_H1, T_H1]
  rw [omegaL2Inner_symm (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh _ q_dot)),
    omegaL2Inner_symm (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh _ q_vec)),
    omegaL2Inner_symm (TauCeti.W1p.gradient (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh _ q_vec))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Homogeneous (`q'(0) = q'(\ell) = 0`) specialization of `gk_matrix_eq_iff_variational`. -/
theorem gk_matrix_eq_homog_iff_variational {ρ cV τ lam : ℝ} (κ : ℝ) (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (q_ell : ℝ) :
    (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
        (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = mcvLoadVec lam hn hmesh p q_ell ∧
      gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
        gkConductivityMatrix κ hn hmesh p *ᵥ q_vec = 0) ↔
      ((∀ i, gkVarEq1 ρ cV (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_vec) q_ell (phiBasis hn hmesh p i)) ∧
       (∀ k, gkVarEq2 τ lam κ (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot))
          (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_vec) 0 0
          (psiGKBasis hn hmesh p k))) := by
  simpa only [gkFluxGradLoadVec_zero] using
    gk_matrix_eq_iff_variational κ hlam hn hmesh p t_dot t_vec q_dot q_vec q_ell 0 0

/-- Row-wise decomposition of the GK block matrix system Eq. (12). -/
theorem gk_block_matrix_eq_iff (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        gkBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
          (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          gkConductivityMatrix κ hn hmesh p *ᵥ q_vec = d_q) := by
  simp only [gkBlockMatrixA_def, gkBlockMatrixB_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_add_eq_iff, add_assoc]

/-- Equivalence between the homogeneous GK block system Eq. (12) and `gkVarEq1`/`2`. -/
theorem gk_block_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (κ : ℝ) (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (q_ell : ℝ) :
    (gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        gkBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec =
          Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0) ↔
      ((∀ i, gkVarEq1 ρ cV (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_vec) q_ell (phiBasis hn hmesh p i)) ∧
       (∀ k, gkVarEq2 τ lam κ (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot))
          (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_vec) 0 0
          (psiGKBasis hn hmesh p k))) :=
  (gk_block_matrix_eq_iff ρ cV τ lam κ hn hmesh p t_dot t_vec q_dot q_vec _ 0).trans
    (gk_matrix_eq_homog_iff_variational κ hlam hn hmesh p t_dot t_vec q_dot q_vec q_ell)

/-- Row-wise decomposition of the sign-flipped positive-energy GK block system. -/
theorem gk_pos_block_matrix_eq_iff (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        gkDissBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      ((lam • specificHeatMatrix ρ cV hn hmesh p) *ᵥ t_dot -
          (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          gkConductivityMatrix κ hn hmesh p *ᵥ q_vec = d_q) := by
  simp only [gkPosBlockMatrixA_def, gkDissBlockMatrixB_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_add_eq_iff, add_assoc]
  rw [← sub_eq_add_neg]

private lemma row1_sign_flip_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam : ℝ) (C : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (t_dot : ι → ℝ) (q_vec : κ → ℝ) (d : ι → ℝ) :
    (lam • C) *ᵥ t_dot - Qᵀ *ᵥ q_vec = -d ↔ ((-lam) • C) *ᵥ t_dot + Qᵀ *ᵥ q_vec = d := by
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, neg_mul]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro hi <;> linarith

/-- Equivalence between the sign-flipped positive-energy and original MCV block systems. -/
theorem mcv_pos_block_matrix_eq_iff_block (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z_dot z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        mcvDissBlockMatrixB lam hn hmesh p *ᵥ z = Sum.elim (-d) d_q ↔
      mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        mcvBlockMatrixB lam hn hmesh p *ᵥ z = Sum.elim d d_q := by
  rw [show z_dot = Sum.elim (z_dot ∘ Sum.inl) (z_dot ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    mcv_pos_block_matrix_eq_iff, mcv_block_matrix_eq_iff_general, negSpecificHeatMatrix_def]
  exact and_congr_left fun _ ↦
    row1_sign_flip_iff lam (specificHeatMatrix ρ cV hn hmesh p) (mcvCouplingMatrix lam hn hmesh p)
      (z_dot ∘ Sum.inl) (z ∘ Sum.inr) d

/-- Equivalence between the sign-flipped positive-energy and original GK block systems. -/
theorem gk_pos_block_matrix_eq_iff_block (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z_dot z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        gkDissBlockMatrixB lam κ hn hmesh p *ᵥ z = Sum.elim (-d) d_q ↔
      gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        gkBlockMatrixB lam κ hn hmesh p *ᵥ z = Sum.elim d d_q := by
  rw [show z_dot = Sum.elim (z_dot ∘ Sum.inl) (z_dot ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    gk_pos_block_matrix_eq_iff, gk_block_matrix_eq_iff, negSpecificHeatMatrix_def]
  exact and_congr_left fun _ ↦
    row1_sign_flip_iff lam (specificHeatMatrix ρ cV hn hmesh p) (gkCouplingMatrix lam hn hmesh p)
      (z_dot ∘ Sum.inl) (z ∘ Sum.inr) d

/-- Symmetry of the MCV block matrix `mcvBlockMatrixA`. -/
theorem isSymm_mcvBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  (mcvBlockMatrixA_def ρ cV τ lam hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨isSymm_negSpecificHeatMatrix ρ cV lam hn hmesh p, Matrix.transpose_zero, Matrix.transpose_zero,
      isSymm_mcvRelaxationMatrix τ hmesh p⟩
/-- Symmetry of the MCV block matrix `mcvBlockMatrixB`. -/
theorem isSymm_mcvBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvBlockMatrixB lam hn hmesh p).IsSymm :=
  (mcvBlockMatrixB_def lam hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.isSymm_zero, rfl, Matrix.transpose_transpose _, isSymm_mcvConductivityMatrix hmesh p⟩
/-- Symmetry of the GK block matrix `gkBlockMatrixA`. -/
theorem isSymm_gkBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  (gkBlockMatrixA_def ρ cV τ lam hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨isSymm_negSpecificHeatMatrix ρ cV lam hn hmesh p, Matrix.transpose_zero, Matrix.transpose_zero,
      isSymm_gkRelaxationMatrix τ hn hmesh p⟩
/-- Symmetry of the GK block matrix `gkBlockMatrixB`. -/
theorem isSymm_gkBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkBlockMatrixB lam κ hn hmesh p).IsSymm :=
  (gkBlockMatrixB_def lam κ hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.isSymm_zero, rfl, Matrix.transpose_transpose _,
      isSymm_gkConductivityMatrix κ hn hmesh p⟩

/-- Symmetry of the positive-energy MCV block matrix `mcvPosBlockMatrixA`. -/
theorem isSymm_mcvPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  (mcvPosBlockMatrixA_def ρ cV τ lam hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨(isSymm_specificHeatMatrix ρ cV hn hmesh p).smul lam, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_mcvRelaxationMatrix τ hmesh p⟩

/-- Symmetry of the positive-energy GK block matrix `gkPosBlockMatrixA`. -/
theorem isSymm_gkPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkPosBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  (gkPosBlockMatrixA_def ρ cV τ lam hn hmesh p).symm ▸ Matrix.isSymm_fromBlocks_iff.mpr
    ⟨(isSymm_specificHeatMatrix ρ cV hn hmesh p).smul lam, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_gkRelaxationMatrix τ hn hmesh p⟩

private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine posDef_of_symm_pos (Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, Matrix.transpose_zero, Matrix.transpose_zero,
      Matrix.isHermitian_iff_isSymm.mp hD.isHermitian⟩) fun z hz ↦ ?_
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from by ext i; rcases i with i | j <;> rfl]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) := by
    simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  by_cases hnl : (z ∘ Sum.inl) ≠ 0
  · linarith [show 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) from
      by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hnl]
  · have hnr : (z ∘ Sum.inr) ≠ 0 := fun h ↦ hz (funext fun x ↦ by
      cases x with | inl i => exact congrFun (not_not.mp hnl) i | inr j => exact congrFun h j)
    linarith [show 0 < (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) from
      by simpa only [star_trivial] using hD.dotProduct_mulVec_pos hnr]

private lemma posDef_lam_smul_specificHeatMatrix {ρ cV lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (lam • specificHeatMatrix ρ cV hn hmesh p).PosDef :=
  posDef_of_symm_pos ((isSymm_specificHeatMatrix ρ cV hn hmesh p).smul lam) fun w hw ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hlam (by simpa only [star_trivial] using
      (posDef_specificHeatMatrix hρ hcV hn hmesh p).dotProduct_mulVec_pos hw)

/-- Positive definiteness of `mcvPosBlockMatrixA` for `0 < ρ, cV, τ, λ`. -/
theorem posDef_mcvPosBlockMatrixA {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p).PosDef :=
  posDef_fromBlocks_diag (posDef_lam_smul_specificHeatMatrix hρ hcV hlam hn hmesh p)
    (posDef_mcvRelaxationMatrix hτ hmesh p)
/-- Positive definiteness of `gkPosBlockMatrixA` for `0 < ρ, cV, τ, λ`. -/
theorem posDef_gkPosBlockMatrixA {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (gkPosBlockMatrixA ρ cV τ lam hn hmesh p).PosDef :=
  posDef_fromBlocks_diag (posDef_lam_smul_specificHeatMatrix hρ hcV hlam hn hmesh p)
    (posDef_gkRelaxationMatrix hτ hn hmesh p)

/-- Energy inner product representation of `mcvPosBlockMatrixA`. -/
theorem dotProduct_mcvPosBlockMatrixA_mulVec (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t₁ t₂ : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q₁ q₂ : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Sum.elim t₁ q₁ ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t₂ q₂) =
      lam * (ρ * cV) * omegaL2Inner
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₁))
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₂)) +
        τ * omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q₁)
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q₂) := by
  simp only [mcvPosBlockMatrixA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_specificHeatMatrix_mulVec,
    dotProduct_mcvRelaxationMatrix_mulVec, mul_assoc]

/-- Energy inner product representation of `gkPosBlockMatrixA`. -/
theorem dotProduct_gkPosBlockMatrixA_mulVec (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t₁ t₂ : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q₁ q₂ : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    Sum.elim t₁ q₁ ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t₂ q₂) =
      lam * (ρ * cV) * omegaL2Inner
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₁))
          (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₂)) +
        τ * omegaL2Inner
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q₁))
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) q₂)) := by
  simp only [gkPosBlockMatrixA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_specificHeatMatrix_mulVec,
    dotProduct_gkRelaxationMatrix_mulVec, mul_assoc]

private lemma dotProduct_dissBlock_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix κ ι ℝ) (K : Matrix κ κ ℝ) (t_vec : ι → ℝ) (q_vec : κ → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ (Matrix.fromBlocks 0 (-Qᵀ) Q K *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (K *ᵥ q_vec) := by
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_neg,
    dotProduct_add]
  rw [show t_vec ⬝ᵥ (Qᵀ *ᵥ q_vec) = q_vec ⬝ᵥ (Q *ᵥ t_vec) from
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring

/-- Quadratic dissipation form of `mcvDissBlockMatrixB`: skew-symmetric coupling terms cancel. -/
theorem dotProduct_mcvDissBlockMatrixB_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ (mcvDissBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (mcvConductivityMatrix hmesh p *ᵥ q_vec) :=
  dotProduct_dissBlock_mulVec _ _ t_vec q_vec
/-- Quadratic dissipation form of `gkDissBlockMatrixB`: skew-symmetric coupling terms cancel. -/
theorem dotProduct_gkDissBlockMatrixB_mulVec (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ)
    (q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ (gkDissBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (gkConductivityMatrix κ hn hmesh p *ᵥ q_vec) :=
  dotProduct_dissBlock_mulVec _ _ t_vec q_vec

private lemma block_energy_balance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam : ℝ) (Cpos : Matrix ι ι ℝ) (T K : Matrix κ κ ℝ) (Q : Matrix κ ι ℝ)
    {t_dot t_vec : ι → ℝ} {q_dot q_vec : κ → ℝ} {d : ι → ℝ}
    (hrow1 : ((-lam) • Cpos) *ᵥ t_dot + Qᵀ *ᵥ q_vec = d)
    (hrow2 : T *ᵥ q_dot + Q *ᵥ t_vec + K *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ (Matrix.fromBlocks (lam • Cpos) 0 0 T *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (K *ᵥ q_vec) = t_vec ⬝ᵥ (-d) := by
  have h1 : (lam • Cpos) *ᵥ t_dot = Qᵀ *ᵥ q_vec - d := by
    ext i; have hi := congrFun hrow1 i
    simp only [Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul] at hi
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linarith
  have h2 : T *ᵥ q_dot = -(Q *ᵥ t_vec) - K *ᵥ q_vec := by
    ext k; have hk := congrFun hrow2 k; simp only [Pi.add_apply, Pi.zero_apply] at hk
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, h1, h2, dotProduct_sub,
    dotProduct_neg]
  rw [show t_vec ⬝ᵥ (Qᵀ *ᵥ q_vec) = q_vec ⬝ᵥ (Q *ᵥ t_vec) from
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring

private lemma energy_dissipation_of_balance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Apos : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (K : Matrix κ κ ℝ) (hK : K.PosDef)
    {t_dot t_vec : ι → ℝ} {q_dot q_vec : κ → ℝ} {d : ι → ℝ} {rhs : ℝ}
    (hbal : Sum.elim t_vec q_vec ⬝ᵥ (Apos *ᵥ Sum.elim t_dot q_dot) + q_vec ⬝ᵥ (K *ᵥ q_vec) =
      t_vec ⬝ᵥ (-d)) (hd : t_vec ⬝ᵥ (-d) = rhs) :
    Sum.elim t_vec q_vec ⬝ᵥ (Apos *ᵥ Sum.elim t_dot q_dot) ≤ rhs := by
  have hnn : 0 ≤ q_vec ⬝ᵥ (K *ᵥ q_vec) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg q_vec
  linarith

/-- Semidiscrete energy balance for any solution of the MCV matrix system. -/
theorem mcv_semidiscrete_energy_balance (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ} {d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    (hrow1 : negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d)
    (hrow2 : mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (mcvConductivityMatrix hmesh p *ᵥ q_vec) = t_vec ⬝ᵥ (-d) :=
  block_energy_balance lam (specificHeatMatrix ρ cV hn hmesh p) (mcvRelaxationMatrix τ hmesh p)
    (mcvConductivityMatrix hmesh p) (mcvCouplingMatrix lam hn hmesh p)
    (by simpa only [negSpecificHeatMatrix_def] using hrow1) hrow2

/-- Semidiscrete energy dissipation inequality for the MCV matrix system with load `q_ell`. -/
theorem mcv_semidiscrete_energy_dissipation (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ} {q_ell : ℝ}
    (hrow1 : negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = mcvLoadVec lam hn hmesh p q_ell)
    (hrow2 : mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) ≤
      -(lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
        (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)) :=
  energy_dissipation_of_balance _ _ (posDef_mcvConductivityMatrix hmesh p)
    (mcv_semidiscrete_energy_balance ρ cV τ lam hn hmesh p hrow1 hrow2)
    (by rw [dotProduct_neg, dotProduct_mcvLoadVec])

/-- Semidiscrete energy balance for any solution of the homogeneous GK matrix system. -/
theorem gk_semidiscrete_energy_balance (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    {d : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    (hrow1 : negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d)
    (hrow2 : gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      gkConductivityMatrix κ hn hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (gkConductivityMatrix κ hn hmesh p *ᵥ q_vec) = t_vec ⬝ᵥ (-d) :=
  block_energy_balance lam (specificHeatMatrix ρ cV hn hmesh p) (gkRelaxationMatrix τ hn hmesh p)
    (gkConductivityMatrix κ hn hmesh p) (gkCouplingMatrix lam hn hmesh p)
    (by simpa only [negSpecificHeatMatrix_def] using hrow1) hrow2

/-- Semidiscrete energy dissipation inequality for the homogeneous GK matrix system. -/
theorem gk_semidiscrete_energy_dissipation (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ} {q_ell : ℝ}
    (hrow1 : negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = mcvLoadVec lam hn hmesh p q_ell)
    (hrow2 : gkRelaxationMatrix τ hn hmesh p *ᵥ q_dot + gkCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      gkConductivityMatrix κ hn hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) ≤
      -(lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
        (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)) :=
  energy_dissipation_of_balance _ _ (posDef_gkConductivityMatrix κ hn hmesh p)
    (gk_semidiscrete_energy_balance ρ cV τ lam κ hn hmesh p hrow1 hrow2)
    (by rw [dotProduct_neg, dotProduct_mcvLoadVec])

end BlockSystems

end Papers.arxiv_2209_08525
end
