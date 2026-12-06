/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_06385.HeatAndVariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Discrete Resistance Ricci Flow (`arXiv:2201.06385v3`, §5 & Appendix F)

Formalization of Section 5 (*Discrete Ricci flow*, §5.1–§5.2) and Appendix F (*Results on the
resistance Ricci flow*) of Devriendt & Lambiotte, *Discrete curvature on graphs from the effective
resistance* (`main_arXiv.tex`, `arXiv:2201.06385v3`), proved under standard Lean axioms. Exact
closed-form trajectories and finite-time blowup analyses for node-transitive and path graphs (§5.2
Examples 1–2) are formalized in `Papers.arxiv_2201_06385.RicciFlowSolutions`.

## Main declarations

- **Resistance Ricci flow & gradient dynamics (§5.1, App. F Proposition 4)**:
  `Papers.arxiv_2201_06385.IsSymmetricHollow`, `Papers.arxiv_2201_06385.resistanceRicciFlowRHS`,
  `Papers.arxiv_2201_06385.ricciFlowPotential`, `Papers.arxiv_2201_06385.symmHollowBasis`,
  `Papers.arxiv_2201_06385.symmHollowGrad`,
  `Papers.arxiv_2201_06385.neg_symmHollowGrad_potential_eq_resistanceRicciFlowRHS`,
  `Papers.arxiv_2201_06385.hasDerivAt_ricciFlowPotential_perturbation`,
  `Papers.arxiv_2201_06385.hasDerivAt_ricciFlowPotential_along_flow`,
  `Papers.arxiv_2201_06385.ricciFlowPotential_deriv_neg_of_connected`,
  `Papers.arxiv_2201_06385.ricciFlowPotential_eq_dotProduct_mulVec`,
  `Papers.arxiv_2201_06385.ricciFlowPotential_eq_two_mul_card_mul_sigmaSq`.
- **Flow of Laplacians & link-weight dynamics (§5.2, App. F Proposition 5)**:
  `Papers.arxiv_2201_06385.allOnesProj`, `Papers.arxiv_2201_06385.shiftedPseudoInverse`,
  `Papers.arxiv_2201_06385.omegaOfLaplacian`, `Papers.arxiv_2201_06385.laplacianRicciFlowRHS`,
  `Papers.arxiv_2201_06385.weightedLaplacianFlowRHS`,
  `Papers.arxiv_2201_06385.linkWeightRicciFlowRHS`,
  `Papers.arxiv_2201_06385.normalizedLaplacianRicciFlowRHS`,
  `Papers.arxiv_2201_06385.normalizedResistanceRicciFlowRHS`,
  `Papers.arxiv_2201_06385.hermitianPseudoInverse_laplacianMatrix_eq_inv_sub_allOnesProj`,
  `Papers.arxiv_2201_06385.hermitianPseudoInverse_laplacianMatrix_eq_gower`,
  `Papers.arxiv_2201_06385.hasDerivAt_shiftedPseudoInverse_of_weightedLaplacianFlow`,
  `Papers.arxiv_2201_06385.hasDerivAt_weightedLaplacianFlow_iff`,
  `Papers.arxiv_2201_06385.hasDerivAt_laplacianRicciFlow_iff`,
  `Papers.arxiv_2201_06385.hasDerivAt_normalizedLaplacianRicciFlow_iff`,
  `Papers.arxiv_2201_06385.neg_laplacianRicciFlowRHS_of_ne`.

## Source correspondence

`main_arXiv.tex` (§5 L470–510, L524; Appendix F L942–998):
Equation (13) (L478), Proposition 4 / Equation (14) (L483–488, L944–965), potential–`σ²` identity
(L493, L968–982), Proposition 5 / Equation (15) (L500–505, L986–998), Equation (16) (L508), and
degree-normalized Ricci flow (L524).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open Filter Topology ElectricalNetwork
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise

/-! ### 1. Resistance Ricci Flow and Potential Gradient Structure (§5.1 & Appendix F) -/

section ResistanceRicciFlow

variable {V : Type*}

/-- State space of symmetric zero-diagonal ("hollow") real matrices `Ω` (`Ωᵀ = Ω` and
`∀ i, Ω i i = 0`). -/
def IsSymmetricHollow (M : Matrix V V ℝ) : Prop := M.IsSymm ∧ ∀ i : V, M i i = 0
theorem isSymmetricHollow_def (M : Matrix V V ℝ) :
    IsSymmetricHollow M ↔ M.IsSymm ∧ ∀ i : V, M i i = 0 := by unfold IsSymmetricHollow; rfl
@[simp, grind =] theorem isSymmetricHollow_iff (M : Matrix V V ℝ) :
    IsSymmetricHollow M ↔ M.IsSymm ∧ ∀ i : V, M i i = 0 := by unfold IsSymmetricHollow; rfl
theorem isSymmetricHollow_resistanceMatrix [Fintype V] (N : ResistorNetwork V) :
    IsSymmetricHollow (resistanceMatrix N) :=
  ⟨resistanceMatrix_transpose N, resistanceMatrix_diag N⟩

/-- Right-hand side of the resistance Ricci flow: `0` on the diagonal and
`-2 * (nodeCurvature N i + nodeCurvature N j)` for `i ≠ j`. -/
noncomputable def resistanceRicciFlowRHS [Fintype V] (N : ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    @ite ℝ (i = j) (Classical.propDecidable _) 0 (-2 * (nodeCurvature N i + nodeCurvature N j))
theorem resistanceRicciFlowRHS_def [Fintype V] (N : ResistorNetwork V) :
    resistanceRicciFlowRHS N = Matrix.of fun i j ↦ @ite ℝ (i = j) (Classical.propDecidable _) 0
      (-2 * (nodeCurvature N i + nodeCurvature N j)) := by unfold resistanceRicciFlowRHS; rfl
theorem resistanceRicciFlowRHS_apply [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    (i j : V) : resistanceRicciFlowRHS N i j =
      if i = j then 0 else -2 * (nodeCurvature N i + nodeCurvature N j) := by
  rw [resistanceRicciFlowRHS_def]; dsimp only [Matrix.of_apply]
  by_cases h : i = j <;> simp only [h, ↓reduceIte]
@[simp, grind =] theorem resistanceRicciFlowRHS_diag [Fintype V] (N : ResistorNetwork V) (i : V) :
    resistanceRicciFlowRHS N i i = 0 := by rw [resistanceRicciFlowRHS_def]; simp
theorem resistanceRicciFlowRHS_of_ne [Fintype V] (N : ResistorNetwork V) {i j : V} (hij : i ≠ j) :
    resistanceRicciFlowRHS N i j = -2 * (nodeCurvature N i + nodeCurvature N j) := by
  rw [resistanceRicciFlowRHS_def]; simp [hij]
theorem resistanceRicciFlowRHS_transpose [Fintype V] (N : ResistorNetwork V) :
    (resistanceRicciFlowRHS N)ᵀ = resistanceRicciFlowRHS N := by
  ext i j; simp only [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [resistanceRicciFlowRHS_of_ne N (Ne.symm hij), resistanceRicciFlowRHS_of_ne N hij]; ring
theorem isSymmetricHollow_resistanceRicciFlowRHS [Fintype V] (N : ResistorNetwork V) :
    IsSymmetricHollow (resistanceRicciFlowRHS N) :=
  ⟨resistanceRicciFlowRHS_transpose N, resistanceRicciFlowRHS_diag N⟩

/-- On every active link `i ∼ j`, the resistance Ricci flow velocity satisfies
`-2 (p_i + p_j) = -κ_{ij} ω_{ij}`. -/
theorem resistanceRicciFlowRHS_eq_neg_linkCurvature_mul_of_adj [Fintype V]
    {N : ResistorNetwork V} {i j : V} (hadj : N.supportGraph.Adj i j) :
    resistanceRicciFlowRHS N i j = -linkCurvature N i j * N.effectiveResistance i j := by
  have hR : N.effectiveResistance i j ≠ 0 := (effectiveResistance_pos_of_adj hadj).ne'
  rw [resistanceRicciFlowRHS_of_ne N hadj.ne, linkCurvature_eq_of_adj hadj]; field_simp [hR]

/-- Resistance Ricci flow potential `P(Ω) = tr((1 / 2) Ω Q Ω)`. -/
noncomputable def ricciFlowPotential [Fintype V] (Q Ω : Matrix V V ℝ) : ℝ :=
  Matrix.trace ((1 / 2 : ℝ) • (Ω * Q * Ω))
theorem ricciFlowPotential_def [Fintype V] (Q Ω : Matrix V V ℝ) :
    ricciFlowPotential Q Ω = Matrix.trace ((1 / 2 : ℝ) • (Ω * Q * Ω)) := by
  unfold ricciFlowPotential; rfl

/-- Symmetric hollow coordinate basis `∂Ω / ∂ω_{ij} = (1 - 1_{i=j}) (e_i e_jᵀ + e_j e_iᵀ)`. -/
def symmHollowBasis [DecidableEq V] (i j : V) : Matrix V V ℝ :=
  if i = j then 0 else Matrix.single i j 1 + Matrix.single j i 1
theorem symmHollowBasis_def [DecidableEq V] (i j : V) :
    symmHollowBasis i j = if i = j then 0 else Matrix.single i j 1 + Matrix.single j i 1 := by
  unfold symmHollowBasis; rfl
@[simp, grind =] theorem symmHollowBasis_diag [DecidableEq V] (i : V) :
    symmHollowBasis i i = 0 := by
  rw [symmHollowBasis_def]; simp
theorem symmHollowBasis_of_ne [DecidableEq V] {i j : V} (hij : i ≠ j) :
    symmHollowBasis i j = Matrix.single i j 1 + Matrix.single j i 1 := by
  rw [symmHollowBasis_def]; simp [hij]
theorem symmHollowBasis_symm [DecidableEq V] (i j : V) :
    symmHollowBasis i j = symmHollowBasis j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [symmHollowBasis_of_ne hij, symmHollowBasis_of_ne (Ne.symm hij), add_comm]
theorem isSymmetricHollow_symmHollowBasis [DecidableEq V] (i j : V) :
    IsSymmetricHollow (symmHollowBasis i j) := by
  rw [isSymmetricHollow_iff]; by_cases hij : i = j
  · subst hij; simp [Matrix.IsSymm]
  · rw [symmHollowBasis_of_ne hij]; refine ⟨?_, fun k ↦ ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
        add_comm]
    · simp only [Matrix.add_apply, Matrix.single_apply]; by_cases hki : k = i
      · subst hki; simp [Ne.symm hij]
      · simp [show ¬ (i = k ∧ j = k) from fun h ↦ hki h.1.symm,
          show ¬ (j = k ∧ i = k) from fun h ↦ hki h.2.symm]

/-- Petersen–Pedersen structured matrix gradient `(∇_Ω f)_{ij} = tr((∂f/∂Ω)ᵀ (∂Ω/∂ω_{ij}))` on the
space of symmetric zero-diagonal matrices. -/
def symmHollowGrad [Fintype V] [DecidableEq V] (dF : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Matrix.trace (dFᵀ * symmHollowBasis i j)
theorem symmHollowGrad_def [Fintype V] [DecidableEq V] (dF : Matrix V V ℝ) :
    symmHollowGrad dF = Matrix.of fun i j ↦ Matrix.trace (dFᵀ * symmHollowBasis i j) := by
  unfold symmHollowGrad; rfl
@[simp, grind =] theorem symmHollowGrad_apply [Fintype V] [DecidableEq V] (dF : Matrix V V ℝ)
    (i j : V) : symmHollowGrad dF i j = Matrix.trace (dFᵀ * symmHollowBasis i j) := by
  rw [symmHollowGrad_def]; rfl
theorem isSymmetricHollow_symmHollowGrad [Fintype V] [DecidableEq V] (dF : Matrix V V ℝ) :
    IsSymmetricHollow (symmHollowGrad dF) := by
  rw [isSymmetricHollow_iff]; refine ⟨?_, fun i ↦ by simp⟩
  ext i j; simp only [Matrix.transpose_apply, symmHollowGrad_apply, symmHollowBasis_symm j i]

private lemma trace_mul_single_one [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (i j : V) :
    Matrix.trace (M * Matrix.single i j (1 : ℝ)) = M j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  have hrow (a : V) : (∑ b : V, M a b * if i = b ∧ j = a then (1 : ℝ) else 0) =
      if j = a then M a i else 0 := by by_cases hja : j = a <;> [subst hja; skip] <;> simp [*]
  simp_rw [hrow]; simp
private lemma symmHollowGrad_apply_eq [Fintype V] [DecidableEq V] (dF : Matrix V V ℝ) (i j : V) :
    symmHollowGrad dF i j = if i = j then 0 else dF i j + dF j i := by
  rw [symmHollowGrad_apply]; by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, symmHollowBasis_of_ne hij, Matrix.mul_add, Matrix.trace_add,
      trace_mul_single_one, Matrix.transpose_apply]

/-- Evaluation of `(∇_Ω tr((1/2) Ω Q Ω))_{ij}` as `(1 - 1_{i=j}) ((Q Ω)_{ij} + (Q Ω)_{ji})` for
symmetric `Q` and `Ω`. -/
theorem symmHollowGrad_half_commutator_apply [Fintype V] [DecidableEq V]
    {Q Ω : Matrix V V ℝ} (hQ : Q.IsSymm) (hΩ : Ω.IsSymm) (i j : V) :
    symmHollowGrad ((1 / 2 : ℝ) • (Q * Ω + Ω * Q)) i j =
      if i = j then 0 else (Q * Ω) i j + (Q * Ω) j i := by
  rw [symmHollowGrad_apply_eq]; split_ifs with hij
  · rfl
  · have hΩQ (a b : V) : (Ω * Q) a b = (Q * Ω) b a := by
      have ht : (Q * Ω)ᵀ = Ω * Q := by rw [Matrix.transpose_mul, hΩ.eq, hQ.eq]
      simpa [Matrix.transpose_apply] using (congrFun (congrFun ht a) b).symm
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hΩQ i j, hΩQ j i]; ring

/-- On any connected finite resistor network `N`, minus the structured gradient of
`tr((1 / 2) Ω Q Ω)` on symmetric zero-diagonal matrices equals `resistanceRicciFlowRHS N`. -/
theorem neg_symmHollowGrad_potential_eq_resistanceRicciFlowRHS [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    -symmHollowGrad ((1 / 2 : ℝ) •
      (N.laplacianMatrix * resistanceMatrix N + resistanceMatrix N * N.laplacianMatrix)) =
      resistanceRicciFlowRHS N := by
  ext i j; rw [Matrix.neg_apply,
    symmHollowGrad_half_commutator_apply N.laplacianMatrix_transpose (resistanceMatrix_transpose N),
    resistanceRicciFlowRHS_apply]
  split_ifs with hij
  · simp
  · rw [laplacianMatrix_mul_resistanceMatrix hconn]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      Matrix.one_apply_ne (Ne.symm hij), Matrix.vecMulVec_apply, nodeCurvatureVec_apply,
      smul_eq_mul, mul_zero, mul_one, zero_add]; ring

private lemma hasDerivAt_ricciFlowPotential_curve [Fintype V] (Q : Matrix V V ℝ)
    {Ω : ℝ → Matrix V V ℝ} {Ω' : Matrix V V ℝ} {t₀ : ℝ}
    (hΩ : ∀ i j : V, HasDerivAt (fun t ↦ Ω t i j) (Ω' i j) t₀) :
    HasDerivAt (fun t ↦ ricciFlowPotential Q (Ω t))
      ((1 / 2 : ℝ) * Matrix.trace ((Q * Ω t₀ + Ω t₀ * Q) * Ω')) t₀ := by
  have hfn : (fun t ↦ ricciFlowPotential Q (Ω t)) =
      fun t ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ∑ k : V, Ω t i j * Q j k * Ω t k i := by
    funext t; rw [ricciFlowPotential_def, Matrix.trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hsum : HasDerivAt (fun t ↦ ∑ i : V, ∑ j : V, ∑ k : V, Ω t i j * Q j k * Ω t k i)
      (∑ i : V, ∑ j : V, ∑ k : V, (Ω' i j * Q j k * Ω t₀ k i + Ω t₀ i j * Q j k * Ω' k i)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
      ((hΩ i j).mul_const (Q j k)).mul (hΩ k i)
  rw [hfn]; refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.add_apply, add_mul, Finset.sum_mul]; congr 1
  have hA : (∑ i : V, ∑ j : V, ∑ k : V, Ω' i j * Q j k * Ω t₀ k i) =
      ∑ j : V, ∑ i : V, ∑ k : V, Q j k * Ω t₀ k i * Ω' i j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hA, show (∑ i : V, ∑ j : V, ∑ k : V, Ω t₀ i j * Q j k * Ω' k i) =
      ∑ i : V, ∑ k : V, ∑ j : V, Ω t₀ i j * Q j k * Ω' k i from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
private lemma trace_commutator_mul_hollow [Fintype V] [DecidableEq V] {N : ResistorNetwork V}
    (hconn : N.Connected) {H : Matrix V V ℝ} (hH : IsSymmetricHollow H) :
    Matrix.trace ((N.laplacianMatrix * resistanceMatrix N +
        resistanceMatrix N * N.laplacianMatrix) * H) =
      Matrix.trace ((-resistanceRicciFlowRHS N)ᵀ * H) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [hH.2 i, mul_zero, mul_zero]
  · congr 1; rw [laplacianMatrix_mul_resistanceMatrix hconn,
      resistanceMatrix_mul_laplacianMatrix hconn, Matrix.transpose_apply, Matrix.neg_apply,
      resistanceRicciFlowRHS_of_ne N (Ne.symm hij)]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      Matrix.vecMulVec_apply, nodeCurvatureVec_apply, smul_eq_mul, mul_zero, mul_one, one_mul]; ring

/-- Along any symmetric zero-diagonal perturbation `H` on a connected network `N`, the directional
derivative of `s ↦ ricciFlowPotential N.laplacianMatrix (resistanceMatrix N + s • H)` at `s = 0` is
`(1 / 2) * tr((-resistanceRicciFlowRHS N)ᵀ * H)`. -/
theorem hasDerivAt_ricciFlowPotential_perturbation [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) {H : Matrix V V ℝ} (hH : IsSymmetricHollow H) :
    HasDerivAt (fun s : ℝ ↦ ricciFlowPotential N.laplacianMatrix (resistanceMatrix N + s • H))
      ((1 / 2 : ℝ) * Matrix.trace ((-resistanceRicciFlowRHS N)ᵀ * H)) 0 := by
  have hentry (i j : V) :
      HasDerivAt (fun s : ℝ ↦ (resistanceMatrix N + s • H) i j) (H i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (H i j)).const_add (resistanceMatrix N i j)
  have hd := hasDerivAt_ricciFlowPotential_curve N.laplacianMatrix hentry
  simp only [zero_smul, add_zero] at hd; rwa [trace_commutator_mul_hollow hconn hH] at hd

/-- Along any trajectory `Ω : ℝ → Matrix V V ℝ` with `Ω 0 = resistanceMatrix N` and initial
velocity `resistanceRicciFlowRHS N` on connected `N`, the time derivative of the potential
`tr((1 / 2) Ω(t) Q Ω(t))` at `t = 0` equals `-(1 / 2) ∑_{i, j} (resistanceRicciFlowRHS N i j)²`. -/
theorem hasDerivAt_ricciFlowPotential_along_flow [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) {Ω : ℝ → Matrix V V ℝ}
    (hΩ₀ : Ω 0 = resistanceMatrix N)
    (hΩ' : ∀ i j : V, HasDerivAt (fun t ↦ Ω t i j) (resistanceRicciFlowRHS N i j) 0) :
    HasDerivAt (fun t ↦ ricciFlowPotential N.laplacianMatrix (Ω t))
      (-(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (resistanceRicciFlowRHS N i j) ^ 2) 0 := by
  have hd := hasDerivAt_ricciFlowPotential_curve N.laplacianMatrix hΩ'
  rw [hΩ₀, trace_commutator_mul_hollow hconn (isSymmetricHollow_resistanceRicciFlowRHS N)] at hd
  refine hd.congr_deriv ?_; rw [Matrix.transpose_neg, resistanceRicciFlowRHS_transpose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib]
  have hsym (i j : V) : resistanceRicciFlowRHS N j i = resistanceRicciFlowRHS N i j := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (resistanceRicciFlowRHS_transpose N) i) j
  simp_rw [hsym, ← sq]; ring

/-- On any connected network with `2 ≤ |V|`, the initial potential dissipation rate
`-(1 / 2) ∑_{i, j} (resistanceRicciFlowRHS N i j)²` is strictly negative. -/
theorem ricciFlowPotential_deriv_neg_of_connected [Fintype V] {N : ResistorNetwork V}
    (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) :
    -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (resistanceRicciFlowRHS N i j) ^ 2 < 0 := by
  classical
  have hlin_sum : ∑ i : V, ∑ j : V, (-resistanceRicciFlowRHS N i j) =
      4 * ((Fintype.card V : ℝ) - 1) := by
    have hrow (i : V) : ∑ j : V, (-resistanceRicciFlowRHS N i j) =
        2 * (Fintype.card V : ℝ) * nodeCurvature N i + 2 - 4 * nodeCurvature N i := by
      have ht (j : V) : -resistanceRicciFlowRHS N i j = 2 * nodeCurvature N i +
          2 * nodeCurvature N j - if i = j then 4 * nodeCurvature N i else 0 := by
        rw [resistanceRicciFlowRHS_apply]
        by_cases hij : i = j <;> [subst hij; skip] <;> simp [*] <;> ring
      simp_rw [ht]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_nodeCurvature_of_connected hconn,
        Finset.sum_ite_eq]; simp; ring
    simp_rw [hrow]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_nodeCurvature_of_connected hconn, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  have hne : ∃ i j : V, resistanceRicciFlowRHS N i j ≠ 0 := by
    by_contra! hall0; simp only [hall0, neg_zero, Finset.sum_const_zero] at hlin_sum
    linarith [show (2 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast hcard]
  obtain ⟨i, j, hij⟩ := hne
  have hpos : 0 < ∑ a : V, ∑ b : V, (resistanceRicciFlowRHS N a b) ^ 2 :=
    Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun b _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hij⟩⟩
  linarith

/-- On any connected network `N`, `tr((1 / 2) Ω Q Ω) = uᵀ Ω p` where `u` is the all-ones vector. -/
theorem ricciFlowPotential_eq_dotProduct_mulVec [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    ricciFlowPotential N.laplacianMatrix (resistanceMatrix N) =
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N) := by
  rw [ricciFlowPotential_def, Matrix.mul_assoc, laplacianMatrix_mul_resistanceMatrix hconn,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_vecMulVec,
    smul_add, smul_smul, smul_smul, show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num,
    show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, neg_one_smul, one_smul, Matrix.trace_add,
    Matrix.trace_neg, show (resistanceMatrix N).trace = 0 by simp [Matrix.trace, Matrix.diag_apply],
    neg_zero, zero_add]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]

/-- On any connected network `N`, the resistance Ricci flow potential satisfies
`tr((1 / 2) Ω Q Ω) = 2 |V| σ²`. -/
theorem ricciFlowPotential_eq_two_mul_card_mul_sigmaSq [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    ricciFlowPotential N.laplacianMatrix (resistanceMatrix N) =
      2 * (Fintype.card V : ℝ) * sigmaSq N := by
  rw [ricciFlowPotential_eq_dotProduct_mulVec hconn, resistanceMatrix_mulVec_nodeCurvatureVec hconn]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; ring

end ResistanceRicciFlow

/-! ### 2. Equivalence with Flow of Laplacians and Link-Weight Dynamics (§5.2 & Appendix F) -/

section MatrixCalculusHelpers

private lemma hasDerivAt_matrix_iff {V : Type*} [Finite V] {M : ℝ → Matrix V V ℝ}
    {M' : Matrix V V ℝ} {t₀ : ℝ} :
    HasDerivAt M M' t₀ ↔ ∀ i j : V, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  cases nonempty_fintype V
  refine (hasDerivAt_iff_tendsto (f := M) (f' := M') (x := t₀)).trans ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · rw [hasDerivAt_iff_tendsto]; refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) h
    exact mul_le_mul_of_nonneg_left
      (Matrix.norm_apply_le_norm (M t - M t₀ - (t - t₀) • M')) (by positivity)
  · have hsum0 (s : Finset V) (f : V → ℝ → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) (𝓝 t₀) (𝓝 0)) :
        Tendsto (fun x' ↦ ∑ a ∈ s, f a x') (𝓝 t₀) (𝓝 0) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]; simpa using (hf a (Finset.mem_cons_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))
    have hsum : Tendsto (fun x' ↦ ∑ i : V, ∑ j : V,
        ‖x' - t₀‖⁻¹ * ‖M x' i j - M t₀ i j - (x' - t₀) • M' i j‖) (𝓝 t₀) (𝓝 0) :=
      hsum0 Finset.univ _ fun i _ ↦ hsum0 Finset.univ _ fun j _ ↦ hasDerivAt_iff_tendsto.mp (h i j)
    refine squeeze_zero (fun _ ↦ by positivity) (fun x' ↦ ?_) hsum
    simp_rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Matrix.norm_le_iff (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
    exact fun a b ↦ (Finset.single_le_sum (f := fun j ↦ ‖(M x' - M t₀ - (x' - t₀) • M') a j‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : V, ‖(M x' - M t₀ - (x' - t₀) • M') i j‖)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ a))

private lemma differentiableAt_matrix_iff {V : Type*} [Finite V] {M : ℝ → Matrix V V ℝ} {t₀ : ℝ} :
    DifferentiableAt ℝ M t₀ ↔ ∀ i j : V, DifferentiableAt ℝ (fun t ↦ M t i j) t₀ := by
  cases nonempty_fintype V
  exact ⟨fun h i j ↦ ((hasDerivAt_matrix_iff.mp h.hasDerivAt) i j).differentiableAt,
    fun h ↦ (hasDerivAt_matrix_iff.mpr fun i j ↦ (h i j).hasDerivAt).differentiableAt⟩

variable {V : Type*} [Fintype V]

private lemma hasDerivAt_matrix_mul {A B : ℝ → Matrix V V ℝ} {A' B' : Matrix V V ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma differentiableAt_det [DecidableEq V] {A : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) : DifferentiableAt ℝ (fun t ↦ (A t).det) t₀ := by
  have hent := differentiableAt_matrix_iff.mp hA
  rw [show (fun t ↦ (A t).det) = fun t ↦
      ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℝ) * ∏ i : V, A t (σ i) i from funext fun t ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦ hent (σ i) i).const_mul _

private lemma differentiableAt_matrix_inv [DecidableEq V] {A : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (hu : IsUnit (A t₀)) :
    DifferentiableAt ℝ (fun t ↦ (A t)⁻¹) t₀ := by
  have hent := differentiableAt_matrix_iff.mp hA
  have hdet0 : (A t₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (A t₀)).mp hu).ne_zero
  rw [differentiableAt_matrix_iff]; intro i j
  have hadj : DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) t₀ := by
    rw [show (fun t ↦ (A t).adjugate i j) =
        fun t ↦ ((A t).updateRow j (Pi.single i (1 : ℝ))).det from
      funext fun t ↦ Matrix.adjugate_apply (A t) i j]
    refine differentiableAt_det (differentiableAt_matrix_iff.mpr fun a b ↦ ?_)
    by_cases haj : a = j
    · subst haj; simp [Matrix.updateRow_self, differentiableAt_const]
    · simp [Matrix.updateRow_ne haj, hent a b]
  rw [show (fun t ↦ (A t)⁻¹ i j) = fun t ↦ ((A t).det)⁻¹ * (A t).adjugate i j from
    funext fun t ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((differentiableAt_det hA).inv hdet0).mul hadj

private lemma hasDerivAt_matrix_inv [DecidableEq V] {A : ℝ → Matrix V V ℝ} {A' : Matrix V V ℝ}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hu : IsUnit (A t₀)) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  have hdet_u : IsUnit (A t₀).det := (Matrix.isUnit_iff_isUnit_det (A t₀)).mp hu
  have hd_inv := (differentiableAt_matrix_inv hA.differentiableAt hu).hasDerivAt
  have hev_one : (fun t ↦ A t * (A t)⁻¹) =ᶠ[𝓝 t₀] fun _ ↦ (1 : Matrix V V ℝ) := by
    filter_upwards [(differentiableAt_det hA.differentiableAt).continuousAt.eventually_ne
      hdet_u.ne_zero] with t ht
    exact Matrix.mul_nonsing_inv (A t) (Ne.isUnit ht)
  have hB : A t₀ * deriv (fun t ↦ (A t)⁻¹) t₀ = -(A' * (A t₀)⁻¹) :=
    eq_neg_of_add_eq_zero_right ((hasDerivAt_matrix_mul hA hd_inv).unique
      ((hasDerivAt_const t₀ (1 : Matrix V V ℝ)).congr_of_eventuallyEq hev_one))
  have hsol : deriv (fun t ↦ (A t)⁻¹) t₀ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
    rw [← Matrix.one_mul (deriv _ t₀), ← Matrix.nonsing_inv_mul _ hdet_u, Matrix.mul_assoc, hB,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rwa [← hsol]

end MatrixCalculusHelpers

section LaplacianFlow

/-- Orthogonal projector `J_n = |V|⁻¹ u uᵀ` onto the constant-vector subspace. -/
noncomputable def allOnesProj (V : Type*) [Fintype V] : Matrix V V ℝ :=
  (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

variable {V : Type*} [Fintype V]

theorem allOnesProj_def : allOnesProj V = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  unfold allOnesProj; rfl
theorem allOnesProj_eq_smul_allOnesMatrix :
    allOnesProj V = (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  rw [allOnesProj_def, allOnesMatrix_def]
@[simp, grind =] theorem allOnesProj_apply (i j : V) :
    allOnesProj V i j = (Fintype.card V : ℝ)⁻¹ := by rw [allOnesProj_def]; simp
theorem allOnesProj_transpose : (allOnesProj V)ᵀ = allOnesProj V := by ext i j; simp

private lemma mul_allOnesProj_of_mulVec_ones {M : Matrix V V ℝ}
    (hm : M.mulVec (fun _ ↦ (1 : ℝ)) = 0) : M * allOnesProj V = 0 := by
  ext i j; rw [allOnesProj_eq_smul_allOnesMatrix, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply]
  have hi := congrFun hm i; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hi
  simp [allOnesMatrix_apply, hi]
private lemma allOnesProj_mul_of_symm_mulVec_ones {M : Matrix V V ℝ} (hs : M.IsSymm)
    (hm : M.mulVec (fun _ ↦ (1 : ℝ)) = 0) : allOnesProj V * M = 0 := by
  have h := congrArg Matrix.transpose (mul_allOnesProj_of_mulVec_ones hm)
  rwa [Matrix.transpose_mul, allOnesProj_transpose, hs.eq, Matrix.transpose_zero] at h

/-- Node-weighted Laplacian flow right-hand side `2 Q diag(q) Q` for an arbitrary node function
`q : V → ℝ`. -/
noncomputable def weightedLaplacianFlowRHS [DecidableEq V] (Q : Matrix V V ℝ) (q : V → ℝ) :
    Matrix V V ℝ := (2 : ℝ) • (Q * Matrix.diagonal q * Q)
theorem weightedLaplacianFlowRHS_def [DecidableEq V] (Q : Matrix V V ℝ) (q : V → ℝ) :
    weightedLaplacianFlowRHS Q q = (2 : ℝ) • (Q * Matrix.diagonal q * Q) := by
  unfold weightedLaplacianFlowRHS; rfl

/-- Laplacian form `2 Q diag(p) Q` of the resistance Ricci flow on a resistor network `N`. -/
noncomputable def laplacianRicciFlowRHS [DecidableEq V] (N : ResistorNetwork V) : Matrix V V ℝ :=
  weightedLaplacianFlowRHS N.laplacianMatrix (nodeCurvature N)
theorem laplacianRicciFlowRHS_def [DecidableEq V] (N : ResistorNetwork V) :
    laplacianRicciFlowRHS N = weightedLaplacianFlowRHS N.laplacianMatrix (nodeCurvature N) := by
  unfold laplacianRicciFlowRHS; rfl

/-- Degree-normalized Laplacian Ricci flow right-hand side `2 Q diag(p / k) Q`. -/
noncomputable def normalizedLaplacianRicciFlowRHS [DecidableEq V] (N : ResistorNetwork V) :
    Matrix V V ℝ :=
  weightedLaplacianFlowRHS N.laplacianMatrix (fun i ↦ nodeCurvature N i / weightedDegree N i)
theorem normalizedLaplacianRicciFlowRHS_def [DecidableEq V] (N : ResistorNetwork V) :
    normalizedLaplacianRicciFlowRHS N = weightedLaplacianFlowRHS N.laplacianMatrix
      (fun i ↦ nodeCurvature N i / weightedDegree N i) := by
  unfold normalizedLaplacianRicciFlowRHS; rfl

/-- Degree-normalized resistance Ricci flow right-hand side: `0` on the diagonal and
`-2 * (p_i / k_i + p_j / k_j)` off the diagonal. -/
noncomputable def normalizedResistanceRicciFlowRHS (N : ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (i = j) (Classical.propDecidable _) 0
    (-2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j))
theorem normalizedResistanceRicciFlowRHS_def (N : ResistorNetwork V) :
    normalizedResistanceRicciFlowRHS N = Matrix.of fun i j ↦
      @ite ℝ (i = j) (Classical.propDecidable _) 0 (-2 * (nodeCurvature N i / weightedDegree N i +
        nodeCurvature N j / weightedDegree N j)) := by unfold normalizedResistanceRicciFlowRHS; rfl
theorem normalizedResistanceRicciFlowRHS_apply [DecidableEq V] (N : ResistorNetwork V)
    (i j : V) : normalizedResistanceRicciFlowRHS N i j = if i = j then 0 else
      -2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j) := by
  rw [normalizedResistanceRicciFlowRHS_def]; dsimp only [Matrix.of_apply]
  by_cases h : i = j <;> simp only [h, ↓reduceIte]
@[simp, grind =] theorem normalizedResistanceRicciFlowRHS_diag (N : ResistorNetwork V) (i : V) :
    normalizedResistanceRicciFlowRHS N i i = 0 := by rw [normalizedResistanceRicciFlowRHS_def]; simp
theorem normalizedResistanceRicciFlowRHS_of_ne (N : ResistorNetwork V) {i j : V} (hij : i ≠ j) :
    normalizedResistanceRicciFlowRHS N i j =
      -2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j) := by
  rw [normalizedResistanceRicciFlowRHS_def]; simp [hij]
theorem isSymmetricHollow_normalizedResistanceRicciFlowRHS (N : ResistorNetwork V) :
    IsSymmetricHollow (normalizedResistanceRicciFlowRHS N) := by
  rw [isSymmetricHollow_iff]; refine ⟨?_, normalizedResistanceRicciFlowRHS_diag N⟩
  ext i j; simp only [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [normalizedResistanceRicciFlowRHS_of_ne N (Ne.symm hij),
      normalizedResistanceRicciFlowRHS_of_ne N hij]; ring

/-- On every active link `i ∼ j`, `normalizedResistanceRicciFlowRHS N i j` equals minus the
degree-normalized link curvature times the effective resistance. -/
theorem normalizedResistanceRicciFlowRHS_eq_neg_normalizedLinkCurvature_mul_of_adj
    {N : ResistorNetwork V} {i j : V} (hadj : N.supportGraph.Adj i j) :
    normalizedResistanceRicciFlowRHS N i j =
      -normalizedLinkCurvature N i j * N.effectiveResistance i j := by
  have hR : N.effectiveResistance i j ≠ 0 := (effectiveResistance_pos_of_adj hadj).ne'
  rw [normalizedResistanceRicciFlowRHS_of_ne N hadj.ne, normalizedLinkCurvature_eq_of_adj hadj]
  field_simp [hR]

private lemma unitDemand_quad_apply (M : Matrix V V ℝ) (i j : V) :
    unitDemand i j ⬝ᵥ M.mulVec (unitDemand i j) = M i i + M j j - M i j - M j i := by
  classical
  have hs1 (x : V) (v : V → ℝ) : Pi.single x (1 : ℝ) ⬝ᵥ v = v x := by
    simp [dotProduct, Pi.single_apply]
  have hs2 (x y : V) : M.mulVec (Pi.single y (1 : ℝ)) x = M x y := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [unitDemand_eq_single_sub_single, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    sub_dotProduct]; simp only [hs1, hs2]; ring

section DecidableLaplacianFlow

variable [DecidableEq V]

private lemma sandwich_one_sub_allOnesProj {M : Matrix V V ℝ} (hs : M.IsSymm)
    (hm : M.mulVec (fun _ ↦ (1 : ℝ)) = 0) :
    (1 - allOnesProj V) * M = M ∧ M * (1 - allOnesProj V) = M ∧
      (1 - allOnesProj V) * M * (1 - allOnesProj V) = M := by
  have hL : (1 - allOnesProj V) * M = M := by
    rw [Matrix.sub_mul, Matrix.one_mul, allOnesProj_mul_of_symm_mulVec_ones hs hm, sub_zero]
  have hR : M * (1 - allOnesProj V) = M := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_allOnesProj_of_mulVec_ones hm, sub_zero]
  exact ⟨hL, hR, by rw [hL, hR]⟩
private lemma isSymm_and_mulVec_ones_hermitianPseudoInverse (N : ResistorNetwork V) :
    N.laplacianMatrix.hermitianPseudoInverse.IsSymm ∧
      N.laplacianMatrix.hermitianPseudoInverse.mulVec (fun _ ↦ (1 : ℝ)) = 0 :=
  ⟨by simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix).eq,
   funext fun i ↦ by
     simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
       congrFun (congrFun N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes i) i⟩

/-- For any connected finite resistor network `N`, `N.laplacianMatrix + allOnesProj V` is
invertible. -/
theorem isUnit_laplacianMatrix_add_allOnesProj {N : ResistorNetwork V} (hconn : N.Connected) :
    IsUnit (N.laplacianMatrix + allOnesProj V) := by
  have : Nonempty V := hconn.nonempty
  have hc : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [allOnesProj_eq_smul_allOnesMatrix, ← N.shiftedLaplacian_def]
  exact ((N.posDef_shiftedLaplacian_iff hc).mpr hconn).isUnit

/-- On any connected finite resistor network `N`, the Hermitian pseudoinverse of the Laplacian
satisfies `Q⁺ = (Q + u uᵀ / n)⁻¹ - u uᵀ / n`. -/
theorem hermitianPseudoInverse_laplacianMatrix_eq_inv_sub_allOnesProj
    {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix.hermitianPseudoInverse =
      (N.laplacianMatrix + allOnesProj V)⁻¹ - allOnesProj V := by
  have : Nonempty V := hconn.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hshift := N.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hconn (inv_ne_zero hn)
  rw [N.shiftedLaplacian_def, ← allOnesProj_eq_smul_allOnesMatrix,
    show ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ 2)⁻¹ = (Fintype.card V : ℝ)⁻¹ by
      field_simp [hn], ← allOnesProj_eq_smul_allOnesMatrix] at hshift
  exact eq_sub_of_add_eq hshift.symm

private lemma vecMulVec_ones_right_mul_one_sub_allOnesProj [Nonempty V] (v : V → ℝ) :
    Matrix.vecMulVec v (fun _ : V ↦ (1 : ℝ)) * (1 - allOnesProj V) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j; rw [Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, mul_one, Matrix.mul_apply,
    allOnesProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.zero_apply]
  field_simp [hn]; ring
private lemma one_sub_allOnesProj_mul_vecMulVec_ones_left [Nonempty V] (v : V → ℝ) :
    (1 - allOnesProj V) * Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) v = 0 := by
  have h := congrArg Matrix.transpose (vecMulVec_ones_right_mul_one_sub_allOnesProj v)
  rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, allOnesProj_transpose,
    Matrix.transpose_vecMulVec, Matrix.transpose_zero] at h
private lemma one_sub_allOnesProj_sandwich_vecMulVec_sub [Nonempty V] (v : V → ℝ)
    (X : Matrix V V ℝ) :
    (1 - allOnesProj V) * (Matrix.vecMulVec v (fun _ : V ↦ (1 : ℝ)) +
      Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) v - (2 : ℝ) • X) * (1 - allOnesProj V) =
      (-2 : ℝ) • ((1 - allOnesProj V) * X * (1 - allOnesProj V)) := by
  have h1 : (1 - allOnesProj V) * Matrix.vecMulVec v (fun _ : V ↦ (1 : ℝ)) *
      (1 - allOnesProj V) = 0 := by
    rw [Matrix.mul_assoc, vecMulVec_ones_right_mul_one_sub_allOnesProj, Matrix.mul_zero]
  have h2 : (1 - allOnesProj V) * Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) v *
      (1 - allOnesProj V) = 0 := by
    rw [one_sub_allOnesProj_mul_vecMulVec_ones_left, Matrix.zero_mul]
  generalize 1 - allOnesProj V = P at h1 h2 ⊢
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, h1, h2, add_zero,
    Matrix.mul_smul, Matrix.smul_mul, zero_sub, neg_smul]
private lemma gower_recovery_of_symm_mulVec_ones [Nonempty V] {M : Matrix V V ℝ} (hs : M.IsSymm)
    (hm : M.mulVec (fun _ ↦ (1 : ℝ)) = 0) :
    -(1 / 2 : ℝ) • ((1 - allOnesProj V) *
        (Matrix.of fun i j ↦ unitDemand i j ⬝ᵥ M.mulVec (unitDemand i j)) *
        (1 - allOnesProj V)) = M := by
  let d : V → ℝ := fun i ↦ M i i; let u : V → ℝ := fun _ ↦ 1
  have hD : (Matrix.of fun i j ↦ unitDemand i j ⬝ᵥ M.mulVec (unitDemand i j)) =
      Matrix.vecMulVec d u + Matrix.vecMulVec u d - (2 : ℝ) • M := by
    ext i j; have hij_sym : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hs i) j
    simp only [Matrix.of_apply, unitDemand_quad_apply, hij_sym, Matrix.sub_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, d, u, mul_one, one_mul]; ring
  rw [hD, one_sub_allOnesProj_sandwich_vecMulVec_sub, (sandwich_one_sub_allOnesProj hs hm).2.2,
    smul_smul]; norm_num

/-- On any connected finite resistor network `N`, the Hermitian pseudoinverse of the Laplacian is
recovered from `resistanceMatrix N` by `Q⁺ = -(1 / 2) (I - u uᵀ / n) Ω (I - u uᵀ / n)`. -/
theorem hermitianPseudoInverse_laplacianMatrix_eq_gower {N : ResistorNetwork V}
    (hconn : N.Connected) :
    N.laplacianMatrix.hermitianPseudoInverse =
      -(1 / 2 : ℝ) • ((1 - allOnesProj V) * resistanceMatrix N * (1 - allOnesProj V)) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hPs, hPm⟩ := isSymm_and_mulVec_ones_hermitianPseudoInverse N
  have hΩ : resistanceMatrix N = Matrix.of fun i j ↦
      unitDemand i j ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand i j) := by
    ext i j; rw [resistanceMatrix_apply, Matrix.of_apply,
      effectiveResistance_eq_unitDemand_dotProduct (hconn.preconnected i j)]
  rw [hΩ]; exact (gower_recovery_of_symm_mulVec_ones hPs hPm).symm

/-- Shifted-inverse Laplacian pseudoinverse `(Q + u uᵀ / n)⁻¹ - u uᵀ / n` for symmetric
zero-row-sum matrices `Q`. -/
noncomputable def shiftedPseudoInverse (Q : Matrix V V ℝ) : Matrix V V ℝ :=
  (Q + allOnesProj V)⁻¹ - allOnesProj V
theorem shiftedPseudoInverse_def (Q : Matrix V V ℝ) :
    shiftedPseudoInverse Q = (Q + allOnesProj V)⁻¹ - allOnesProj V := by
  unfold shiftedPseudoInverse; rfl
theorem shiftedPseudoInverse_laplacianMatrix {N : ResistorNetwork V} (hconn : N.Connected) :
    shiftedPseudoInverse N.laplacianMatrix = N.laplacianMatrix.hermitianPseudoInverse :=
  (hermitianPseudoInverse_laplacianMatrix_eq_inv_sub_allOnesProj hconn).symm

/-- Pairwise effective-resistance matrix `(e_i - e_j)ᵀ Q⁺ (e_i - e_j)` induced along a curve
`Q : ℝ → Matrix V V ℝ` via `shiftedPseudoInverse (Q t)`. -/
noncomputable def omegaOfLaplacian (Q : ℝ → Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ unitDemand i j ⬝ᵥ (shiftedPseudoInverse (Q t)).mulVec (unitDemand i j)
theorem omegaOfLaplacian_def (Q : ℝ → Matrix V V ℝ) (t : ℝ) : omegaOfLaplacian Q t =
    Matrix.of fun i j ↦ unitDemand i j ⬝ᵥ (shiftedPseudoInverse (Q t)).mulVec (unitDemand i j) := by
  unfold omegaOfLaplacian; rfl
@[simp, grind =] theorem omegaOfLaplacian_apply (Q : ℝ → Matrix V V ℝ) (t : ℝ) (i j : V) :
    omegaOfLaplacian Q t i j =
      unitDemand i j ⬝ᵥ (shiftedPseudoInverse (Q t)).mulVec (unitDemand i j) := by
  rw [omegaOfLaplacian_def]; rfl

/-- Whenever `Q t = N.laplacianMatrix` for a connected network `N`, `omegaOfLaplacian Q t` coincides
with `resistanceMatrix N`. -/
theorem omegaOfLaplacian_eq_resistanceMatrix {Q : ℝ → Matrix V V ℝ} {t : ℝ}
    {N : ResistorNetwork V} (hconn : N.Connected) (hQt : Q t = N.laplacianMatrix) :
    omegaOfLaplacian Q t = resistanceMatrix N := by
  ext i j; rw [omegaOfLaplacian_apply, hQt, shiftedPseudoInverse_laplacianMatrix hconn,
    resistanceMatrix_apply, effectiveResistance_eq_unitDemand_dotProduct (hconn.preconnected i j)]

private lemma hasDerivAt_shiftedPseudoInverse_of_curve {Q : ℝ → Matrix V V ℝ} {Q' : Matrix V V ℝ}
    {t₀ : ℝ} {N₀ : ResistorNetwork V} (hconn : N₀.Connected) (hQ₀ : Q t₀ = N₀.laplacianMatrix)
    (hQ : ∀ t, (Q t).IsSymm ∧ (Q t).mulVec (fun _ ↦ (1 : ℝ)) = 0)
    (hdQ : HasDerivAt Q Q' t₀) :
    Q'.IsSymm ∧ Q'.mulVec (fun _ ↦ (1 : ℝ)) = 0 ∧
      HasDerivAt (fun t ↦ shiftedPseudoInverse (Q t))
        (-N₀.laplacianMatrix.hermitianPseudoInverse * Q' *
          N₀.laplacianMatrix.hermitianPseudoInverse) t₀ := by
  have hd_ent := hasDerivAt_matrix_iff.mp hdQ
  have hQ'_symm : Q'.IsSymm := by
    ext i j; rw [Matrix.transpose_apply]
    have hsym_t : (fun t ↦ Q t j i) = fun t ↦ Q t i j := funext fun t ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hQ t).1 i) j
    exact (hd_ent j i).unique (hsym_t ▸ hd_ent i j)
  have hQ'_mulVec : Q'.mulVec (fun _ ↦ (1 : ℝ)) = 0 := funext fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    have hsum_z : (fun t ↦ ∑ j : V, Q t i j) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun (hQ t).2 i
    exact (HasDerivAt.fun_sum fun j _ ↦ hd_ent i j).unique (hsum_z ▸ hasDerivAt_const t₀ (0 : ℝ))
  have hu : IsUnit (Q t₀ + allOnesProj V) := hQ₀ ▸ isUnit_laplacianMatrix_add_allOnesProj hconn
  have hd_sub : HasDerivAt (fun t ↦ shiftedPseudoInverse (Q t))
      (-(Q t₀ + allOnesProj V)⁻¹ * Q' * (Q t₀ + allOnesProj V)⁻¹) t₀ := by
    simp only [shiftedPseudoInverse_def]
    exact (hasDerivAt_matrix_inv (hdQ.add_const _) hu).sub_const _
  refine ⟨hQ'_symm, hQ'_mulVec, hd_sub.congr_deriv ?_⟩
  set P₀ := N₀.laplacianMatrix.hermitianPseudoInverse
  have hinv_eq : (Q t₀ + allOnesProj V)⁻¹ = P₀ + allOnesProj V :=
    hQ₀ ▸ eq_add_of_sub_eq
      (hermitianPseudoInverse_laplacianMatrix_eq_inv_sub_allOnesProj hconn).symm
  have hQ'J : Q' * allOnesProj V = 0 := mul_allOnesProj_of_mulVec_ones hQ'_mulVec
  have hJQ' : allOnesProj V * Q' = 0 := allOnesProj_mul_of_symm_mulVec_ones hQ'_symm hQ'_mulVec
  rw [hinv_eq, Matrix.neg_mul, Matrix.neg_mul, Matrix.add_mul, hJQ', add_zero, Matrix.mul_add,
    Matrix.mul_assoc P₀ Q' (allOnesProj V), hQ'J, Matrix.mul_zero, add_zero, Matrix.neg_mul,
    Matrix.neg_mul]
private lemma laplacian_mul_hermitianPseudoInverse {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse = 1 - allOnesProj V ∧
      N.laplacianMatrix.hermitianPseudoInverse * N.laplacianMatrix = 1 - allOnesProj V := by
  have h := N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn
  rw [Matrix.hermitianRangeProj_def, ← allOnesProj_eq_smul_allOnesMatrix] at h
  have hLP := eq_sub_of_add_eq h
  exact ⟨hLP, by rw [← (Matrix.commute_hermitianPseudoInverse N.laplacianMatrix).eq, hLP]⟩

/-- Intermediate pseudoinverse derivative identity along the node-weighted Laplacian flow
`dQ/dt = 2 Q diag(q) Q`: `dQ⁺/dt = -2 (I - u uᵀ / n) diag(q) (I - u uᵀ / n)`. -/
theorem hasDerivAt_shiftedPseudoInverse_of_weightedLaplacianFlow
    {Q : ℝ → Matrix V V ℝ} {t₀ : ℝ} {N₀ : ResistorNetwork V} {q : V → ℝ}
    (hconn : N₀.Connected) (hQ₀ : Q t₀ = N₀.laplacianMatrix)
    (hQ : ∀ t, (Q t).IsSymm ∧ (Q t).mulVec (fun _ ↦ (1 : ℝ)) = 0)
    (hdQ : HasDerivAt Q (weightedLaplacianFlowRHS (Q t₀) q) t₀) :
    HasDerivAt (fun t ↦ shiftedPseudoInverse (Q t))
      (-(2 : ℝ) • ((1 - allOnesProj V) * Matrix.diagonal q * (1 - allOnesProj V))) t₀ := by
  obtain ⟨_, _, hdP⟩ := hasDerivAt_shiftedPseudoInverse_of_curve hconn hQ₀ hQ hdQ
  obtain ⟨hLP, hPL⟩ := laplacian_mul_hermitianPseudoInverse hconn
  refine hdP.congr_deriv ?_; rw [hQ₀, weightedLaplacianFlowRHS_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, smul_neg, neg_smul]; congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPL, Matrix.mul_assoc, hLP]

/-- Along any differentiable curve `Q` of symmetric zero-row-sum matrices passing through
`Q t₀ = N₀.laplacianMatrix` (`N₀.Connected`), `dQ/dt = 2 Q diag(q) Q` at `t₀` if and only if
`dω_{ij}/dt = -2 (q_i + q_j)` for all `i ≠ j` (and `0` on the diagonal). -/
theorem hasDerivAt_weightedLaplacianFlow_iff {Q : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    {N₀ : ResistorNetwork V} {q : V → ℝ} (hconn : N₀.Connected) (hQ₀ : Q t₀ = N₀.laplacianMatrix)
    (hQ : ∀ t, (Q t).IsSymm ∧ (Q t).mulVec (fun _ ↦ (1 : ℝ)) = 0)
    (hdiff : DifferentiableAt ℝ Q t₀) :
    HasDerivAt Q (weightedLaplacianFlowRHS (Q t₀) q) t₀ ↔
      ∀ i j : V, HasDerivAt (fun t ↦ omegaOfLaplacian Q t i j)
        (if i = j then 0 else -2 * (q i + q j)) t₀ := by
  have : Nonempty V := hconn.nonempty
  set L₀ := N₀.laplacianMatrix; set P₀ := L₀.hermitianPseudoInverse
  obtain ⟨hLP, hPL⟩ := laplacian_mul_hermitianPseudoInverse hconn
  have htarget_gower : -(1 / 2 : ℝ) • ((1 - allOnesProj V) *
      (Matrix.of fun i j ↦ if i = j then (0 : ℝ) else -2 * (q i + q j)) *
      (1 - allOnesProj V)) =
      -(2 : ℝ) • ((1 - allOnesProj V) * Matrix.diagonal q * (1 - allOnesProj V)) := by
    let u : V → ℝ := fun _ ↦ 1
    have hmat : (Matrix.of fun i j ↦ if i = j then (0 : ℝ) else -2 * (q i + q j)) =
        (-2 : ℝ) • (Matrix.vecMulVec q u + Matrix.vecMulVec u q - (2 : ℝ) • Matrix.diagonal q) := by
      ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Matrix.vecMulVec_apply, u]
      ring
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, one_sub_allOnesProj_sandwich_vecMulVec_sub,
      smul_smul, smul_smul]; norm_num
  have hfn (i j : V) : (fun t ↦ omegaOfLaplacian Q t i j) = fun t ↦
      shiftedPseudoInverse (Q t) i i + shiftedPseudoInverse (Q t) j j -
        shiftedPseudoInverse (Q t) i j - shiftedPseudoInverse (Q t) j i :=
    funext fun t ↦ by rw [omegaOfLaplacian_apply, unitDemand_quad_apply]
  refine ⟨fun hdQ i j ↦ ?_, fun hdΩ ↦ ?_⟩
  · have hdP := hasDerivAt_matrix_iff.mp
      (hasDerivAt_shiftedPseudoInverse_of_weightedLaplacianFlow hconn hQ₀ hQ hdQ)
    rw [hfn i j]
    refine ((((hdP i i).fun_add (hdP j j)).fun_sub (hdP i j)).fun_sub (hdP j i)).congr_deriv ?_
    rw [← unitDemand_quad_apply]
    have h1J_ud : (1 - allOnesProj V).mulVec (unitDemand i j) = unitDemand i j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, allOnesProj_eq_smul_allOnesMatrix,
        Matrix.smul_mulVec]; ext a; simp [allOnesMatrix_mulVec, sum_unitDemand]
    have h1J_vu : Matrix.vecMul (unitDemand i j) (1 - allOnesProj V) = unitDemand i j := by
      rw [← show (1 - allOnesProj V)ᵀ = 1 - allOnesProj V by
        rw [Matrix.transpose_sub, Matrix.transpose_one, allOnesProj_transpose],
        Matrix.vecMul_transpose, h1J_ud]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h1J_ud, Matrix.dotProduct_mulVec, h1J_vu, unitDemand_quad_apply]
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Ne.symm]
  · have hdQ_raw : HasDerivAt Q (deriv Q t₀) t₀ := hdiff.hasDerivAt
    obtain ⟨hQ'_symm, hQ'_mulVec, hdP⟩ :=
      hasDerivAt_shiftedPseudoInverse_of_curve hconn hQ₀ hQ hdQ_raw
    obtain ⟨hP0_symm, hP0_ones⟩ := isSymm_and_mulVec_ones_hermitianPseudoInverse N₀
    set Q' := deriv Q t₀; set P' := -P₀ * Q' * P₀
    have hP'_ent := hasDerivAt_matrix_iff.mp hdP
    have hP'_symm : P'.IsSymm := by
      dsimp only [P']; change Q'.IsSymm at hQ'_symm
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
        hP0_symm.eq, hQ'_symm.eq]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; rfl
    have hP'_mulVec : P'.mulVec (fun _ ↦ (1 : ℝ)) = 0 := by
      dsimp only [P']; rw [← Matrix.mulVec_mulVec, hP0_ones, Matrix.mulVec_zero]
    have hΩ'_eq : (Matrix.of fun i j ↦ unitDemand i j ⬝ᵥ P'.mulVec (unitDemand i j)) =
        Matrix.of fun i j ↦ if i = j then 0 else -2 * (q i + q j) := by
      ext i j; simp only [Matrix.of_apply, unitDemand_quad_apply]
      exact ((((hP'_ent i i).fun_add (hP'_ent j j)).fun_sub (hP'_ent i j)).fun_sub
        (hP'_ent j i)).unique (hfn i j ▸ hdΩ i j)
    have hP'_val : P' =
        -(2 : ℝ) • ((1 - allOnesProj V) * Matrix.diagonal q * (1 - allOnesProj V)) := by
      have hg := gower_recovery_of_symm_mulVec_ones hP'_symm hP'_mulVec
      rw [hΩ'_eq, htarget_gower] at hg; exact hg.symm
    obtain ⟨hJ_L0, hL0_J, _⟩ := sandwich_one_sub_allOnesProj N₀.laplacianMatrix_transpose
      (N₀.laplacianMatrix_mulVec_const 1)
    have h1 : -L₀ * P' * L₀ = Q' := by
      dsimp only [P']; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show L₀ * P₀ = 1 - allOnesProj V from hLP,
        Matrix.mul_assoc, show P₀ * L₀ = 1 - allOnesProj V from hPL]
      exact (sandwich_one_sub_allOnesProj hQ'_symm hQ'_mulVec).2.2
    have hQ'_rec : Q' = weightedLaplacianFlowRHS (Q t₀) q := by
      rw [← h1, hP'_val, hQ₀, weightedLaplacianFlowRHS_def]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, smul_neg,
        neg_smul, neg_neg]; congr 1
      change L₀ * ((1 - allOnesProj V) * Matrix.diagonal q * (1 - allOnesProj V)) * L₀ =
        L₀ * Matrix.diagonal q * L₀
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL0_J, Matrix.mul_assoc, hJ_L0]
    exact hQ'_rec ▸ hdQ_raw

/-- Along any differentiable symmetric zero-row-sum curve `Q` with `Q t₀ = N₀.laplacianMatrix`
(`N₀.Connected`), `dQ/dt = laplacianRicciFlowRHS N₀` at `t₀` if and only if
`dω_{ij}/dt = resistanceRicciFlowRHS N₀ i j` for all `i, j`. -/
theorem hasDerivAt_laplacianRicciFlow_iff {Q : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    {N₀ : ResistorNetwork V} (hconn : N₀.Connected) (hQ₀ : Q t₀ = N₀.laplacianMatrix)
    (hQ : ∀ t, (Q t).IsSymm ∧ (Q t).mulVec (fun _ ↦ (1 : ℝ)) = 0)
    (hdiff : DifferentiableAt ℝ Q t₀) :
    HasDerivAt Q (laplacianRicciFlowRHS N₀) t₀ ↔
      ∀ i j : V, HasDerivAt (fun t ↦ omegaOfLaplacian Q t i j)
        (resistanceRicciFlowRHS N₀ i j) t₀ := by
  rw [laplacianRicciFlowRHS_def, ← hQ₀, hasDerivAt_weightedLaplacianFlow_iff hconn hQ₀ hQ hdiff]
  simp_rw [resistanceRicciFlowRHS_apply]

/-- Along any differentiable symmetric zero-row-sum curve `Q` with `Q t₀ = N₀.laplacianMatrix`
(`N₀.Connected`), `dQ/dt = normalizedLaplacianRicciFlowRHS N₀` at `t₀` if and only if
`dω_{ij}/dt = normalizedResistanceRicciFlowRHS N₀ i j` for all `i, j`. -/
theorem hasDerivAt_normalizedLaplacianRicciFlow_iff {Q : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    {N₀ : ResistorNetwork V} (hconn : N₀.Connected) (hQ₀ : Q t₀ = N₀.laplacianMatrix)
    (hQ : ∀ t, (Q t).IsSymm ∧ (Q t).mulVec (fun _ ↦ (1 : ℝ)) = 0)
    (hdiff : DifferentiableAt ℝ Q t₀) :
    HasDerivAt Q (normalizedLaplacianRicciFlowRHS N₀) t₀ ↔
      ∀ i j : V, HasDerivAt (fun t ↦ omegaOfLaplacian Q t i j)
        (normalizedResistanceRicciFlowRHS N₀ i j) t₀ := by
  rw [normalizedLaplacianRicciFlowRHS_def, ← hQ₀,
    hasDerivAt_weightedLaplacianFlow_iff hconn hQ₀ hQ hdiff]
  simp_rw [normalizedResistanceRicciFlowRHS_apply]

end DecidableLaplacianFlow

/-- Off-diagonal link-weight evolution right-hand side
`-2 ∑_{k ≠ i, j} c_{ik} c_{kj} p_k + 2 c_{ij} (k_i p_i + k_j p_j)`. -/
noncomputable def linkWeightRicciFlowRHS (N : ResistorNetwork V) (i j : V) : ℝ := by
  classical
  exact -2 * (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
      N.conductance i k * N.conductance k j * nodeCurvature N k) +
    2 * N.conductance i j *
      (weightedDegree N i * nodeCurvature N i + weightedDegree N j * nodeCurvature N j)
theorem linkWeightRicciFlowRHS_def [DecidableEq V] (N : ResistorNetwork V) (i j : V) :
    linkWeightRicciFlowRHS N i j =
      -2 * (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
          N.conductance i k * N.conductance k j * nodeCurvature N k) +
        2 * N.conductance i j *
          (weightedDegree N i * nodeCurvature N i + weightedDegree N j * nodeCurvature N j) := by
  unfold linkWeightRicciFlowRHS; convert rfl

/-- Off-diagonal entries of `laplacianRicciFlowRHS N` match minus `linkWeightRicciFlowRHS N i j`
(`dc_{ij}/dt = -dQ_{ij}/dt` for `i ≠ j`). -/
theorem neg_laplacianRicciFlowRHS_of_ne [DecidableEq V] (N : ResistorNetwork V) {i j : V}
    (hij : i ≠ j) : -(laplacianRicciFlowRHS N i j) = linkWeightRicciFlowRHS N i j := by
  rw [laplacianRicciFlowRHS_def, weightedLaplacianFlowRHS_def, linkWeightRicciFlowRHS_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
  have hdiag_sum (a : V) : (∑ b : V, N.laplacianMatrix i b *
      if b = a then nodeCurvature N b else 0) = N.laplacianMatrix i a * nodeCurvature N a := by simp
  simp_rw [hdiag_sum]
  let S : Finset V := Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j)
  have huniv : (Finset.univ : Finset V) = insert i (insert j S) := by
    ext k; simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert (by simp [S, hij]), Finset.sum_insert (by simp [S])]
  have hrest : (∑ k ∈ S, N.laplacianMatrix i k * nodeCurvature N k * N.laplacianMatrix k j) =
      ∑ k ∈ S, N.conductance i k * N.conductance k j * nodeCurvature N k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      rw [N.laplacianMatrix_apply_ne hk'.1.symm, N.laplacianMatrix_apply_ne hk'.2]; ring
  rw [hrest, N.laplacianMatrix_apply_diag, ← weightedDegree_def, N.laplacianMatrix_apply_ne hij,
    N.laplacianMatrix_apply_diag, ← weightedDegree_def]
  change - (2 * _) = -2 * (∑ k ∈ S, N.conductance i k * N.conductance k j * nodeCurvature N k) + _
  ring

/-- Conserved zero row sum `(2 Q diag(q) Q) u = 0` for any zero-row-sum matrix `Q`. -/
theorem weightedLaplacianFlowRHS_mulVec_ones [DecidableEq V] {Q : Matrix V V ℝ} (q : V → ℝ)
    (hQ : Q.mulVec (fun _ ↦ (1 : ℝ)) = 0) :
    (weightedLaplacianFlowRHS Q q).mulVec (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [weightedLaplacianFlowRHS_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ,
    Matrix.mulVec_zero, smul_zero]
/-- Conserved zero row sum `(laplacianRicciFlowRHS N) u = 0` along the Laplacian Ricci flow. -/
theorem laplacianRicciFlowRHS_mulVec_ones [DecidableEq V] (N : ResistorNetwork V) :
    (laplacianRicciFlowRHS N).mulVec (fun _ ↦ (1 : ℝ)) = 0 :=
  weightedLaplacianFlowRHS_mulVec_ones _ (N.laplacianMatrix_mulVec_const 1)
/-- Conserved zero row sum `(normalizedLaplacianRicciFlowRHS N) u = 0` along the degree-normalized
Laplacian Ricci flow. -/
theorem normalizedLaplacianRicciFlowRHS_mulVec_ones [DecidableEq V] (N : ResistorNetwork V) :
    (normalizedLaplacianRicciFlowRHS N).mulVec (fun _ ↦ (1 : ℝ)) = 0 :=
  weightedLaplacianFlowRHS_mulVec_ones _ (N.laplacianMatrix_mulVec_const 1)

end LaplacianFlow

attribute [nolint defsWithUnderscore]
  IsSymmetricHollow symmHollowBasis symmHollowGrad ricciFlowPotential resistanceRicciFlowRHS
  omegaOfLaplacian shiftedPseudoInverse laplacianRicciFlowRHS allOnesProj weightedLaplacianFlowRHS
  linkWeightRicciFlowRHS normalizedResistanceRicciFlowRHS normalizedLaplacianRicciFlowRHS

end Papers.arxiv_2201_06385

end
