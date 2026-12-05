module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José F. Cariñena, José Fernández-Núñez,
   "Some Applications of Affine in Velocities Lagrangians in Two-dimensional Systems",
   arXiv:2211.14264 (v1), https://arxiv.org/abs/2211.14264. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14264.HigherDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Four-Dimensional Examples for Higher-Dimensional Affine Lagrangians

This module formalizes the three 4-dimensional examples of Section 6 of Cariñena and
Fernández-Núñez (`arXiv:2211.14264v1`): Douglas's non-Lagrangian system (`(\ref{2example})`),
the coupled cubic oscillator $\ddot{x} = y^2, \ddot{y} = x^2$, and the 4-dimensional
Lotka–Volterra system (`(\ref{duarte})`), together with explicit verifications of the
invariant 2-form coefficients $A_{ij}, B_i$, spatial closedness, the PDE system `(\ref{theA})`,
and the Section 6 erratum in `main.tex:846, 850`.

## Main declarations

* `Papers.arxiv_2211_14264.douglasVectorField`, `douglasLagrangian1`, `douglasLagrangian2`,
  `douglasLagrangian1_birkhoff_iff`, `douglasLagrangian2_birkhoff_iff`,
  `douglasLagrangians_not_gauge_equivalent`, `douglasA`, and `douglasA_invariantTwoFormPDE`:
  two non-gauge-equivalent affine Lagrangians and constant invariant 2-form solution for
  Douglas's 4D system `(\ref{2example})`.
* `Papers.arxiv_2211_14264.cubic4DLagrangian` and `cubic4DLagrangian_birkhoff_iff`: affine
  Lagrangian for $\ddot{x} = y^2, \ddot{y} = x^2$.
* `Papers.arxiv_2211_14264.posOctant4`, `duarteVectorField`, `duarteA`, `duarteB`,
  `duarteA_skew`, `duarteA_det_ne_zero`, `duarteA_closedSpatialTwoForm`,
  `duarteA_invariantTwoFormPDE`, `duarteB_eq_sum_duarteA_mul_duarteVectorField`,
  `duartePrintedLagrangian`, `duarteRepairedLagrangian`,
  `duarteRepairedLagrangian_H_eq_log_prod`, `erratum_duarte_printed_lagrangian_fails`, and
  `duarteRepairedLagrangian_birkhoff_iff`: 4D Lotka–Volterra system `(\ref{duarte})`, its
  invariant 2-form PDE solution, counterexample to the printed Lagrangian in `main.tex:850`,
  and sharp repair.

## Source correspondence

* Equations `(\ref{2example})`–`(\ref{duarte})` and `main.tex:811–853` (Section 6).

## Formalization notes

* In `main.tex:850`, the printed third term $+\frac{\log x_1}{x_4}v_4$ omits the factor $a$
  (and `main.tex:846` prints $\sum_{j=1}^3$ instead of $\sum_{j=1}^4$). Formalized in
  `erratum_duarte_printed_lagrangian_fails` and `duarteRepairedLagrangian_birkhoff_iff`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff Matrix BigOperators

namespace Papers.arxiv_2211_14264

/-! ### Common 4D Coordinate Helpers -/

private lemma contMDiff_phaseCoord4 (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞
      (fun u : (⊤ : Opens (PhasePoint 4)) ↦ u.1.2 i) := by
  have hproj : ContDiff ℝ ∞ (fun p : PhasePoint 4 ↦ p.2 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp contDiff_snd
  exact hproj.contMDiff.comp (contMDiff_subtype_val (U := ⊤))

private def proj4CLM (i : Fin 4) : PhasePoint 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ))

@[simp] private lemma proj4CLM_eT (i : Fin 4) : proj4CLM i (eT_m 4) = 0 := by
  simp [proj4CLM, eT_m_eq]

@[simp] private lemma proj4CLM_eX (i j : Fin 4) :
    proj4CLM i (eX_m j) = if i = j then 1 else 0 := by
  simp only [proj4CLM, eX_m_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma forall_fin4 (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma birkhoffEqAt4_iff_coords {U : Opens (PhasePoint 4)} (L : AffineLagrangianMD U)
    (u : U) (v : Fin 4 → ℝ) :
    L.BirkhoffEqAt u v ↔
      (L.muMat u 0 0 * v 0 + L.muMat u 0 1 * v 1 + L.muMat u 0 2 * v 2 + L.muMat u 0 3 * v 3 =
        L.wVec u 0) ∧
      (L.muMat u 1 0 * v 0 + L.muMat u 1 1 * v 1 + L.muMat u 1 2 * v 2 + L.muMat u 1 3 * v 3 =
        L.wVec u 1) ∧
      (L.muMat u 2 0 * v 0 + L.muMat u 2 1 * v 1 + L.muMat u 2 2 * v 2 + L.muMat u 2 3 * v 3 =
        L.wVec u 2) ∧
      (L.muMat u 3 0 * v 0 + L.muMat u 3 1 * v 1 + L.muMat u 3 2 * v 2 + L.muMat u 3 3 * v 3 =
        L.wVec u 3) := by
  rw [AffineLagrangianMD.birkhoffEqAt_def, forall_fin4]
  simp only [Fin.sum_univ_four, add_assoc]

/-! ### Example 1: Douglas's 4D System `(\ref{2example})` -/

/-- Vector field $X = (x_3, x_4, -x_4, -x_2)$ on $\mathbb{R} \times \mathbb{R}^4$ for Douglas's
system $\ddot{x} = -\dot{y}, \ddot{y} = -y$ (`(\ref{2example})`, 0-indexed `0..3`). -/
def douglasVectorField : Fin 4 → (⊤ : Opens (PhasePoint 4)) → ℝ
  | 0, u => u.1.2 2
  | 1, u => u.1.2 3
  | 2, u => -u.1.2 3
  | 3, u => -u.1.2 1

/-- Smoothness of `douglasVectorField`. -/
lemma douglasVectorField_smooth (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (douglasVectorField i) := by
  fin_cases i
  · exact contMDiff_phaseCoord4 2
  · exact contMDiff_phaseCoord4 3
  · exact (contMDiff_phaseCoord4 3).neg
  · exact (contMDiff_phaseCoord4 1).neg

/-- First affine Lagrangian $L = (x_2 + x_3)\dot{x}_1 - x_3\dot{x}_4 +
\frac{1}{2}(-x_3^2 + x_4^2 - 2x_2 x_3)$ for Douglas's system (`main.tex:826`). -/
def douglasLagrangian1 : AffineLagrangianMD (⊤ : Opens (PhasePoint 4)) where
  m_coeff
    | 0, u => u.1.2 1 + u.1.2 2
    | 1, _ => 0
    | 2, _ => 0
    | 3, u => -u.1.2 2
  H u := (-u.1.2 2 ^ 2 + u.1.2 3 ^ 2 - 2 * u.1.2 1 * u.1.2 2) / 2
  m_smooth i := by
    fin_cases i
    · exact (contMDiff_phaseCoord4 1).add (contMDiff_phaseCoord4 2)
    · exact contMDiff_const
    · exact contMDiff_const
    · exact (contMDiff_phaseCoord4 2).neg
  H_smooth := by
    have h1 := contMDiff_phaseCoord4 1
    have h2 := contMDiff_phaseCoord4 2
    have h3 := contMDiff_phaseCoord4 3
    exact (((h2.pow 2).neg.add (h3.pow 2)).sub ((contMDiff_const.mul h1).mul h2)).div_const 2

/-- Second affine Lagrangian $L_1 = (x_2 + x_3)\dot{x}_1 + (x_2 - x_3)\dot{x}_4 +
\frac{1}{2}(x_2^2 - x_3^2 + 2x_4^2 - 2x_2 x_3)$ for Douglas's system (`main.tex:830`). -/
def douglasLagrangian2 : AffineLagrangianMD (⊤ : Opens (PhasePoint 4)) where
  m_coeff
    | 0, u => u.1.2 1 + u.1.2 2
    | 1, _ => 0
    | 2, _ => 0
    | 3, u => u.1.2 1 - u.1.2 2
  H u := (u.1.2 1 ^ 2 - u.1.2 2 ^ 2 + 2 * u.1.2 3 ^ 2 - 2 * u.1.2 1 * u.1.2 2) / 2
  m_smooth i := by
    fin_cases i
    · exact (contMDiff_phaseCoord4 1).add (contMDiff_phaseCoord4 2)
    · exact contMDiff_const
    · exact contMDiff_const
    · exact (contMDiff_phaseCoord4 1).sub (contMDiff_phaseCoord4 2)
  H_smooth := by
    have h1 := contMDiff_phaseCoord4 1
    have h2 := contMDiff_phaseCoord4 2
    have h3 := contMDiff_phaseCoord4 3
    exact ((((h1.pow 2).sub (h2.pow 2)).add (contMDiff_const.mul (h3.pow 2))).sub
      ((contMDiff_const.mul h1).mul h2)).div_const 2

private lemma douglasLagrangian1_dxPartOn_H (u : (⊤ : Opens (PhasePoint 4))) (j : Fin 4) :
    dxPartOnMD j douglasLagrangian1.H u =
      ((-2 * u.1.2 2) * (if j = 2 then 1 else 0) + (2 * u.1.2 3) * (if j = 3 then 1 else 0) -
        2 * ((if j = 1 then 1 else 0) * u.1.2 2 + u.1.2 1 * (if j = 2 then 1 else 0))) *
        (2 : ℝ)⁻¹ := by
  have hd := (((((proj4CLM 2).hasFDerivAt (x := u.1)).pow 2).neg.add
    (((proj4CLM 3).hasFDerivAt (x := u.1)).pow 2)).sub
    ((((proj4CLM 1).hasFDerivAt (x := u.1)).mul
      ((proj4CLM 2).hasFDerivAt (x := u.1))).const_mul 2)).mul_const (2 : ℝ)⁻¹
  rw [dxPartOnMD_eq_of_hasFDerivAt
    (fun _ _ ↦ by simp [douglasLagrangian1, proj4CLM, div_eq_mul_inv]; ring) hd j]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
  dsimp [proj4CLM]
  split_ifs <;> ring

private lemma douglasLagrangian1_m_derivs (u : (⊤ : Opens (PhasePoint 4))) :
    dtPartOnMD (douglasLagrangian1.m_coeff 0) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j (douglasLagrangian1.m_coeff 0) u =
      (if j = 1 then 1 else 0) + (if j = 2 then 1 else 0)) ∧
    dtPartOnMD (douglasLagrangian1.m_coeff 1) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j (douglasLagrangian1.m_coeff 1) u = 0) ∧
    dtPartOnMD (douglasLagrangian1.m_coeff 2) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j (douglasLagrangian1.m_coeff 2) u = 0) ∧
    dtPartOnMD (douglasLagrangian1.m_coeff 3) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j (douglasLagrangian1.m_coeff 3) u = -(if j = 2 then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.add (proj4CLM 2).hasFDerivAt)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.add (proj4CLM 2).hasFDerivAt) j]
    simp [eq_comm]
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1, proj4CLM])
      ((proj4CLM 2).hasFDerivAt.neg)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian1, proj4CLM])
      ((proj4CLM 2).hasFDerivAt.neg) j]
    simp [eq_comm]

/-- Birkhoff's Euler–Lagrange equations for `douglasLagrangian1` are equivalent to Douglas's
4D first-order system `(\ref{2example})`. -/
theorem douglasLagrangian1_birkhoff_iff (u : (⊤ : Opens (PhasePoint 4))) (v : Fin 4 → ℝ) :
    douglasLagrangian1.BirkhoffEqAt u v ↔ v = fun j ↦ douglasVectorField j u := by
  obtain ⟨hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x⟩ :=
    douglasLagrangian1_m_derivs u
  rw [birkhoffEqAt4_iff_coords]
  simp only [AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x,
    douglasLagrangian1_dxPartOn_H, Fin.isValue]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext j; fin_cases j <;> simp [douglasVectorField] <;> linarith
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [douglasVectorField] <;> ring

/-- Constant skew-symmetric 2-form matrix $A_{ij}$ associated to `douglasLagrangian1`
(`main.tex:824`). -/
def douglasA : Fin 4 → Fin 4 → (⊤ : Opens (PhasePoint 4)) → ℝ
  | 0, 1, _ => -1
  | 1, 0, _ => 1
  | 0, 2, _ => -1
  | 2, 0, _ => 1
  | 2, 3, _ => -1
  | 3, 2, _ => 1
  | _, _, _ => 0

lemma douglasA_smooth (i j : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (douglasA i j) := by
  fin_cases i <;> fin_cases j <;> exact contMDiff_const

lemma douglasA_skew (u : (⊤ : Opens (PhasePoint 4))) (i j : Fin 4) :
    douglasA j i u = -douglasA i j u := by
  fin_cases i <;> fin_cases j <;> simp [douglasA]

private lemma det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul,
    neg_mul, Fin.isValue]
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hf2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  simp only [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hf2]
  norm_num
  ring

lemma douglasLagrangian1_muMat_eq_douglasA (u : (⊤ : Opens (PhasePoint 4))) (i j : Fin 4) :
    douglasLagrangian1.muMat u i j = douglasA i j u := by
  obtain ⟨_, hm0_x, _, hm1_x, _, hm2_x, _, hm3_x⟩ := douglasLagrangian1_m_derivs u
  rw [AffineLagrangianMD.muMat_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hm0_x, hm1_x, hm2_x, hm3_x, douglasA] <;>
    norm_num

lemma douglasA_det_ne_zero (u : (⊤ : Opens (PhasePoint 4))) :
    (Matrix.of (fun i j ↦ douglasA i j u)).det ≠ 0 := by
  have hdet : (Matrix.of (fun i j ↦ douglasA i j u)).det = 1 := by
    rw [det_fin4_eq]
    simp [douglasA]
  rw [hdet]
  norm_num

/-- `douglasA` is a constant non-degenerate solution of `ClosedSpatialTwoForm` and
`InvariantTwoFormPDE` (`(\ref{theA})`, `main.tex:824`) for Douglas's 4D system, witnessing
non-vacuity of `exists_affineLagrangianMD_iff_exists_invariantTwoForm_top`. -/
theorem douglasA_invariantTwoFormPDE :
    ClosedSpatialTwoForm (⊤ : Opens (PhasePoint 4)) douglasA ∧
    InvariantTwoFormPDE (⊤ : Opens (PhasePoint 4)) douglasVectorField douglasA := by
  have hdet : ∀ u : (⊤ : Opens (PhasePoint 4)), (Matrix.of (douglasLagrangian1.muMat u)).det ≠
    0 := by
    intro u
    have hm : Matrix.of (douglasLagrangian1.muMat u) = Matrix.of (fun i j ↦ douglasA i j u) := by
      ext i j; exact douglasLagrangian1_muMat_eq_douglasA u i j
    rw [hm]
    exact douglasA_det_ne_zero u
  have hsol : ∀ u : (⊤ : Opens (PhasePoint 4)),
      douglasLagrangian1.BirkhoffEqAt u (fun j ↦ douglasVectorField j u) :=
    fun u ↦ (douglasLagrangian1_birkhoff_iff u _).mpr rfl
  obtain ⟨_, _, _, _, _, _, hclosed, hpde⟩ :=
    exists_invariantTwoForm_of_affineLagrangianMD douglasLagrangian1 hdet douglasVectorField
      douglasVectorField_smooth hsol
  have heq : (fun i j u ↦ douglasLagrangian1.muMat u i j) = douglasA := by
    funext i j u; exact douglasLagrangian1_muMat_eq_douglasA u i j
  rw [heq] at hclosed hpde
  exact ⟨hclosed, hpde⟩

private lemma douglasLagrangian2_dxPartOn_H (u : (⊤ : Opens (PhasePoint 4))) (j : Fin 4) :
    dxPartOnMD j douglasLagrangian2.H u =
      ((2 * u.1.2 1) * (if j = 1 then 1 else 0) - (2 * u.1.2 2) * (if j = 2 then 1 else 0) +
        2 * ((2 * u.1.2 3) * (if j = 3 then 1 else 0)) -
        2 * ((if j = 1 then 1 else 0) * u.1.2 2 + u.1.2 1 * (if j = 2 then 1 else 0))) *
        (2 : ℝ)⁻¹ := by
  have hd := ((((((proj4CLM 1).hasFDerivAt (x := u.1)).pow 2).sub
    (((proj4CLM 2).hasFDerivAt (x := u.1)).pow 2)).add
    ((((proj4CLM 3).hasFDerivAt (x := u.1)).pow 2).const_mul 2)).sub
    ((((proj4CLM 1).hasFDerivAt (x := u.1)).mul
      ((proj4CLM 2).hasFDerivAt (x := u.1))).const_mul 2)).mul_const (2 : ℝ)⁻¹
  rw [dxPartOnMD_eq_of_hasFDerivAt
    (fun _ _ ↦ by simp [douglasLagrangian2, proj4CLM, div_eq_mul_inv]; ring) hd j]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
  dsimp [proj4CLM]
  split_ifs <;> ring

/-- Birkhoff's Euler–Lagrange equations for `douglasLagrangian2` ($L_1$) are also equivalent
to Douglas's 4D first-order system `(\ref{2example})`. -/
theorem douglasLagrangian2_birkhoff_iff (u : (⊤ : Opens (PhasePoint 4))) (v : Fin 4 → ℝ) :
    douglasLagrangian2.BirkhoffEqAt u v ↔ v = fun j ↦ douglasVectorField j u := by
  have hm0_t : dtPartOnMD (douglasLagrangian2.m_coeff 0) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.add (proj4CLM 2).hasFDerivAt)]; simp
  have hm0_x (j : Fin 4) : dxPartOnMD j (douglasLagrangian2.m_coeff 0) u =
      (if j = 1 then 1 else 0) + (if j = 2 then 1 else 0) := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.add (proj4CLM 2).hasFDerivAt) j]
    simp [eq_comm]
  have hm1_t : dtPartOnMD (douglasLagrangian2.m_coeff 1) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hm1_x (j : Fin 4) : dxPartOnMD j (douglasLagrangian2.m_coeff 1) u = 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  have hm2_t : dtPartOnMD (douglasLagrangian2.m_coeff 2) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hm2_x (j : Fin 4) : dxPartOnMD j (douglasLagrangian2.m_coeff 2) u = 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  have hm3_t : dtPartOnMD (douglasLagrangian2.m_coeff 3) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.sub (proj4CLM 2).hasFDerivAt)]; simp
  have hm3_x (j : Fin 4) : dxPartOnMD j (douglasLagrangian2.m_coeff 3) u =
      (if j = 1 then 1 else 0) - (if j = 2 then 1 else 0) := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [douglasLagrangian2, proj4CLM])
      ((proj4CLM 1).hasFDerivAt.sub (proj4CLM 2).hasFDerivAt) j]
    simp [eq_comm]
  rw [birkhoffEqAt4_iff_coords]
  simp only [AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x,
    douglasLagrangian2_dxPartOn_H, Fin.isValue]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext j; fin_cases j <;> simp [douglasVectorField] <;> linarith
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [douglasVectorField] <;> ring

/-- Non-gauge-equivalence of $L$ and $L_1$ (`main.tex:832`): there is no $C^2$ function $f$
such that $L_1 - L = df/dt$. -/
theorem douglasLagrangians_not_gauge_equivalent :
    ¬ ∃ f : PhasePoint 4 → ℝ, ContDiff ℝ 2 f ∧
      ∀ (u : (⊤ : Opens (PhasePoint 4))) (v : Fin 4 → ℝ),
        douglasLagrangian2.eval u v - douglasLagrangian1.eval u v =
          dtPart_m f u.1 + ∑ i : Fin 4, dxPart_m i f u.1 * v i := by
  rintro ⟨f, hf2, hgauge⟩
  have h1 (p : PhasePoint 4) : dxPart_m 1 f p = 0 := by
    let u : (⊤ : Opens (PhasePoint 4)) := ⟨p, trivial⟩
    have h0 := hgauge u 0
    have hv := hgauge u (Pi.single 1 1)
    simp only [AffineLagrangianMD.eval_def, Fin.sum_univ_four, douglasLagrangian1,
      douglasLagrangian2, Pi.zero_apply, mul_zero, add_zero, zero_add] at h0 hv
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), mul_one, mul_zero, add_zero, zero_add] at hv
    linarith
  have h3 (p : PhasePoint 4) : dxPart_m 3 f p = p.2 1 := by
    let u : (⊤ : Opens (PhasePoint 4)) := ⟨p, trivial⟩
    have h0 := hgauge u 0
    have hv := hgauge u (Pi.single 3 1)
    simp only [AffineLagrangianMD.eval_def, Fin.sum_univ_four, douglasLagrangian1,
      douglasLagrangian2, Pi.zero_apply, mul_zero, add_zero, zero_add] at h0 hv
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), mul_one, mul_zero, add_zero, zero_add] at hv
    linarith
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (0, 0) :=
    ((hf2.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
  have hcomm := (hf2.contDiffAt.isSymmSndFDerivAt (x := (0, 0)) (by simp)).eq (eX_m 1) (eX_m 3)
  have hd1 : fderiv ℝ (fderiv ℝ f) (0, 0) (eX_m 1) (eX_m 3) =
      fderiv ℝ (fun p ↦ dxPart_m 3 f p) (0, 0) (eX_m 1) := by
    simp_rw [dxPart_m_apply]
    have := (ContinuousLinearMap.apply ℝ ℝ (eX_m 3)).hasFDerivAt.comp (0, 0) hd.hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe this.fderiv) (eX_m 1)).symm
  have hd3 : fderiv ℝ (fderiv ℝ f) (0, 0) (eX_m 3) (eX_m 1) =
      fderiv ℝ (fun p ↦ dxPart_m 1 f p) (0, 0) (eX_m 3) := by
    simp_rw [dxPart_m_apply]
    have := (ContinuousLinearMap.apply ℝ ℝ (eX_m 1)).hasFDerivAt.comp (0, 0) hd.hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe this.fderiv) (eX_m 3)).symm
  have hp1 : (⇑(proj4CLM 1) : PhasePoint 4 → ℝ) = fun p ↦ p.2 1 := rfl
  have hfun3 : (fun p : PhasePoint 4 ↦ dxPart_m 3 f p) = ⇑(proj4CLM 1) := by
    rw [hp1]; exact funext h3
  have hfun1 : (fun p : PhasePoint 4 ↦ dxPart_m 1 f p) = fun _ ↦ 0 := funext h1
  rw [hd1, hd3, hfun3, hfun1, (proj4CLM 1).hasFDerivAt.fderiv,
    (hasFDerivAt_const (0 : ℝ) (0, 0)).fderiv] at hcomm
  simp at hcomm

/-! ### Example 2: Coupled Cubic 4D System `(\ddot{x}=y^2, \ddot{y}=x^2)` -/

/-- Affine Lagrangian $L = x_4\dot{x}_1 + x_3\dot{x}_2 + \frac{1}{3}(x_1^3 + x_2^3) - x_3 x_4$
(`main.tex:834`). -/
def cubic4DLagrangian : AffineLagrangianMD (⊤ : Opens (PhasePoint 4)) where
  m_coeff
    | 0, u => u.1.2 3
    | 1, u => u.1.2 2
    | 2, _ => 0
    | 3, _ => 0
  H u := (u.1.2 0 ^ 3 + u.1.2 1 ^ 3) / 3 - u.1.2 2 * u.1.2 3
  m_smooth i := by
    fin_cases i
    · exact contMDiff_phaseCoord4 3
    · exact contMDiff_phaseCoord4 2
    · exact contMDiff_const
    · exact contMDiff_const
  H_smooth := by
    have h0 := contMDiff_phaseCoord4 0
    have h1 := contMDiff_phaseCoord4 1
    have h2 := contMDiff_phaseCoord4 2
    have h3 := contMDiff_phaseCoord4 3
    exact (((h0.pow 3).add (h1.pow 3)).div_const 3).sub (h2.mul h3)

private lemma cubic4DLagrangian_dxPartOn_H (u : (⊤ : Opens (PhasePoint 4))) (j : Fin 4) :
    dxPartOnMD j cubic4DLagrangian.H u =
      ((3 * u.1.2 0 ^ 2) * (if j = 0 then 1 else 0) +
        (3 * u.1.2 1 ^ 2) * (if j = 1 then 1 else 0)) * (3 : ℝ)⁻¹ -
        ((if j = 2 then 1 else 0) * u.1.2 3 + u.1.2 2 * (if j = 3 then 1 else 0)) := by
  have hd := (((((proj4CLM 0).hasFDerivAt (x := u.1)).pow 3).add
    (((proj4CLM 1).hasFDerivAt (x := u.1)).pow 3)).mul_const
    (3 : ℝ)⁻¹).sub (((proj4CLM 2).hasFDerivAt (x := u.1)).mul
      ((proj4CLM 3).hasFDerivAt (x := u.1)))
  rw [dxPartOnMD_eq_of_hasFDerivAt
    (fun _ _ ↦ by simp [cubic4DLagrangian, proj4CLM, div_eq_mul_inv]) hd j]
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
  dsimp [proj4CLM]
  split_ifs <;> ring

/-- Birkhoff's equations for `cubic4DLagrangian` are equivalent to
$\dot{x}_1 = x_3, \dot{x}_2 = x_4, \dot{x}_3 = x_2^2, \dot{x}_4 = x_1^2$. -/
theorem cubic4DLagrangian_birkhoff_iff (u : (⊤ : Opens (PhasePoint 4))) (v : Fin 4 → ℝ) :
    cubic4DLagrangian.BirkhoffEqAt u v ↔
      v 0 = u.1.2 2 ∧ v 1 = u.1.2 3 ∧ v 2 = u.1.2 1 ^ 2 ∧ v 3 = u.1.2 0 ^ 2 := by
  have hm0_t : dtPartOnMD (cubic4DLagrangian.m_coeff 0) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian, proj4CLM])
      (proj4CLM 3).hasFDerivAt]; simp
  have hm0_x (j : Fin 4) : dxPartOnMD j (cubic4DLagrangian.m_coeff 0) u =
      if j = 3 then 1 else 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian, proj4CLM])
      (proj4CLM 3).hasFDerivAt j]
    simp [eq_comm]
  have hm1_t : dtPartOnMD (cubic4DLagrangian.m_coeff 1) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian, proj4CLM])
      (proj4CLM 2).hasFDerivAt]; simp
  have hm1_x (j : Fin 4) : dxPartOnMD j (cubic4DLagrangian.m_coeff 1) u =
      if j = 2 then 1 else 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian, proj4CLM])
      (proj4CLM 2).hasFDerivAt j]
    simp [eq_comm]
  have hm2_t : dtPartOnMD (cubic4DLagrangian.m_coeff 2) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hm2_x (j : Fin 4) : dxPartOnMD j (cubic4DLagrangian.m_coeff 2) u = 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  have hm3_t : dtPartOnMD (cubic4DLagrangian.m_coeff 3) u = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hm3_x (j : Fin 4) : dxPartOnMD j (cubic4DLagrangian.m_coeff 3) u = 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [cubic4DLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  rw [birkhoffEqAt4_iff_coords]
  simp only [AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x,
    cubic4DLagrangian_dxPartOn_H, Fin.isValue]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Example 3: 4D Lotka–Volterra System `(\ref{duarte})` and Section 6 Erratum -/

/-- Open positive orthant $\mathbb{R} \times (0, \infty)^4$. -/
def posOctant4 : Opens (PhasePoint 4) where
  carrier := {p : PhasePoint 4 | ∀ i : Fin 4, 0 < p.2 i}
  is_open' := by
    have hset : {p : PhasePoint 4 | ∀ i : Fin 4, 0 < p.2 i} =
        {p : PhasePoint 4 | 0 < p.2 0} ∩ ({p : PhasePoint 4 | 0 < p.2 1} ∩
          ({p : PhasePoint 4 | 0 < p.2 2} ∩ {p : PhasePoint 4 | 0 < p.2 3})) := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hset]
    have hopen (i : Fin 4) : IsOpen {p : PhasePoint 4 | 0 < p.2 i} :=
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
    exact (hopen 0).inter ((hopen 1).inter ((hopen 2).inter (hopen 3)))

/-- `posOctant4` is star-convex (around `(0, ![1, 1, 1, 1])`). -/
lemma posOctant4_starConvex :
    ∃ p₀ ∈ posOctant4, StarConvex ℝ p₀ (posOctant4 : Set (PhasePoint 4)) := by
  let p₀ : PhasePoint 4 := (0, fun _ ↦ 1)
  refine ⟨p₀, fun _ ↦ zero_lt_one, fun x hx a b ha hb hab i ↦ ?_⟩
  change 0 < a * 1 + b * x.2 i
  have hxi : 0 < x.2 i := hx i
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · nlinarith

/-- Vector field for the 4-dimensional Lotka–Volterra system `(\ref{duarte})`. -/
def duarteVectorField (a : ℝ) : Fin 4 → posOctant4 → ℝ
  | 0, u => u.1.2 0 * (-1 + u.1.2 1)
  | 1, u => u.1.2 1 * (1 - u.1.2 0 + a * u.1.2 2)
  | 2, u => u.1.2 2 * (-1 - a * u.1.2 1 + u.1.2 3)
  | 3, u => u.1.2 3 * (1 - u.1.2 2)

private lemma contMDiff_posCoord4 (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (fun u : posOctant4 ↦ u.1.2 i) := by
  have hproj : ContDiff ℝ ∞ (fun p : PhasePoint 4 ↦ p.2 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp contDiff_snd
  exact hproj.contMDiff.comp (contMDiff_subtype_val (U := posOctant4))

private lemma posCoord4_pos (u : posOctant4) (i : Fin 4) : 0 < u.1.2 i := u.2 i

private lemma posCoord4_ne_zero (u : posOctant4) (i : Fin 4) : u.1.2 i ≠ 0 :=
  (posCoord4_pos u i).ne'

/-- Smoothness of `duarteVectorField a`. -/
lemma duarteVectorField_smooth (a : ℝ) (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (duarteVectorField a i) := by
  have h0 := contMDiff_posCoord4 0
  have h1 := contMDiff_posCoord4 1
  have h2 := contMDiff_posCoord4 2
  have h3 := contMDiff_posCoord4 3
  fin_cases i
  · exact h0.mul (contMDiff_const.add h1)
  · exact h1.mul ((contMDiff_const.sub h0).add (contMDiff_const.mul h2))
  · exact h2.mul ((contMDiff_const.sub (contMDiff_const.mul h1)).add h3)
  · exact h3.mul (contMDiff_const.sub h2)

private lemma contMDiff_log_posCoord4 (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (fun u : posOctant4 ↦ Real.log (u.1.2 i)) := by
  intro u
  have hproj : ContDiffAt ℝ ∞ (fun p : PhasePoint 4 ↦ p.2 i) u.1 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp
      contDiff_snd).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun p : PhasePoint 4 ↦ Real.log (p.2 i)) u.1 :=
    hproj.log (posCoord4_ne_zero u i)
  exact hlog.contMDiffAt.comp u (contMDiff_subtype_val (U := posOctant4) u)

/-- Skew-symmetric 2-form coefficients $A_{12}=(x_1x_2)^{-1}, A_{14}=a(x_1x_4)^{-1},
A_{34}=(x_3x_4)^{-1}$ (0-indexed) for the 4D Lotka–Volterra system (`main.tex:845`). -/
def duarteA (a : ℝ) : Fin 4 → Fin 4 → posOctant4 → ℝ
  | 0, 1, u => (u.1.2 0 * u.1.2 1)⁻¹
  | 1, 0, u => -(u.1.2 0 * u.1.2 1)⁻¹
  | 0, 3, u => a * (u.1.2 0 * u.1.2 3)⁻¹
  | 3, 0, u => -(a * (u.1.2 0 * u.1.2 3)⁻¹)
  | 2, 3, u => (u.1.2 2 * u.1.2 3)⁻¹
  | 3, 2, u => -(u.1.2 2 * u.1.2 3)⁻¹
  | _, _, _ => 0

/-- 1-form $dt$-coefficients $B_1=-1+\frac{1+a}{x_1}, B_2=-1+\frac{1}{x_2},
B_3=-1+\frac{1}{x_3}, B_4=-1+\frac{1+a}{x_4}$ (`main.tex:846–847`). -/
def duarteB (a : ℝ) : Fin 4 → posOctant4 → ℝ
  | 0, u => -1 + (1 + a) / u.1.2 0
  | 1, u => -1 + 1 / u.1.2 1
  | 2, u => -1 + 1 / u.1.2 2
  | 3, u => -1 + (1 + a) / u.1.2 3

lemma duarteA_smooth (a : ℝ) (i j : Fin 4) :
    ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (duarteA a i j) := by
  have hinv (r s : Fin 4) :
      ContMDiff 𝓘(ℝ, PhasePoint 4) 𝓘(ℝ, ℝ) ∞ (fun u : posOctant4 ↦ (u.1.2 r * u.1.2 s)⁻¹) :=
    fun u ↦ ((contMDiff_posCoord4 r u).mul (contMDiff_posCoord4 s u)).inv₀
      (mul_ne_zero (posCoord4_ne_zero u r) (posCoord4_ne_zero u s))
  fin_cases i <;> fin_cases j <;>
    first
    | exact contMDiff_const
    | exact hinv _ _
    | exact (hinv _ _).neg
    | exact contMDiff_const.mul (hinv _ _)
    | exact (contMDiff_const.mul (hinv _ _)).neg

lemma duarteA_skew (a : ℝ) (u : posOctant4) (i j : Fin 4) :
    duarteA a j i u = -duarteA a i j u := by
  fin_cases i <;> fin_cases j <;> simp [duarteA]

/-- Non-degeneracy $\det(A_{ij}) = (x_1 x_2 x_3 x_4)^{-2} \neq 0$ on `posOctant4`
(`main.tex:845`). -/
theorem duarteA_det_ne_zero (a : ℝ) (u : posOctant4) :
    (Matrix.of (fun i j ↦ duarteA a i j u)).det ≠ 0 := by
  have hdet : (Matrix.of (fun i j ↦ duarteA a i j u)).det =
      ((u.1.2 0 * u.1.2 1)⁻¹) ^ 2 * ((u.1.2 2 * u.1.2 3)⁻¹) ^ 2 := by
    rw [det_fin4_eq]
    simp only [Matrix.of_apply, duarteA, Fin.isValue]
    ring
  rw [hdet]
  have h01 : (u.1.2 0 * u.1.2 1)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (posCoord4_ne_zero u 0) (posCoord4_ne_zero u 1))
  have h23 : (u.1.2 2 * u.1.2 3)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (posCoord4_ne_zero u 2) (posCoord4_ne_zero u 3))
  exact mul_ne_zero (pow_ne_zero 2 h01) (pow_ne_zero 2 h23)

/-- Verification of $B_i = \sum_{j=1}^4 A_{ij} X^j$ (`main.tex:846–847`, correcting the
printed upper summation index `3` to `4`). -/
theorem duarteB_eq_sum_duarteA_mul_duarteVectorField (a : ℝ) (u : posOctant4) (i : Fin 4) :
    duarteB a i u = ∑ j : Fin 4, duarteA a i j u * duarteVectorField a j u := by
  have hx0 := posCoord4_ne_zero u 0
  have hx1 := posCoord4_ne_zero u 1
  have hx2 := posCoord4_ne_zero u 2
  have hx3 := posCoord4_ne_zero u 3
  rw [Fin.sum_univ_four]
  fin_cases i
  · simp only [Fin.zero_eta, duarteB, duarteA, duarteVectorField, Fin.isValue]
    field_simp [hx0, hx1, hx3]; ring
  · simp only [Fin.mk_one, duarteB, duarteA, duarteVectorField, Fin.isValue]
    field_simp [hx0, hx1]; ring
  · simp only [Fin.reduceFinMk, duarteB, duarteA, duarteVectorField, Fin.isValue]
    field_simp [hx2, hx3]; ring
  · simp only [Fin.reduceFinMk, duarteB, duarteA, duarteVectorField, Fin.isValue]
    field_simp [hx0, hx2, hx3]; ring

/-- Printed affine Lagrangian (`main.tex:850`), omitting the parameter $a$ in the third term
$+\frac{\log x_1}{x_4} v_4$. -/
def duartePrintedLagrangian (a : ℝ) : AffineLagrangianMD posOctant4 where
  m_coeff
    | 0, _ => 0
    | 1, u => Real.log (u.1.2 0) / u.1.2 1
    | 2, u => -Real.log (u.1.2 3) / u.1.2 2
    | 3, u => Real.log (u.1.2 0) / u.1.2 3
  H u := u.1.2 0 + u.1.2 1 + u.1.2 2 + u.1.2 3 -
    ((1 + a) * Real.log (u.1.2 0) + Real.log (u.1.2 1) +
      Real.log (u.1.2 2) + (1 + a) * Real.log (u.1.2 3))
  m_smooth i := by
    fin_cases i
    · exact contMDiff_const
    · intro u; exact (contMDiff_log_posCoord4 0 u).mul
        ((contMDiff_posCoord4 1 u).inv₀ (posCoord4_ne_zero u 1))
    · intro u; exact (contMDiff_log_posCoord4 3 u).neg.mul
        ((contMDiff_posCoord4 2 u).inv₀ (posCoord4_ne_zero u 2))
    · intro u; exact (contMDiff_log_posCoord4 0 u).mul
        ((contMDiff_posCoord4 3 u).inv₀ (posCoord4_ne_zero u 3))
  H_smooth := by
    have h0 := contMDiff_posCoord4 0
    have h1 := contMDiff_posCoord4 1
    have h2 := contMDiff_posCoord4 2
    have h3 := contMDiff_posCoord4 3
    have hl0 := contMDiff_log_posCoord4 0
    have hl1 := contMDiff_log_posCoord4 1
    have hl2 := contMDiff_log_posCoord4 2
    have hl3 := contMDiff_log_posCoord4 3
    exact (((h0.add h1).add h2).add h3).sub
      (((((contMDiff_const (c := 1 + a)).mul hl0).add hl1).add hl2).add
        ((contMDiff_const (c := 1 + a)).mul hl3))

/-- Repaired affine Lagrangian for `(\ref{duarte})` with the missing factor $a$ restored in the
third term $+\frac{a\log x_1}{x_4} v_4$. -/
def duarteRepairedLagrangian (a : ℝ) : AffineLagrangianMD posOctant4 where
  m_coeff
    | 0, _ => 0
    | 1, u => Real.log (u.1.2 0) / u.1.2 1
    | 2, u => -Real.log (u.1.2 3) / u.1.2 2
    | 3, u => a * Real.log (u.1.2 0) / u.1.2 3
  H u := u.1.2 0 + u.1.2 1 + u.1.2 2 + u.1.2 3 -
    ((1 + a) * Real.log (u.1.2 0) + Real.log (u.1.2 1) +
      Real.log (u.1.2 2) + (1 + a) * Real.log (u.1.2 3))
  m_smooth i := by
    fin_cases i
    · exact contMDiff_const
    · intro u; exact (contMDiff_log_posCoord4 0 u).mul
        ((contMDiff_posCoord4 1 u).inv₀ (posCoord4_ne_zero u 1))
    · intro u; exact (contMDiff_log_posCoord4 3 u).neg.mul
        ((contMDiff_posCoord4 2 u).inv₀ (posCoord4_ne_zero u 2))
    · intro u; exact ((contMDiff_const (c := a) u).mul (contMDiff_log_posCoord4 0 u)).mul
        ((contMDiff_posCoord4 3 u).inv₀ (posCoord4_ne_zero u 3))
  H_smooth := (duartePrintedLagrangian a).H_smooth

/-- Exact algebraic equivalence of `(duarteRepairedLagrangian a).H` with the printed potential
$x_1 + x_2 + x_3 + x_4 - \log(x_1^{1+a} x_2 x_3 x_4^{1+a})$ on `posOctant4` (`main.tex:850`). -/
theorem duarteRepairedLagrangian_H_eq_log_prod (a : ℝ) (u : posOctant4) :
    (duarteRepairedLagrangian a).H u =
      u.1.2 0 + u.1.2 1 + u.1.2 2 + u.1.2 3 -
        Real.log (u.1.2 0 ^ (1 + a) * u.1.2 1 * u.1.2 2 * u.1.2 3 ^ (1 + a)) := by
  have hx0 : 0 < u.1.2 0 := posCoord4_pos u 0
  have hx1 : 0 < u.1.2 1 := posCoord4_pos u 1
  have hx2 : 0 < u.1.2 2 := posCoord4_pos u 2
  have hx3 : 0 < u.1.2 3 := posCoord4_pos u 3
  have hp0 : 0 < u.1.2 0 ^ (1 + a) := Real.rpow_pos_of_pos hx0 (1 + a)
  have hp3 : 0 < u.1.2 3 ^ (1 + a) := Real.rpow_pos_of_pos hx3 (1 + a)
  rw [Real.log_mul (mul_pos (mul_pos hp0 hx1) hx2).ne' hp3.ne',
    Real.log_mul (mul_pos hp0 hx1).ne' hx2.ne',
    Real.log_mul hp0.ne' hx1.ne',
    Real.log_rpow hx0, Real.log_rpow hx3]
  rfl

private lemma hasFDerivAt_log_div {i k : Fin 4} {p : PhasePoint 4}
    (hi : p.2 i ≠ 0) (hk : p.2 k ≠ 0) :
    HasFDerivAt (fun q : PhasePoint 4 ↦ Real.log (q.2 i) / q.2 k)
      (((p.2 i)⁻¹ * (p.2 k)⁻¹) • proj4CLM i +
        (-(Real.log (p.2 i) / (p.2 k) ^ 2)) • proj4CLM k) p := by
  have hlog : HasFDerivAt (fun q : PhasePoint 4 ↦ Real.log (q.2 i))
      ((p.2 i)⁻¹ • proj4CLM i) p := (proj4CLM i).hasFDerivAt.log hi
  have hinv : HasFDerivAt (fun q : PhasePoint 4 ↦ (q.2 k)⁻¹)
      (-((p.2 k) ^ 2)⁻¹ • proj4CLM k) p := by
    have h1 := (hasFDerivAt_inv hk).comp p (proj4CLM k).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext
    · simp [proj4CLM]
    · simp [proj4CLM, mul_comm]
  have hmul := hlog.mul hinv
  have heq : (fun q : PhasePoint 4 ↦ Real.log (q.2 i) / q.2 k) =
      (fun q : PhasePoint 4 ↦ Real.log (q.2 i) * (q.2 k)⁻¹) := by
    ext q; exact div_eq_mul_inv _ _
  rw [heq]
  exact hmul.congr_fderiv (by
    ext
    · simp [proj4CLM]
    · simp [proj4CLM]
      field_simp [hi, hk]
      ring)

/-- Counterexample to `main.tex:850`: for $a = 2$ at $u_0 = (0, (1, 1, 2, 1)) \in
\mathrm{posOctant4}$, the printed Lagrangian fails Birkhoff's equations for `(\ref{duarte})`. -/
theorem erratum_duarte_printed_lagrangian_fails :
    let u₀ : posOctant4 := ⟨(0, ![1, 1, 2, 1]), by
      intro i; fin_cases i <;> simp⟩
    ¬ (duartePrintedLagrangian 2).BirkhoffEqAt u₀ (fun j ↦ duarteVectorField 2 j u₀) := by
  intro u₀ hbirk
  rw [AffineLagrangianMD.birkhoffEqAt_def] at hbirk
  have h0 := hbirk 0
  have hx0 : u₀.1.2 0 = 1 := rfl
  have hx1 : u₀.1.2 1 = 1 := rfl
  have hx2 : u₀.1.2 2 = 2 := rfl
  have hx3 : u₀.1.2 3 = 1 := rfl
  have hm0_t : dtPartOnMD ((duartePrintedLagrangian 2).m_coeff 0) u₀ = 0 := by
    rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duartePrintedLagrangian])
      (hasFDerivAt_const (0 : ℝ) u₀.1)]; simp
  have hm0_x (j : Fin 4) : dxPartOnMD j ((duartePrintedLagrangian 2).m_coeff 0) u₀ = 0 := by
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duartePrintedLagrangian])
      (hasFDerivAt_const (0 : ℝ) u₀.1) j]; simp
  have hm1_0 : dxPartOnMD 0 ((duartePrintedLagrangian 2).m_coeff 1) u₀ = 1 := by
    have hd := hasFDerivAt_log_div (p := u₀.1) (i := 0) (k := 1) (by simp [hx0]) (by simp [hx1])
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duartePrintedLagrangian]) hd 0]
    simp [hx0, hx1]
  have hm2_0 : dxPartOnMD 0 ((duartePrintedLagrangian 2).m_coeff 2) u₀ = 0 := by
    have hd :=
      (hasFDerivAt_log_div (p := u₀.1) (i := 3) (k := 2) (by simp [hx3]) (by simp [hx2])).neg
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duartePrintedLagrangian]; ring) hd 0]
    simp
  have hm3_0 : dxPartOnMD 0 ((duartePrintedLagrangian 2).m_coeff 3) u₀ = 1 := by
    have hd := hasFDerivAt_log_div (p := u₀.1) (i := 0) (k := 3) (by simp [hx0]) (by simp [hx3])
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duartePrintedLagrangian]) hd 0]
    simp [hx0, hx3]
  have hH_0 : dxPartOnMD 0 (duartePrintedLagrangian 2).H u₀ = -2 := by
    have hd0 := (proj4CLM 0).hasFDerivAt (x := u₀.1)
    have hd1 := (proj4CLM 1).hasFDerivAt (x := u₀.1)
    have hd2 := (proj4CLM 2).hasFDerivAt (x := u₀.1)
    have hd3 := (proj4CLM 3).hasFDerivAt (x := u₀.1)
    have hl0 := ((proj4CLM 0).hasFDerivAt (x := u₀.1)).log (by simp [proj4CLM, hx0])
    have hl1 := ((proj4CLM 1).hasFDerivAt (x := u₀.1)).log (by simp [proj4CLM, hx1])
    have hl2 := ((proj4CLM 2).hasFDerivAt (x := u₀.1)).log (by simp [proj4CLM, hx2])
    have hl3 := ((proj4CLM 3).hasFDerivAt (x := u₀.1)).log (by simp [proj4CLM, hx3])
    have hH := (((hd0.add hd1).add hd2).add hd3).sub
      ((((hl0.const_mul 3).add hl1).add hl2).add (hl3.const_mul 3))
    rw [dxPartOnMD_eq_of_hasFDerivAt
      (fun _ _ ↦ by simp [duartePrintedLagrangian, proj4CLM]; ring) hH 0]
    simp [proj4CLM, eX_m_eq, hx0, hx1, hx2, hx3]
    norm_num
  simp only [Fin.sum_univ_four, AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm0_t, hm0_x, hm1_0, hm2_0, hm3_0, hH_0, duarteVectorField, hx0, hx1, hx2, hx3,
    Fin.isValue] at h0
  norm_num at h0

private lemma duarteRepairedLagrangian_m_derivs (a : ℝ) (u : posOctant4) :
    dtPartOnMD ((duarteRepairedLagrangian a).m_coeff 0) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j ((duarteRepairedLagrangian a).m_coeff 0) u = 0) ∧
    dtPartOnMD ((duarteRepairedLagrangian a).m_coeff 1) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j ((duarteRepairedLagrangian a).m_coeff 1) u =
      ((u.1.2 0)⁻¹ * (u.1.2 1)⁻¹) * (if j = 0 then 1 else 0) +
        (-(Real.log (u.1.2 0) / (u.1.2 1) ^ 2)) * (if j = 1 then 1 else 0)) ∧
    dtPartOnMD ((duarteRepairedLagrangian a).m_coeff 2) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j ((duarteRepairedLagrangian a).m_coeff 2) u =
      -(((u.1.2 3)⁻¹ * (u.1.2 2)⁻¹) * (if j = 3 then 1 else 0) +
        (-(Real.log (u.1.2 3) / (u.1.2 2) ^ 2)) * (if j = 2 then 1 else 0))) ∧
    dtPartOnMD ((duarteRepairedLagrangian a).m_coeff 3) u = 0 ∧
    (∀ j : Fin 4, dxPartOnMD j ((duarteRepairedLagrangian a).m_coeff 3) u =
      a * (((u.1.2 0)⁻¹ * (u.1.2 3)⁻¹) * (if j = 0 then 1 else 0) +
        (-(Real.log (u.1.2 0) / (u.1.2 3) ^ 2)) * (if j = 3 then 1 else 0))) := by
  have hx0 : u.1.2 0 ≠ 0 := posCoord4_ne_zero u 0
  have hx1 : u.1.2 1 ≠ 0 := posCoord4_ne_zero u 1
  have hx2 : u.1.2 2 ≠ 0 := posCoord4_ne_zero u 2
  have hx3 : u.1.2 3 ≠ 0 := posCoord4_ne_zero u 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian])
      (hasFDerivAt_const (0 : ℝ) u.1) j]; simp
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian])
      (hasFDerivAt_log_div hx0 hx1)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian])
      (hasFDerivAt_log_div hx0 hx1) j]
    simp only [add_apply, smul_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian]; ring)
      (hasFDerivAt_log_div hx3 hx2).neg]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ by simp [duarteRepairedLagrangian]; ring)
      (hasFDerivAt_log_div hx3 hx2).neg j]
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
  · rw [dtPartOnMD_eq_of_hasFDerivAt
      (fun _ _ ↦ by simp [duarteRepairedLagrangian, mul_div_assoc])
      ((hasFDerivAt_log_div hx0 hx3).const_mul a)]; simp
  · intro j
    rw [dxPartOnMD_eq_of_hasFDerivAt
      (fun _ _ ↦ by simp [duarteRepairedLagrangian, mul_div_assoc])
      ((hasFDerivAt_log_div hx0 hx3).const_mul a) j]
    simp only [smul_apply, add_apply, smul_eq_mul, proj4CLM_eX, eq_comm]

lemma duarteRepairedLagrangian_muMat_eq_duarteA (a : ℝ) (u : posOctant4) (i j : Fin 4) :
    (duarteRepairedLagrangian a).muMat u i j = duarteA a i j u := by
  obtain ⟨_, hm0_x, _, hm1_x, _, hm2_x, _, hm3_x⟩ := duarteRepairedLagrangian_m_derivs a u
  rw [AffineLagrangianMD.muMat_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hm0_x, hm1_x, hm2_x, hm3_x, duarteA,
      Fin.isValue, mul_inv] <;>
    norm_num <;> ring

/-- Sharp repair of `main.tex:850`: for every parameter $a \in \mathbb{R}$ and every state
$u \in \mathbb{R} \times (0, \infty)^4$, Birkhoff's Euler–Lagrange equations for
`duarteRepairedLagrangian a` are equivalent to the 4D Lotka–Volterra system `(\ref{duarte})`. -/
theorem duarteRepairedLagrangian_birkhoff_iff (a : ℝ) (u : posOctant4) (v : Fin 4 → ℝ) :
    (duarteRepairedLagrangian a).BirkhoffEqAt u v ↔ v = fun j ↦ duarteVectorField a j u := by
  have hx0 : u.1.2 0 ≠ 0 := posCoord4_ne_zero u 0
  have hx1 : u.1.2 1 ≠ 0 := posCoord4_ne_zero u 1
  have hx2 : u.1.2 2 ≠ 0 := posCoord4_ne_zero u 2
  have hx3 : u.1.2 3 ≠ 0 := posCoord4_ne_zero u 3
  obtain ⟨hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x⟩ :=
    duarteRepairedLagrangian_m_derivs a u
  have hH_x (j : Fin 4) : dxPartOnMD j (duarteRepairedLagrangian a).H u =
      ((if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) +
        (if j = 2 then 1 else 0) + (if j = 3 then 1 else 0)) -
      ((1 + a) * ((u.1.2 0)⁻¹ * (if j = 0 then 1 else 0)) +
        ((u.1.2 1)⁻¹ * (if j = 1 then 1 else 0)) +
        ((u.1.2 2)⁻¹ * (if j = 2 then 1 else 0)) +
        (1 + a) * ((u.1.2 3)⁻¹ * (if j = 3 then 1 else 0))) := by
    have hd0 := (proj4CLM 0).hasFDerivAt (x := u.1)
    have hd1 := (proj4CLM 1).hasFDerivAt (x := u.1)
    have hd2 := (proj4CLM 2).hasFDerivAt (x := u.1)
    have hd3 := (proj4CLM 3).hasFDerivAt (x := u.1)
    have hl0 := ((proj4CLM 0).hasFDerivAt (x := u.1)).log hx0
    have hl1 := ((proj4CLM 1).hasFDerivAt (x := u.1)).log hx1
    have hl2 := ((proj4CLM 2).hasFDerivAt (x := u.1)).log hx2
    have hl3 := ((proj4CLM 3).hasFDerivAt (x := u.1)).log hx3
    have hH := (((hd0.add hd1).add hd2).add hd3).sub
      ((((hl0.const_mul (1 + a)).add hl1).add hl2).add (hl3.const_mul (1 + a)))
    rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hH j]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj4CLM_eX, eq_comm]
    dsimp [proj4CLM]
  rw [AffineLagrangianMD.birkhoffEqAt_def, forall_fin4]
  simp only [Fin.sum_univ_four, AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm0_t, hm0_x, hm1_t, hm1_x, hm2_t, hm2_x, hm3_t, hm3_x, hH_x, Fin.isValue]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hv0 : v 0 = u.1.2 0 * (-1 + u.1.2 1) := by
      field_simp [hx0, hx1] at h1 ⊢; linarith
    have hv3 : v 3 = u.1.2 3 * (1 - u.1.2 2) := by
      field_simp [hx2, hx3] at h2 ⊢; linarith
    have hv1 : v 1 = u.1.2 1 * (1 - u.1.2 0 + a * u.1.2 2) := by
      rw [hv3] at h0; field_simp [hx0, hx1, hx2, hx3] at h0 ⊢; linarith
    have hv2 : v 2 = u.1.2 2 * (-1 - a * u.1.2 1 + u.1.2 3) := by
      rw [hv0] at h3; field_simp [hx0, hx1, hx2, hx3] at h3 ⊢; linarith
    ext j; fin_cases j <;> simp [duarteVectorField, hv0, hv1, hv2, hv3]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [duarteVectorField, Fin.isValue]; field_simp [hx0, hx1, hx2, hx3]; ring
    · simp only [duarteVectorField, Fin.isValue]; field_simp [hx0, hx1]; ring
    · simp only [duarteVectorField, Fin.isValue]; field_simp [hx2, hx3]
    · simp only [duarteVectorField, Fin.isValue]; field_simp [hx0, hx1, hx2, hx3]; ring

/-- Spatial closedness `ClosedSpatialTwoForm posOctant4 (duarteA a)` for the 4D Lotka–Volterra
invariant 2-form (`main.tex:845`). -/
theorem duarteA_closedSpatialTwoForm (a : ℝ) :
    ClosedSpatialTwoForm posOctant4 (duarteA a) := by
  have hdet : ∀ u : posOctant4, (Matrix.of ((duarteRepairedLagrangian a).muMat u)).det ≠ 0 := by
    intro u
    have hm : Matrix.of ((duarteRepairedLagrangian a).muMat u) =
        Matrix.of (fun i j ↦ duarteA a i j u) := by
      ext i j; exact duarteRepairedLagrangian_muMat_eq_duarteA a u i j
    rw [hm]
    exact duarteA_det_ne_zero a u
  have hsol : ∀ u : posOctant4,
      (duarteRepairedLagrangian a).BirkhoffEqAt u (fun j ↦ duarteVectorField a j u) :=
    fun u ↦ (duarteRepairedLagrangian_birkhoff_iff a u _).mpr rfl
  obtain ⟨_, _, _, _, _, _, hclosed, _⟩ :=
    exists_invariantTwoForm_of_affineLagrangianMD (duarteRepairedLagrangian a) hdet
      (duarteVectorField a) (duarteVectorField_smooth a) hsol
  have heq : (fun i j u ↦ (duarteRepairedLagrangian a).muMat u i j) = duarteA a := by
    funext i j u; exact duarteRepairedLagrangian_muMat_eq_duarteA a u i j
  rw [heq] at hclosed
  exact hclosed

/-- `duarteA a` solves the invariant 2-form PDE system `(\ref{theA})` for the 4D Lotka–Volterra
vector field `duarteVectorField a` (`main.tex:845`), giving an unconditional non-degenerate
witness for `ClosedSpatialTwoForm`, `InvariantTwoFormPDE`, and the Section 6 inverse-problem
theorem on `posOctant4`. -/
theorem duarteA_invariantTwoFormPDE (a : ℝ) :
    InvariantTwoFormPDE posOctant4 (duarteVectorField a) (duarteA a) := by
  have hdet : ∀ u : posOctant4, (Matrix.of ((duarteRepairedLagrangian a).muMat u)).det ≠ 0 := by
    intro u
    have hm : Matrix.of ((duarteRepairedLagrangian a).muMat u) =
        Matrix.of (fun i j ↦ duarteA a i j u) := by
      ext i j; exact duarteRepairedLagrangian_muMat_eq_duarteA a u i j
    rw [hm]
    exact duarteA_det_ne_zero a u
  have hsol : ∀ u : posOctant4,
      (duarteRepairedLagrangian a).BirkhoffEqAt u (fun j ↦ duarteVectorField a j u) :=
    fun u ↦ (duarteRepairedLagrangian_birkhoff_iff a u _).mpr rfl
  obtain ⟨_, _, _, _, _, _, _, hpde⟩ :=
    exists_invariantTwoForm_of_affineLagrangianMD (duarteRepairedLagrangian a) hdet
      (duarteVectorField a) (duarteVectorField_smooth a) hsol
  have heq : (fun i j u ↦ (duarteRepairedLagrangian a).muMat u i j) = duarteA a := by
    funext i j u; exact duarteRepairedLagrangian_muMat_eq_duarteA a u i j
  rw [heq] at hpde
  exact hpde

end Papers.arxiv_2211_14264
