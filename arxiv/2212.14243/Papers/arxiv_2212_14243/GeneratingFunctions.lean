module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2212_14243.SymplecticCanonical

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Generating Functions for Canonical Transformations

Formalization (under standard Lean axioms) of the second half of Appendix A (lines 1421–1670)
of Niccolò Pilloni and Claudio Saccon, *"On an analytical method for the satellite problem
revisited"*, `arXiv:2212.14243v1` (`Satellite_revisited.tex`).

## Main declarations

- **Appendix A — Generating Functions & Local Existence**:
  Definition A.5 (`IsGeneratingFunctionOn`), local and global sufficiency
  (`isSymplecticCLM_of_generatingFunction`, `isCanonicalTransform_of_generatingFunctionOn_univ`),
  Theorem A.6 (`exists_generatingFunction`), and the nonlinear
  symplectic shear witness `nonlinearShear` on `PhaseSpace 1`
  (`nonlinearShear_isCanonicalTransform`, `nonlinearShear_det_ne_zero`,
  `nonlinearShear_isGeneratingFunctionOn`, `nonlinearShear_exists_generatingFunction`).

## Formalization Notes (`arXiv:2212.14243v1`)

- Line 1602 (proof of Theorem A.6) prints $(\partial\Phi_1/\partial p)^t(\partial\Phi_2/\partial q)$
  instead of $(\partial\Phi_1/\partial p)^t(\partial\Phi_2/\partial p)$.
-/

namespace Papers.arxiv_2212_14243

open Filter Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace Gradient

@[expose] public section

section GeneratingFunctions

variable {N : ℕ}

/-- Local generating function: `S : PhaseSpace N → ℝ` is a generating
function for `Φ : PhaseSpace N → PhaseSpace N` on `W` and `W₁` if `S` is `C^∞` on `W` and for
all `(P, q) ∈ W` and `(p, Q) ∈ W₁`, `Φ (p, q) = (P, Q)` iff `p = ∇_q S(P, q)` and
`Q = ∇_P S(P, q)`. -/
def IsGeneratingFunctionOn (S : PhaseSpace N → ℝ) (Φ : PhaseSpace N → PhaseSpace N)
    (W W₁ : Set (PhaseSpace N)) : Prop :=
  ContDiffOn ℝ ∞ S W ∧
    ∀ P q p Q : EuclideanSpace ℝ (Fin N), (P, q) ∈ W → (p, Q) ∈ W₁ →
      (Φ (p, q) = (P, Q) ↔ p = partialGradQ S (P, q) ∧ Q = partialGradP S (P, q))

/-- Definitional equation for `IsGeneratingFunctionOn`. -/
theorem isGeneratingFunctionOn_def (S : PhaseSpace N → ℝ) (Φ : PhaseSpace N → PhaseSpace N)
    (W W₁ : Set (PhaseSpace N)) :
    IsGeneratingFunctionOn S Φ W W₁ =
      (ContDiffOn ℝ ∞ S W ∧
        ∀ P q p Q : EuclideanSpace ℝ (Fin N), (P, q) ∈ W → (p, Q) ∈ W₁ →
          (Φ (p, q) = (P, Q) ↔ p = partialGradQ S (P, q) ∧ Q = partialGradP S (P, q))) := rfl

@[simp, grind =]
theorem isGeneratingFunctionOn_iff {S : PhaseSpace N → ℝ} {Φ : PhaseSpace N → PhaseSpace N}
    {W W₁ : Set (PhaseSpace N)} :
    IsGeneratingFunctionOn S Φ W W₁ ↔
      ContDiffOn ℝ ∞ S W ∧
        ∀ P q p Q : EuclideanSpace ℝ (Fin N), (P, q) ∈ W → (p, Q) ∈ W₁ →
          (Φ (p, q) = (P, Q) ↔ p = partialGradQ S (P, q) ∧ Q = partialGradP S (P, q)) := Iff.rfl

/-- Local sufficiency of a generating function: if `Φ` is `C¹` at `(p₀, q₀)`, `S`
is `C²` near `(Φ₁(p₀, q₀), q₀)`, and locally around `(p₀, q₀)` the generating equations
`p = ∇_q S(Φ₁(p, q), q)` and `Φ₂(p, q) = ∇_P S(Φ₁(p, q), q)` hold, then `DΦ(p₀, q₀)` is
symplectic. -/
theorem isSymplecticCLM_of_generatingFunction {S : PhaseSpace N → ℝ}
    {Φ : PhaseSpace N → PhaseSpace N} {p₀ q₀ : EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffAt ℝ 1 Φ (p₀, q₀))
    (hS : ContDiffAt ℝ 2 S ((Φ (p₀, q₀)).1, q₀))
    (hgen₁ : ∀ᶠ v in 𝓝 (p₀, q₀), v.1 = partialGradQ S ((Φ v).1, v.2))
    (hgen₂ : ∀ᶠ v in 𝓝 (p₀, q₀), (Φ v).2 = partialGradP S ((Φ v).1, v.2)) :
    IsSymplecticCLM (fderiv ℝ Φ (p₀, q₀)) := by
  let P₀ := (Φ (p₀, q₀)).1
  have hΦ_diff : DifferentiableAt ℝ Φ (p₀, q₀) := hΦ.differentiableAt one_ne_zero
  have hS_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ S) (P₀, q₀) :=
    (hS.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hS_symm : IsSymmSndFDerivAt ℝ S (P₀, q₀) := hS.isSymmSndFDerivAt (by simp)
  let g : PhaseSpace N → PhaseSpace N := fun x ↦ (partialGradQ S x, partialGradP S x)
  have hg_hasFDeriv : ∀ᶠ x in 𝓝 (P₀, q₀), DifferentiableAt ℝ S x := by
    obtain ⟨u, hu, hSu⟩ := hS.contDiffOn (m := 2) le_rfl (by simp)
    rcases _root_.mem_nhds_iff.1 hu with ⟨o, ho_sub, ho_open, ho_mem⟩
    filter_upwards [ho_open.mem_nhds ho_mem] with x hx
    exact ((hSu.mono ho_sub).differentiableOn two_ne_zero x hx).differentiableAt
      (ho_open.mem_nhds hx)
  let toE := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Lr : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    toE.comp ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) (PhaseSpace N) ℝ).flip
      (ContinuousLinearMap.inr ℝ _ _))
  let Ll : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    toE.comp ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) (PhaseSpace N) ℝ).flip
      (ContinuousLinearMap.inl ℝ _ _))
  let g0 : PhaseSpace N → PhaseSpace N := fun x ↦ (Lr (fderiv ℝ S x), Ll (fderiv ℝ S x))
  have hg_eq : g =ᶠ[𝓝 (P₀, q₀)] g0 := by
    filter_upwards [hg_hasFDeriv] with x hx
    have hr : (fderiv ℝ S x).comp (ContinuousLinearMap.inr ℝ _ _) =
        fderiv ℝ (fun q ↦ S (x.1, q)) x.2 :=
      (hx.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv.symm
    have hl : (fderiv ℝ S x).comp (ContinuousLinearMap.inl ℝ _ _) =
        fderiv ℝ (fun p ↦ S (p, x.2)) x.1 :=
      (hx.hasFDerivAt.comp x.1 (hasFDerivAt_prodMk_left x.1 x.2)).fderiv.symm
    refine Prod.ext ?_ ?_
    · change partialGradQ S x = Lr (fderiv ℝ S x)
      simp only [Lr, toE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]; rw [hr]; rfl
    · change partialGradP S x = Ll (fderiv ℝ S x)
      simp only [Ll, toE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]; rw [hl]; rfl
  have hg0_deriv : HasFDerivAt g0 ((Lr.prod Ll).comp (fderiv ℝ (fderiv ℝ S) (P₀, q₀))) (P₀, q₀) :=
    (Lr.prod Ll).hasFDerivAt.comp (P₀, q₀) hS_fderiv_diff.hasFDerivAt
  have hg_diff : DifferentiableAt ℝ g (P₀, q₀) :=
    hg0_deriv.differentiableAt.congr_of_eventuallyEq hg_eq
  have hg_fderiv_symm (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin N)) :
      ⟪(fderiv ℝ g (P₀, q₀) (x₁, x₂)).1, y₁⟫_ℝ + ⟪(fderiv ℝ g (P₀, q₀) (x₁, x₂)).2, y₂⟫_ℝ =
      fderiv ℝ (fderiv ℝ S) (P₀, q₀) (x₁, x₂) (y₂, y₁) := by
    rw [hg_eq.fderiv_eq, hg0_deriv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Lr, Ll, toE,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm _, y₁⟫_ℝ +
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm _, y₂⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, ← map_add]
    congr 1; ext <;> simp
  let lhsMap : PhaseSpace N → PhaseSpace N := fun v ↦ (v.1, (Φ v).2)
  let midMap : PhaseSpace N → PhaseSpace N := fun v ↦ ((Φ v).1, v.2)
  have hmid_diff : DifferentiableAt ℝ midMap (p₀, q₀) :=
    (differentiableAt_fst.comp (p₀, q₀) hΦ_diff).prodMk differentiableAt_snd
  have h_ev : lhsMap =ᶠ[𝓝 (p₀, q₀)] g ∘ midMap := by
    filter_upwards [hgen₁, hgen₂] with v hv1 hv2; exact Prod.ext hv1 hv2
  have hderiv_eq : fderiv ℝ lhsMap (p₀, q₀) =
      (fderiv ℝ g (P₀, q₀)).comp (fderiv ℝ midMap (p₀, q₀)) := by
    rw [h_ev.fderiv_eq]; exact (hg_diff.hasFDerivAt.comp (p₀, q₀) hmid_diff.hasFDerivAt).fderiv
  set P_p := (ContinuousLinearMap.fst ℝ _ _).comp ((fderiv ℝ Φ (p₀, q₀)).comp (.inl ℝ _ _))
  set P_q := (ContinuousLinearMap.fst ℝ _ _).comp ((fderiv ℝ Φ (p₀, q₀)).comp (.inr ℝ _ _))
  set Q_p := (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ Φ (p₀, q₀)).comp (.inl ℝ _ _))
  set Q_q := (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ Φ (p₀, q₀)).comp (.inr ℝ _ _))
  have hlhs_fderiv : fderiv ℝ lhsMap (p₀, q₀) =
      (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).comp
        (fderiv ℝ Φ (p₀, q₀))) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp (p₀, q₀) hΦ_diff.hasFDerivAt)).fderiv
  have hmid_fderiv : fderiv ℝ midMap (p₀, q₀) =
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Φ (p₀, q₀))).prod
        (ContinuousLinearMap.snd ℝ _ _) :=
    ((hasFDerivAt_fst.comp (p₀, q₀) hΦ_diff.hasFDerivAt).prodMk hasFDerivAt_snd).fderiv
  have hgp (u : EuclideanSpace ℝ (Fin N)) : fderiv ℝ g (P₀, q₀) (P_p u, 0) = (u, Q_p u) := by
    have h := congrArg (fun (T : PhaseSpace N →L[ℝ] PhaseSpace N) ↦ T (u, 0)) hderiv_eq
    change fderiv ℝ lhsMap (p₀, q₀) (u, 0) = fderiv ℝ g (P₀, q₀) (fderiv ℝ midMap (p₀, q₀) (u, 0))
      at h
    rw [hlhs_fderiv, hmid_fderiv] at h; simpa [P_p, Q_p] using h.symm
  have hgq (v : EuclideanSpace ℝ (Fin N)) : fderiv ℝ g (P₀, q₀) (P_q v, v) = (0, Q_q v) := by
    have h := congrArg (fun (T : PhaseSpace N →L[ℝ] PhaseSpace N) ↦ T (0, v)) hderiv_eq
    change fderiv ℝ lhsMap (p₀, q₀) (0, v) = fderiv ℝ g (P₀, q₀) (fderiv ℝ midMap (p₀, q₀) (0, v))
      at h
    rw [hlhs_fderiv, hmid_fderiv] at h; simpa [P_q, Q_q] using h.symm
  have hrecip (a b : PhaseSpace N) :
      ⟪(fderiv ℝ g (P₀, q₀) a).1, b.2⟫_ℝ + ⟪(fderiv ℝ g (P₀, q₀) a).2, b.1⟫_ℝ =
      ⟪(fderiv ℝ g (P₀, q₀) b).1, a.2⟫_ℝ + ⟪(fderiv ℝ g (P₀, q₀) b).2, a.1⟫_ℝ := by
    rw [hg_fderiv_symm a.1 a.2 b.2 b.1, hg_fderiv_symm b.1 b.2 a.2 a.1]
    exact hS_symm.eq (a.1, a.2) (b.1, b.2)
  have hcol1 : P_p.adjoint ∘L Q_p = Q_p.adjoint ∘L P_p :=
    ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
      have hr := hrecip (P_p u, 0) (P_p v, 0); rw [hgp u, hgp v] at hr
      simp only [inner_zero_right, zero_add] at hr
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [hr, real_inner_comm]
  have hcol2 : P_q.adjoint ∘L Q_q = Q_q.adjoint ∘L P_q :=
    ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
      have hr := hrecip (P_q u, u) (P_q v, v); rw [hgq u, hgq v] at hr
      simp only [inner_zero_left, zero_add] at hr
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [hr, real_inner_comm]
  have hcol3 : P_p.adjoint ∘L Q_q - Q_p.adjoint ∘L P_q = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
      have hr := hrecip (P_p v, 0) (P_q u, u); rw [hgp v, hgq u] at hr
      simp only [inner_zero_right, zero_add] at hr
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      linarith [real_inner_comm v u, real_inner_comm (Q_p v) (P_q u)]
  rw [isSymplecticCLM_iff, phaseMatrix_fromBlocks, fromBlocks_mem_symplecticGroup_iff_cols]
  refine ⟨?_, ?_, ?_⟩
  · simpa [euclideanCLMMatrix_comp, euclideanCLMMatrix_adjoint] using
      congrArg euclideanCLMMatrix hcol1
  · simpa [euclideanCLMMatrix_comp, euclideanCLMMatrix_adjoint] using
      congrArg euclideanCLMMatrix hcol2
  · simpa [euclideanCLMMatrix_sub, euclideanCLMMatrix_comp, euclideanCLMMatrix_adjoint,
      euclideanCLMMatrix_id] using congrArg euclideanCLMMatrix hcol3

/-- Global sufficiency of a generating function: if `Φ : PhaseSpace N ≃ PhaseSpace N` is a `C^∞`
diffeomorphism admitting a global generating function `S` on `Set.univ`, then `Φ` is a canonical
transformation. -/
theorem isCanonicalTransform_of_generatingFunctionOn_univ {S : PhaseSpace N → ℝ}
    (Φ : PhaseSpace N ≃ PhaseSpace N)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm)
    (hS : IsGeneratingFunctionOn S Φ Set.univ Set.univ) :
    IsCanonicalTransform Φ := by
  refine isCanonicalTransform_of_isSymplecticCLM Φ hΦ hΦinv fun ⟨p₀, q₀⟩ ↦ ?_
  obtain ⟨hS_cd, hS_iff⟩ := hS
  have hgen : ∀ w : PhaseSpace N,
      w.1 = partialGradQ S ((Φ w).1, w.2) ∧ (Φ w).2 = partialGradP S ((Φ w).1, w.2) := fun w ↦
    (hS_iff (Φ w).1 w.2 w.1 (Φ w).2 trivial trivial).mp rfl
  exact isSymplecticCLM_of_generatingFunction
    (hΦ.contDiffAt.of_le (by simp))
    ((hS_cd.contDiffAt Filter.univ_mem).of_le (by simp))
    (Filter.Eventually.of_forall fun w ↦ (hgen w).1)
    (Filter.Eventually.of_forall fun w ↦ (hgen w).2)

private lemma phaseMatrix_symmetric_of_implicit_blocks {N : ℕ}
    {A B C D Ψ11 Ψ12 Ψ21 Ψ22 : Matrix (Fin N) (Fin N) ℝ}
    (hsymp : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin N) ℝ)
    (h11 : A * Ψ21 = 1) (h12 : A * Ψ22 + B = 0)
    (h21 : C * Ψ21 = Ψ11) (h22 : C * Ψ22 + D = Ψ12) :
    Ψ11ᵀ = Ψ11 ∧ Ψ22ᵀ = Ψ22 ∧ Ψ12ᵀ = Ψ21 := by
  obtain ⟨hAB, -, hADBC⟩ := (fromBlocks_mem_symplecticGroup_iff_rows A B C D).mp hsymp
  obtain ⟨hAC, -, -⟩ := (fromBlocks_mem_symplecticGroup_iff_cols A B C D).mp hsymp
  have hΨ21A : Ψ21 * A = 1 := mul_eq_one_comm.mp h11
  have hA_T_Ψ21_T : Ψ21ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, h11, Matrix.transpose_one]
  have hΨ21_T_A_T : Aᵀ * Ψ21ᵀ = 1 := mul_eq_one_comm.mp hA_T_Ψ21_T
  have hΨ11_symm : Ψ11ᵀ = Ψ11 := by
    have hstep : Ψ11 = Ψ21ᵀ * (Aᵀ * C) * Ψ21 := by
      calc Ψ11 = (Ψ21ᵀ * Aᵀ) * (C * Ψ21) := by rw [hA_T_Ψ21_T, one_mul, h21]
        _ = Ψ21ᵀ * (Aᵀ * C) * Ψ21 := by simp only [Matrix.mul_assoc]
    calc Ψ11ᵀ = (Ψ21ᵀ * (Aᵀ * C) * Ψ21)ᵀ := by rw [← hstep]
      _ = Ψ21ᵀ * (Cᵀ * A) * Ψ21 := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Ψ21ᵀ * (Aᵀ * C) * Ψ21 := by rw [← hAC]
      _ = Ψ11 := hstep.symm
  have hΨ22_eq : Ψ22 = -Ψ21 * B := by
    calc Ψ22 = Ψ21 * (A * Ψ22) := by rw [← Matrix.mul_assoc, hΨ21A, one_mul]
      _ = -Ψ21 * B := by rw [eq_neg_of_add_eq_zero_left h12, Matrix.mul_neg, Matrix.neg_mul]
  have hΨ22_symm : Ψ22ᵀ = Ψ22 := by
    calc Ψ22ᵀ = -(Bᵀ * Ψ21ᵀ) := by
          rw [hΨ22_eq, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul]
      _ = -(Ψ21 * (A * Bᵀ) * Ψ21ᵀ) := by rw [← Matrix.mul_assoc, hΨ21A, one_mul]
      _ = -(Ψ21 * B * (Aᵀ * Ψ21ᵀ)) := by rw [hAB]; simp only [Matrix.mul_assoc]
      _ = Ψ22 := by rw [hΨ21_T_A_T, Matrix.mul_one, ← Matrix.neg_mul, hΨ22_eq]
  have hΨ12_eq : Ψ12 = Ψ21ᵀ := by
    have hDAt : D * Aᵀ - C * Bᵀ = 1 := by
      simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose hADBC
    calc Ψ12 = C * (-Ψ21 * B)ᵀ + D * (Aᵀ * Ψ21ᵀ) := by
          rw [← h22, ← hΨ22_symm, hΨ22_eq, hΨ21_T_A_T, Matrix.mul_one]
      _ = C * (-(Bᵀ * Ψ21ᵀ)) + D * (Aᵀ * Ψ21ᵀ) := by
          rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul]
      _ = (D * Aᵀ - C * Bᵀ) * Ψ21ᵀ := by
          rw [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
            sub_eq_add_neg, add_comm]
      _ = Ψ21ᵀ := by rw [hDAt, one_mul]
  exact ⟨hΨ11_symm, hΨ22_symm, by rw [hΨ12_eq, Matrix.transpose_transpose]⟩

private lemma contDiffOn_infty_primitive {N : ℕ} {W : Set (PhaseSpace N)}
    (hWopen : IsOpen W) {Ψ : PhaseSpace N → PhaseSpace N}
    (hΨ : ContDiffOn ℝ ∞ Ψ W) {S : PhaseSpace N → ℝ}
    (hS : ∀ x ∈ W, HasFDerivAt S ((innerSL ℝ (Ψ x).1).coprod (innerSL ℝ (Ψ x).2)) x) :
    ContDiffOn ℝ ∞ S W := by
  let pairDual : PhaseSpace N →L[ℝ] (PhaseSpace N →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (PhaseSpace N) (EuclideanSpace ℝ (Fin N)) ℝ).flip
      (ContinuousLinearMap.fst ℝ _ _)).comp ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ _ _)) +
    ((ContinuousLinearMap.compL ℝ (PhaseSpace N) (EuclideanSpace ℝ (Fin N)) ℝ).flip
      (ContinuousLinearMap.snd ℝ _ _)).comp ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hWopen]
  refine ⟨fun x hx ↦ (hS x hx).differentiableAt.differentiableWithinAt, ?_⟩
  refine (pairDual.contDiff.comp_contDiffOn hΨ).congr fun x hx ↦ ?_
  rw [(hS x hx).fderiv]
  exact ContinuousLinearMap.ext fun ⟨u1, u2⟩ ↦ by simp [pairDual]

private lemma isInvertible_fderiv_G_inr {N : ℕ} {Φ : PhaseSpace N → PhaseSpace N}
    (hΦ : ContDiff ℝ ∞ Φ) (p q P Q : EuclideanSpace ℝ (Fin N))
    (hdet : Matrix.det (partialJacobianP (Prod.fst ∘ Φ) (p, q)) ≠ 0) :
    (fderiv ℝ (fun u : PhaseSpace N × PhaseSpace N ↦ (u.1.1, u.2.1) - Φ (u.2.2, u.1.2))
      ((P, q), (Q, p)) ∘L ContinuousLinearMap.inr ℝ (PhaseSpace N)
        (PhaseSpace N)).IsInvertible := by
  let G : PhaseSpace N × PhaseSpace N → PhaseSpace N :=
    fun u ↦ (u.1.1, u.2.1) - Φ (u.2.2, u.1.2)
  let u₀ : PhaseSpace N × PhaseSpace N := ((P, q), (Q, p))
  have hG_cd : ContDiff ℝ ∞ G :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).sub
      (hΦ.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))
  have hΦ_diff₀ : DifferentiableAt ℝ Φ (p, q) := (hΦ.differentiable (by simp)).differentiableAt
  let A_clm := (ContinuousLinearMap.fst ℝ _ _).comp ((fderiv ℝ Φ (p, q)).comp (.inl ℝ _ _))
  let C_clm := (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ Φ (p, q)).comp (.inl ℝ _ _))
  let fwd : PhaseSpace N →L[ℝ] PhaseSpace N :=
    (-(A_clm.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) _))).prod
      (ContinuousLinearMap.fst ℝ _ _ - C_clm.comp (ContinuousLinearMap.snd ℝ _ _))
  have hG_inr_eq :
      fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (PhaseSpace N) (PhaseSpace N) = fwd := by
    have hG_diff₀ : DifferentiableAt ℝ G u₀ := (hG_cd.differentiable (by simp)).differentiableAt
    have hlin2 : HasFDerivAt (fun y : PhaseSpace N ↦ (y.2, q))
        ((ContinuousLinearMap.snd ℝ _ _).prod
          (0 : PhaseSpace N →L[ℝ] EuclideanSpace ℝ (Fin N))) u₀.2 :=
      hasFDerivAt_snd.prodMk (hasFDerivAt_const q u₀.2)
    have hsub : HasFDerivAt (fun y : PhaseSpace N ↦ G (u₀.1, y)) _ u₀.2 :=
      ((hasFDerivAt_const P u₀.2).prodMk hasFDerivAt_fst).sub
        (hΦ_diff₀.hasFDerivAt.comp u₀.2 hlin2)
    rw [(hG_diff₀.hasFDerivAt.comp u₀.2 (hasFDerivAt_prodMk_right u₀.1 u₀.2)).unique hsub]
    refine ContinuousLinearMap.ext fun ⟨δQ, δp⟩ ↦ Prod.ext ?_ ?_
    · change 0 - (fderiv ℝ Φ (p, q) (δp, 0)).1 = -(A_clm δp); simp [A_clm]
    · change δQ - (fderiv ℝ Φ (p, q) (δp, 0)).2 = δQ - C_clm δp; simp [C_clm]
  have hA_unit : IsUnit (euclideanCLMMatrix A_clm).det := by
    have hA_mat : euclideanCLMMatrix A_clm = partialJacobianP (Prod.fst ∘ Φ) (p, q) := by
      have hfst := (hasFDerivAt_fst.comp (p, q) hΦ_diff₀.hasFDerivAt).fderiv.symm
      rw [partialJacobianP_def, jacobianMatrix_def,
        ← fderiv_comp_inl_eq (Prod.fst ∘ Φ) (p, q) (differentiableAt_fst.comp _ hΦ_diff₀),
        ← hfst]; rfl
    rw [hA_mat]; exact isUnit_iff_ne_zero.mpr hdet
  let A_inv_clm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin (euclideanCLMMatrix A_clm)⁻¹).toContinuousLinearMap
  have hA_right : ∀ x, A_clm (A_inv_clm x) = x := fun x ↦ WithLp.ofLp_injective 2 <| by
    rw [euclideanCLMMatrix_ofLp_apply, euclideanCLMMatrix_ofLp_apply, Matrix.mulVec_mulVec,
      euclideanCLMMatrix_toEuclideanLin, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
  have hA_left : ∀ x, A_inv_clm (A_clm x) = x := fun x ↦ WithLp.ofLp_injective 2 <| by
    rw [euclideanCLMMatrix_ofLp_apply, euclideanCLMMatrix_ofLp_apply, Matrix.mulVec_mulVec,
      euclideanCLMMatrix_toEuclideanLin, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
  let bwd : PhaseSpace N →L[ℝ] PhaseSpace N :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) -
      C_clm.comp (A_inv_clm.comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (-(A_inv_clm.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)))))
  rw [hG_inr_eq]
  refine ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd ?_ ?_, rfl⟩
  · intro ⟨δQ, δp⟩
    refine Prod.ext ?_ ?_
    · change δQ - C_clm δp - C_clm (A_inv_clm (-(A_clm δp))) = δQ
      rw [map_neg, hA_left, map_neg, sub_neg_eq_add, sub_add_cancel]
    · change -(A_inv_clm (-(A_clm δp))) = δp; rw [map_neg, hA_left, neg_neg]
  · intro ⟨δP, δQ⟩
    refine Prod.ext ?_ ?_
    · change -(A_clm (-(A_inv_clm δP))) = δP; rw [map_neg, hA_right, neg_neg]
    · change δQ - C_clm (A_inv_clm δP) - C_clm (-(A_inv_clm δP)) = δQ
      rw [map_neg, sub_neg_eq_add, sub_add_cancel]

private lemma continuous_det_partialJacobianP {N : ℕ} {Φ : PhaseSpace N → PhaseSpace N}
    (hΦ : ContDiff ℝ ∞ Φ) :
    Continuous (fun v : PhaseSpace N ↦ Matrix.det (partialJacobianP (Prod.fst ∘ Φ) v)) := by
  have hmat : Continuous (fun v : PhaseSpace N ↦ partialJacobianP (Prod.fst ∘ Φ) v) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : (fun v : PhaseSpace N ↦ partialJacobianP (Prod.fst ∘ Φ) v i j) =
        fun v ↦ (fderiv ℝ Φ v (EuclideanSpace.basisFun (Fin N) ℝ j, 0)).1.ofLp i := by
      ext v
      have hΦ_diff : DifferentiableAt ℝ Φ v := (hΦ.differentiable (by simp)).differentiableAt
      have hfst := (hasFDerivAt_fst.comp v hΦ_diff.hasFDerivAt).fderiv.symm
      rw [partialJacobianP_def, jacobianMatrix_def,
        ← fderiv_comp_inl_eq (Prod.fst ∘ Φ) v (differentiableAt_fst.comp v hΦ_diff), ← hfst]
      simp [euclideanCLMMatrix_def, LinearMap.toMatrix_apply]
    rw [hentry]
    exact (EuclideanSpace.proj i).continuous.comp
      (continuous_fst.comp ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const))
  exact hmat.matrix_det

/-- Local existence of a generating function: if `Φ` is a `C^∞`
diffeomorphism on `PhaseSpace N` with everywhere symplectic Jacobian matrix and
`det (∂Φ₁/∂p (p₀, q₀)) ≠ 0`, then around `(P₀, q₀)` and `(p₀, Q₀)` (where `(P₀, Q₀) = Φ (p₀, q₀)`)
there exists a local generating function `S` for `Φ`. -/
theorem exists_generatingFunction (Φ : PhaseSpace N ≃ PhaseSpace N)
    (hΦ : ContDiff ℝ ∞ Φ)
    (hsymp : ∀ v : PhaseSpace N, IsSymplecticCLM (fderiv ℝ Φ v))
    (p₀ q₀ : EuclideanSpace ℝ (Fin N))
    (hdet : Matrix.det (partialJacobianP (Prod.fst ∘ Φ) (p₀, q₀)) ≠ 0) :
    let P₀ := (Φ (p₀, q₀)).1
    let Q₀ := (Φ (p₀, q₀)).2
    ∃ (W W₁ : Set (PhaseSpace N)) (S : PhaseSpace N → ℝ),
      IsOpen W ∧ IsOpen W₁ ∧ (P₀, q₀) ∈ W ∧ (p₀, Q₀) ∈ W₁ ∧
        IsGeneratingFunctionOn S Φ W W₁ := by
  dsimp only
  let P₀ := (Φ (p₀, q₀)).1
  let Q₀ := (Φ (p₀, q₀)).2
  let G : PhaseSpace N × PhaseSpace N → PhaseSpace N :=
    fun u ↦ (u.1.1, u.2.1) - Φ (u.2.2, u.1.2)
  let u₀ : PhaseSpace N × PhaseSpace N := ((P₀, q₀), (Q₀, p₀))
  have hG_u₀ : G u₀ = 0 := by simp [G, u₀, P₀, Q₀]
  have hG_cd : ContDiff ℝ ∞ G :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).sub
      (hΦ.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))
  have h_inv_inr :
      (fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (PhaseSpace N) (PhaseSpace N)).IsInvertible :=
    isInvertible_fderiv_G_inr hΦ p₀ q₀ P₀ Q₀ hdet
  have hG_cdAt : ContDiffAt ℝ ∞ G u₀ := hG_cd.contDiffAt
  have hinf_ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Ψ : PhaseSpace N → PhaseSpace N := hG_cdAt.implicitFunction hinf_ne h_inv_inr
  have hΨ_ev_eq : ∀ᶠ x in 𝓝 (P₀, q₀), G (x, Ψ x) = 0 := by
    simpa [u₀, hG_u₀] using hG_cdAt.eventually_apply_implicitFunction hinf_ne h_inv_inr
  have hΨ_ev_iff : ∀ᶠ u in 𝓝 u₀, G u = 0 ↔ Ψ u.1 = u.2 := by
    simpa [u₀, hG_u₀] using hG_cdAt.eventually_apply_eq_iff_implicitFunction hinf_ne h_inv_inr
  have hΨ_self : Ψ (P₀, q₀) = (Q₀, p₀) := hG_cdAt.implicitFunction_apply_self hinf_ne h_inv_inr
  obtain ⟨s_cd, hs_cd_nhds, hΨ_cd1_s⟩ :=
    (hG_cdAt.contDiffAt_implicitFunction hinf_ne h_inv_inr).contDiffOn (m := 1) (by simp) (by simp)
  have hdet_nhds : ∀ᶠ x in 𝓝 (P₀, q₀),
      Matrix.det (partialJacobianP (Prod.fst ∘ Φ) ((Ψ x).2, x.2)) ≠ 0 := by
    have hΨ_contAt : ContinuousAt (fun x : PhaseSpace N ↦ ((Ψ x).2, x.2)) (P₀, q₀) :=
      ((hG_cdAt.contDiffAt_implicitFunction hinf_ne h_inv_inr).continuousAt.snd).prodMk
        continuousAt_snd
    have hcomp : ContinuousAt (fun x : PhaseSpace N ↦
        Matrix.det (partialJacobianP (Prod.fst ∘ Φ) ((Ψ x).2, x.2))) (P₀, q₀) :=
      (continuous_det_partialJacobianP hΦ).continuousAt.comp hΨ_contAt
    exact hcomp.eventually_ne (by simpa [hΨ_self] using hdet)
  have hprod_mem : {u : PhaseSpace N × PhaseSpace N | G u = 0 ↔ Ψ u.1 = u.2} ∈
      𝓝 (P₀, q₀) ×ˢ 𝓝 (Q₀, p₀) := by rwa [← nhds_prod_eq]
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hU_sub⟩ := Filter.mem_prod_iff.mp hprod_mem
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hs_cd_nhds hΨ_ev_eq) hdet_nhds) hU₁_nhds)
  obtain ⟨V₂, hV₂_sub, hV₂_open, hV₂_mem⟩ := _root_.mem_nhds_iff.mp hU₂_nhds
  let W : Set (PhaseSpace N) := Metric.ball (P₀, q₀) r
  let W₁ : Set (PhaseSpace N) := Prod.swap ⁻¹' V₂
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hΨ_cd1W : ContDiffOn ℝ 1 Ψ W := hΨ_cd1_s.mono fun x hx ↦ (hball_sub hx).1.1.1
  have hΨ_eqW : ∀ x ∈ W, G (x, Ψ x) = 0 := fun x hx ↦ (hball_sub hx).1.1.2
  have hdet_W : ∀ x ∈ W, Matrix.det (partialJacobianP (Prod.fst ∘ Φ) ((Ψ x).2, x.2)) ≠ 0 :=
    fun x hx ↦ (hball_sub hx).1.2
  have hΨ_cdW : ContDiffOn ℝ ∞ Ψ W := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hG_x : ContDiffAt ℝ ∞ G (x, Ψ x) := hG_cd.contDiffAt
    have h_inv_x :
        (fderiv ℝ G (x,
          Ψ x) ∘L ContinuousLinearMap.inr ℝ (PhaseSpace N) (PhaseSpace N)).IsInvertible :=
      isInvertible_fderiv_G_inr hΦ (Ψ x).2 x.2 x.1 (Ψ x).1 (hdet_W x hx)
    let Ψx := hG_x.implicitFunction hinf_ne h_inv_x
    have hΨx_cd : ContDiffAt ℝ ∞ Ψx x := hG_x.contDiffAt_implicitFunction hinf_ne h_inv_x
    have hΨx_iff : ∀ᶠ u in 𝓝 (x, Ψ x), G u = 0 ↔ Ψx u.1 = u.2 := by
      simpa [hΨ_eqW x hx] using hG_x.eventually_apply_eq_iff_implicitFunction hinf_ne h_inv_x
    have hcont_pair : ContinuousAt (fun y : PhaseSpace N ↦ (y, Ψ y)) x :=
      continuousAt_id.prodMk (hΨ_cd1W.continuousOn.continuousAt (hW_open.mem_nhds hx))
    have heq_ev : Ψ =ᶠ[𝓝 x] Ψx := by
      filter_upwards [hW_open.mem_nhds hx, hcont_pair.eventually hΨx_iff] with y hy hiff
      exact (hiff.mp (hΨ_eqW y hy)).symm
    exact hΨx_cd.congr_of_eventuallyEq heq_ev
  have hΨ_iffW : ∀ P q p Q : EuclideanSpace ℝ (Fin N), (P, q) ∈ W → (p, Q) ∈ W₁ →
      (Φ (p, q) = (P, Q) ↔ Ψ (P, q) = (Q, p)) := fun P q p Q hPq hpQ ↦ by
    have hU : G ((P, q), (Q, p)) = 0 ↔ Ψ (P, q) = (Q, p) :=
      hU_sub ⟨(hball_sub hPq).2, hV₂_sub hpQ⟩
    rw [← hU]; simp only [G, sub_eq_zero]; exact eq_comm
  -- Symmetry of `fderiv ℝ Ψ x` on `W` via symplectic block identities
  have hΨ_fderiv_symm : ∀ x ∈ W, (phaseMatrix (fderiv ℝ Ψ x))ᵀ = phaseMatrix (fderiv ℝ Ψ x) := by
    intro x hx
    have hΨ_diff : DifferentiableAt ℝ Ψ x :=
      (hΨ_cdW.contDiffAt (hW_open.mem_nhds hx)).differentiableAt (by simp)
    let h_map : PhaseSpace N → PhaseSpace N := fun z ↦ ((Ψ z).2, z.2)
    let g_map : PhaseSpace N → PhaseSpace N := fun z ↦ (z.1, (Ψ z).1)
    have h_eq : g_map =ᶠ[𝓝 x] Φ ∘ h_map := by
      filter_upwards [hW_open.mem_nhds hx] with z hz; exact sub_eq_zero.mp (hΨ_eqW z hz)
    have hderiv_eq : fderiv ℝ g_map x = (fderiv ℝ Φ (h_map x)).comp (fderiv ℝ h_map x) := by
      rw [h_eq.fderiv_eq]
      exact (((hΦ.differentiable (by simp)).differentiableAt).hasFDerivAt.comp x
        ((differentiableAt_snd.comp x hΨ_diff).prodMk differentiableAt_snd).hasFDerivAt).fderiv
    have hg_fderiv : fderiv ℝ g_map x =
        (ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Ψ x)) :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp x hΨ_diff.hasFDerivAt)).fderiv
    have hh_fderiv : fderiv ℝ h_map x =
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Ψ x)).prod
          (ContinuousLinearMap.snd ℝ _ _) :=
      ((hasFDerivAt_snd.comp x hΨ_diff.hasFDerivAt).prodMk hasFDerivAt_snd).fderiv
    set A := euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      ((fderiv ℝ Φ (h_map x)).comp (.inl ℝ _ _)))
    set B := euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      ((fderiv ℝ Φ (h_map x)).comp (.inr ℝ _ _)))
    set C := euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      ((fderiv ℝ Φ (h_map x)).comp (.inl ℝ _ _)))
    set D := euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      ((fderiv ℝ Φ (h_map x)).comp (.inr ℝ _ _)))
    set Ψ11 := euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      ((fderiv ℝ Ψ x).comp (.inl ℝ _ _)))
    set Ψ12 := euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      ((fderiv ℝ Ψ x).comp (.inr ℝ _ _)))
    set Ψ21 := euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      ((fderiv ℝ Ψ x).comp (.inl ℝ _ _)))
    set Ψ22 := euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      ((fderiv ℝ Ψ x).comp (.inr ℝ _ _)))
    have hMg : phaseMatrix (fderiv ℝ g_map x) = Matrix.fromBlocks 1 0 Ψ11 Ψ12 := by
      rw [hg_fderiv, phaseMatrix_fromBlocks]
      rw [show euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
            (((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
              (fderiv ℝ Ψ x))).comp (.inl ℝ _ _))) = 1 from by rw [← euclideanCLMMatrix_id]; rfl,
          show euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
            (((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
              (fderiv ℝ Ψ x))).comp (.inr ℝ _ _))) = 0 from by rw [← euclideanCLMMatrix_zero]; rfl]
      rfl
    have hMh : phaseMatrix (fderiv ℝ h_map x) = Matrix.fromBlocks Ψ21 Ψ22 0 1 := by
      rw [hh_fderiv, phaseMatrix_fromBlocks]
      rw [show euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
            ((((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Ψ x)).prod
              (ContinuousLinearMap.snd ℝ _ _)).comp (.inl ℝ _ _))) = 0 from by
                rw [← euclideanCLMMatrix_zero]; rfl,
          show euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
            ((((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Ψ x)).prod
              (ContinuousLinearMap.snd ℝ _ _)).comp (.inr ℝ _ _))) = 1 from by
                rw [← euclideanCLMMatrix_id]; rfl]
      rfl
    have hmat_eq : Matrix.fromBlocks 1 0 Ψ11 Ψ12 =
        Matrix.fromBlocks A B C D * Matrix.fromBlocks Ψ21 Ψ22 0 1 := by
      rw [← hMg, ← phaseMatrix_fromBlocks (fderiv ℝ Φ (h_map x)), ← hMh, ← phaseMatrix_comp,
        ← hderiv_eq]
    rw [Matrix.fromBlocks_multiply] at hmat_eq
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one] at hmat_eq
    have h11 : A * Ψ21 = 1 := (congrArg Matrix.toBlocks₁₁ hmat_eq).symm
    have h12 : A * Ψ22 + B = 0 := (congrArg Matrix.toBlocks₁₂ hmat_eq).symm
    have h21 : C * Ψ21 = Ψ11 := (congrArg Matrix.toBlocks₂₁ hmat_eq).symm
    have h22 : C * Ψ22 + D = Ψ12 := (congrArg Matrix.toBlocks₂₂ hmat_eq).symm
    obtain ⟨hΨ11s, hΨ22s, hΨ12s⟩ := phaseMatrix_symmetric_of_implicit_blocks
      (by rw [← phaseMatrix_fromBlocks]; exact hsymp (h_map x)) h11 h12 h21 h22
    have hMΨ : phaseMatrix (fderiv ℝ Ψ x) = Matrix.fromBlocks Ψ11 Ψ12 Ψ21 Ψ22 :=
      phaseMatrix_fromBlocks _
    rw [hMΨ, Matrix.fromBlocks_transpose, hΨ11s, hΨ22s, hΨ12s]
    congr 1; rw [← hΨ12s, Matrix.transpose_transpose]
  -- Apply Poincaré lemma to the closed 1-form `η x = ⟪(Ψ x).1, ·⟫ + ⟪(Ψ x).2, ·⟫` on `W`
  let pairDual : PhaseSpace N →L[ℝ] (PhaseSpace N →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (PhaseSpace N) (EuclideanSpace ℝ (Fin N)) ℝ).flip
      (ContinuousLinearMap.fst ℝ _ _)).comp ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ _ _)) +
    ((ContinuousLinearMap.compL ℝ (PhaseSpace N) (EuclideanSpace ℝ (Fin N)) ℝ).flip
      (ContinuousLinearMap.snd ℝ _ _)).comp ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  let η : PhaseSpace N → PhaseSpace N →L[ℝ] ℝ := fun x ↦ pairDual (Ψ x)
  have hη_eq_coprod (x : PhaseSpace N) :
      η x = (innerSL ℝ (Ψ x).1).coprod (innerSL ℝ (Ψ x).2) :=
    ContinuousLinearMap.ext fun ⟨u1, u2⟩ ↦ by simp [η, pairDual]
  have hη_closed : ∀ x ∈ W, ∀ u v : PhaseSpace N, fderiv ℝ η x u v = fderiv ℝ η x v u := by
    intro x hx u v
    have hΨ_diff := (hΨ_cdW.contDiffAt (hW_open.mem_nhds hx)).differentiableAt (by simp)
    have hη_fd : fderiv ℝ η x = pairDual.comp (fderiv ℝ Ψ x) :=
      (pairDual.hasFDerivAt.comp x hΨ_diff.hasFDerivAt).fderiv
    rw [hη_fd]
    have hval (a b : PhaseSpace N) : (pairDual.comp (fderiv ℝ Ψ x)) a b =
        ⟪(fderiv ℝ Ψ x a).1, b.1⟫_ℝ + ⟪(fderiv ℝ Ψ x a).2, b.2⟫_ℝ := by simp [pairDual]
    rw [hval u v, hval v u]
    have hT : phaseTranspose (fderiv ℝ Ψ x) = fderiv ℝ Ψ x :=
      phaseMatrix_injective (by rw [phaseMatrix_phaseTranspose, hΨ_fderiv_symm x hx])
    have hinner : ⟪(fderiv ℝ Ψ x u).1, v.1⟫_ℝ + ⟪(fderiv ℝ Ψ x u).2, v.2⟫_ℝ =
        ⟪u.1, (phaseTranspose (fderiv ℝ Ψ x) v).1⟫_ℝ +
          ⟪u.2, (phaseTranspose (fderiv ℝ Ψ x) v).2⟫_ℝ :=
      (inner_phaseTranspose (fderiv ℝ Ψ x) u v).symm
    rw [hinner, hT, real_inner_comm u.1 _, real_inner_comm u.2 _]
  obtain ⟨S, hS⟩ := (convex_ball (P₀, q₀) r).exists_forall_hasFDerivAt_of_fderiv_symmetric hW_open
    (pairDual.differentiable.comp_differentiableOn (hΨ_cdW.differentiableOn (by simp))) hη_closed
  have hS_coprod : ∀ x ∈ W, HasFDerivAt S ((innerSL ℝ (Ψ x).1).coprod (innerSL ℝ (Ψ x).2)) x :=
    fun x hx ↦ hη_eq_coprod x ▸ hS x hx
  have hS_grad : ∀ x ∈ W, partialGradP S x = (Ψ x).1 ∧ partialGradQ S x = (Ψ x).2 := fun x hx ↦ by
    have hEq := (hS_coprod x hx).unique (hasFDerivAt_phaseGrad (hS_coprod x hx).differentiableAt)
    refine ⟨ext_inner_right ℝ fun u ↦ ?_, ext_inner_right ℝ fun u ↦ ?_⟩
    · simpa using (congrArg (fun (T : PhaseSpace N →L[ℝ] ℝ) ↦ T (u, 0)) hEq).symm
    · simpa using (congrArg (fun (T : PhaseSpace N →L[ℝ] ℝ) ↦ T (0, u)) hEq).symm
  refine ⟨W, W₁, S, hW_open, hV₂_open.preimage continuous_swap, Metric.mem_ball_self hr_pos,
    by simpa [W₁] using hV₂_mem, contDiffOn_infty_primitive hW_open hΨ_cdW hS_coprod, ?_⟩
  intro P q p Q hPq hpQ
  rw [hΨ_iffW P q p Q hPq hpQ]
  obtain ⟨hgp, hgq⟩ := hS_grad (P, q) hPq
  exact ⟨fun h ↦ by rw [hgp, hgq, h]; exact ⟨rfl, rfl⟩,
    fun ⟨hp, hQ⟩ ↦ Prod.ext (by rw [hQ, hgp]) (by rw [hp, hgq])⟩

end GeneratingFunctions

section ConcreteWitness

/-- Nonlinear symplectic shear on `PhaseSpace 1`:
`(p, q) ↦ (p + sin q, q)`, with inverse `(P, Q) ↦ (P - sin Q, Q)`.
Serves as a non-degenerate intended-domain witness satisfying every hypothesis of Theorem A.2
(`isCanonicalTransform_of_isSymplecticCLM`) and Theorem A.6 (`exists_generatingFunction`). -/
noncomputable def nonlinearShear : PhaseSpace 1 ≃ PhaseSpace 1 where
  toFun v := (v.1 + WithLp.toLp 2 ![Real.sin (v.2.ofLp 0)], v.2)
  invFun v := (v.1 - WithLp.toLp 2 ![Real.sin (v.2.ofLp 0)], v.2)
  left_inv v := by ext i <;> simp
  right_inv v := by ext i <;> simp

/-- Explicit global generating function for `nonlinearShear`: `S(P, q) = P₀ q₀ + cos q₀`,
satisfying `∂S/∂q = P₀ - sin q₀ = p₀` and `∂S/∂P = q₀ = Q₀`. -/
noncomputable def nonlinearShearGen (v : PhaseSpace 1) : ℝ :=
  v.1.ofLp 0 * v.2.ofLp 0 + Real.cos (v.2.ofLp 0)

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0CLM x = x.ofLp 0 := rfl

private lemma nonlinearShear_vec_contDiff :
    ContDiff ℝ ∞ (fun v : PhaseSpace 1 ↦
      (WithLp.toLp 2 ![Real.sin (v.2.ofLp 0)] : EuclideanSpace ℝ (Fin 1))) := by
  have hmap : (fun v : PhaseSpace 1 ↦
      (WithLp.toLp 2 ![Real.sin (v.2.ofLp 0)] : EuclideanSpace ℝ (Fin 1))) =
      fun v ↦ Real.sin (v.2.ofLp 0) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    ext v i; fin_cases i; simp
  rw [hmap]
  exact (Real.contDiff_sin.comp (coord0CLM.contDiff.comp contDiff_snd)).smul contDiff_const

theorem nonlinearShear_contDiff :
    ContDiff ℝ ∞ (nonlinearShear : PhaseSpace 1 → PhaseSpace 1) :=
  (contDiff_fst.add nonlinearShear_vec_contDiff).prodMk contDiff_snd

theorem nonlinearShear_symm_contDiff :
    ContDiff ℝ ∞ (nonlinearShear.symm : PhaseSpace 1 → PhaseSpace 1) :=
  (contDiff_fst.sub nonlinearShear_vec_contDiff).prodMk contDiff_snd

private lemma nonlinearShear_hasFDerivAt (v : PhaseSpace 1) :
    HasFDerivAt (nonlinearShear : PhaseSpace 1 → PhaseSpace 1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
        (ContinuousLinearMap.snd ℝ _ _)) v := by
  have hsin : HasFDerivAt (fun x : PhaseSpace 1 ↦ Real.sin (x.2.ofLp 0))
      (Real.cos (v.2.ofLp 0) • (coord0CLM.comp (ContinuousLinearMap.snd ℝ _ _))) v :=
    (coord0CLM.hasFDerivAt.comp v hasFDerivAt_snd).sin
  have hvec : HasFDerivAt (fun x : PhaseSpace 1 ↦
        (WithLp.toLp 2 ![Real.sin (x.2.ofLp 0)] : EuclideanSpace ℝ (Fin 1)))
      (Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _) v := by
    have hmap : (fun x : PhaseSpace 1 ↦
        (WithLp.toLp 2 ![Real.sin (x.2.ofLp 0)] : EuclideanSpace ℝ (Fin 1))) =
        fun x ↦ Real.sin (x.2.ofLp 0) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext x i; fin_cases i; simp
    rw [hmap]
    have hclm : Real.cos (v.2.ofLp 0) •
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) =
        (Real.cos (v.2.ofLp 0) • (coord0CLM.comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      ContinuousLinearMap.ext fun ⟨dp, dq⟩ ↦ by ext i; fin_cases i; simp [coord0CLM_apply]
    exact hclm ▸ hsin.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  exact (hasFDerivAt_fst.add hvec).prodMk hasFDerivAt_snd

theorem nonlinearShear_isSymplecticCLM (v : PhaseSpace 1) :
    IsSymplecticCLM (fderiv ℝ (nonlinearShear : PhaseSpace 1 → PhaseSpace 1) v) := by
  rw [(nonlinearShear_hasFDerivAt v).fderiv, isSymplecticCLM_iff, phaseMatrix_fromBlocks,
    fromBlocks_mem_symplecticGroup_iff_rows]
  have h11 : euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
          (ContinuousLinearMap.snd ℝ _ _)).comp (.inl ℝ _ _))) = 1 := by
    rw [← euclideanCLMMatrix_id]; congr 1; exact ContinuousLinearMap.ext fun u ↦ by simp
  have h21 : euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
          (ContinuousLinearMap.snd ℝ _ _)).comp (.inl ℝ _ _))) = 0 := by
    rw [← euclideanCLMMatrix_zero]; rfl
  have h22 : euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp
      (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
          (ContinuousLinearMap.snd ℝ _ _)).comp (.inr ℝ _ _))) = 1 := by
    rw [← euclideanCLMMatrix_id]; rfl
  have h12 : euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp
      (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
          (ContinuousLinearMap.snd ℝ _ _)).comp (.inr ℝ _ _))) =
      Matrix.of fun (_ _ : Fin 1) ↦ Real.cos (v.2.ofLp 0) := by
    have hclm : (ContinuousLinearMap.fst ℝ _ _).comp
        (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) +
          Real.cos (v.2.ofLp 0) • ContinuousLinearMap.snd ℝ _ _).prod
            (ContinuousLinearMap.snd ℝ _ _)).comp (.inr ℝ _ _)) =
        Real.cos (v.2.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ContinuousLinearMap.ext fun u ↦ by simp
    rw [hclm]
    ext i j; fin_cases i; fin_cases j; simp [euclideanCLMMatrix_def, LinearMap.toMatrix_apply]
  rw [h11, h12, h21, h22]
  refine ⟨?_, by simp, by simp⟩
  ext i j; fin_cases i; fin_cases j; simp

theorem nonlinearShear_isCanonicalTransform : IsCanonicalTransform nonlinearShear :=
  isCanonicalTransform_of_isSymplecticCLM nonlinearShear nonlinearShear_contDiff
    nonlinearShear_symm_contDiff nonlinearShear_isSymplecticCLM

theorem nonlinearShear_det_ne_zero (v : PhaseSpace 1) :
    Matrix.det (partialJacobianP (Prod.fst ∘ (nonlinearShear : PhaseSpace 1 → PhaseSpace 1)) v) ≠
      0 := by
  have hdiff := (nonlinearShear_hasFDerivAt v).differentiableAt
  have hfst := (hasFDerivAt_fst.comp v hdiff.hasFDerivAt).fderiv
  have hmat :
      partialJacobianP (Prod.fst ∘ (nonlinearShear : PhaseSpace 1 → PhaseSpace 1)) v = 1 := by
    rw [partialJacobianP_def, jacobianMatrix_def,
      ← fderiv_comp_inl_eq _ v (differentiableAt_fst.comp v hdiff), hfst,
      (nonlinearShear_hasFDerivAt v).fderiv, ← euclideanCLMMatrix_id]
    congr 1; exact ContinuousLinearMap.ext fun u ↦ by simp
  rw [hmat, Matrix.det_one]; exact one_ne_zero

theorem nonlinearShear_isGeneratingFunctionOn :
    IsGeneratingFunctionOn nonlinearShearGen nonlinearShear Set.univ Set.univ := by
  refine ⟨?_, fun P q p Q _ _ ↦ ?_⟩
  · exact (((coord0CLM.contDiff.comp contDiff_fst).mul (coord0CLM.contDiff.comp contDiff_snd)).add
      (Real.contDiff_cos.comp (coord0CLM.contDiff.comp contDiff_snd))).contDiffOn
  · have hgradP : partialGradP nonlinearShearGen (P, q) = q := by
      have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ nonlinearShearGen (x, q))
          (q.ofLp 0 • coord0CLM) P :=
        ((coord0CLM.hasFDerivAt (x := P)).mul_const (q.ofLp 0)).add_const (Real.cos (q.ofLp 0))
      have hclm : innerSL ℝ q = q.ofLp 0 • coord0CLM := ContinuousLinearMap.ext fun u ↦ by
        simp [coord0CLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ nonlinearShearGen (x, q))
          (innerSL ℝ q) P := hclm ▸ h2
      rw [partialGradP_def, gradient, hd.fderiv]
      exact ext_inner_right ℝ fun u ↦ by simp [InnerProductSpace.toDual_symm_apply]
    have hgradQ : partialGradQ nonlinearShearGen (P, q) =
        P - WithLp.toLp 2 ![Real.sin (q.ofLp 0)] := by
      have hy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) coord0CLM q :=
        coord0CLM.hasFDerivAt
      have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ nonlinearShearGen (P, y))
          (P.ofLp 0 • coord0CLM + (-Real.sin (q.ofLp 0)) • coord0CLM) q :=
        (hy.const_mul (P.ofLp 0)).add (by simpa [neg_smul] using hy.cos)
      have hclm : innerSL ℝ (P - WithLp.toLp 2 ![Real.sin (q.ofLp 0)]) =
          P.ofLp 0 • coord0CLM + (-Real.sin (q.ofLp 0)) • coord0CLM :=
        ContinuousLinearMap.ext fun u ↦ by
          simp [coord0CLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            mul_comm, sub_eq_add_neg]
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ nonlinearShearGen (P, y))
          (innerSL ℝ (P - WithLp.toLp 2 ![Real.sin (q.ofLp 0)])) q := hclm ▸ h3
      rw [partialGradQ_def, gradient, hd.fderiv]
      exact ext_inner_right ℝ fun u ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl
    rw [hgradP, hgradQ]
    exact ⟨fun h ↦ ⟨eq_sub_of_add_eq (congrArg Prod.fst h), (congrArg Prod.snd h).symm⟩,
      fun ⟨hp, hQ⟩ ↦ Prod.ext (by simp [nonlinearShear, hp]) (by simp [nonlinearShear, hQ])⟩

theorem nonlinearShear_exists_generatingFunction (p₀ q₀ : EuclideanSpace ℝ (Fin 1)) :
    let P₀ := (nonlinearShear (p₀, q₀)).1
    let Q₀ := (nonlinearShear (p₀, q₀)).2
    ∃ (W W₁ : Set (PhaseSpace 1)) (S : PhaseSpace 1 → ℝ),
      IsOpen W ∧ IsOpen W₁ ∧ (P₀, q₀) ∈ W ∧ (p₀, Q₀) ∈ W₁ ∧
        IsGeneratingFunctionOn S nonlinearShear W W₁ :=
  exists_generatingFunction nonlinearShear nonlinearShear_contDiff nonlinearShear_isSymplecticCLM
    p₀ q₀ (nonlinearShear_det_ne_zero (p₀, q₀))

end ConcreteWitness


end

end Papers.arxiv_2212_14243
